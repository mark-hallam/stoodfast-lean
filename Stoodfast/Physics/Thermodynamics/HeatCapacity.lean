/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Thermodynamics.LinearODE
import Stoodfast.Units.Dimension

/-!
# Physics layer · thermodynamics · enthalpy and entropy from a heat capacity

At constant pressure the enthalpy `H` and entropy `S` of a system change with temperature as

  `dH/dT = C_p(T)`   and   `dS/dT = C_p(T) / T`

(H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed., Wiley 1985,
ch. 3 and ch. 5, definition of the heat capacity at constant pressure `C_p = T (∂S/∂T)_p`
— equation numbers to check; P. Atkins, J. de Paula and J. Keeler, *Atkins' Physical
Chemistry*, 11th ed., OUP 2018, Eq. 2B.5 and Eq. 3B.6 — to check).

This file integrates those two relations for the empirical heat-capacity form of
C. G. Maier and K. K. Kelley, *J. Am. Chem. Soc.* 54, 3243 (1932),

  `C_p(T) = a + b T + c / T²`,

whose special case `b = c = 0` is a constant heat capacity.

## Main definitions

* `cpMK`: the Maier–Kelley heat capacity `C_p(T) = a + b T + c / T²`.
* `enthalpyMK`: `H(T) = H₀ + a (T − T₀) + (b/2)(T² − T₀²) − c (1/T − 1/T₀)`.
* `entropyMK`: `S(T) = S₀ + a ln(T/T₀) + b (T − T₀) − (c/2)(1/T² − 1/T₀²)`.

## Main results

* `enthalpyMK_hasDerivAt`: the closed form `H(T)` satisfies `dH/dT = C_p(T)`.
* `entropyMK_hasDerivAt`: the closed form `S(T)` satisfies `dS/dT = C_p(T)/T`.
* `enthalpyMK_unique`: `H(T)` is the *only* function on `T > 0` with `dH/dT = C_p` and the
  given value at `T₀`.
* `entropyMK_unique`: likewise `S(T)` is the only function with `dS/dT = C_p/T` and the given
  value at `T₀`.
* `integral_cpMK`: the enthalpy increment written as an integral over the dimensionless
  variable `u = T'/T₀` (the form used by the Stoodfast specs).
* `integral_cpMK_div`: the entropy increment written as such an integral.
* `integral_linear_enthalpy_div_sq`: `∫₁^{T₂/T₁} (H₁ + C_p T₁ (u − 1)) / (R T₁ u²) du` in
  closed form (the integral behind the van 't Hoff and Clausius–Clapeyron specs).
* `eq_of_hasDerivAt_eq_Ioi`: two functions on `(0, ∞)` with the same derivative that agree
  at one point agree everywhere (a calculus helper reused by neighbouring files).
* `integral_one_eq_sub_of_hasDerivAt_pos`: the fundamental theorem of calculus on `[1, r]`
  (a calculus helper reused by neighbouring files).

## Assumptions

The Maier–Kelley form is an empirical fit; it enters only as the definition `cpMK`. No phase
change between `T₀` and `T`.

## Not proved

That any real substance has a heat capacity of this form.
-/

noncomputable section

namespace Stoodfast.Physics.Thermo

open Real Set intervalIntegral

/-! ## Calculus helpers -/

/-- Two functions on `(0, ∞)` with the same derivative that agree at one point agree
everywhere. -/
theorem eq_of_hasDerivAt_eq_Ioi {f g f' : ℝ → ℝ} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hf : ∀ x, 0 < x → HasDerivAt f (f' x) x) (hg : ∀ x, 0 < x → HasDerivAt g (f' x) x)
    (h0 : f x₀ = g x₀) (x : ℝ) (hx : 0 < x) : f x = g x := by
  have hd : ∀ y, 0 < y → HasDerivAt (fun y => f y - g y) 0 y := by
    intro y hy
    have h := (hf y hy).sub (hg y hy)
    rw [sub_self] at h
    exact h
  have hconst : f x - g x = f x₀ - g x₀ :=
    IsOpen.is_const_of_deriv_eq_zero (f := fun y => f y - g y) (s := Ioi (0:ℝ)) isOpen_Ioi
      (convex_Ioi (0:ℝ)).isPreconnected
      (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hd y hy).deriv) hx hx₀
  rw [h0, sub_self] at hconst
  linarith

/-- Every point between `1` and a positive number is positive. -/
theorem pos_of_mem_uIcc_one {r u : ℝ} (hr : 0 < r) (hu : u ∈ uIcc (1 : ℝ) r) : 0 < u := by
  rcases Set.mem_uIcc.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩
  · linarith
  · exact lt_of_lt_of_le hr h1

/-- Fundamental theorem of calculus on `[1, r]` (or `[r, 1]`) for an integrand that has an
antiderivative and is continuous on `(0, ∞)`. -/
theorem integral_one_eq_sub_of_hasDerivAt_pos {F f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hF : ∀ u, 0 < u → HasDerivAt F (f u) u) (hc : ContinuousOn f (Ioi 0)) :
    ∫ u in (1:ℝ)..r, f u = F r - F 1 := by
  apply integral_eq_sub_of_hasDerivAt
  · intro u hu
    exact hF u (pos_of_mem_uIcc_one hr hu)
  · exact (hc.mono (fun u hu => pos_of_mem_uIcc_one hr hu)).intervalIntegrable

/-! ## The Maier–Kelley heat capacity and its integrals -/

/-- Maier–Kelley heat capacity `C_p(T) = a + b T + c / T²`
(Maier and Kelley, *J. Am. Chem. Soc.* 54, 3243 (1932)). -/
def cpMK (a b c T : ℝ) : ℝ := a + b * T + c / T ^ 2

/-- Enthalpy at `T` from its value `H₀` at `T₀` and a Maier–Kelley heat capacity. -/
def enthalpyMK (H₀ a b c T₀ T : ℝ) : ℝ :=
  H₀ + a * (T - T₀) + b / 2 * (T ^ 2 - T₀ ^ 2) - c * (1 / T - 1 / T₀)

/-- Entropy at `T` from its value `S₀` at `T₀` and a Maier–Kelley heat capacity. -/
def entropyMK (S₀ a b c T₀ T : ℝ) : ℝ :=
  S₀ + a * log (T / T₀) + b * (T - T₀) - c / 2 * (1 / T ^ 2 - 1 / T₀ ^ 2)

/-- At `T = T₀` the enthalpy closed form gives back `H₀`. -/
@[simp] theorem enthalpyMK_self (H₀ a b c T₀ : ℝ) : enthalpyMK H₀ a b c T₀ T₀ = H₀ := by
  simp [enthalpyMK]

/-- At `T = T₀ ≠ 0` the entropy closed form gives back `S₀`. -/
theorem entropyMK_self (S₀ a b c T₀ : ℝ) (hT₀ : T₀ ≠ 0) : entropyMK S₀ a b c T₀ T₀ = S₀ := by
  simp [entropyMK, div_self hT₀]

/-- Constant heat capacity: `H(T) = H₀ + C_p (T − T₀)`. -/
theorem enthalpyMK_const (H₀ a T₀ T : ℝ) : enthalpyMK H₀ a 0 0 T₀ T = H₀ + a * (T - T₀) := by
  simp [enthalpyMK]

/-- Constant heat capacity: `S(T) = S₀ + C_p ln(T/T₀)`. -/
theorem entropyMK_const (S₀ a T₀ T : ℝ) :
    entropyMK S₀ a 0 0 T₀ T = S₀ + a * log (T / T₀) := by
  simp [entropyMK]

/-- No heat capacity: the enthalpy does not change. -/
theorem enthalpyMK_zero (H₀ T₀ T : ℝ) : enthalpyMK H₀ 0 0 0 T₀ T = H₀ := by
  simp [enthalpyMK]

/-- No heat capacity: the entropy does not change. -/
theorem entropyMK_zero (S₀ T₀ T : ℝ) : entropyMK S₀ 0 0 0 T₀ T = S₀ := by
  simp [entropyMK]

/-- `dH/dT = C_p(T)` for the closed form. -/
theorem enthalpyMK_hasDerivAt (H₀ a b c T₀ T : ℝ) (hT : T ≠ 0) :
    HasDerivAt (enthalpyMK H₀ a b c T₀) (cpMK a b c T) T := by
  have h := ((((hasDerivAt_id' T).sub_const T₀).const_mul a).const_add H₀).add
    ((((hasDerivAt_id' T).pow 2).sub_const (T₀ ^ 2)).const_mul (b / 2))
  have h2 := h.sub ((((hasDerivAt_inv hT)).sub_const (1 / T₀)).const_mul c)
  have hev : enthalpyMK H₀ a b c T₀ = fun T => H₀ + a * (T - T₀) + b / 2 * (T ^ 2 - T₀ ^ 2)
      - c * (T⁻¹ - 1 / T₀) := by
    funext x; simp [enthalpyMK]
  rw [hev]
  convert h2 using 1
  unfold cpMK
  field_simp
  ring

/-- `dS/dT = C_p(T)/T` for the closed form (for `T, T₀ > 0`). -/
theorem entropyMK_hasDerivAt (S₀ a b c T₀ T : ℝ) (hT₀ : 0 < T₀) (hT : 0 < T) :
    HasDerivAt (entropyMK S₀ a b c T₀) (cpMK a b c T / T) T := by
  have hd : HasDerivAt (fun x => x / T₀) (1 / T₀) T := (hasDerivAt_id' T).div_const T₀
  have hl := ((hd.log (by positivity)).const_mul a).const_add S₀
  have hp : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * T ^ 1 * 1) / (T ^ 2) ^ 2) T := by
    convert (hasDerivAt_pow 2 T).inv (pow_pos hT 2).ne' using 1; simp
  have h := (hl.add (((hasDerivAt_id' T).sub_const T₀).const_mul b)).sub
    ((hp.sub_const (1 / T₀ ^ 2)).const_mul (c / 2))
  have hev : entropyMK S₀ a b c T₀ = fun T => S₀ + a * log (T / T₀) + b * (T - T₀)
      - c / 2 * ((T ^ 2)⁻¹ - 1 / T₀ ^ 2) := by
    funext x; simp [entropyMK]
  rw [hev]
  convert h using 1
  unfold cpMK
  field_simp
  ring

/-- **Uniqueness of the enthalpy.** Any `H` with `dH/dT = C_p(T)` on `T > 0` and
`H(T₀) = H₀` is the closed form. -/
theorem enthalpyMK_unique {H : ℝ → ℝ} {H₀ a b c T₀ : ℝ} (hT₀ : 0 < T₀)
    (hH : ∀ T, 0 < T → HasDerivAt H (cpMK a b c T) T) (h0 : H T₀ = H₀) (T : ℝ) (hT : 0 < T) :
    H T = enthalpyMK H₀ a b c T₀ T :=
  eq_of_hasDerivAt_eq_Ioi hT₀ hH
    (fun x hx => enthalpyMK_hasDerivAt H₀ a b c T₀ x hx.ne') (by simp [h0]) T hT

/-- **Uniqueness of the entropy.** Any `S` with `dS/dT = C_p(T)/T` on `T > 0` and
`S(T₀) = S₀` is the closed form. -/
theorem entropyMK_unique {S : ℝ → ℝ} {S₀ a b c T₀ : ℝ} (hT₀ : 0 < T₀)
    (hS : ∀ T, 0 < T → HasDerivAt S (cpMK a b c T / T) T) (h0 : S T₀ = S₀) (T : ℝ)
    (hT : 0 < T) : S T = entropyMK S₀ a b c T₀ T :=
  eq_of_hasDerivAt_eq_Ioi hT₀ hS
    (fun x hx => entropyMK_hasDerivAt S₀ a b c T₀ x hT₀ hx)
    (by rw [h0, entropyMK_self _ _ _ _ _ hT₀.ne']) T hT

/-- **The enthalpy increment as an integral over `s = T'/T₀`**:
`T₀ ∫₁^{T/T₀} (a + b T₀ s + c/(T₀ s)²) ds = a (T − T₀) + (b/2)(T² − T₀²) − c (1/T − 1/T₀)`. -/
theorem integral_cpMK (a b c T₀ T : ℝ) (hT₀ : 0 < T₀) (hT : 0 < T) :
    T₀ * ∫ s in (1:ℝ)..(T / T₀), (a + b * T₀ * s + c / (T₀ * s) ^ 2) =
      a * (T - T₀) + b / 2 * (T ^ 2 - T₀ ^ 2) - c * (1 / T - 1 / T₀) := by
  have hF : ∀ s : ℝ, 0 < s → HasDerivAt
      (fun s => a * s + b * T₀ / 2 * s ^ 2 - c / T₀ ^ 2 * s⁻¹)
      (a + b * T₀ * s + c / (T₀ * s) ^ 2) s := by
    intro s hs
    have h := (((hasDerivAt_id' s).const_mul a).add
      (((hasDerivAt_id' s).pow 2).const_mul (b * T₀ / 2))).sub
      ((hasDerivAt_inv hs.ne').const_mul (c / T₀ ^ 2))
    convert h using 1
    field_simp
    ring
  have hc : ContinuousOn (fun s : ℝ => a + b * T₀ * s + c / (T₀ * s) ^ 2) (Ioi 0) := by
    refine (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add
      (continuousOn_const.div ((continuousOn_const.mul continuousOn_id).pow 2) ?_)
    intro s hs
    have : 0 < s := hs
    exact (pow_pos (mul_pos hT₀ this) 2).ne'
  rw [integral_one_eq_sub_of_hasDerivAt_pos (div_pos hT hT₀) hF hc]
  field_simp
  ring

/-- **The entropy increment as an integral over `u = T'/T₀`**:
`∫₁^{T/T₀} (a/u + b T₀ + c/(T₀² u³)) du = a ln(T/T₀) + b (T − T₀) − (c/2)(1/T² − 1/T₀²)`. -/
theorem integral_cpMK_div (a b c T₀ T : ℝ) (hT₀ : 0 < T₀) (hT : 0 < T) :
    ∫ u in (1:ℝ)..(T / T₀), (a / u + b * T₀ + c / (T₀ ^ 2 * u ^ 3)) =
      a * log (T / T₀) + b * (T - T₀) - c / 2 * (1 / T ^ 2 - 1 / T₀ ^ 2) := by
  have hF : ∀ u : ℝ, 0 < u → HasDerivAt
      (fun u => a * log u + b * T₀ * u - c / (2 * T₀ ^ 2) * (u ^ 2)⁻¹)
      (a / u + b * T₀ + c / (T₀ ^ 2 * u ^ 3)) u := by
    intro u hu
    have hp : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * u ^ 1 * 1) / (u ^ 2) ^ 2) u := by
      convert (hasDerivAt_pow 2 u).inv (pow_pos hu 2).ne' using 1; simp
    have h := (((hasDerivAt_log hu.ne').const_mul a).add
      ((hasDerivAt_id' u).const_mul (b * T₀))).sub (hp.const_mul (c / (2 * T₀ ^ 2)))
    convert h using 1
    field_simp
    ring
  have hc : ContinuousOn (fun u : ℝ => a / u + b * T₀ + c / (T₀ ^ 2 * u ^ 3)) (Ioi 0) := by
    refine ((continuousOn_const.div continuousOn_id ?_).add continuousOn_const).add
      (continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 3)) ?_)
    · intro u hu
      exact (ne_of_gt hu)
    · intro u hu
      have : 0 < u := hu
      exact (mul_pos (pow_pos hT₀ 2) (pow_pos this 3)).ne'
  rw [integral_one_eq_sub_of_hasDerivAt_pos (div_pos hT hT₀) hF hc]
  simp only [log_one]
  field_simp
  ring

/-- **The integral behind the integrated van 't Hoff and Clausius–Clapeyron laws.** For an
enthalpy that is linear in temperature, `H(T) = H₁ + C_p (T − T₁)`, the integral of
`H/(R T²)` from `T₁` to `T₂`, written with `u = T/T₁`, is
`(H₁/R)(1/T₁ − 1/T₂) + (C_p/R)(ln(T₂/T₁) + T₁/T₂ − 1)`. -/
theorem integral_linear_enthalpy_div_sq (R H₁ Cp T₁ T₂ : ℝ) (hR : R ≠ 0) (hT₁ : 0 < T₁)
    (hT₂ : 0 < T₂) :
    ∫ u in (1:ℝ)..(T₂ / T₁), (H₁ + Cp * T₁ * (u - 1)) / (R * T₁ * u ^ 2) =
      H₁ / R * (1 / T₁ - 1 / T₂) + Cp / R * (log (T₂ / T₁) + T₁ / T₂ - 1) := by
  have hF : ∀ u : ℝ, 0 < u → HasDerivAt
      (fun u => -H₁ / (R * T₁) * u⁻¹ + Cp / R * (log u + u⁻¹))
      ((H₁ + Cp * T₁ * (u - 1)) / (R * T₁ * u ^ 2)) u := by
    intro u hu
    have h1 := ((hasDerivAt_inv hu.ne').const_mul (-H₁ / (R * T₁))).add
      (((hasDerivAt_log hu.ne').add (hasDerivAt_inv hu.ne')).const_mul (Cp / R))
    convert h1 using 1
    field_simp
    ring
  have hc : ContinuousOn (fun u : ℝ => (H₁ + Cp * T₁ * (u - 1)) / (R * T₁ * u ^ 2))
      (Ioi 0) := by
    refine (continuousOn_const.add (continuousOn_const.mul
      (continuousOn_id.sub continuousOn_const))).div
      (continuousOn_const.mul (continuousOn_id.pow 2)) ?_
    intro u hu
    have : 0 < u := hu
    exact mul_ne_zero (mul_ne_zero hR hT₁.ne') (pow_ne_zero 2 this.ne')
  rw [integral_one_eq_sub_of_hasDerivAt_pos (div_pos hT₂ hT₁) hF hc]
  simp only [inv_one, log_one, log_div hT₂.ne' hT₁.ne']
  field_simp
  ring

/-! ## Units -/

open Dim

/-- `C_p · T` is an energy (per mole here): the enthalpy increment has the right unit. -/
theorem dim_cp_mul_T : molarEntropy * Θ = molarEnergy := by dim_eq
/-- `C_p / T · T` is an entropy (per mole): the entropy increment has the right unit. -/
theorem dim_cp_div_T_mul_T : molarEntropy / Θ * Θ = molarEntropy := by dim_eq

end Stoodfast.Physics.Thermo

end

#print axioms Stoodfast.Physics.Thermo.enthalpyMK_hasDerivAt
#print axioms Stoodfast.Physics.Thermo.entropyMK_hasDerivAt
#print axioms Stoodfast.Physics.Thermo.enthalpyMK_unique
#print axioms Stoodfast.Physics.Thermo.entropyMK_unique
#print axioms Stoodfast.Physics.Thermo.integral_cpMK
#print axioms Stoodfast.Physics.Thermo.integral_cpMK_div
#print axioms Stoodfast.Physics.Thermo.integral_linear_enthalpy_div_sq
#print axioms Stoodfast.Physics.Thermo.dim_cp_mul_T
