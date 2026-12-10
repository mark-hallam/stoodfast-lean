/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Thermodynamics.LinearODE
import Stoodfast.Units.Dimension

/-!
# Physics layer · continuum mechanics · steady adiabatic and isentropic flow of a perfect gas

**The model.** A calorically perfect ideal gas (gas constant per unit mass `R > 0`, ratio of
specific heats `γ > 1`) has

* equation of state `p = ρ R T`;
* specific enthalpy `h = c_p T` with `c_p = γ R / (γ − 1)`;
* speed of sound `a² = γ R T`, Mach number `M = u / a`.

Two physical laws are used, each as a definition:

1. **Energy conservation** along a streamline of steady adiabatic flow (no work, no heat):
   `c_p T + u²/2 = c_p T₀`, which *defines* the stagnation temperature `T₀`.
2. **The isentrope**: for reversible adiabatic change `T ds = dh − dp/ρ = 0`, i.e.
   `c_p dT = (R T / p) dp`. Writing the pressure as a function of temperature along the
   isentrope, `dp/dT = (c_p/R) p/T = (γ/(γ − 1)) p/T`.

Sources: J. D. Anderson, *Modern Compressible Flow*, 3rd ed. (McGraw-Hill, 2003), §3.4–3.5
(energy equation, stagnation conditions; equations (3.28) and (3.30), numbers to check) and
§1.4 (isentropic relations); H. W. Liepmann and A. Roshko, *Elements of Gasdynamics* (Wiley,
1957), ch. 2; L. D. Landau and E. M. Lifshitz, *Fluid Mechanics*, 2nd ed. (1987), §80.

## Main results

* `stagnationTemperature_ratio`: `T₀ / T = 1 + (γ − 1)/2 · M²`.
* `isentrope_eq` (uniqueness): every positive solution of `dp/dT = (γ/(γ − 1)) p/T` on
  `T > 0` satisfies `p(T) = p(T₁) (T/T₁)^(γ/(γ − 1))`.
* `isentrope_solves` (existence): `p(T) = c T^(γ/(γ − 1))` is a solution.
* `stagnationPressure_eq` (main theorem): along an isentrope, the stagnation pressure is
  `p₀ = p · (1 + (γ − 1) M²/2)^(γ/(γ − 1))`.
* `stagnationDensity_eq`: `ρ₀ = ρ · (1 + (γ − 1) M²/2)^(1/(γ − 1))`.

## Assumptions

Perfect gas, steady adiabatic flow, reversibility (for the isentrope); `γ > 1`, `R > 0`,
`T > 0`.

## Not proved

Anything across shocks (entropy rises there); real-gas effects.
-/

noncomputable section

namespace Stoodfast.Physics.Continuum

open Real Set

/-- Specific heat at constant pressure of a perfect gas, `c_p = γ R / (γ − 1)`
(Anderson, *Modern Compressible Flow*, §1.4). -/
def cp (γ R : ℝ) : ℝ := γ * R / (γ - 1)

/-- Square of the Mach number, `M² = u² / (γ R T)` (Anderson, §3.3). -/
def machSq (γ R T u : ℝ) : ℝ := u ^ 2 / (γ * R * T)

/-- Stagnation temperature defined by energy conservation `c_p T + u²/2 = c_p T₀`
(Anderson, §3.4–3.5). -/
def stagnationTemperature (γ R T u : ℝ) : ℝ := T + u ^ 2 / (2 * cp γ R)

/-- Energy conservation holds by construction: `c_p T + u²/2 = c_p T₀`. -/
theorem energy_conservation {γ R : ℝ} (hγ : 1 < γ) (hR : 0 < R) (T u : ℝ) :
    cp γ R * T + u ^ 2 / 2 = cp γ R * stagnationTemperature γ R T u := by
  have : cp γ R ≠ 0 := by
    unfold cp; have : 0 < γ - 1 := by linarith
    positivity
  unfold stagnationTemperature
  field_simp

/-- **Stagnation temperature ratio** `T₀ / T = 1 + (γ − 1)/2 · M²`. -/
theorem stagnationTemperature_ratio {γ R T : ℝ} (hγ : 1 < γ) (hR : 0 < R) (hT : 0 < T) (u : ℝ) :
    stagnationTemperature γ R T u / T = 1 + (γ - 1) / 2 * machSq γ R T u := by
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hγ0 : γ ≠ 0 := by linarith
  unfold stagnationTemperature machSq cp
  field_simp

/-- The isentrope as an equation for pressure versus temperature:
`dp/dT = (γ/(γ − 1)) p / T` for every `T > 0` (Anderson, §1.4, from `T ds = dh − dp/ρ = 0`
with `h = c_p T` and `p = ρ R T`). -/
def Isentrope (γ : ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ T, 0 < T → HasDerivAt p (γ / (γ - 1) / T * p T) T

/-- **Isentrope (uniqueness).** `p(T) = p(T₁) (T/T₁)^(γ/(γ − 1))` for all `T, T₁ > 0`. -/
theorem isentrope_eq {γ : ℝ} {p : ℝ → ℝ} (hp : Isentrope γ p) {T₁ T : ℝ} (h₁ : 0 < T₁)
    (hT : 0 < T) : p T = p T₁ * (T / T₁) ^ (γ / (γ - 1)) := by
  set k := γ / (γ - 1)
  have hG : ∀ x, 0 < x → HasDerivAt (fun y => k * log y) (k / x) x := by
    intro x hx
    have := (hasDerivAt_log hx.ne').const_mul k
    convert this using 1
    field_simp
  have := Stoodfast.Physics.Thermo.eq_mul_exp_of_hasDerivAt_Ioi h₁ hG hp T hT
  rw [this]
  congr 1
  rw [rpow_def_of_pos (div_pos hT h₁), log_div hT.ne' h₁.ne']
  ring_nf

/-- **Isentrope (existence).** `c · T^(γ/(γ − 1))` solves the isentrope equation. -/
theorem isentrope_solves (γ c : ℝ) : Isentrope γ (fun T => c * T ^ (γ / (γ - 1))) := by
  intro T hT
  have := (hasDerivAt_rpow_const (p := γ / (γ - 1)) (Or.inl hT.ne')).const_mul c
  convert this using 1
  rw [rpow_sub_one hT.ne']
  field_simp

/-- **Main theorem (isentropic stagnation pressure).** Let the pressure follow an isentrope
`p(·)`, let the static state have temperature `T > 0` and speed `u`, and let `T₀` be the
stagnation temperature given by energy conservation. Then the stagnation pressure
`p₀ = p(T₀)` equals `p · (1 + (γ − 1) M²/2)^(γ/(γ − 1))` with `p = p(T)`,
`M² = u²/(γ R T)`. -/
theorem stagnationPressure_eq {γ R T : ℝ} (hγ : 1 < γ) (hR : 0 < R) (hT : 0 < T) (u : ℝ)
    {P : ℝ → ℝ} (hP : Isentrope γ P) :
    P (stagnationTemperature γ R T u) =
      P T * (1 + (γ - 1) * machSq γ R T u / 2) ^ (γ / (γ - 1)) := by
  have hT0 : 0 < stagnationTemperature γ R T u := by
    have h := stagnationTemperature_ratio hγ hR hT u
    have : 0 ≤ machSq γ R T u := by
      unfold machSq; have : 0 < γ := by linarith
      positivity
    have h1 : 0 < stagnationTemperature γ R T u / T := by
      rw [h]; have : 0 < γ - 1 := by linarith
      positivity
    exact (div_pos_iff_of_pos_right hT).1 h1
  rw [isentrope_eq hP hT hT0, stagnationTemperature_ratio hγ hR hT u]
  congr 2
  ring

/-- **Stagnation density.** With `ρ = p/(R T)` along the isentrope,
`ρ₀ = ρ (1 + (γ − 1) M²/2)^(1/(γ − 1))`. -/
theorem stagnationDensity_eq {γ R T : ℝ} (hγ : 1 < γ) (hR : 0 < R) (hT : 0 < T) (u : ℝ)
    {P : ℝ → ℝ} (hP : Isentrope γ P) :
    P (stagnationTemperature γ R T u) / (R * stagnationTemperature γ R T u) =
      P T / (R * T) * (1 + (γ - 1) * machSq γ R T u / 2) ^ (1 / (γ - 1)) := by
  have hm : 0 ≤ machSq γ R T u := by
    unfold machSq; have : 0 < γ := by linarith
    positivity
  have hγ1 : 0 < γ - 1 := by linarith
  set x := 1 + (γ - 1) * machSq γ R T u / 2 with hx
  have hxpos : 0 < x := by positivity
  have hT0 : stagnationTemperature γ R T u = T * x := by
    have h := stagnationTemperature_ratio hγ hR hT u
    rw [div_eq_iff hT.ne'] at h
    rw [h, hx]; ring
  rw [stagnationPressure_eq hγ hR hT u hP, hT0]
  have hsplit : x ^ (γ / (γ - 1)) = x * x ^ (1 / (γ - 1)) := by
    rw [← rpow_one_add' hxpos.le]
    · congr 1; field_simp; ring
    · have : 0 < 1 + 1 / (γ - 1) := by positivity
      exact this.ne'
  rw [hsplit]
  field_simp

open Stoodfast.Dim in
/-- `u²/(γ R T)` is dimensionless when `R` is a gas constant per unit mass (J kg⁻¹ K⁻¹). -/
theorem dim_machSq : velocity ^ (2 : ℤ) / (energy * M⁻¹ * Θ⁻¹ * Θ) = 1 := by dim_eq

end Stoodfast.Physics.Continuum

end

#print axioms Stoodfast.Physics.Continuum.stagnationTemperature_ratio
#print axioms Stoodfast.Physics.Continuum.isentrope_eq
#print axioms Stoodfast.Physics.Continuum.stagnationPressure_eq
#print axioms Stoodfast.Physics.Continuum.stagnationDensity_eq
