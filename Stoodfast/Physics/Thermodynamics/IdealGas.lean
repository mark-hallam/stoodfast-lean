/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Thermodynamics.LinearODE
import Stoodfast.Units.Dimension

/-!
# Physics layer · thermodynamics · the ideal gas

The ideal gas: `n` moles at temperature `T` in volume `V` exert the pressure

  `p = n R T / V`   (equation of state, so `p V = n R T`),

and its internal energy depends on temperature only, `dU/dT = n C_V` (Joule's law)
(H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed., Wiley 1985,
section 3.4 — to check; P. Atkins, J. de Paula and J. Keeler, *Atkins' Physical Chemistry*,
11th ed., OUP 2018, Topic 1A (perfect gas), Topic 2A (work of isothermal reversible
expansion, Eq. 2A.9), Topic 2B (`C_p − C_V = nR`, Eq. 2B.9) and Topic 2E (adiabatic
changes, Eq. 2E.2a and 2E.6) — equation numbers to check).

## Main definitions

* `idealPressure`: `p = n R T / V`.
* `gammaIdeal`: the heat-capacity ratio `γ = (C_V + R)/C_V`.

## Main results

* `idealGas_pV`: `p V = n R T` for the defining pressure.
* `isothermal_work`: the work done *by* the gas in a reversible isothermal expansion,
  `∫_{V₁}^{V₂} p dV = n R T ln(V₂/V₁)`.
* `mayer`: with `H = U + pV` and `pV = nRT`, `dH/dT = n C_V + n R` (Mayer's relation
  `C_p − C_V = n R`).
* `gammaIdeal_sub_one`: `γ − 1 = R / C_V`.
* `adiabat_ode_of_first_law`: the first law for a reversible adiabatic change of an ideal
  gas, `n C_V dT = −p dV`, gives the equation `dT/dV = −(γ − 1) T / V` with `γ = C_p/C_V`
  and `C_p = C_V + R` (molar).
* `adiabat_TV_const`: every positive-volume solution of that equation keeps
  `T V^(γ−1)` constant (uniqueness, through `eq_mul_exp_of_hasDerivAt_Ioi`).
* `adiabat_solution_hasDerivAt`: `T₁ (V₁/V)^(γ−1)` is a solution (existence).
* `adiabat_pVgamma_const`: then `p V^γ` is constant too.
* `dim_idealPressure`: `n R T / V` has the unit of a pressure.
* `dim_isothermal_work`: `n R T` has the unit of an energy.

## Assumptions

The ideal-gas equation of state and Joule's law (both definitions here); reversibility; for
the adiabat, a constant molar `C_V > 0`.

## Not proved

That any real gas is ideal; irreversible processes.
-/

noncomputable section

namespace Stoodfast.Physics.Thermo

open Real Set intervalIntegral

/-- Ideal-gas pressure `p = n R T / V` (Atkins 11th ed., Topic 1A). -/
def idealPressure (n R T V : ℝ) : ℝ := n * R * T / V

/-- **Equation of state** `p V = n R T`. -/
theorem idealGas_pV (n R T V : ℝ) (hV : V ≠ 0) : idealPressure n R T V * V = n * R * T := by
  unfold idealPressure
  field_simp

/-- **Isothermal reversible work** done by the gas: `∫_{V₁}^{V₂} p dV = n R T ln(V₂/V₁)`. -/
theorem isothermal_work (n R T V₁ V₂ : ℝ) (h₁ : 0 < V₁) (h₂ : 0 < V₂) :
    ∫ V in V₁..V₂, idealPressure n R T V = n * R * T * log (V₂ / V₁) := by
  simp only [idealPressure, div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos h₁ h₂, div_eq_mul_inv]

/-- **Mayer's relation.** If `dU/dT = n C_V` and `H(T) = U(T) + p V = U(T) + n R T`, then
`dH/dT = n C_V + n R`, i.e. `C_p − C_V = n R`. -/
theorem mayer {U : ℝ → ℝ} {n R Cv T : ℝ} (hU : HasDerivAt U (n * Cv) T) :
    HasDerivAt (fun T => U T + n * R * T) (n * Cv + n * R) T := by
  have h := hU.add ((hasDerivAt_id' T).const_mul (n * R))
  rw [mul_one] at h
  exact h

/-- Heat-capacity ratio `γ = C_p / C_V` with the molar `C_p = C_V + R`. -/
def gammaIdeal (R Cv : ℝ) : ℝ := (Cv + R) / Cv

/-- `γ − 1 = R / C_V` for `C_V ≠ 0`. -/
theorem gammaIdeal_sub_one (R Cv : ℝ) (hCv : Cv ≠ 0) : gammaIdeal R Cv - 1 = R / Cv := by
  unfold gammaIdeal
  field_simp
  ring

/-- **The adiabatic equation from the first law.** Along a reversible adiabatic path
`T(V)` the first law reads `n C_V dT/dV = −p = −n R T/V`; then
`dT/dV = −(γ − 1) T / V`. -/
theorem adiabat_ode_of_first_law {n R Cv V T τ : ℝ} (hn : n ≠ 0) (hCv : Cv ≠ 0)
    (hfirst : n * Cv * τ = -idealPressure n R T V) :
    τ = -(gammaIdeal R Cv - 1) / V * T := by
  rw [gammaIdeal_sub_one R Cv hCv]
  unfold idealPressure at hfirst
  apply mul_left_cancel₀ (mul_ne_zero hn hCv)
  rw [hfirst]
  field_simp

/-- **Adiabat: `T V^(γ−1)` is constant.** Any `T` with `dT/dV = −(γ − 1) T / V` on `V > 0`
satisfies `T(V) V^(γ−1) = T(V₁) V₁^(γ−1)`. -/
theorem adiabat_TV_const {T : ℝ → ℝ} {γ V₁ : ℝ} (hV₁ : 0 < V₁)
    (hT : ∀ V, 0 < V → HasDerivAt T (-(γ - 1) / V * T V) V) (V : ℝ) (hV : 0 < V) :
    T V * V ^ (γ - 1) = T V₁ * V₁ ^ (γ - 1) := by
  have hG : ∀ x, 0 < x → HasDerivAt (fun x => -(γ - 1) * log x) (-(γ - 1) / x) x := by
    intro x hx
    convert (hasDerivAt_log hx.ne').const_mul (-(γ - 1)) using 1
    ring
  have h := eq_mul_exp_of_hasDerivAt_Ioi hV₁ hG hT V hV
  rw [h, rpow_def_of_pos hV, rpow_def_of_pos hV₁, mul_assoc, ← exp_add]
  congr 2
  ring

/-- The closed form `T₁ (V₁/V)^(γ−1)` solves the adiabatic equation (existence). -/
theorem adiabat_solution_hasDerivAt (T₁ γ V₁ V : ℝ) (hV₁ : 0 < V₁) (hV : 0 < V) :
    HasDerivAt (fun V => T₁ * (V₁ / V) ^ (γ - 1))
      (-(γ - 1) / V * (T₁ * (V₁ / V) ^ (γ - 1))) V := by
  have hd : HasDerivAt (fun V => V₁ / V) (-V₁ / V ^ 2) V := by
    convert (hasDerivAt_inv hV.ne').const_mul V₁ using 1
    · funext x; ring
    · field_simp
  have h := (hd.rpow_const (p := γ - 1) (Or.inl (div_pos hV₁ hV).ne')).const_mul T₁
  rw [rpow_sub_one (div_pos hV₁ hV).ne' (γ - 1)] at h
  convert h using 1
  field_simp

/-- **Adiabat: `p V^γ` is constant** (with `p = n R T / V`). -/
theorem adiabat_pVgamma_const {T : ℝ → ℝ} {n R γ V₁ : ℝ} (hV₁ : 0 < V₁)
    (hT : ∀ V, 0 < V → HasDerivAt T (-(γ - 1) / V * T V) V) (V : ℝ) (hV : 0 < V) :
    idealPressure n R (T V) V * V ^ γ = idealPressure n R (T V₁) V₁ * V₁ ^ γ := by
  have key := adiabat_TV_const hV₁ hT V hV
  have e : ∀ x : ℝ, 0 < x → ∀ t : ℝ, idealPressure n R t x * x ^ γ = n * R * (t * x ^ (γ - 1)) := by
    intro x hx t
    unfold idealPressure
    rw [rpow_sub_one hx.ne']
    field_simp
  rw [e V hV, e V₁ hV₁, key]

/-! ## Units -/

open Dim

/-- `n R T / V` is a pressure. -/
theorem dim_idealPressure : N * molarEntropy * Θ / volume = pressure := by dim_eq
/-- `n R T` is an energy, so the isothermal work has the unit of energy. -/
theorem dim_isothermal_work : N * molarEntropy * Θ = energy := by dim_eq

end Stoodfast.Physics.Thermo

end

#print axioms Stoodfast.Physics.Thermo.idealGas_pV
#print axioms Stoodfast.Physics.Thermo.isothermal_work
#print axioms Stoodfast.Physics.Thermo.mayer
#print axioms Stoodfast.Physics.Thermo.adiabat_ode_of_first_law
#print axioms Stoodfast.Physics.Thermo.adiabat_TV_const
#print axioms Stoodfast.Physics.Thermo.adiabat_solution_hasDerivAt
#print axioms Stoodfast.Physics.Thermo.adiabat_pVgamma_const
#print axioms Stoodfast.Physics.Thermo.dim_idealPressure
