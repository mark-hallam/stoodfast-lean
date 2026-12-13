/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.ODE.FirstOrderLinear

/-!
# Fields · thermodynamics · pressure corrections and the NASA enthalpy polynomial

Two pressure corrections of phase-equilibrium thermodynamics are the same first-order linear
equation `y'(P) = (V/(R T)) y(P)` already solved once in
`Stoodfast.Physics.ODE.const_coeff_unique`: the fugacity of a compressed liquid (Poynting)
and Henry's constant at high pressure (Krichevsky–Kasarnovsky). The NASA enthalpy polynomial
is the antiderivative of the heat-capacity polynomial (J. M. Prausnitz, R. N. Lichtenthaler
and E. G. de Azevedo, *Molecular Thermodynamics of Fluid-Phase Equilibria*, 3rd ed., Prentice
Hall 1999, chapters 3 and 10 — to check).

## Main results

* `poynting_unique`: any fugacity `f(P)` with `df/dP = (V_L/(R T)) f` is
  `f(P) = f(P_sat) · exp(V_L (P − P_sat)/(R T))` (spec `poynting-liquid-fugacity`).
* `poynting_solves`: that closed form does solve the equation and equals `f_sat` at `P_sat`.
* `krichevsky_kasarnovsky`: if Henry's constant obeys `dH/dP = (V/(R T)) H` and the dissolved
  mole fraction is `x = f/H(P)`, then `x = f/H(P_s) · exp(−V (P − P_s)/(R T))`
  (spec `krichevsky-kasarnovsky-solubility`).
* `hasDerivAt_nasaEnthalpy`, `nasaEnthalpy_zero`, `nasaEnthalpy_unique`: the spec
  `nasa-polynomial-enthalpy` is the unique function with derivative
  `R (a₁ + a₂T + a₃T² + a₄T³ + a₅T⁴)` and value `R a₆` at `T = 0`.

## Assumptions

Constant temperature; a liquid molar volume (or solute partial molar volume) independent of
pressure; the thermodynamic relation `(∂ ln f/∂P)_T = V/(R T)`, which enters as the model
equation. NASA polynomial: `dH/dT = C_p` for an ideal gas.

## Not proved

The relation `(∂ ln f/∂P)_T = V/(R T)` itself; that the NASA coefficients fit any substance.
-/

noncomputable section

namespace Stoodfast.Fields.Thermodynamics.PressureCorrections

open Real Stoodfast.Physics.ODE

/-! ## Poynting correction -/

/-- **Poynting correction, uniqueness** (spec `poynting-liquid-fugacity`). If the liquid
fugacity satisfies `df/dP = (V_L/(R T)) f` at every pressure, then
`f(P) = f(P_sat) · exp(V_L (P − P_sat)/(R T))`. -/
theorem poynting_unique {f : ℝ → ℝ} {VL R T : ℝ}
    (hf : ∀ P, HasDerivAt f (VL / (R * T) * f P) P) (Psat P : ℝ) :
    f P = f Psat * exp (VL * (P - Psat) / (R * T)) := by
  rw [const_coeff_unique hf Psat P]
  congr 2
  ring

/-- **Poynting correction, existence.** The spec's expression solves `df/dP = (V_L/(R T)) f`
and takes the value `f_sat` at `P = P_sat`. -/
theorem poynting_solves (fsat VL R T Psat P : ℝ) :
    HasDerivAt (fun p => fsat * exp (VL * (p - Psat) / (R * T)))
        (VL / (R * T) * (fsat * exp (VL * (P - Psat) / (R * T)))) P ∧
      fsat * exp (VL * (Psat - Psat) / (R * T)) = fsat := by
  refine ⟨?_, by simp⟩
  have h := const_coeff_solves (VL / (R * T)) fsat Psat P
  have e : ∀ p : ℝ, VL / (R * T) * (p - Psat) = VL * (p - Psat) / (R * T) := fun p => by ring
  simpa only [e] using h

/-! ## Krichevsky–Kasarnovsky -/

/-- **Krichevsky–Kasarnovsky solubility** (spec `krichevsky-kasarnovsky-solubility`). If
Henry's constant `H(P)` satisfies `dH/dP = (V/(R T)) H`, is non-zero at the solvent saturation
pressure `P_s`, and the dissolved mole fraction is `x = f/H(P)`, then
`x = f/H(P_s) · exp(−V (P − P_s)/(R T))`. -/
theorem krichevsky_kasarnovsky {H : ℝ → ℝ} {V R T f : ℝ}
    (hH : ∀ P, HasDerivAt H (V / (R * T) * H P) P) (Ps P : ℝ) :
    f / H P = f / H Ps * exp (-V * (P - Ps) / (R * T)) := by
  rw [const_coeff_unique hH Ps P]
  have e : -V * (P - Ps) / (R * T) = -(V / (R * T) * (P - Ps)) := by ring
  rw [e, exp_neg]
  have := exp_ne_zero (V / (R * T) * (P - Ps))
  by_cases h0 : H Ps = 0
  · simp [h0]
  · field_simp

/-! ## NASA enthalpy polynomial -/

/-- The spec's enthalpy `R (a₁T + a₂T²/2 + a₃T³/3 + a₄T⁴/4 + a₅T⁵/5 + a₆)`. -/
def nasaEnthalpy (R a1 a2 a3 a4 a5 a6 T : ℝ) : ℝ :=
  R * (a1 * T + a2 * T ^ 2 / 2 + a3 * T ^ 3 / 3 + a4 * T ^ 4 / 4 + a5 * T ^ 5 / 5 + a6)

/-- The NASA heat capacity `C_p = R (a₁ + a₂T + a₃T² + a₄T³ + a₅T⁴)`. -/
def nasaCp (R a1 a2 a3 a4 a5 T : ℝ) : ℝ :=
  R * (a1 + a2 * T + a3 * T ^ 2 + a4 * T ^ 3 + a5 * T ^ 4)

/-- `dH/dT = C_p` for the NASA polynomials (spec `nasa-polynomial-enthalpy`). -/
theorem hasDerivAt_nasaEnthalpy (R a1 a2 a3 a4 a5 a6 T : ℝ) :
    HasDerivAt (nasaEnthalpy R a1 a2 a3 a4 a5 a6) (nasaCp R a1 a2 a3 a4 a5 T) T := by
  have h1 := (hasDerivAt_id' T).const_mul a1
  have h2 := (((hasDerivAt_id' T).fun_pow 2).const_mul a2).div_const 2
  have h3 := (((hasDerivAt_id' T).fun_pow 3).const_mul a3).div_const 3
  have h4 := (((hasDerivAt_id' T).fun_pow 4).const_mul a4).div_const 4
  have h5 := (((hasDerivAt_id' T).fun_pow 5).const_mul a5).div_const 5
  have h := (((((h1.add h2).add h3).add h4).add h5).add_const a6).const_mul R
  refine HasDerivAt.congr_deriv (f := nasaEnthalpy R a1 a2 a3 a4 a5 a6) h ?_
  simp only [nasaCp, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
  ring

/-- The enthalpy constant: `H(0) = R a₆`. -/
theorem nasaEnthalpy_zero (R a1 a2 a3 a4 a5 a6 : ℝ) :
    nasaEnthalpy R a1 a2 a3 a4 a5 a6 0 = R * a6 := by
  simp [nasaEnthalpy]

/-- **Uniqueness.** Any enthalpy function with `dH/dT = C_p` everywhere and `H(0) = R a₆` is
the spec's polynomial. -/
theorem nasaEnthalpy_unique {H : ℝ → ℝ} {R a1 a2 a3 a4 a5 a6 : ℝ}
    (hH : ∀ T, HasDerivAt H (nasaCp R a1 a2 a3 a4 a5 T) T) (h0 : H 0 = R * a6) (T : ℝ) :
    H T = nasaEnthalpy R a1 a2 a3 a4 a5 a6 T := by
  have hd : ∀ x, HasDerivAt (fun x => H x - nasaEnthalpy R a1 a2 a3 a4 a5 a6 x) 0 x := by
    intro x
    have h := (hH x).sub (hasDerivAt_nasaEnthalpy R a1 a2 a3 a4 a5 a6 x)
    rw [sub_self] at h
    exact h
  have hconst := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) T 0
  simp only [h0, nasaEnthalpy_zero, sub_self] at hconst
  linarith

end Stoodfast.Fields.Thermodynamics.PressureCorrections

#print axioms Stoodfast.Fields.Thermodynamics.PressureCorrections.poynting_unique
#print axioms Stoodfast.Fields.Thermodynamics.PressureCorrections.poynting_solves
#print axioms Stoodfast.Fields.Thermodynamics.PressureCorrections.krichevsky_kasarnovsky
#print axioms Stoodfast.Fields.Thermodynamics.PressureCorrections.hasDerivAt_nasaEnthalpy
#print axioms Stoodfast.Fields.Thermodynamics.PressureCorrections.nasaEnthalpy_unique
