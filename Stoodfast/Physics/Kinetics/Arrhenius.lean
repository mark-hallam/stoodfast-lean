/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Kinetics.MassAction

/-!
# Physics layer · kinetics · the Arrhenius law

**Arrhenius law.** `k(T) = A · exp (−E_a / (R T))`, with pre-exponential factor `A > 0`,
activation energy `E_a`, gas constant `R` and absolute temperature `T`.

Sources:
* S. Arrhenius, *Z. Phys. Chem.* 4 (1889) 226–248.
* IUPAC Gold Book, entries "Arrhenius equation" and "activation energy": the activation energy
  is *defined* by `E_a = −R · d ln k / d (1/T)`.
* P. Atkins, J. de Paula and J. Keeler, *Atkins' Physical Chemistry*, 11th ed. (OUP, 2018),
  Topic 17D (to check).

**Honest status.** The Arrhenius law is an empirical law (with a statistical-mechanical
motivation in transition-state theory, not proved here). Lean proves its consistency: the
IUPAC defining relation `d ln k / d (1/T) = −E_a / R` holds exactly for it, the equivalent
form `d ln k / dT = E_a / (R T²)`, the two-temperature form, and the units.

## Main results

* `arrhenius_log`: `ln k = ln A − E_a/(R T)`.
* `arrhenius_dlnk_dinvT`: the IUPAC defining relation `d ln k / d (1/T) = −E_a / R`.
* `arrhenius_dlnk_dT`: the equivalent form `d ln k / dT = E_a / (R T²)`.
* `arrhenius_two_temperatures`: `ln (k₂/k₁) = −(E_a/R)(1/T₂ − 1/T₁)`.
* `arrhenius_activation_energy_from_two`: `E_a` recovered from rate constants at two
  temperatures.
* `dim_arrhenius_exponent`: `E_a/(R T)` is dimensionless.

## Assumptions

The law itself, with `A`, `E_a` independent of `T`.

## Not proved

Any microscopic derivation (collision or transition-state theory).
-/

noncomputable section

namespace Stoodfast.Physics.Kinetics

open Real

/-- **Arrhenius law** `k = A exp (−E_a/(R T))` (Arrhenius 1889; IUPAC Gold Book). -/
def arrhenius (A Ea R T : ℝ) : ℝ := A * exp (-Ea / (R * T))

/-- The Arrhenius rate constant is positive when `A > 0`. -/
theorem arrhenius_pos {A Ea R T : ℝ} (hA : 0 < A) : 0 < arrhenius A Ea R T :=
  mul_pos hA (exp_pos _)

/-- `ln k = ln A − E_a / (R T)`. -/
theorem arrhenius_log {A Ea R T : ℝ} (hA : 0 < A) :
    log (arrhenius A Ea R T) = log A - Ea / (R * T) := by
  unfold arrhenius
  rw [log_mul hA.ne' (exp_pos _).ne', log_exp]; ring

/-- **The IUPAC defining relation** `d ln k / d (1/T) = −E_a / R`: as a function of the
reciprocal temperature `u = 1/T > 0`, `ln k` has slope exactly `−E_a/R`. -/
theorem arrhenius_dlnk_dinvT {A Ea R u : ℝ} (hA : 0 < A) (hR : R ≠ 0) (hu : 0 < u) :
    HasDerivAt (fun u => log (arrhenius A Ea R (1 / u))) (-Ea / R) u := by
  have hlin : HasDerivAt (fun u => log A - Ea / R * u) (-Ea / R) u := by
    have := ((hasDerivAt_id' u).const_mul (Ea / R)).const_sub (log A)
    convert this using 1; ring
  apply hlin.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hu] with v hv
  rw [arrhenius_log hA]
  field_simp

/-- Equivalent form `d ln k / dT = E_a / (R T²)`. -/
theorem arrhenius_dlnk_dT {A Ea R T : ℝ} (hA : 0 < A) (hR : R ≠ 0) (hT : 0 < T) :
    HasDerivAt (fun T => log (arrhenius A Ea R T)) (Ea / (R * T ^ 2)) T := by
  have h : HasDerivAt (fun T => log A - Ea / R * T⁻¹) (-(Ea / R) * (-(T ^ 2)⁻¹)) T := by
    have := ((hasDerivAt_inv hT.ne').const_mul (Ea / R)).const_sub (log A)
    convert this using 1; ring
  convert h.congr_of_eventuallyEq ?_ using 1
  · field_simp
  · filter_upwards [lt_mem_nhds hT] with v hv
    rw [arrhenius_log hA]
    field_simp

/-- **Two-temperature form** `ln (k₂/k₁) = −(E_a/R)(1/T₂ − 1/T₁)`. -/
theorem arrhenius_two_temperatures {A Ea R T₁ T₂ : ℝ} (hA : 0 < A) (hR : R ≠ 0)
    (h1 : T₁ ≠ 0) (h2 : T₂ ≠ 0) :
    log (arrhenius A Ea R T₂ / arrhenius A Ea R T₁) = -(Ea / R) * (1 / T₂ - 1 / T₁) := by
  rw [log_div (arrhenius_pos hA).ne' (arrhenius_pos hA).ne', arrhenius_log hA, arrhenius_log hA]
  field_simp
  ring

/-- The activation energy recovered from rate constants at two temperatures. -/
theorem arrhenius_activation_energy_from_two {A Ea R T₁ T₂ : ℝ} (hA : 0 < A) (hR : R ≠ 0)
    (h1 : T₁ ≠ 0) (h2 : T₂ ≠ 0) (h12 : 1 / T₂ - 1 / T₁ ≠ 0) :
    Ea = -R * log (arrhenius A Ea R T₂ / arrhenius A Ea R T₁) / (1 / T₂ - 1 / T₁) := by
  rw [arrhenius_two_temperatures hA hR h1 h2, eq_div_iff h12]
  field_simp

/-! ## Units -/

open Dim

/-- The Arrhenius exponent `E_a/(R T)` is dimensionless (J mol⁻¹ over J K⁻¹ mol⁻¹ · K). -/
theorem dim_arrhenius_exponent : molarEnergy / (molarEntropy * Θ) = 1 :=
  div_RT_eq_one_iff.2 rfl

end Stoodfast.Physics.Kinetics

end

#print axioms Stoodfast.Physics.Kinetics.arrhenius_dlnk_dinvT
#print axioms Stoodfast.Physics.Kinetics.arrhenius_dlnk_dT
#print axioms Stoodfast.Physics.Kinetics.arrhenius_two_temperatures
#print axioms Stoodfast.Physics.Kinetics.arrhenius_activation_energy_from_two
