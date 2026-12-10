/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.StatMech.FermiDiracLimits
import Stoodfast.Transport.Thermoelectrics

/-!
# Transport layer · non-degenerate limits of the thermoelectric formulas

These are the "non-degenerate semiconductor" limits stated in the Stoodfast specs, proved
from the physics layer's Fermi–Dirac limit theorems (`FermiDiracLimits.lean`) through the
transport layer's formulas (`Thermoelectrics.lean`).

## Main results

* `pisarenko_nondegenerate`: spec `pisarenko`, limit "non-degenerate (Pisarenko)":
  `S − (k_B/e)(2 − ln(n/N_c)) → 0` as `η → −∞` (the classical Pisarenko relation,
  N. Pisarenko 1940; see also G. J. Snyder and E. S. Toberer, *Nature Mater.* 7, 105 (2008)).
* `lorenz_acoustic_nondegenerate`, `lorenz_polar_nondegenerate`,
  `lorenz_impurity_nondegenerate`: the three Lorenz-number limits `2, 3, 4 × (k_B/e)²` in
  physical units.
* `einstein_nondegenerate`: spec `einstein-relation`: `D/μ → k_B T/e`.
* `hall_factor_limits`: spec `hall-factor`: the non-degenerate value `3π/8` and the metal
  value `1` of the acoustic-scattering Hall factor.

## Not proved

Not proved here: the degenerate ("metal", Sommerfeld) limits, which need the `π²/6`
term of the Fermi–Dirac integrals.
-/

noncomputable section

namespace Stoodfast.Transport.ThermoelectricLimits

open Real Filter Topology Stoodfast.Physics.FermiDirac Stoodfast.Transport
  Stoodfast.Transport.Thermoelectrics

/-- `ln((2/√π) F_{1/2}(η)) − η → 0` as `η → −∞`: the reduced density is `e^η` to leading
order. -/
theorem log_density_sub_eta_tendsto :
    Tendsto (fun η => log (2 / √π * fermi (1 / 2) η) - η) atBot (𝓝 0) := by
  have h := (fermi_div_exp_tendsto_atBot (1 / 2) (by norm_num)).const_mul (2 / √π)
  rw [gamma_half_add_one] at h
  have hpi : (2 / √π) * (√π / 2) = 1 := by
    have : √π ≠ 0 := by positivity
    field_simp
  rw [hpi] at h
  have hl := (continuousAt_log one_ne_zero).tendsto.comp h
  rw [log_one] at hl
  refine hl.congr fun η => ?_
  have hF := fermi_pos (1 / 2) η (by norm_num)
  simp only [Function.comp]
  rw [show 2 / √π * (fermi (1 / 2) η / exp η) = (2 / √π * fermi (1 / 2) η) / exp η by ring,
    log_div (by positivity) (exp_pos η).ne', log_exp]

/-- **Pisarenko relation (non-degenerate limit), spec `pisarenko`.** With
`n = N_c (2/√π) F_{1/2}(η)` and acoustic-phonon scattering,
`S − (k_B/e)(2 − ln(n/N_c)) → 0` as `η → −∞`. -/
theorem pisarenko_nondegenerate (kB e Nc : ℝ) (hNc : 0 < Nc) :
    Tendsto (fun η => seebeck kB e 1 η - kB / e * (2 - log (carrierDensity Nc η / Nc)))
      atBot (𝓝 0) := by
  have h1 := seebeck_ratio_tendsto_atBot
  have h2 := log_density_sub_eta_tendsto
  have h := ((h1.sub_const 2).add h2).const_mul (kB / e)
  rw [sub_self, zero_add, mul_zero] at h
  refine h.congr fun η => ?_
  rw [spec_pisarenko_target, carrierDensity]
  rw [show Nc * 2 / √π * fermi (1 / 2) η / Nc = 2 / √π * fermi (1 / 2) η by field_simp]
  ring

/-- Spec `lorenz-seebeck`, non-degenerate limit: `L → 2 (k_B/e)²`. -/
theorem lorenz_acoustic_nondegenerate (kB e : ℝ) :
    Tendsto (fun η => lorenz kB e 1 η) atBot (𝓝 (2 * (kB / e) ^ 2)) := by
  have h := lorenz_acoustic_tendsto_atBot.const_mul ((kB / e) ^ 2)
  rw [mul_comm] at h
  refine h.congr fun η => ?_
  rw [spec_lorenz_seebeck_target]; ring

/-- Spec `lorenz-polar`, non-degenerate limit: `L → 3 (k_B/e)²`. -/
theorem lorenz_polar_nondegenerate (kB e : ℝ) :
    Tendsto (fun η => lorenz kB e 2 η) atBot (𝓝 (3 * (kB / e) ^ 2)) := by
  have h := lorenz_r1_tendsto_atBot.const_mul ((kB / e) ^ 2)
  rw [mul_comm] at h
  refine h.congr fun η => ?_
  rw [spec_lorenz_polar_target]; ring

/-- Spec `lorenz-impurity`, non-degenerate limit: `L → 4 (k_B/e)²`. -/
theorem lorenz_impurity_nondegenerate (kB e : ℝ) :
    Tendsto (fun η => lorenz kB e 3 η) atBot (𝓝 (4 * (kB / e) ^ 2)) := by
  have h := lorenz_r2_tendsto_atBot.const_mul ((kB / e) ^ 2)
  rw [mul_comm] at h
  refine h.congr fun η => ?_
  rw [spec_lorenz_impurity_target]; ring

/-- Spec `einstein-relation`, non-degenerate limit:
`(k_B T/e) · 2 F_{1/2}/F_{−1/2} → k_B T/e` as `η → −∞`. -/
theorem einstein_nondegenerate (kB T e : ℝ) :
    Tendsto (fun η => kB * T / e * 2 * fermi (1 / 2) η / fermi (-1 / 2) η) atBot
      (𝓝 (kB * T / e)) := by
  have h := einstein_ratio_tendsto_atBot.const_mul (kB * T / e)
  rw [mul_one] at h
  refine h.congr fun η => ?_
  ring

/-- Spec `hall-factor`: the non-degenerate value `3π/8` and the metal value `1`. -/
theorem hall_factor_limits :
    Tendsto (fun η => hallFactor (-1 / 2) η) atBot (𝓝 (3 * π / 8)) ∧
      Tendsto (fun η => hallFactor (-1 / 2) η) atTop (𝓝 1) := by
  constructor
  · exact hall_factor_tendsto_atBot.congr fun η => (hallFactor_eq η).symm
  · exact hall_factor_tendsto_atTop.congr fun η => (hallFactor_eq η).symm

end Stoodfast.Transport.ThermoelectricLimits

end

#print axioms Stoodfast.Transport.ThermoelectricLimits.pisarenko_nondegenerate
#print axioms Stoodfast.Transport.ThermoelectricLimits.lorenz_impurity_nondegenerate
#print axioms Stoodfast.Transport.ThermoelectricLimits.hall_factor_limits
