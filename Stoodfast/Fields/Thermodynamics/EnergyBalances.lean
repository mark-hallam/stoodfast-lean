/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · thermodynamics · closed forms that follow from one balance

Five library formulas, each the exact solution of a single stated balance or the evaluation
of a single stated integral.

## Main results

* `contact_temperature`: continuity of the conduction flux at the interface of two
  semi-infinite solids gives the effusivity-weighted mean
  (spec `contact-temperature-semi-infinite-solids`); `contact_temperature_equal_effusivity`:
  equal effusivities give the arithmetic mean (a spec limit).
* `rigid_tank_filling`: the energy balance `m c_v T₂ = m c_p T_line − Q` with the ideal-gas
  mass gives `T₂ = γ T_line/(1 + (γ − 1) Q/(P₂ V))` (spec `rigid-tank-filling-temperature`);
  `rigid_tank_adiabatic`: `Q = 0` gives `γ T_line` (a spec limit).
* `thermocouple_gas_temperature`: the bead balance `h (T_g − T_b) = ε σ (T_b⁴ − T_w⁴)` gives
  `T_g = T_b + ε σ (T_b⁴ − T_w⁴)/h` (spec `thermocouple-radiation-error`);
  `tendsto_thermocouple_strong_convection`: `T_g → T_b` as `h → ∞` (a spec limit).
* `tendsto_sphere_flux_long_time`: `k ΔT/a · (1 + a/√(π α t)) → k ΔT/a` as `t → ∞`
  (spec `transient-sphere-heat-loss-infinite-medium`, long-time limit).
* `squareWell_virial`: `B = −2π N_A ∫ f(r) r² dr` with the square-well Mayer function gives
  `(2π N_A σ³/3)(1 − (λ³ − 1)(e^{ε/kT} − 1))` (spec `square-well-second-virial-coefficient`);
  `squareWell_hard_sphere`: `λ = 1` gives the hard-sphere value (a spec limit).

## Assumptions

Contact temperature: each solid's surface flux is `e (T_i − T_s)/√(π t)` with effusivity
`e = √(k ρ c)` (the error-function solution for a semi-infinite solid whose surface is held
at `T_s`). Tank: ideal gas with constant `c_p = γ R_s/(γ − 1)` and `c_v = R_s/(γ − 1)`, tank
initially empty, uniform final state, negligible kinetic and potential energy. Thermocouple:
steady bead, grey emission to large surroundings. Square well: the Mayer function is `−1`
inside the core, `e^{ε/kT} − 1` in the well and `0` outside, so the integral is the sum of the
two finite pieces written in the statement.

## Not proved

The error-function conduction solution; the unsteady-flow energy equation; the statistical
mechanics behind `B = −2π N_A ∫ f r² dr`; the short-time limit of the sphere flux.
-/

noncomputable section

namespace Stoodfast.Fields.Thermodynamics.EnergyBalances

open Real Filter Topology

/-! ## Contact temperature of two semi-infinite solids -/

/-- **Contact temperature** (spec `contact-temperature-semi-infinite-solids`). If the flux
leaving solid 1, `√(k₁ρ₁c₁)(T₁ − T_s)/√(π t)`, equals the flux entering solid 2,
`√(k₂ρ₂c₂)(T_s − T₂)/√(π t)`, at some time `t > 0`, then the interface temperature is the
effusivity-weighted mean, independent of `t`. -/
theorem contact_temperature {k1 rho1 c1 T1 k2 rho2 c2 T2 Ts t : ℝ} (ht : 0 < t)
    (he : 0 < √(k1 * rho1 * c1) + √(k2 * rho2 * c2))
    (hflux : √(k1 * rho1 * c1) * (T1 - Ts) / √(π * t) =
      √(k2 * rho2 * c2) * (Ts - T2) / √(π * t)) :
    Ts = (√(k1 * rho1 * c1) * T1 + √(k2 * rho2 * c2) * T2) /
      (√(k1 * rho1 * c1) + √(k2 * rho2 * c2)) := by
  have hs : 0 < √(π * t) := sqrt_pos.mpr (mul_pos pi_pos ht)
  rw [div_left_inj₀ hs.ne'] at hflux
  rw [eq_div_iff he.ne']
  linear_combination -hflux

/-- Spec limit "equal effusivities": the contact temperature is the arithmetic mean. -/
theorem contact_temperature_equal_effusivity {e T1 T2 : ℝ} (he : e ≠ 0) :
    (e * T1 + e * T2) / (e + e) = (T1 + T2) / 2 := by
  field_simp
  ring

/-! ## Filling an evacuated rigid tank -/

/-- **Final temperature of a filled tank** (spec `rigid-tank-filling-temperature`). The
energy balance for a tank that starts empty, `m c_v T₂ = m c_p T_line − Q`, with the ideal-gas
mass `m = P₂ V/(R_s T₂)` and `c_v = R_s/(γ − 1)`, `c_p = γ R_s/(γ − 1)`, gives
`T₂ = γ T_line/(1 + (γ − 1) Q/(P₂ V))`. -/
theorem rigid_tank_filling {m cv cp Rs gam Tline T2 P2 V Q : ℝ} (hRs : 0 < Rs) (hgam : 1 < gam)
    (hPV : 0 < P2 * V) (hT2 : 0 < T2) (hTl : 0 < Tline)
    (hm : m = P2 * V / (Rs * T2)) (hcv : cv = Rs / (gam - 1)) (hcp : cp = gam * Rs / (gam - 1))
    (hbalance : m * cv * T2 = m * cp * Tline - Q) :
    T2 = gam * Tline / (1 + (gam - 1) * Q / (P2 * V)) := by
  have hg : 0 < gam - 1 := by linarith
  have hP : P2 ≠ 0 := left_ne_zero_of_mul hPV.ne'
  have hV : V ≠ 0 := right_ne_zero_of_mul hPV.ne'
  rw [hm, hcv, hcp] at hbalance
  have h1 : P2 * V * T2 = P2 * V * gam * Tline - Q * (gam - 1) * T2 := by
    field_simp at hbalance
    linear_combination hbalance
  have h2 : 0 < P2 * V + (gam - 1) * Q := by
    have : 0 < (P2 * V + (gam - 1) * Q) * T2 := by
      have : (P2 * V + (gam - 1) * Q) * T2 = P2 * V * gam * Tline := by linear_combination h1
      rw [this]
      positivity
    exact pos_of_mul_pos_left this hT2.le
  have h3 : 1 + (gam - 1) * Q / (P2 * V) = (P2 * V + (gam - 1) * Q) / (P2 * V) := by
    field_simp
  rw [h3, eq_div_iff (div_pos h2 hPV).ne']
  field_simp
  linear_combination h1

/-- Spec limit "adiabatic filling": with `Q = 0` the final temperature is `γ T_line`. -/
theorem rigid_tank_adiabatic (gam Tline P2 V : ℝ) :
    gam * Tline / (1 + (gam - 1) * 0 / (P2 * V)) = gam * Tline := by
  simp

/-! ## Radiation error of a bare thermocouple -/

/-- **Gas temperature from a bare thermocouple reading** (spec
`thermocouple-radiation-error`). The steady bead balance
`h (T_g − T_b) = ε σ (T_b⁴ − T_w⁴)` is linear in `T_g`. -/
theorem thermocouple_gas_temperature {h eps sigma Tg Tb Tw : ℝ} (hh : h ≠ 0)
    (hbalance : h * (Tg - Tb) = eps * sigma * (Tb ^ 4 - Tw ^ 4)) :
    Tg = Tb + eps * sigma * (Tb ^ 4 - Tw ^ 4) / h := by
  field_simp
  linear_combination hbalance

/-- Spec limit "very strong convection": the correction vanishes as `h → ∞`. -/
theorem tendsto_thermocouple_strong_convection (eps sigma Tb Tw : ℝ) :
    Tendsto (fun h : ℝ => Tb + eps * sigma * (Tb ^ 4 - Tw ^ 4) / h) atTop (𝓝 Tb) := by
  have h : Tendsto (fun h : ℝ => eps * sigma * (Tb ^ 4 - Tw ^ 4) / h) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa using (tendsto_const_nhds (x := Tb)).add h

/-! ## Sphere suddenly heated in an infinite medium -/

/-- Spec limit "long time" of `transient-sphere-heat-loss-infinite-medium`: the surface flux
`k ΔT/a · (1 + a/√(π α t))` tends to the steady value `k ΔT/a` (Nusselt number 2) as
`t → ∞`. -/
theorem tendsto_sphere_flux_long_time (k dT a : ℝ) {alpha : ℝ} (halpha : 0 < alpha) :
    Tendsto (fun t : ℝ => k * dT / a * (1 + a / √(π * alpha * t))) atTop (𝓝 (k * dT / a)) := by
  have h1 : Tendsto (fun t : ℝ => π * alpha * t) atTop atTop :=
    tendsto_id.const_mul_atTop (mul_pos pi_pos halpha)
  have h2 : Tendsto (fun t : ℝ => a / √(π * alpha * t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp h1)
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h2).const_mul (k * dT / a)

/-! ## Second virial coefficient of the square-well potential -/

/-- **Square-well second virial coefficient** (spec `square-well-second-virial-coefficient`).
`B = −2π N_A ∫₀^∞ f(r) r² dr` with Mayer function `f = −1` for `r < σ`, `f = e^{ε/kT} − 1` for
`σ < r < λσ` and `f = 0` beyond: the two finite pieces integrate to
`(2π N_A σ³/3)(1 − (λ³ − 1)(e^{ε/kT} − 1))`. Here `epsk` is `ε/k_B`. -/
theorem squareWell_virial (NA sigma lam epsk T : ℝ) :
    -2 * π * NA * ((∫ r in (0 : ℝ)..sigma, (-1 : ℝ) * r ^ 2) +
        ∫ r in sigma..lam * sigma, (exp (epsk / T) - 1) * r ^ 2) =
      2 * π * NA * sigma ^ 3 / 3 * (1 - (lam ^ 3 - 1) * (exp (epsk / T) - 1)) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_pow]
  norm_num
  ring

/-- Spec limit "vanishing well width": at `λ = 1` the square-well value is the hard-sphere
second virial coefficient `2π N_A σ³/3`. -/
theorem squareWell_hard_sphere (NA sigma epsk T : ℝ) :
    2 * π * NA * sigma ^ 3 / 3 * (1 - ((1 : ℝ) ^ 3 - 1) * (exp (epsk / T) - 1)) =
      2 * π * NA * sigma ^ 3 / 3 := by
  ring

end Stoodfast.Fields.Thermodynamics.EnergyBalances

#print axioms Stoodfast.Fields.Thermodynamics.EnergyBalances.contact_temperature
#print axioms Stoodfast.Fields.Thermodynamics.EnergyBalances.rigid_tank_filling
#print axioms Stoodfast.Fields.Thermodynamics.EnergyBalances.thermocouple_gas_temperature
#print axioms
  Stoodfast.Fields.Thermodynamics.EnergyBalances.tendsto_thermocouple_strong_convection
#print axioms Stoodfast.Fields.Thermodynamics.EnergyBalances.tendsto_sphere_flux_long_time
#print axioms Stoodfast.Fields.Thermodynamics.EnergyBalances.squareWell_virial
