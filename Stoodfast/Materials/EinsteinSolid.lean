/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.StatMech.Oscillator

/-!
# Materials · heat capacity of an Einstein solid (through the physics layer)

A crystal is modelled as `3N` independent quantum harmonic oscillators sharing one angular
frequency `ω` (Einstein 1907). For one mole (`N = N_A`)

  `C_V = 3R (Θ_E/T)² e^{Θ_E/T} / (e^{Θ_E/T} − 1)²`,  `Θ_E = ħω/k`, `R = N_A k`.

This file derives that formula from the canonical ensemble of
`Stoodfast/Physics/StatMech/Canonical.lean` and the oscillator of `Oscillator.lean` (the
earlier stand-alone feasibility file `Stoodfast/Feasibility/Materials.lean` defined
`U = −∂ ln Z/∂β`; here `U` is the Boltzmann-weighted average, and `U = −∂ ln Z/∂β` is a
theorem of the physics layer).

## Main results

No `sorry`, no new axioms.

* `hasDerivAt_molarEnergy`, `heatCapacity_eq`: `d/dT [3 N_A U_osc(β = 1/(kT))]` is the
  spec's expression `3R (Θ_E/T)² exp(Θ_E/T)/(exp(Θ_E/T) − 1)²` with `R = N_A k`,
  `Θ_E = ħω/k`.
* `dulong_petit`: `C_V → 3R` as `T → ∞` (spec limit 1).
* `low_temperature`: `C_V ÷ (3R (Θ_E/T)² exp(−Θ_E/T)) → 1` as `T → 0⁺` (spec limit 2,
  exponential freeze-out).
* `dim_cv`: the formula has the dimension of `R` (J K⁻¹ mol⁻¹).

## Assumptions

As definitions: the Einstein model (3 N_A identical independent oscillators per
mole); `C_V = dU/dT` at fixed `ω`; the canonical ensemble at `β = 1/(kT)`.

## Not proved

That a real crystal follows the model (it does not at low temperature, where
the Debye `T³` law holds; see `Debye.lean`).

## References

A. Einstein, *Ann. Phys.* 22, 180 (1907); C. Kittel, *Introduction to Solid State
Physics*, 8th ed. (2005), ch. 5 (Einstein model) — section to check.
-/

noncomputable section

namespace Stoodfast.Materials.EinsteinSolid

open Real Filter Topology Set Stoodfast.Physics.StatMech Stoodfast.Physics.StatMech.Oscillator

/-- Molar internal energy of an Einstein solid: `3 N_A` canonical oscillators of quantum
`ε = ħω` at `β = 1/(kT)`. -/
def molarEnergy (NA k ε T : ℝ) : ℝ := 3 * NA * meanEnergy (level ε) (1 / (k * T))

/-- Molar heat capacity at constant volume, `C_V = dU/dT`. -/
def heatCapacity (NA k ε T : ℝ) : ℝ := deriv (molarEnergy NA k ε) T

/-- The spec's expression `3R (Θ_E/T)² exp(Θ_E/T)/(exp(Θ_E/T) − 1)²`. -/
def einsteinCv (R Theta_E T : ℝ) : ℝ :=
  3 * R * (Theta_E / T) ^ 2 * exp (Theta_E / T) / (exp (Theta_E / T) - 1) ^ 2

/-- The molar energy has derivative `3R (Θ_E/T)² e^{Θ_E/T}/(e^{Θ_E/T} − 1)²` in `T`, with
`R = N_A k`, `Θ_E = ε/k` (for `k, T, ε > 0`). -/
theorem hasDerivAt_molarEnergy {NA k ε T : ℝ} (hk : 0 < k) (hT : 0 < T) (hε : 0 < ε) :
    HasDerivAt (molarEnergy NA k ε) (einsteinCv (NA * k) (ε / k) T) T := by
  have h := (hasDerivAt_meanEnergy_T hε hk hT).const_mul (3 * NA)
  refine h.congr_deriv ?_
  have harg : ε / (k * T) = ε / k / T := by field_simp
  rw [einsteinFn, einsteinCv, harg]
  ring

/-- **Einstein heat capacity, derived**: `C_V = 3R (Θ_E/T)² e^{Θ_E/T}/(e^{Θ_E/T} − 1)²` with
`R = N_A k`, `Θ_E = ε/k = ħω/k`. -/
theorem heatCapacity_eq {NA k ε T : ℝ} (hk : 0 < k) (hT : 0 < T) (hε : 0 < ε) :
    heatCapacity NA k ε T = einsteinCv (NA * k) (ε / k) T :=
  (hasDerivAt_molarEnergy hk hT hε).deriv

/-- **Dulong–Petit**: `C_V → 3R` as `T → ∞`. -/
theorem dulong_petit (R : ℝ) {Theta_E : ℝ} (hΘ : 0 < Theta_E) :
    Tendsto (fun T => einsteinCv R Theta_E T) atTop (𝓝 (3 * R)) := by
  have hx : Tendsto (fun T : ℝ => Theta_E / T) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with T hT
    exact (div_pos hΘ hT).ne'
  have := (tendsto_einsteinFn_zero.comp hx).const_mul (3 * R)
  rw [mul_one] at this
  refine this.congr (fun T => ?_)
  simp only [Function.comp, einsteinCv, einsteinFn]
  ring

/-- **Low temperature (exponential freeze-out)**:
`C_V ÷ (3R (Θ_E/T)² exp(−Θ_E/T)) → 1` as `T → 0⁺`. -/
theorem low_temperature {R Theta_E : ℝ} (hR : R ≠ 0) (hΘ : 0 < Theta_E) :
    Tendsto (fun T => einsteinCv R Theta_E T /
      (3 * R * (Theta_E / T) ^ 2 * exp (-(Theta_E / T)))) (𝓝[>] 0) (𝓝 1) := by
  have hx : Tendsto (fun T : ℝ => Theta_E / T) (𝓝[>] 0) atTop := by
    have := tendsto_inv_nhdsGT_zero.const_mul_atTop hΘ
    exact this.congr fun T => by rw [div_eq_mul_inv]
  refine (einsteinFn_div_tendsto_atTop.comp hx).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT0 : (T : ℝ) ≠ 0 := ne_of_gt hT
  have hx0 : Theta_E / T ≠ 0 := div_ne_zero hΘ.ne' hT0
  simp only [Function.comp, einsteinCv, einsteinFn]
  have h1 := exp_pos (-(Theta_E / T))
  field_simp

/-- The derived heat capacity itself tends to `3 N_A k` (Dulong–Petit). -/
theorem heatCapacity_tendsto {NA k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) :
    Tendsto (heatCapacity NA k ε) atTop (𝓝 (3 * (NA * k))) := by
  refine (dulong_petit (NA * k) (div_pos hε hk)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  exact (heatCapacity_eq hk hT hε).symm

open Dim in
/-- `R x² eˣ/(eˣ − 1)²` with `x = Θ_E/T` dimensionless has the dimension of `R`. -/
theorem dim_cv : molarEntropy * (Θ / Θ) ^ (2 : ℤ) = molarEntropy := by dim_eq

end Stoodfast.Materials.EinsteinSolid

end

#print axioms Stoodfast.Materials.EinsteinSolid.heatCapacity_eq
#print axioms Stoodfast.Materials.EinsteinSolid.dulong_petit
#print axioms Stoodfast.Materials.EinsteinSolid.low_temperature
#print axioms Stoodfast.Materials.EinsteinSolid.heatCapacity_tendsto
