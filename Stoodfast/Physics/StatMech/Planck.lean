/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.StatMech.Oscillator

/-!
# Physics layer · statistical mechanics · Planck's radiation law

Black-body radiation in a cavity is a gas of electromagnetic modes, each a quantum harmonic
oscillator of quantum `hν`. Multiplying the number of modes per unit volume per unit
frequency by the mean thermal energy of one mode gives Planck's law.

## Main results

No `sorry`, no new axioms.

* `thermalEnergy_eq`: the mean energy of one mode above its zero point,
  `U_osc − hν/2` (with `U_osc` the canonical mean energy of `Oscillator.lean`), is
  `hν/(e^{hν/(kT)} − 1)`.
* `energyDensity_eq`: the spectral energy density `u_ν = (8πν²/c³) · hν/(e^{hν/kT} − 1)`.
* `radiance_eq`: the spectral radiance `B_ν = (c/4π) u_ν = 2hν³/c² / (e^{hν/(kT)} − 1)`
  (Planck's law, the `thermodynamics/blackbody` spec, exactly).
* `rayleigh_jeans`: `B_ν / (2ν²kT/c²) → 1` as `ν → 0⁺` (Rayleigh–Jeans).
* `wien`: `B_ν / (2hν³/c² · e^{−hν/(kT)}) → 1` as `ν → ∞` (Wien).
* `dim_radiance`: `2hν³/c²` has the dimension of a spectral radiance (J m⁻², i.e.
  W m⁻² Hz⁻¹ sr⁻¹).

## Assumptions

As definitions, never axioms:

* The mode density `8πν²/c³` per unit volume per unit frequency (two polarisations times
  `4πν²/c³`), taken as a cited definition (Rayleigh 1900, Jeans 1905; Kittel & Kroemer
  ch. 4); the counting of standing waves in a box that produces it is NOT proved here.
* Each mode is an independent harmonic oscillator in the canonical ensemble; the
  zero-point energy is not radiated (it is subtracted).
* Isotropic radiation: radiance `B_ν = c u_ν / (4π)` (definition; Rybicki & Lightman §1.3).

## Not proved

The mode-counting itself (density of states of the wave equation);
that real bodies are black.

## References

* M. Planck, *Ann. Phys.* 4, 553 (1901).
* C. Kittel and H. Kroemer, *Thermal Physics*, 2nd ed. (1980), ch. 4 (Planck distribution,
  mode counting, energy density) — equation numbers to check.
* G. B. Rybicki and A. P. Lightman, *Radiative Processes in Astrophysics* (1979), §1.3 and
  §1.5 (energy density and specific intensity; Planck, Rayleigh–Jeans and Wien laws).
-/

noncomputable section

namespace Stoodfast.Physics.StatMech.Planck

open Real Filter Topology Set Stoodfast.Physics.StatMech Stoodfast.Physics.StatMech.Oscillator

/-- Number of electromagnetic modes per unit volume per unit frequency in a cavity, two
polarisations: `8πν²/c³` (cited definition; Kittel & Kroemer ch. 4). -/
def modeDensity (c ν : ℝ) : ℝ := 8 * π * ν ^ 2 / c ^ 3

/-- Mean thermal energy of a mode of frequency `ν` above its zero point: the canonical mean
energy of an oscillator with quantum `hν` at `β = 1/(kT)`, minus `hν/2`. -/
def thermalEnergy (h k ν T : ℝ) : ℝ := meanEnergy (level (h * ν)) (1 / (k * T)) - h * ν / 2

/-- Spectral energy density `u_ν` = modes per volume per frequency × energy per mode. -/
def energyDensity (h c k ν T : ℝ) : ℝ := modeDensity c ν * thermalEnergy h k ν T

/-- Spectral radiance of isotropic radiation, `B_ν = c u_ν/(4π)`. -/
def radiance (h c k ν T : ℝ) : ℝ := c / (4 * π) * energyDensity h c k ν T

/-- The mean thermal energy of one mode above its zero point is `hν/(e^{hν/(kT)} − 1)`. -/
theorem thermalEnergy_eq {h k ν T : ℝ} (hh : 0 < h) (hk : 0 < k) (hν : 0 < ν) (hT : 0 < T) :
    thermalEnergy h k ν T = h * ν / (exp (h * ν / (k * T)) - 1) := by
  have hβ : 0 < 1 / (k * T) := by positivity
  rw [thermalEnergy, meanEnergy_eq hβ (by positivity), planckOcc]
  have : 1 / (k * T) * (h * ν) = h * ν / (k * T) := by ring
  rw [this]; ring

/-- The spectral energy density is `u_ν = 8πhν³/c³ / (e^{hν/(kT)} − 1)`. -/
theorem energyDensity_eq {h c k ν T : ℝ} (hh : 0 < h) (hk : 0 < k) (hν : 0 < ν)
    (hT : 0 < T) :
    energyDensity h c k ν T = 8 * π * h * ν ^ 3 / c ^ 3 / (exp (h * ν / (k * T)) - 1) := by
  rw [energyDensity, thermalEnergy_eq hh hk hν hT, modeDensity]
  ring

/-- **Planck's law** (the `thermodynamics/blackbody` spec):
`B_ν = 2hν³/c² / (exp(hν/(k_B T)) − 1)`. -/
theorem radiance_eq {h c k ν T : ℝ} (hc : 0 < c) (hh : 0 < h) (hk : 0 < k) (hν : 0 < ν)
    (hT : 0 < T) :
    radiance h c k ν T = 2 * h * ν ^ 3 / c ^ 2 / (exp (h * ν / (k * T)) - 1) := by
  rw [radiance, energyDensity_eq hh hk hν hT]
  have : π ≠ 0 := pi_ne_zero
  field_simp
  ring

/-- **Rayleigh–Jeans limit**: `B_ν / (2ν²k_BT/c²) → 1` as `ν → 0⁺`. -/
theorem rayleigh_jeans {h c k T : ℝ} (hc : 0 < c) (hh : 0 < h) (hk : 0 < k) (hT : 0 < T) :
    Tendsto (fun ν => radiance h c k ν T / (2 * ν ^ 2 * k * T / c ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  have hx : Tendsto (fun ν : ℝ => h * ν / (k * T)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ν : ℝ => h * ν / (k * T)) (𝓝 0) (𝓝 (h * 0 / (k * T))) :=
        ((continuous_const.mul continuous_id).div_const _).tendsto 0
      rw [mul_zero, zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ν hν
      exact (div_pos (mul_pos hh hν) (by positivity)).ne'
  refine (mul_planckOcc_tendsto_zero.comp hx).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ν hν
  have hν' : (0 : ℝ) < ν := hν
  rw [Function.comp, radiance_eq hc hh hk hν' hT, planckOcc]
  have := exp_sub_one_pos (div_pos (mul_pos hh hν') (mul_pos hk hT))
  field_simp

/-- **Wien limit**: `B_ν / (2hν³/c² · exp(−hν/(k_BT))) → 1` as `ν → ∞`. -/
theorem wien {h c k T : ℝ} (hc : 0 < c) (hh : 0 < h) (hk : 0 < k) (hT : 0 < T) :
    Tendsto (fun ν => radiance h c k ν T / (2 * h * ν ^ 3 / c ^ 2 * exp (-(h * ν / (k * T)))))
      atTop (𝓝 1) := by
  have hx : Tendsto (fun ν : ℝ => h * ν / (k * T)) atTop atTop :=
    (tendsto_id.const_mul_atTop (mul_pos hh (by positivity : 0 < 1 / (k * T)))).congr
      fun ν => by simp only [id]; field_simp
  refine (planckOcc_div_tendsto_atTop.comp hx).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ν hν
  rw [Function.comp, radiance_eq hc hh hk hν hT, planckOcc]
  have := exp_sub_one_pos (div_pos (mul_pos hh hν) (mul_pos hk hT))
  have := exp_pos (-(h * ν / (k * T)))
  field_simp

open Dim in
/-- `2hν³/c²` has the dimension of spectral radiance, J m⁻² (= W m⁻² Hz⁻¹ sr⁻¹). -/
theorem dim_radiance :
    SI.dim_h * frequency ^ (3 : ℤ) / velocity ^ (2 : ℤ) = energy / L ^ (2 : ℤ) := by
  dim_eq

open Dim in
/-- `hν/(k_BT)` is dimensionless. -/
theorem dim_x : SI.dim_h * frequency / (SI.dim_k * Θ) = (1 : Dim) :=
  div_kT_eq_one_iff.2 (by dim_eq)

end Stoodfast.Physics.StatMech.Planck

end

#print axioms Stoodfast.Physics.StatMech.Planck.radiance_eq
#print axioms Stoodfast.Physics.StatMech.Planck.rayleigh_jeans
#print axioms Stoodfast.Physics.StatMech.Planck.wien
