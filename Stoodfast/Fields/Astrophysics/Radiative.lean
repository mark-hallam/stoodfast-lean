/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.StatMech.Planck

/-!
# Fields · astrophysics · radiative closed forms

Escape probability, the gray atmosphere, brightness temperature and the thin-disk
temperature law.

Specs covered: `sobolev-escape-probability`, `eddington-gray-atmosphere`,
`planck-brightness-temperature`, `shakura-sunyaev-disk-temperature`.

## Main results

* `sobolev_thin`, `sobolev_thick`: `β(τ) → 1` as `τ → 0` and `τ β(τ) → 1` as `τ → ∞`.
* `sobolev_pos`, `sobolev_le_one`: `0 < β ≤ 1` for `τ > 0`, as a probability must be.
* `eddington_top`, `eddington_photosphere`: `T(0) = T_eff/2^{1/4}` and `T(2/3) = T_eff`.
* `eddington_fourth_power`: `T⁴ = (3/4) T_eff⁴ (τ + 2/3)`, the gray-atmosphere relation.
* `radiance_brightnessTemp`: the Planck radiance (derived in the statistical-mechanics layer)
  evaluated at the spec's brightness temperature returns the measured intensity.
* `brightnessTemp_radiance`: conversely the brightness temperature of a blackbody is its
  temperature.
* `diskTemp_inner_edge`: the disk temperature vanishes at the zero-torque inner edge.
* `diskTemp_far`: `T(r)/(3GMṀ/(8π σ r³))^{1/4} → 1` as `r → ∞`.

## Assumptions

The Sobolev escape formula, the Eddington gray temperature law and the thin-disk temperature
law are taken as definitions (their derivations from radiative transfer are not formalised).
The Planck radiance is the one derived in `Physics/StatMech/Planck.lean`.

## Not proved

The Sobolev approximation; radiative equilibrium with the Eddington closure; the viscous
dissipation profile of the thin disk; the Rayleigh–Jeans and Wien forms of the brightness
temperature; the deep-atmosphere ratio limit.
-/

noncomputable section

namespace Stoodfast.Fields.Astrophysics.Radiative

open Real Filter Topology
open Stoodfast.Physics.StatMech.Planck

/-! ## Sobolev escape probability -/

/-- The spec's escape probability `β(τ) = (1 − e^{−τ})/τ`. -/
def sobolev (tau : ℝ) : ℝ := (1 - exp (-tau)) / tau

/-- **Optically thin** (spec `limits[0]`): `β(τ) → 1` as `τ → 0`. -/
theorem sobolev_thin : Tendsto sobolev (𝓝[≠] 0) (𝓝 1) := by
  have hf : HasDerivAt (fun t : ℝ => 1 - exp (-t)) 1 0 := by
    have := ((hasDerivAt_id' (0 : ℝ)).neg.exp).const_sub 1
    exact this.congr_deriv (by simp)
  have hs := hasDerivAt_iff_tendsto_slope_zero.1 hf
  refine hs.congr' ?_
  filter_upwards with t
  simp only [zero_add, neg_zero, exp_zero, sub_self, sub_zero, smul_eq_mul, sobolev]
  rw [div_eq_inv_mul]

/-- **Optically thick** (spec `limits[1]`): `τ β(τ) → 1` as `τ → ∞`, i.e. `β ≈ 1/τ`. -/
theorem sobolev_thick : Tendsto (fun tau => tau * sobolev tau) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_exp_neg_atTop_nhds_zero
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with tau ht
  simp only [sobolev]
  field_simp

/-- The escape probability is positive for `τ > 0`. -/
theorem sobolev_pos {tau : ℝ} (ht : 0 < tau) : 0 < sobolev tau := by
  have : exp (-tau) < exp 0 := exp_lt_exp.mpr (by linarith)
  rw [exp_zero] at this
  exact div_pos (by linarith) ht

/-- The escape probability is at most 1 for `τ > 0`. -/
theorem sobolev_le_one {tau : ℝ} (ht : 0 < tau) : sobolev tau ≤ 1 := by
  have := add_one_le_exp (-tau)
  rw [sobolev, div_le_one ht]
  linarith

/-! ## Eddington gray atmosphere -/

/-- The spec's temperature law `T(τ) = T_eff (3/4 (τ + 2/3))^{1/4}`. -/
def eddington (Teff tau : ℝ) : ℝ := Teff * (3 / 4 * (tau + 2 / 3)) ^ (1 / 4 : ℝ)

/-- **Top of the atmosphere** (spec `limits[1]`): `T(0) = T_eff/2^{1/4}`. -/
theorem eddington_top (Teff : ℝ) : eddington Teff 0 = Teff / 2 ^ (1 / 4 : ℝ) := by
  simp only [eddington, zero_add]
  rw [show (3 / 4 * (2 / 3) : ℝ) = 2⁻¹ by norm_num, inv_rpow (by norm_num)]
  ring

/-- At optical depth `2/3` the gas temperature equals the effective temperature. -/
theorem eddington_photosphere (Teff : ℝ) : eddington Teff (2 / 3) = Teff := by
  simp only [eddington]
  rw [show (3 / 4 * (2 / 3 + 2 / 3) : ℝ) = 1 by norm_num, one_rpow, mul_one]

/-- **The gray-atmosphere relation.** The spec's expression is the fourth root of
`T⁴ = (3/4) T_eff⁴ (τ + 2/3)`. -/
theorem eddington_fourth_power {tau : ℝ} (Teff : ℝ) (ht : 0 ≤ tau) :
    eddington Teff tau ^ 4 = 3 / 4 * Teff ^ 4 * (tau + 2 / 3) := by
  have hx : (0 : ℝ) ≤ 3 / 4 * (tau + 2 / 3) := by positivity
  have h4 : ((3 / 4 * (tau + 2 / 3)) ^ (1 / 4 : ℝ)) ^ 4 = 3 / 4 * (tau + 2 / 3) := by
    rw [← rpow_natCast, ← rpow_mul hx]
    norm_num
  rw [eddington, mul_pow, h4]
  ring

/-! ## Planck brightness temperature -/

/-- The spec's brightness temperature `hν/(k_B ln(1 + 2hν³/(c² I)))`. -/
def brightnessTemp (h c k ν I : ℝ) : ℝ := h * ν / (k * log (1 + 2 * h * ν ^ 3 / (c ^ 2 * I)))

/-- The brightness temperature of a positive intensity is positive. -/
theorem brightnessTemp_pos {h c k ν I : ℝ} (hc : 0 < c) (hh : 0 < h) (hk : 0 < k) (hν : 0 < ν)
    (hI : 0 < I) : 0 < brightnessTemp h c k ν I := by
  have hA : 0 < 2 * h * ν ^ 3 / (c ^ 2 * I) := by positivity
  have hL : 0 < log (1 + 2 * h * ν ^ 3 / (c ^ 2 * I)) := log_pos (by linarith)
  unfold brightnessTemp
  positivity

/-- **Exact inversion of the Planck function.** The Planck radiance at the brightness
temperature of intensity `I` is `I`. -/
theorem radiance_brightnessTemp {h c k ν I : ℝ} (hc : 0 < c) (hh : 0 < h) (hk : 0 < k)
    (hν : 0 < ν) (hI : 0 < I) : radiance h c k ν (brightnessTemp h c k ν I) = I := by
  have hA : 0 < 2 * h * ν ^ 3 / (c ^ 2 * I) := by positivity
  have hL : 0 < log (1 + 2 * h * ν ^ 3 / (c ^ 2 * I)) := log_pos (by linarith)
  rw [radiance_eq hc hh hk hν (brightnessTemp_pos hc hh hk hν hI)]
  have hx : h * ν / (k * brightnessTemp h c k ν I) = log (1 + 2 * h * ν ^ 3 / (c ^ 2 * I)) := by
    unfold brightnessTemp
    field_simp
  rw [hx, exp_log (by linarith), add_sub_cancel_left]
  field_simp

/-- **Consistency.** The brightness temperature of blackbody radiation at temperature `T` is
`T`. -/
theorem brightnessTemp_radiance {h c k ν T : ℝ} (hc : 0 < c) (hh : 0 < h) (hk : 0 < k)
    (hν : 0 < ν) (hT : 0 < T) : brightnessTemp h c k ν (radiance h c k ν T) = T := by
  have hx : 0 < h * ν / (k * T) := by positivity
  have he : 0 < exp (h * ν / (k * T)) - 1 := by
    have := add_one_lt_exp hx.ne'
    linarith
  rw [radiance_eq hc hh hk hν hT, brightnessTemp]
  have hA : 2 * h * ν ^ 3 / (c ^ 2 * (2 * h * ν ^ 3 / c ^ 2 / (exp (h * ν / (k * T)) - 1))) =
      exp (h * ν / (k * T)) - 1 := by
    field_simp
  rw [hA, add_sub_cancel, log_exp]
  field_simp

/-! ## Thin-disk effective temperature -/

/-- The spec's disk temperature `(3GMṀ/(8π σ r³) (1 − √(r_in/r)))^{1/4}`. -/
def diskTemp (G M Mdot sigma rin r : ℝ) : ℝ :=
  (3 * G * M * Mdot / (8 * π * sigma * r ^ 3) * (1 - √(rin / r))) ^ (1 / 4 : ℝ)

/-- **Zero-torque inner edge.** The temperature vanishes at `r = r_in`. -/
theorem diskTemp_inner_edge {rin : ℝ} (G M Mdot sigma : ℝ) (hr : rin ≠ 0) :
    diskTemp G M Mdot sigma rin rin = 0 := by
  rw [diskTemp, div_self hr, sqrt_one, sub_self, mul_zero, zero_rpow (by norm_num)]

/-- **Far from the inner edge** (spec `limits[0]`): the ratio of the temperature to the
`r^{−3/4}` law `(3GMṀ/(8π σ r³))^{1/4}` tends to 1. -/
theorem diskTemp_far {G M Mdot sigma : ℝ} (rin : ℝ) (hG : 0 < G) (hM : 0 < M)
    (hMd : 0 < Mdot) (hs : 0 < sigma) :
    Tendsto (fun r => diskTemp G M Mdot sigma rin r /
      (3 * G * M * Mdot / (8 * π * sigma * r ^ 3)) ^ (1 / 4 : ℝ)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun r : ℝ => rin / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0.sqrt).rpow_const
    (p := (1 / 4 : ℝ)) (Or.inr (by norm_num))
  rw [sqrt_zero, sub_zero, one_rpow] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop rin] with r hr hrin
  have hpi := pi_pos
  have hK : 0 < 3 * G * M * Mdot / (8 * π * sigma * r ^ 3) := by positivity
  have hle : √(rin / r) ≤ 1 := by
    exact sqrt_le_one.mpr ((div_le_one hr).mpr hrin)
  rw [diskTemp, mul_rpow hK.le (by linarith), mul_div_cancel_left₀ _ (rpow_pos_of_pos hK _).ne']

end Stoodfast.Fields.Astrophysics.Radiative

end

#print axioms Stoodfast.Fields.Astrophysics.Radiative.sobolev_thin
#print axioms Stoodfast.Fields.Astrophysics.Radiative.sobolev_thick
#print axioms Stoodfast.Fields.Astrophysics.Radiative.eddington_fourth_power
#print axioms Stoodfast.Fields.Astrophysics.Radiative.radiance_brightnessTemp
#print axioms Stoodfast.Fields.Astrophysics.Radiative.brightnessTemp_radiance
#print axioms Stoodfast.Fields.Astrophysics.Radiative.diskTemp_far
