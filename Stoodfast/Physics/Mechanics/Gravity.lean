/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Mechanics.TwoBody

/-!
# Gravitational acceleration above a spherical planet

**What this file says.** Outside a spherically symmetric planet of mass `M` the
gravitational acceleration at distance `r` from its centre is `g(r) = G M / r²`. At the
surface (`r = R`) it is `g₀ = G M / R²`, so at height `h`

  `g = g₀ (R/(R + h))²`.

**The model.** The acceleration of a test mass `m` under the inverse-square attraction
`K/r²` with `K = G M m` (`TwoBody.lean`) is `K/(m r²) = G M/r²` (I. Newton, *Principia*
(1687), Book III, Prop. 7–8; the shell theorem, Book I, Prop. 71, makes a spherical body act
as a point mass at its centre — assumed here, not proved).

## Main definitions

* `gravAccel`: `g = G M / r²`.

## Main results

* `gravAccel_eq_force_div_mass`: `gravAccel` is the force `G M m/r²` divided by `m`.
* `gravity_with_altitude`: `G M/(R + h)² = g₀ (R/(R + h))²` with `g₀ = G M/R²`.
* `gravity_low_altitude_deriv`: `h ↦ g₀ (R/(R + h))²` has derivative `−2 g₀/R` at `h = 0`.
* `gravity_low_altitude`: `(g(h) − g₀ (1 − 2h/R))/h → 0` as `h → 0`.
* `gravity_far_field`: `g(h) / (g₀ R²/h²) → 1` as `h → ∞`.

## Not proved

The shell theorem; rotation of the planet; non-spherical planets.
-/

noncomputable section

namespace Stoodfast.Physics.Mechanics

open Real Set Filter Topology

/-- Newtonian gravitational acceleration at distance `r` from a point (or spherical) mass
`M`: `g = G M / r²` (Newton, *Principia*, Book III, Prop. 7–8). -/
def gravAccel (G M r : ℝ) : ℝ := G * M / r ^ 2

/-- The acceleration `gravAccel` is the force `K/r²` of `TwoBody.lean` (with `K = G M m`)
divided by the test mass `m`. -/
theorem gravAccel_eq_force_div_mass (G M m r : ℝ) (hm : m ≠ 0) :
    gravAccel G M r = (G * M * m / r ^ 2) / m := by
  unfold gravAccel; field_simp

/-- **Gravity with altitude, derived.** With `g₀ = G M/R²`,
`g(R + h) = g₀ (R/(R + h))²`. -/
theorem gravity_with_altitude {G M R h : ℝ} (hR : 0 < R) (hh : 0 ≤ h) :
    gravAccel G M (R + h) = gravAccel G M R * (R / (R + h)) ^ 2 := by
  have : R + h ≠ 0 := by linarith
  unfold gravAccel
  field_simp

/-- First-order behaviour at low altitude: `d/dh [g₀ (R/(R + h))²] = −2 g₀/R` at `h = 0`. -/
theorem gravity_low_altitude_deriv {g0 R : ℝ} (hR : 0 < R) :
    HasDerivAt (fun h => g0 * (R / (R + h)) ^ 2) (-2 * g0 / R) 0 := by
  have h1 : HasDerivAt (fun h => R + h) 1 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_add R
  have h2 : HasDerivAt (fun h => R / (R + h)) (-(R * 1) / (R + 0) ^ 2) 0 := by
    have := (hasDerivAt_const (0:ℝ) R).div h1 (by simpa using hR.ne')
    convert this using 1; ring
  have h3 := (h2.pow 2).const_mul g0
  have hR' := hR.ne'
  convert h3 using 1
  simp only [add_zero, mul_one, Nat.cast_ofNat]
  field_simp
  ring

/-- **Low-altitude limit.** `(g₀ (R/(R + h))² − g₀ (1 − 2h/R)) / h → 0` as `h → 0`:
`g₀ (1 − 2h/R)` is the first-order approximation. -/
theorem gravity_low_altitude {g0 R : ℝ} (hR : 0 < R) :
    Tendsto (fun h => (g0 * (R / (R + h)) ^ 2 - g0 * (1 - 2 * h / R)) / h) (𝓝[≠] 0) (𝓝 0) := by
  have hd := (hasDerivAt_iff_tendsto_slope_zero.1 (gravity_low_altitude_deriv (g0 := g0) hR))
  have : Tendsto (fun h => h⁻¹ • (g0 * (R / (R + (0 + h))) ^ 2 - g0 * (R / (R + 0)) ^ 2) +
      2 * g0 / R) (𝓝[≠] 0) (𝓝 (-2 * g0 / R + 2 * g0 / R)) := hd.add tendsto_const_nhds
  rw [show -2 * g0 / R + 2 * g0 / R = 0 by ring] at this
  apply this.congr'
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioi_mem_nhds (show -R < 0 by linarith))] with h hh hh'
  have h0 : h ≠ 0 := hh
  have hRh : R + h ≠ 0 := by simp only [mem_Ioi] at hh'; linarith
  have hR' := hR.ne'
  simp only [zero_add, add_zero, smul_eq_mul, div_self hR.ne', one_pow, mul_one]
  field_simp
  ring

/-- **Far-field limit.** `g₀ (R/(R + h))² / (g₀ R²/h²) → 1` as `h → ∞`. -/
theorem gravity_far_field {g0 R : ℝ} (hg : 0 < g0) (hR : 0 < R) :
    Tendsto (fun h => g0 * (R / (R + h)) ^ 2 / (g0 * R ^ 2 / h ^ 2)) atTop (𝓝 1) := by
  have hl : Tendsto (fun h : ℝ => (1 / (R * h⁻¹ + 1)) ^ 2) atTop (𝓝 ((1 / (R * 0 + 1)) ^ 2)) := by
    apply Tendsto.pow
    apply Tendsto.div tendsto_const_nhds _ (by norm_num)
    exact ((tendsto_inv_atTop_zero).const_mul R).add_const 1
  simp only [mul_zero, zero_add, div_one, one_pow] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0] with h hh
  field_simp

end Stoodfast.Physics.Mechanics

end

#print axioms Stoodfast.Physics.Mechanics.gravity_with_altitude
#print axioms Stoodfast.Physics.Mechanics.gravity_low_altitude
#print axioms Stoodfast.Physics.Mechanics.gravity_far_field
