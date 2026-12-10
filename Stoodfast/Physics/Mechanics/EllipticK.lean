/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# The complete elliptic integral of the first kind near zero parameter

**What this file says.** The large-amplitude pendulum, the Duffing oscillator and the
post-buckled Euler column all have periods or loads written with the complete elliptic
integral of the first kind in Legendre's form

  `K(m) = ∫₀^{π/2} dt / √(1 − m sin² t)`   (parameter `m = k²`)

(M. Abramowitz and I. A. Stegun, *Handbook of Mathematical Functions* (1964), 17.3.1;
NIST DLMF 19.2.8). Here `K` is defined by that integral and bounded near `m = 0`:

  `π/2 + m π/8 ≤ K(m) ≤ π/2 + m π/8 + m² π/2`   for `0 ≤ m ≤ 1/2`.

## Main definitions

* `ellipticK`: `K(m) = ∫₀^{π/2} dt / √(1 − m sin² t)`.

## Main results

* `ellipticK_lower`: `π/2 + m π/8 ≤ K(m)` for `0 ≤ m ≤ 1/2`.
* `ellipticK_upper`: `K(m) ≤ π/2 + m π/8 + m² π/2` for `0 ≤ m ≤ 1/2`.
* `ellipticK_tendsto_zero`: `K(m) → π/2` as `m → 0` within `m ≥ 0`.
* `ellipticK_first_order`: `(K(m) − π/2)/m → π/8` as `m → 0⁺`.

## Not proved

The behaviour as `m → 1` (the logarithmic singularity). The bounds
`π/2 ≤ K(m) ≤ π/(2√(1 − m))` on all of `0 ≤ m < 1` are not proved in this file.
-/

noncomputable section

namespace Stoodfast.Physics.Mechanics

open Real Set Filter Topology intervalIntegral

/-- Complete elliptic integral of the first kind, parameter `m`:
`K(m) = ∫₀^{π/2} 1/√(1 − m sin² t) dt` (Abramowitz & Stegun 17.3.1). -/
def ellipticK (m : ℝ) : ℝ := ∫ t in (0:ℝ)..(π / 2), 1 / √(1 - m * sin t ^ 2)

/-- The integrand `t ↦ 1/√(1 − m sin² t)` of `K(m)` is continuous for `m < 1`. -/
theorem integrand_continuous {m : ℝ} (hm : m < 1) :
    Continuous (fun t => 1 / √(1 - m * sin t ^ 2)) := by
  apply Continuous.div continuous_const (by fun_prop)
  intro t
  apply (sqrt_pos.2 _).ne'
  have := sin_sq_le_one t
  rcases le_or_gt 0 m with h | h
  · nlinarith
  · nlinarith [sq_nonneg (sin t)]

/-- Elementary bounds: for `0 ≤ x ≤ 1/2`, `1 + x/2 ≤ 1/√(1 − x) ≤ 1 + x/2 + x²`. -/
theorem inv_sqrt_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    1 + x / 2 ≤ 1 / √(1 - x) ∧ 1 / √(1 - x) ≤ 1 + x / 2 + x ^ 2 := by
  have hs : 0 < √(1 - x) := sqrt_pos.2 (by linarith)
  have hs2 : √(1 - x) ^ 2 = 1 - x := sq_sqrt (by linarith)
  constructor
  · rw [le_div_iff₀ hs]
    -- (1 + x/2) s ≤ 1 since ((1 + x/2) s)² = (1 - x)(1 + x/2)² ≤ 1
    have : ((1 + x / 2) * √(1 - x)) ^ 2 ≤ 1 := by
      rw [mul_pow, hs2]; nlinarith [sq_nonneg x, mul_nonneg h0 (sq_nonneg x)]
    nlinarith [sq_nonneg ((1 + x / 2) * √(1 - x) - 1), mul_pos (by linarith : (0:ℝ) < 1 + x / 2) hs]
  · rw [div_le_iff₀ hs]
    have hp : 0 < 1 + x / 2 + x ^ 2 := by positivity
    have : 1 ≤ ((1 + x / 2 + x ^ 2) * √(1 - x)) ^ 2 := by
      rw [mul_pow, hs2]
      nlinarith [mul_nonneg h0 (sq_nonneg x), mul_nonneg (mul_nonneg h0 h0) (mul_nonneg h0 h0),
        pow_le_pow_left₀ h0 h1 3, sq_nonneg x,
        mul_nonneg (sq_nonneg x) (by linarith : (0:ℝ) ≤ 1/2 - x)]
    nlinarith [mul_pos hp hs]

/-- `∫₀^{π/2} sin² t dt = π/4`. -/
theorem integral_sin_sq_half_pi : ∫ t in (0:ℝ)..(π / 2), sin t ^ 2 = π / 4 := by
  rw [integral_sin_sq]; simp; ring

/-- `∫₀^{π/2} sin⁴ t dt ≤ π/2` (a crude bound, from `sin⁴ t ≤ 1`). -/
theorem integral_sin_sq_sq_le : ∫ t in (0:ℝ)..(π / 2), (sin t ^ 2) ^ 2 ≤ π / 2 := by
  have h : ∫ t in (0:ℝ)..(π / 2), (sin t ^ 2) ^ 2 ≤ ∫ t in (0:ℝ)..(π / 2), (1:ℝ) := by
    apply integral_mono_on (by linarith [pi_pos])
    · exact (by fun_prop : Continuous fun t => (sin t ^ 2) ^ 2).intervalIntegrable _ _
    · exact intervalIntegrable_const
    · intro t _
      have := sin_sq_le_one t
      have := sq_nonneg (sin t)
      nlinarith
  simpa using h

/-- Lower bound `K(m) ≥ π/2 + m π/8` for `0 ≤ m ≤ 1/2`. -/
theorem ellipticK_lower {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1 / 2) :
    π / 2 + m * π / 8 ≤ ellipticK m := by
  have e : ∫ t in (0:ℝ)..(π / 2), (1 + m * sin t ^ 2 / 2) = π / 2 + m * π / 8 := by
    rw [integral_add, integral_div, integral_const_mul, integral_sin_sq_half_pi]
    · simp; ring
    · exact intervalIntegrable_const
    · exact (by fun_prop : Continuous fun t => m * sin t ^ 2 / 2).intervalIntegrable _ _
  rw [← e]
  apply integral_mono_on (by linarith [pi_pos])
  · exact (by fun_prop : Continuous fun t => 1 + m * sin t ^ 2 / 2).intervalIntegrable _ _
  · exact (integrand_continuous (by linarith)).intervalIntegrable _ _
  · intro t _
    have hs := sin_sq_le_one t
    have hs0 := sq_nonneg (sin t)
    have := (inv_sqrt_bounds (x := m * sin t ^ 2) (by positivity) (by nlinarith)).1
    linarith

/-- Upper bound `K(m) ≤ π/2 + m π/8 + m² π/2` for `0 ≤ m ≤ 1/2`. -/
theorem ellipticK_upper {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1 / 2) :
    ellipticK m ≤ π / 2 + m * π / 8 + m ^ 2 * (π / 2) := by
  have e : ∫ t in (0:ℝ)..(π / 2), (1 + m * sin t ^ 2 / 2 + m ^ 2 * (sin t ^ 2) ^ 2) =
      π / 2 + m * π / 8 + m ^ 2 * ∫ t in (0:ℝ)..(π / 2), (sin t ^ 2) ^ 2 := by
    rw [integral_add, integral_add, integral_div, integral_const_mul, integral_const_mul,
      integral_sin_sq_half_pi]
    · simp; ring
    all_goals first
      | exact intervalIntegrable_const
      | exact (by fun_prop : Continuous fun t => m * sin t ^ 2 / 2).intervalIntegrable _ _
      | exact (by fun_prop : Continuous fun t => 1 + m * sin t ^ 2 / 2).intervalIntegrable _ _
      | exact (by fun_prop : Continuous fun t => m ^ 2 * (sin t ^ 2) ^ 2).intervalIntegrable _ _
  have hle : ellipticK m ≤
      ∫ t in (0:ℝ)..(π / 2), (1 + m * sin t ^ 2 / 2 + m ^ 2 * (sin t ^ 2) ^ 2) := by
    apply integral_mono_on (by linarith [pi_pos])
    · exact (integrand_continuous (by linarith)).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun t =>
        1 + m * sin t ^ 2 / 2 + m ^ 2 * (sin t ^ 2) ^ 2).intervalIntegrable _ _
    · intro t _
      have hs := sin_sq_le_one t
      have hs0 := sq_nonneg (sin t)
      have := (inv_sqrt_bounds (x := m * sin t ^ 2) (by positivity) (by nlinarith)).2
      rw [mul_pow] at this
      linarith
  rw [e] at hle
  have := integral_sin_sq_sq_le
  nlinarith [sq_nonneg m]

/-- `K(m) → π/2` as `m → 0` with `m ≥ 0`. -/
theorem ellipticK_tendsto_zero : Tendsto ellipticK (𝓝[≥] 0) (𝓝 (π / 2)) := by
  have hlo : Tendsto (fun m : ℝ => π / 2 + m * π / 8) (𝓝[≥] 0) (𝓝 (π / 2)) := by
    have : Tendsto (fun m : ℝ => π / 2 + m * π / 8) (𝓝 0) (𝓝 (π / 2 + 0 * π / 8)) :=
      (by fun_prop : Continuous fun m : ℝ => π / 2 + m * π / 8).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hhi : Tendsto (fun m : ℝ => π / 2 + m * π / 8 + m ^ 2 * (π / 2)) (𝓝[≥] 0)
      (𝓝 (π / 2)) := by
    have : Tendsto (fun m : ℝ => π / 2 + m * π / 8 + m ^ 2 * (π / 2)) (𝓝 0)
        (𝓝 (π / 2 + 0 * π / 8 + 0 ^ 2 * (π / 2))) :=
      (by fun_prop : Continuous fun m : ℝ => π / 2 + m * π / 8 + m ^ 2 * (π / 2)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ m in 𝓝[≥] (0:ℝ), 0 ≤ m ∧ m ≤ 1 / 2 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num))] with m h1 h2
    exact ⟨h1, le_of_lt h2⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (hev.mono fun m h => ellipticK_lower h.1 h.2) (hev.mono fun m h => ellipticK_upper h.1 h.2)

/-- **First order.** `(K(m) − π/2)/m → π/8` as `m → 0⁺`, i.e. `K(m) = π/2 (1 + m/4 + o(m))`. -/
theorem ellipticK_first_order :
    Tendsto (fun m => (ellipticK m - π / 2) / m) (𝓝[>] 0) (𝓝 (π / 8)) := by
  have hhi : Tendsto (fun m : ℝ => π / 8 + m * (π / 2)) (𝓝[>] 0) (𝓝 (π / 8)) := by
    have : Tendsto (fun m : ℝ => π / 8 + m * (π / 2)) (𝓝 0) (𝓝 (π / 8 + 0 * (π / 2))) :=
      (by fun_prop : Continuous fun m : ℝ => π / 8 + m * (π / 2)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ m in 𝓝[>] (0:ℝ), 0 < m ∧ m ≤ 1 / 2 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num))] with m h1 h2
    exact ⟨h1, le_of_lt h2⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
  · filter_upwards [hev] with m h
    rw [le_div_iff₀ h.1]; linarith [ellipticK_lower h.1.le h.2]
  · filter_upwards [hev] with m h
    rw [div_le_iff₀ h.1]; nlinarith [ellipticK_upper h.1.le h.2]

end Stoodfast.Physics.Mechanics

end

#print axioms Stoodfast.Physics.Mechanics.ellipticK_lower
#print axioms Stoodfast.Physics.Mechanics.ellipticK_upper
#print axioms Stoodfast.Physics.Mechanics.ellipticK_tendsto_zero
#print axioms Stoodfast.Physics.Mechanics.ellipticK_first_order
