/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Mechanics.EllipticK

/-!
# Mechanics spec: Hertz elliptical contact — the circular-contact limit

**What this file says.** The spec `hertz-elliptical-contact` gives the semi-axis of the
elliptical contact patch as

  `(3 P E_s² A²/(2π k³ J(k)²))^(1/3)`,  `J(k) = ∫₀^{π/2} sin² t/√(1 − (1 − k²) sin² t) dt`

(H. Hertz, J. reine angew. Math. 92, 156 (1882); K. L. Johnson, *Contact Mechanics* (1985),
§4.2, to check).

## Main results

* `hertz_circular`: as `k → 1⁻` (circular contact) the expression tends to
  `(24 P E_s² A²/π³)^(1/3)`.
* `hertzJ_tendsto`: the key step, `J(k) → π/4`, by bounding the integrand between `sin² t`
  and `sin² t (1 + m + m²)` with `m = 1 − k²` (`hertzJ_bounds`).

## Assumptions

The spec's formula.

## Not proved

Hertz's derivation; the slender-ellipse limit.
-/

noncomputable section

namespace Stoodfast.Fields.Mechanics

open Real Set Filter Topology intervalIntegral Stoodfast.Physics.Mechanics

/-- `J` as a function of `m = 1 − k²`. -/
def hertzJ (m : ℝ) : ℝ := ∫ t in (0:ℝ)..(π / 2), sin t ^ 2 / √(1 - m * sin t ^ 2)

/-- For `0 ≤ m ≤ 1/2`, `π/4 ≤ J(m) ≤ (1 + m + m²) π/4`. -/
theorem hertzJ_bounds {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 1 / 2) :
    π / 4 ≤ hertzJ m ∧ hertzJ m ≤ (1 + m + m ^ 2) * (π / 4) := by
  have hπ := pi_pos
  have hint : IntervalIntegrable (fun t => sin t ^ 2 / √(1 - m * sin t ^ 2)) MeasureTheory.volume
      0 (π / 2) := by
    apply Continuous.intervalIntegrable
    refine Continuous.div (f := fun t => sin t ^ 2) (g := fun t => √(1 - m * sin t ^ 2))
      (by fun_prop) (by fun_prop) ?_
    intro t; apply (sqrt_pos.2 _).ne'
    have := sin_sq_le_one t; nlinarith
  have hpt : ∀ t, sin t ^ 2 ≤ sin t ^ 2 / √(1 - m * sin t ^ 2) ∧
      sin t ^ 2 / √(1 - m * sin t ^ 2) ≤ (1 + m + m ^ 2) * sin t ^ 2 := by
    intro t
    have hs := sin_sq_le_one t
    have hs0 := sq_nonneg (sin t)
    have hx0 : 0 ≤ m * sin t ^ 2 := by positivity
    have hx1 : m * sin t ^ 2 ≤ 1 / 2 := by nlinarith
    obtain ⟨b1, b2⟩ := inv_sqrt_bounds hx0 hx1
    have e : sin t ^ 2 / √(1 - m * sin t ^ 2) = sin t ^ 2 * (1 / √(1 - m * sin t ^ 2)) := by ring
    rw [e]
    constructor
    · nlinarith
    · have : 1 / √(1 - m * sin t ^ 2) ≤ 1 + m + m ^ 2 := by
        have : (m * sin t ^ 2) ^ 2 ≤ m ^ 2 := by
          rw [mul_pow]; nlinarith [sq_nonneg m, pow_le_one₀ hs0 hs (n := 2)]
        nlinarith
      nlinarith
  have hsq := integral_sin_sq_half_pi
  constructor
  · rw [← hsq]
    exact integral_mono_on (by linarith)
      ((by fun_prop : Continuous fun t => sin t ^ 2).intervalIntegrable _ _) hint
      (fun t _ => (hpt t).1)
  · have := integral_mono_on (by linarith : (0:ℝ) ≤ π / 2) hint
      ((by fun_prop : Continuous fun t => (1 + m + m ^ 2) * sin t ^ 2).intervalIntegrable _ _)
      (fun t _ => (hpt t).2)
    rw [integral_const_mul, hsq] at this
    exact this

/-- `J(m) → π/4` as `m → 0⁺` (that is, as `k → 1⁻`). -/
theorem hertzJ_tendsto : Tendsto hertzJ (𝓝[≥] 0) (𝓝 (π / 4)) := by
  have hhi : Tendsto (fun m : ℝ => (1 + m + m ^ 2) * (π / 4)) (𝓝[≥] 0) (𝓝 (π / 4)) := by
    have : Tendsto (fun m : ℝ => (1 + m + m ^ 2) * (π / 4)) (𝓝 0) (𝓝 ((1 + 0 + 0 ^ 2) * (π / 4))) :=
      (by fun_prop : Continuous fun m : ℝ => (1 + m + m ^ 2) * (π / 4)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ m in 𝓝[≥] (0:ℝ), 0 ≤ m ∧ m ≤ 1 / 2 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num))] with m h1 h2
    exact ⟨h1, le_of_lt h2⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (hev.mono fun m h => (hertzJ_bounds h.1 h.2).1) (hev.mono fun m h => (hertzJ_bounds h.1 h.2).2)

/-- **Spec `hertz-elliptical-contact`, limit "circular contact".** For `P, E_s, A > 0`, as
`k → 1⁻` the spec's semi-axis tends to `(24 P E_s² A²/π³)^(1/3)`. -/
theorem hertz_circular {P Es A : ℝ} (hP : 0 < P) (hE : 0 < Es) (hA : 0 < A) :
    Tendsto (fun k => (3 * P * Es ^ 2 * A ^ 2 / (2 * π * k ^ 3 *
      (∫ t in (0:ℝ)..(π / 2), sin t ^ 2 / √(1 - (1 - k ^ 2) * sin t ^ 2)) ^ 2)) ^ (1 / 3 : ℝ))
      (𝓝[<] 1) (𝓝 ((24 * P * Es ^ 2 * A ^ 2 / π ^ 3) ^ (1 / 3 : ℝ))) := by
  have hπ := pi_pos
  have hm : Tendsto (fun k : ℝ => 1 - k ^ 2) (𝓝[<] 1) (𝓝[≥] 0) := by
    apply tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun k : ℝ => 1 - k ^ 2) (𝓝 1) (𝓝 (1 - 1 ^ 2)) :=
        (by fun_prop : Continuous fun k : ℝ => 1 - k ^ 2).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds
        (show (-1:ℝ) < 1 by norm_num))] with k h1 h2
      have h1' : k < 1 := h1
      have h2' : -1 < k := h2
      change 0 ≤ 1 - k ^ 2
      nlinarith
  have hJ := hertzJ_tendsto.comp hm
  have hk3 : Tendsto (fun k : ℝ => k ^ 3) (𝓝[<] 1) (𝓝 1) := by
    have : Tendsto (fun k : ℝ => k ^ 3) (𝓝 1) (𝓝 (1 ^ 3)) := (continuous_pow 3).tendsto 1
    simpa using this.mono_left nhdsWithin_le_nhds
  have hbase := (tendsto_const_nhds (x := 3 * P * Es ^ 2 * A ^ 2)).div
    (((tendsto_const_nhds (x := 2 * π)).mul hk3).mul (hJ.pow 2)) (by positivity)
  have hval :
      3 * P * Es ^ 2 * A ^ 2 / (2 * π * 1 * (π / 4) ^ 2) = 24 * P * Es ^ 2 * A ^ 2 / π ^ 3 := by
    field_simp; ring
  rw [hval] at hbase
  have := hbase.rpow_const (p := 1 / 3) (Or.inr (by norm_num))
  exact this

end Stoodfast.Fields.Mechanics

end

#print axioms Stoodfast.Fields.Mechanics.hertzJ_bounds
#print axioms Stoodfast.Fields.Mechanics.hertz_circular
