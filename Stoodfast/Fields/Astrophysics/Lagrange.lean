/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Astrophysics spec: the distance of the Lagrange point L1

For a test mass co-rotating on the line of two bodies (mass ratio `q`, separation `a`), the
radial balance (two gravitational pulls and the centripetal term `ω² X` with
`ω² = G M (1 + q)/a³`, as for the circular orbits of `TwoBody.lean`) is studied against the
spec's quintic.

## Main results

* `l1_balance_iff_quintic`: for `0 < y < 1` the balance vanishes iff the spec's quintic does.
* `l1_existsUnique`: for `q > 0` the quintic has exactly one root in `(0, 1)` (strict
  monotonicity of the balance and intermediate values).
* `l1_hill_limit`: `y/(q/3)^(1/3) → 1` as `q → 0⁺` (Hill limit).

## Assumptions

The circular restricted three-body problem: the test mass co-rotates with the
two bodies on their line of centres.

## Not proved

Stability of L1; the other Lagrange points.
-/

noncomputable section

namespace Stoodfast.Fields.Astrophysics

open Real Set Filter Topology

/-! ## `lagrange-l1-distance` -/

/-- The radial balance for a test mass co-rotating at distance `y a` from the smaller body
`q M`, towards the larger body `M` (separation `a`, `ω² = G M (1 + q)/a³`), divided by
`G M/a²`: gravity of the small body `q/y²` outward, of the large body `−1/(1 − y)²`, and the
centripetal term `(1 + q)(1/(1 + q) − y) = 1 − (1 + q) y` (C. D. Murray and S. F. Dermott,
*Solar System Dynamics* (1999), §3.5, to check). -/
def l1Balance (q y : ℝ) : ℝ := q / y ^ 2 - 1 / (1 - y) ^ 2 + 1 - (1 + q) * y

/-- The spec's quintic. -/
def l1Quintic (q y : ℝ) : ℝ :=
  q - 2 * q * y + q * y ^ 2 - (3 + q) * y ^ 3 + (3 + 2 * q) * y ^ 4 - (1 + q) * y ^ 5

/-- **Spec `lagrange-l1-distance`, derived.** For `0 < y < 1`, the balance vanishes iff the
spec's quintic does (the quintic is the balance times `y² (1 − y)²`). -/
theorem l1_balance_iff_quintic {q y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    l1Balance q y = 0 ↔ l1Quintic q y = 0 := by
  have h1 : (1 - y) ≠ 0 := by linarith
  have e : l1Balance q y * (y ^ 2 * (1 - y) ^ 2) = l1Quintic q y := by
    unfold l1Balance l1Quintic; field_simp; ring
  constructor
  · intro h; rw [← e, h, zero_mul]
  · intro h; rw [← e] at h
    rcases mul_eq_zero.1 h with h | h
    · exact h
    · exfalso; have : 0 < y ^ 2 * (1 - y) ^ 2 := by positivity
      linarith

/-- For `q > 0` the radial balance `l1Balance q` is strictly decreasing on `(0, 1)`. -/
theorem l1Balance_strictAntiOn {q : ℝ} (hq : 0 < q) : StrictAntiOn (l1Balance q) (Ioo 0 1) := by
  intro x hx y hy hxy
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  unfold l1Balance
  have a1 : q / y ^ 2 < q / x ^ 2 := div_lt_div_of_pos_left hq (by positivity)
    (pow_lt_pow_left₀ hxy hx0.le two_ne_zero)
  have a2 : 1 / (1 - x) ^ 2 < 1 / (1 - y) ^ 2 := one_div_lt_one_div_of_lt (by nlinarith)
    (pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero)
  nlinarith

/-- **Spec `lagrange-l1-distance`, well-posedness.** For `q > 0` the balance has exactly one
root in `(0, 1)`; hence the quintic has exactly one root there. -/
theorem l1_existsUnique {q : ℝ} (hq : 0 < q) : ∃! y, y ∈ Ioo 0 1 ∧ l1Quintic q y = 0 := by
  -- the balance is +∞ near 0 and −∞ near 1: pick explicit points
  set y0 := min (1 / 2) (√q / 4) with hy0
  have hsq : 0 < √q := sqrt_pos.2 hq
  have hy0pos : 0 < y0 := lt_min (by norm_num) (by positivity)
  have hy0le : y0 ≤ 1 / 2 := min_le_left _ _
  have hy0q : y0 ≤ √q / 4 := min_le_right _ _
  have hpos : 0 < l1Balance q y0 := by
    unfold l1Balance
    have hy2 : y0 ^ 2 ≤ q / 16 := by
      have := sq_sqrt hq.le
      nlinarith [mul_le_mul hy0q hy0q hy0pos.le (by positivity)]
    have h16 : 16 ≤ q / y0 ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
    have hy4 : y0 ^ 2 ≤ 1 / 4 := by nlinarith
    have h4q : 4 * q ≤ q / y0 ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [mul_le_mul_of_nonneg_left hy4 hq.le]
    have hinv : 1 / (1 - y0) ^ 2 ≤ 4 := by
      rw [div_le_iff₀ (by nlinarith)]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hy0le (by positivity : (0:ℝ) ≤ 1 + q)]
  set y1 := 1 - 1 / (2 * (2 + q)) with hy1
  have hε : 0 < 1 / (2 * (2 + q)) := by positivity
  have hε' : 1 / (2 * (2 + q)) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hy1lt : y1 < 1 := by linarith
  have hy1gt : 1 / 2 ≤ y1 := by linarith
  have hneg : l1Balance q y1 < 0 := by
    unfold l1Balance
    have h1y : 1 - y1 = 1 / (2 * (2 + q)) := by simp only [hy1]; ring
    have hinv : 1 / (1 - y1) ^ 2 = 4 * (2 + q) ^ 2 := by
      rw [h1y]; field_simp; ring
    rw [hinv]
    have hy4 : 1 / 4 ≤ y1 ^ 2 := by nlinarith
    have : q / y1 ^ 2 ≤ 4 * q := by
      rw [div_le_iff₀ (by nlinarith)]; nlinarith [mul_le_mul_of_nonneg_left hy4 hq.le]
    nlinarith [mul_pos hq (by linarith : (0:ℝ) < y1)]
  have hlt : y0 < y1 := by linarith
  have hcont : ContinuousOn (l1Balance q) (Icc y0 y1) := by
    intro y hy
    have hy0' : y ≠ 0 := (lt_of_lt_of_le hy0pos hy.1).ne'
    have hy1' : 1 - y ≠ 0 := by have := lt_of_le_of_lt hy.2 hy1lt; linarith
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun y => q / y ^ 2 - 1 / (1 - y) ^ 2 + 1 - (1 + q) * y) y
    exact (((continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hy0')).sub
      (continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 2)
        (pow_ne_zero 2 hy1'))).add continuousAt_const).sub
      (continuousAt_const.mul continuousAt_id)
  obtain ⟨y, hy, hyv⟩ := intermediate_value_Icc' hlt.le hcont (show (0:ℝ) ∈ Icc _ _ from
    ⟨hneg.le, hpos.le⟩)
  have hyI : y ∈ Ioo 0 1 := ⟨lt_of_lt_of_le hy0pos hy.1, lt_of_le_of_lt hy.2 hy1lt⟩
  refine ⟨y, ⟨hyI, (l1_balance_iff_quintic hyI.1 hyI.2).1 hyv⟩, fun z ⟨hz, hzv⟩ => ?_⟩
  exact (l1Balance_strictAntiOn hq).injOn hz hyI
    (((l1_balance_iff_quintic hz.1 hz.2).2 hzv).trans hyv.symm)

/-- **Spec `lagrange-l1-distance`, limit "small mass ratio (Hill)".** If `y(q) ∈ (0, 1)` is the
root of the quintic, then `y/(q/3)^(1/3) → 1` as `q → 0⁺`. -/
theorem l1_hill_limit {y : ℝ → ℝ} (hy : ∀ q, 0 < q → y q ∈ Ioo 0 1)
    (hroot : ∀ q, 0 < q → l1Quintic q (y q) = 0) :
    Tendsto (fun q => y q / (q / 3) ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
  -- y³ · B = q (1 − y)² with B = 3(1 − y) + q(1 − y)² + y² ≥ 1
  have hfac : ∀ q, 0 < q → y q ^ 3 * (3 * (1 - y q) + q * (1 - y q) ^ 2 + y q ^ 2) =
      q * (1 - y q) ^ 2 := by
    intro q hq
    have := hroot q hq
    unfold l1Quintic at this
    linear_combination -this
  have hB : ∀ q, 0 < q → 1 ≤ 3 * (1 - y q) + q * (1 - y q) ^ 2 + y q ^ 2 := by
    intro q hq
    obtain ⟨h0, h1⟩ := hy q hq
    nlinarith [mul_nonneg hq.le (sq_nonneg (1 - y q))]
  -- y → 0
  have hy3 : ∀ q, 0 < q → y q ^ 3 ≤ q := by
    intro q hq
    obtain ⟨h0, h1⟩ := hy q hq
    have := hfac q hq
    have hb := hB q hq
    have : q * (1 - y q) ^ 2 ≤ q := by
      have : (1 - y q) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    nlinarith [pow_pos h0 3]
  have hy0 : Tendsto y (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun q : ℝ => q ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have := ((continuous_rpow_const (show (0:ℝ) ≤ 1 / 3 by norm_num)).tendsto 0)
      rw [zero_rpow (by norm_num)] at this
      exact this.mono_left nhdsWithin_le_nhds
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    · filter_upwards [self_mem_nhdsWithin] with q hq; exact (hy q hq).1.le
    · filter_upwards [self_mem_nhdsWithin] with q hq
      have h0 := (hy q hq).1
      have := rpow_le_rpow (by positivity) (hy3 q hq) (show (0:ℝ) ≤ 1 / 3 by norm_num)
      rwa [← rpow_natCast, ← rpow_mul h0.le, show ((3:ℕ):ℝ) * (1 / 3) = 1 by norm_num,
        rpow_one] at this
  -- y³/(q/3) = 3 (1 − y)²/B → 1
  have hratio : Tendsto (fun q => (3 * (1 - y q) ^ 2 /
      (3 * (1 - y q) + q * (1 - y q) ^ 2 + y q ^ 2)) ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
    have hq0 : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h := ((hy0.const_sub 1).pow 2).const_mul 3 |>.div
      ((((hy0.const_sub 1).const_mul 3).add (hq0.mul ((hy0.const_sub 1).pow 2))).add
        (hy0.pow 2)) (by norm_num)
    have h' := ((continuous_rpow_const (show (0:ℝ) ≤ 1 / 3 by norm_num)).tendsto _).comp h
    rw [show ((3 * (1 - 0) ^ 2 / (3 * (1 - 0) + 0 * (1 - 0) ^ 2 + 0 ^ 2)) ^ (1 / 3 : ℝ) : ℝ) = 1
      by norm_num] at h'
    exact h'
  apply hratio.congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq' : (0:ℝ) < q := hq
  obtain ⟨h0, h1⟩ := hy q hq'
  have hb := hB q hq'
  have hf := hfac q hq'
  have e : 3 * (1 - y q) ^ 2 / (3 * (1 - y q) + q * (1 - y q) ^ 2 + y q ^ 2) =
      y q ^ 3 / (q / 3) := by
    rw [div_eq_div_iff (by linarith) (by positivity)]; linear_combination -hf
  change _ = y q / (q / 3) ^ (1 / 3 : ℝ)
  rw [e, div_rpow (by positivity) (by positivity), ← rpow_natCast, ← rpow_mul h0.le,
    show ((3:ℕ):ℝ) * (1 / 3) = 1 by norm_num, rpow_one]

end Stoodfast.Fields.Astrophysics

end

#print axioms Stoodfast.Fields.Astrophysics.l1_balance_iff_quintic
#print axioms Stoodfast.Fields.Astrophysics.l1_existsUnique
#print axioms Stoodfast.Fields.Astrophysics.l1_hill_limit
