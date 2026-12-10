/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Fields.Electromagnetism.Lines

/-!
# Fields · electromagnetism · finite solenoid: the far-field (magnetic dipole) limit on the axis

Continues `Stoodfast.Fields.EM.Lines` (spec `finite-solenoid-axial-field`).

## Main results

* `solenoid_far`: for `L, a > 0`, `B(z) / (μ₀ n I L a²/(2 z³)) → 1` as `z → ∞` — the solenoid
  looks like a magnetic dipole of moment `n I L π a²`.

Proof: by the mean value theorem the bracket of the spec equals
`L a²/(ξ² + a²)^{3/2}` for some `ξ` within `L/2` of `z`; the ratio is then squeezed between two
functions of `z` that both tend to `1`.
-/

noncomputable section

namespace Stoodfast.Fields.EM.Lines

open Real Set Filter Topology

/-- `g(w) = w/√(w² + a²)` has derivative `a²/((w² + a²) √(w² + a²))`. -/
lemma hasDerivAt_g {a : ℝ} (ha : 0 < a) (w : ℝ) :
    HasDerivAt (fun w => w / sqrt (w ^ 2 + a ^ 2))
      (a ^ 2 / ((w ^ 2 + a ^ 2) * sqrt (w ^ 2 + a ^ 2))) w := by
  have hp : 0 < w ^ 2 + a ^ 2 := by positivity
  have hq : HasDerivAt (fun w : ℝ => w ^ 2 + a ^ 2) (2 * w) w := by
    simpa using (hasDerivAt_pow 2 w).add_const (a ^ 2)
  have hS := hq.sqrt hp.ne'
  have hS0 : 0 < sqrt (w ^ 2 + a ^ 2) := sqrt_pos.2 hp
  have hS2 : sqrt (w ^ 2 + a ^ 2) ^ 2 = w ^ 2 + a ^ 2 := sq_sqrt hp.le
  have := (hasDerivAt_id' w).div hS hS0.ne'
  refine this.congr_deriv ?_
  field_simp
  rw [hS2]
  ring

/-- `z³/(((z + c)² + a²) √((z + c)² + a²)) → 1` as `z → ∞`. -/
lemma tendsto_cube_ratio (a c : ℝ) :
    Tendsto (fun z : ℝ => z ^ 3 / (((z + c) ^ 2 + a ^ 2) * sqrt ((z + c) ^ 2 + a ^ 2))) atTop
      (𝓝 1) := by
  set q : ℝ → ℝ := fun t => (1 + c * t) ^ 2 + a ^ 2 * t ^ 2
  have hqc : Continuous q := by simp only [q]; fun_prop
  have hq0 : q 0 = 1 := by simp [q]
  have hf : Tendsto (fun t => 1 / (q t * sqrt (q t))) (𝓝 0) (𝓝 1) := by
    have h := ((hqc.tendsto 0).mul (hqc.tendsto 0).sqrt)
    rw [hq0, sqrt_one, mul_one] at h
    have := (tendsto_const_nhds (x := (1:ℝ))).div h one_ne_zero
    rwa [div_one] at this
  apply (hf.comp tendsto_inv_atTop_zero).congr'
  filter_upwards [eventually_gt_atTop 0] with z hz
  simp only [Function.comp, q]
  have e : (1 + c * z⁻¹) ^ 2 + a ^ 2 * z⁻¹ ^ 2 = ((z + c) ^ 2 + a ^ 2) / z ^ 2 := by
    field_simp
  rw [e, sqrt_div' _ (by positivity), sqrt_sq hz.le]
  have hpos : 0 < (z + c) ^ 2 + a ^ 2 ∨ (z + c) ^ 2 + a ^ 2 = 0 := by
    rcases (add_nonneg (sq_nonneg (z + c)) (sq_nonneg a)).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr h.symm
  rcases hpos with h | h
  · have := sqrt_pos.2 h
    field_simp
  · rw [h]; simp

/-- Mean-value form of the ratio: for `z > L/2` there is `ξ ∈ (z − L/2, z + L/2)` with
`B(z) / (μ₀ n I L a²/(2 z³)) = z³ / ((ξ² + a²) √(ξ² + a²))`. -/
lemma solenoid_ratio_mvt {μ₀ n I L a z : ℝ} (hk : μ₀ * n * I ≠ 0) (hL : 0 < L) (ha : 0 < a)
    (hz : L / 2 < z) :
    ∃ ξ ∈ Ioo (z - L / 2) (z + L / 2),
      solenoidAxial μ₀ n I L a z / (μ₀ * n * I * L * a ^ 2 / (2 * z ^ 3)) =
        z ^ 3 / ((ξ ^ 2 + a ^ 2) * sqrt (ξ ^ 2 + a ^ 2)) := by
  have hlt : z - L / 2 < z + L / 2 := by linarith
  obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope (fun w => w / sqrt (w ^ 2 + a ^ 2))
    (fun w => a ^ 2 / ((w ^ 2 + a ^ 2) * sqrt (w ^ 2 + a ^ 2))) hlt
    (fun w _ => (hasDerivAt_g ha w).continuousAt.continuousWithinAt)
    (fun w _ => hasDerivAt_g ha w)
  refine ⟨ξ, hξ, ?_⟩
  have hz0 : 0 < z := by linarith
  have hp : 0 < ξ ^ 2 + a ^ 2 := by positivity
  have hS : 0 < sqrt (ξ ^ 2 + a ^ 2) := sqrt_pos.2 hp
  have hdiff : (z + L / 2) / sqrt ((z + L / 2) ^ 2 + a ^ 2) -
      (z - L / 2) / sqrt ((z - L / 2) ^ 2 + a ^ 2) =
      L * (a ^ 2 / ((ξ ^ 2 + a ^ 2) * sqrt (ξ ^ 2 + a ^ 2))) := by
    rw [hξd, show z + L / 2 - (z - L / 2) = L by ring]
    field_simp
  unfold solenoidAxial
  rw [hdiff]
  field_simp
  exact div_self hk

/-- `x ↦ x √x` is monotone on positive reals: `0 < A ≤ B` gives `A √A ≤ B √B`. -/
lemma phi_mono {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) : A * sqrt A ≤ B * sqrt B :=
  mul_le_mul hAB (sqrt_le_sqrt hAB) (sqrt_nonneg _) (by linarith)

/-- **Far-field limit.** `B(z) / (μ₀ n I L a²/(2 z³)) → 1` as `z → ∞`, for `L, a > 0` and
`μ₀ n I ≠ 0`. -/
theorem solenoid_far {μ₀ n I L a : ℝ} (hk : μ₀ * n * I ≠ 0) (hL : 0 < L) (ha : 0 < a) :
    Tendsto (fun z => solenoidAxial μ₀ n I L a z / (μ₀ * n * I * L * a ^ 2 / (2 * z ^ 3))) atTop
      (𝓝 1) := by
  have hlo := tendsto_cube_ratio a (L / 2)
  have hhi := tendsto_cube_ratio a (-(L / 2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_gt_atTop (L / 2)] with z hz
    obtain ⟨ξ, hξ, he⟩ := solenoid_ratio_mvt hk hL ha hz
    rw [he]
    have hz0 : 0 < z := by linarith
    have hξ0 : 0 < ξ := by linarith [hξ.1]
    have h2 : ξ ^ 2 ≤ (z + L / 2) ^ 2 := by nlinarith [hξ.2]
    have hp : 0 < ξ ^ 2 + a ^ 2 := by positivity
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact phi_mono hp (by linarith)
  · filter_upwards [eventually_gt_atTop (L / 2)] with z hz
    obtain ⟨ξ, hξ, he⟩ := solenoid_ratio_mvt hk hL ha hz
    rw [he]
    have hz0 : 0 < z := by linarith
    have h2 : (z + -(L / 2)) ^ 2 ≤ ξ ^ 2 := by nlinarith [hξ.1]
    have hp : 0 < (z + -(L / 2)) ^ 2 + a ^ 2 := by positivity
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact phi_mono hp (by linarith)

end Stoodfast.Fields.EM.Lines

end

#print axioms Stoodfast.Fields.EM.Lines.solenoid_far
