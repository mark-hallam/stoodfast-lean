/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · electromagnetism · inductance of a finite solenoid (Nagaoka): the long-coil limit

**The spec.** A single-layer coil (current sheet) of `N` turns, radius `a`, length `l` has

  `L = 4 μ₀ N² a²/(3 l²) · (√(4a² + l²) · J − 2a)`,
  `J = ∫₀^{π/2} [ (l²/(4a² + l²)) sin²t / √(1 − κ sin²t) + √(1 − κ sin²t) ] dt`,
  `κ = 4a²/(4a² + l²)`

(the Lorenz/Nagaoka formula written with complete elliptic integrals; H. Nagaoka, *J. Coll.
Sci. Tokyo* 27 (1909) 18; E. B. Rosa and F. W. Grover, *Bull. Bur. Standards* 8 (1912) 1; to
check). The formula itself is NOT derived here.

## Main results

* `nagaoka_long` (limit): for the long solenoid, `L / (μ₀ N² π a²/l) → 1` as `l → ∞` (the ideal
  infinite-solenoid inductance).

The parametric integral is continuous in `κ` (dominated by continuity on a compact interval) and
equals `∫₀^{π/2} (sin²t + 1) dt = 3π/4` at `κ = 0`.

## Not proved

Nagaoka's first end correction `1 − 8a/(3π l)` (it needs the next order of the
elliptic integrals).
-/

noncomputable section

namespace Stoodfast.Fields.EM.Nagaoka

open Real Set Filter Topology intervalIntegral

/-- Spec `solenoid-inductance-nagaoka`. -/
def nagaokaL (μ₀ N a l : ℝ) : ℝ :=
  4 * μ₀ * N ^ 2 * a ^ 2 / (3 * l ^ 2) *
    (sqrt (4 * a ^ 2 + l ^ 2) *
      (∫ t in (0:ℝ)..(π / 2), (l ^ 2 / (4 * a ^ 2 + l ^ 2)) * sin t ^ 2 /
          sqrt (1 - 4 * a ^ 2 * sin t ^ 2 / (4 * a ^ 2 + l ^ 2)) +
        sqrt (1 - 4 * a ^ 2 * sin t ^ 2 / (4 * a ^ 2 + l ^ 2))) - 2 * a)

/-- A globally continuous version of the integrand in terms of `κ`, equal to it for `κ ≤ 1/2`. -/
def F (κ t : ℝ) : ℝ :=
  (1 - κ) * sin t ^ 2 / sqrt (max (1 - κ * sin t ^ 2) (1 / 2)) + sqrt (1 - κ * sin t ^ 2)

/-- The integrand `F(κ, t)` is jointly continuous in `(κ, t)`. -/
lemma F_continuous : Continuous (Function.uncurry F) := by
  have hpos : ∀ p : ℝ × ℝ, sqrt (max (1 - p.1 * sin p.2 ^ 2) (1 / 2)) ≠ 0 := fun p =>
    (sqrt_pos.2 (lt_of_lt_of_le (by norm_num) (le_max_right _ _))).ne'
  have h1 : Continuous fun p : ℝ × ℝ => (1 - p.1) * sin p.2 ^ 2 := by fun_prop
  have h2 : Continuous fun p : ℝ × ℝ => sqrt (max (1 - p.1 * sin p.2 ^ 2) (1 / 2)) := by fun_prop
  have h3 : Continuous fun p : ℝ × ℝ => sqrt (1 - p.1 * sin p.2 ^ 2) := by fun_prop
  have : Function.uncurry F = fun p : ℝ × ℝ => (1 - p.1) * sin p.2 ^ 2 /
      sqrt (max (1 - p.1 * sin p.2 ^ 2) (1 / 2)) + sqrt (1 - p.1 * sin p.2 ^ 2) := by
    funext p; rfl
  rw [this]
  exact (Continuous.div (f := fun p : ℝ × ℝ => (1 - p.1) * sin p.2 ^ 2)
    (g := fun p : ℝ × ℝ => sqrt (max (1 - p.1 * sin p.2 ^ 2) (1 / 2))) h1 h2 hpos).add h3

/-- `G(κ) = ∫₀^{π/2} F(κ, t) dt` is continuous and `G(0) = 3π/4`. -/
lemma G_tendsto : Tendsto (fun κ => ∫ t in (0:ℝ)..(π / 2), F κ t) (𝓝 0) (𝓝 (3 * π / 4)) := by
  have hc := continuous_parametric_intervalIntegral_of_continuous' (μ := MeasureTheory.volume)
    F_continuous 0 (π / 2)
  have h0 : ∫ t in (0:ℝ)..(π / 2), F 0 t = 3 * π / 4 := by
    have : (fun t => F 0 t) = fun t => sin t ^ 2 + 1 := by
      funext t
      have : max (1:ℝ) 2⁻¹ = 1 := max_eq_left (by norm_num)
      simp [F, this]
    rw [this, intervalIntegral.integral_add, integral_sin_sq, integral_const]
    · simp; ring
    · exact (continuous_sin.pow 2).intervalIntegrable _ _
    · exact continuous_const.intervalIntegrable _ _
  rw [← h0]
  exact hc.tendsto 0

/-- **Long-solenoid limit.** `L / (μ₀ N² π a²/l) → 1` as `l → ∞`, for `a > 0`, `μ₀ N ≠ 0`. -/
theorem nagaoka_long {μ₀ N a : ℝ} (hμ : μ₀ ≠ 0) (hN : N ≠ 0) (ha : 0 < a) :
    Tendsto (fun l => nagaokaL μ₀ N a l / (μ₀ * N ^ 2 * π * a ^ 2 / l)) atTop (𝓝 1) := by
  set κ : ℝ → ℝ := fun l => 4 * a ^ 2 / (4 * a ^ 2 + l ^ 2)
  have hκ : Tendsto κ atTop (𝓝 0) := by
    have : Tendsto (fun l : ℝ => 4 * a ^ 2 + l ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
    exact tendsto_const_nhds.div_atTop this
  have hJ := G_tendsto.comp hκ
  -- `√(4a² + l²)/l → 1` and `2a/l → 0`
  have hr : Tendsto (fun l : ℝ => sqrt (4 * a ^ 2 + l ^ 2) / l) atTop (𝓝 1) := by
    have hinv : Tendsto (fun l : ℝ => (l ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
    have := ((tendsto_const_nhds (x := (1:ℝ))).add (hinv.const_mul (4 * a ^ 2))).sqrt
    rw [mul_zero, add_zero, sqrt_one] at this
    apply this.congr'
    filter_upwards [eventually_gt_atTop 0] with l hl
    rw [show 1 + 4 * a ^ 2 * (l ^ 2)⁻¹ = (4 * a ^ 2 + l ^ 2) / l ^ 2 by field_simp; ring,
      sqrt_div' _ (by positivity), sqrt_sq hl.le]
  have h2a : Tendsto (fun l : ℝ => 2 * a / l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := (((hr.mul hJ).sub h2a).const_mul (4 / (3 * π)))
  have hv : 4 / (3 * π) * (1 * (3 * π / 4) - 0) = 1 := by field_simp; ring
  rw [hv] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (2 * a)] with l hl
  have hl0 : 0 < l := by linarith
  have hκl : κ l ≤ 1 / 2 := by
    simp only [κ]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  -- on `[0, π/2]` the spec integrand equals `F (κ l) t`
  have hint : (∫ t in (0:ℝ)..(π / 2), (l ^ 2 / (4 * a ^ 2 + l ^ 2)) * sin t ^ 2 /
        sqrt (1 - 4 * a ^ 2 * sin t ^ 2 / (4 * a ^ 2 + l ^ 2)) +
        sqrt (1 - 4 * a ^ 2 * sin t ^ 2 / (4 * a ^ 2 + l ^ 2))) =
      ∫ t in (0:ℝ)..(π / 2), F (κ l) t := by
    apply intervalIntegral.integral_congr
    intro t _
    have hs : sin t ^ 2 ≤ 1 := by rw [sq_le_one_iff_abs_le_one]; exact abs_sin_le_one t
    have hmax : max (1 - κ l * sin t ^ 2) (1 / 2) = 1 - κ l * sin t ^ 2 := by
      apply max_eq_left
      have : κ l * sin t ^ 2 ≤ 1 / 2 := by
        have h0 : 0 ≤ κ l := by simp only [κ]; positivity
        nlinarith [sq_nonneg (sin t)]
      linarith
    simp only [F, hmax]
    have e1 : l ^ 2 / (4 * a ^ 2 + l ^ 2) = 1 - κ l := by
      simp only [κ]; field_simp; ring
    have e2 : 4 * a ^ 2 * sin t ^ 2 / (4 * a ^ 2 + l ^ 2) = κ l * sin t ^ 2 := by
      simp only [κ]; field_simp
    rw [e1, e2]
  simp only [Function.comp]
  unfold nagaokaL
  rw [hint]
  field_simp

end Stoodfast.Fields.EM.Nagaoka

end

#print axioms Stoodfast.Fields.EM.Nagaoka.G_tendsto
#print axioms Stoodfast.Fields.EM.Nagaoka.nagaoka_long
