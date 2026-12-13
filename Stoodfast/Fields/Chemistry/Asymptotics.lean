/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · chemistry · elementary limits used by the chemistry and biophysics links

Small limit lemmas that many closed-form laws reduce to: a saturating ratio at large argument
and the first two orders of the exponential at small argument. Pure mathematics.

## Main results

* `tendsto_mul_div_mul_add_atTop`: `a x/(a x + b) → 1` as `x → ∞` (`a > 0`).
* `tendsto_const_div_mul_add_atTop`: `c/(a x + b) → 0` as `x → ∞` (`a > 0`).
* `tendsto_exp_sub_one_div`: `(eˣ − 1)/x → 1` as `x → 0`.
* `tendsto_div_exp_sub_one`: `x/(eˣ − 1) → 1` as `x → 0`.
* `tendsto_one_sub_exp_neg_div`: `(1 − e⁻ˣ)/x → 1` as `x → 0`.
* `tendsto_exp_neg_second_order`: `(e⁻ˣ − 1 + x)/x² → 1/2` as `x → 0`.

## Assumptions

None.

## Not proved

Nothing physical is claimed in this file.
-/

noncomputable section

namespace Stoodfast.Fields.Chemistry.Asymptotics

open Real Filter Topology

/-- `a x + b → ∞` as `x → ∞` when `a > 0`. -/
theorem tendsto_mul_add_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x : ℝ => a * x + b) atTop atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop ha)

/-- `c/(a x + b) → 0` as `x → ∞` when `a > 0`. -/
theorem tendsto_const_div_mul_add_atTop {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    Tendsto (fun x : ℝ => c / (a * x + b)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_mul_add_atTop ha b)

/-- `a x/(a x + b) → 1` as `x → ∞` when `a > 0`. -/
theorem tendsto_mul_div_mul_add_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x : ℝ => a * x / (a * x + b)) atTop (𝓝 1) := by
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_mul_add_atTop ha b b)
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [(tendsto_mul_add_atTop ha b).eventually_gt_atTop 0] with x hx
  rw [eq_div_iff hx.ne', sub_mul, div_mul_cancel₀ _ hx.ne']
  ring

/-- `(eˣ − 1)/x → 1` as `x → 0`. -/
theorem tendsto_exp_sub_one_div :
    Tendsto (fun x : ℝ => (exp x - 1) / x) (𝓝[≠] 0) (𝓝 1) := by
  have h : HasDerivAt (fun x : ℝ => exp x) 1 0 := by simpa using Real.hasDerivAt_exp 0
  refine h.tendsto_slope_zero.congr' ?_
  filter_upwards with x
  simp [div_eq_inv_mul]

/-- `x/(eˣ − 1) → 1` as `x → 0`. -/
theorem tendsto_div_exp_sub_one :
    Tendsto (fun x : ℝ => x / (exp x - 1)) (𝓝[≠] 0) (𝓝 1) := by
  have h := tendsto_exp_sub_one_div.inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr' ?_
  filter_upwards with x
  simp [inv_div]

/-- `(1 − e⁻ˣ)/x → 1` as `x → 0`. -/
theorem tendsto_one_sub_exp_neg_div :
    Tendsto (fun x : ℝ => (1 - exp (-x)) / x) (𝓝[≠] 0) (𝓝 1) := by
  have h : HasDerivAt (fun x : ℝ => 1 - exp (-x)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub 1
  refine h.tendsto_slope_zero.congr' ?_
  filter_upwards with x
  simp [div_eq_inv_mul]

/-- `(e⁻ˣ − 1 + x)/x² → 1/2` as `x → 0`: the second-order term of the exponential. -/
theorem tendsto_exp_neg_second_order :
    Tendsto (fun x : ℝ => (exp (-x) - 1 + x) / x ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have habs : Tendsto (fun x : ℝ => |x|) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_abs.tendsto (0 : ℝ))
  have hb : Tendsto (fun x : ℝ => |x|) (𝓝[≠] 0) (𝓝 0) := habs.mono_left nhdsWithin_le_nhds
  have hnear : ∀ᶠ x : ℝ in 𝓝[≠] 0, |x| ≤ 1 :=
    (habs.eventually (eventually_le_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ hb
  filter_upwards [hnear, self_mem_nhdsWithin] with x hx hx0
  have hx0' : x ≠ 0 := hx0
  have hB := Real.exp_bound (x := -x) (by rwa [abs_neg]) (n := 3) (by norm_num)
  have hs : ∑ m ∈ Finset.range 3, (-x) ^ m / (m.factorial : ℝ) = 1 - x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    ring
  have hc : ((Nat.succ 3 : ℕ) : ℝ) / ((Nat.factorial 3 : ℕ) * (3 : ℕ)) = 2 / 9 := by
    norm_num [Nat.factorial]
  rw [hs, abs_neg, hc] at hB
  have hx2 : 0 < x ^ 2 := by positivity
  have e : (exp (-x) - 1 + x) / x ^ 2 - 1 / 2 = (exp (-x) - (1 - x + x ^ 2 / 2)) / x ^ 2 := by
    field_simp
    ring
  have h3 : |x| ^ 3 = |x| * x ^ 2 := by
    rw [← sq_abs x]
    ring
  rw [Real.norm_eq_abs, e, abs_div, abs_of_pos hx2, div_le_iff₀ hx2]
  nlinarith [abs_nonneg x, mul_nonneg (abs_nonneg x) hx2.le]

end Stoodfast.Fields.Chemistry.Asymptotics

#print axioms Stoodfast.Fields.Chemistry.Asymptotics.tendsto_mul_div_mul_add_atTop
#print axioms Stoodfast.Fields.Chemistry.Asymptotics.tendsto_div_exp_sub_one
#print axioms Stoodfast.Fields.Chemistry.Asymptotics.tendsto_exp_neg_second_order
