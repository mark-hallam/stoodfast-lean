/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · electromagnetism · capacitance of a sphere above a grounded plane: far-field limit

**The spec.** A conducting sphere of radius `R` whose lowest point is a gap `d` above a grounded
conducting plane has, by the method of images (an infinite sequence of image charges),

  `C = 4π ε₀ R sinh α · Σ_{n ≥ 1} 1/sinh(n α)`,  `α = arcosh(1 + d/R)`

(W. R. Smythe, *Static and Dynamic Electricity*, 3rd ed., 1968, §5.08; J. D. Jackson,
*Classical Electrodynamics*, 3rd ed., ch. 2 problems; to check). The image construction is NOT
formalised; the series is taken as given.

## Main results

* `summable_series`: the series converges for `α > 0`.
* `capacitance_split`: `C/(4π ε₀ R) = 1 + R/(2(R + d)) + ρ(d)`, exactly: the first term is the
  isolated sphere and the second (the `n = 2` term, `sinh α / sinh 2α = 1/(2 cosh α)`) is the
  first image correction.
* `spherePlane_far` (limit): the correction beyond the isolated sphere is asymptotically the
  first image term, `(C/(4π ε₀ R) − 1) / (R/(2(R + d))) → 1` as `d → ∞`.
* `spherePlane_far_ratio`: in particular `C / (4π ε₀ R (1 + R/(2(R + d)))) → 1`.

## Not proved

The near-contact logarithmic limit; the image-charge derivation of the series.
-/

noncomputable section

namespace Stoodfast.Fields.EM.SpherePlane

open Real Set Filter Topology

/-- The series `Σ_{n ≥ 1} 1/sinh(n α)`, indexed from `n + 1`. -/
def series (α : ℝ) : ℝ := ∑' n : ℕ, 1 / sinh ((n + 1) * α)

/-- Spec `sphere-plane-capacitance`. -/
def capacitance (ε₀ R d : ℝ) : ℝ :=
  4 * π * ε₀ * R * sinh (arcosh (1 + d / R)) * series (arcosh (1 + d / R))

/-- `sinh α / sinh((n + 1) α) ≤ 2 e^{−n α}` for `α > 0`. -/
lemma ratio_le {α : ℝ} (hα : 0 < α) (n : ℕ) :
    sinh α / sinh ((n + 1) * α) ≤ 2 * exp (-(n * α)) := by
  have hs : 0 < sinh α := sinh_pos_iff.2 hα
  have hn : 0 ≤ (n : ℝ) * α := by positivity
  have hsn : 0 < sinh ((n + 1) * α) := sinh_pos_iff.2 (by positivity)
  have hadd : sinh ((n + 1) * α) = sinh (n * α) * cosh α + cosh (n * α) * sinh α := by
    rw [show ((n:ℝ) + 1) * α = n * α + α by ring, sinh_add]
  have h1 : 0 ≤ sinh (n * α) * cosh α :=
    mul_nonneg (sinh_nonneg_iff.2 hn) (cosh_pos α).le
  have h2 : exp (n * α) / 2 ≤ cosh (n * α) := by
    rw [cosh_eq]; have := exp_pos (-(n * α)); linarith
  have h3 : exp (n * α) / 2 * sinh α ≤ sinh ((n + 1) * α) := by
    rw [hadd]; nlinarith
  rw [div_le_iff₀ hsn]
  have he : exp (-(n * α)) * exp (n * α) = 1 := by rw [← exp_add]; simp
  nlinarith [exp_pos (-(n * α))]

/-- Geometric bound on the terms: `1/sinh((n + 1) α) ≤ (2/sinh α) e^{−α n}` for `α > 0`. -/
lemma term_le {α : ℝ} (hα : 0 < α) (n : ℕ) :
    1 / sinh ((n + 1) * α) ≤ 2 / sinh α * exp (-α) ^ n := by
  have hs : 0 < sinh α := sinh_pos_iff.2 hα
  have := ratio_le hα n
  rw [← exp_nat_mul, show (n:ℝ) * -α = -(n * α) by ring]
  rw [div_le_iff₀ (sinh_pos_iff.2 (by positivity))] at this ⊢
  have e : 2 / sinh α * exp (-(n * α)) * sinh ((n + 1) * α) =
      (2 * exp (-(n * α)) * sinh ((n + 1) * α)) / sinh α := by ring
  rw [e, le_div_iff₀ hs]
  linarith

/-- Each term `1/sinh((n + 1) α)` of the series is positive for `α > 0`. -/
lemma term_pos {α : ℝ} (hα : 0 < α) (n : ℕ) : 0 < 1 / sinh ((n + 1) * α) :=
  one_div_pos.2 (sinh_pos_iff.2 (by positivity))

/-- The series `Σ_{n ≥ 1} 1/sinh(n α)` converges for `α > 0`. -/
theorem summable_series {α : ℝ} (hα : 0 < α) :
    Summable (fun n : ℕ => 1 / sinh ((n + 1) * α)) := by
  have hg : Summable (fun n : ℕ => 2 / sinh α * exp (-α) ^ n) :=
    (summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.2 (by linarith))).mul_left _
  exact Summable.of_nonneg_of_le (fun n => (term_pos hα n).le) (term_le hα) hg

/-- The remainder `sinh α · Σ_{n ≥ 3} 1/sinh(n α)`. -/
def remainder (α : ℝ) : ℝ := sinh α * ∑' n : ℕ, 1 / sinh ((n + 3) * α)

/-- Splitting off the first two terms: `sinh α · Σ = 1 + 1/(2 cosh α) + remainder α`. -/
lemma series_split {α : ℝ} (hα : 0 < α) :
    sinh α * series α = 1 + 1 / (2 * cosh α) + remainder α := by
  have hs : 0 < sinh α := sinh_pos_iff.2 hα
  have hsum := summable_series hα
  unfold series remainder
  rw [← hsum.sum_add_tsum_nat_add 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    zero_add, Nat.cast_add, Nat.cast_ofNat]
  have e : ∀ n : ℕ, ((n : ℝ) + 2 + 1) = (n : ℝ) + 3 := fun n => by ring
  simp only [e]
  rw [show ((1:ℝ) + 1) * α = 2 * α by ring, sinh_two_mul]
  have hc : 0 < cosh α := cosh_pos α
  field_simp

/-- The remainder `sinh α · Σ_{n ≥ 3} 1/sinh(n α)` is nonnegative for `α > 0`. -/
lemma remainder_nonneg {α : ℝ} (hα : 0 < α) : 0 ≤ remainder α := by
  unfold remainder
  apply mul_nonneg (sinh_pos_iff.2 hα).le
  apply tsum_nonneg
  intro n
  exact one_div_nonneg.2 (sinh_pos_iff.2 (by positivity)).le

/-- Bound on the remainder: `remainder α ≤ 2 e^{−2α}/(1 − e^{−α})` for `α > 0`. -/
lemma remainder_le {α : ℝ} (hα : 0 < α) :
    remainder α ≤ 2 * exp (-(2 * α)) / (1 - exp (-α)) := by
  have hs : 0 < sinh α := sinh_pos_iff.2 hα
  have hq : exp (-α) < 1 := exp_lt_one_iff.2 (by linarith)
  have hsum3 : Summable (fun n : ℕ => 1 / sinh ((n + 3) * α)) := by
    have := (summable_series hα).comp_injective (add_left_injective 2)
    refine this.congr (fun n => ?_)
    simp only [Function.comp, Nat.cast_add, Nat.cast_ofNat]
    ring_nf
  have hb : ∀ n : ℕ, 1 / sinh ((n + 3) * α) ≤ 2 / sinh α * (exp (-α) ^ 2 * exp (-α) ^ n) := by
    intro n
    have := term_le hα (n + 2)
    simp only [Nat.cast_add, Nat.cast_ofNat] at this
    rw [show (n : ℝ) + 2 + 1 = n + 3 by ring, pow_add] at this
    linarith [this]
  have hg : Summable (fun n : ℕ => 2 / sinh α * (exp (-α) ^ 2 * exp (-α) ^ n)) :=
    ((summable_geometric_of_lt_one (exp_pos _).le hq).mul_left _).mul_left _
  have hle := Summable.tsum_le_tsum hb hsum3 hg
  rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (exp_pos _).le hq] at hle
  unfold remainder
  calc sinh α * ∑' n : ℕ, 1 / sinh ((n + 3) * α)
      ≤ sinh α * (2 / sinh α * (exp (-α) ^ 2 * (1 - exp (-α))⁻¹)) :=
        mul_le_mul_of_nonneg_left hle hs.le
    _ = 2 * exp (-(2 * α)) / (1 - exp (-α)) := by
        rw [← exp_nat_mul]; push_cast
        have : 1 - exp (-α) ≠ 0 := by linarith
        field_simp

/-- **Exact split.** `C/(4π ε₀ R) = 1 + R/(2(R + d)) + remainder` for `R, d > 0`. -/
theorem capacitance_split {ε₀ R d : ℝ} (hε : ε₀ ≠ 0) (hR : 0 < R) (hd : 0 < d) :
    capacitance ε₀ R d / (4 * π * ε₀ * R) =
      1 + R / (2 * (R + d)) + remainder (arcosh (1 + d / R)) := by
  have hx : 1 < 1 + d / R := by have := div_pos hd hR; linarith
  have hα : 0 < arcosh (1 + d / R) := arcosh_pos hx
  have hsplit := series_split hα
  rw [cosh_arcosh hx.le] at hsplit
  unfold capacitance
  rw [show 4 * π * ε₀ * R * sinh (arcosh (1 + d / R)) * series (arcosh (1 + d / R)) =
    4 * π * ε₀ * R * (sinh (arcosh (1 + d / R)) * series (arcosh (1 + d / R))) by ring, hsplit]
  have : 1 / (2 * (1 + d / R)) = R / (2 * (R + d)) := by field_simp
  rw [this]
  field_simp

/-- **Far-field limit.** `(C/(4π ε₀ R) − 1)/(R/(2(R + d))) → 1` as `d → ∞`. -/
theorem spherePlane_far {ε₀ R : ℝ} (hε : ε₀ ≠ 0) (hR : 0 < R) :
    Tendsto (fun d => (capacitance ε₀ R d / (4 * π * ε₀ * R) - 1) / (R / (2 * (R + d))))
      atTop (𝓝 1) := by
  -- `α = arcosh(1 + d/R) → ∞`
  have hα : Tendsto (fun d : ℝ => arcosh (1 + d / R)) atTop atTop := by
    have hx : Tendsto (fun d : ℝ => 1 + d / R) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 (tendsto_id.atTop_div_const hR)
    refine tendsto_atTop_mono' _ ?_ (tendsto_log_atTop.comp hx)
    filter_upwards [hx.eventually_ge_atTop 1] with d hd
    simp only [Function.comp, arcosh]
    apply log_le_log (by linarith)
    have := sqrt_nonneg ((1 + d / R) ^ 2 - 1)
    linarith
  -- `2 cosh α · remainder α → 0`
  have hz : Tendsto (fun α : ℝ => 4 * exp (-α) / (1 - exp (-α))) atTop (𝓝 0) := by
    have he : Tendsto (fun α : ℝ => exp (-α)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
    have := (he.const_mul 4).div (tendsto_const_nhds.sub he) (show (1:ℝ) - 0 ≠ 0 by norm_num)
    rw [mul_zero, zero_div] at this
    exact this
  have hrem : Tendsto (fun α : ℝ => 2 * cosh α * remainder α) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hz
    · filter_upwards [eventually_gt_atTop 0] with α hα
      exact mul_nonneg (by positivity) (remainder_nonneg hα)
    · filter_upwards [eventually_gt_atTop 0] with α hα
      have hq : exp (-α) < 1 := exp_lt_one_iff.2 (by linarith)
      have h1 : 0 < 1 - exp (-α) := by linarith
      have hc : cosh α ≤ exp α := by
        rw [cosh_eq]; have := exp_le_exp.2 (show -α ≤ α by linarith); linarith
      calc 2 * cosh α * remainder α ≤ 2 * exp α * (2 * exp (-(2 * α)) / (1 - exp (-α))) := by
            apply mul_le_mul (by linarith) (remainder_le hα) (remainder_nonneg hα) (by positivity)
        _ = 4 * exp (-α) / (1 - exp (-α)) := by
            rw [show -(2 * α) = -α + -α by ring, exp_add]
            have : exp α * exp (-α) = 1 := by rw [← exp_add]; simp
            field_simp
            nlinarith [this]
  have h := ((hrem.comp hα).const_add 1)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with d hd
  have hx : 1 < 1 + d / R := by have := div_pos hd hR; linarith
  simp only [Function.comp]
  rw [capacitance_split hε hR hd, cosh_arcosh hx.le]
  field_simp
  ring

/-- **Far-field limit, ratio form.** `C / (4π ε₀ R (1 + R/(2(R + d)))) → 1` as `d → ∞`. -/
theorem spherePlane_far_ratio {ε₀ R : ℝ} (hε : ε₀ ≠ 0) (hR : 0 < R) :
    Tendsto (fun d => capacitance ε₀ R d / (4 * π * ε₀ * R * (1 + R / (2 * (R + d)))))
      atTop (𝓝 1) := by
  have h := spherePlane_far hε hR
  have hs : Tendsto (fun d : ℝ => R / (2 * (R + d))) atTop (𝓝 0) := by
    have : Tendsto (fun d : ℝ => 2 * (R + d)) atTop atTop :=
      (tendsto_atTop_add_const_left _ R tendsto_id).const_mul_atTop two_pos
    exact tendsto_const_nhds.div_atTop this
  -- `C/(4πε₀R) = 1 + s (1 + (ratio − 1))`
  have h2 := ((h.sub_const 1).mul hs).add hs |>.const_add 1
  simp only [sub_self, zero_mul, add_zero] at h2
  have h3 := h2.div ((hs.const_add 1)) (by norm_num)
  rw [add_zero, div_one] at h3
  apply h3.congr'
  filter_upwards [eventually_gt_atTop 0] with d hd
  have hs0 : R / (2 * (R + d)) ≠ 0 := by positivity
  have h1 : 1 + R / (2 * (R + d)) ≠ 0 := by positivity
  simp only [Pi.div_apply]
  field_simp
  ring

end Stoodfast.Fields.EM.SpherePlane

end

#print axioms Stoodfast.Fields.EM.SpherePlane.summable_series
#print axioms Stoodfast.Fields.EM.SpherePlane.capacitance_split
#print axioms Stoodfast.Fields.EM.SpherePlane.spherePlane_far
#print axioms Stoodfast.Fields.EM.SpherePlane.spherePlane_far_ratio
