/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · optics · the Sellmeier dispersion formula

**Formula (cited definition, empirical).** `n(λ) = √(1 + Σᵢ Bᵢ λ²/(λ² − λᵢ²))`, three terms
(W. Sellmeier, *Ann. Phys.* 219, 272 (1871), to check). Empirical: only consistency and limits
are proved.

## Main results

No `sorry`, no new axioms.
* `sellmeier_static`: `n(λ) → √(1 + B₁ + B₂ + B₃)` as `λ → ∞` (the static index, spec
  `limits[0]`).

## Not proved

The spec's second entry (the Cauchy form with an infrared correction,
valid for `λ₁, λ₂ ≪ λ ≪ λ₃`) is a first-order approximation in two small ratios, not a limit of
one variable; it is not formalised. The oscillator-model origin of the formula.
-/

noncomputable section

namespace Stoodfast.Fields.Optics.Dispersion

open Real Filter Topology

/-- `n(λ) = √(1 + B₁λ²/(λ² − λ₁²) + B₂λ²/(λ² − λ₂²) + B₃λ²/(λ² − λ₃²))`. -/
def sellmeier (B1 B2 B3 lam1 lam2 lam3 lam : ℝ) : ℝ :=
  √(1 + B1 * lam ^ 2 / (lam ^ 2 - lam1 ^ 2) + B2 * lam ^ 2 / (lam ^ 2 - lam2 ^ 2) +
    B3 * lam ^ 2 / (lam ^ 2 - lam3 ^ 2))

/-- Each Sellmeier term tends to its coefficient: `B λ²/(λ² − l²) → B` as `λ → ∞`. -/
lemma term_tendsto (B l : ℝ) :
    Tendsto (fun lam : ℝ => B * lam ^ 2 / (lam ^ 2 - l ^ 2)) atTop (𝓝 B) := by
  have h : Tendsto (fun lam : ℝ => l ^ 2 / lam ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have := (tendsto_const_nhds (x := B)).div ((tendsto_const_nhds (x := (1 : ℝ))).sub h)
    (by norm_num)
  rw [sub_zero, div_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop (|l| + 1)] with lam hlam
  have hl : 0 < lam := lt_of_le_of_lt (by positivity) hlam
  have h2 : l ^ 2 < lam ^ 2 := by
    rw [← sq_abs l]; exact pow_lt_pow_left₀ (by linarith) (abs_nonneg l) two_ne_zero
  have h3 : lam ^ 2 - l ^ 2 ≠ 0 := by linarith
  rw [Pi.div_apply]
  field_simp

/-- Static limit (spec `limits[0]`): `n(λ) → √(1 + B₁ + B₂ + B₃)` as `λ → ∞`. -/
theorem sellmeier_static (B1 B2 B3 lam1 lam2 lam3 : ℝ) :
    Tendsto (sellmeier B1 B2 B3 lam1 lam2 lam3) atTop (𝓝 (√(1 + B1 + B2 + B3))) := by
  have := ((((tendsto_const_nhds (x := (1 : ℝ))).add (term_tendsto B1 lam1)).add
    (term_tendsto B2 lam2)).add (term_tendsto B3 lam3)).sqrt
  exact this

end Stoodfast.Fields.Optics.Dispersion

#print axioms Stoodfast.Fields.Optics.Dispersion.sellmeier_static
