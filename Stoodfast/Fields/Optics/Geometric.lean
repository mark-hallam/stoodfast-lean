/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · optics · paraxial thick lens and prism deviation

**Formulas (cited definitions).**
* Thick-lens focal length (paraxial optics, lens of relative index `n` in a uniform medium):
  `f = 1/((n − 1)(1/R₁ − 1/R₂ + (n − 1)d/(n R₁ R₂)))` (C. F. Gauss, *Dioptrische
  Untersuchungen* (1841); E. Hecht, *Optics*, thick-lens section, to check).
* Deviation of a ray by a prism of apex angle `A` and index `n` at incidence `θᵢ` (Snell's law
  at both faces): `D = θᵢ + asin(n sin(A − asin(sin θᵢ/n))) − A` (Hecht, prism section, to
  check).

## Main results

No `sorry`, no new axioms.
* `focal_thin`: at `d = 0` the formula is the lensmaker's equation.
* `focal_tendsto_thin`: `f → 1/((n − 1)(1/R₁ − 1/R₂))` as `d → 0`.
* `focal_ball`: for a ball lens (`R₂ = −R₁`, `d = 2R₁`), `f = n R₁/(2(n − 1))` exactly.
* `deviation_symmetric`: at the symmetric incidence `θᵢ = asin(n sin(A/2))` (when
  `0 ≤ A ≤ π` and `n sin(A/2) ≤ 1`), `D = 2 asin(n sin(A/2)) − A` exactly (minimum-deviation
  configuration; that it is the *minimum* is NOT proved).
* `deviation_thin_prism`: at normal incidence, `D/((n − 1)A) → 1` as `A → 0` (thin prism).

## Not proved

The paraxial derivations; that the symmetric passage minimises `D`;
the thin-prism law away from normal incidence.
-/

noncomputable section

namespace Stoodfast.Fields.Optics.Geometric

open Real Filter Topology

/-- Thick-lens focal length. -/
def focal (n R1 R2 d : ℝ) : ℝ := 1 / ((n - 1) * (1 / R1 - 1 / R2 + (n - 1) * d / (n * R1 * R2)))

/-- Thin lens (spec `limits[0]`), exact at `d = 0`. -/
theorem focal_thin (n R1 R2 : ℝ) : focal n R1 R2 0 = 1 / ((n - 1) * (1 / R1 - 1 / R2)) := by
  simp [focal]

/-- Thin-lens limit: when the lensmaker's denominator is nonzero,
`f → 1/((n − 1)(1/R₁ − 1/R₂))` as `d → 0`. -/
theorem focal_tendsto_thin {n R1 R2 : ℝ} (h : (n - 1) * (1 / R1 - 1 / R2) ≠ 0) :
    Tendsto (focal n R1 R2) (𝓝 0) (𝓝 (1 / ((n - 1) * (1 / R1 - 1 / R2)))) := by
  rw [← focal_thin]
  have hg : Continuous (fun d : ℝ => (n - 1) * (1 / R1 - 1 / R2 + (n - 1) * d / (n * R1 * R2))) :=
    continuous_const.mul (continuous_const.add ((continuous_const.mul continuous_id).div_const _))
  have hne : (n - 1) * (1 / R1 - 1 / R2 + (n - 1) * 0 / (n * R1 * R2)) ≠ 0 := by
    rw [mul_zero, zero_div, add_zero]; exact h
  exact (continuousAt_const.div hg.continuousAt hne).tendsto

/-- Ball lens (spec `limits[1]`): `R₂ = −R₁`, `d = 2R₁` gives `f = n R₁/(2(n − 1))`. -/
theorem focal_ball {n R : ℝ} (hn : n ≠ 0) (hn1 : n ≠ 1) (hR : R ≠ 0) :
    focal n R (-R) (2 * R) = n * R / (2 * (n - 1)) := by
  unfold focal
  have h1 : n - 1 ≠ 0 := sub_ne_zero.2 hn1
  have e : (n - 1) * (1 / R - 1 / -R + (n - 1) * (2 * R) / (n * R * -R)) =
      2 * (n - 1) / (n * R) := by field_simp; ring
  rw [e, one_div_div]

/-- Prism deviation `D = θᵢ + asin(n sin(A − asin(sin θᵢ/n))) − A`. -/
def deviation (n A θi : ℝ) : ℝ := θi + arcsin (n * sin (A - arcsin (sin θi / n))) - A

/-- Symmetric passage (spec `limits[1]`): `D = 2 asin(n sin(A/2)) − A` at
`θᵢ = asin(n sin(A/2))`. -/
theorem deviation_symmetric {n A : ℝ} (hn : 0 < n) (hA0 : 0 ≤ A) (hAπ : A ≤ π)
    (h1 : n * sin (A / 2) ≤ 1) :
    deviation n A (arcsin (n * sin (A / 2))) = 2 * arcsin (n * sin (A / 2)) - A := by
  have hs0 : 0 ≤ sin (A / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hlo : -1 ≤ n * sin (A / 2) := by nlinarith
  unfold deviation
  rw [sin_arcsin hlo h1, mul_div_cancel_left₀ _ hn.ne',
    arcsin_sin (by linarith [pi_pos]) (by linarith), show A - A / 2 = A / 2 by ring]
  ring

/-- `A ↦ asin(n sin A)` has derivative `n` at `A = 0`. -/
lemma hasDerivAt_asin_n_sin {n : ℝ} : HasDerivAt (fun A => arcsin (n * sin A)) n 0 := by
  have hin : HasDerivAt (fun A => n * sin A) (n * cos 0) 0 := (hasDerivAt_sin 0).const_mul n
  have ha : HasDerivAt arcsin (1 / √(1 - 0 ^ 2)) (n * sin 0) := by
    rw [sin_zero, mul_zero]
    exact Real.hasDerivAt_arcsin (by norm_num) (by norm_num)
  have := ha.comp (0 : ℝ) hin
  convert this using 1
  · rfl
  · simp

/-- Thin prism at normal incidence (spec `limits[0]`): `D/((n − 1)A) → 1` as `A → 0`. -/
theorem deviation_thin_prism {n : ℝ} (hn1 : n ≠ 1) :
    Tendsto (fun A => deviation n A 0 / ((n - 1) * A)) (𝓝[≠] 0) (𝓝 1) := by
  have h := (hasDerivAt_asin_n_sin (n := n)).sub (hasDerivAt_id (0 : ℝ))
  have hs := (hasDerivAt_iff_tendsto_slope.1 h).div_const (n - 1)
  rw [div_self (sub_ne_zero.2 hn1)] at hs
  refine hs.congr (fun A => ?_)
  rw [slope_def_field]
  simp [deviation]
  field_simp

end Stoodfast.Fields.Optics.Geometric

#print axioms Stoodfast.Fields.Optics.Geometric.focal_thin
#print axioms Stoodfast.Fields.Optics.Geometric.focal_tendsto_thin
#print axioms Stoodfast.Fields.Optics.Geometric.focal_ball
#print axioms Stoodfast.Fields.Optics.Geometric.deviation_symmetric
#print axioms Stoodfast.Fields.Optics.Geometric.deviation_thin_prism
