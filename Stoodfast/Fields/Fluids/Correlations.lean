/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · fluids · drag and friction correlations: well-posedness and limits only

Two specs whose formulas are not derived from a model here.

1. **Colebrook–White friction factor** (C. F. Colebrook, *J. Inst. Civil Eng.* 11 (1939) 133):
   `1/√f = −2 log₁₀(r/3.7 + 2.51/(Re √f))`. This is an **empirical correlation** (an
   interpolation between the smooth- and rough-pipe laws), so only its mathematical
   well-posedness and a stated limit are proved. With `x = 1/√f` the spec solves
   `x + 2 ln(r/3.7 + 2.51 x/Re)/ln 10 = 0` for `x` and returns `f = 1/x²`.
2. **Oseen drag on a sphere** (C. W. Oseen, 1910; Lamb, *Hydrodynamics*, 6th ed., §343, to
   check): `C_D = 24/Re · (1 + 3 Re/16)`. NOT derived (Oseen's linearisation is not
   formalised).

## Main results

* `colebrook_existsUnique`: for `Re > 0` and `0 < r < 3.7` the Colebrook equation has
  exactly one positive root.
* `colebrook_rough` (limit): as `Re → ∞`, `f → 1/(2 ln(3.7/r)/ln 10)²` (von
  Kármán–Nikuradse fully rough law).
* `oseen_stokes`: `C_D / (24/Re) → 1` as `Re → 0⁺` (Stokes drag).
* `oseen_eq`: the algebraic form `C_D = 24/Re + 9/2`.

## Not proved

The Colebrook smooth-wall limit (it is stated through the Lambert W function, which is
not available here); Oseen's linearisation.
-/

noncomputable section

namespace Stoodfast.Fields.Fluids.Correlations

open Real Set Filter Topology

/-! ## Colebrook–White -/

/-- The Colebrook residual in `x = 1/√f`: `x + 2 ln(r/3.7 + 2.51 x/Re)/ln 10`. -/
def colebrookResidual (r Re x : ℝ) : ℝ := x + 2 * log (r / 3.7 + 2.51 * x / Re) / log 10

/-- `ln 10 > 0`. -/
lemma log10_pos : 0 < log 10 := log_pos (by norm_num)

/-- For `r, Re > 0` the Colebrook residual is strictly increasing on `[0, ∞)`. -/
lemma colebrookResidual_strictMonoOn {r Re : ℝ} (hr : 0 < r) (hRe : 0 < Re) :
    StrictMonoOn (colebrookResidual r Re) (Ici 0) := by
  intro x hx y hy hxy
  have hx : (0:ℝ) ≤ x := hx
  have h1 : 0 < r / 3.7 + 2.51 * x / Re := by positivity
  have h2 : r / 3.7 + 2.51 * x / Re ≤ r / 3.7 + 2.51 * y / Re := by
    have : 2.51 * x / Re ≤ 2.51 * y / Re := by
      apply div_le_div_of_nonneg_right _ hRe.le; linarith
    linarith
  have := log_le_log h1 h2
  unfold colebrookResidual
  have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num : (0:ℝ) ≤ 2))
    log10_pos.le
  linarith

/-- For `r, Re > 0` the Colebrook residual is continuous on `[0, ∞)`. -/
lemma colebrookResidual_continuousOn {r Re : ℝ} (hr : 0 < r) (hRe : 0 < Re) :
    ContinuousOn (colebrookResidual r Re) (Ici 0) := by
  unfold colebrookResidual
  apply ContinuousOn.add continuousOn_id
  apply ContinuousOn.div_const
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.log (by fun_prop)
  intro x hx
  have hx : (0:ℝ) ≤ x := hx
  exact (by positivity : (0:ℝ) < r / 3.7 + 2.51 * x / Re).ne'

/-- **Well-posedness.** For `Re > 0` and `0 < r < 3.7` the Colebrook equation has exactly one
positive root `x = 1/√f`. -/
theorem colebrook_existsUnique {r Re : ℝ} (hr : 0 < r) (hr' : r < 3.7) (hRe : 0 < Re) :
    ∃! x, 0 < x ∧ colebrookResidual r Re x = 0 := by
  have h0 : colebrookResidual r Re 0 < 0 := by
    unfold colebrookResidual
    have : log (r / 3.7) < 0 :=
      log_neg (by positivity) (by rw [div_lt_one (by norm_num)]; exact hr')
    simp only [mul_zero, zero_div, add_zero, zero_add]
    exact div_neg_of_neg_of_pos (by linarith) log10_pos
  set x1 := max 1 (Re / 2.51)
  have hx1 : 0 < x1 := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hF1 : 0 < colebrookResidual r Re x1 := by
    unfold colebrookResidual
    have harg : 1 ≤ r / 3.7 + 2.51 * x1 / Re := by
      have : 1 ≤ 2.51 * x1 / Re := by
        rw [le_div_iff₀ hRe]
        have h1 : Re / 2.51 ≤ x1 := le_max_right 1 (Re / 2.51)
        have h2 : Re / 2.51 * 2.51 ≤ x1 * 2.51 :=
          mul_le_mul_of_nonneg_right h1 (by norm_num)
        rw [div_mul_cancel₀ _ (by norm_num)] at h2
        linarith
      have : 0 ≤ r / 3.7 := by positivity
      linarith
    have := log_nonneg harg
    have := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) this) log10_pos.le
    linarith
  have hcont := (colebrookResidual_continuousOn hr hRe).mono
    (fun x hx => hx.1 : Icc (0:ℝ) x1 ⊆ Ici 0)
  obtain ⟨x, hxI, hx⟩ := intermediate_value_Icc hx1.le hcont ⟨h0.le, hF1.le⟩
  have hxpos : 0 < x := by
    rcases eq_or_lt_of_le hxI.1 with h | h
    · subst h; linarith
    · exact h
  refine ⟨x, ⟨hxpos, hx⟩, fun y ⟨hy, hy0⟩ => ?_⟩
  exact (colebrookResidual_strictMonoOn hr hRe).injOn (le_of_lt hy) (le_of_lt hxpos)
    (hy0.trans hx.symm)

/-- The positive root of the Colebrook equation (the spec's `root(..., x, 7)`), or `0` if there
is none. -/
def colebrookRoot (r Re : ℝ) : ℝ :=
  haveI := Classical.propDecidable
  if h : ∃ x, 0 < x ∧ colebrookResidual r Re x = 0 then h.choose else 0

/-- Spec `colebrook-friction-factor`: `f = 1/x²` with `x` the Colebrook root. -/
def colebrookFactor (Re r : ℝ) : ℝ := 1 / colebrookRoot r Re ^ 2

/-- For `Re > 0` and `0 < r < 3.7`, `colebrookRoot r Re` is a positive root of the Colebrook
residual. -/
lemma colebrookRoot_spec {r Re : ℝ} (hr : 0 < r) (hr' : r < 3.7) (hRe : 0 < Re) :
    0 < colebrookRoot r Re ∧ colebrookResidual r Re (colebrookRoot r Re) = 0 := by
  have hex : ∃ x, 0 < x ∧ colebrookResidual r Re x = 0 :=
    (colebrook_existsUnique hr hr' hRe).exists
  unfold colebrookRoot
  split_ifs
  exact hex.choose_spec

/-- **Fully rough limit.** As `Re → ∞`, `f → 1/(2 ln(3.7/r)/ln 10)²`. -/
theorem colebrook_rough {r : ℝ} (hr : 0 < r) (hr' : r < 3.7) :
    Tendsto (fun Re => colebrookFactor Re r) atTop (𝓝 (1 / (2 * log (3.7 / r) / log 10) ^ 2)) := by
  set xinf := -(2 * log (r / 3.7) / log 10)
  have ha : 0 < r / 3.7 := by positivity
  -- the root is bounded by `xinf`
  have hbound : ∀ Re, 0 < Re → 0 < colebrookRoot r Re ∧ colebrookRoot r Re ≤ xinf := by
    intro Re hRe
    obtain ⟨hpos, hzero⟩ := colebrookRoot_spec hr hr' hRe
    refine ⟨hpos, ?_⟩
    unfold colebrookResidual at hzero
    have hle : log (r / 3.7) ≤ log (r / 3.7 + 2.51 * colebrookRoot r Re / Re) :=
      log_le_log ha (by have : 0 ≤ 2.51 * colebrookRoot r Re / Re := by positivity
                        linarith)
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 2))
      log10_pos.le
    simp only [xinf]
    linarith
  -- the argument of the logarithm tends to `r/3.7`
  have harg : Tendsto (fun Re => r / 3.7 + 2.51 * colebrookRoot r Re / Re) atTop (𝓝 (r / 3.7)) := by
    have hz : Tendsto (fun Re => 2.51 * colebrookRoot r Re / Re) atTop (𝓝 0) := by
      have hw : Tendsto (fun Re : ℝ => 2.51 * xinf * Re⁻¹) atTop (𝓝 (2.51 * xinf * 0)) :=
        tendsto_const_nhds.mul tendsto_inv_atTop_zero
      rw [mul_zero] at hw
      apply squeeze_zero' _ _ hw
      · filter_upwards [eventually_gt_atTop 0] with Re hRe
        have := (hbound Re hRe).1
        positivity
      · filter_upwards [eventually_gt_atTop 0] with Re hRe
        rw [div_eq_mul_inv]
        have := (hbound Re hRe).2
        have : 0 < Re⁻¹ := inv_pos.2 hRe
        nlinarith
    simpa using (tendsto_const_nhds (x := r / 3.7)).add hz
  -- so the root tends to `xinf`
  have hroot : Tendsto (fun Re => colebrookRoot r Re) atTop (𝓝 xinf) := by
    have h := ((continuousAt_log ha.ne').tendsto.comp harg).const_mul 2 |>.div_const (log 10)
      |>.neg
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with Re hRe
    have := (colebrookRoot_spec hr hr' hRe).2
    unfold colebrookResidual at this
    simp only [Function.comp]
    linarith
  have hxinf : xinf = 2 * log (3.7 / r) / log 10 := by
    simp only [xinf]
    rw [show (3.7 : ℝ) / r = (r / 3.7)⁻¹ by rw [inv_div], log_inv]
    ring
  have hxinf0 : xinf ≠ 0 := by
    rw [hxinf]
    apply div_ne_zero _ log10_pos.ne'
    apply mul_ne_zero two_ne_zero
    exact (log_pos (by rw [one_lt_div hr]; exact hr')).ne'
  have := (tendsto_const_nhds (x := (1:ℝ))).div (hroot.pow 2) (pow_ne_zero 2 hxinf0)
  rw [hxinf] at this
  exact this

/-! ## Oseen drag -/

/-- Spec `oseen-sphere-drag`: `C_D = 24/Re · (1 + 3 Re/16)`. -/
def oseenDrag (Re : ℝ) : ℝ := 24 / Re * (1 + 3 * Re / 16)

/-- Algebraic form: `C_D = 24/Re + 9/2`. -/
theorem oseen_eq {Re : ℝ} (h : Re ≠ 0) : oseenDrag Re = 24 / Re + 9 / 2 := by
  unfold oseenDrag; field_simp; ring

/-- **Stokes limit.** `C_D / (24/Re) → 1` as `Re → 0⁺`. -/
theorem oseen_stokes : Tendsto (fun Re => oseenDrag Re / (24 / Re)) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun Re : ℝ => 1 + 3 * Re / 16) (𝓝 0) (𝓝 (1 + 3 * 0 / 16)) := by
    apply Continuous.tendsto; fun_prop
  rw [mul_zero, zero_div, add_zero] at h
  apply (h.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with Re hRe
  have : Re ≠ 0 := (show (0:ℝ) < Re from hRe).ne'
  unfold oseenDrag
  field_simp

end Stoodfast.Fields.Fluids.Correlations

end

#print axioms Stoodfast.Fields.Fluids.Correlations.colebrook_existsUnique
#print axioms Stoodfast.Fields.Fluids.Correlations.colebrook_rough
#print axioms Stoodfast.Fields.Fluids.Correlations.oseen_eq
#print axioms Stoodfast.Fields.Fluids.Correlations.oseen_stokes
