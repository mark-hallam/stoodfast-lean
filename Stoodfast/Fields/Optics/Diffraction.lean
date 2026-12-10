/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · optics · on-axis intensity of a defocused circular pupil

**Formula (cited definition).** For a uniform circular pupil with defocus parameter `u`, the
normalised on-axis intensity (Strehl ratio) is `S(u) = (sin(u/4)/(u/4))²` (M. Born and E. Wolf,
*Principles of Optics*, §8.8, to check). The pupil-average derivation is NOT reproduced.

## Main results

No `sorry`, no new axioms.
* `strehl_envelope`: `S(u) = 16 sin²(u/4)/u²` exactly (the spec's "large defocus envelope" form
  is an identity, valid for every `u`).
* `strehl_small_defocus`: `(1 − S(u))/(u²/48) → 1` as `u → 0`, i.e. `S ≈ 1 − u²/48`.
* `strehl_le_one`: `0 ≤ S ≤ 1`.

## Not proved

The derivation from the diffraction integral; aberrations other than
defocus.
-/

noncomputable section

namespace Stoodfast.Fields.Optics.Diffraction

open Real Filter Topology

/-- `S(u) = (sin(u/4)/(u/4))²`. -/
def strehl (u : ℝ) : ℝ := (sin (u / 4) / (u / 4)) ^ 2

/-- The envelope form (spec `limits[1]`) is an identity: `S(u) = 16 sin²(u/4)/u²`. -/
theorem strehl_envelope (u : ℝ) : strehl u = 16 * sin (u / 4) ^ 2 / u ^ 2 := by
  unfold strehl
  rcases eq_or_ne u 0 with h | h
  · simp [h]
  · field_simp; ring

/-- The Strehl ratio lies in `[0, 1]`: `0 ≤ S(u) ≤ 1` for every `u`. -/
theorem strehl_le_one (u : ℝ) : 0 ≤ strehl u ∧ strehl u ≤ 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  unfold strehl
  rcases eq_or_ne u 0 with h | h
  · simp [h]
  · have hx : u / 4 ≠ 0 := by positivity
    rw [div_pow, div_le_one (by positivity)]
    have := abs_sin_le_abs (x := u / 4)
    rw [← sq_abs, ← sq_abs (u / 4)]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2

/-- Key bound: for `0 < |x| ≤ 1`, `|3(1 − (sin x/x)²)/x² − 1| ≤ |x|`. -/
lemma key_bound {x : ℝ} (hx0 : x ≠ 0) (hx1 : |x| ≤ 1) :
    |3 * (1 - (sin x / x) ^ 2) / x ^ 2 - 1| ≤ |x| := by
  have hb := Real.sin_bound hx1
  set e := sin x - (x - x ^ 3 / 6) with he
  set q := e / x ^ 4 with hq
  have hx4 : 0 < x ^ 4 := by positivity
  have hqb : |q| ≤ 1 / 100 := by
    rw [hq, abs_div, abs_of_pos hx4, div_le_iff₀ hx4]
    have : |x| ^ 4 = x ^ 4 := by rw [pow_abs, abs_of_pos hx4]
    rw [← this]
    have h54 : |x| ^ 5 ≤ |x| ^ 4 := pow_le_pow_of_le_one (abs_nonneg x) hx1 (by norm_num)
    linarith
  have hsin : sin x = x - x ^ 3 / 6 + q * x ^ 4 := by
    rw [hq, div_mul_cancel₀ _ hx4.ne']; ring
  have hid : 3 * (1 - (sin x / x) ^ 2) / x ^ 2 - 1 =
      -(x ^ 2 / 12) - 6 * q * x + q * x ^ 3 - 3 * q ^ 2 * x ^ 4 := by
    rw [hsin]; field_simp; ring
  rw [hid]
  have ha : |x| ^ 2 = x ^ 2 := sq_abs x
  have hax : 0 ≤ |x| := abs_nonneg x
  have h2 : x ^ 2 ≤ |x| := by rw [← ha]; nlinarith
  have h3 : |x ^ 3| ≤ |x| := by rw [abs_pow]; nlinarith
  have h4 : |x ^ 4| ≤ |x| := by rw [abs_pow]; nlinarith [pow_le_one₀ hax hx1 (n := 3)]
  have hq2 : |q ^ 2| ≤ (1 / 100) ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg q) hqb 2
  calc |-(x ^ 2 / 12) - 6 * q * x + q * x ^ 3 - 3 * q ^ 2 * x ^ 4|
      ≤ |x ^ 2 / 12| + |6 * q * x| + |q * x ^ 3| + |3 * q ^ 2 * x ^ 4| := by
        have := abs_sub (-(x ^ 2 / 12) - 6 * q * x + q * x ^ 3) (3 * q ^ 2 * x ^ 4)
        have := abs_add_le (-(x ^ 2 / 12) - 6 * q * x) (q * x ^ 3)
        have := abs_sub (-(x ^ 2 / 12)) (6 * q * x)
        rw [abs_neg] at this
        linarith
    _ ≤ |x| / 12 + 6 * (1 / 100) * |x| + 1 / 100 * |x| + 3 * (1 / 100) ^ 2 * |x| := by
        rw [abs_div, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
        have hxx : |x ^ 2| = x ^ 2 := abs_of_nonneg (sq_nonneg x)
        rw [hxx, show |(12 : ℝ)| = 12 by norm_num, show |(6 : ℝ)| = 6 by norm_num,
          show |(3 : ℝ)| = 3 by norm_num, abs_pow]
        have hq0 := abs_nonneg q
        gcongr
        · nlinarith [abs_nonneg (x ^ 3)]
    _ ≤ |x| := by nlinarith

/-- Small defocus (spec `limits[0]`): `(1 − S(u))/(u²/48) → 1` as `u → 0`. -/
theorem strehl_small_defocus :
    Tendsto (fun u => (1 - strehl u) / (u ^ 2 / 48)) (𝓝[≠] 0) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun u : ℝ => |u / 4|) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun u : ℝ => |u / 4|) (𝓝 0) (𝓝 (|0 / 4|)) :=
      (continuous_abs.comp (continuous_id.div_const 4)).tendsto 0
    simp only [zero_div, abs_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  have hev : ∀ᶠ u in 𝓝[≠] (0 : ℝ), |u / 4| ≤ 1 := by
    have := h0.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    exact this
  filter_upwards [hev, self_mem_nhdsWithin] with u hu hu0
  have hx0 : u / 4 ≠ 0 := div_ne_zero hu0 (by norm_num)
  have := key_bound hx0 hu
  rw [Real.norm_eq_abs]
  convert this using 2
  unfold strehl
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
  field_simp
  ring

end Stoodfast.Fields.Optics.Diffraction

#print axioms Stoodfast.Fields.Optics.Diffraction.strehl_envelope
#print axioms Stoodfast.Fields.Optics.Diffraction.strehl_le_one
#print axioms Stoodfast.Fields.Optics.Diffraction.strehl_small_defocus
