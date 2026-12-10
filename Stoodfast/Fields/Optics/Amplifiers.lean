/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · optics · saturated pulse amplification (Frantz–Nodvik)

**Formula (cited definition).** For a short pulse in a homogeneously broadened, lossless
amplifier with small-signal gain `G₀` and saturation fluence `F_sat`, the output fluence is

  `F_out = F_sat ln(1 + G₀ (e^{F_in/F_sat} − 1))`

(L. M. Frantz and J. S. Nodvik, *J. Appl. Phys.* 34, 2346 (1963); A. E. Siegman, *Lasers*
(1986), ch. 10). It is NOT derived here from the rate equations.

## Main results

No `sorry`, no new axioms.
* `hasDerivAt_output_zero`: `dF_out/dF_in = G₀` at `F_in = 0`.
* `output_small_signal`: hence `F_out/(G₀ F_in) → 1` as `F_in → 0` (the spec's small-signal
  limit `G₀ F_in`).
* `output_deep_saturation`: `F_out − (F_in + F_sat ln G₀) → 0` as `F_in → ∞` (the spec's
  deep-saturation limit: every stored joule is extracted).
* `output_zero`: no input, no output.
* `output_pos`: positive input gives positive output.

## Not proved

The rate-equation derivation; amplifier loss; spectral effects.
-/

noncomputable section

namespace Stoodfast.Fields.Optics.Amplifiers

open Real Filter Topology

/-- Frantz–Nodvik output fluence `F_sat ln(1 + G₀(e^{F_in/F_sat} − 1))`. -/
def output (Fsat G0 Fin : ℝ) : ℝ := Fsat * log (1 + G0 * (exp (Fin / Fsat) - 1))

/-- No input, no output: `F_out(0) = 0`. -/
theorem output_zero (Fsat G0 : ℝ) : output Fsat G0 0 = 0 := by simp [output]

/-- For `F_sat, G₀ > 0`, a positive input fluence gives a positive output fluence. -/
theorem output_pos {Fsat G0 Fin : ℝ} (hF : 0 < Fsat) (hG : 0 < G0) (hin : 0 < Fin) :
    0 < output Fsat G0 Fin := by
  unfold output
  have : 1 < exp (Fin / Fsat) := one_lt_exp_iff.2 (by positivity)
  have : 0 < G0 * (exp (Fin / Fsat) - 1) := mul_pos hG (by linarith)
  exact mul_pos hF (log_pos (by linarith))

/-- The small-signal gain: `dF_out/dF_in = G₀` at `F_in = 0` (for `F_sat ≠ 0`). -/
theorem hasDerivAt_output_zero {Fsat G0 : ℝ} (hF : Fsat ≠ 0) :
    HasDerivAt (output Fsat G0) G0 0 := by
  have h1 : HasDerivAt (fun x => 1 + G0 * (exp (x / Fsat) - 1))
      (G0 * (exp (0 / Fsat) * (1 / Fsat))) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).div_const Fsat).exp.sub_const 1).const_mul G0).const_add 1
      |>.congr_deriv (by simp)
  have h2 := (h1.log (by simp)).const_mul Fsat
  convert h2 using 1
  · rfl
  · simp only [zero_div, exp_zero, sub_self, mul_zero, add_zero, div_one]
    field_simp

/-- Small-signal limit (spec `limits[0]`): `F_out/(G₀ F_in) → 1` as `F_in → 0`. -/
theorem output_small_signal {Fsat G0 : ℝ} (hF : Fsat ≠ 0) (hG : G0 ≠ 0) :
    Tendsto (fun Fin => output Fsat G0 Fin / (G0 * Fin)) (𝓝[≠] 0) (𝓝 1) := by
  have h := (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_output_zero (G0 := G0) hF)).div_const G0
  rw [div_self hG] at h
  refine h.congr (fun x => ?_)
  rw [slope_def_field, output_zero, sub_zero, sub_zero]
  field_simp

/-- Deep-saturation limit (spec `limits[1]`): `F_out − (F_in + F_sat ln G₀) → 0` as
`F_in → ∞`. -/
theorem output_deep_saturation {Fsat G0 : ℝ} (hF : 0 < Fsat) (hG : 0 < G0) :
    Tendsto (fun Fin => output Fsat G0 Fin - (Fin + Fsat * log G0)) atTop (𝓝 0) := by
  have hz : Tendsto (fun Fin => exp (-(Fin / Fsat))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hF))
  have hlog : Tendsto (fun Fin => Fsat * log (1 + (1 - G0) / G0 * exp (-(Fin / Fsat)))) atTop
      (𝓝 0) := by
    have := ((hz.const_mul ((1 - G0) / G0)).const_add 1).log (by simp)
    simpa using this.const_mul Fsat
  refine hlog.congr' ?_
  have hev : ∀ᶠ Fin in atTop, 0 < 1 + (1 - G0) / G0 * exp (-(Fin / Fsat)) := by
    have := ((hz.const_mul ((1 - G0) / G0)).const_add 1)
    simp only [mul_zero, add_zero] at this
    exact this.eventually (lt_mem_nhds one_pos)
  filter_upwards [hev] with Fin hpos
  unfold output
  have e : 1 + G0 * (exp (Fin / Fsat) - 1) =
      G0 * exp (Fin / Fsat) * (1 + (1 - G0) / G0 * exp (-(Fin / Fsat))) := by
    rw [exp_neg]; field_simp; ring
  rw [e, log_mul (by positivity) hpos.ne', log_mul hG.ne' (exp_pos _).ne', log_exp]
  field_simp
  ring

end Stoodfast.Fields.Optics.Amplifiers

#print axioms Stoodfast.Fields.Optics.Amplifiers.output_pos
#print axioms Stoodfast.Fields.Optics.Amplifiers.output_small_signal
#print axioms Stoodfast.Fields.Optics.Amplifiers.output_deep_saturation
