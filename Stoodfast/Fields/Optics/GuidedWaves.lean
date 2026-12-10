/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · optics · guided waves: directional coupler, fibre coupling, Goos–Hänchen shift

**Formulas (cited definitions, not derived here).**
* Cross-coupled power of a two-waveguide directional coupler (coupled-mode theory):
  `P = κ²/(κ² + (Δβ/2)²) · sin²(√(κ² + (Δβ/2)²) z)` (A. Yariv, *IEEE J. Quantum Electron.* 9,
  919 (1973); S. E. Miller, *Bell Syst. Tech. J.* 33, 661 (1954)).
* Power coupling between two Gaussian beams with waists `w₁, w₂`, lateral offset `d`, tilt `θ`:
  `η = (2w₁w₂/(w₁² + w₂²))² exp(−2d²/(w₁² + w₂²)) exp(−2π² sin²θ w₁² w₂²/(λ²(w₁² + w₂²)))`
  (overlap integral of two Gaussian modes; source to trace).
* Goos–Hänchen shift of a TE beam totally reflected at angle `θ` with relative index `n_r < 1`:
  `D = λ₀ sin θ/(π n₁ √(sin²θ − n_r²))` (Artmann's stationary-phase formula, K. Artmann,
  *Ann. Phys.* 437, 87 (1948), to check).

## Main results

No `sorry`, no new axioms.
* `coupler_phase_matched`: at `Δβ = 0`, `P = sin²(κ z)` exactly.
* `coupler_short`: `P/(κ² z²) → 1` as `z → 0`.
* `coupler_mismatch`: `(P − (2κ/Δβ)² sin²(Δβ z/2))/(2κ/Δβ)² → 0` as `Δβ → ∞` (the spec's
  strong-mismatch form is the leading term, with vanishing relative error).
* `coupling_aligned_mismatch`: aligned beams (`d = θ = 0`) with `w₂ → ∞`:
  `η/(4w₁²/w₂²) → 1`.
* `coupling_offset_small`: equal waists, `(1 − η)/(d²/w²) → 1` as `d → 0` (no tilt).
* `coupling_tilt_small`: equal waists, `(1 − η)/(π w θ/λ)² → 1` as `θ → 0` (no offset).
  Together these give each term of the spec's small-misalignment law
  `1 − d²/w² − (π w θ/λ)²`.
* `goosHanchen_grazing`: `D → λ₀/(π n₁ √(1 − n_r²))` as `θ → π/2`.
* `goosHanchen_critical`: `D / (λ₀ n_r/(π n₁ √(2 n_r √(1 − n_r²)(θ − θ_c)))) → 1` as
  `θ → θ_c⁺`, `θ_c = asin n_r` (inverse-square-root divergence).

## Not proved

The coupled-mode, overlap-integral and stationary-phase derivations;
the joint small-misalignment limit in `(d, θ)` together (only each variable separately).
-/

noncomputable section

namespace Stoodfast.Fields.Optics.GuidedWaves

open Real Filter Topology Set

/-! ## Directional coupler -/

/-- `P = κ²/(κ² + (Δβ/2)²) sin²(√(κ² + (Δβ/2)²) z)`. -/
def crossPower (κ dβ z : ℝ) : ℝ :=
  κ ^ 2 / (κ ^ 2 + (dβ / 2) ^ 2) * sin (√(κ ^ 2 + (dβ / 2) ^ 2) * z) ^ 2

/-- Phase matched (spec `limits[0]`): `P = sin²(κ z)` at `Δβ = 0` (`κ ≠ 0`). -/
theorem coupler_phase_matched {κ : ℝ} (hκ : κ ≠ 0) (z : ℝ) :
    crossPower κ 0 z = sin (κ * z) ^ 2 := by
  unfold crossPower
  rw [zero_div, zero_pow two_ne_zero, add_zero, div_self (pow_ne_zero 2 hκ), one_mul,
    Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 κ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, neg_mul, sin_neg, neg_sq]

/-- Short coupler (spec `limits[2]`): `P/(κ² z²) → 1` as `z → 0` (`κ ≠ 0`). -/
theorem coupler_short {κ : ℝ} (hκ : κ ≠ 0) (dβ : ℝ) :
    Tendsto (fun z => crossPower κ dβ z / (κ ^ 2 * z ^ 2)) (𝓝[≠] 0) (𝓝 1) := by
  set Ω := √(κ ^ 2 + (dβ / 2) ^ 2) with hΩ
  have hpos : 0 < κ ^ 2 + (dβ / 2) ^ 2 := by positivity
  have hΩ0 : 0 < Ω := Real.sqrt_pos.2 hpos
  have hΩ2 : Ω ^ 2 = κ ^ 2 + (dβ / 2) ^ 2 := Real.sq_sqrt hpos.le
  have hmap : Tendsto (fun z => Ω * z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h0 : Tendsto (fun z => Ω * z) (𝓝 0) (𝓝 (Ω * 0)) :=
        (show Continuous (fun z : ℝ => Ω * z) by fun_prop).tendsto 0
      rw [mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact mul_ne_zero hΩ0.ne' hz
  have h := (Real.tendsto_sin_div_nhdsNE_zero.comp hmap).pow 2
  rw [one_pow] at h
  refine h.congr (fun z => ?_)
  simp only [Function.comp, crossPower]
  rcases eq_or_ne z 0 with hz | hz
  · simp [hz]
  · rw [← hΩ, ← hΩ2]
    field_simp

/-- Strong mismatch (spec `limits[1]`): the relative error of
`(2κ/Δβ)² sin²(Δβ z/2)` tends to 0 as `Δβ → ∞`. -/
theorem coupler_mismatch {κ : ℝ} (hκ : κ ≠ 0) (z : ℝ) :
    Tendsto (fun dβ => (crossPower κ dβ z - (2 * κ / dβ) ^ 2 * sin (dβ * z / 2) ^ 2) /
      (2 * κ / dβ) ^ 2) atTop (𝓝 0) := by
  -- the amplitude ratio tends to 1
  have hA : Tendsto (fun dβ : ℝ => dβ ^ 2 / (4 * κ ^ 2 + dβ ^ 2)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun dβ : ℝ => 4 * κ ^ 2 / dβ ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    have := (h1.const_add 1).inv₀ (by norm_num)
    simp only [add_zero, inv_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with dβ hd
    field_simp
    ring
  -- the frequency difference tends to 0
  have hD : Tendsto (fun dβ : ℝ => √(κ ^ 2 + (dβ / 2) ^ 2) - dβ / 2) atTop (𝓝 0) := by
    have hden : Tendsto (fun dβ : ℝ => √(κ ^ 2 + (dβ / 2) ^ 2) + dβ / 2) atTop atTop :=
      tendsto_atTop_mono
        (fun x => by simp only [id]; linarith [Real.sqrt_nonneg (κ ^ 2 + (x / 2) ^ 2)])
        (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))
    refine (tendsto_const_nhds (x := κ ^ 2)).div_atTop hden |>.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with dβ hd
    have hp : 0 < κ ^ 2 + (dβ / 2) ^ 2 := by positivity
    have h2 := Real.sq_sqrt hp.le
    have hs : 0 < √(κ ^ 2 + (dβ / 2) ^ 2) + dβ / 2 := by positivity
    rw [div_eq_iff hs.ne']
    linear_combination -h2
  -- `sin²` is 2-Lipschitz, so the sine-squared difference tends to 0
  have hS : Tendsto (fun dβ : ℝ => sin (√(κ ^ 2 + (dβ / 2) ^ 2) * z) ^ 2 - sin (dβ * z / 2) ^ 2)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb := (hD.mul_const |z|).const_mul 2 |>.abs
    simp only [zero_mul, mul_zero, abs_zero] at hb
    refine squeeze_zero (fun _ => norm_nonneg _) (fun dβ => ?_) hb
    set a := √(κ ^ 2 + (dβ / 2) ^ 2) * z
    set b := dβ * z / 2
    have hab : a - b = (√(κ ^ 2 + (dβ / 2) ^ 2) - dβ / 2) * z := by simp only [a, b]; ring
    rw [Real.norm_eq_abs, sq_sub_sq, abs_mul]
    have h1 : |sin a - sin b| ≤ |a - b| := by
      have := Real.abs_sin_sub_sin_le a b
      linarith [this]
    have h2 : |sin a + sin b| ≤ 2 := by
      have := abs_add_le (sin a) (sin b)
      linarith [abs_sin_le_one a, abs_sin_le_one b]
    rw [hab, abs_mul] at h1
    rw [abs_mul, abs_mul, abs_two]
    rw [abs_abs]
    exact mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)
  have hT1 := hA.mul hS
  rw [mul_zero] at hT1
  have hT2 : Tendsto (fun dβ : ℝ => (dβ ^ 2 / (4 * κ ^ 2 + dβ ^ 2) - 1) * sin (dβ * z / 2) ^ 2)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb := (hA.sub_const 1).abs
    rw [sub_self, abs_zero] at hb
    refine squeeze_zero (fun _ => norm_nonneg _) (fun dβ => ?_) hb
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have := abs_sin_le_one (dβ * z / 2)
    have h0 := abs_nonneg (sin (dβ * z / 2))
    have h1 : |sin (dβ * z / 2)| ^ 2 ≤ 1 := by nlinarith
    nlinarith [abs_nonneg (dβ ^ 2 / (4 * κ ^ 2 + dβ ^ 2) - 1)]
  have := hT1.add hT2
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with dβ hd
  unfold crossPower
  generalize sin (√(κ ^ 2 + (dβ / 2) ^ 2) * z) = s1
  generalize sin (dβ * z / 2) = s2
  field_simp
  ring

/-! ## Goos–Hänchen shift -/

/-- `D = λ₀ sin θ/(π n₁ √(sin²θ − n_r²))`. -/
def ghShift (lam0 n1 nr θ : ℝ) : ℝ := lam0 * sin θ / (π * n1 * √(sin θ ^ 2 - nr ^ 2))

/-- Grazing incidence (spec `limits[0]`): `D → λ₀/(π n₁ √(1 − n_r²))` as `θ → π/2`. -/
theorem goosHanchen_grazing {lam0 n1 nr : ℝ} (hn1 : n1 ≠ 0) (hnr : nr ^ 2 < 1) :
    Tendsto (ghShift lam0 n1 nr) (𝓝 (π / 2)) (𝓝 (lam0 / (π * n1 * √(1 - nr ^ 2)))) := by
  have hc : ContinuousAt (ghShift lam0 n1 nr) (π / 2) := by
    have hg : Continuous (fun θ => π * n1 * √(sin θ ^ 2 - nr ^ 2)) := by fun_prop
    have hne : π * n1 * √(sin (π / 2) ^ 2 - nr ^ 2) ≠ 0 := by
      rw [sin_pi_div_two, one_pow]
      exact mul_ne_zero (mul_ne_zero pi_ne_zero hn1) (Real.sqrt_pos.2 (by linarith)).ne'
    exact ((continuous_const.mul continuous_sin).continuousAt).div hg.continuousAt hne
  have h := hc.tendsto
  simpa [ghShift] using h

/-- Near the critical angle (spec `limits[1]`): with `θ_c = asin n_r`,
`D / (λ₀ n_r/(π n₁ √(2 n_r √(1 − n_r²)(θ − θ_c)))) → 1` as `θ → θ_c⁺`. -/
theorem goosHanchen_critical {lam0 n1 nr : ℝ} (hl : 0 < lam0) (hn1 : 0 < n1) (hnr0 : 0 < nr)
    (hnr1 : nr < 1) :
    Tendsto (fun θ => ghShift lam0 n1 nr θ /
      (lam0 * nr / (π * n1 * √(2 * nr * √(1 - nr ^ 2) * (θ - arcsin nr)))))
      (𝓝[>] (arcsin nr)) (𝓝 1) := by
  set θc := arcsin nr with hθc
  have hsc : sin θc = nr := sin_arcsin (by linarith) hnr1.le
  have hcc : cos θc = √(1 - nr ^ 2) := cos_arcsin nr
  have hk : 0 < 2 * nr * √(1 - nr ^ 2) := by
    have : 0 < √(1 - nr ^ 2) := Real.sqrt_pos.2 (by nlinarith)
    positivity
  -- slope of `sin² θ` at `θ_c`
  have hder : HasDerivAt (fun θ => sin θ ^ 2 - nr ^ 2) (2 * nr * √(1 - nr ^ 2)) θc := by
    have := ((hasDerivAt_sin θc).pow 2).sub_const (nr ^ 2)
    convert this using 1
    rw [hsc, hcc]; push_cast; ring
  have hslope := hasDerivAt_iff_tendsto_slope.1 hder
  have hq : Tendsto (fun θ => (sin θ ^ 2 - nr ^ 2) / (θ - θc)) (𝓝[>] θc)
      (𝓝 (2 * nr * √(1 - nr ^ 2))) := by
    refine (hslope.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_gt hx))).congr (fun θ => ?_)
    rw [slope_def_field, hsc, sub_self, sub_zero]
  have hsin : Tendsto (fun θ => sin θ / nr) (𝓝[>] θc) (𝓝 1) := by
    have := ((continuous_sin.tendsto θc).div_const nr).mono_left
      (nhdsWithin_le_nhds (s := Ioi θc))
    rwa [hsc, div_self hnr0.ne'] at this
  have hr := (hq.div_const (2 * nr * √(1 - nr ^ 2))).sqrt
  rw [div_self hk.ne', Real.sqrt_one] at hr
  have := hsin.div hr (by norm_num)
  rw [div_one] at this
  refine this.congr' ?_
  have hθc_lt : θc < π / 2 := by rw [hθc]; exact arcsin_lt_pi_div_two.2 hnr1
  have hθc_ge : -(π / 2) ≤ θc := neg_pi_div_two_le_arcsin nr
  filter_upwards [Ioo_mem_nhdsGT hθc_lt] with θ hθ
  have hd : 0 < θ - θc := by linarith [hθ.1]
  have hsθ : nr < sin θ := by
    rw [← hsc]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hθ.2.le hθ.1
  have hQ : 0 < sin θ ^ 2 - nr ^ 2 := by nlinarith
  have hsQ := Real.sqrt_pos.2 hQ
  have hkt : 0 < 2 * nr * √(1 - nr ^ 2) * (θ - θc) := mul_pos hk hd
  have hskt := Real.sqrt_pos.2 hkt
  rw [Pi.div_apply, show (sin θ ^ 2 - nr ^ 2) / (θ - θc) / (2 * nr * √(1 - nr ^ 2)) =
    (sin θ ^ 2 - nr ^ 2) / (2 * nr * √(1 - nr ^ 2) * (θ - θc)) by field_simp,
    Real.sqrt_div' _ hkt.le]
  unfold ghShift
  have := pi_pos
  field_simp

/-! ## Gaussian-beam coupling -/

/-- `η = (2w₁w₂/(w₁²+w₂²))² e^{−2d²/(w₁²+w₂²)} e^{−2π² sin²θ w₁²w₂²/(λ²(w₁²+w₂²))}`. -/
def coupling (w1 w2 d θ lam : ℝ) : ℝ :=
  (2 * w1 * w2 / (w1 ^ 2 + w2 ^ 2)) ^ 2 * exp (-2 * d ^ 2 / (w1 ^ 2 + w2 ^ 2)) *
    exp (-2 * π ^ 2 * sin θ ^ 2 * w1 ^ 2 * w2 ^ 2 / (lam ^ 2 * (w1 ^ 2 + w2 ^ 2)))

/-- Large waist mismatch, aligned (spec `limits[1]`): `η/(4w₁²/w₂²) → 1` as `w₂ → ∞`. -/
theorem coupling_aligned_mismatch {w1 : ℝ} (hw : w1 ≠ 0) (lam : ℝ) :
    Tendsto (fun w2 => coupling w1 w2 0 0 lam / (4 * w1 ^ 2 / w2 ^ 2)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun w2 : ℝ => w1 ^ 2 / w2 ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have := ((h1.const_add 1).inv₀ (by norm_num)).pow 2
  simp only [add_zero, inv_one, one_pow] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with w2 hw2
  unfold coupling
  simp only [sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_mul, zero_div, exp_zero, mul_one]
  field_simp
  ring

/-- `(1 − e^{−u})/u → 1` as `u → 0`, `u ≠ 0`. -/
lemma tendsto_one_sub_exp_neg_div :
    Tendsto (fun u : ℝ => (1 - exp (-u)) / u) (𝓝[≠] 0) (𝓝 1) := by
  have h : HasDerivAt (fun u : ℝ => -exp (-u)) 1 0 := by
    have := ((hasDerivAt_neg (0 : ℝ)).exp).neg
    convert this using 1; simp
  refine (hasDerivAt_iff_tendsto_slope.1 h).congr (fun u => ?_)
  rw [slope_def_field]; simp; ring

/-- Small offset, equal waists, no tilt (spec `limits[0]`, offset term):
`(1 − η)/(d²/w²) → 1` as `d → 0`. -/
theorem coupling_offset_small {w : ℝ} (hw : w ≠ 0) (lam : ℝ) :
    Tendsto (fun d => (1 - coupling w w d 0 lam) / (d ^ 2 / w ^ 2)) (𝓝[≠] 0) (𝓝 1) := by
  have hs : Tendsto (fun d : ℝ => d ^ 2 / w ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun d : ℝ => d ^ 2 / w ^ 2) (𝓝 0) (𝓝 (0 ^ 2 / w ^ 2)) :=
        (show Continuous (fun d : ℝ => d ^ 2 / w ^ 2) by fun_prop).tendsto 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with d hd
      exact div_ne_zero (pow_ne_zero 2 hd) (pow_ne_zero 2 hw)
  refine (tendsto_one_sub_exp_neg_div.comp hs).congr (fun d => ?_)
  simp only [Function.comp, coupling, sin_zero]
  congr 2
  · rw [show (2 * w * w / (w ^ 2 + w ^ 2)) = 1 by field_simp; ring]
    rw [show -2 * d ^ 2 / (w ^ 2 + w ^ 2) = -(d ^ 2 / w ^ 2) by field_simp; ring]
    simp

/-- Small tilt, equal waists, no offset (spec `limits[0]`, tilt term):
`(1 − η)/(π w θ/λ)² → 1` as `θ → 0`. -/
theorem coupling_tilt_small {w lam : ℝ} (hw : w ≠ 0) (hl : lam ≠ 0) :
    Tendsto (fun θ => (1 - coupling w w 0 θ lam) / (π * w * θ / lam) ^ 2) (𝓝[≠] 0) (𝓝 1) := by
  have hc : (π * w / lam) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero (mul_ne_zero pi_ne_zero hw) hl)
  have hne : ∀ᶠ θ in 𝓝[≠] (0 : ℝ), sin θ / θ ≠ 0 :=
    Real.tendsto_sin_div_nhdsNE_zero.eventually (eventually_ne_nhds (show (1:ℝ) ≠ 0 by norm_num))
  have hs : Tendsto (fun θ : ℝ => (π * w / lam) ^ 2 * sin θ ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun θ : ℝ => (π * w / lam) ^ 2 * sin θ ^ 2) (𝓝 0)
          (𝓝 ((π * w / lam) ^ 2 * sin 0 ^ 2)) :=
        (show Continuous (fun θ : ℝ => (π * w / lam) ^ 2 * sin θ ^ 2) by fun_prop).tendsto 0
      simp only [sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [hne, self_mem_nhdsWithin] with θ h1 h2
      have : sin θ ≠ 0 := fun h => h1 (by rw [h, zero_div])
      exact mul_ne_zero hc (pow_ne_zero 2 this)
  have := (tendsto_one_sub_exp_neg_div.comp hs).mul (Real.tendsto_sin_div_nhdsNE_zero.pow 2)
  rw [one_pow, mul_one] at this
  refine this.congr' ?_
  filter_upwards [hne, self_mem_nhdsWithin] with θ h1 (h2 : θ ≠ 0)
  have hsθ : sin θ ≠ 0 := fun h => h1 (by rw [h, zero_div])
  simp only [Function.comp, coupling, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_div, exp_zero, mul_one]
  rw [show (2 * w * w / (w ^ 2 + w ^ 2)) = 1 by field_simp; ring, one_pow, one_mul,
    show -2 * π ^ 2 * sin θ ^ 2 * w ^ 2 * w ^ 2 / (lam ^ 2 * (w ^ 2 + w ^ 2)) =
      -((π * w / lam) ^ 2 * sin θ ^ 2) by field_simp; ring]
  have := pi_ne_zero
  field_simp

end Stoodfast.Fields.Optics.GuidedWaves

#print axioms Stoodfast.Fields.Optics.GuidedWaves.coupler_phase_matched
#print axioms Stoodfast.Fields.Optics.GuidedWaves.coupler_short
#print axioms Stoodfast.Fields.Optics.GuidedWaves.coupler_mismatch
#print axioms Stoodfast.Fields.Optics.GuidedWaves.coupling_aligned_mismatch
#print axioms Stoodfast.Fields.Optics.GuidedWaves.coupling_offset_small
#print axioms Stoodfast.Fields.Optics.GuidedWaves.coupling_tilt_small
#print axioms Stoodfast.Fields.Optics.GuidedWaves.goosHanchen_grazing
#print axioms Stoodfast.Fields.Optics.GuidedWaves.goosHanchen_critical
