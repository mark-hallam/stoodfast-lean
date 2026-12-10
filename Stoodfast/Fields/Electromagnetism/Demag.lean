/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Fields.Electromagnetism.Dielectrics

/-!
# Fields · electromagnetism · demagnetising factor of a spheroid: closed forms and limits

Continues `Stoodfast.Fields.EM.Dielectrics` (spec `ellipsoid-demagnetizing-factor`,
`N_z(m) = ∫₀¹ t²/(m² + (1 − m²) t²) dt`, `m = c/a` the aspect ratio).

## Main results

* `demag_oblate` (closed form, `0 < m < 1`): `N_z = 1/k − m/(k s) · arctan(s/m)` with
  `k = 1 − m²`, `s = √k` (E. C. Stoner, *Phil. Mag.* 36 (1945) 803; J. A. Osborn,
  *Phys. Rev.* 67 (1945) 351; to check).
* `demag_prolate` (closed form, `m > 1`): `N_z = −1/s² + m/(2 s³) · ln((m + s)/(m − s))` with
  `s = √(m² − 1)`.
* `demag_disc` (thin-disc limit): `(1 − N_z)/(π m/2) → 1` as `m → 0⁺`, i.e.
  `N_z = 1 − π m/2 + o(m)`.
* `demag_needle` (long-rod limit): `N_z / ((ln(2m) − 1)/m²) → 1` as `m → ∞`.
-/

noncomputable section

namespace Stoodfast.Fields.EM.Dielectrics

open Real Set Filter Topology intervalIntegral

/-- The denominator of the demagnetising integrand is positive: for `m > 0` and `t ∈ [0, 1]`,
`0 < m² + (1 − m²) t²`. -/
lemma demag_den_pos {m t : ℝ} (hm : 0 < m) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < m ^ 2 + (1 - m ^ 2) * t ^ 2 := by
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have ht0 : 0 ≤ t ^ 2 := sq_nonneg t
  rcases le_or_gt m 1 with h | h
  · have : 0 ≤ 1 - m ^ 2 := by nlinarith
    have := mul_nonneg this ht0
    positivity
  · nlinarith [mul_nonneg (by nlinarith : (0:ℝ) ≤ m ^ 2 - 1) (by linarith : (0:ℝ) ≤ 1 - t ^ 2)]

/-- For `m > 0` the demagnetising integrand `t²/(m² + (1 − m²) t²)` is interval integrable
on `[0, 1]`. -/
lemma demag_integrable {m : ℝ} (hm : 0 < m) :
    IntervalIntegrable (fun t => t ^ 2 / (m ^ 2 + (1 - m ^ 2) * t ^ 2))
      MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  intro t ht
  apply ContinuousAt.continuousWithinAt
  exact ContinuousAt.div (f := fun t : ℝ => t ^ 2) (g := fun t : ℝ => m ^ 2 + (1 - m ^ 2) * t ^ 2)
    (by fun_prop) (by fun_prop) (demag_den_pos hm ht).ne'

/-- **Oblate closed form.** For `0 < m < 1`, `N_z = 1/k − m/(k s) arctan(s/m)`. -/
theorem demag_oblate {m : ℝ} (hm : 0 < m) (hm1 : m < 1) :
    demagFactor m = 1 / (1 - m ^ 2) -
      m / ((1 - m ^ 2) * sqrt (1 - m ^ 2)) * arctan (sqrt (1 - m ^ 2) / m) := by
  set k := 1 - m ^ 2 with hk
  have hk0 : 0 < k := by nlinarith
  set s := sqrt k with hs
  have hs0 : 0 < s := sqrt_pos.2 hk0
  have hs2 : s ^ 2 = k := sq_sqrt hk0.le
  set G : ℝ → ℝ := fun t => t / k - m / (k * s) * arctan (s * t / m)
  have hG : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt G (t ^ 2 / (m ^ 2 + (1 - m ^ 2) * t ^ 2)) t := by
    intro t _
    have h1 := (hasDerivAt_id' t).div_const k
    have h2 := ((hasDerivAt_arctan (s * t / m)).comp t
      (((hasDerivAt_id' t).const_mul s).div_const m)).const_mul (m / (k * s))
    refine (h1.sub h2).congr_deriv ?_
    rw [← hk]
    have hden : 0 < m ^ 2 + k * t ^ 2 := by positivity
    field_simp
    rw [hs2]
    ring
  unfold demagFactor
  rw [integral_eq_sub_of_hasDerivAt hG (demag_integrable hm)]
  simp only [G, mul_zero, zero_div, arctan_zero, mul_one, sub_zero]

/-- **Prolate closed form.** For `m > 1`, `N_z = −1/s² + m/(2 s³) ln((m + s)/(m − s))`,
`s = √(m² − 1)`. -/
theorem demag_prolate {m : ℝ} (hm : 1 < m) :
    demagFactor m = -(1 / (m ^ 2 - 1)) + m / (2 * sqrt (m ^ 2 - 1) ^ 3) *
      log ((m + sqrt (m ^ 2 - 1)) / (m - sqrt (m ^ 2 - 1))) := by
  have hm0 : 0 < m := by linarith
  have hk0 : 0 < m ^ 2 - 1 := by nlinarith
  set s := sqrt (m ^ 2 - 1) with hs
  have hs0 : 0 < s := sqrt_pos.2 hk0
  have hs2 : s ^ 2 = m ^ 2 - 1 := sq_sqrt hk0.le
  have hsm : s < m := by nlinarith
  set G : ℝ → ℝ := fun t => -(t / s ^ 2) + m / (2 * s ^ 3) * log ((m + s * t) / (m - s * t))
  have hG : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt G (t ^ 2 / (m ^ 2 + (1 - m ^ 2) * t ^ 2)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hst : s * t ≤ s := by nlinarith [ht.2]
    have hst0 : 0 ≤ s * t := mul_nonneg hs0.le ht.1
    have hp : 0 < m + s * t := by linarith
    have hn : 0 < m - s * t := by linarith
    have hlin1 : HasDerivAt (fun t => m + s * t) s t := by
      simpa using ((hasDerivAt_id' t).const_mul s).const_add m
    have hlin2 : HasDerivAt (fun t => m - s * t) (-s) t := by
      simpa using ((hasDerivAt_id' t).const_mul s).const_sub m
    have hq := (hlin1.div hlin2 hn.ne').log (div_pos hp hn).ne'
    have := ((hasDerivAt_id' t).div_const (s ^ 2)).neg.add (hq.const_mul (m / (2 * s ^ 3)))
    refine this.congr_deriv ?_
    have hden : m ^ 2 + (1 - m ^ 2) * t ^ 2 = (m + s * t) * (m - s * t) := by
      rw [show (1 - m ^ 2) = -s ^ 2 by rw [hs2]; ring]; ring
    rw [hden]
    simp only [Pi.div_apply]
    field_simp
    ring
  unfold demagFactor
  rw [integral_eq_sub_of_hasDerivAt hG (demag_integrable hm0)]
  simp only [G, mul_zero, add_zero, sub_zero, zero_div, neg_zero, mul_one]
  rw [div_self hm0.ne', log_one, mul_zero, add_zero, sub_zero, hs2]

/-- **Thin-disc limit.** `(1 − N_z)/(π m/2) → 1` as `m → 0⁺`. -/
theorem demag_disc :
    Tendsto (fun m => (1 - demagFactor m) / (π * m / 2)) (𝓝[>] 0) (𝓝 1) := by
  -- `s/m → ∞`, so `arctan(s/m) → π/2`
  have hs : Tendsto (fun m : ℝ => sqrt (1 - m ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun m : ℝ => sqrt (1 - m ^ 2)) (𝓝 0) (𝓝 (sqrt (1 - 0 ^ 2))) :=
      (by fun_prop : Continuous fun m : ℝ => sqrt (1 - m ^ 2)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hk : Tendsto (fun m : ℝ => 1 - m ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun m : ℝ => 1 - m ^ 2) (𝓝 0) (𝓝 (1 - 0 ^ 2)) :=
      (by fun_prop : Continuous fun m : ℝ => 1 - m ^ 2).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hm : Tendsto (fun m : ℝ => m) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hinv : Tendsto (fun m : ℝ => m⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hratio : Tendsto (fun m : ℝ => sqrt (1 - m ^ 2) / m) (𝓝[>] 0) atTop := by
    have := Tendsto.pos_mul_atTop one_pos hs hinv
    refine this.congr' ?_
    filter_upwards with m
    ring
  have harc : Tendsto (fun m : ℝ => arctan (sqrt (1 - m ^ 2) / m)) (𝓝[>] 0) (𝓝 (π / 2)) :=
    (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hratio
  -- assemble `(2/π)(−m/k + arctan(s/m)/(k s))`
  have h := (((hm.div hk one_ne_zero).neg.add
    (harc.div (hk.mul hs) (by norm_num))).const_mul (2 / π))
  have hv : 2 / π * (-(0 / 1) + π / 2 / (1 * 1)) = 1 := by field_simp; ring
  rw [hv] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with m hm'
  have hm0 : 0 < m := hm'.1
  have hk0 : 0 < 1 - m ^ 2 := by nlinarith [hm'.2]
  have hs0 : 0 < sqrt (1 - m ^ 2) := sqrt_pos.2 hk0
  rw [demag_oblate hm0 hm'.2]
  simp only [Pi.div_apply]
  field_simp
  ring

/-- **Long-rod (needle) limit.** `N_z / ((ln(2m) − 1)/m²) → 1` as `m → ∞`. -/
theorem demag_needle :
    Tendsto (fun m => demagFactor m / ((log (2 * m) - 1) / m ^ 2)) atTop (𝓝 1) := by
  set s : ℝ → ℝ := fun m => sqrt (m ^ 2 - 1)
  -- `s/m → 1`
  have hsm : Tendsto (fun m => s m / m) atTop (𝓝 1) := by
    have hinv : Tendsto (fun m : ℝ => (m ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
    have := ((tendsto_const_nhds (x := (1:ℝ))).sub hinv).sqrt
    rw [sub_zero, sqrt_one] at this
    apply this.congr'
    filter_upwards [eventually_gt_atTop 1] with m hm
    simp only [s]
    rw [show 1 - (m ^ 2)⁻¹ = (m ^ 2 - 1) / m ^ 2 by field_simp, sqrt_div' _ (by positivity),
      sqrt_sq (by linarith)]
  have hlog2m : Tendsto (fun m : ℝ => log (2 * m) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1)
      (tendsto_log_atTop.comp (tendsto_id.const_mul_atTop two_pos)) |>.congr (fun m => by
        simp only [Function.comp, id]; ring)
  -- the error `E(m) = (m/s − 1) ln(m + s) + ln((m + s)/(2m)) → 0`
  have hE1 : Tendsto (fun m => (m / s m - 1) * log (m + s m)) atTop (𝓝 0) := by
    have hb : Tendsto (fun m => 2 / s m) atTop (𝓝 0) := by
      have hs_top : Tendsto s atTop atTop := by
        have := Tendsto.pos_mul_atTop one_pos hsm tendsto_id
        refine this.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with m hm
        simp only [id]; field_simp
      exact tendsto_const_nhds.div_atTop hs_top
    apply squeeze_zero' _ _ hb
    · filter_upwards [eventually_gt_atTop 1] with m hm
      have hk : 0 < m ^ 2 - 1 := by nlinarith
      have hs0 : 0 < s m := sqrt_pos.2 hk
      have hsm' : s m < m := by
        have : s m ^ 2 = m ^ 2 - 1 := sq_sqrt hk.le
        nlinarith
      apply mul_nonneg
      · rw [sub_nonneg, le_div_iff₀ hs0]; linarith
      · apply log_nonneg; linarith
    · filter_upwards [eventually_gt_atTop 1] with m hm
      have hk : 0 < m ^ 2 - 1 := by nlinarith
      have hs0 : 0 < s m := sqrt_pos.2 hk
      have hs2 : s m ^ 2 = m ^ 2 - 1 := sq_sqrt hk.le
      have hsm' : s m < m := by nlinarith
      have hlog : log (m + s m) ≤ m + s m :=
        (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hdiff : m / s m - 1 = 1 / (s m * (m + s m)) := by
        field_simp
        nlinarith [hs2]
      rw [hdiff]
      calc 1 / (s m * (m + s m)) * log (m + s m) ≤ 1 / (s m * (m + s m)) * (m + s m) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = 1 / s m := by field_simp
        _ ≤ 2 / s m := by gcongr; norm_num
  have hE2 : Tendsto (fun m => log ((m + s m) / (2 * m))) atTop (𝓝 0) := by
    have h := ((hsm.const_add 1).div_const 2)
    rw [show ((1:ℝ) + 1) / 2 = 1 by norm_num] at h
    have := (continuousAt_log one_ne_zero).tendsto.comp h
    rw [log_one] at this
    apply this.congr'
    filter_upwards [eventually_gt_atTop 1] with m hm
    simp only [Function.comp]
    congr 1
    field_simp
  -- ratio
  have hq : Tendsto (fun m => ((m / s m - 1) * log (m + s m) + log ((m + s m) / (2 * m))) /
      (log (2 * m) - 1)) atTop (𝓝 0) := (hE1.add hE2).div_atTop hlog2m
  have hfac : Tendsto (fun m => (s m / m) ^ 2) atTop (𝓝 1) := by
    simpa using hsm.pow 2
  have h := ((tendsto_const_nhds (x := (1:ℝ))).add hq).div hfac one_ne_zero
  rw [add_zero, div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 2] with m hm
  have hm1 : 1 < m := by linarith
  have hk : 0 < m ^ 2 - 1 := by nlinarith
  have hs0 : 0 < s m := sqrt_pos.2 hk
  have hs2 : s m ^ 2 = m ^ 2 - 1 := sq_sqrt hk.le
  have hsm' : s m < m := by nlinarith
  have hL : 0 < log (2 * m) - 1 := by
    have : 1 < log (2 * m) := by
      rw [lt_log_iff_exp_lt (by linarith)]
      have := exp_one_lt_d9; linarith
    linarith
  -- `ln((m + s)/(m − s)) = 2 ln(m + s)`
  have hlog : log ((m + s m) / (m - s m)) = 2 * log (m + s m) := by
    have : (m + s m) / (m - s m) = (m + s m) ^ 2 := by
      have hne : m - s m ≠ 0 := by linarith
      rw [div_eq_iff hne]; nlinarith [hs2]
    rw [this, log_pow]; norm_num
  have hsplit : log (m + s m) = log ((m + s m) / (2 * m)) + log (2 * m) := by
    rw [log_div (by linarith) (by linarith)]; ring
  simp only [Pi.div_apply]
  rw [demag_prolate hm1]
  simp only [s] at hlog hsplit hs0 hs2 hsm' ⊢
  have hs3 : sqrt (m ^ 2 - 1) ^ 3 = sqrt (m ^ 2 - 1) * (m ^ 2 - 1) := by
    rw [pow_succ, sq_sqrt hk.le]; ring
  rw [hlog, hsplit, hs3]
  generalize log ((m + √(m ^ 2 - 1)) / (2 * m)) = A at *
  generalize log (2 * m) = B at *
  generalize √(m ^ 2 - 1) = S at *
  rw [← hs2]
  have hm0 : m ≠ 0 := by linarith
  field_simp
  ring

end Stoodfast.Fields.EM.Dielectrics

end

#print axioms Stoodfast.Fields.EM.Dielectrics.demag_oblate
#print axioms Stoodfast.Fields.EM.Dielectrics.demag_prolate
#print axioms Stoodfast.Fields.EM.Dielectrics.demag_disc
#print axioms Stoodfast.Fields.EM.Dielectrics.demag_needle
