/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.StatMech.FermiDirac

/-!
# Physics layer · statistical mechanics · limits of the Fermi–Dirac integrals

This file continues `Stoodfast/Physics/StatMech/FermiDirac.lean`. With the unnormalised
convention `F_j(η) = ∫₀^∞ x^j / (1 + exp(x − η)) dx` (J. McDougall and E. C. Stoner,
*Phil. Trans. R. Soc. A* 237, 67 (1938)) it proves the two classical limiting regimes of an
ideal Fermi gas and the ratio limits that the transport formulas are built from.

## Main results

All for real orders `j > −1`, nothing assumed beyond the definition.

* `fermi_zero`: the closed form `F_0(η) = log(1 + exp η)`
  (J. S. Blakemore, *Solid-State Electron.* 25, 1067 (1982), the order-zero case; equation
  number to check).
* `fermi_le_gamma_mul_exp`, `gamma_mul_exp_div_le_fermi`: the two-sided bound
  `Γ(j+1) e^η / (1 + e^η) ≤ F_j(η) ≤ Γ(j+1) e^η`.
* `fermi_div_exp_tendsto_atBot`: the non-degenerate (Boltzmann) limit
  `F_j(η) / e^η → Γ(j+1)` as `η → −∞` (Blakemore 1982, the classical limit; equation number
  to check).
* `fermi_div_rpow_tendsto_atTop`: the degenerate leading order
  `F_j(η) / η^(j+1) → 1/(j+1)` as `η → +∞` (the leading term of the Sommerfeld expansion:
  A. Sommerfeld, *Z. Phys.* 47, 1 (1928); N. W. Ashcroft and N. D. Mermin, *Solid State
  Physics* (1976), Chapter 2 and Appendix C).
* General ratio limits `fermi_ratio_tendsto_atBot`, `fermi_ratio4_tendsto_atBot`,
  `fermi_ratio4_tendsto_atTop`, and their concrete instances for the Hall factor, the
  Einstein relation, the Lorenz numbers and the Seebeck coefficient
  (`hall_factor_tendsto_atBot`, `hall_factor_tendsto_atTop`, `einstein_ratio_tendsto_atBot`,
  `lorenz_acoustic_tendsto_atBot`, `lorenz_r1_tendsto_atBot`, `lorenz_r2_tendsto_atBot`,
  `seebeck_ratio_tendsto_atBot`).

## Not proved

Any correction beyond the leading order in the degenerate limit in this file (the `π²/6`
Sommerfeld term is proved separately: `Sommerfeld.lean` for orders 0 to 4 and
`SommerfeldExpansion.lean` for real `−1 < j ≤ 2`), and no statement that a real material
obeys the parabolic-band model. The names "Hall factor", "Lorenz number" and so on
only label which combination of integrals is being bounded; the transport layer is where
those combinations are derived.
-/

noncomputable section

namespace Stoodfast.Physics.FermiDirac

open Real MeasureTheory Set Filter Topology

/-! ## Closed form at order zero -/

/-- **Closed form at order zero.** `F_0(η) = log(1 + exp η)`. -/
theorem fermi_zero (η : ℝ) : fermi 0 η = log (1 + exp η) := by
  have hderiv : ∀ x ∈ Ici (0:ℝ),
      HasDerivAt (fun x => -log (1 + exp (η - x))) (occ η x) x := by
    intro x _
    have h1 : HasDerivAt (fun y => 1 + exp (η - y)) (exp (η - x) * (0 - 1)) x :=
      ((hasDerivAt_const x η).sub (hasDerivAt_id' x)).exp.const_add 1
    have h2 := (h1.log (by positivity)).neg
    convert h2 using 1
    unfold occ
    have : exp (x - η) = (exp (η - x))⁻¹ := by rw [← exp_neg]; ring_nf
    rw [this]
    have := exp_pos (η - x)
    field_simp
    ring
  have hint : IntegrableOn (fun x => occ η x) (Ioi 0) := by
    have := fermi_integrableOn 0 η (by norm_num)
    simpa using this
  have hlim : Tendsto (fun x => -log (1 + exp (η - x))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => η + -x) atTop atBot :=
      tendsto_atBot_add_const_left atTop η tendsto_neg_atTop_atBot
    have h2 : Tendsto (fun x : ℝ => 1 + exp (η + -x)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_exp_atBot.comp h1)
    have h3 := ((continuousAt_log (by norm_num : (1 + 0 : ℝ) ≠ 0)).tendsto.comp h2).neg
    simpa [sub_eq_add_neg, Function.comp_def] using h3
  have key := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  have : fermi 0 η = ∫ x in Ioi (0:ℝ), occ η x := by simp [fermi]
  rw [this, key]
  simp

/-! ## Non-degenerate (Boltzmann) regime -/

/-- `exp(−x) x^j` is integrable on `(0, ∞)` for `j > −1`. -/
lemma gamma_integrableOn (j : ℝ) (hj : -1 < j) :
    IntegrableOn (fun x : ℝ => exp (-x) * x ^ j) (Ioi 0) := by
  have h := GammaIntegral_convergent (s := j + 1) (by linarith)
  simp only [add_sub_cancel_right] at h
  exact h

/-- `∫₀^∞ exp(−x) x^j dx = Γ(j + 1)` for `j > −1`. -/
lemma gamma_integral (j : ℝ) (hj : -1 < j) :
    ∫ x in Ioi (0:ℝ), exp (-x) * x ^ j = Real.Gamma (j + 1) := by
  rw [Real.Gamma_eq_integral (by linarith)]
  simp

/-- `occ` written with the decaying exponential. -/
lemma occ_eq (η x : ℝ) : occ η x = exp (η - x) / (1 + exp (η - x)) := by
  unfold occ
  have : exp (x - η) = (exp (η - x))⁻¹ := by rw [← exp_neg]; ring_nf
  rw [this]
  have := exp_pos (η - x)
  field_simp
  ring

/-- **Boltzmann upper bound.** `F_j(η) ≤ Γ(j+1) · e^η`. -/
theorem fermi_le_gamma_mul_exp (j η : ℝ) (hj : -1 < j) :
    fermi j η ≤ Real.Gamma (j + 1) * exp η := by
  have h : fermi j η ≤ ∫ x in Ioi (0:ℝ), exp η * (exp (-x) * x ^ j) := by
    unfold fermi
    refine setIntegral_mono_on (fermi_integrableOn j η hj)
      ((gamma_integrableOn j hj).const_mul _) measurableSet_Ioi ?_
    intro x hx
    have hp : 0 < x ^ j := rpow_pos_of_pos hx j
    have := mul_le_mul_of_nonneg_left (occ_le_exp η x) hp.le
    nlinarith
  rw [integral_const_mul, gamma_integral j hj] at h
  linarith

/-- **Boltzmann lower bound.** `Γ(j+1) · e^η / (1 + e^η) ≤ F_j(η)`. -/
theorem gamma_mul_exp_div_le_fermi (j η : ℝ) (hj : -1 < j) :
    Real.Gamma (j + 1) * exp η / (1 + exp η) ≤ fermi j η := by
  have h : ∫ x in Ioi (0:ℝ), exp η / (1 + exp η) * (exp (-x) * x ^ j) ≤ fermi j η := by
    unfold fermi
    refine setIntegral_mono_on ((gamma_integrableOn j hj).const_mul _)
      (fermi_integrableOn j η hj) measurableSet_Ioi ?_
    intro x hx
    have hx0 : (0:ℝ) < x := hx
    have hp : 0 < x ^ j := rpow_pos_of_pos hx j
    have hle : exp (η - x) ≤ exp η := exp_le_exp.mpr (by linarith)
    have hsplit : exp η * exp (-x) = exp (η - x) := by rw [← exp_add]; ring_nf
    have hocc : exp η / (1 + exp η) * exp (-x) ≤ occ η x := by
      rw [occ_eq, div_mul_eq_mul_div, hsplit]
      exact div_le_div_of_nonneg_left (exp_pos _).le (by positivity) (by linarith)
    have := mul_le_mul_of_nonneg_left hocc hp.le
    nlinarith
  rw [integral_const_mul, gamma_integral j hj] at h
  have e : Real.Gamma (j + 1) * exp η / (1 + exp η) =
      exp η / (1 + exp η) * Real.Gamma (j + 1) := by ring
  rw [e]; exact h

/-- **Non-degenerate (Boltzmann) limit.** `F_j(η) / e^η → Γ(j+1)` as `η → −∞`: far below the
band edge the Fermi gas is a classical Maxwell–Boltzmann gas. -/
theorem fermi_div_exp_tendsto_atBot (j : ℝ) (hj : -1 < j) :
    Tendsto (fun η => fermi j η / exp η) atBot (𝓝 (Real.Gamma (j + 1))) := by
  have hlow : Tendsto (fun η : ℝ => Real.Gamma (j + 1) / (1 + exp η)) atBot
      (𝓝 (Real.Gamma (j + 1))) := by
    have h2 : Tendsto (fun η : ℝ => 1 + exp η) atBot (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_exp_atBot
    have := (tendsto_const_nhds (x := Real.Gamma (j + 1))).div h2 (by norm_num)
    rw [add_zero, div_one] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
  · intro η
    have h := gamma_mul_exp_div_le_fermi j η hj
    have he := exp_pos η
    simp only
    rw [le_div_iff₀ he]
    calc Real.Gamma (j + 1) / (1 + exp η) * exp η
        = Real.Gamma (j + 1) * exp η / (1 + exp η) := by ring
      _ ≤ fermi j η := h
  · intro η
    simp only
    rw [div_le_iff₀ (exp_pos η)]
    exact fermi_le_gamma_mul_exp j η hj

/-! ## Degenerate regime, leading order -/

/-- Scaling the integration variable: `F_j(η) = η^(j+1) ∫₀^∞ t^j / (1 + exp(η(t − 1))) dt`
for `η > 0`. -/
lemma fermi_eq_rpow_mul_integral (j η : ℝ) (hη : 0 < η) :
    fermi j η = η ^ (j + 1) * ∫ t in Ioi (0:ℝ), t ^ j * occ η (η * t) := by
  have h := integral_comp_mul_left_Ioi (fun x : ℝ => x ^ j * occ η x) 0 hη
  simp only [mul_zero, smul_eq_mul] at h
  have h2 : ∫ t in Ioi (0:ℝ), (η * t) ^ j * occ η (η * t) =
      η ^ j * ∫ t in Ioi (0:ℝ), t ^ j * occ η (η * t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (0:ℝ) < t := ht
    rw [mul_rpow hη.le ht0.le]; ring
  rw [h2] at h
  unfold fermi
  rw [rpow_add hη, rpow_one]
  have : (∫ x in Ioi (0:ℝ), x ^ j * occ η x) =
      η * (η ^ j * ∫ t in Ioi (0:ℝ), t ^ j * occ η (η * t)) := by
    rw [h]; field_simp
  rw [this]; ring

/-- The scaled occupation is dominated by `e · e^{−t}` once `η ≥ 1`. -/
lemma occ_scaled_le (η t : ℝ) (hη : 1 ≤ η) : occ η (η * t) ≤ exp 1 * exp (-t) := by
  rw [← exp_add]
  rcases le_or_gt t 1 with ht | ht
  · calc occ η (η * t) ≤ 1 := occ_le_one _ _
      _ ≤ exp (1 + -t) := one_le_exp (by linarith)
  · calc occ η (η * t) ≤ exp η * exp (-(η * t)) := occ_le_exp _ _
      _ = exp (η + -(η * t)) := by rw [← exp_add]
      _ ≤ exp (1 + -t) := exp_le_exp.mpr (by nlinarith)

/-- **Degenerate leading order.** `F_j(η) / η^(j+1) → 1/(j+1)` as `η → +∞`: deep in the band
the Fermi gas fills every state below the Fermi level and none above. -/
theorem fermi_div_rpow_tendsto_atTop (j : ℝ) (hj : -1 < j) :
    Tendsto (fun η => fermi j η / η ^ (j + 1)) atTop (𝓝 (1 / (j + 1))) := by
  have hcontpow : ContinuousOn (fun x : ℝ => x ^ j) (Ioi 0) :=
    fun x hx => (continuousAt_rpow_const x j (Or.inl (ne_of_gt hx))).continuousWithinAt
  set μ : Measure ℝ := volume.restrict (Ioi 0) with hμ
  have hdct : Tendsto (fun η : ℝ => ∫ t, t ^ j * occ η (η * t) ∂μ) atTop
      (𝓝 (∫ t, (Iio (1:ℝ)).indicator (fun t => t ^ j) t ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => exp 1 * (exp (-t) * t ^ j)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall (fun η => ?_)
      exact (hcontpow.mul ((occ_continuous η).comp
        (continuous_const.mul continuous_id)).continuousOn).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with η hη
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hp : 0 < t ^ j := rpow_pos_of_pos ht j
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp.le (occ_pos _ _).le)]
      have := mul_le_mul_of_nonneg_left (occ_scaled_le η t hη) hp.le
      nlinarith
    · exact (gamma_integrableOn j hj).const_mul _
    · have hne : ∀ᵐ t ∂μ, t ≠ 1 := by
        have : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := by
          rw [ae_iff]; simp
        exact ae_restrict_of_ae this
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hne] with t ht hne
      rcases lt_or_gt_of_ne hne with h1 | h1
      · rw [indicator_of_mem (by exact h1)]
        have hlin : Tendsto (fun η : ℝ => η * t - η) atTop atBot := by
          have : Tendsto (fun η : ℝ => η * (t - 1)) atTop atBot :=
            tendsto_id.atTop_mul_const_of_neg (by linarith)
          refine this.congr (fun η => by ring)
        have h2 : Tendsto (fun η : ℝ => 1 + exp (η * t - η)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_exp_atBot.comp hlin)
        have h3 := (tendsto_const_nhds (x := (1:ℝ))).div h2 (by norm_num)
        have h4 := (tendsto_const_nhds (x := t ^ j)).mul h3
        simpa [occ] using h4
      · rw [indicator_of_notMem (by simp only [mem_Iio, not_lt]; exact h1.le)]
        have hlin : Tendsto (fun η : ℝ => η + -(η * t)) atTop atBot := by
          have : Tendsto (fun η : ℝ => η * (1 - t)) atTop atBot :=
            tendsto_id.atTop_mul_const_of_neg (by linarith)
          refine this.congr (fun η => by ring)
        have hup : Tendsto (fun η : ℝ => t ^ j * exp (η + -(η * t))) atTop (𝓝 (t ^ j * 0)) :=
          tendsto_const_nhds.mul (tendsto_exp_atBot.comp hlin)
        rw [mul_zero] at hup
        have hp : 0 < t ^ j := rpow_pos_of_pos ht j
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup ?_ ?_
        · intro η; exact mul_nonneg hp.le (occ_pos _ _).le
        · intro η
          have := occ_le_exp η (η * t)
          rw [← exp_add] at this
          exact mul_le_mul_of_nonneg_left this hp.le
  have hval : ∫ t, (Iio (1:ℝ)).indicator (fun t => t ^ j) t ∂μ = 1 / (j + 1) := by
    rw [hμ, setIntegral_indicator measurableSet_Iio]
    have : Ioi (0:ℝ) ∩ Iio 1 = Ioo 0 1 := rfl
    rw [this, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl hj)]
    rw [one_rpow, zero_rpow (by linarith), sub_zero]
  rw [hval] at hdct
  refine hdct.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with η hη
  have : η ^ (j + 1) ≠ 0 := (rpow_pos_of_pos hη _).ne'
  rw [fermi_eq_rpow_mul_integral j η hη]
  exact (mul_div_cancel_left₀ _ this).symm

/-! ## Ratio limits -/

/-- **Ratio of two Fermi–Dirac integrals, non-degenerate limit.**
`F_a(η) / F_b(η) → Γ(a+1) / Γ(b+1)` as `η → −∞`. -/
theorem fermi_ratio_tendsto_atBot (a b : ℝ) (ha : -1 < a) (hb : -1 < b) :
    Tendsto (fun η => fermi a η / fermi b η) atBot
      (𝓝 (Real.Gamma (a + 1) / Real.Gamma (b + 1))) := by
  have h := (fermi_div_exp_tendsto_atBot a ha).div (fermi_div_exp_tendsto_atBot b hb)
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  refine h.congr (fun η => ?_)
  simp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ (exp_pos η).ne' _ _

/-- **Ratio of two products, non-degenerate limit.**
`F_a F_b / (F_c F_d) → Γ(a+1) Γ(b+1) / (Γ(c+1) Γ(d+1))` as `η → −∞`. -/
theorem fermi_ratio4_tendsto_atBot (a b c d : ℝ) (ha : -1 < a) (hb : -1 < b)
    (hc : -1 < c) (hd : -1 < d) :
    Tendsto (fun η => fermi a η * fermi b η / (fermi c η * fermi d η)) atBot
      (𝓝 (Real.Gamma (a + 1) * Real.Gamma (b + 1) /
        (Real.Gamma (c + 1) * Real.Gamma (d + 1)))) := by
  have h := (fermi_ratio_tendsto_atBot a c ha hc).mul (fermi_ratio_tendsto_atBot b d hb hd)
  rw [div_mul_div_comm] at h
  refine h.congr (fun η => ?_)
  rw [div_mul_div_comm]

/-- **Ratio of two products, degenerate limit.** If `a + b = c + d` then
`F_a F_b / (F_c F_d) → (c+1)(d+1) / ((a+1)(b+1))` as `η → +∞`. -/
theorem fermi_ratio4_tendsto_atTop (a b c d : ℝ) (ha : -1 < a) (hb : -1 < b)
    (hc : -1 < c) (hd : -1 < d) (habcd : a + b = c + d) :
    Tendsto (fun η => fermi a η * fermi b η / (fermi c η * fermi d η)) atTop
      (𝓝 ((c + 1) * (d + 1) / ((a + 1) * (b + 1)))) := by
  have hnum := (fermi_div_rpow_tendsto_atTop a ha).mul (fermi_div_rpow_tendsto_atTop b hb)
  have hden := (fermi_div_rpow_tendsto_atTop c hc).mul (fermi_div_rpow_tendsto_atTop d hd)
  have hc1 : c + 1 ≠ 0 := by linarith
  have hd1 : d + 1 ≠ 0 := by linarith
  have ha1 : a + 1 ≠ 0 := by linarith
  have hb1 : b + 1 ≠ 0 := by linarith
  have h := hnum.div hden (by positivity)
  have hlim : 1 / (a + 1) * (1 / (b + 1)) / (1 / (c + 1) * (1 / (d + 1))) =
      (c + 1) * (d + 1) / ((a + 1) * (b + 1)) := by
    field_simp
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with η hη
  have hpow : η ^ (a + 1) * η ^ (b + 1) = η ^ (c + 1) * η ^ (d + 1) := by
    rw [← rpow_add hη, ← rpow_add hη]
    congr 1; linarith
  have h1 : η ^ (c + 1) * η ^ (d + 1) ≠ 0 :=
    (mul_pos (rpow_pos_of_pos hη _) (rpow_pos_of_pos hη _)).ne'
  simp only [Pi.div_apply]
  rw [div_mul_div_comm, div_mul_div_comm, hpow]
  exact div_div_div_cancel_right₀ h1 _ _

/-- **Ratio of two integrals, degenerate limit**, after removing the power of `η`:
`F_a(η) / (η^(a−b) F_b(η)) → (b+1)/(a+1)` as `η → +∞`. -/
theorem fermi_ratio_tendsto_atTop (a b : ℝ) (ha : -1 < a) (hb : -1 < b) :
    Tendsto (fun η => fermi a η / (η ^ (a - b) * fermi b η)) atTop
      (𝓝 ((b + 1) / (a + 1))) := by
  have ha1 : a + 1 ≠ 0 := by linarith
  have hb1 : b + 1 ≠ 0 := by linarith
  have h := (fermi_div_rpow_tendsto_atTop a ha).div (fermi_div_rpow_tendsto_atTop b hb)
    (by positivity)
  have hlim : 1 / (a + 1) / (1 / (b + 1)) = (b + 1) / (a + 1) := by field_simp
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with η hη
  have hpow : η ^ (a + 1) = η ^ (a - b) * η ^ (b + 1) := by
    rw [← rpow_add hη]; congr 1; ring
  have h1 : η ^ (b + 1) ≠ 0 := (rpow_pos_of_pos hη _).ne'
  have h2 : η ^ (a - b) ≠ 0 := (rpow_pos_of_pos hη _).ne'
  have h3 := fermi_ne_zero b η hb
  simp only [Pi.div_apply]
  rw [hpow]
  field_simp

/-! ## Gamma values used below -/

/-- `Γ(0 + 1) = 1`. -/
lemma gamma_zero_add_one : Real.Gamma (0 + 1) = 1 := by rw [zero_add]; exact Real.Gamma_one

/-- `Γ(1 + 1) = 1`. -/
lemma gamma_one_add_one : Real.Gamma (1 + 1) = 1 := by
  rw [one_add_one_eq_two]; exact Real.Gamma_two

/-- `Γ(2 + 1) = 2`. -/
lemma gamma_two_add_one : Real.Gamma (2 + 1) = 2 := by
  rw [show (2 + 1 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

/-- `Γ(3 + 1) = 6`. -/
lemma gamma_three_add_one : Real.Gamma (3 + 1) = 6 := by
  rw [show (3 + 1 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

/-- `Γ(4 + 1) = 24`. -/
lemma gamma_four_add_one : Real.Gamma (4 + 1) = 24 := by
  rw [show (4 + 1 : ℝ) = ((4 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

/-- `Γ(1/2 + 1) = √π / 2`. -/
lemma gamma_half_add_one : Real.Gamma (1 / 2 + 1) = sqrt π / 2 := by
  rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring

/-- `Γ(−1/2 + 1) = √π`. -/
lemma gamma_neg_half_add_one : Real.Gamma (-1 / 2 + 1) = sqrt π := by
  rw [show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num, Real.Gamma_one_half_eq]

/-! ## Concrete instances used by the transport layer -/

/-- **Hall factor, non-degenerate limit** (acoustic-phonon scattering, parabolic band):
`3 F_{1/2} F_{−1/2} / (4 F_0²) → 3π/8` as `η → −∞`. -/
theorem hall_factor_tendsto_atBot :
    Tendsto (fun η => 3 * fermi (1 / 2) η * fermi (-1 / 2) η / (4 * fermi 0 η ^ 2)) atBot
      (𝓝 (3 * π / 8)) := by
  have h := (fermi_ratio4_tendsto_atBot (1 / 2) (-1 / 2) 0 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).const_mul (3 / 4 : ℝ)
  rw [gamma_half_add_one, gamma_neg_half_add_one, gamma_zero_add_one] at h
  have hlim : (3 / 4 : ℝ) * (sqrt π / 2 * sqrt π / (1 * 1)) = 3 * π / 8 := by
    have := Real.mul_self_sqrt pi_pos.le
    nlinarith
  rw [hlim] at h
  refine h.congr (fun η => ?_)
  ring

/-- **Hall factor, degenerate limit**: `3 F_{1/2} F_{−1/2} / (4 F_0²) → 1` as `η → +∞`. -/
theorem hall_factor_tendsto_atTop :
    Tendsto (fun η => 3 * fermi (1 / 2) η * fermi (-1 / 2) η / (4 * fermi 0 η ^ 2)) atTop
      (𝓝 1) := by
  have h := (fermi_ratio4_tendsto_atTop (1 / 2) (-1 / 2) 0 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).const_mul (3 / 4 : ℝ)
  have hlim : (3 / 4 : ℝ) * ((0 + 1) * (0 + 1) / ((1 / 2 + 1) * (-1 / 2 + 1))) = 1 := by
    norm_num
  rw [hlim] at h
  refine h.congr (fun η => ?_)
  ring

/-- **Einstein relation, non-degenerate limit**: `2 F_{1/2} / F_{−1/2} → 1` as `η → −∞`
(the generalised Einstein ratio `D/μ` in units of `k_B T / q` tends to the classical value). -/
theorem einstein_ratio_tendsto_atBot :
    Tendsto (fun η => 2 * fermi (1 / 2) η / fermi (-1 / 2) η) atBot (𝓝 1) := by
  have h := (fermi_ratio_tendsto_atBot (1 / 2) (-1 / 2) (by norm_num) (by norm_num)).const_mul
    (2 : ℝ)
  rw [gamma_half_add_one, gamma_neg_half_add_one] at h
  have hlim : (2 : ℝ) * (sqrt π / 2 / sqrt π) = 1 := by
    have : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
    field_simp
  rw [hlim] at h
  refine h.congr (fun η => ?_)
  ring

/-- **Seebeck ratio, non-degenerate limit**: `2 F_1 / F_0 → 2` as `η → −∞`. -/
theorem seebeck_ratio_tendsto_atBot :
    Tendsto (fun η => 2 * fermi 1 η / fermi 0 η) atBot (𝓝 2) := by
  have h := (fermi_ratio_tendsto_atBot 1 0 (by norm_num) (by norm_num)).const_mul (2 : ℝ)
  rw [gamma_one_add_one, gamma_zero_add_one] at h
  have hlim : (2 : ℝ) * (1 / 1) = 2 := by norm_num
  rw [hlim] at h
  refine h.congr (fun η => ?_)
  ring

/-- **Lorenz number, acoustic scattering, non-degenerate limit**:
`(3 F_0 F_2 − 4 F_1²) / F_0² → 2` as `η → −∞` (in units of `(k_B/q)²`). -/
theorem lorenz_acoustic_tendsto_atBot :
    Tendsto (fun η => (3 * fermi 0 η * fermi 2 η - 4 * fermi 1 η ^ 2) / fermi 0 η ^ 2) atBot
      (𝓝 2) := by
  have h1 := (fermi_ratio4_tendsto_atBot 0 2 0 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).const_mul (3 : ℝ)
  have h2 := (fermi_ratio4_tendsto_atBot 1 1 0 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).const_mul (4 : ℝ)
  have h := h1.sub h2
  rw [gamma_zero_add_one, gamma_one_add_one, gamma_two_add_one] at h
  have hlim : (3 : ℝ) * (1 * 2 / (1 * 1)) - 4 * (1 * 1 / (1 * 1)) = 2 := by norm_num
  rw [hlim] at h
  refine h.congr (fun η => ?_)
  have := fermi_ne_zero 0 η (by norm_num)
  field_simp

/-- **Lorenz number, next scattering exponent, non-degenerate limit**:
`(8 F_1 F_3 − 9 F_2²) / (4 F_1²) → 3` as `η → −∞`. -/
theorem lorenz_r1_tendsto_atBot :
    Tendsto (fun η => (8 * fermi 1 η * fermi 3 η - 9 * fermi 2 η ^ 2) / (4 * fermi 1 η ^ 2))
      atBot (𝓝 3) := by
  have h1 := (fermi_ratio4_tendsto_atBot 1 3 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).const_mul (2 : ℝ)
  have h2 := (fermi_ratio4_tendsto_atBot 2 2 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).const_mul (9 / 4 : ℝ)
  have h := h1.sub h2
  rw [gamma_one_add_one, gamma_two_add_one, gamma_three_add_one] at h
  have hlim : (2 : ℝ) * (1 * 6 / (1 * 1)) - 9 / 4 * (2 * 2 / (1 * 1)) = 3 := by norm_num
  rw [hlim] at h
  refine h.congr (fun η => ?_)
  have := fermi_ne_zero 1 η (by norm_num)
  field_simp
  ring

/-- **Lorenz number, ionised-impurity-like exponent, non-degenerate limit**:
`(15 F_2 F_4 − 16 F_3²) / (9 F_2²) → 4` as `η → −∞`. -/
theorem lorenz_r2_tendsto_atBot :
    Tendsto (fun η => (15 * fermi 2 η * fermi 4 η - 16 * fermi 3 η ^ 2) / (9 * fermi 2 η ^ 2))
      atBot (𝓝 4) := by
  have h1 := (fermi_ratio4_tendsto_atBot 2 4 2 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).const_mul (15 / 9 : ℝ)
  have h2 := (fermi_ratio4_tendsto_atBot 3 3 2 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).const_mul (16 / 9 : ℝ)
  have h := h1.sub h2
  rw [gamma_two_add_one, gamma_three_add_one, gamma_four_add_one] at h
  have hlim : (15 / 9 : ℝ) * (2 * 24 / (2 * 2)) - 16 / 9 * (6 * 6 / (2 * 2)) = 4 := by norm_num
  rw [hlim] at h
  refine h.congr (fun η => ?_)
  have := fermi_ne_zero 2 η (by norm_num)
  field_simp

end Stoodfast.Physics.FermiDirac

end

#print axioms Stoodfast.Physics.FermiDirac.fermi_zero
#print axioms Stoodfast.Physics.FermiDirac.fermi_div_exp_tendsto_atBot
#print axioms Stoodfast.Physics.FermiDirac.fermi_div_rpow_tendsto_atTop
#print axioms Stoodfast.Physics.FermiDirac.fermi_ratio4_tendsto_atBot
#print axioms Stoodfast.Physics.FermiDirac.fermi_ratio4_tendsto_atTop
#print axioms Stoodfast.Physics.FermiDirac.hall_factor_tendsto_atBot
#print axioms Stoodfast.Physics.FermiDirac.hall_factor_tendsto_atTop
#print axioms Stoodfast.Physics.FermiDirac.einstein_ratio_tendsto_atBot
#print axioms Stoodfast.Physics.FermiDirac.seebeck_ratio_tendsto_atBot
#print axioms Stoodfast.Physics.FermiDirac.lorenz_acoustic_tendsto_atBot
#print axioms Stoodfast.Physics.FermiDirac.lorenz_r1_tendsto_atBot
#print axioms Stoodfast.Physics.FermiDirac.lorenz_r2_tendsto_atBot
