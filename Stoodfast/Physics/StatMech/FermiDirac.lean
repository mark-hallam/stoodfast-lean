/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Constants

/-!
# Physics layer · statistical mechanics · the Fermi–Dirac integrals

Fermions (electrons, for example) in thermal equilibrium occupy a state of reduced energy
`x = E/(k_B T)` with probability `1/(1 + exp(x − η))`, where `η = μ/(k_B T)` is the reduced
chemical potential (Fermi–Dirac distribution: E. Fermi, *Z. Phys.* 36, 902 (1926);
P. A. M. Dirac, *Proc. R. Soc. A* 112, 661 (1926); textbook: N. W. Ashcroft and N. D. Mermin,
*Solid State Physics* (1976), Eq. (2.48)).

Every bulk property of a parabolic-band electron gas (density, conductivity, Seebeck
coefficient, Lorenz number, Hall factor, ...) is built from the **complete Fermi–Dirac
integrals**

  `F_j(η) = ∫₀^∞ x^j / (1 + exp(x − η)) dx`     (unnormalised; `j > −1`).

This is the convention of Nullius (`fermi(j, eta)`) and of J. McDougall and E. C. Stoner,
*Phil. Trans. R. Soc. A* 237, 67 (1938). The *normalised* integral is `F_j / Γ(j+1)`
(J. S. Blakemore, *Solid-State Electron.* 25, 1067 (1982)).

## Main results

* `fermi_integrableOn`: the integral converges for `j > −1`.
* `fermi_pos`: `F_j(η) > 0`.
* `moment_occ_deriv`: `∫₀^∞ x^a · (−∂f/∂x) dx = a · F_{a−1}(η)` for `a > 0` (integration by
  parts; `−∂f/∂x = f(1 − f)`).
* `fermi_hasDerivAt`: `dF_j/dη = j · F_{j−1}` for `j > 0`.
-/

noncomputable section

namespace Stoodfast.Physics.FermiDirac

open Real MeasureTheory Set Filter Topology


/-- Fermi–Dirac occupation `1 / (1 + exp(x − η))`. -/
def occ (η x : ℝ) : ℝ := 1 / (1 + exp (x - η))

/-- Complete Fermi–Dirac integral, unnormalised (Nullius convention):
`F_j(η) = ∫₀^∞ x^j / (1 + exp(x − η)) dx`. -/
def fermi (j η : ℝ) : ℝ := ∫ x in Ioi (0:ℝ), x ^ j * occ η x

/-- The Fermi–Dirac occupation is positive. -/
lemma occ_pos (η x : ℝ) : 0 < occ η x := by unfold occ; positivity

/-- Boltzmann tail bound: `occ η x ≤ exp η · exp(−x)`. -/
lemma occ_le_exp (η x : ℝ) : occ η x ≤ exp η * exp (-x) := by
  unfold occ
  rw [div_le_iff₀ (by have := exp_pos (x - η); linarith), ← exp_add]
  have : exp (η + -x) * exp (x - η) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
  nlinarith [exp_pos (η + -x), exp_pos (x - η)]

/-- The Fermi–Dirac occupation is at most `1`. -/
lemma occ_le_one (η x : ℝ) : occ η x ≤ 1 := by
  unfold occ; rw [div_le_one (by positivity)]; linarith [exp_pos (x - η)]

/-- `occ` as a function of `η` has derivative `occ (1 − occ)`. -/
lemma occ_hasDerivAt_eta (η x : ℝ) :
    HasDerivAt (fun s => occ s x) (occ η x * (1 - occ η x)) η := by
  have h1 : HasDerivAt (fun s => 1 + exp (x - s)) (exp (x - η) * (0 - 1)) η :=
    ((hasDerivAt_const η x).sub (hasDerivAt_id' η)).exp.const_add 1
  have h2 := (hasDerivAt_const η (1:ℝ)).div h1 (by positivity)
  unfold occ
  convert h2 using 1
  field_simp
  ring

/-- `occ` as a function of `x` has derivative `−occ (1 − occ)`. -/
lemma occ_hasDerivAt_x (η x : ℝ) :
    HasDerivAt (fun y => occ η y) (-(occ η x * (1 - occ η x))) x := by
  have h1 : HasDerivAt (fun y => 1 + exp (y - η)) (exp (x - η) * (1 - 0)) x :=
    ((hasDerivAt_id' x).sub (hasDerivAt_const x η)).exp.const_add 1
  have h2 := (hasDerivAt_const x (1:ℝ)).div h1 (by positivity)
  unfold occ
  convert h2 using 1
  field_simp
  ring

/-- The Fermi–Dirac occupation is continuous in `x`. -/
lemma occ_continuous (η : ℝ) : Continuous (fun x => occ η x) := by
  unfold occ
  exact continuous_const.div (continuous_const.add (continuous_exp.comp
    (continuous_id.sub continuous_const))) (fun _ => ne_of_gt (add_pos one_pos (exp_pos _)))

/-- Integrability of `x^a · exp(−x)`-dominated integrands on `(0, ∞)` for `a > −1`. -/
lemma integrableOn_of_le_gamma {f : ℝ → ℝ} {a C : ℝ} (ha : -1 < a)
    (hf : ContinuousOn f (Ioi 0)) (hb : ∀ x ∈ Ioi (0 : ℝ), |f x| ≤ C * (exp (-x) * x ^ a)) :
    IntegrableOn f (Ioi 0) := by
  have hg : IntegrableOn (fun x => C * (exp (-x) * x ^ a)) (Ioi 0) := by
    have h := (GammaIntegral_convergent (s := a + 1) (by linarith)).const_mul C
    simp only [add_sub_cancel_right] at h
    exact h
  refine hg.mono' (hf.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simpa [Real.norm_eq_abs] using hb x hx

/-- Integration by parts: `∫ x^j occ(1 − occ) = j ∫ x^(j−1) occ` for `j > 0`. -/
theorem moment_occ_deriv (j η : ℝ) (hj : 0 < j) :
    ∫ x in Ioi (0:ℝ), x ^ j * (occ η x * (1 - occ η x)) =
      j * fermi (j - 1) η := by
  have hu : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun x => x ^ j) (j * x ^ (j - 1)) x :=
    fun x hx => hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
  have hv : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun y => -occ η y) (occ η x * (1 - occ η x)) x := by
    intro x _
    have h := (occ_hasDerivAt_x η x).neg
    simp only [neg_neg] at h
    exact h
  have hcontpow : ∀ b : ℝ, ContinuousOn (fun x : ℝ => x ^ b) (Ioi 0) := fun b =>
    fun x hx => (continuousAt_rpow_const x b (Or.inl (ne_of_gt hx))).continuousWithinAt
  have huv' : IntegrableOn ((fun x => x ^ j) * fun x => occ η x * (1 - occ η x)) (Ioi 0) := by
    refine integrableOn_of_le_gamma (a := j) (C := exp η) (by linarith) ?_ ?_
    · exact (hcontpow j).mul ((occ_continuous η).continuousOn.mul
        (continuousOn_const.sub (occ_continuous η).continuousOn))
    · intro x hx
      have hx0 : (0:ℝ) < x := hx
      have h1 := occ_le_exp η x
      have h2 := occ_le_one η x
      have h3 := occ_pos η x
      have hp : 0 < x ^ j := rpow_pos_of_pos hx0 j
      simp only [Pi.mul_apply]
      rw [abs_of_nonneg (mul_nonneg hp.le (mul_nonneg h3.le (by linarith)))]
      have : occ η x * (1 - occ η x) ≤ exp η * exp (-x) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hp.le]
  have hu'v : IntegrableOn ((fun x => j * x ^ (j - 1)) * fun y => -occ η y) (Ioi 0) := by
    refine integrableOn_of_le_gamma (a := j - 1) (C := j * exp η) (by linarith) ?_ ?_
    · exact (continuousOn_const.mul (hcontpow (j - 1))).mul (occ_continuous η).continuousOn.neg
    · intro x hx
      have hx0 : (0:ℝ) < x := hx
      have hp : 0 < x ^ (j - 1) := rpow_pos_of_pos hx0 _
      simp only [Pi.mul_apply, mul_neg, abs_neg]
      rw [abs_of_nonneg (by have := occ_pos η x; positivity)]
      have := mul_le_mul_of_nonneg_left (occ_le_exp η x) (by positivity : 0 ≤ j * x ^ (j - 1))
      nlinarith
  -- boundary term at 0⁺: x^j · (−occ) → 0
  have h0 : Tendsto ((fun x => x ^ j) * fun y => -occ η y) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => x ^ j * -occ η x) 0 :=
      (continuousAt_rpow_const 0 j (Or.inr hj.le)).mul (occ_continuous η).neg.continuousAt
    have hc' := hc.tendsto
    have h00 : (0:ℝ) ^ j * -occ η 0 = 0 := by simp [zero_rpow hj.ne']
    rw [h00] at hc'
    exact hc'.mono_left nhdsWithin_le_nhds
  -- boundary term at ∞: |x^j occ| ≤ e^η x^j e^{−x} → 0
  have hinf : Tendsto ((fun x => x ^ j) * fun y => -occ η y) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => exp η * (x ^ j * exp (-1 * x))) atTop (𝓝 (exp η * 0)) :=
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero j 1 one_pos).const_mul _
    rw [mul_zero] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Pi.mul_apply, mul_neg, norm_neg, Real.norm_eq_abs]
    rw [abs_of_nonneg (by have := occ_pos η x; positivity)]
    have := mul_le_mul_of_nonneg_left (occ_le_exp η x) (rpow_pos_of_pos hx j).le
    simp only [neg_mul, one_mul]
    nlinarith
  have := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h0 hinf
  rw [this]
  simp only [sub_zero, zero_sub, fermi]
  rw [← integral_neg, ← integral_const_mul]
  congr 1; funext x; ring

/-- **Derivative of the Fermi–Dirac integral.** For every `j > 0`,
`d F_j / dη = j · F_{j−1}` (unnormalised convention). In particular
`d F_{1/2}/dη = (1/2) F_{−1/2}`. -/
theorem fermi_hasDerivAt (j η₀ : ℝ) (hj : 0 < j) :
    HasDerivAt (fermi j) (j * fermi (j - 1) η₀) η₀ := by
  have hcontpow : ContinuousOn (fun x : ℝ => x ^ j) (Ioi 0) :=
    fun x hx => (continuousAt_rpow_const x j (Or.inl (ne_of_gt hx))).continuousWithinAt
  set μ : Measure ℝ := volume.restrict (Ioi 0)
  have hmeas : ∀ η, AEStronglyMeasurable (fun x => x ^ j * occ η x) μ := fun η =>
    (hcontpow.mul (occ_continuous η).continuousOn).aestronglyMeasurable measurableSet_Ioi
  have hint : Integrable (fun x => x ^ j * occ η₀ x) μ := by
    refine integrableOn_of_le_gamma (a := j) (C := exp η₀) (by linarith)
      (hcontpow.mul (occ_continuous η₀).continuousOn) ?_
    intro x hx
    have hp : 0 < x ^ j := rpow_pos_of_pos hx j
    rw [abs_of_nonneg (mul_nonneg hp.le (occ_pos η₀ x).le)]
    have := mul_le_mul_of_nonneg_left (occ_le_exp η₀ x) hp.le
    nlinarith
  have hbound_int : Integrable (fun x => exp (η₀ + 1) * (exp (-x) * x ^ j)) μ := by
    have h := (GammaIntegral_convergent (s := j + 1) (by linarith)).const_mul (exp (η₀ + 1))
    simp only [add_sub_cancel_right] at h
    exact h
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun η x => x ^ j * occ η x)
    (F' := fun η x => x ^ j * (occ η x * (1 - occ η x)))
    (x₀ := η₀) (s := Metric.ball η₀ 1)
    (bound := fun x => exp (η₀ + 1) * (exp (-x) * x ^ j))
    (Metric.ball_mem_nhds η₀ one_pos)
    (Filter.Eventually.of_forall hmeas) hint
    (((hcontpow.mul ((occ_continuous η₀).continuousOn.mul
      (continuousOn_const.sub (occ_continuous η₀).continuousOn)))).aestronglyMeasurable
      measurableSet_Ioi)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx η hη
      have hx0 : (0:ℝ) < x := hx
      have hp : 0 < x ^ j := rpow_pos_of_pos hx0 j
      have h1 := occ_le_exp η x
      have h2 := occ_le_one η x
      have h3 := occ_pos η x
      have hηle : η ≤ η₀ + 1 := by
        have := Metric.mem_ball.mp hη
        rw [Real.dist_eq] at this
        linarith [abs_lt.mp this]
      have hexp : exp η ≤ exp (η₀ + 1) := exp_le_exp.mpr hηle
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp.le (mul_nonneg h3.le (by linarith)))]
      have h4 : occ η x * (1 - occ η x) ≤ exp (η₀ + 1) * exp (-x) := by
        have := mul_le_mul_of_nonneg_right hexp (exp_pos (-x)).le
        nlinarith
      have := mul_le_mul_of_nonneg_left h4 hp.le
      nlinarith)
    hbound_int
    (by
      filter_upwards with x η _
      exact (occ_hasDerivAt_eta η x).const_mul (x ^ j))
  have h2 := key.2
  rw [show (∫ a, (fun η x => x ^ j * (occ η x * (1 - occ η x))) η₀ a ∂μ) =
      j * fermi (j - 1) η₀ from moment_occ_deriv j η₀ hj] at h2
  exact h2

/-- For `a > −1`, `x^a · (−∂f/∂x)` is integrable on `(0, ∞)` (recall `−∂f/∂x = f(1 − f)`). -/
theorem moment_integrableOn (a η : ℝ) (ha : -1 < a) :
    IntegrableOn (fun x : ℝ => x ^ a * (occ η x * (1 - occ η x))) (Ioi 0) := by
  have hcontpow : ContinuousOn (fun x : ℝ => x ^ a) (Ioi 0) :=
    fun x hx => (continuousAt_rpow_const x a (Or.inl (ne_of_gt hx))).continuousWithinAt
  refine integrableOn_of_le_gamma (a := a) (C := exp η) ha ?_ ?_
  · exact hcontpow.mul ((occ_continuous η).continuousOn.mul
      (continuousOn_const.sub (occ_continuous η).continuousOn))
  · intro x hx
    have hx0 : (0:ℝ) < x := hx
    have h1 := occ_le_exp η x
    have h2 := occ_le_one η x
    have h3 := occ_pos η x
    have hp : 0 < x ^ a := rpow_pos_of_pos hx0 a
    rw [abs_of_nonneg (mul_nonneg hp.le (mul_nonneg h3.le (by linarith)))]
    have : occ η x * (1 - occ η x) ≤ exp η * exp (-x) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hp.le]

/-- The integrand of `F_j` is continuous on `(0, ∞)`. -/
lemma integrand_continuousOn (j η : ℝ) :
    ContinuousOn (fun x : ℝ => x ^ j * occ η x) (Ioi 0) := by
  have h : ContinuousOn (fun x : ℝ => x ^ j) (Ioi 0) :=
    fun x hx => (continuousAt_rpow_const x j (Or.inl (ne_of_gt hx))).continuousWithinAt
  exact h.mul (occ_continuous η).continuousOn

/-- **Convergence.** For `j > −1` the Fermi–Dirac integrand is integrable on `(0, ∞)`. -/
theorem fermi_integrableOn (j η : ℝ) (hj : -1 < j) :
    IntegrableOn (fun x : ℝ => x ^ j * occ η x) (Ioi 0) := by
  refine integrableOn_of_le_gamma (a := j) (C := exp η) hj (integrand_continuousOn j η) ?_
  intro x hx
  have hp : 0 < x ^ j := rpow_pos_of_pos hx j
  rw [abs_of_nonneg (mul_nonneg hp.le (occ_pos η x).le)]
  have := mul_le_mul_of_nonneg_left (occ_le_exp η x) hp.le
  nlinarith

/-- **Positivity.** `F_j(η) > 0` for `j > −1`. -/
theorem fermi_pos (j η : ℝ) (hj : -1 < j) : 0 < fermi j η := by
  unfold fermi
  rw [integral_pos_iff_support_of_nonneg_ae]
  · have hsupp : Ioi (0:ℝ) ⊆ Function.support (fun x : ℝ => x ^ j * occ η x) := by
      intro x hx
      exact (mul_pos (rpow_pos_of_pos hx j) (occ_pos η x)).ne'
    have : (0:ENNReal) < volume (Ioi (0:ℝ)) := by simp
    calc (0:ENNReal) < volume (Ioi (0:ℝ)) := this
      _ = (volume.restrict (Ioi (0:ℝ))) (Ioi 0) := by simp
      _ ≤ _ := measure_mono hsupp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (mul_pos (rpow_pos_of_pos hx j) (occ_pos η x)).le
  · exact fermi_integrableOn j η hj

/-- `F_j(η) ≠ 0` for `j > −1`. -/
theorem fermi_ne_zero (j η : ℝ) (hj : -1 < j) : fermi j η ≠ 0 := (fermi_pos j η hj).ne'

end Stoodfast.Physics.FermiDirac

end

#print axioms Stoodfast.Physics.FermiDirac.fermi_hasDerivAt
#print axioms Stoodfast.Physics.FermiDirac.moment_occ_deriv
#print axioms Stoodfast.Physics.FermiDirac.fermi_pos
