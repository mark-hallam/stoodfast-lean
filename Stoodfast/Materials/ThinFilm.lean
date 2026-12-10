/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib
import Stoodfast.Units.Constants

/-!
# Materials · thin films · the Fuchs–Sondheimer resistivity

## The formula (cited, not derived)

For a metal film of thickness `d`, bulk resistivity
`ρ₀`, bulk mean free path `λ` and surface specularity `p`, the Fuchs–Sondheimer theory gives
(K. Fuchs, *Proc. Camb. Phil. Soc.* 34, 100 (1938); E. H. Sondheimer, *Adv. Phys.* 1, 1 (1952),
eq. numbers to check)

  `ρ = ρ₀ / (1 − (3(1 − p)λ/(2d)) J(d))`,
  `J(d) = ∫₁^∞ (1/t³ − 1/t⁵)(1 − e^{−d t/λ})/(1 − p e^{−d t/λ}) dt`.

It is taken as a definition (the Boltzmann-equation derivation with Fuchs boundary conditions
is NOT reproduced here).

## Main results

No `sorry`, no new axioms.

* `integral_weight`: `∫₁^∞ (1/t³ − 1/t⁵) dt = 1/4`.
* `kernel_nonneg`, `kernel_le`: for `0 ≤ p < 1`, `d, λ > 0`, `t ≥ 1` the integrand lies between
  `0` and `1/t³ − 1/t⁵`.
* `integrable_kernel`, `fsIntegral_nonneg`, `fsIntegral_le`: hence `J(d)` is a convergent
  integral with `0 ≤ J(d) ≤ 1/4`.
* `fsIntegral_tendsto`: `J(d) → 1/4` as `d → ∞` (dominated convergence).
* `resistivity_thick`: the spec's thick-film limit `ρ ≈ ρ₀ (1 + 3λ(1 − p)/(8d))`, stated as
  `(ρ − ρ₀) / (ρ₀ · 3λ(1 − p)/(8d)) → 1` as `d → ∞` (for `p < 1`).
* `dim_ratio`: `λ/d` is dimensionless.

## Not proved

The very-thin-film limit `ρ ≈ ρ₀ 4λ/(3d(ln(λ/d) + 1 − γ))` (it needs
the logarithmic asymptotics of `J(d)` as `d → 0`); that the denominator stays positive for
every `d` (only that it tends to 1); the derivation of the formula; real films.
-/

noncomputable section

namespace Stoodfast.Materials.ThinFilm

open Real Filter Topology Set MeasureTheory

/-- The weight `1/t³ − 1/t⁵`. -/
def weight (t : ℝ) : ℝ := 1 / t ^ 3 - 1 / t ^ 5

/-- The spec's integrand `(1/t³ − 1/t⁵)(1 − e^{−d t/λ})/(1 − p e^{−d t/λ})`. -/
def kernel (p lam d t : ℝ) : ℝ :=
  (1 / t ^ 3 - 1 / t ^ 5) * (1 - exp (-d * t / lam)) / (1 - p * exp (-d * t / lam))

/-- `J(d) = ∫₁^∞ kernel`. -/
def fsIntegral (p lam d : ℝ) : ℝ := ∫ t in Ioi 1, kernel p lam d t

/-- The spec's resistivity `ρ₀ / (1 − 3(1 − p)λ/(2d) · J(d))`. -/
def resistivity (rho0 p lam d : ℝ) : ℝ :=
  rho0 / (1 - 3 * (1 - p) * lam / (2 * d) * fsIntegral p lam d)

/-- For `t > 0`, `1/t³ − 1/t⁵ = t^{−3} − t^{−5}` (real powers). -/
lemma weight_eq_rpow {t : ℝ} (ht : 0 < t) : weight t = t ^ (-3 : ℝ) - t ^ (-5 : ℝ) := by
  unfold weight
  rw [Real.rpow_neg ht.le, Real.rpow_neg ht.le, one_div, one_div]
  norm_cast

/-- The weight `1/t³ − 1/t⁵` is nonnegative for `t ≥ 1`. -/
lemma weight_nonneg {t : ℝ} (ht : 1 ≤ t) : 0 ≤ weight t := by
  unfold weight
  have h3 : 0 < t ^ 3 := by positivity
  rw [sub_nonneg]
  apply one_div_le_one_div_of_le h3
  calc t ^ 3 = t ^ 3 * 1 := by ring
    _ ≤ t ^ 3 * t ^ 2 := by gcongr; nlinarith
    _ = t ^ 5 := by ring

/-- The weight `1/t³ − 1/t⁵` is integrable on `(1, ∞)`. -/
lemma integrableOn_weight : IntegrableOn weight (Ioi 1) := by
  have h := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) one_pos).sub
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 : ℝ) < -1) one_pos)
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  rw [Pi.sub_apply, weight_eq_rpow (lt_trans one_pos ht)]

/-- `∫₁^∞ (1/t³ − 1/t⁵) dt = 1/4`. -/
theorem integral_weight : ∫ t in Ioi 1, weight t = 1 / 4 := by
  have h3 := integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) one_pos
  have h5 := integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 : ℝ) < -1) one_pos
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => weight_eq_rpow (lt_trans one_pos ht)),
    integral_sub h3 h5, integral_Ioi_rpow_of_lt (by norm_num) one_pos,
    integral_Ioi_rpow_of_lt (by norm_num) one_pos]
  norm_num

/-- The integrand factorises as `(1/t³ − 1/t⁵) · (1 − e^{−dt/λ})/(1 − p e^{−dt/λ})`. -/
lemma kernel_eq (p lam d t : ℝ) :
    kernel p lam d t = weight t * ((1 - exp (-d * t / lam)) / (1 - p * exp (-d * t / lam))) := by
  unfold kernel weight; ring

/-- For `0 ≤ p < 1` and `0 < z ≤ 1`, the factor `(1 − z)/(1 − p z)` lies in `[0, 1]`. -/
lemma factor_mem {p z : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hz0 : 0 < z) (hz1 : z ≤ 1) :
    0 ≤ (1 - z) / (1 - p * z) ∧ (1 - z) / (1 - p * z) ≤ 1 := by
  have hpz : p * z < 1 := by nlinarith
  have hden : 0 < 1 - p * z := by linarith
  refine ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).2 (by nlinarith)⟩

/-- `e^{−dt/λ} ≤ 1` for `λ > 0`, `d ≥ 0`, `t ≥ 0`. -/
lemma exp_le_one_of {lam d t : ℝ} (hl : 0 < lam) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    exp (-d * t / lam) ≤ 1 := by
  rw [exp_le_one_iff]
  have : 0 ≤ d * t / lam := by positivity
  rw [neg_mul, neg_div]; linarith

/-- The integrand is nonnegative for `0 ≤ p < 1`, `λ > 0`, `d ≥ 0`, `t ≥ 1`. -/
theorem kernel_nonneg {p lam d t : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hl : 0 < lam) (hd : 0 ≤ d)
    (ht : 1 ≤ t) : 0 ≤ kernel p lam d t := by
  rw [kernel_eq]
  exact mul_nonneg (weight_nonneg ht)
    (factor_mem hp0 hp1 (exp_pos _) (exp_le_one_of hl hd (by linarith))).1

/-- The integrand is at most the weight `1/t³ − 1/t⁵` for `0 ≤ p < 1`, `λ > 0`, `d ≥ 0`,
`t ≥ 1`. -/
theorem kernel_le {p lam d t : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hl : 0 < lam) (hd : 0 ≤ d)
    (ht : 1 ≤ t) : kernel p lam d t ≤ weight t := by
  rw [kernel_eq]
  calc weight t * ((1 - exp (-d * t / lam)) / (1 - p * exp (-d * t / lam))) ≤ weight t * 1 :=
        mul_le_mul_of_nonneg_left
          (factor_mem hp0 hp1 (exp_pos _) (exp_le_one_of hl hd (by linarith))).2
          (weight_nonneg ht)
    _ = weight t := mul_one _

/-- The integrand is measurable in `t`. -/
lemma kernel_measurable (p lam d : ℝ) : Measurable (kernel p lam d) := by
  unfold kernel; fun_prop

/-- The integrand is integrable on `(1, ∞)` for `0 ≤ p < 1`, `λ > 0`, `d ≥ 0`. -/
theorem integrable_kernel {p lam d : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hl : 0 < lam)
    (hd : 0 ≤ d) : IntegrableOn (kernel p lam d) (Ioi 1) := by
  refine integrableOn_weight.mono' (kernel_measurable p lam d).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  rw [Real.norm_of_nonneg (kernel_nonneg hp0 hp1 hl hd (le_of_lt ht))]
  exact kernel_le hp0 hp1 hl hd (le_of_lt ht)

/-- `J(d) ≥ 0` for `0 ≤ p < 1`, `λ > 0`, `d ≥ 0`. -/
theorem fsIntegral_nonneg {p lam d : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hl : 0 < lam)
    (hd : 0 ≤ d) : 0 ≤ fsIntegral p lam d :=
  setIntegral_nonneg measurableSet_Ioi (fun _ ht => kernel_nonneg hp0 hp1 hl hd (le_of_lt ht))

/-- `J(d) ≤ 1/4` for `0 ≤ p < 1`, `λ > 0`, `d ≥ 0`. -/
theorem fsIntegral_le {p lam d : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hl : 0 < lam)
    (hd : 0 ≤ d) : fsIntegral p lam d ≤ 1 / 4 := by
  rw [← integral_weight]
  exact setIntegral_mono_on (integrable_kernel hp0 hp1 hl hd) integrableOn_weight
    measurableSet_Ioi (fun t ht => kernel_le hp0 hp1 hl hd (le_of_lt ht))

/-- `J(d) → ∫₁^∞ (1/t³ − 1/t⁵) = 1/4` as `d → ∞`. -/
theorem fsIntegral_tendsto {p lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hl : 0 < lam) :
    Tendsto (fsIntegral p lam) atTop (𝓝 (1 / 4)) := by
  rw [← integral_weight]
  refine tendsto_integral_filter_of_dominated_convergence weight
    (Eventually.of_forall fun d => (kernel_measurable p lam d).aestronglyMeasurable) ?_
    integrableOn_weight ?_
  · filter_upwards [eventually_ge_atTop 0] with d hd
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_of_nonneg (kernel_nonneg hp0 hp1 hl hd (le_of_lt ht))]
    exact kernel_le hp0 hp1 hl hd (le_of_lt ht)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := lt_trans one_pos ht
    have hz : Tendsto (fun d => exp (-d * t / lam)) atTop (𝓝 0) := by
      have : Tendsto (fun d => -d * t / lam) atTop atBot := by
        have h1 : Tendsto (fun d : ℝ => d * (t / lam)) atTop atTop :=
          tendsto_id.atTop_mul_const (by positivity)
        refine (tendsto_neg_atTop_atBot.comp h1).congr (fun d => ?_)
        simp only [Function.comp]; ring
      exact tendsto_exp_atBot.comp this
    have := ((tendsto_const_nhds (x := 1)).sub hz).div ((tendsto_const_nhds (x := 1)).sub
      (hz.const_mul p)) (by simp)
    simp only [sub_zero, mul_zero, div_one] at this
    have h2 := this.const_mul (weight t)
    rw [mul_one] at h2
    refine h2.congr (fun d => ?_)
    rw [kernel_eq, Pi.div_apply]

/-- **Thick-film limit** (spec `limits[0]`): as `d → ∞`,
`(ρ − ρ₀) / (ρ₀ · 3λ(1 − p)/(8d)) → 1`, i.e. `ρ ≈ ρ₀ (1 + 3λ(1 − p)/(8d))`. -/
theorem resistivity_thick {rho0 p lam : ℝ} (hr : 0 < rho0) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hl : 0 < lam) :
    Tendsto (fun d => (resistivity rho0 p lam d - rho0) / (rho0 * (3 * lam * (1 - p) / (8 * d))))
      atTop (𝓝 1) := by
  have hJ := fsIntegral_tendsto hp0 hp1 hl
  have hX : Tendsto (fun d => 3 * (1 - p) * lam / (2 * d) * fsIntegral p lam d) atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : ℝ => 3 * (1 - p) * lam / (2 * d)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
    simpa using h1.mul hJ
  have := (hJ.const_mul 4).div ((tendsto_const_nhds (x := 1)).sub hX) (by norm_num)
  rw [show 4 * (1 / 4 : ℝ) / (1 - 0) = 1 by norm_num] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hX.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with d hd hXd
  have h1p : 0 < 1 - p := by linarith
  have hden : 1 - 3 * (1 - p) * lam / (2 * d) * fsIntegral p lam d ≠ 0 := by linarith
  rw [Pi.div_apply]
  unfold resistivity
  set J := fsIntegral p lam d
  have hD2 : 2 * d - 3 * (1 - p) * lam * J ≠ 0 := by
    have : 3 * (1 - p) * lam / (2 * d) * J = 3 * (1 - p) * lam * J / (2 * d) := by ring
    rw [this, div_lt_one (by positivity)] at hXd
    linarith
  have key : 1 - 3 * (1 - p) * lam / (2 * d) * J = (2 * d - 3 * (1 - p) * lam * J) / (2 * d) := by
    field_simp
  rw [key]
  generalize hE : 2 * d - 3 * (1 - p) * lam * J = E at hD2 ⊢
  have hJ' : J = (2 * d - E) / (3 * (1 - p) * lam) := by
    field_simp; linarith
  rw [hJ']
  field_simp
  ring

open Dim in
/-- `λ/d` is dimensionless (both are lengths). -/
theorem dim_ratio : L / L = (1 : Dim) := by dim_eq

end Stoodfast.Materials.ThinFilm

#print axioms Stoodfast.Materials.ThinFilm.integral_weight
#print axioms Stoodfast.Materials.ThinFilm.integrable_kernel
#print axioms Stoodfast.Materials.ThinFilm.fsIntegral_le
#print axioms Stoodfast.Materials.ThinFilm.fsIntegral_tendsto
#print axioms Stoodfast.Materials.ThinFilm.resistivity_thick
#print axioms Stoodfast.Materials.ThinFilm.dim_ratio
