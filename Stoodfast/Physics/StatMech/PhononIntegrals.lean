/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.StatMech.Oscillator

/-!
# Physics layer · statistical mechanics · the phonon (Debye-type) integrals

Sums over a continuum of harmonic modes (Debye heat capacity, Bloch–Grüneisen resistivity)
produce integrals of the derivative of the Planck occupation,

  `∫₀^σ t^p eᵗ/(eᵗ − 1)² dt`,

whose integrand is `t^(p−2)` times the one-mode heat-capacity kernel `x² eˣ/(eˣ − 1)²` of
`Oscillator.lean`. This file proves the facts about them that the materials formulas use.

## Main results

No `sorry`, no new axioms.

* `kernel_eq`, `kernel_le`, `kernel_nonneg`, `intervalIntegrable_kernel`: the integrand
  `t^(q+2) eᵗ/(eᵗ−1)² = t^q · x²eˣ/(eˣ−1)²|_{x=t}` lies between `0` and `t^q` for `t ≥ 0`.
* `tendsto_integral_kernel_zero`: `∫₀^σ t^(q+2) eᵗ/(eᵗ−1)² dt ÷ (σ^(q+1)/(q+1)) → 1` as
  `σ → 0⁺` (the high-temperature, classical end).
* `hasSum_kernel`: `eᵗ/(eᵗ − 1)² = Σ_{n≥1} n e^{−nt}` for `t > 0`.
* `integral_kernel_Ioi`: for `p ≥ 2`, `∫₀^∞ t^p eᵗ/(eᵗ − 1)² dt = p! Σ_{n≥1} 1/n^p`
  (term-by-term integration, justified), so `integral_kernel_four`:
  `∫₀^∞ t⁴ eᵗ/(eᵗ − 1)² dt = 4π⁴/15` (with Mathlib's `ζ(4) = π⁴/90`) and
  `integral_kernel_five`: `∫₀^∞ t⁵ eᵗ/(eᵗ − 1)² dt = 120 ζ(5)` (Mathlib's `riemannZeta`).
* `integrableOn_kernel`, `tendsto_integral_kernel_atTop`: the integral converges, and
  `∫₀^σ → ∫₀^∞` as `σ → ∞` (the low-temperature end).

## Assumptions

Nothing beyond the definitions (pure analysis).

## References

The integrals appear in P. Debye, *Ann. Phys.* 39, 789 (1912) and E. Grüneisen,
*Ann. Phys.* 16, 530 (1933); the evaluation `∫₀^∞ t^p eᵗ/(eᵗ−1)² dt = p! ζ(p)` is standard
(e.g. Kittel, *Introduction to Solid State Physics*, 8th ed. (2005), ch. 5, for `p = 4`;
equation number to check).
-/

noncomputable section

namespace Stoodfast.Physics.StatMech.PhononIntegrals

open Real Filter Topology Set MeasureTheory Stoodfast.Physics.StatMech.Oscillator
open scoped Nat

/-- The Debye-type integrand `t^p eᵗ/(eᵗ − 1)²`. -/
def kernel (p : ℕ) (t : ℝ) : ℝ := t ^ p * exp t / (exp t - 1) ^ 2

/-- `t^(q+2) eᵗ/(eᵗ − 1)² = t^q · einsteinFn t`. -/
lemma kernel_eq (q : ℕ) (t : ℝ) : kernel (q + 2) t = t ^ q * einsteinFn t := by
  unfold kernel einsteinFn; ring

/-- The Einstein kernel `x² eˣ/(eˣ − 1)²` is non-negative. -/
lemma einsteinFn_nonneg (t : ℝ) : 0 ≤ einsteinFn t := by
  unfold einsteinFn; positivity

/-- The integrand `t^p eᵗ/(eᵗ − 1)²` is non-negative for `t ≥ 0`. -/
lemma kernel_nonneg (p : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ kernel p t := by
  unfold kernel; positivity

/-- `t^(q+2) eᵗ/(eᵗ − 1)² ≤ t^q` for `t ≥ 0`. -/
lemma kernel_le (q : ℕ) {t : ℝ} (ht : 0 ≤ t) : kernel (q + 2) t ≤ t ^ q := by
  rw [kernel_eq]
  have := einsteinFn_le_one t
  have h0 : 0 ≤ t ^ q := pow_nonneg ht q
  nlinarith [einsteinFn_nonneg t]

/-- The integrand `t^p eᵗ/(eᵗ − 1)²` is measurable. -/
lemma measurable_kernel (p : ℕ) : Measurable (kernel p) := by
  unfold kernel; fun_prop

/-- `|t^(q+2) eᵗ/(eᵗ − 1)²| ≤ |t|^q` for every real `t`. -/
lemma abs_kernel_le (q : ℕ) (t : ℝ) : |kernel (q + 2) t| ≤ |t| ^ q := by
  rw [kernel_eq, abs_mul, abs_pow, abs_of_nonneg (einsteinFn_nonneg t)]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) q) (einsteinFn_le_one t)

/-- `t^(q+2) eᵗ/(eᵗ − 1)²` is integrable on every bounded interval. -/
lemma intervalIntegrable_kernel (q : ℕ) (a b : ℝ) :
    IntervalIntegrable (kernel (q + 2)) volume a b := by
  have hg : IntervalIntegrable (fun t : ℝ => |t| ^ q) volume a b :=
    (continuous_abs.pow q).intervalIntegrable a b
  refine hg.mono_fun' (measurable_kernel _).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by
    change ‖kernel (q + 2) t‖ ≤ |t| ^ q
    rw [Real.norm_eq_abs]; exact abs_kernel_le q t

/-! ## The classical end: `σ → 0⁺` -/

/-- `∫₀^σ t^(q+2) eᵗ/(eᵗ−1)² dt ÷ (σ^(q+1)/(q+1)) → 1` as `σ → 0⁺`. -/
theorem tendsto_integral_kernel_zero (q : ℕ) :
    Tendsto (fun σ => (∫ t in (0 : ℝ)..σ, kernel (q + 2) t) / (σ ^ (q + 1) / (q + 1)))
      (𝓝[>] 0) (𝓝 1) := by
  have hpow : ∀ σ : ℝ, ∫ t in (0 : ℝ)..σ, t ^ q = σ ^ (q + 1) / (q + 1) := fun σ => by
    rw [integral_pow]; simp
  rw [tendsto_order]
  constructor
  · intro a ha
    -- lower bound from `einsteinFn → 1`
    have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (1 + a) / 2 < einsteinFn t :=
      tendsto_einsteinFn_zero.eventually (lt_mem_nhds (by linarith))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδt⟩ := hev
    have hσ : ∀ᶠ σ in 𝓝[>] (0 : ℝ), σ ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
    filter_upwards [hσ] with σ hσ
    have hσ0 : 0 < σ := hσ.1
    have hD : 0 < σ ^ (q + 1) / (q + 1) := by positivity
    rw [lt_div_iff₀ hD]
    have hmono : ∫ t in (0 : ℝ)..σ, (1 + a) / 2 * t ^ q ≤ ∫ t in (0 : ℝ)..σ, kernel (q + 2) t := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hσ0.le
        ((continuous_const.mul (continuous_pow q)).intervalIntegrable _ _)
        (intervalIntegrable_kernel q 0 σ) fun t ht => ?_
      rw [kernel_eq]
      have h1 := hδt (y := t)
        (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2, hσ.2]) ht.1.ne'
      have h2 : 0 ≤ t ^ q := pow_nonneg ht.1.le q
      nlinarith
    rw [intervalIntegral.integral_const_mul, hpow] at hmono
    nlinarith
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ0 : (0 : ℝ) < σ := hσ
    have hD : 0 < σ ^ (q + 1) / (q + 1) := by positivity
    rw [div_lt_iff₀ hD]
    have hle : ∫ t in (0 : ℝ)..σ, kernel (q + 2) t ≤ ∫ t in (0 : ℝ)..σ, t ^ q :=
      intervalIntegral.integral_mono_on hσ0.le (intervalIntegrable_kernel q 0 σ)
        ((continuous_pow q).intervalIntegrable _ _) fun t ht => kernel_le q ht.1
    rw [hpow] at hle
    nlinarith

/-! ## Series expansion and the complete integral -/

/-- `t^p eᵗ/(eᵗ − 1)² = Σ_n t^p · n e^{−nt}` for `t > 0`. -/
theorem hasSum_kernel (p : ℕ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => t ^ p * ((n : ℝ) * exp (-(n * t)))) (kernel p t) := by
  have hr : ‖exp (-t)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact exp_lt_one_iff.2 (by linarith)
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left (t ^ p)
  convert h using 1
  · funext n; rw [← exp_nat_mul]; ring_nf
  · have he : 1 < exp t := one_lt_exp_iff.2 ht
    have hne : exp t - 1 ≠ 0 := by linarith
    rw [kernel, exp_neg]
    have : (1 : ℝ) - (exp t)⁻¹ ≠ 0 := by
      rw [sub_ne_zero]; intro h1
      have : exp t = 1 := by rw [← inv_inv (exp t), ← h1, inv_one]
      linarith
    field_simp

/-- `∫₀^∞ t^n e^{−t} dt` converges. -/
lemma integrableOn_pow_mul_exp_neg (n : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ n * exp (-t)) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity)
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp only
  rw [add_sub_cancel_right, rpow_natCast, mul_comm]

/-- One term: `∫₀^∞ t^p · n e^{−nt} dt = p!/n^p` (zero for `n = 0`). -/
lemma integral_term (p : ℕ) (hp : 1 ≤ p) (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ p * ((n : ℝ) * exp (-(n * t))) = p ! * (1 / (n : ℝ) ^ p) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [zero_pow (by omega : p ≠ 0)]
  have hn : (0 : ℝ) < n := by exact_mod_cast h
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (p : ℝ) + 1) (r := n) (by positivity) hn
  have h2 : ∫ t in Ioi (0 : ℝ), t ^ p * ((n : ℝ) * exp (-(n * t))) =
      n * ∫ t in Ioi (0 : ℝ), t ^ ((p : ℝ) + 1 - 1) * exp (-(n * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [add_sub_cancel_right, rpow_natCast]; ring
  rw [h2, h1]
  have h3 : ((p : ℝ) + 1) = ((p + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [Real.Gamma_nat_eq_factorial, h3, rpow_natCast]
  have hn0 : (n : ℝ) ≠ 0 := hn.ne'
  rw [one_div_pow, pow_succ]
  field_simp

/-- Each term `t^p · n e^{−nt}` is integrable on `(0, ∞)`. -/
lemma integrable_term (p : ℕ) (n : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ p * ((n : ℝ) * exp (-(n * t)))) (Ioi 0) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  have hn : (0 : ℝ) < n := by exact_mod_cast h
  have h1 := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (p : ℝ)) (p := 1) (b := n)
    (by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]) one_pos hn).const_mul (n : ℝ)
  refine IntegrableOn.congr_fun h1 (fun t ht => ?_) measurableSet_Ioi
  rw [rpow_natCast, rpow_one]; ring_nf

/-- **The complete integral**: `∫₀^∞ t^p eᵗ/(eᵗ − 1)² dt = p! Σ_{n} 1/n^p` for `p ≥ 2`
(the `n = 0` term is `0` in Lean's convention `1/0 = 0`). -/
theorem integral_kernel_Ioi (p : ℕ) (hp : 2 ≤ p) :
    ∫ t in Ioi (0 : ℝ), kernel p t = p ! * ∑' n : ℕ, 1 / (n : ℝ) ^ p := by
  have heq : ∫ t in Ioi (0 : ℝ), kernel p t =
      ∫ t in Ioi (0 : ℝ), ∑' n : ℕ, t ^ p * ((n : ℝ) * exp (-(n * t))) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => (hasSum_kernel p ht).tsum_eq.symm
  rw [heq, ← integral_tsum_of_summable_integral_norm]
  · simp only [integral_term p (by omega)]
    rw [tsum_mul_left]
  · exact fun n => integrable_term p n
  · have hs : Summable fun n : ℕ => (p ! : ℝ) * (1 / (n : ℝ) ^ p) :=
      (Real.summable_one_div_nat_pow.2 (by omega)).mul_left _
    refine hs.congr fun n => ?_
    rw [← integral_term p (by omega) n]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg]
    have : (0 : ℝ) < t := ht
    positivity

/-- `∫₀^∞ t⁴ eᵗ/(eᵗ − 1)² dt = 4π⁴/15`. -/
theorem integral_kernel_four : ∫ t in Ioi (0 : ℝ), kernel 4 t = 4 * π ^ 4 / 15 := by
  rw [integral_kernel_Ioi 4 (by norm_num), hasSum_zeta_four.tsum_eq]
  norm_num [Nat.factorial]
  ring

/-- `Σ 1/n⁵` is the real value of Mathlib's Riemann zeta function at 5. -/
theorem tsum_five_eq_zeta : ∑' n : ℕ, 1 / (n : ℝ) ^ 5 = (riemannZeta 5).re := by
  rw [show (5 : ℂ) = ((5 : ℕ) : ℂ) by norm_num, zeta_nat_eq_tsum_of_gt_one (by norm_num)]
  have : (fun n : ℕ => 1 / (n : ℂ) ^ 5) = fun n : ℕ => (((1 / (n : ℝ) ^ 5 : ℝ)) : ℂ) := by
    funext n; push_cast; ring
  rw [this, ← Complex.ofReal_tsum, Complex.ofReal_re]

/-- `∫₀^∞ t⁵ eᵗ/(eᵗ − 1)² dt = 120 ζ(5)`. -/
theorem integral_kernel_five : ∫ t in Ioi (0 : ℝ), kernel 5 t = 120 * (riemannZeta 5).re := by
  rw [integral_kernel_Ioi 5 (by norm_num), tsum_five_eq_zeta]
  norm_num [Nat.factorial]

/-! ## Convergence and the low-temperature end -/

/-- Exponential tail bound: `einsteinFn t ≤ (3 + 4t²) e^{−t}` for `t > 0`. -/
lemma einsteinFn_le_exp {t : ℝ} (ht : 0 < t) : einsteinFn t ≤ (3 + 4 * t ^ 2) * exp (-t) := by
  rcases le_or_gt t 1 with h1 | h1
  · have he : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
    have hm : exp (-1) ≤ exp (-t) := exp_le_exp.2 (by linarith)
    have : 1 ≤ 3 * exp (-1) := by
      rw [exp_neg]; rw [le_mul_inv_iff₀ (exp_pos 1)]; linarith
    have := einsteinFn_le_one t
    nlinarith [exp_pos (-t), sq_nonneg t]
  · have het : 2 ≤ exp t := by linarith [add_one_le_exp t]
    have hpos : 0 < exp t - 1 := by linarith
    rw [einsteinFn, div_le_iff₀ (by positivity), exp_neg]
    have hE := exp_pos t
    have key : t ^ 2 * exp t ≤ 4 * t ^ 2 * (exp t)⁻¹ * (exp t - 1) ^ 2 := by
      rw [show 4 * t ^ 2 * (exp t)⁻¹ * (exp t - 1) ^ 2 = t ^ 2 * (4 * (exp t - 1) ^ 2 / exp t) by
        field_simp]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
      rw [le_div_iff₀ hE]; nlinarith
    nlinarith [mul_pos (exp_pos t) (inv_pos.2 (exp_pos t)), sq_nonneg (exp t - 1),
      mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (inv_pos.2 hE).le) (sq_nonneg (exp t - 1))]

/-- `∫₀^∞ t^(q+2) eᵗ/(eᵗ−1)² dt` converges. -/
theorem integrableOn_kernel (q : ℕ) : IntegrableOn (kernel (q + 2)) (Ioi 0) := by
  have hg : IntegrableOn (fun t : ℝ => 3 * (t ^ q * exp (-t)) + 4 * (t ^ (q + 2) * exp (-t)))
      (Ioi 0) :=
    ((integrableOn_pow_mul_exp_neg q).const_mul 3).add
      ((integrableOn_pow_mul_exp_neg (q + 2)).const_mul 4)
  refine hg.mono' (measurable_kernel _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0 : ℝ) < t := ht
  rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg _ ht0.le), kernel_eq]
  have := einsteinFn_le_exp ht0
  have h0 : 0 ≤ t ^ q := pow_nonneg ht0.le q
  calc t ^ q * einsteinFn t ≤ t ^ q * ((3 + 4 * t ^ 2) * exp (-t)) :=
        mul_le_mul_of_nonneg_left this h0
    _ = 3 * (t ^ q * exp (-t)) + 4 * (t ^ (q + 2) * exp (-t)) := by ring

/-- `∫₀^σ → ∫₀^∞` as `σ → ∞`. -/
theorem tendsto_integral_kernel_atTop (q : ℕ) :
    Tendsto (fun σ => ∫ t in (0 : ℝ)..σ, kernel (q + 2) t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), kernel (q + 2) t)) :=
  intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_kernel q) tendsto_id

end Stoodfast.Physics.StatMech.PhononIntegrals

end

#print axioms Stoodfast.Physics.StatMech.PhononIntegrals.tendsto_integral_kernel_zero
#print axioms Stoodfast.Physics.StatMech.PhononIntegrals.integral_kernel_Ioi
#print axioms Stoodfast.Physics.StatMech.PhononIntegrals.integral_kernel_four
#print axioms Stoodfast.Physics.StatMech.PhononIntegrals.integral_kernel_five
#print axioms Stoodfast.Physics.StatMech.PhononIntegrals.tendsto_integral_kernel_atTop
