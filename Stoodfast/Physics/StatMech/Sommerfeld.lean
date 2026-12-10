/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.StatMech.FermiDiracLimits
import Mathlib.NumberTheory.ZetaValues

/-!
# Physics layer · statistical mechanics · the Sommerfeld term of the Fermi–Dirac integrals

This file continues `FermiDirac.lean` and `FermiDiracLimits.lean`, with the unnormalised
convention `F_j(η) = ∫₀^∞ x^j / (1 + exp(x − η)) dx` (J. McDougall and E. C. Stoner,
*Phil. Trans. R. Soc. A* 237, 67 (1938)). It proves the second-order (`π²/6`) Sommerfeld term
for the integer orders `j = 0, …, 4` *exactly*, with an exponentially small remainder, and the
degenerate ("metal") limits of the transport combinations built from them
(A. Sommerfeld, *Z. Phys.* 47, 1 (1928); N. W. Ashcroft and N. D. Mermin, *Solid State
Physics* (1976), Appendix C, Eq. (C.8) — equation number to check).

## Method

Expanding `1/(eˣ + 1) = Σ_{n≥0} (−1)^n e^{−(n+1)x}` and integrating termwise
gives `F_j(0) = Γ(j+1) η(j+1)` with the Dirichlet eta function `η(s) = (1 − 2^{1−s}) ζ(s)`;
Mathlib's `ζ(2) = π²/6` and `ζ(4) = π⁴/90` then give `F_1(0) = π²/12` and
`F_3(0) = 7π⁴/120`. The derivative rule `F_j' = j F_{j−1}` and the closed form
`F_0(η) = log(1 + e^η)` turn these into the exact reflection formulas
`F_j(η) + (−1)^{j+1} F_j(−η) = polynomial(η)`; the remainder `F_j(−η)` lies in
`(0, Γ(j+1) e^{−η}]`.

## Main results

Nothing is assumed beyond the definition of `F_j`.

* `fermi_at_zero_eq_tsum`: `F_j(0) = Γ(j+1) Σ (−1)^n/(n+1)^{j+1}` for real `j > 0`.
* `fermi_one_zero`, `fermi_three_zero`: `F_1(0) = π²/12`, `F_3(0) = 7π⁴/120`.
* Reflection formulas (all real `η`):
  * `fermi_zero_sub_neg`: `F_0(η) − F_0(−η) = η`;
  * `fermi_one_add_neg`: `F_1(η) + F_1(−η) = η²/2 + π²/6`;
  * `fermi_two_sub_neg`: `F_2(η) − F_2(−η) = η³/3 + π²η/3`;
  * `fermi_three_add_neg`: `F_3(η) + F_3(−η) = η⁴/4 + π²η²/2 + 7π⁴/60`;
  * `fermi_four_sub_neg`: `F_4(η) − F_4(−η) = η⁵/5 + 2π²η³/3 + 7π⁴η/15`.
* The Sommerfeld forms `fermi_zero_sommerfeld` … `fermi_four_sommerfeld`, the remainder
  bound `fermi_neg_pos_le`, explicit error bounds `abs_fermi_one_sub_sommerfeld_le`,
  `abs_fermi_two_sub_sommerfeld_le`, and `tendsto_pow_mul_fermi_neg` (`η^k F_j(−η) → 0`).
* Metal limits, all to the Sommerfeld value `π²/3` as `η → +∞`:
  `lorenz_acoustic_tendsto_atTop` (`(3F_0F_2 − 4F_1²)/F_0²`),
  `lorenz_r1_tendsto_atTop` (`(8F_1F_3 − 9F_2²)/(4F_1²)`),
  `lorenz_r2_tendsto_atTop` (`(15F_2F_4 − 16F_3²)/(9F_2²)`), and the Mott form of the
  Seebeck combination `seebeck_acoustic_mul_tendsto_atTop` (`η (2F_1/F_0 − η) → π²/3`).

## Not proved

The Sommerfeld term for non-integer orders: the reflection
trick works only for integer `j` (the second-order term for real `−1 < j ≤ 2`, as a limit, is
in `SommerfeldExpansion.lean`). No statement that a real metal obeys the parabolic-band
model.
-/

noncomputable section
namespace Stoodfast.Physics.FermiDirac
open Real MeasureTheory Set Filter Topology

/-- Geometric expansion at `η = 0`: `1/(eˣ + 1) = Σ_{n≥0} (−1)^n e^{−(n+1)x}` for `x > 0`. -/
lemma occ_zero_hasSum (x : ℝ) (hx : 0 < x) :
    HasSum (fun n : ℕ => (-1:ℝ) ^ n * exp (-(((n:ℝ) + 1) * x))) (occ 0 x) := by
  have hr : |(-exp (-x))| < 1 := by
    rw [abs_neg, abs_of_pos (exp_pos _)]; exact exp_lt_one_iff.mpr (by linarith)
  have h := (hasSum_geometric_of_abs_lt_one hr).mul_left (exp (-x))
  convert h using 1
  · funext n
    rw [neg_pow (exp (-x)), ← Real.exp_nat_mul,
      show -(((n:ℝ) + 1) * x) = -x + n * -x by ring, exp_add]
    ring
  · rw [occ_eq]
    simp only [zero_sub, sub_neg_eq_add]
    rw [div_eq_mul_inv]

/-- **Series form of `F_j(0)`.** For `j > 0`,
`F_j(0) = Γ(j+1) · Σ_{n≥0} (−1)^n (1/(n+1))^{j+1}` (termwise integration of
`1/(eˣ+1) = Σ (−1)^n e^{−(n+1)x}`). -/
theorem fermi_at_zero_eq_tsum (j : ℝ) (hj : 0 < j) :
    fermi j 0 = Real.Gamma (j + 1) *
      ∑' n : ℕ, (-1:ℝ) ^ n * (1 / ((n:ℝ) + 1)) ^ (j + 1) := by
  set μ : Measure ℝ := volume.restrict (Ioi (0:ℝ)) with hμ
  set F : ℕ → ℝ → ℝ := fun n x => x ^ j * ((-1:ℝ) ^ n * exp (-(((n:ℝ) + 1) * x))) with hF
  have hkey : ∀ n : ℕ, ∫ x in Ioi (0:ℝ), x ^ j * exp (-(((n:ℝ) + 1) * x)) =
      (1 / ((n:ℝ) + 1)) ^ (j + 1) * Real.Gamma (j + 1) := by
    intro n
    have := integral_rpow_mul_exp_neg_mul_Ioi (a := j + 1) (r := (n:ℝ) + 1) (by linarith)
      (by positivity)
    simpa only [add_sub_cancel_right] using this
  have hint0 : ∀ n : ℕ, Integrable (fun x => x ^ j * exp (-(((n:ℝ) + 1) * x))) μ := by
    intro n
    refine Integrable.of_integral_ne_zero ?_
    rw [hμ, hkey n]
    have : 0 < Real.Gamma (j + 1) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  have hFint : ∀ n, Integrable (F n) μ := fun n => by
    refine ((hint0 n).const_mul ((-1:ℝ) ^ n)).congr (Eventually.of_forall fun x => ?_)
    simp only [hF]; ring
  have hnorm : ∀ n : ℕ, ∫ x, ‖F n x‖ ∂μ = (1 / ((n:ℝ) + 1)) ^ (j + 1) * Real.Gamma (j + 1) := by
    intro n
    rw [← hkey n, hμ]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [hF, norm_mul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (exp_pos _), abs_of_pos (rpow_pos_of_pos hx j)]
  have hsum : Summable fun n => ∫ x, ‖F n x‖ ∂μ := by
    have h1 := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < j + 1))
    refine (h1.mul_right (Real.Gamma (j + 1))).congr (fun n => ?_)
    rw [hnorm n, div_rpow zero_le_one (by positivity), one_rpow]
    push_cast; ring
  have h := integral_tsum_of_summable_integral_norm hFint hsum
  have hpt : ∫ x, (∑' n, F n x) ∂μ = fermi j 0 := by
    unfold fermi
    rw [hμ]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [hF]
    rw [tsum_mul_left, (occ_zero_hasSum x hx).tsum_eq]
  have hterm : ∀ n : ℕ, ∫ x, F n x ∂μ =
      Real.Gamma (j + 1) * ((-1:ℝ) ^ n * (1 / ((n:ℝ) + 1)) ^ (j + 1)) := by
    intro n
    have : ∫ x, F n x ∂μ = (-1:ℝ) ^ n * ∫ x in Ioi (0:ℝ), x ^ j * exp (-(((n:ℝ) + 1) * x)) := by
      rw [← integral_const_mul, hμ]
      refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
      simp only [hF]; ring
    rw [this, hkey n]; ring
  rw [← hpt, ← h]
  simp_rw [hterm]
  rw [tsum_mul_left]

/-- Alternating `p`-series from the plain one:
`Σ (−1)^n/(n+1)^p = (1 − 2/2^p) Σ 1/(n+1)^p`. -/
lemma hasSum_alternating_of_hasSum (p : ℕ) (S : ℝ)
    (h : HasSum (fun n : ℕ => 1 / ((n:ℝ) + 1) ^ p) S) :
    HasSum (fun n : ℕ => (-1:ℝ) ^ n * (1 / ((n:ℝ) + 1) ^ p)) (S * (1 - 2 / 2 ^ p)) := by
  have h2 : (2:ℝ) ^ p ≠ 0 := pow_ne_zero _ two_ne_zero
  have hO : HasSum (fun k : ℕ => 1 / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ p) (S / 2 ^ p) := by
    have := h.div_const (2 ^ p)
    refine this.congr_fun (fun k => ?_)
    have hk : (((2 * k + 1 : ℕ) : ℝ) + 1) = 2 * ((k:ℝ) + 1) := by push_cast; ring
    rw [hk, mul_pow]
    have : ((k:ℝ) + 1) ^ p ≠ 0 := pow_ne_zero _ (by positivity)
    field_simp
  have hEs : Summable (fun k : ℕ => 1 / (((2 * k : ℕ) : ℝ) + 1) ^ p) :=
    h.summable.comp_injective (mul_right_injective₀ two_ne_zero)
  have hE : HasSum (fun k : ℕ => 1 / (((2 * k : ℕ) : ℝ) + 1) ^ p) (S - S / 2 ^ p) := by
    have he := (HasSum.even_add_odd (f := fun n : ℕ => 1 / ((n:ℝ) + 1) ^ p)
      hEs.hasSum hO).unique h
    convert hEs.hasSum using 1; linarith
  have he' : HasSum (fun k : ℕ => (-1:ℝ) ^ (2 * k) * (1 / (((2 * k : ℕ) : ℝ) + 1) ^ p))
      (S - S / 2 ^ p) := by
    refine hE.congr_fun (fun k => ?_)
    rw [pow_mul]; norm_num
  have ho' : HasSum (fun k : ℕ => (-1:ℝ) ^ (2 * k + 1) * (1 / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ p))
      (-(S / 2 ^ p)) := by
    refine hO.neg.congr_fun (fun k => ?_)
    rw [pow_succ, pow_mul]; norm_num
  have := HasSum.even_add_odd (f := fun n : ℕ => (-1:ℝ) ^ n * (1 / ((n:ℝ) + 1) ^ p)) he' ho'
  convert this using 1; field_simp; ring

/-- `Σ_{n≥0} 1/(n+1)² = π²/6`. -/
lemma hasSum_zeta_two_succ : HasSum (fun n : ℕ => 1 / ((n:ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  have := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simpa using this

/-- `Σ_{n≥0} 1/(n+1)⁴ = π⁴/90`. -/
lemma hasSum_zeta_four_succ : HasSum (fun n : ℕ => 1 / ((n:ℝ) + 1) ^ 4) (π ^ 4 / 90) := by
  have := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
  simpa using this

/-- **`F_1(0) = π²/12`**: `∫₀^∞ x/(eˣ+1) dx = η(2) Γ(2) = π²/12`. -/
theorem fermi_one_zero : fermi 1 0 = π ^ 2 / 12 := by
  rw [fermi_at_zero_eq_tsum 1 one_pos, gamma_one_add_one, one_mul]
  have h := hasSum_alternating_of_hasSum 2 _ hasSum_zeta_two_succ
  have e : (fun n : ℕ => (-1:ℝ) ^ n * (1 / ((n:ℝ) + 1)) ^ ((1:ℝ) + 1)) =
      fun n : ℕ => (-1:ℝ) ^ n * (1 / ((n:ℝ) + 1) ^ 2) := by
    funext n; rw [one_add_one_eq_two, rpow_two, one_div_pow]
  rw [e, h.tsum_eq]; ring

/-- **`F_3(0) = 7π⁴/120`**: `∫₀^∞ x³/(eˣ+1) dx = η(4) Γ(4) = 7π⁴/120`. -/
theorem fermi_three_zero : fermi 3 0 = 7 * π ^ 4 / 120 := by
  rw [fermi_at_zero_eq_tsum 3 (by norm_num), gamma_three_add_one]
  have h := hasSum_alternating_of_hasSum 4 _ hasSum_zeta_four_succ
  have e : (fun n : ℕ => (-1:ℝ) ^ n * (1 / ((n:ℝ) + 1)) ^ ((3:ℝ) + 1)) =
      fun n : ℕ => (-1:ℝ) ^ n * (1 / ((n:ℝ) + 1) ^ 4) := by
    funext n; rw [show (3:ℝ) + 1 = ((4:ℕ):ℝ) by norm_num, rpow_natCast, one_div_pow]
  rw [e, h.tsum_eq]; ring


/-! ## Reflection formulas -/

/-- Two functions with the same derivative everywhere that agree at `0` agree everywhere. -/
lemma eq_of_hasDerivAt_of_zero {f g f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hg : ∀ x, HasDerivAt g (f' x) x) (h0 : f 0 = g 0) (x : ℝ) : f x = g x := by
  have hd : ∀ y, HasDerivAt (fun y => f y - g y) 0 y := fun y => by
    have h := (hf y).sub (hg y)
    rw [sub_self] at h
    exact h
  have := is_const_of_deriv_eq_zero (f := fun y => f y - g y)
    (fun y => (hd y).differentiableAt) (fun y => (hd y).deriv) x 0
  simp only [h0, sub_self] at this
  linarith

/-- `F_0(η) − F_0(−η) = η`, from `F_0(η) = log(1 + e^η)`. -/
theorem fermi_zero_sub_neg (η : ℝ) : fermi 0 η - fermi 0 (-η) = η := by
  rw [fermi_zero, fermi_zero,
    show 1 + exp η = exp η * (1 + exp (-η)) by rw [mul_add, ← exp_add]; simp; ring,
    log_mul (exp_pos _).ne' (by positivity), log_exp]
  ring

/-- `d/dη F_j(−η) = −j F_{j−1}(−η)` for `j > 0`. -/
lemma hasDerivAt_fermi_neg (j η : ℝ) (hj : 0 < j) :
    HasDerivAt (fun s => fermi j (-s)) (-(j * fermi (j - 1) (-η))) η := by
  have := (fermi_hasDerivAt j (-η) hj).comp η (hasDerivAt_neg η)
  simpa [Function.comp_def] using this

/-- **Reflection formula, order 1.** `F_1(η) + F_1(−η) = η²/2 + π²/6` for every real `η`. -/
theorem fermi_one_add_neg (η : ℝ) : fermi 1 η + fermi 1 (-η) = η ^ 2 / 2 + π ^ 2 / 6 := by
  refine eq_of_hasDerivAt_of_zero (f := fun s => fermi 1 s + fermi 1 (-s))
    (g := fun s => s ^ 2 / 2 + π ^ 2 / 6) (f' := fun s => s) (fun s => ?_) (fun s => ?_) ?_ η
  · have h := (fermi_hasDerivAt 1 s one_pos).add (hasDerivAt_fermi_neg 1 s one_pos)
    convert h using 1
    norm_num
    linarith [fermi_zero_sub_neg s]
  · have := ((hasDerivAt_pow 2 s).div_const 2).add_const (π ^ 2 / 6)
    convert this using 1; push_cast; ring
  · simp only [neg_zero, fermi_one_zero]; ring

/-- **Reflection formula, order 2.** `F_2(η) − F_2(−η) = η³/3 + π²η/3`. -/
theorem fermi_two_sub_neg (η : ℝ) : fermi 2 η - fermi 2 (-η) = η ^ 3 / 3 + π ^ 2 * η / 3 := by
  refine eq_of_hasDerivAt_of_zero (f := fun s => fermi 2 s - fermi 2 (-s))
    (g := fun s => s ^ 3 / 3 + π ^ 2 * s / 3) (f' := fun s => s ^ 2 + π ^ 2 / 3)
    (fun s => ?_) (fun s => ?_) ?_ η
  · have h := (fermi_hasDerivAt 2 s two_pos).sub (hasDerivAt_fermi_neg 2 s two_pos)
    convert h using 1
    have := fermi_one_add_neg s
    norm_num
    linarith
  · have := ((hasDerivAt_pow 3 s).div_const 3).add
      (((hasDerivAt_id' s).const_mul (π ^ 2)).div_const 3)
    convert this using 1
    norm_num
  · simp

/-- **Reflection formula, order 3.** `F_3(η) + F_3(−η) = η⁴/4 + π²η²/2 + 7π⁴/60`. -/
theorem fermi_three_add_neg (η : ℝ) :
    fermi 3 η + fermi 3 (-η) = η ^ 4 / 4 + π ^ 2 * η ^ 2 / 2 + 7 * π ^ 4 / 60 := by
  refine eq_of_hasDerivAt_of_zero (f := fun s => fermi 3 s + fermi 3 (-s))
    (g := fun s => s ^ 4 / 4 + π ^ 2 * s ^ 2 / 2 + 7 * π ^ 4 / 60)
    (f' := fun s => s ^ 3 + π ^ 2 * s) (fun s => ?_) (fun s => ?_) ?_ η
  · have h := (fermi_hasDerivAt 3 s (by norm_num)).add (hasDerivAt_fermi_neg 3 s (by norm_num))
    convert h using 1
    have := fermi_two_sub_neg s
    norm_num
    linarith
  · have := (((hasDerivAt_pow 4 s).div_const 4).add
      (((hasDerivAt_pow 2 s).const_mul (π ^ 2)).div_const 2)).add_const (7 * π ^ 4 / 60)
    convert this using 1; push_cast; ring
  · simp only [neg_zero, fermi_three_zero]; ring

/-- **Reflection formula, order 4.** `F_4(η) − F_4(−η) = η⁵/5 + 2π²η³/3 + 7π⁴η/15`. -/
theorem fermi_four_sub_neg (η : ℝ) :
    fermi 4 η - fermi 4 (-η) = η ^ 5 / 5 + 2 * π ^ 2 * η ^ 3 / 3 + 7 * π ^ 4 * η / 15 := by
  refine eq_of_hasDerivAt_of_zero (f := fun s => fermi 4 s - fermi 4 (-s))
    (g := fun s => s ^ 5 / 5 + 2 * π ^ 2 * s ^ 3 / 3 + 7 * π ^ 4 * s / 15)
    (f' := fun s => s ^ 4 + 2 * π ^ 2 * s ^ 2 + 7 * π ^ 4 / 15) (fun s => ?_) (fun s => ?_) ?_ η
  · have h := (fermi_hasDerivAt 4 s (by norm_num)).sub (hasDerivAt_fermi_neg 4 s (by norm_num))
    convert h using 1
    have := fermi_three_add_neg s
    norm_num
    linarith
  · have := (((hasDerivAt_pow 5 s).div_const 5).add
      (((hasDerivAt_pow 3 s).const_mul (2 * π ^ 2)).div_const 3)).add
      (((hasDerivAt_id' s).const_mul (7 * π ^ 4)).div_const 15)
    convert this using 1
    norm_num; ring
  · simp


/-! ## Sommerfeld forms with exponentially small remainders -/

/-- The remainder `F_j(−η)` is positive and at most `Γ(j+1) e^{−η}`. -/
theorem fermi_neg_pos_le (j η : ℝ) (hj : -1 < j) :
    0 < fermi j (-η) ∧ fermi j (-η) ≤ Real.Gamma (j + 1) * exp (-η) :=
  ⟨fermi_pos j _ hj, fermi_le_gamma_mul_exp j _ hj⟩

/-- **Sommerfeld form, order 0** (exact): `F_0(η) = η + F_0(−η)`, remainder `≤ e^{−η}`. -/
theorem fermi_zero_sommerfeld (η : ℝ) : fermi 0 η = η + fermi 0 (-η) := by
  linarith [fermi_zero_sub_neg η]

/-- **Sommerfeld form, order 1** (exact): `F_1(η) = η²/2 + π²/6 − F_1(−η)`. -/
theorem fermi_one_sommerfeld (η : ℝ) : fermi 1 η = η ^ 2 / 2 + π ^ 2 / 6 - fermi 1 (-η) := by
  linarith [fermi_one_add_neg η]

/-- **Sommerfeld form, order 2** (exact): `F_2(η) = η³/3 + π²η/3 + F_2(−η)`. -/
theorem fermi_two_sommerfeld (η : ℝ) :
    fermi 2 η = η ^ 3 / 3 + π ^ 2 * η / 3 + fermi 2 (-η) := by
  linarith [fermi_two_sub_neg η]

/-- **Sommerfeld form, order 3** (exact): `F_3(η) = η⁴/4 + π²η²/2 + 7π⁴/60 − F_3(−η)`. -/
theorem fermi_three_sommerfeld (η : ℝ) :
    fermi 3 η = η ^ 4 / 4 + π ^ 2 * η ^ 2 / 2 + 7 * π ^ 4 / 60 - fermi 3 (-η) := by
  linarith [fermi_three_add_neg η]

/-- **Sommerfeld form, order 4** (exact): `F_4(η) = η⁵/5 + 2π²η³/3 + 7π⁴η/15 + F_4(−η)`. -/
theorem fermi_four_sommerfeld (η : ℝ) :
    fermi 4 η = η ^ 5 / 5 + 2 * π ^ 2 * η ^ 3 / 3 + 7 * π ^ 4 * η / 15 + fermi 4 (-η) := by
  linarith [fermi_four_sub_neg η]

/-- **Sommerfeld expansion of `F_1` with its error bound**:
`|F_1(η) − (η²/2 + π²/6)| ≤ e^{−η}` for every real `η`. -/
theorem abs_fermi_one_sub_sommerfeld_le (η : ℝ) :
    |fermi 1 η - (η ^ 2 / 2 + π ^ 2 / 6)| ≤ exp (-η) := by
  have h := fermi_neg_pos_le 1 η (by norm_num)
  rw [gamma_one_add_one, one_mul] at h
  rw [fermi_one_sommerfeld, show η ^ 2 / 2 + π ^ 2 / 6 - fermi 1 (-η) - (η ^ 2 / 2 + π ^ 2 / 6)
    = -fermi 1 (-η) by ring, abs_neg, abs_of_pos h.1]
  exact h.2

/-- **Sommerfeld expansion of `F_2` with its error bound**:
`|F_2(η) − (η³/3 + π²η/3)| ≤ 2 e^{−η}`. -/
theorem abs_fermi_two_sub_sommerfeld_le (η : ℝ) :
    |fermi 2 η - (η ^ 3 / 3 + π ^ 2 * η / 3)| ≤ 2 * exp (-η) := by
  have h := fermi_neg_pos_le 2 η (by norm_num)
  rw [gamma_two_add_one] at h
  rw [fermi_two_sommerfeld, add_sub_cancel_left, abs_of_pos h.1]
  exact h.2

/-- Polynomial weight times remainder vanishes: `η^k F_j(−η) → 0` as `η → +∞`. -/
theorem tendsto_pow_mul_fermi_neg (j : ℝ) (hj : -1 < j) (k : ℕ) :
    Tendsto (fun η : ℝ => η ^ k * fermi j (-η)) atTop (𝓝 0) := by
  have hup : Tendsto (fun η : ℝ => Real.Gamma (j + 1) * (η ^ k * exp (-η))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul (Real.Gamma (j + 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with η hη
    exact mul_nonneg (pow_nonneg hη k) (fermi_pos j _ hj).le
  · filter_upwards [eventually_ge_atTop 0] with η hη
    have h := fermi_le_gamma_mul_exp j (-η) hj
    have hp := pow_nonneg hη k
    have := mul_le_mul_of_nonneg_left h hp
    linarith

/-! ## Degenerate (metal) limits of the Lorenz-number combinations -/

private lemma tendsto_comp4 {Q : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hQ : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Q p.1 p.2.1 p.2.2.1 p.2.2.2)
    {a b c d : ℝ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun η => Q (a η) (b η) (c η) (d η)) atTop (𝓝 (Q 0 0 0 0)) :=
  (hQ.tendsto ((0:ℝ), (0:ℝ), (0:ℝ), (0:ℝ))).comp
    (ha.prodMk_nhds (hb.prodMk_nhds (hc.prodMk_nhds hd)))

private lemma rem (j : ℝ) (hj : -1 < j) :
    Tendsto (fun η : ℝ => η ^ 8 * fermi j (-η)) atTop (𝓝 0) :=
  tendsto_pow_mul_fermi_neg j hj 8

/-- Acoustic numerator `(3F_0F_2 − 4F_1²)/η²` in `t = 1/η`, `e_j = η⁸ F_j(−η)`. -/
private def qAc (t e0 e1 e2 : ℝ) : ℝ :=
  3*e0*e2*t^18 + e0*π^2*t^9 + e0*t^7 - 4*e1^2*t^18 + 4*e1*π^2*t^10/3 + 4*e1*t^8 + 3*e2*t^9
    - π^4*t^2/9 + π^2/3

/-- Polar numerator `(8F_1F_3 − 9F_2²)/η⁴`. -/
private def qPo (t e1 e2 e3 : ℝ) : ℝ :=
  8*e1*e3*t^20 - 14*e1*π^4*t^12/15 - 4*e1*π^2*t^10 - 2*e1*t^8 - 9*e2^2*t^20 - 6*e2*π^2*t^11
    - 6*e2*t^9 - 4*e3*π^2*t^12/3 - 4*e3*t^10 + 7*π^6*t^4/45 + 2*π^4*t^2/15 + π^2/3

/-- Impurity numerator `(15F_2F_4 − 16F_3²)/η⁶`. -/
private def qIm (t e2 e3 e4 : ℝ) : ℝ :=
  15*e2*e4*t^22 + 7*e2*π^4*t^13 + 10*e2*π^2*t^11 + 3*e2*t^9 - 16*e3^2*t^22
    + 56*e3*π^4*t^14/15 + 16*e3*π^2*t^12 + 8*e3*t^10 + 5*e4*π^2*t^13 + 5*e4*t^11
    - 49*π^8*t^6/225 + 7*π^6*t^4/15 + 11*π^4*t^2/15 + π^2/3

/-- **Metal limit of the acoustic-scattering Lorenz combination**:
`(3 F_0 F_2 − 4 F_1²) / F_0² → π²/3` as `η → +∞` (Sommerfeld value, in units of `(k_B/q)²`). -/
theorem lorenz_acoustic_tendsto_atTop :
    Tendsto (fun η => (3 * fermi 0 η * fermi 2 η - 4 * fermi 1 η ^ 2) / fermi 0 η ^ 2) atTop
      (𝓝 (π ^ 2 / 3)) := by
  have hn := tendsto_comp4 (Q := qAc) (by unfold qAc; fun_prop) tendsto_inv_atTop_zero
    (rem 0 (by norm_num)) (rem 1 (by norm_num)) (rem 2 (by norm_num))
  have hd := tendsto_comp4 (Q := fun t e0 _ _ => (e0 * t ^ 9 + 1) ^ 2) (by fun_prop)
    tendsto_inv_atTop_zero (rem 0 (by norm_num)) (rem 1 (by norm_num)) (rem 2 (by norm_num))
  have h := hn.div hd (by norm_num)
  have v : qAc 0 0 0 0 / ((0 * 0 ^ 9 + 1) ^ 2) = π ^ 2 / 3 := by simp [qAc]
  rw [v] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with η hη
  have hF0 : fermi 0 η ≠ 0 := fermi_ne_zero 0 η (by norm_num)
  have hN : qAc η⁻¹ (η ^ 8 * fermi 0 (-η)) (η ^ 8 * fermi 1 (-η)) (η ^ 8 * fermi 2 (-η)) =
      (3 * fermi 0 η * fermi 2 η - 4 * fermi 1 η ^ 2) / η ^ 2 := by
    rw [fermi_zero_sommerfeld η, fermi_one_sommerfeld η, fermi_two_sommerfeld η]
    unfold qAc
    generalize fermi 0 (-η) = a
    generalize fermi 1 (-η) = b
    generalize fermi 2 (-η) = c
    field_simp
    ring
  have hD : (η ^ 8 * fermi 0 (-η) * η⁻¹ ^ 9 + 1) ^ 2 = fermi 0 η ^ 2 / η ^ 2 := by
    rw [fermi_zero_sommerfeld η]
    generalize fermi 0 (-η) = a
    field_simp
    ring
  rw [Pi.div_apply, hN, hD]
  field_simp


/-- **Metal limit of the polar-scattering Lorenz combination**:
`(8 F_1 F_3 − 9 F_2²) / (4 F_1²) → π²/3` as `η → +∞`. -/
theorem lorenz_r1_tendsto_atTop :
    Tendsto (fun η => (8 * fermi 1 η * fermi 3 η - 9 * fermi 2 η ^ 2) / (4 * fermi 1 η ^ 2))
      atTop (𝓝 (π ^ 2 / 3)) := by
  have hn := tendsto_comp4 (Q := qPo) (by unfold qPo; fun_prop) tendsto_inv_atTop_zero
    (rem 1 (by norm_num)) (rem 2 (by norm_num)) (rem 3 (by norm_num))
  have hd := tendsto_comp4 (Q := fun t e1 _ _ => 4 * (-e1 * t ^ 10 + π ^ 2 * t ^ 2 / 6 + 1 / 2) ^ 2)
    (by fun_prop)
    tendsto_inv_atTop_zero (rem 1 (by norm_num)) (rem 2 (by norm_num)) (rem 3 (by norm_num))
  have h := hn.div hd (by norm_num)
  have v : qPo 0 0 0 0 / (4 * (-0 * 0 ^ 10 + π ^ 2 * 0 ^ 2 / 6 + 1 / 2) ^ 2) = π ^ 2 / 3 := by
    simp [qPo]; ring
  rw [v] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with η hη
  have hF : fermi 1 η ≠ 0 := fermi_ne_zero 1 η (by norm_num)
  have hN : qPo η⁻¹ (η ^ 8 * fermi 1 (-η)) (η ^ 8 * fermi 2 (-η)) (η ^ 8 * fermi 3 (-η)) =
      (8 * fermi 1 η * fermi 3 η - 9 * fermi 2 η ^ 2) / η ^ 4 := by
    rw [fermi_one_sommerfeld η, fermi_two_sommerfeld η, fermi_three_sommerfeld η]
    unfold qPo
    generalize fermi 1 (-η) = a
    generalize fermi 2 (-η) = b
    generalize fermi 3 (-η) = c
    field_simp
    ring
  have hD : 4 * (-(η ^ 8 * fermi 1 (-η)) * η⁻¹ ^ 10 + π ^ 2 * η⁻¹ ^ 2 / 6 + 1 / 2) ^ 2 =
      4 * fermi 1 η ^ 2 / η ^ 4 := by
    rw [fermi_one_sommerfeld η]
    generalize fermi 1 (-η) = a
    field_simp
    ring
  rw [Pi.div_apply, hN, hD]
  field_simp

/-- **Metal limit of the impurity-scattering Lorenz combination**:
`(15 F_2 F_4 − 16 F_3²) / (9 F_2²) → π²/3` as `η → +∞`. -/
theorem lorenz_r2_tendsto_atTop :
    Tendsto (fun η => (15 * fermi 2 η * fermi 4 η - 16 * fermi 3 η ^ 2) / (9 * fermi 2 η ^ 2))
      atTop (𝓝 (π ^ 2 / 3)) := by
  have hn := tendsto_comp4 (Q := qIm) (by unfold qIm; fun_prop) tendsto_inv_atTop_zero
    (rem 2 (by norm_num)) (rem 3 (by norm_num)) (rem 4 (by norm_num))
  have hd := tendsto_comp4 (Q := fun t e2 _ _ => 9 * (e2 * t ^ 11 + π ^ 2 * t ^ 2 / 3 + 1 / 3) ^ 2)
    (by fun_prop)
    tendsto_inv_atTop_zero (rem 2 (by norm_num)) (rem 3 (by norm_num)) (rem 4 (by norm_num))
  have h := hn.div hd (by norm_num)
  have v : qIm 0 0 0 0 / (9 * (0 * 0 ^ 11 + π ^ 2 * 0 ^ 2 / 3 + 1 / 3) ^ 2) = π ^ 2 / 3 := by
    simp [qIm]; ring
  rw [v] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with η hη
  have hF : fermi 2 η ≠ 0 := fermi_ne_zero 2 η (by norm_num)
  have hN : qIm η⁻¹ (η ^ 8 * fermi 2 (-η)) (η ^ 8 * fermi 3 (-η)) (η ^ 8 * fermi 4 (-η)) =
      (15 * fermi 2 η * fermi 4 η - 16 * fermi 3 η ^ 2) / η ^ 6 := by
    rw [fermi_two_sommerfeld η, fermi_three_sommerfeld η, fermi_four_sommerfeld η]
    unfold qIm
    generalize fermi 2 (-η) = a
    generalize fermi 3 (-η) = b
    generalize fermi 4 (-η) = c
    field_simp
    ring
  have hD : 9 * (η ^ 8 * fermi 2 (-η) * η⁻¹ ^ 11 + π ^ 2 * η⁻¹ ^ 2 / 3 + 1 / 3) ^ 2 =
      9 * fermi 2 η ^ 2 / η ^ 6 := by
    rw [fermi_two_sommerfeld η]
    generalize fermi 2 (-η) = a
    field_simp
    ring
  rw [Pi.div_apply, hN, hD]
  field_simp


/-- **Degenerate (Mott) form of the acoustic-scattering Seebeck combination**:
`η · (2 F_1/F_0 − η) → π²/3` as `η → +∞`, i.e. `S ≈ (π²/3)(k_B/q)/η` in a metal. -/
theorem seebeck_acoustic_mul_tendsto_atTop :
    Tendsto (fun η => η * (2 * fermi 1 η / fermi 0 η - η)) atTop (𝓝 (π ^ 2 / 3)) := by
  have hn := tendsto_comp4 (Q := fun t e0 e1 _ => π ^ 2 / 3 - 2 * e1 * t ^ 8 - e0 * t ^ 7)
    (by fun_prop) tendsto_inv_atTop_zero
    (rem 0 (by norm_num)) (rem 1 (by norm_num)) (rem 2 (by norm_num))
  have hd := tendsto_comp4 (Q := fun t e0 _ _ => e0 * t ^ 9 + 1) (by fun_prop)
    tendsto_inv_atTop_zero (rem 0 (by norm_num)) (rem 1 (by norm_num)) (rem 2 (by norm_num))
  have h := hn.div hd (by norm_num)
  have v : (π ^ 2 / 3 - 2 * 0 * 0 ^ 8 - 0 * 0 ^ 7) / (0 * 0 ^ 9 + 1) = π ^ 2 / 3 := by simp
  rw [v] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with η hη
  have hF0 : fermi 0 η ≠ 0 := fermi_ne_zero 0 η (by norm_num)
  have hF0' : η + fermi 0 (-η) ≠ 0 := by rw [← fermi_zero_sommerfeld]; exact hF0
  rw [Pi.div_apply]
  rw [fermi_one_sommerfeld η, fermi_zero_sommerfeld η] at *
  generalize fermi 0 (-η) = a at *
  generalize fermi 1 (-η) = b at *
  have hden : η ^ 8 * a * η⁻¹ ^ 9 + 1 = (η + a) / η := by field_simp; ring
  have hnum : π ^ 2 / 3 - 2 * (η ^ 8 * b) * η⁻¹ ^ 8 - η ^ 8 * a * η⁻¹ ^ 7 =
      π ^ 2 / 3 - 2 * b - η * a := by field_simp
  rw [hden, hnum]
  field_simp
  ring

end Stoodfast.Physics.FermiDirac

end

#print axioms Stoodfast.Physics.FermiDirac.fermi_at_zero_eq_tsum
#print axioms Stoodfast.Physics.FermiDirac.fermi_one_zero
#print axioms Stoodfast.Physics.FermiDirac.fermi_three_zero
#print axioms Stoodfast.Physics.FermiDirac.fermi_one_add_neg
#print axioms Stoodfast.Physics.FermiDirac.fermi_two_sub_neg
#print axioms Stoodfast.Physics.FermiDirac.fermi_three_add_neg
#print axioms Stoodfast.Physics.FermiDirac.fermi_four_sub_neg
#print axioms Stoodfast.Physics.FermiDirac.abs_fermi_one_sub_sommerfeld_le
#print axioms Stoodfast.Physics.FermiDirac.lorenz_acoustic_tendsto_atTop
#print axioms Stoodfast.Physics.FermiDirac.lorenz_r1_tendsto_atTop
#print axioms Stoodfast.Physics.FermiDirac.lorenz_r2_tendsto_atTop
#print axioms Stoodfast.Physics.FermiDirac.seebeck_acoustic_mul_tendsto_atTop
