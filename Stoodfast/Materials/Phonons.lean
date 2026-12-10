/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Materials · phonons · the Callaway lattice thermal conductivity

## Formula (cited definition)

In the Callaway (Debye, relaxation-time) model with boundary,
point-defect and Umklapp scattering, `τ⁻¹ = v/L + A ω⁴ + B ω² T e^{−Θ/(3T)}`, the lattice
thermal conductivity is

  `κ = (k_B/(2π² v)) (k_B T/ħ)³ ∫₀^{Θ/T} x⁴ eˣ/(eˣ − 1)² · τ(x k_B T/ħ) dx`

(J. Callaway, *Phys. Rev.* 113, 1046 (1959); the Umklapp form follows G. A. Slack, to check).
It is taken as a definition (the Boltzmann-equation derivation is NOT reproduced).

## Main results

No `sorry`, no new axioms.

* `integral_bose`: `∫₀^∞ x⁴ eˣ/(eˣ − 1)² dx = 4π⁴/15`, by expanding
  `eˣ/(eˣ − 1)² = Σ n e^{−nx}`, the Gamma integral `∫ x⁴ e^{−nx} = 24/n⁵`, and `ζ(4) = π⁴/90`.
* `integrable_bose`: the weight is integrable on `(0, ∞)` (follows from `integral_bose`).
* `kappa_low_temperature`: the spec's low-temperature (boundary-scattering) limit
  `κ / ((2π²/15) k_B⁴ T³ L/(ħ³ v²)) → 1` as `T → 0⁺`, for any `A, B ≥ 0` (dominated
  convergence: the other scattering rates and the cut-off `Θ/T` drop out).

## Not proved

The high-temperature (Umklapp-dominated) limit; the Boltzmann
derivation; real crystals.
-/

noncomputable section

namespace Stoodfast.Materials.Phonons

open Real Filter Topology Set MeasureTheory

/-- The Debye weight `x⁴ eˣ/(eˣ − 1)²`. -/
def bose (x : ℝ) : ℝ := x ^ 4 * exp x / (exp x - 1) ^ 2

/-- The Debye weight is nonnegative. -/
lemma bose_nonneg {x : ℝ} (_hx : 0 ≤ x) : 0 ≤ bose x := by unfold bose; positivity

/-- `eˣ/(eˣ − 1)² = Σ n e^{−nx}` for `x > 0`. -/
lemma bose_series {x : ℝ} (hx : 0 < x) :
    bose x = ∑' n : ℕ, (n : ℝ) * x ^ 4 * exp (-(n * x)) := by
  have hr : ‖exp (-x)‖ < 1 := by
    rw [Real.norm_of_nonneg (exp_pos _).le, ← exp_zero]; exact exp_lt_exp.2 (by linarith)
  have h := tsum_coe_mul_geometric_of_norm_lt_one hr
  have e1 : ∀ n : ℕ, (n : ℝ) * x ^ 4 * exp (-(n * x)) = x ^ 4 * ((n : ℝ) * exp (-x) ^ n) := by
    intro n; rw [← exp_nat_mul]; ring_nf
  simp_rw [e1]
  rw [tsum_mul_left, h]
  unfold bose
  have h1 : exp x - 1 ≠ 0 := by have := one_lt_exp_iff.2 hx; linarith
  have h2 : 1 - exp (-x) ≠ 0 := by
    have : exp (-x) < 1 := by rw [← exp_zero]; exact exp_lt_exp.2 (by linarith)
    linarith
  rw [exp_neg]
  field_simp

/-- `∫₀^∞ n x⁴ e^{−nx} dx = 24/n⁴`. -/
lemma integral_term (n : ℕ) :
    ∫ x in Ioi (0 : ℝ), (n : ℝ) * x ^ 4 * exp (-(n * x)) = 24 / (n : ℝ) ^ 4 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have hn : (0 : ℝ) < n := by exact_mod_cast h
    have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 5) (r := n) (by norm_num) hn
    have h5 : Real.Gamma 5 = 24 := by
      rw [show (5 : ℝ) = (4 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    rw [h5] at hg
    have hcongr : ∫ x in Ioi (0 : ℝ), (n : ℝ) * x ^ 4 * exp (-(n * x)) =
        (n : ℝ) * ∫ x in Ioi (0 : ℝ), x ^ ((5 : ℝ) - 1) * exp (-(n * x)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
      rw [show (5 : ℝ) - 1 = (4 : ℕ) by norm_num, Real.rpow_natCast]
      ring
    rw [hcongr, hg, one_div, inv_rpow hn.le, show (5 : ℝ) = (5 : ℕ) by norm_num,
      Real.rpow_natCast]
    field_simp

/-- Each series term `n x⁴ e^{−nx}` is integrable on `(0, ∞)`. -/
lemma integrable_term (n : ℕ) :
    Integrable (fun x => (n : ℝ) * x ^ 4 * exp (-(n * x))) (volume.restrict (Ioi 0)) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · apply Integrable.of_integral_ne_zero
    rw [integral_term]
    have : (0 : ℝ) < n := by exact_mod_cast h
    positivity

/-- **The Debye–Bose integral**: `∫₀^∞ x⁴ eˣ/(eˣ − 1)² dx = 4π⁴/15`. -/
theorem integral_bose : ∫ x in Ioi (0 : ℝ), bose x = 4 * π ^ 4 / 15 := by
  have hsum : Summable (fun n : ℕ => ∫ x in Ioi (0 : ℝ), ‖(n : ℝ) * x ^ 4 * exp (-(n * x))‖) := by
    have : (fun n : ℕ => ∫ x in Ioi (0 : ℝ), ‖(n : ℝ) * x ^ 4 * exp (-(n * x))‖) =
        fun n : ℕ => 24 * (1 / (n : ℝ) ^ 4) := by
      funext n
      rw [show 24 * (1 / (n : ℝ) ^ 4) = 24 / (n : ℝ) ^ 4 by ring, ← integral_term n]
      exact setIntegral_congr_fun measurableSet_Ioi
        (fun x _ => Real.norm_of_nonneg (by positivity))
    rw [this]; exact hasSum_zeta_four.summable.mul_left 24
  have h1 : ∫ x in Ioi (0 : ℝ), bose x =
      ∫ x in Ioi (0 : ℝ), ∑' n : ℕ, (n : ℝ) * x ^ 4 * exp (-(n * x)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => bose_series hx)
  rw [h1, ← integral_tsum_of_summable_integral_norm integrable_term hsum]
  simp_rw [integral_term]
  rw [show (fun n : ℕ => 24 / (n : ℝ) ^ 4) = fun n : ℕ => 24 * (1 / (n : ℝ) ^ 4) by
    funext n; ring, tsum_mul_left, hasSum_zeta_four.tsum_eq]
  ring

/-- The Debye weight `x⁴ eˣ/(eˣ − 1)²` is integrable on `(0, ∞)`. -/
lemma integrable_bose : IntegrableOn bose (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_bose]; positivity

/-- The scattering rate `τ⁻¹` at `x = ħω/(k_B T)`. -/
def rate (kB hbar v L A B Θ T x : ℝ) : ℝ :=
  A * (x * kB * T / hbar) ^ 4 + B * (x * kB * T / hbar) ^ 2 * T * exp (-Θ / (3 * T)) + v / L

/-- The spec's Callaway conductivity. -/
def kappa (kB hbar v L A B Θ T : ℝ) : ℝ :=
  kB / (2 * π ^ 2 * v) * (kB * T / hbar) ^ 3 *
    ∫ x in (0 : ℝ)..Θ / T, x ^ 4 * exp x / (exp x - 1) ^ 2 /
      (A * (x * kB * T / hbar) ^ 4 + B * (x * kB * T / hbar) ^ 2 * T * exp (-Θ / (3 * T)) + v / L)

/-- The scattering rate is at least the boundary term `v/L` (for `A, B, T ≥ 0`). -/
lemma rate_ge {kB hbar v L A B Θ T x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    v / L ≤ rate kB hbar v L A B Θ T x := by
  unfold rate
  have h1 : 0 ≤ A * (x * kB * T / hbar) ^ 4 := mul_nonneg hA (by positivity)
  have h2 : 0 ≤ B * (x * kB * T / hbar) ^ 2 * T * exp (-Θ / (3 * T)) := by positivity
  linarith

-- `hB` is unused in the proof; the statement is kept stable.
set_option linter.unusedVariables false in
/-- At fixed `x` the scattering rate tends to the boundary term `v/L` as `T → 0⁺`. -/
lemma rate_tendsto {kB hbar v L A B Θ : ℝ} (_hA : 0 ≤ A) (hB : 0 ≤ B) (hΘ : 0 ≤ Θ) (x : ℝ) :
    Tendsto (fun T => rate kB hbar v L A B Θ T x) (𝓝[>] 0) (𝓝 (v / L)) := by
  have h1 : Tendsto (fun T : ℝ => A * (x * kB * T / hbar) ^ 4) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous (fun T : ℝ => A * (x * kB * T / hbar) ^ 4) := by fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h
  have h2 : Tendsto (fun T : ℝ => B * (x * kB * T / hbar) ^ 2 * T * exp (-Θ / (3 * T)))
      (𝓝[>] 0) (𝓝 0) := by
    have hup : Tendsto (fun T : ℝ => B * (x * kB * T / hbar) ^ 2 * T) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous (fun T : ℝ => B * (x * kB * T / hbar) ^ 2 * T) := by fun_prop
      have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using h
    rw [tendsto_zero_iff_norm_tendsto_zero] at hup ⊢
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hup
    filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul _ (exp _), abs_of_pos (exp_pos _)]
    have he : exp (-Θ / (3 * T)) ≤ 1 := by
      rw [← exp_zero]
      refine exp_le_exp.2 ?_
      have : 0 ≤ Θ / (3 * T) := by positivity
      rw [neg_div]; linarith
    exact mul_le_of_le_one_right (abs_nonneg _) he
  have := (h1.add h2).add_const (v / L)
  rw [zero_add, zero_add] at this
  exact this

/-- `∫₀^{Θ/T} bose/τ⁻¹ = (L/v) ∫₀^∞ 1_{x ≤ Θ/T} bose · (v/L)/τ⁻¹`. -/
lemma interval_eq_indicator {kB hbar v L A B Θ T : ℝ} (hv : 0 < v) (hL : 0 < L) (hΘ : 0 ≤ Θ)
    (hT : 0 < T) :
    (∫ x in (0 : ℝ)..Θ / T, x ^ 4 * exp x / (exp x - 1) ^ 2 /
      (A * (x * kB * T / hbar) ^ 4 + B * (x * kB * T / hbar) ^ 2 * T * exp (-Θ / (3 * T)) +
        v / L)) =
    L / v * ∫ x in Ioi (0 : ℝ), (Iic (Θ / T)).indicator
      (fun x => bose x * (v / L) / rate kB hbar v L A B Θ T x) x := by
  rw [intervalIntegral.integral_of_le (by positivity), setIntegral_indicator measurableSet_Iic,
    Ioi_inter_Iic, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc (fun x _ => ?_)
  unfold bose rate
  field_simp

/-- **Low-temperature (boundary-scattering) limit** (spec `limits[0]`):
`κ / ((2π²/15) k_B⁴ T³ L/(ħ³ v²)) → 1` as `T → 0⁺`. -/
theorem kappa_low_temperature {kB hbar v L A B Θ : ℝ} (hkB : 0 < kB) (hh : 0 < hbar)
    (hv : 0 < v) (hL : 0 < L) (hA : 0 ≤ A) (hB : 0 ≤ B) (hΘ : 0 < Θ) :
    Tendsto (fun T => kappa kB hbar v L A B Θ T /
      (2 * π ^ 2 / 15 * kB ^ 4 * T ^ 3 * L / (hbar ^ 3 * v ^ 2))) (𝓝[>] 0) (𝓝 1) := by
  have hvL : 0 < v / L := div_pos hv hL
  -- dominated convergence for the indicator integrand
  have hI : Tendsto (fun T => ∫ x in Ioi (0 : ℝ), (Iic (Θ / T)).indicator
      (fun x => bose x * (v / L) / rate kB hbar v L A B Θ T x) x) (𝓝[>] 0)
      (𝓝 (∫ x in Ioi (0 : ℝ), bose x)) := by
    refine tendsto_integral_filter_of_dominated_convergence bose
      (Eventually.of_forall fun T => ?_) ?_ integrable_bose ?_
    · refine (Measurable.indicator ?_ measurableSet_Iic).aestronglyMeasurable
      unfold bose rate; fun_prop
    · filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
      have hx0 : 0 ≤ x := le_of_lt hx
      have hb := bose_nonneg hx0
      have hr := rate_ge (kB := kB) (hbar := hbar) (v := v) (L := L) (Θ := Θ) (x := x) hA hB hT.le
      have hr0 : 0 < rate kB hbar v L A B Θ T x := lt_of_lt_of_le hvL hr
      by_cases hmem : x ∈ Iic (Θ / T)
      · rw [indicator_of_mem hmem, Real.norm_of_nonneg (by positivity), mul_div_assoc]
        exact mul_le_of_le_one_right hb ((div_le_one hr0).2 hr)
      · rw [indicator_of_notMem hmem, norm_zero]; exact hb
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
      have hx0 : 0 < x := hx
      have hlim := ((rate_tendsto (kB := kB) (hbar := hbar) (v := v) (L := L) (Θ := Θ) hA hB
        hΘ.le x).inv₀ hvL.ne').const_mul (bose x * (v / L))
      rw [show bose x * (v / L) * (v / L)⁻¹ = bose x by field_simp] at hlim
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Θ / x by positivity)] with T hT
      have hmem : x ∈ Iic (Θ / T) := by
        rw [mem_Iic, le_div_iff₀ hT.1]
        have := hT.2
        rw [lt_div_iff₀ hx0] at this
        linarith
      rw [indicator_of_mem hmem, ← div_eq_mul_inv]
  rw [integral_bose] at hI
  have := hI.const_mul (15 / (4 * π ^ 4))
  rw [show 15 / (4 * π ^ 4) * (4 * π ^ 4 / 15) = (1 : ℝ) by field_simp] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  unfold kappa
  rw [interval_eq_indicator hv hL hΘ.le hT]
  generalize (∫ x in Ioi (0 : ℝ), (Iic (Θ / T)).indicator
      (fun x => bose x * (v / L) / rate kB hbar v L A B Θ T x) x) = I
  have := pi_pos
  field_simp
  ring

end Stoodfast.Materials.Phonons

#print axioms Stoodfast.Materials.Phonons.integral_bose
#print axioms Stoodfast.Materials.Phonons.integrable_bose
#print axioms Stoodfast.Materials.Phonons.kappa_low_temperature
