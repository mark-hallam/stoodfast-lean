/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.StatMech.Oscillator

/-!
# Materials · the Debye–Waller factor: the two limits

In the Debye model the Debye–Waller factor that damps a Bragg reflection at scattering
variable `s = sin θ/λ` is

  `W(T) = exp(−16π² s² (3ħ²T/(m k Θ²)) ((T/Θ) ∫₀^{Θ/T} t/(eᵗ − 1) dt + Θ/(4T)))`.

## Main results

No `sorry`, no new axioms.

* `high_temperature`: `W(T) ÷ exp(−16π² s² · 3ħ²T/(m k Θ²)) → 1` as `T → ∞` (spec limit 1:
  classical equipartition, linear in `T`). This is a genuine ratio limit, and it needs the
  second-order behaviour of the integral: `t/(eᵗ−1) = 1 − t/2 + O(t²)` (`abs_bose_sub_le`,
  from `Real.exp_bound`), so the exponents differ by `O(1/T)`.
* `low_temperature`: `W(T) → exp(−16π² s² · 3ħ²/(4 m k Θ))` as `T → 0⁺` (spec limit 2:
  zero-point motion only), since `0 ≤ ∫₀^{Θ/T} t/(eᵗ−1) dt ≤ Θ/T`.

## Assumptions

The formula as the spec states it (`m, k, Θ > 0`).

## Not proved

The derivation of the formula from the Debye density of states and the
oscillator mean square displacement; that real crystals follow it.

## References

P. Debye, *Ann. Phys.* 43, 49 (1914); I. Waller, *Z. Phys.* 17, 398 (1923);
B. E. Warren, *X-Ray Diffraction* (1969), ch. 11 — equation numbers to check.
-/

noncomputable section

namespace Stoodfast.Materials.DebyeWaller

open Real Filter Topology Set MeasureTheory

/-- The Bose kernel `t/(eᵗ − 1)` (value `0` at `t = 0` in Lean; measure zero). -/
def bose (t : ℝ) : ℝ := t / (exp t - 1)

/-- The spec's expression. -/
def dwFactor (s hbar m k_B Theta T : ℝ) : ℝ :=
  exp (-16 * π ^ 2 * s ^ 2 * (3 * hbar ^ 2 * T / (m * k_B * Theta ^ 2)) *
    ((T / Theta) * (∫ t in (0 : ℝ)..Theta / T, t / (exp t - 1)) + Theta / (4 * T)))

/-- `t/(eᵗ − 1) ≥ 0` for `t ≥ 0`. -/
lemma bose_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ bose t := by
  unfold bose
  have : 0 ≤ exp t - 1 := by linarith [add_one_le_exp t]
  positivity

/-- `t/(eᵗ − 1) ≤ 1` for `t ≥ 0`. -/
lemma bose_le_one {t : ℝ} (ht : 0 ≤ t) : bose t ≤ 1 := by
  unfold bose
  rcases ht.eq_or_lt with h | h
  · subst h; simp
  have hpos : 0 < exp t - 1 := by linarith [add_one_lt_exp h.ne']
  rw [div_le_one hpos]; linarith [add_one_le_exp t]

/-- The Bose kernel is measurable. -/
lemma measurable_bose : Measurable bose := by unfold bose; fun_prop

/-- The Bose kernel is integrable on `[0, σ]` for `σ ≥ 0`. -/
lemma intervalIntegrable_bose {σ : ℝ} (hσ : 0 ≤ σ) : IntervalIntegrable bose volume 0 σ := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' measurable_bose.aestronglyMeasurable ?_
  rw [uIoc_of_le hσ]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (bose_nonneg ht.1.le)]
  exact bose_le_one ht.1.le

/-- `∫₀^σ t/(eᵗ − 1) dt ≥ 0` for `σ ≥ 0`. -/
lemma integral_bose_nonneg {σ : ℝ} (hσ : 0 ≤ σ) : 0 ≤ ∫ t in (0 : ℝ)..σ, bose t :=
  intervalIntegral.integral_nonneg hσ fun _ ht => bose_nonneg ht.1

/-- `∫₀^σ t/(eᵗ − 1) dt ≤ σ` for `σ ≥ 0`. -/
lemma integral_bose_le {σ : ℝ} (hσ : 0 ≤ σ) : ∫ t in (0 : ℝ)..σ, bose t ≤ σ := by
  have := intervalIntegral.integral_mono_on hσ (intervalIntegrable_bose hσ)
    (intervalIntegrable_const (c := (1 : ℝ))) fun t ht => bose_le_one ht.1
  simpa using this

/-- `|t/(eᵗ − 1) − 1 + t/2| ≤ t²` for `0 < t ≤ 1`. -/
theorem abs_bose_sub_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : |bose t - 1 + t / 2| ≤ t ^ 2 := by
  have hb := Real.exp_bound (x := t) (by rw [abs_of_pos ht]; exact ht1) (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  rw [abs_of_pos ht] at hb
  set r := exp t - (1 + t + t ^ 2 / 2) with hr
  have hr' : |r| ≤ t ^ 3 * (2 / 9) := by
    convert hb using 2
  have hE : exp t - 1 = t + t ^ 2 / 2 + r := by rw [hr]; ring
  have hpos : t ≤ exp t - 1 := by linarith [add_one_le_exp t]
  have hpos' : 0 < exp t - 1 := by linarith
  have key : bose t - 1 + t / 2 = (-r + t ^ 3 / 4 + t * r / 2) / (exp t - 1) := by
    unfold bose; field_simp; rw [hE]; ring
  rw [key, abs_div, abs_of_pos hpos', div_le_iff₀ hpos']
  obtain ⟨h1, h2⟩ := abs_le.1 hr'
  have ht3 : t ^ 3 ≤ t ^ 2 * (exp t - 1) := by
    have : t ^ 3 = t ^ 2 * t := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hpos (sq_nonneg t)
  have ht4 : t ^ 4 ≤ t ^ 3 := by
    have : t ^ 4 = t ^ 3 * t := by ring
    rw [this]; exact mul_le_of_le_one_right (by positivity) ht1
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 ht.le,
    mul_le_mul_of_nonneg_left h2 ht.le, pow_pos ht 3]

/-- `|∫₀^σ (t/(eᵗ−1) − 1 + t/2) dt| ≤ σ³/3` for `0 ≤ σ ≤ 1`. -/
theorem abs_integral_bose_sub_le {σ : ℝ} (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    |(∫ t in (0 : ℝ)..σ, bose t) - σ + σ ^ 2 / 4| ≤ σ ^ 3 / 3 := by
  have hhalf : IntervalIntegrable (fun t : ℝ => t / 2) volume 0 σ :=
    (by fun_prop : Continuous fun t : ℝ => t / 2).intervalIntegrable 0 σ
  have hint : IntervalIntegrable (fun t => bose t - 1 + t / 2) volume 0 σ :=
    ((intervalIntegrable_bose hσ).sub intervalIntegrable_const).add hhalf
  have heq : ∫ t in (0 : ℝ)..σ, (bose t - 1 + t / 2) =
      (∫ t in (0 : ℝ)..σ, bose t) - σ + σ ^ 2 / 4 := by
    rw [intervalIntegral.integral_add ((intervalIntegrable_bose hσ).sub intervalIntegrable_const)
      hhalf,
      intervalIntegral.integral_sub (intervalIntegrable_bose hσ) intervalIntegrable_const,
      intervalIntegral.integral_div, integral_id, intervalIntegral.integral_const]
    simp; ring
  rw [← heq]
  refine (intervalIntegral.abs_integral_le_integral_abs hσ).trans ?_
  have h3 : ∫ t in (0 : ℝ)..σ, t ^ 2 = σ ^ 3 / 3 := by rw [integral_pow]; norm_num
  rw [← h3]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hσ hint.abs
    ((continuous_pow 2).intervalIntegrable _ _) fun t ht =>
      abs_bose_sub_le ht.1 (ht.2.le.trans hσ1)

/-- **High temperature**: `W(T) ÷ exp(−16π² s² · 3ħ²T/(m k Θ²)) → 1` as `T → ∞`. -/
theorem high_temperature (s hbar : ℝ) {m k_B Theta : ℝ} (hm : 0 < m) (hk : 0 < k_B)
    (hΘ : 0 < Theta) :
    Tendsto (fun T => dwFactor s hbar m k_B Theta T /
      exp (-16 * π ^ 2 * s ^ 2 * 3 * hbar ^ 2 * T / (m * k_B * Theta ^ 2))) atTop (𝓝 1) := by
  set K := 16 * π ^ 2 * s ^ 2 * 3 * hbar ^ 2 / (m * k_B * Theta ^ 2) with hK
  -- the exponent difference `K T ((T/Θ) I(Θ/T) + Θ/(4T) − 1)` tends to `0`
  have hdiff : Tendsto (fun T : ℝ => K * T * ((T / Theta) * (∫ t in (0 : ℝ)..Theta / T, bose t)
      + Theta / (4 * T) - 1)) atTop (𝓝 0) := by
    have hbound : Tendsto (fun T : ℝ => |K| * Theta ^ 2 / 3 * T⁻¹) atTop (𝓝 0) := by
      have := tendsto_inv_atTop_zero.const_mul (|K| * Theta ^ 2 / 3)
      rwa [mul_zero] at this
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_ge_atTop Theta, eventually_gt_atTop 0] with T hT hT0
    set σ := Theta / T with hσ
    have hσ0 : 0 ≤ σ := by positivity
    have hσ1 : σ ≤ 1 := by rw [hσ, div_le_one hT0]; exact hT
    have hb := abs_integral_bose_sub_le hσ0 hσ1
    have hrw : K * T * ((T / Theta) * (∫ t in (0 : ℝ)..σ, bose t) + Theta / (4 * T) - 1) =
        K * T * (T / Theta) * ((∫ t in (0 : ℝ)..σ, bose t) - σ + σ ^ 2 / 4) := by
      rw [hσ]; field_simp; ring
    rw [Real.norm_eq_abs, hrw]
    simp only [abs_mul]
    rw [abs_of_pos hT0, abs_of_pos (div_pos hT0 hΘ)]
    have hKa := abs_nonneg K
    calc |K| * T * (T / Theta) * |(∫ t in (0 : ℝ)..σ, bose t) - σ + σ ^ 2 / 4|
        ≤ |K| * T * (T / Theta) * (σ ^ 3 / 3) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = |K| * Theta ^ 2 / 3 * T⁻¹ := by rw [hσ]; field_simp
  have h := (continuous_exp.tendsto 0).comp hdiff.neg
  rw [exp_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  simp only [Function.comp, dwFactor]
  rw [← exp_sub]
  congr 1
  unfold bose
  rw [hK]
  field_simp
  ring

/-- **Low temperature**: `W(T) → exp(−16π² s² · 3ħ²/(4 m k Θ))` as `T → 0⁺`. -/
theorem low_temperature (s hbar : ℝ) {m k_B Theta : ℝ} (hm : 0 < m) (hk : 0 < k_B)
    (hΘ : 0 < Theta) :
    Tendsto (fun T => dwFactor s hbar m k_B Theta T) (𝓝[>] 0)
      (𝓝 (exp (-16 * π ^ 2 * s ^ 2 * 3 * hbar ^ 2 / (4 * m * k_B * Theta)))) := by
  set K := 16 * π ^ 2 * s ^ 2 * 3 * hbar ^ 2 / (m * k_B * Theta ^ 2) with hK
  -- the thermal part `K T² I(Θ/T)/Θ` tends to `0`: it lies in `[0, K T]`
  have hth : Tendsto (fun T : ℝ => K * (T ^ 2 / Theta) * ∫ t in (0 : ℝ)..Theta / T, bose t)
      (𝓝[>] 0) (𝓝 0) := by
    have hK0 : 0 ≤ K := by rw [hK]; positivity
    have hup : Tendsto (fun T : ℝ => K * T) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun T : ℝ => K * T) (𝓝 0) (𝓝 (K * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with T hT
      have hT0 : (0 : ℝ) < T := hT
      have := integral_bose_nonneg (div_pos hΘ hT0).le
      positivity
    · filter_upwards [self_mem_nhdsWithin] with T hT
      have hT0 : (0 : ℝ) < T := hT
      have h1 := integral_bose_le (div_pos hΘ hT0).le
      calc K * (T ^ 2 / Theta) * ∫ t in (0 : ℝ)..Theta / T, bose t
          ≤ K * (T ^ 2 / Theta) * (Theta / T) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = K * T := by field_simp
  have h := (continuous_exp.tendsto _).comp ((hth.add_const (K * Theta / 4)).neg)
  rw [zero_add] at h
  have hv : -(K * Theta / 4) = -16 * π ^ 2 * s ^ 2 * 3 * hbar ^ 2 / (4 * m * k_B * Theta) := by
    rw [hK]; field_simp
  rw [hv] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT0 : (T : ℝ) ≠ 0 := ne_of_gt hT
  simp only [Function.comp, dwFactor]
  congr 1
  unfold bose
  rw [hK]
  field_simp

open Dim in
/-- `s² ħ² T/(m k Θ²)` is dimensionless (`s` in m⁻¹). -/
theorem dim_exponent :
    L ^ (-2 : ℤ) * SI.dim_h ^ (2 : ℤ) * Θ / (M * SI.dim_k * Θ ^ (2 : ℤ)) = (1 : Dim) := by
  dim_eq

end Stoodfast.Materials.DebyeWaller

end

#print axioms Stoodfast.Materials.DebyeWaller.abs_bose_sub_le
#print axioms Stoodfast.Materials.DebyeWaller.high_temperature
#print axioms Stoodfast.Materials.DebyeWaller.low_temperature
