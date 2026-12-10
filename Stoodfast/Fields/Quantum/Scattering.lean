/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Quantum spec: the Klein–Nishina total cross-section — Thomson and high-energy limits

**What this file says.** The spec `klein-nishina-cross-section` is `σ = 2π r_e² f(x)` with
`r_e = e²/(4π ε₀ m_e c²)`, `x = hν/(m_e c²)` and

  `f(x) = (1+x)/x² (2(1+x)/(1+2x) − log(1+2x)/x) + log(1+2x)/(2x) − (1+3x)/(1+2x)²`

(O. Klein and Y. Nishina, Z. Phys. 52, 853 (1929); W. Heitler, *The Quantum Theory of
Radiation*, 3rd ed., §22, to check).

## Main results

* `kn_thomson`: `f(x) → 4/3` as `x → 0⁺`, so `σ → (8π/3) r_e²` (the Thomson cross-section),
  using `log(1 + 2x) = 2x − 2x² + 8x³/3 + O(x⁴)` (Mathlib's bound on the logarithm series).
* `kn_high_energy`: `σ / (π r_e²/x (log(2x) + 1/2)) → 1` as `x → ∞`.

## Assumptions

The spec's closed form (from QED).

## Not proved

The QED derivation of the Klein–Nishina formula.
-/

noncomputable section

namespace Stoodfast.Fields.Quantum

open Real Set Filter Topology Finset

/-- The spec's bracket `f(x)`. -/
def knF (x : ℝ) : ℝ :=
  (1 + x) / x ^ 2 * (2 * (1 + x) / (1 + 2 * x) - log (1 + 2 * x) / x) + log (1 + 2 * x) / (2 * x) -
    (1 + 3 * x) / (1 + 2 * x) ^ 2

/-- The rational part `g(x)`, continuous at 0 with `g(0) = 4/3`. -/
def knG (x : ℝ) : ℝ :=
  4 / 3 * (1 + x) * (1 - 4 * x) / (1 + 2 * x) + (1 - x + 4 * x ^ 2 / 3) -
    (1 + 3 * x) / (1 + 2 * x) ^ 2

/-- The remainder of the logarithm series, `R(x) = log(1+2x) − (2x − 2x² + 8x³/3)`. -/
def knR (x : ℝ) : ℝ := log (1 + 2 * x) - (2 * x - 2 * x ^ 2 + 8 * x ^ 3 / 3)

/-- The log-series remainder is quartic: `|R(x)| ≤ 32 x⁴` for `|x| ≤ 1/4`. -/
theorem knR_bound {x : ℝ} (h : |x| ≤ 1 / 4) : |knR x| ≤ 32 * x ^ 4 := by
  have h2 : |(-2 * x)| < 1 := by rw [abs_mul]; norm_num; linarith
  have hb := abs_log_sub_add_sum_range_le h2 3
  simp only [sum_range_succ, sum_range_zero] at hb
  have e : knR x = (0 + (-2 * x) ^ (0 + 1) / (0 + 1) + (-2 * x) ^ (1 + 1) / (1 + 1) +
      (-2 * x) ^ (2 + 1) / (2 + 1)) + log (1 - -2 * x) := by
    unfold knR; rw [show 1 - -2 * x = 1 + 2 * x by ring]; push_cast; ring
  rw [e]
  have hx : |(-2 * x)| ≤ 1 / 2 := by rw [abs_mul]; norm_num; linarith
  calc _ ≤ |(-2 * x)| ^ (3 + 1) / (1 - |(-2 * x)|) := by exact_mod_cast hb
    _ ≤ |(-2 * x)| ^ 4 / (1 / 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    _ = 32 * x ^ 4 := by
        rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]; ring

/-- For `x > 0`, `f(x) = g(x) − (1 + x) R(x)/x³ + R(x)/(2x)` (splitting off the log-series
remainder). -/
theorem knF_eq {x : ℝ} (hx : 0 < x) :
    knF x = knG x - (1 + x) * knR x / x ^ 3 + knR x / (2 * x) := by
  unfold knF knG knR
  have h1 : 1 + 2 * x ≠ 0 := by positivity
  generalize log (1 + 2 * x) = L
  field_simp
  ring

/-- **Spec `klein-nishina-cross-section`, limit "low energy (Thomson)".**
`f(x) → 4/3` as `x → 0⁺`; hence `σ = 2π r_e² f(x) → (8π/3) r_e²`. -/
theorem kn_thomson (re : ℝ) :
    Tendsto (fun x => 2 * π * re ^ 2 * knF x) (𝓝[>] 0) (𝓝 (8 * π / 3 * re ^ 2)) := by
  have hG : Tendsto knG (𝓝 0) (𝓝 (4 / 3)) := by
    have : ContinuousAt knG 0 := by
      unfold knG
      fun_prop (disch := norm_num)
    have h := this.tendsto
    rwa [show knG 0 = 4 / 3 by unfold knG; norm_num] at h
  -- R/x³ → 0 and R/x → 0
  have hR3 : Tendsto (fun x => knR x / x ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have hb : Tendsto (fun x : ℝ => 32 * |x|) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun x : ℝ => 32 * |x|) (𝓝 0) (𝓝 (32 * |0|)) :=
        (by fun_prop : Continuous fun x : ℝ => 32 * |x|).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    apply squeeze_zero_norm' _ hb
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0:ℝ)
      (show (0:ℝ) < 1 / 4 by norm_num))] with x hx hb'
    have hx' : (0:ℝ) < x := hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hb'
    rw [Real.norm_eq_abs, abs_div, abs_pow, div_le_iff₀ (by positivity)]
    have := knR_bound hb'.le
    rw [abs_of_pos hx']
    nlinarith
  have hR1 : Tendsto (fun x => knR x / (2 * x)) (𝓝[>] 0) (𝓝 0) := by
    have hx2 : Tendsto (fun x : ℝ => x ^ 2 / 2) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun x : ℝ => x ^ 2 / 2) (𝓝 0) (𝓝 (0 ^ 2 / 2)) :=
        (by fun_prop : Continuous fun x : ℝ => x ^ 2 / 2).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have := hR3.mul hx2
    rw [zero_mul] at this
    apply this.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : (0:ℝ) < x := hx
    field_simp
  have h1x : Tendsto (fun x : ℝ => 1 + x) (𝓝[>] 0) (𝓝 1) := by
    have h := (((continuous_const (y := (1:ℝ))).add continuous_id).tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rw [Pi.add_apply, id, add_zero] at h
    exact h
  have hf := ((hG.mono_left nhdsWithin_le_nhds).sub (h1x.mul hR3)).add hR1
  rw [mul_zero, sub_zero, add_zero] at hf
  have := hf.const_mul (2 * π * re ^ 2)
  rw [show 2 * π * re ^ 2 * (4 / 3) = 8 * π / 3 * re ^ 2 by ring] at this
  apply this.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [knF_eq hx]
  ring

/-- **Spec `klein-nishina-cross-section`, limit "high energy".**
`2π r_e² f(x) / (π r_e²/x · (log(2x) + 1/2)) → 1` as `x → ∞` (`r_e ≠ 0`). -/
theorem kn_high_energy {re : ℝ} (hre : re ≠ 0) :
    Tendsto (fun x => 2 * π * re ^ 2 * knF x / (π * re ^ 2 / x * (log (2 * x) + 1 / 2))) atTop
      (𝓝 1) := by
  -- 2 x f(x) = log(1 + 2x) + 1/2 + ε(x) with ε → 0
  have hlog : Tendsto (fun x : ℝ => log (1 + 2 * x) - log (2 * x)) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => log (1 + (2 * x)⁻¹)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => (2 * x)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop (by norm_num))
      have := (continuousAt_log (by norm_num : (1:ℝ) + 0 ≠ 0)).tendsto.comp (h1.const_add 1)
      rw [add_zero, log_one] at this
      exact this
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← log_div (by positivity) (by positivity)]
    congr 1; field_simp; ring
  have hy : Tendsto (fun x : ℝ => 1 + 2 * x) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_id.const_mul_atTop (by norm_num))
  have hL : Tendsto (fun x : ℝ => log (1 + 2 * x) / x) atTop (𝓝 0) := by
    have := (tendsto_pow_log_div_mul_add_atTop (1 / 2) (-1 / 2) 1 (by norm_num)).comp hy
    apply this.congr'
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Function.comp, pow_one]
    congr 1; ring
  -- the rational part, in u = 1/x
  have hRat : Tendsto (fun x : ℝ => 4 * (1 + x) ^ 2 / (x * (1 + 2 * x)) -
      2 * x * (1 + 3 * x) / (1 + 2 * x) ^ 2 - 1 / 2) atTop (𝓝 0) := by
    have hc : Tendsto (fun u : ℝ => 4 * (1 + u) ^ 2 / (u + 2) - 2 * (u + 3) / (u + 2) ^ 2 - 1 / 2)
        (𝓝 0) (𝓝 (4 * (1 + 0) ^ 2 / (0 + 2) - 2 * (0 + 3) / (0 + 2) ^ 2 - 1 / 2)) := by
      apply ContinuousAt.tendsto
      fun_prop (disch := norm_num)
    rw [show (4 * (1 + 0) ^ 2 / (0 + 2) - 2 * (0 + 3) / (0 + 2) ^ 2 - 1 / 2 : ℝ) = 0 by
      norm_num] at hc
    apply (hc.comp tendsto_inv_atTop_zero).congr'
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Function.comp]
    have : 1 + 2 * x ≠ 0 := by positivity
    field_simp
    ring
  have h1x : Tendsto (fun x : ℝ => 2 * (1 + x) / x) atTop (𝓝 2) := by
    have := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_add 1).const_mul 2
    rw [add_zero, mul_one] at this
    apply this.congr'
    filter_upwards [eventually_gt_atTop 0] with x hx
    field_simp
    ring
  have hD := (hlog.add (hRat.sub (h1x.mul hL)))
  rw [mul_zero, sub_zero, add_zero] at hD
  have hden : Tendsto (fun x : ℝ => log (2 * x) + 1 / 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_log_atTop.comp
      (tendsto_id.const_mul_atTop (by norm_num)))
  have := (hD.div_atTop hden).const_add 1
  rw [add_zero] at this
  apply this.congr'
  filter_upwards [eventually_gt_atTop 0, hden.eventually (eventually_gt_atTop 0)] with x hx hd
  have hπ := pi_pos
  have h1 : 1 + 2 * x ≠ 0 := by positivity
  unfold knF
  generalize log (1 + 2 * x) = L
  generalize log (2 * x) = M at hd ⊢
  have hM1 : M + 1 / 2 ≠ 0 := hd.ne'
  have hM2 : 1 + M * 2 ≠ 0 := by intro h; apply hM1; linarith
  have hM3 : M * 2 + 1 ≠ 0 := by intro h; apply hM1; linarith
  field_simp
  ring

end Stoodfast.Fields.Quantum

end

#print axioms Stoodfast.Fields.Quantum.knR_bound
#print axioms Stoodfast.Fields.Quantum.kn_thomson
#print axioms Stoodfast.Fields.Quantum.kn_high_energy
