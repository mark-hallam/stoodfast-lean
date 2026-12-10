/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Constants

/-!
# Chemistry layer · Shoup–Szabo chronoamperometric current at a microdisk (an empirical fit)

  `i(t) = 4 n F D C r · (0.7854 + 0.8862 τ^{−1/2} + 0.2146 exp(−0.7823 τ^{−1/2}))`,
  `τ = 4 D t / r²`.

**Honest status: this is an empirical interpolation formula**, not the solution of the
diffusion problem. D. Shoup and A. Szabo, *J. Electroanal. Chem.* 140 (1982) 237–245, fitted
it to accurate numerical solutions of the mixed-boundary diffusion problem (which has no
closed-form solution in time); it agrees with them to about 0.6 %. Lean therefore proves only
consistency: its limits and its units.

## Main results

* `spec_shoup_szabo_long_time`: `i(t) → 4 n F D C r` (Saito's steady-state current) as
  `t → ∞`. This is exact because `0.7854 + 0.2146 = 1`.
* `spec_shoup_szabo_short_time`: `i(t) / i_Cottrell(t) → 2 · 0.8862/√π` as `t → 0⁺`, where
  `i_Cottrell = n F π r² C √(D/(π t))`. The limit is **not exactly 1**: `0.8862` rounds
  `√π/2 = 0.886227…`, so the ratio tends to `0.99997…` (as the spec's own note says).
* `dim_shoup_szabo`: `n F D C r` is a current.

## Not proved

Anything about the true diffusion transient.
-/

noncomputable section

namespace Stoodfast.Chemistry.ShoupSzabo

open Real Filter Topology

/-- The Shoup–Szabo current, as written in the spec. -/
def current (n F D C r t : ℝ) : ℝ :=
  4 * n * F * D * C * r * (0.7854 + 0.8862 * (4 * D * t / r ^ 2) ^ (-(0.5:ℝ)) +
    0.2146 * exp (-0.7823 * (4 * D * t / r ^ 2) ^ (-(0.5:ℝ))))

/-- **Long time (steady state, Saito)**: `i(t) → 4 n F D C r` as `t → ∞`. -/
theorem spec_shoup_szabo_long_time {n F D C r : ℝ} (hD : 0 < D) (hr : 0 < r) :
    Tendsto (fun t => current n F D C r t) atTop (𝓝 (4 * n * F * D * C * r)) := by
  have hτ : Tendsto (fun t => 4 * D * t / r ^ 2) atTop atTop := by
    have : 0 < 4 * D / r ^ 2 := by positivity
    refine (tendsto_id.const_mul_atTop this).congr' ?_
    filter_upwards with t; simp only [id]; ring
  have hs : Tendsto (fun t => (4 * D * t / r ^ 2) ^ (-(0.5:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp hτ
  have h := (((hs.const_mul 0.8862).const_add 0.7854).add
    (((continuous_exp.tendsto _).comp (hs.const_mul (-0.7823))).const_mul 0.2146)).const_mul
    (4 * n * F * D * C * r)
  simp only [Function.comp, mul_zero, add_zero, exp_zero, mul_one] at h
  rw [show (4 * n * F * D * C * r) * ((0.7854:ℝ) + 0.2146) = 4 * n * F * D * C * r by norm_num] at h
  exact h

/-- **Short time (Cottrell)**: `i(t)/(n F π r² C √(D/(π t))) → 2 · 0.8862/√π` as `t → 0⁺`. -/
theorem spec_shoup_szabo_short_time {n F D C r : ℝ} (hn : 0 < n) (hF : 0 < F) (hD : 0 < D)
    (hC : 0 < C) (hr : 0 < r) :
    Tendsto (fun t => current n F D C r t / (n * F * π * r ^ 2 * C * sqrt (D / (π * t))))
      (𝓝[>] 0) (𝓝 (2 * 0.8862 / sqrt π)) := by
  -- `s = τ^{-1/2} = r/(2√(D t)) → ∞`
  have hs : Tendsto (fun t => (4 * D * t / r ^ 2) ^ (-(0.5:ℝ))) (𝓝[>] 0) atTop := by
    have hτ : Tendsto (fun t => 4 * D * t / r ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have : Continuous (fun t : ℝ => 4 * D * t / r ^ 2) := by fun_prop
        have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have : (0:ℝ) < t := ht
        simp only [Set.mem_Ioi]; positivity
    exact (tendsto_rpow_neg_nhdsGT_zero (by norm_num)).comp hτ
  -- `g(s) = (0.7854 + 0.2146 e^{−0.7823 s})/s + 0.8862 → 0.8862`
  have hg : Tendsto (fun s : ℝ => (0.7854 + 0.2146 * exp (-0.7823 * s)) * s⁻¹ + 0.8862) atTop
      (𝓝 (0.8862)) := by
    have hb : Tendsto (fun s : ℝ => (0.7854 + 0.2146 * exp (-0.7823 * s)) * s⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ => 0.7854 + 0.2146 * exp (-0.7823 * s)) atTop
          (𝓝 (0.7854 + 0.2146 * 0)) :=
        ((tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))).const_mul
          _).const_add _
      simpa using h1.mul tendsto_inv_atTop_zero
    simpa using hb.add_const (0.8862:ℝ)
  have h := (hg.comp hs).mul_const (2 / sqrt π)
  rw [show (0.8862:ℝ) * (2 / sqrt π) = 2 * 0.8862 / sqrt π by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0:ℝ) < t := ht
  simp only [Function.comp, current]
  set τ := 4 * D * t / r ^ 2 with hτdef
  have hτpos : 0 < τ := by positivity
  have hsτ : τ ^ (-(0.5:ℝ)) = r / (2 * sqrt (D * t)) := by
    rw [rpow_neg hτpos.le, show (0.5:ℝ) = 1 / 2 by norm_num, ← sqrt_eq_rpow, hτdef,
      sqrt_div' _ (by positivity), sqrt_sq hr.le,
      show 4 * D * t = 2 ^ 2 * (D * t) by ring, sqrt_mul' _ (by positivity),
      sqrt_sq (by norm_num)]
    field_simp
  rw [hsτ]
  have hDt := sqrt_pos.mpr (mul_pos hD ht0)
  have hpi := sqrt_pos.mpr pi_pos
  have hkey : sqrt (D / (π * t)) = D / (sqrt π * sqrt (D * t)) := by
    rw [eq_div_iff (by positivity), sqrt_div' _ (by positivity), sqrt_mul' _ ht0.le,
      sqrt_mul' _ ht0.le]
    have hDD : sqrt D * sqrt D = D := mul_self_sqrt hD.le
    have hpp : sqrt π * sqrt π = π := mul_self_sqrt pi_pos.le
    have ht' := sqrt_pos.mpr ht0
    have hD' := sqrt_pos.mpr hD
    field_simp
    rw [sq_sqrt hD.le]
  rw [hkey]
  have hπ : π = sqrt π ^ 2 := (sq_sqrt pi_pos.le).symm
  generalize sqrt π = P at hπ hpi ⊢
  rw [hπ]
  field_simp
  ring

/-! ## Units -/

open Dim

/-- `n F D C r` is a current (A): (C mol⁻¹)(m² s⁻¹)(mol m⁻³)(m). -/
theorem dim_shoup_szabo : (charge * N⁻¹) * diffusivity * concentration * L = I := by dim_eq

end Stoodfast.Chemistry.ShoupSzabo

end

#print axioms Stoodfast.Chemistry.ShoupSzabo.spec_shoup_szabo_long_time
#print axioms Stoodfast.Chemistry.ShoupSzabo.spec_shoup_szabo_short_time
#print axioms Stoodfast.Chemistry.ShoupSzabo.dim_shoup_szabo
