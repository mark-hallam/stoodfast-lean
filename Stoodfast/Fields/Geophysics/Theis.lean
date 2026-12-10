/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · geophysics · Theis well drawdown: the Cooper–Jacob late-time limit

**The formula.** For a well pumping at a constant rate `Q` from a confined aquifer of
transmissivity `T` and storativity `S`, the drawdown at distance `r` and time `t` is
(C. V. Theis, *Trans. AGU* 16 (1935) 519)

  `s = Q/(4π T) · W(u)`,  `u = r² S/(4 T t)`,

with the well function written in the spec as
`W(u) = −γ − ln u + ∫₀¹ (1 − e^{−u x})/x dx` (`γ` the Euler–Mascheroni constant; this is the
standard series/integral form of the exponential integral `E₁(u)`).

## Main results

* `wellCorrection_abs_le`: the integral term satisfies `|∫₀¹ (1 − e^{−u x})/x dx| ≤ u` for
  `u ≥ 0`.
* `theis_cooperJacob` (limit): as `t → ∞` (so `u → 0⁺`) the drawdown minus the Cooper–Jacob
  logarithm `Q/(4πT)(−γ − ln u)` tends to `0`
  (H. H. Cooper and C. E. Jacob, *Trans. AGU* 27 (1946) 526).

## Not proved

That the Theis expression solves the radial groundwater-flow equation
`S ∂s/∂t = T (1/r) ∂/∂r (r ∂s/∂r)` with the well boundary condition (the diffusion PDE is not
formalised); that the integral form equals `E₁`.
-/

noncomputable section

namespace Stoodfast.Fields.Geophysics.Theis

open Real Set Filter Topology intervalIntegral

/-- The integral term `∫₀¹ (1 − e^{−u x})/x dx` of the well function. -/
def wellCorrection (u : ℝ) : ℝ := ∫ x in (0:ℝ)..1, (1 - exp (-(u * x))) / x

/-- Spec `theis-well-drawdown`. -/
def theisDrawdown (Q T S r t : ℝ) : ℝ :=
  Q / (4 * π * T) * (-eulerMascheroniConstant - log (r ^ 2 * S / (4 * T * t)) +
    wellCorrection (r ^ 2 * S / (4 * T * t)))

/-- The Cooper–Jacob approximation `Q/(4πT)(−γ − ln u)`. -/
def cooperJacob (Q T S r t : ℝ) : ℝ :=
  Q / (4 * π * T) * (-eulerMascheroniConstant - log (r ^ 2 * S / (4 * T * t)))

/-- `|∫₀¹ (1 − e^{−u x})/x dx| ≤ u` for `u ≥ 0`, since `0 ≤ 1 − e^{−u x} ≤ u x`. -/
theorem wellCorrection_abs_le {u : ℝ} (hu : 0 ≤ u) : |wellCorrection u| ≤ u := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := u)
    (f := fun x => (1 - exp (-(u * x))) / x) (fun x hx => by
      rw [uIoc_of_le zero_le_one] at hx
      have hx0 : 0 < x := hx.1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
      have h1 : 0 ≤ 1 - exp (-(u * x)) := by
        rw [sub_nonneg]; exact exp_le_one_iff.2 (by nlinarith)
      have h2 : 1 - exp (-(u * x)) ≤ u * x := by
        have := add_one_le_exp (-(u * x)); linarith
      rw [abs_of_nonneg h1]; linarith)
  simpa [wellCorrection] using h

/-- **Late-time (Cooper–Jacob) limit.** For `Q, T, S, r > 0`,
`s(t) − Q/(4πT)(−γ − ln u) → 0` as `t → ∞`. -/
theorem theis_cooperJacob {Q T S r : ℝ} (hT : 0 < T) (hS : 0 < S) (hr : 0 < r) :
    Tendsto (fun t => theisDrawdown Q T S r t - cooperJacob Q T S r t) atTop (𝓝 0) := by
  have hu : Tendsto (fun t : ℝ => r ^ 2 * S / (4 * T * t)) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (r ^ 2 * S / (4 * T))
    rw [mul_zero] at this
    apply this.congr'
    filter_upwards [eventually_gt_atTop 0] with t ht
    field_simp
  have hc : Tendsto (fun t => wellCorrection (r ^ 2 * S / (4 * T * t))) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hu
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact wellCorrection_abs_le (by positivity)
  have := hc.const_mul (Q / (4 * π * T))
  rw [mul_zero] at this
  apply this.congr'
  filter_upwards with t
  unfold theisDrawdown cooperJacob
  ring

end Stoodfast.Fields.Geophysics.Theis

end

#print axioms Stoodfast.Fields.Geophysics.Theis.wellCorrection_abs_le
#print axioms Stoodfast.Fields.Geophysics.Theis.theis_cooperJacob
