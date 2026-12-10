/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Feasibility.Medicine

/-!
# Medicine layer · repeated intravenous dosing: accumulation and steady state

**The model.** Equal intravenous bolus doses `D` are given every `τ` into the one-compartment
model of `Stoodfast/Feasibility/Medicine.lean` (volume `V`, clearance `CL`, `k = CL/V`). The
model is linear, so the concentration a time `t ∈ [0, τ)` after the `N`-th dose is the sum of
the single-dose curves (superposition):

  `C_N(t) = Σ_{j<N} (D/V) e^{−k (t + j τ)} = (D/V) e^{−k t} (1 − e^{−N k τ})/(1 − e^{−k τ})`.

As `N → ∞` it tends to the steady state `(D/V) e^{−k t} · R` with the **accumulation factor**
`R = 1/(1 − e^{−k τ})` (a geometric series), and the area under the steady-state curve over
one dosing interval is `D/CL`, so the average steady-state concentration is `D/(CL τ)`.

## Honest status

An idealised fitted model (linear, one compartment, instantaneous doses).
Lean proves its consequences, not that patients follow it.

## Main results

* `multiDose_solves`: between doses the regimen curve obeys the one-compartment equation
  `C' = −k C`.
* `multiDose_jump`: each new dose raises the concentration by exactly `D/V`.
* `multiDose_zero`: before any dose there is no drug. Together with the two results above
  this characterises the regimen as repeated boluses into the single-dose model.
* `multiDose_closed`: the closed form (geometric sum).
* `multiDose_tendsto`: accumulation to the steady state `(D/V) e^{−k t} R`.
* `accumulation_factor_gt_one`: `R > 1`.
* `steady_auc`: the steady-state area over one interval is `D/CL`.
* `steady_average`: the average steady-state concentration is `D/(CL τ)`.

## Assumptions

`0 < V`, `0 < CL`, `0 < τ`; superposition (linearity) of the model.

## Not proved

Non-linear (saturable) elimination; irregular dosing; infusions.

## References

* M. Rowland and T. N. Tozer, *Clinical Pharmacokinetics and Pharmacodynamics*, 4th ed.
  (Lippincott Williams & Wilkins, 2011), ch. 11 (multiple-dose regimens; accumulation index;
  average plateau concentration) (chapter to check).
* M. Gibaldi and D. Perrier, *Pharmacokinetics*, 2nd ed. (Marcel Dekker, 1982), ch. 3
  (multiple dosing; the principle of superposition) (to check).
-/

noncomputable section

namespace Stoodfast.Medicine

open Real Finset Filter Topology Stoodfast.Feasibility.Medicine

/-- Concentration a time `t` after the `N`-th of `N` doses given every `τ` (superposition of
single-dose curves `conc`, Rowland & Tozer ch. 11). -/
def multiDose (D V CL τ : ℝ) (N : ℕ) (t : ℝ) : ℝ := ∑ j ∈ range N, conc D V CL (t + j * τ)

/-- Accumulation factor `R = 1/(1 − e^{−k τ})`. -/
def accumulationFactor (V CL τ : ℝ) : ℝ := 1 / (1 - exp (-(k V CL) * τ))

variable {D V CL τ : ℝ}

/-- **Before any dose** there is no drug: with `N = 0` doses the concentration is `0`. -/
theorem multiDose_zero (t : ℝ) : multiDose D V CL τ 0 t = 0 := by simp [multiDose]

/-- **Between doses** the regimen curve obeys `C' = −k C`. -/
theorem multiDose_solves (N : ℕ) (t : ℝ) :
    HasDerivAt (multiDose D V CL τ N) (-(k V CL) * multiDose D V CL τ N t) t := by
  have h : ∀ j ∈ range N, HasDerivAt (fun s => conc D V CL (s + j * τ))
      (-(k V CL) * conc D V CL (t + j * τ)) t := by
    intro j _
    have h1 := ((conc_solves D V CL).1 (t + j * τ)).comp t ((hasDerivAt_id' t).add_const (j * τ))
    have h2 : HasDerivAt (fun s => conc D V CL (s + j * τ))
        (-(CL / V) * conc D V CL (t + j * τ) * 1) t := h1
    exact h2.congr_deriv (by simp [k])
  have hs := HasDerivAt.sum h
  unfold multiDose
  rw [mul_sum]
  convert hs using 1
  funext s; simp

/-- **Each dose adds `D/V`**: just after dose `N + 1` the concentration is the value reached
at the end of the previous interval plus `D/V`. -/
theorem multiDose_jump (N : ℕ) :
    multiDose D V CL τ (N + 1) 0 = multiDose D V CL τ N τ + D / V := by
  simp only [multiDose]
  rw [sum_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, zero_add, Nat.cast_zero, zero_mul]
  congr 1
  · apply sum_congr rfl; intro j _; ring_nf
  · simp [conc]

/-- Shifting a single-dose curve by `j` intervals multiplies it by `(e^{−k s})^j`. -/
theorem conc_shift (D V CL t s : ℝ) (j : ℕ) :
    conc D V CL (t + j * s) = conc D V CL t * exp (-(k V CL) * s) ^ j := by
  simp only [conc]
  rw [← exp_nat_mul, mul_assoc, ← exp_add]
  ring_nf

/-- **Closed form** (geometric sum):
`C_N(t) = (D/V) e^{−k t} (1 − e^{−N k τ})/(1 − e^{−k τ})`. -/
theorem multiDose_closed (hk : k V CL * τ ≠ 0) (N : ℕ) (t : ℝ) :
    multiDose D V CL τ N t =
      conc D V CL t * (1 - exp (-(k V CL) * τ) ^ N) / (1 - exp (-(k V CL) * τ)) := by
  have hq : exp (-(k V CL) * τ) ≠ 1 := by
    intro h; rw [exp_eq_one_iff] at h; apply hk; linarith
  simp only [multiDose, conc_shift, ← mul_sum]
  rw [geom_sum_eq hq]
  generalize exp (-(k V CL) * τ) = E at *
  have h1 : E - 1 ≠ 0 := sub_ne_zero.mpr hq
  have h2 : 1 - E ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  field_simp
  ring

/-- `e^{−k τ} < 1` for `V, CL, τ > 0`. -/
theorem exp_neg_k_tau_lt_one (hV : 0 < V) (hCL : 0 < CL) (hτ : 0 < τ) :
    exp (-(k V CL) * τ) < 1 := by
  rw [show (1:ℝ) = exp 0 from exp_zero.symm, exp_lt_exp]
  have : 0 < k V CL := div_pos hCL hV; nlinarith

/-- **Accumulation to steady state**: as the number of doses grows, the concentration a time
`t` into the interval tends to `(D/V) e^{−k t} · R`. -/
theorem multiDose_tendsto (hV : 0 < V) (hCL : 0 < CL) (hτ : 0 < τ) (t : ℝ) :
    Tendsto (fun N => multiDose D V CL τ N t) atTop
      (𝓝 (conc D V CL t * accumulationFactor V CL τ)) := by
  have hlt := exp_neg_k_tau_lt_one hV hCL hτ
  have hk : k V CL * τ ≠ 0 := (mul_pos (div_pos hCL hV) hτ).ne'
  have hpow : Tendsto (fun N : ℕ => exp (-(k V CL) * τ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le hlt
  have := ((hpow.const_sub 1).const_mul (conc D V CL t)).div_const (1 - exp (-(k V CL) * τ))
  simp only [sub_zero, mul_one] at this
  simp only [multiDose_closed hk, accumulationFactor, mul_one_div]
  exact this

/-- The accumulation factor exceeds 1. -/
theorem accumulation_factor_gt_one (hV : 0 < V) (hCL : 0 < CL) (hτ : 0 < τ) :
    1 < accumulationFactor V CL τ := by
  have hlt := exp_neg_k_tau_lt_one hV hCL hτ
  have hp := exp_pos (-(k V CL) * τ)
  unfold accumulationFactor
  rw [lt_div_iff₀ (by linarith)]; linarith

/-- **Steady-state AUC over one dosing interval** equals the single-dose AUC, `D/CL`. -/
theorem steady_auc (hV : 0 < V) (hCL : 0 < CL) (hτ : 0 < τ) :
    ∫ t in (0:ℝ)..τ, conc D V CL t * accumulationFactor V CL τ = D / CL := by
  have hk : 0 < k V CL := div_pos hCL hV
  have hlt := exp_neg_k_tau_lt_one hV hCL hτ
  -- antiderivative of `e^{−k t}` is `−e^{−k t}/k`
  have hF : ∀ x ∈ Set.uIcc (0:ℝ) τ, HasDerivAt (fun t => -exp (-(k V CL) * t) / k V CL)
      (exp (-(k V CL) * x)) x := by
    intro x _
    have := (((hasDerivAt_id' x).const_mul (-(k V CL))).exp.neg).div_const (k V CL)
    exact this.congr_deriv (by field_simp)
  have hint : ∫ t in (0:ℝ)..τ, exp (-(k V CL) * t) =
      -exp (-(k V CL) * τ) / k V CL - -exp (-(k V CL) * 0) / k V CL :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (by apply Continuous.intervalIntegrable; fun_prop)
  simp only [conc]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, hint]
  simp only [mul_zero, exp_zero, accumulationFactor]
  generalize exp (-(k V CL) * τ) = E at *
  have h2 : 1 - E ≠ 0 := by linarith
  have hk' : k V CL ≠ 0 := hk.ne'
  simp only [k] at *
  field_simp
  ring

/-- **Average steady-state concentration** `C̄_ss = AUC_τ/τ = D/(CL τ)`. -/
theorem steady_average (hV : 0 < V) (hCL : 0 < CL) (hτ : 0 < τ) :
    (∫ t in (0:ℝ)..τ, conc D V CL t * accumulationFactor V CL τ) / τ = D / (CL * τ) := by
  rw [steady_auc hV hCL hτ, div_div]

end Stoodfast.Medicine

end

#print axioms Stoodfast.Medicine.multiDose_solves
#print axioms Stoodfast.Medicine.multiDose_jump
#print axioms Stoodfast.Medicine.multiDose_closed
#print axioms Stoodfast.Medicine.multiDose_tendsto
#print axioms Stoodfast.Medicine.steady_auc
#print axioms Stoodfast.Medicine.steady_average
