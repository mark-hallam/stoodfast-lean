/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Kinetics.MassAction

/-!
# Medicine: one-compartment pharmacokinetics after an intravenous bolus

**What the formula says.** After a single dose `D` of a drug injected all at once into a
vein, the simplest model treats the body as one well-mixed compartment of (apparent)
volume `V` from which the drug is cleared at clearance `CL` (volume of blood cleared per
unit time). The plasma concentration then falls exponentially,

  `C(t) = (D / V) · exp(-(CL / V) · t)`,

with elimination rate constant `k = CL / V`, half-life `t½ = ln 2 / k`, and area under the
concentration–time curve `AUC = ∫₀^∞ C(t) dt = D / CL`.

## References

Definitions and results as used here:

* M. Rowland and T. N. Tozer, *Clinical Pharmacokinetics and Pharmacodynamics*, 4th ed.
  (Lippincott Williams & Wilkins, 2011), Chapter 3 (intravenous dose; clearance,
  volume of distribution, half-life, AUC = Dose / CL).
* M. Gibaldi and D. Perrier, *Pharmacokinetics*, 2nd ed. (Marcel Dekker, 1982), Chapter 1
  (one-compartment model, Eqs. 1.1–1.20).

## Honest status

This is a *fitted model*, not a law derivable from first principles:
real bodies are not one well-mixed tank, and `V` and `CL` are fitted to data. So Lean
cannot prove the model is *true of patients*. What Lean proves here is that the model is
internally consistent and that the textbook formulas follow exactly from its definition.

## Main results

* `conc_solves`: the stated `C(t)` solves the model's differential equation
  `V · dC/dt = -CL · C` with `C(0) = D / V`.
* `conc_unique`: it is the *only* differentiable solution (so the formula is not one
  guess among many).
* `conc_half_life`: the concentration halves every `ln 2 / k`.
* `auc_eq`: the area under the curve is exactly `D / CL`.
* `mass_balance`: the total amount eliminated over all time, `∫₀^∞ CL · C(t) dt`,
  equals the dose: no drug is created or lost by the model.
* `dim_k`, `dim_kt`, `dim_auc`: units; the rate constant has dimension 1/time, the
  exponent `k t` is dimensionless, and `D / CL` has the dimension of an AUC
  (concentration × time).

## Assumptions

Modelling assumptions appear as definitions and hypotheses (`0 < V`, `0 < CL`), never as
axioms.
-/

noncomputable section

namespace Stoodfast.Feasibility.Medicine

open Real MeasureTheory Set Filter

/-- The one-compartment intravenous-bolus model (Rowland & Tozer, 4th ed., Ch. 3):
the drug amount in the body is `V · C`, and it is removed at rate `CL · C`. A function
`C` *solves the model* if `V · C'(t) = -CL · C(t)` for all `t` and `C(0) = D / V`. -/
def SolvesModel (D V CL : ℝ) (C : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt C (-(CL / V) * C t) t) ∧ C 0 = D / V

/-- Elimination rate constant `k = CL / V` (Rowland & Tozer, Ch. 3). -/
def k (V CL : ℝ) : ℝ := CL / V

/-- The stated concentration–time curve `C(t) = (D/V) · exp(-k t)`. -/
def conc (D V CL : ℝ) (t : ℝ) : ℝ := D / V * exp (-(k V CL) * t)

/-- Half-life `t½ = ln 2 / k`. -/
def halfLife (V CL : ℝ) : ℝ := log 2 / k V CL

/-- **The stated curve solves the model.** -/
theorem conc_solves (D V CL : ℝ) : SolvesModel D V CL (conc D V CL) := by
  refine ⟨fun t => ?_, by simp [conc]⟩
  have h : HasDerivAt (conc D V CL) (D / V * (exp (-(k V CL) * t) * (-(k V CL) * 1))) t := by
    unfold conc
    exact ((hasDerivAt_id' t).const_mul (-(k V CL))).exp.const_mul (D / V)
  convert h using 1
  simp only [conc, k]; ring

/-- **Uniqueness.** Any solution of the model equals the stated curve at every time. -/
theorem conc_unique (D V CL : ℝ) (C : ℝ → ℝ) (hC : SolvesModel D V CL C) :
    C = conc D V CL := by
  obtain ⟨hd, h0⟩ := hC
  -- `g t = C t · exp(k t)` has zero derivative, hence is constant.
  set a := CL / V
  have hg : ∀ t, HasDerivAt (fun s => C s * exp (a * s)) 0 t := by
    intro t
    have h2 : HasDerivAt (fun s => exp (a * s)) (exp (a * t) * (a * 1)) t :=
      ((hasDerivAt_id' t).const_mul a).exp
    have h1 : HasDerivAt (fun s => C s * exp (a * s))
        (-a * C t * exp (a * t) + C t * (exp (a * t) * (a * 1))) t := (hd t).mul h2
    convert h1 using 1
    ring
  have hconst : ∀ t, C t * exp (a * t) = C 0 * exp (a * 0) := by
    intro t
    exact is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
      (fun s => (hg s).deriv) t 0
  funext t
  have h3 := hconst t
  simp only [mul_zero, exp_zero, mul_one, h0] at h3
  have h4 : C t = D / V * exp (-(a * t)) := by
    rw [← h3, mul_assoc, ← exp_add]; simp
  rw [h4]
  simp only [conc, k, a]
  ring_nf

/-- **Half-life.** Every `ln 2 / k`, the concentration halves (for `k ≠ 0`). -/
theorem conc_half_life (D V CL t : ℝ) (hk : k V CL ≠ 0) :
    conc D V CL (t + halfLife V CL) = conc D V CL t / 2 := by
  simp only [conc, halfLife]
  rw [show -(k V CL) * (t + log 2 / k V CL) = -(k V CL) * t + -log 2 by field_simp; ring,
    exp_add, exp_neg, exp_log (by norm_num : (0:ℝ) < 2)]
  ring

/-- **Area under the curve.** `∫₀^∞ C(t) dt = D / CL` (Rowland & Tozer, Ch. 3:
"AUC = Dose / CL"). -/
theorem auc_eq (D V CL : ℝ) (hV : 0 < V) (hCL : 0 < CL) :
    ∫ t in Ioi (0:ℝ), conc D V CL t = D / CL := by
  have hk : -(k V CL) < 0 := by simp only [k, neg_lt_zero]; positivity
  simp only [conc]
  rw [integral_const_mul, integral_exp_mul_Ioi hk 0]
  simp [k]
  field_simp

/-- **Mass balance.** The total amount eliminated over all time equals the dose. -/
theorem mass_balance (D V CL : ℝ) (hV : 0 < V) (hCL : 0 < CL) :
    ∫ t in Ioi (0:ℝ), CL * conc D V CL t = D := by
  rw [integral_const_mul, auc_eq D V CL hV hCL]
  field_simp

/-! ## The same result through the chemistry layer

Elimination at a rate proportional to the amount present is a first-order step in the sense
of chemical kinetics. So the drug amount `V · C` is an instance of the chemistry layer's
`FirstOrderDecay`, and the concentration curve follows from the layer's uniqueness theorem
with no new calculus. This tests the layered design: medicine reuses chemistry. -/

/-- The drug amount in the body, `V · C(t)`, is a first-order decay (chemistry layer) with
rate constant `k = CL / V` and initial amount `D`. -/
theorem amount_firstOrder (D V CL : ℝ) (C : ℝ → ℝ) (hV : V ≠ 0) (hC : SolvesModel D V CL C) :
    Stoodfast.Physics.Kinetics.FirstOrderDecay (k V CL) D (fun t => V * C t) := by
  obtain ⟨hd, h0⟩ := hC
  refine ⟨fun t => ?_, by simp only [h0]; field_simp⟩
  have h := (hd t).const_mul V
  convert h using 1
  simp only [Stoodfast.Physics.Kinetics.massActionRate_one, k]
  field_simp

/-- The concentration curve, obtained from the chemistry layer's first-order theorem. -/
theorem conc_via_chemistry (D V CL : ℝ) (C : ℝ → ℝ) (hV : V ≠ 0)
    (hC : SolvesModel D V CL C) (t : ℝ) : C t = conc D V CL t := by
  have h := Stoodfast.Physics.Kinetics.firstOrder_unique (k V CL) D _
    (amount_firstOrder D V CL C hV hC) t
  have h' : C t = D * exp (-k V CL * t) / V := by
    rw [← h]; field_simp
  rw [h']; simp only [conc]; ring

/-! ## Units -/

open Dim

/-- Dimension of a dose (an amount of drug, as mass). -/ abbrev dimDose : Dim := M
/-- Dimension of the volume of distribution. -/ abbrev dimV : Dim := volume
/-- Dimension of clearance (volume per time). -/ abbrev dimCL : Dim := volume * T⁻¹
/-- Dimension of a (mass) concentration. -/ abbrev dimC : Dim := M * volume⁻¹

/-- `k = CL / V` has dimension 1/time. -/
theorem dim_k : dimCL / dimV = T⁻¹ := by dim_eq
/-- The exponent `k · t` is dimensionless. -/
theorem dim_kt : (dimCL / dimV) * T = 1 := by dim_eq
/-- The initial concentration `D / V` is a concentration. -/
theorem dim_c0 : dimDose / dimV = dimC := by dim_eq
/-- `D / CL` has the dimension of an AUC: concentration × time. -/
theorem dim_auc : dimDose / dimCL = dimC * T := by dim_eq

end Stoodfast.Feasibility.Medicine

end

#print axioms Stoodfast.Feasibility.Medicine.conc_solves
#print axioms Stoodfast.Feasibility.Medicine.conc_unique
#print axioms Stoodfast.Feasibility.Medicine.conc_half_life
#print axioms Stoodfast.Feasibility.Medicine.auc_eq
#print axioms Stoodfast.Feasibility.Medicine.mass_balance
#print axioms Stoodfast.Feasibility.Medicine.dim_auc
#print axioms Stoodfast.Feasibility.Medicine.conc_via_chemistry
