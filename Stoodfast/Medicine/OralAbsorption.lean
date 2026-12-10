/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Kinetics.Consecutive

/-!
# Medicine layer · oral dosing: one compartment with first-order absorption (Bateman function)

**The model.** A fraction `F` (bioavailability) of an oral dose `D` reaches an absorption
site (the gut) and is absorbed into one well-mixed compartment of volume `V` by first-order
kinetics (rate constant `k_a`), from which it is eliminated with clearance `CL`
(`k = CL/V`):

  `A_g' = −k_a A_g`,  `V C' = k_a A_g − CL · C`,  `A_g(0) = F D`, `C(0) = 0`.

This is exactly the physics layer's consecutive first-order scheme `A → B → C`
(`Stoodfast/Physics/Kinetics/Consecutive.lean`) with `A = A_g`, `B = V C` (drug in the body),
the third species the drug already eliminated, `k₁ = k_a`, `k₂ = k`. So nothing is re-derived
here: the solution, its uniqueness, the peak and the area are the kinetics theorems read in
pharmacokinetic units. For `k_a ≠ k` (the Bateman function)

  `C(t) = F D k_a / (V (k_a − k)) · (e^{−k t} − e^{−k_a t})`,
  `t_max = ln(k_a/k)/(k_a − k)`,  `AUC = ∫₀^∞ C dt = F D / CL`.

## Honest status

A fitted, idealised model (first-order absorption, one well-mixed
compartment, linear elimination). Lean proves the model's consequences, not that patients
follow it.

## Main results

* `oral_to_consecutive`: the oral model *is* a consecutive first-order system.
* `oral_unique`: every solution has `C(t) = bateman …`.
* `oral_solves`: the Bateman function solves the model.
* `oral_tmax`: the peak time is `ln(k_a/k)/(k_a − k)`.
* `oral_le_peak`: it is the global maximum.
* `oral_cmax`: `C_max = (F D/V) (k_a/k)^{k/(k − k_a)}`.
* `oral_auc`: `AUC = F D / CL`.

## Assumptions

The model above with `0 < k_a`, `0 < V`, `0 < CL`, `k_a ≠ CL/V`.

## Not proved

Flip-flop identification from data; lag times; non-linear absorption;
the case `k_a = k` (treated only as a limit in the kinetics file).

## References

* M. Rowland and T. N. Tozer, *Clinical Pharmacokinetics and Pharmacodynamics*, 4th ed.
  (Lippincott Williams & Wilkins, 2011), ch. 6 (extravascular dose; first-order absorption;
  `t_max`, `C_max`, `AUC = F · Dose / CL`) (chapter to check).
* M. Gibaldi and D. Perrier, *Pharmacokinetics*, 2nd ed. (Marcel Dekker, 1982), ch. 1
  (one-compartment model with first-order absorption) (equation numbers to check).
* H. Bateman, *Proc. Cambridge Philos. Soc.* 15, 423 (1910).
-/

noncomputable section

namespace Stoodfast.Medicine

open Real MeasureTheory Set Stoodfast.Physics.Kinetics

/-- The oral one-compartment model with first-order absorption (Rowland & Tozer, ch. 6):
`A_g` is the amount at the absorption site, `C` the plasma concentration. -/
def OralModel (F D V CL ka : ℝ) (Ag C : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt Ag (-(ka * Ag t)) t) ∧
  (∀ t, HasDerivAt (fun s => V * C s) (ka * Ag t - CL * C t) t) ∧
  Ag 0 = F * D ∧ C 0 = 0

/-- The Bateman function `C(t) = F D k_a/(V (k_a − k)) (e^{−k t} − e^{−k_a t})`, `k = CL/V`. -/
def bateman (F D V CL ka t : ℝ) : ℝ :=
  F * D * ka / (V * (ka - CL / V)) * (exp (-(CL / V) * t) - exp (-ka * t))

variable {F D V CL ka : ℝ}

/-- **The oral model is a consecutive first-order system** `A_g → (V C) → eliminated`, with
`k₁ = k_a`, `k₂ = CL/V` and initial amount `F D`. -/
theorem oral_to_consecutive (hV : V ≠ 0) {Ag C : ℝ → ℝ} (h : OralModel F D V CL ka Ag C) :
    Consecutive ka (CL / V) (F * D) Ag (fun s => V * C s)
      (fun s => F * D - Ag s - V * C s) := by
  obtain ⟨hA, hC, hA0, hC0⟩ := h
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, hA0, by simp [hC0], by simp [hA0, hC0]⟩
  · exact (hA t).congr_deriv (by simp)
  · exact (hC t).congr_deriv (by simp only [massActionRate_one]; field_simp)
  · refine (((hA t).const_sub (F * D)).sub (hC t)).congr_deriv ?_
    simp only [massActionRate_one]; field_simp; ring

/-- The kinetics layer's intermediate amount `consB`, divided by `V`, is the Bateman
function. -/
theorem consB_eq_bateman (hV : V ≠ 0) (t : ℝ) :
    consB ka (CL / V) (F * D) t / V = bateman F D V CL ka t := by
  simp only [consB, bateman]
  have h1 : CL / V - ka = -(ka - CL / V) := by ring
  rw [h1]
  by_cases hk : ka - CL / V = 0
  · simp [hk]
  · field_simp; ring

/-- **Uniqueness.** Every solution of the oral model has the Bateman concentration curve. -/
theorem oral_unique (hV : V ≠ 0) (hk : ka ≠ CL / V) {Ag C : ℝ → ℝ}
    (h : OralModel F D V CL ka Ag C) (t : ℝ) : C t = bateman F D V CL ka t := by
  have := (consecutive_unique hk (oral_to_consecutive hV h) t).2.1
  rw [← consB_eq_bateman hV, ← this]
  field_simp

/-- **Existence.** The Bateman function (with gut amount `F D e^{−k_a t}`) solves the model. -/
theorem oral_solves (hV : V ≠ 0) (hk : ka ≠ CL / V) :
    OralModel F D V CL ka (consA ka (F * D)) (bateman F D V CL ka) := by
  obtain ⟨hA, hB, -, hA0, hB0, -⟩ := consecutive_solves (F * D) hk
  have hfun : (fun s => V * bateman F D V CL ka s) = consB ka (CL / V) (F * D) := by
    funext s; rw [← consB_eq_bateman hV]; field_simp
  refine ⟨fun t => (hA t).congr_deriv (by simp), fun t => ?_, hA0, ?_⟩
  · rw [hfun]
    refine (hB t).congr_deriv ?_
    simp only [massActionRate_one]
    rw [← consB_eq_bateman hV]
    field_simp
  · rw [← consB_eq_bateman hV, hB0, zero_div]

/-- **Time of the peak**: `t_max = ln(k_a/k)/(k_a − k)` (the kinetics file's
`ln(k₂/k₁)/(k₂ − k₁)` with `k₁ = k_a`, `k₂ = k`). -/
theorem oral_tmax (hka : 0 < ka) (hk : 0 < CL / V) :
    consTmax ka (CL / V) = log (ka / (CL / V)) / (ka - CL / V) := by
  rw [consTmax, log_div hk.ne' hka.ne', log_div hka.ne' hk.ne']
  rw [show CL / V - ka = -(ka - CL / V) by ring, div_neg, ← neg_div]
  ring_nf

/-- **The peak is the global maximum** of the concentration curve. -/
theorem oral_le_peak (hV : 0 < V) (hka : 0 < ka) (hk0 : 0 < CL / V) (hk : ka ≠ CL / V)
    (hFD : 0 ≤ F * D) (t : ℝ) :
    bateman F D V CL ka t ≤ bateman F D V CL ka (consTmax ka (CL / V)) := by
  rw [← consB_eq_bateman hV.ne', ← consB_eq_bateman hV.ne']
  exact div_le_div_of_nonneg_right (consB_le_peak hka hk0 hk hFD t) hV.le

/-- **Peak concentration**: `C_max = (F D / V) (k_a/k)^{k/(k − k_a)}`. -/
theorem oral_cmax (hV : 0 < V) (hka : 0 < ka) (hk0 : 0 < CL / V) (hk : ka ≠ CL / V) :
    bateman F D V CL ka (consTmax ka (CL / V)) =
      F * D / V * (ka / (CL / V)) ^ ((CL / V) / (CL / V - ka)) := by
  rw [← consB_eq_bateman hV.ne', consB_peak_value _ hka hk0 hk]
  ring

/-- **AUC = F · Dose / CL** for oral dosing. -/
theorem oral_auc (hV : 0 < V) (hCL : 0 < CL) (hka : 0 < ka) (hk : ka ≠ CL / V) :
    ∫ t in Ioi (0:ℝ), bateman F D V CL ka t = F * D / CL := by
  have hfun : (fun t => bateman F D V CL ka t) = fun t => consB ka (CL / V) (F * D) t / V := by
    funext t; rw [consB_eq_bateman hV.ne']
  rw [hfun, integral_div, consB_integral _ hka (div_pos hCL hV) hk]
  field_simp

end Stoodfast.Medicine

end

#print axioms Stoodfast.Medicine.oral_to_consecutive
#print axioms Stoodfast.Medicine.oral_unique
#print axioms Stoodfast.Medicine.oral_solves
#print axioms Stoodfast.Medicine.oral_tmax
#print axioms Stoodfast.Medicine.oral_le_peak
#print axioms Stoodfast.Medicine.oral_cmax
#print axioms Stoodfast.Medicine.oral_auc
