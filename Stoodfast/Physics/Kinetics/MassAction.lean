/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Constants

/-!
# Physics layer · kinetics · the law of mass action

This file belongs to the **physics layer** (kinetics). It is written once and reused by the
layers above it (biochemistry, medicine, materials).

**The law of mass action.** The rate of an *elementary* reaction step is a rate constant
times the product of the concentrations of the species that meet in that step:
`rate = k · [A] · [B] · ...`.

Sources:
* P. Atkins, J. de Paula and J. Keeler, *Atkins' Physical Chemistry*, 11th ed. (OUP, 2018),
  Topic 17A (rates of reaction, rate laws) and Topic 17E (elementary reactions: the rate law
  of an elementary step follows from its molecularity).
* IUPAC, *Compendium of Chemical Terminology* (the "Gold Book"), entries "rate of reaction"
  and "order of reaction".

**Honest status.** Mass action is exact for elementary steps in ideal dilute, well-mixed
systems; it is a model otherwise. Lean proves what follows from it, not that a given real
reaction is elementary.

## Main results

* `firstOrder_solves`, `firstOrder_unique`: a species consumed by one first-order step
  decays as `A(t) = A₀ · exp(−k t)`, and that is the only solution.
* `firstOrder_halfLife`: it halves every `ln 2 / k`.
* `dim_firstOrder_k`, `dim_secondOrder_k`: units of first- and second-order rate constants.
-/

noncomputable section

namespace Stoodfast.Physics.Kinetics

open Real

/-- **Law of mass action** for an elementary step: rate constant times the product of the
reactant concentrations (Atkins 11th ed., Topic 17E). `[a]` is a unimolecular step,
`[a, b]` a bimolecular one. -/
def massActionRate (k : ℝ) (concs : List ℝ) : ℝ := k * concs.prod

/-- Mass-action rate of a unimolecular step: `k · a`. -/
@[simp] theorem massActionRate_one (k a : ℝ) : massActionRate k [a] = k * a := by
  simp [massActionRate]

/-- Mass-action rate of a bimolecular step: `k · (a · b)`. -/
@[simp] theorem massActionRate_two (k a b : ℝ) : massActionRate k [a, b] = k * (a * b) := by
  simp [massActionRate]

/-- A species `A` consumed by a single first-order (unimolecular) step `A → products`:
`dA/dt = −rate = −k·A`, starting from `A(0) = A₀`. -/
def FirstOrderDecay (k A₀ : ℝ) (A : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt A (-(massActionRate k [A t])) t) ∧ A 0 = A₀

/-- The exponential solves first-order decay. -/
theorem firstOrder_solves (k A₀ : ℝ) : FirstOrderDecay k A₀ (fun t => A₀ * exp (-k * t)) := by
  refine ⟨fun t => ?_, by simp⟩
  have h : HasDerivAt (fun t => A₀ * exp (-k * t)) (A₀ * (exp (-k * t) * (-k * 1))) t :=
    ((hasDerivAt_id' t).const_mul (-k)).exp.const_mul A₀
  convert h using 1
  simp only [massActionRate_one]; ring

/-- **First-order decay has exactly one solution**, `A(t) = A₀ · exp(−k t)`. -/
theorem firstOrder_unique (k A₀ : ℝ) (A : ℝ → ℝ) (hA : FirstOrderDecay k A₀ A) (t : ℝ) :
    A t = A₀ * exp (-k * t) := by
  obtain ⟨hd, h0⟩ := hA
  have hg : ∀ s, HasDerivAt (fun s => A s * exp (k * s)) 0 s := by
    intro s
    have h2 : HasDerivAt (fun s => exp (k * s)) (exp (k * s) * (k * 1)) s :=
      ((hasDerivAt_id' s).const_mul k).exp
    have h1 := (hd s).mul h2
    convert h1 using 1
    simp only [massActionRate_one]; ring
  have hc : A t * exp (k * t) = A 0 * exp (k * 0) :=
    is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  simp only [mul_zero, exp_zero, mul_one, h0] at hc
  rw [← hc, mul_assoc, ← exp_add]
  simp

/-- The amount halves every `ln 2 / k`. -/
theorem firstOrder_halfLife (k A₀ t : ℝ) (hk : k ≠ 0) :
    A₀ * exp (-k * (t + log 2 / k)) = A₀ * exp (-k * t) / 2 := by
  rw [show -k * (t + log 2 / k) = -k * t + -log 2 by field_simp; ring, exp_add, exp_neg,
    exp_log (by norm_num : (0:ℝ) < 2)]
  ring

/-! ## Units -/

open Dim

/-- A reaction rate is concentration per time. -/
abbrev dimRate : Dim := concentration * T⁻¹

/-- A first-order rate constant has dimension 1/time. -/
theorem dim_firstOrder_k : dimRate / concentration = T⁻¹ := by dim_eq

/-- A second-order rate constant has dimension 1/(concentration · time). -/
theorem dim_secondOrder_k :
    dimRate / (concentration * concentration) = concentration⁻¹ * T⁻¹ := by dim_eq

end Stoodfast.Physics.Kinetics

end

#print axioms Stoodfast.Physics.Kinetics.firstOrder_unique
