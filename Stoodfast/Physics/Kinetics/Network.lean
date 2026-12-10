/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Kinetics.MassAction
import Stoodfast.Physics.ODE.Conservation

/-!
# Physics layer · kinetics · mass-action reaction networks

`MassAction.lean` states the law of mass action for one elementary step. This file states it
for a whole network of elementary steps, with general stoichiometry, and proves the general
conservation theorem of chemical kinetics: **every vector orthogonal to all the reaction
vectors gives a conserved quantity.**

A reaction `r` consumes `ν⁻ᵢ` molecules of species `i` and produces `ν⁺ᵢ`. Under mass action
its rate is `k · ∏ᵢ cᵢ^{ν⁻ᵢ}`, and the network's rate equations are

  `cᵢ' = ∑_r (ν⁺ᵣᵢ − ν⁻ᵣᵢ) · rate_r(c)`.

If a weight vector `w` satisfies `∑ᵢ wᵢ (ν⁺ᵣᵢ − ν⁻ᵣᵢ) = 0` for every reaction (it lies in
the left kernel of the stoichiometric matrix), then `∑ᵢ wᵢ cᵢ` is constant along every
solution. Total enzyme, total substrate-derived matter and atom balances are all instances.

Sources: M. Feinberg, *Foundations of Chemical Reaction Network Theory* (Springer, 2019),
Chapters 2–3 (mass-action systems, stoichiometric subspace and conservation laws);
P. Atkins, J. de Paula and J. Keeler, *Atkins' Physical Chemistry*, 11th ed. (OUP, 2018),
Topic 17E (the rate law of an elementary step).

**Honest status.** Mass action is a model: exact for elementary steps in ideal, dilute,
well-mixed systems. What is proved is what follows from it.

## Main definitions

* `Reaction`: an elementary step with reactant and product stoichiometry and a rate constant.
* `Reaction.rate`: its mass-action rate `k ∏ cᵢ^{ν⁻ᵢ}`.
* `Reaction.change`: its net stoichiometric change `ν⁺ᵢ − ν⁻ᵢ`.
* `IsMassActionSolution`: a concentration path solving the network's rate equations.

## Main results

* `IsMassActionSolution.conserved`: every weight vector orthogonal to all reaction vectors
  gives a conserved weighted total.
* `Reaction.rate_unimolecular`, `Reaction.rate_bimolecular`: the network rate agrees with the
  single-step `massActionRate` for `A → …` and `A + B → …`.
* `reversible_isMassActionSolution`: the reversible pair `A ⇌ B` of `Reversible.lean` is an
  instance, so its conservation of matter is a corollary.
-/

noncomputable section

namespace Stoodfast.Physics.Kinetics

open Finset

/-- An elementary reaction step among the species `ι`: it consumes `reactants i` molecules of
species `i`, produces `products i`, and has rate constant `k`. -/
structure Reaction (ι : Type*) where
  /-- Reactant stoichiometric coefficients `ν⁻ᵢ`. -/
  reactants : ι → ℕ
  /-- Product stoichiometric coefficients `ν⁺ᵢ`. -/
  products : ι → ℕ
  /-- Rate constant. -/
  k : ℝ

namespace Reaction

variable {ι : Type*} [Fintype ι]

/-- **Law of mass action** for a general elementary step: `k ∏ᵢ cᵢ^{ν⁻ᵢ}`
(Atkins 11th ed., Topic 17E; Feinberg 2019, Section 2.1). -/
def rate (r : Reaction ι) (c : ι → ℝ) : ℝ := r.k * ∏ i, c i ^ r.reactants i

/-- Net stoichiometric change of species `i` in one occurrence of the step, `ν⁺ᵢ − ν⁻ᵢ`. -/
def change (r : Reaction ι) (i : ι) : ℝ := (r.products i : ℝ) - r.reactants i

variable [DecidableEq ι]

/-- A unimolecular step `A → …` has the single-step mass-action rate `k [A]`. -/
theorem rate_unimolecular (a : ι) (p : ι → ℕ) (k : ℝ) (c : ι → ℝ) :
    (⟨Pi.single a 1, p, k⟩ : Reaction ι).rate c = massActionRate k [c a] := by
  simp only [rate, massActionRate_one]
  congr 1
  rw [prod_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- A bimolecular step `A + B → …` has the single-step mass-action rate `k [A] [B]`
(also when `A = B`, where it reads `k [A]²`). -/
theorem rate_bimolecular (a b : ι) (p : ι → ℕ) (k : ℝ) (c : ι → ℝ) :
    (⟨Pi.single a 1 + Pi.single b 1, p, k⟩ : Reaction ι).rate c =
      massActionRate k [c a, c b] := by
  simp only [rate, massActionRate_two, Pi.add_apply, pow_add, prod_mul_distrib]
  congr 1
  rw [prod_eq_single a (fun x _ hx => by simp [hx]) (by simp),
    prod_eq_single b (fun x _ hx => by simp [hx]) (by simp)]
  simp

end Reaction

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ]

/-- `c` solves the mass-action rate equations of the network `net` (reactions indexed by `ρ`):
`cᵢ' = ∑_r (ν⁺ᵣᵢ − ν⁻ᵣᵢ) · rate_r(c)` for every species `i` at every time. -/
def IsMassActionSolution (net : ρ → Reaction ι) (c : ι → ℝ → ℝ) : Prop :=
  ∀ i t, HasDerivAt (c i) (∑ r, (net r).change i * (net r).rate (fun j => c j t)) t

/-- **Conservation laws of a mass-action network.** If the weights `w` are orthogonal to the
net change of every reaction (`∑ᵢ wᵢ (ν⁺ᵣᵢ − ν⁻ᵣᵢ) = 0`), then `∑ᵢ wᵢ cᵢ(t)` is the same at
all times (Feinberg 2019, Section 3.4). -/
theorem IsMassActionSolution.conserved {net : ρ → Reaction ι} {c : ι → ℝ → ℝ}
    (h : IsMassActionSolution net c) (w : ι → ℝ)
    (hw : ∀ r, ∑ i, w i * (net r).change i = 0) (t₀ t : ℝ) :
    ∑ i, w i * c i t = ∑ i, w i * c i t₀ := by
  refine Physics.ODE.sum_const_of_hasDerivAt univ w (fun i _ t => h i t) (fun t => ?_) t₀ t
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun r _ => ?_
  have := hw r
  calc ∑ i, w i * ((net r).change i * (net r).rate (fun j => c j t))
      = (∑ i, w i * (net r).change i) * (net r).rate (fun j => c j t) := by
        rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [this, zero_mul]

/-! ## Worked instance: `A ⇌ B` -/

/-- The reversible pair `A ⇌ B` as a two-reaction network on the species `Fin 2`
(`0 = A`, `1 = B`): reaction `0` is `A → B` with constant `kf`, reaction `1` is `B → A`
with constant `kr`. -/
def reversibleNet (kf kr : ℝ) : Fin 2 → Reaction (Fin 2) :=
  ![⟨Pi.single 0 1, Pi.single 1 1, kf⟩, ⟨Pi.single 1 1, Pi.single 0 1, kr⟩]

/-- The rate equations of `Reversible.lean` are exactly the mass-action equations of
`reversibleNet`. -/
theorem reversible_isMassActionSolution {kf kr : ℝ} {A B : ℝ → ℝ}
    (hA : ∀ t, HasDerivAt A (-(massActionRate kf [A t]) + massActionRate kr [B t]) t)
    (hB : ∀ t, HasDerivAt B (massActionRate kf [A t] - massActionRate kr [B t]) t) :
    IsMassActionSolution (reversibleNet kf kr) ![A, B] := by
  rw [IsMassActionSolution, Fin.forall_fin_two]
  refine ⟨fun t => ?_, fun t => ?_⟩
  · refine (hA t).congr_deriv ?_
    simp [Fin.sum_univ_two, reversibleNet, Reaction.change, Reaction.rate, Fin.prod_univ_two]
  · refine (hB t).congr_deriv ?_
    simp [Fin.sum_univ_two, reversibleNet, Reaction.change, Reaction.rate, Fin.prod_univ_two]
    ring

/-- `A + B` is conserved by `A ⇌ B`: the weight vector `(1, 1)` is orthogonal to both reaction
vectors `(−1, 1)` and `(1, −1)`. -/
theorem reversible_conserved {kf kr : ℝ} {A B : ℝ → ℝ}
    (hA : ∀ t, HasDerivAt A (-(massActionRate kf [A t]) + massActionRate kr [B t]) t)
    (hB : ∀ t, HasDerivAt B (massActionRate kf [A t] - massActionRate kr [B t]) t)
    (t₀ t : ℝ) : A t + B t = A t₀ + B t₀ := by
  have := (reversible_isMassActionSolution hA hB).conserved (fun _ => 1)
    (fun r => by fin_cases r <;> simp [Fin.sum_univ_two, reversibleNet, Reaction.change]) t₀ t
  simpa [Fin.sum_univ_two] using this

end Stoodfast.Physics.Kinetics

end

#print axioms Stoodfast.Physics.Kinetics.IsMassActionSolution.conserved
#print axioms Stoodfast.Physics.Kinetics.reversible_conserved
