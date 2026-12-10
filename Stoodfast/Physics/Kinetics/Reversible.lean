/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Kinetics.MassAction
import Stoodfast.Physics.Kinetics.ForwardUniqueness

/-!
# Physics layer · kinetics · reversible first-order reaction `A ⇌ B`

Two elementary first-order steps, `A → B` with rate constant `k_f` and `B → A` with rate
constant `k_r`. By the law of mass action (`massActionRate`, `MassAction.lean`)

  `dA/dt = −k_f A + k_r B`,   `dB/dt = k_f A − k_r B`.

Sources:
* P. Atkins, J. de Paula and J. Keeler, *Atkins' Physical Chemistry*, 11th ed. (OUP, 2018),
  Topic 17F ("Reactions approaching equilibrium": first-order reactions approaching
  equilibrium, and `K = k_f / k_r`) (topic letter to check).
* K. A. Connors, *Chemical Kinetics* (VCH, 1990), ch. 3 (reversible reactions) (to check).

## Main results

* `reversible_total`: the total `A + B` is conserved (derived from the two rate equations).
* `reversible_solves`, `reversible_unique`: the explicit solution
  `A(t) = A_eq + (A₀ − A_eq) e^{−(k_f + k_r) t}`, `B = A₀ + B₀ − A`, with
  `A_eq = k_r (A₀ + B₀)/(k_f + k_r)`, exists and is the only solution. Uniqueness reuses
  `firstOrder_unique` for the deviation `A − A_eq`, which decays with rate constant
  `k_f + k_r`.
* `reversible_tendsto_A`, `reversible_tendsto_B`: approach to equilibrium as `t → ∞`.
* `detailed_balance`, `equilibrium_constant`: at equilibrium the forward and reverse rates
  are equal, `k_f A_eq = k_r B_eq`, so `B_eq / A_eq = k_f / k_r` (the equilibrium constant is
  the ratio of the rate constants).

## Assumptions

Both steps are elementary and obey mass action (ideal, dilute, well mixed, isothermal).

## Not proved

That a real reaction is elementary.
-/

noncomputable section

namespace Stoodfast.Physics.Kinetics

open Real Filter Topology

/-- The reversible first-order system `A ⇌ B` (mass-action rates, Atkins Topic 17F). -/
def ReversibleFirstOrder (kf kr A₀ B₀ : ℝ) (A B : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt A (-(massActionRate kf [A t]) + massActionRate kr [B t]) t) ∧
  (∀ t, HasDerivAt B (massActionRate kf [A t] - massActionRate kr [B t]) t) ∧
  A 0 = A₀ ∧ B 0 = B₀

/-- Equilibrium amount of `A`: `A_eq = k_r (A₀ + B₀)/(k_f + k_r)`. -/
def eqA (kf kr A₀ B₀ : ℝ) : ℝ := kr * (A₀ + B₀) / (kf + kr)

/-- Equilibrium amount of `B`: `B_eq = k_f (A₀ + B₀)/(k_f + k_r)`. -/
def eqB (kf kr A₀ B₀ : ℝ) : ℝ := kf * (A₀ + B₀) / (kf + kr)

/-- The explicit solution for `A`. -/
def revA (kf kr A₀ B₀ : ℝ) (t : ℝ) : ℝ :=
  eqA kf kr A₀ B₀ + (A₀ - eqA kf kr A₀ B₀) * exp (-(kf + kr) * t)

/-- The explicit solution for `B`. -/
def revB (kf kr A₀ B₀ : ℝ) (t : ℝ) : ℝ := (A₀ + B₀) - revA kf kr A₀ B₀ t

/-- The equilibrium amounts add up to the total: `A_eq + B_eq = A₀ + B₀`. -/
theorem eqA_add_eqB (kf kr A₀ B₀ : ℝ) (hk : kf + kr ≠ 0) :
    eqA kf kr A₀ B₀ + eqB kf kr A₀ B₀ = A₀ + B₀ := by
  unfold eqA eqB; field_simp; ring

/-- **Conservation of matter**, derived from the two rate equations: `A + B` is constant. -/
theorem reversible_total {kf kr A₀ B₀ : ℝ} {A B : ℝ → ℝ}
    (h : ReversibleFirstOrder kf kr A₀ B₀ A B) (t : ℝ) : A t + B t = A₀ + B₀ := by
  obtain ⟨hA, hB, hA0, hB0⟩ := h
  have hd : ∀ s, HasDerivAt (fun s => A s + B s) 0 s := by
    intro s
    convert (hA s).add (hB s) using 1
    simp only [massActionRate_one]; ring
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simpa [hA0, hB0] using this

/-- **Existence.** The explicit pair solves the reversible system. -/
theorem reversible_solves (kf kr A₀ B₀ : ℝ) (hk : kf + kr ≠ 0) :
    ReversibleFirstOrder kf kr A₀ B₀ (revA kf kr A₀ B₀) (revB kf kr A₀ B₀) := by
  have hdA : ∀ t, HasDerivAt (revA kf kr A₀ B₀)
      ((A₀ - eqA kf kr A₀ B₀) * (exp (-(kf + kr) * t) * (-(kf + kr) * 1))) t := fun t =>
    (((hasDerivAt_id' t).const_mul (-(kf + kr))).exp.const_mul _).const_add _
  have key : ∀ t, (A₀ - eqA kf kr A₀ B₀) * (exp (-(kf + kr) * t) * (-(kf + kr) * 1)) =
      -(massActionRate kf [revA kf kr A₀ B₀ t]) + massActionRate kr [revB kf kr A₀ B₀ t] := by
    intro t
    simp only [massActionRate_one, revB, revA, eqA]
    field_simp
    ring
  refine ⟨fun t => (key t) ▸ hdA t, fun t => ?_, ?_, ?_⟩
  · have := (hdA t).const_sub (A₀ + B₀)
    rw [key t] at this
    convert this using 1
    · rfl
    · simp only [massActionRate_one]; ring
  · simp [revA]
  · simp [revB, revA]

/-- **Uniqueness.** Every solution of the reversible system is the explicit one. -/
theorem reversible_unique {kf kr A₀ B₀ : ℝ} {A B : ℝ → ℝ} (hk : kf + kr ≠ 0)
    (h : ReversibleFirstOrder kf kr A₀ B₀ A B) (t : ℝ) :
    A t = revA kf kr A₀ B₀ t ∧ B t = revB kf kr A₀ B₀ t := by
  have htot := reversible_total h
  obtain ⟨hA, -, hA0, -⟩ := h
  have hdec : FirstOrderDecay (kf + kr) (A₀ - eqA kf kr A₀ B₀)
      (fun s => A s - eqA kf kr A₀ B₀) := by
    refine ⟨fun s => ?_, by simp [hA0]⟩
    convert (hA s).sub_const (eqA kf kr A₀ B₀) using 1
    have hB : B s = A₀ + B₀ - A s := by linarith [htot s]
    simp only [massActionRate_one, hB, eqA]
    field_simp
    ring
  have hAt : A t = revA kf kr A₀ B₀ t := by
    have := firstOrder_unique _ _ _ hdec t
    simp only [revA]; linarith
  refine ⟨hAt, ?_⟩
  simp only [revB]; linarith [htot t]

/-- **Approach to equilibrium** of `A` (for `k_f + k_r > 0`). -/
theorem reversible_tendsto_A {kf kr A₀ B₀ : ℝ} {A B : ℝ → ℝ} (hk : 0 < kf + kr)
    (h : ReversibleFirstOrder kf kr A₀ B₀ A B) :
    Tendsto A atTop (𝓝 (eqA kf kr A₀ B₀)) := by
  have hfun : A = revA kf kr A₀ B₀ := funext fun t => (reversible_unique hk.ne' h t).1
  rw [hfun]
  have he : Tendsto (fun t => exp (-(kf + kr) * t)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    exact tendsto_id.const_mul_atTop_of_neg (by linarith)
  have := (he.const_mul (A₀ - eqA kf kr A₀ B₀)).const_add (eqA kf kr A₀ B₀)
  rw [mul_zero, add_zero] at this
  exact this

/-- **Approach to equilibrium** of `B`. -/
theorem reversible_tendsto_B {kf kr A₀ B₀ : ℝ} {A B : ℝ → ℝ} (hk : 0 < kf + kr)
    (h : ReversibleFirstOrder kf kr A₀ B₀ A B) :
    Tendsto B atTop (𝓝 (eqB kf kr A₀ B₀)) := by
  have hB : B = fun t => (A₀ + B₀) - A t := funext fun t => by linarith [reversible_total h t]
  rw [hB, show eqB kf kr A₀ B₀ = (A₀ + B₀) - eqA kf kr A₀ B₀ by
    linarith [eqA_add_eqB kf kr A₀ B₀ hk.ne']]
  exact (reversible_tendsto_A hk h).const_sub _

/-- **Detailed balance.** At equilibrium the forward and reverse mass-action rates are equal. -/
theorem detailed_balance (kf kr A₀ B₀ : ℝ) :
    massActionRate kf [eqA kf kr A₀ B₀] = massActionRate kr [eqB kf kr A₀ B₀] := by
  simp only [massActionRate_one, eqA, eqB]; ring

/-- **The equilibrium constant is the ratio of rate constants**, `K = B_eq / A_eq = k_f / k_r`. -/
theorem equilibrium_constant (kf kr A₀ B₀ : ℝ) (hk : kf + kr ≠ 0) (hr : kr ≠ 0)
    (hM : A₀ + B₀ ≠ 0) : eqB kf kr A₀ B₀ / eqA kf kr A₀ B₀ = kf / kr := by
  unfold eqA eqB; field_simp

/-- A stationary state (no net change of `A`) is exactly a state of balanced rates. -/
theorem stationary_iff_balance (kf kr a b : ℝ) :
    -(massActionRate kf [a]) + massActionRate kr [b] = 0 ↔
      massActionRate kf [a] = massActionRate kr [b] := by
  constructor <;> intro h <;> linarith

end Stoodfast.Physics.Kinetics

end

#print axioms Stoodfast.Physics.Kinetics.reversible_unique
#print axioms Stoodfast.Physics.Kinetics.reversible_solves
#print axioms Stoodfast.Physics.Kinetics.reversible_tendsto_B
#print axioms Stoodfast.Physics.Kinetics.equilibrium_constant
