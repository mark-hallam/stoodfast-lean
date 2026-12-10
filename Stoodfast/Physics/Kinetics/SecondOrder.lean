/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Kinetics.MassAction
import Stoodfast.Physics.Kinetics.ForwardUniqueness

/-!
# Physics layer · kinetics · second-order reaction `A + B → P` with unequal starting amounts

One elementary bimolecular step `A + B → P`. By the law of mass action (`massActionRate`)

  `dA/dt = −k A B`,   `dB/dt = −k A B`,   `A(0) = A₀`, `B(0) = B₀`,

posed forward in time (`t ≥ 0`): this equation blows up backwards in time, so it has no
solution on all of `ℝ` in general.

Sources:
* P. Atkins, J. de Paula and J. Keeler, *Atkins' Physical Chemistry*, 11th ed. (OUP, 2018),
  Topic 17B (integrated rate laws; the table entry for `A + B → P`, second order)
  (topic letter to check).
* K. J. Laidler, *Chemical Kinetics*, 3rd ed. (Harper & Row, 1987), section 2.3 (to check).

## Main results

For `0 ≤ A₀ < B₀`, `k ≥ 0`:

* `secondOrder_conservation`: `A₀ − A(t) = B₀ − B(t)` (each event removes one `A` and one
  `B`), *derived* from the two rate equations, not assumed.
* `secondOrder_solves`: the explicit solution with `Δ = B₀ − A₀`,
  `A(t) = A₀ Δ e^{−Δ k t} / (B₀ − A₀ e^{−Δ k t})`, `B(t) = B₀ Δ / (B₀ − A₀ e^{−Δ k t})`.
* `secondOrder_unique`: it is the only solution on `t ≥ 0`: the difference
  `u = A − A_explicit` obeys `u' = −k (A + A_explicit + Δ) u`, `u(0) = 0`, so `u = 0` by
  Grönwall's inequality (`eq_zero_of_hasDerivAt_mul_Ici`).
* `secondOrder_integrated`: the textbook integrated law `ln (A₀ B / (B₀ A)) = (B₀ − A₀) k t`.

## Assumptions

The step is elementary and obeys mass action (ideal, dilute, well mixed, isothermal).

## Not proved

The case `A₀ = B₀` (a different closed form) and `A₀ > B₀` (the same formula with the roles
of `A` and `B` swapped).
-/

noncomputable section

namespace Stoodfast.Physics.Kinetics

open Real Set

/-- The bimolecular system `A + B → P` by mass action, forward in time. -/
def SecondOrderAB (k A₀ B₀ : ℝ) (A B : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → HasDerivAt A (-(massActionRate k [A t, B t])) t) ∧
  (∀ t, 0 ≤ t → HasDerivAt B (-(massActionRate k [A t, B t])) t) ∧
  A 0 = A₀ ∧ B 0 = B₀

/-- The common denominator `B₀ − A₀ e^{−(B₀ − A₀) k t}`. -/
def soDen (k A₀ B₀ t : ℝ) : ℝ := B₀ - A₀ * exp (-(B₀ - A₀) * k * t)

/-- Explicit `A(t) = A₀ (B₀ − A₀) e^{−(B₀ − A₀) k t} / (B₀ − A₀ e^{−(B₀ − A₀) k t})`. -/
def soA (k A₀ B₀ t : ℝ) : ℝ :=
  A₀ * (B₀ - A₀) * exp (-(B₀ - A₀) * k * t) / (B₀ - A₀ * exp (-(B₀ - A₀) * k * t))

/-- Explicit `B(t) = B₀ (B₀ − A₀) / (B₀ − A₀ e^{−(B₀ − A₀) k t})`. -/
def soB (k A₀ B₀ t : ℝ) : ℝ := B₀ * (B₀ - A₀) / (B₀ - A₀ * exp (-(B₀ - A₀) * k * t))

/-- The denominator is positive for `t ≥ 0` when `0 ≤ A₀ < B₀`, `k ≥ 0`. -/
theorem soDen_pos {k A₀ B₀ t : ℝ} (hA : 0 ≤ A₀) (hAB : A₀ < B₀) (hk : 0 ≤ k) (ht : 0 ≤ t) :
    0 < soDen k A₀ B₀ t := by
  have hE : exp (-(B₀ - A₀) * k * t) ≤ 1 := by
    rw [exp_le_one_iff]
    have : 0 ≤ (B₀ - A₀) * k * t := mul_nonneg (mul_nonneg (by linarith) hk) ht
    linarith
  unfold soDen
  nlinarith

/-- Where the denominator is nonzero, `B(t) = A(t) + (B₀ − A₀)` for the explicit pair. -/
theorem soB_eq_soA_add {k A₀ B₀ t : ℝ} (hd : soDen k A₀ B₀ t ≠ 0) :
    soB k A₀ B₀ t = soA k A₀ B₀ t + (B₀ - A₀) := by
  unfold soDen at hd
  unfold soB soA
  generalize exp (-(B₀ - A₀) * k * t) = E at *
  field_simp
  ring

/-- Derivative of `s ↦ exp(−(B₀ − A₀) k s)`. -/
theorem hasDerivAt_soExp (k A₀ B₀ t : ℝ) :
    HasDerivAt (fun s => exp (-(B₀ - A₀) * k * s))
      (exp (-(B₀ - A₀) * k * t) * (-(B₀ - A₀) * k)) t := by
  have := ((hasDerivAt_id' t).const_mul (-(B₀ - A₀) * k)).exp
  simpa using this

/-- Derivative of the explicit `A`: `A' = −k A B` (where the denominator is nonzero). -/
theorem soA_hasDerivAt {k A₀ B₀ t : ℝ} (hd : soDen k A₀ B₀ t ≠ 0) :
    HasDerivAt (soA k A₀ B₀) (-(massActionRate k [soA k A₀ B₀ t, soB k A₀ B₀ t])) t := by
  have hE := hasDerivAt_soExp k A₀ B₀ t
  have hN := hE.const_mul (A₀ * (B₀ - A₀))
  have hD := (hE.const_mul A₀).const_sub B₀
  have h := hN.div hD hd
  unfold soDen at hd
  convert h using 1
  · funext s; simp [soA, mul_assoc]
  · simp only [massActionRate_two, soA, soB]
    generalize exp (-(B₀ - A₀) * k * t) = E at *
    field_simp
    ring

/-- Derivative of the explicit `B`: `B' = −k A B` (where the denominator is nonzero). -/
theorem soB_hasDerivAt {k A₀ B₀ t : ℝ} (hd : soDen k A₀ B₀ t ≠ 0) :
    HasDerivAt (soB k A₀ B₀) (-(massActionRate k [soA k A₀ B₀ t, soB k A₀ B₀ t])) t := by
  have hE := hasDerivAt_soExp k A₀ B₀ t
  have hD := (hE.const_mul A₀).const_sub B₀
  have h := (hasDerivAt_const t (B₀ * (B₀ - A₀))).div hD hd
  unfold soDen at hd
  convert h using 1
  · funext s; simp [soB]
  · simp only [massActionRate_two, soA, soB]
    generalize exp (-(B₀ - A₀) * k * t) = E at *
    field_simp
    ring

/-- **Existence.** The explicit pair solves the bimolecular system for `0 ≤ A₀ < B₀`, `k ≥ 0`. -/
theorem secondOrder_solves {k A₀ B₀ : ℝ} (hA : 0 ≤ A₀) (hAB : A₀ < B₀) (hk : 0 ≤ k) :
    SecondOrderAB k A₀ B₀ (soA k A₀ B₀) (soB k A₀ B₀) := by
  refine ⟨fun t ht => soA_hasDerivAt (soDen_pos hA hAB hk ht).ne',
    fun t ht => soB_hasDerivAt (soDen_pos hA hAB hk ht).ne', ?_, ?_⟩
  · have : B₀ - A₀ ≠ 0 := by linarith
    simp [soA]; field_simp
  · have : B₀ - A₀ ≠ 0 := by linarith
    simp [soB]; field_simp

/-- **Conservation**, derived from the rate equations: `A₀ − A(t) = B₀ − B(t)` for `t ≥ 0`. -/
theorem secondOrder_conservation {k A₀ B₀ : ℝ} {A B : ℝ → ℝ} (h : SecondOrderAB k A₀ B₀ A B)
    (t : ℝ) (ht : 0 ≤ t) : A₀ - A t = B₀ - B t := by
  obtain ⟨hA, hB, hA0, hB0⟩ := h
  have := eq_of_hasDerivAt_zero_Ici (f := fun s => A s - B s)
    (fun s hs => by convert (hA s hs).sub (hB s hs) using 1; simp) t ht
  simp only [hA0, hB0] at this
  linarith

/-- **Uniqueness.** Every forward solution equals the explicit one at every `t ≥ 0`. -/
theorem secondOrder_unique {k A₀ B₀ : ℝ} {A B : ℝ → ℝ} (hA₀ : 0 ≤ A₀) (hAB : A₀ < B₀)
    (hk : 0 ≤ k) (h : SecondOrderAB k A₀ B₀ A B) (t : ℝ) (ht : 0 ≤ t) :
    A t = soA k A₀ B₀ t ∧ B t = soB k A₀ B₀ t := by
  have hcons := secondOrder_conservation h
  obtain ⟨hA, -, hA0, -⟩ := h
  set Δ := B₀ - A₀
  have hd : ∀ s, 0 ≤ s → soDen k A₀ B₀ s ≠ 0 := fun s hs => (soDen_pos hA₀ hAB hk hs).ne'
  have hu : ∀ s, 0 ≤ s → HasDerivAt (fun s => A s - soA k A₀ B₀ s)
      ((-k * (A s + soA k A₀ B₀ s + Δ)) * (A s - soA k A₀ B₀ s)) s := by
    intro s hs
    convert (hA s hs).sub (soA_hasDerivAt (hd s hs)) using 1
    have hB : B s = A s + Δ := by have := hcons s hs; simp only [Δ]; linarith
    simp only [massActionRate_two, hB, soB_eq_soA_add (hd s hs), Δ]
    ring
  have hg : ContinuousOn (fun s => -k * (A s + soA k A₀ B₀ s + Δ)) (Ici 0) := by
    intro s hs
    apply ContinuousAt.continuousWithinAt
    exact ((((hA s hs).continuousAt.add (soA_hasDerivAt (hd s hs)).continuousAt).add
      continuousAt_const).const_mul (-k))
  have h0 : A 0 - soA k A₀ B₀ 0 = 0 := by
    have : Δ ≠ 0 := by simp only [Δ]; linarith
    simp [soA, hA0]; field_simp; ring
  have hAt : A t = soA k A₀ B₀ t := by
    have := eq_zero_of_hasDerivAt_mul_Ici hu hg h0 t ht
    linarith
  refine ⟨hAt, ?_⟩
  rw [soB_eq_soA_add (hd t ht), ← hAt]
  have := hcons t ht
  linarith

/-- **Integrated rate law**: `ln (A₀ B / (B₀ A)) = (B₀ − A₀) k t` along the explicit solution
(`0 < A₀ < B₀`, `k ≥ 0`, `t ≥ 0`). -/
theorem secondOrder_integrated {k A₀ B₀ t : ℝ} (hA₀ : 0 < A₀) (hAB : A₀ < B₀) (hk : 0 ≤ k)
    (ht : 0 ≤ t) :
    log (A₀ * soB k A₀ B₀ t / (B₀ * soA k A₀ B₀ t)) = (B₀ - A₀) * k * t := by
  have hd := (soDen_pos hA₀.le hAB hk ht).ne'
  unfold soDen at hd
  have hΔ : B₀ - A₀ ≠ 0 := by linarith
  have hB : B₀ ≠ 0 := by linarith
  have hEE : exp ((B₀ - A₀) * k * t) = 1 / exp (-(B₀ - A₀) * k * t) := by
    rw [eq_div_iff (exp_pos _).ne', ← exp_add]; ring_nf; simp
  have hEpos := exp_pos (-(B₀ - A₀) * k * t)
  have : A₀ * soB k A₀ B₀ t / (B₀ * soA k A₀ B₀ t) = exp ((B₀ - A₀) * k * t) := by
    rw [hEE]
    unfold soA soB
    generalize exp (-(B₀ - A₀) * k * t) = E at *
    field_simp
  rw [this, log_exp]

end Stoodfast.Physics.Kinetics

end

#print axioms Stoodfast.Physics.Kinetics.secondOrder_solves
#print axioms Stoodfast.Physics.Kinetics.secondOrder_unique
#print axioms Stoodfast.Physics.Kinetics.secondOrder_conservation
#print axioms Stoodfast.Physics.Kinetics.secondOrder_integrated
