/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Kinetics.ForwardUniqueness
import Stoodfast.Units.Constants

/-!
# Medicine layer · logistic growth (Verhulst)

**The model.** A population (of cells, bacteria, a tumour, people) grows at per-capita rate
`r` reduced linearly by crowding, with carrying capacity `K`:

  `N' = r N (1 − N/K)`,  `N(0) = N₀`.

Its solution is the logistic curve `N(t) = K N₀ / (N₀ + (K − N₀) e^{−r t})`.

## Honest status

An idealised phenomenological model; `r` and `K` are fitted. Lean proves
that the stated curve solves the model, is its only solution forward in time, and tends to
`K`; not that any real population grows logistically.

## Main results

* `logistic_den_pos`: for `N₀ > 0`, `K > 0`, `r ≥ 0` the denominator is positive for all
  `t ≥ 0`, so the curve is defined for all forward time.
* `logistic_solves`: the curve solves the equation for `t ≥ 0`.
* `logistic_unique`: any solution for `t ≥ 0` equals the curve (Grönwall, via the physics
  layer's `eq_zero_of_hasDerivAt_mul_Ici`).
* `logistic_tendsto`: `N(t) → K` as `t → ∞` (for `r > 0`).
* `logistic_inverse_linear`: `1/N − 1/K` decays exponentially with rate `r` (the classical
  linearisation by the substitution `u = 1/N`).

## Assumptions

The model equation; `N₀ > 0`, `K > 0`, `r ≥ 0`.

## Not proved

Backward-in-time behaviour; stochastic or delayed versions.

## References

* P.-F. Verhulst, *Corresp. Math. Phys.* 10, 113 (1838).
* J. D. Murray, *Mathematical Biology I: An Introduction*, 3rd ed. (Springer, 2002), section
  1.1 (continuous growth models; the logistic equation) (section to check).
-/

noncomputable section

namespace Stoodfast.Medicine

open Real Set Filter Topology Stoodfast.Physics.Kinetics

/-- The logistic model for `t ≥ 0` (Verhulst 1838; Murray §1.1). -/
def LogisticModel (r K N₀ : ℝ) (N : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → HasDerivAt N (r * N t * (1 - N t / K)) t) ∧ N 0 = N₀

/-- Denominator `N₀ + (K − N₀) e^{−r t}`. -/
def logisticDen (r K N₀ t : ℝ) : ℝ := N₀ + (K - N₀) * exp (-r * t)

/-- The logistic curve `N(t) = K N₀ / (N₀ + (K − N₀) e^{−r t})`. -/
def logistic (r K N₀ t : ℝ) : ℝ := K * N₀ / logisticDen r K N₀ t

variable {r K N₀ : ℝ}

/-- For `N₀ > 0`, `K > 0`, `r ≥ 0` the denominator `N₀ + (K − N₀) e^{−r t}` is positive for
all `t ≥ 0`. -/
theorem logistic_den_pos (hN : 0 < N₀) (hK : 0 < K) (hr : 0 ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    0 < logisticDen r K N₀ t := by
  unfold logisticDen
  have he : exp (-r * t) ≤ 1 := by
    rw [show (1:ℝ) = exp 0 from exp_zero.symm, exp_le_exp]; nlinarith
  have hp := exp_pos (-r * t)
  rcases le_total N₀ K with h | h
  · nlinarith
  · nlinarith

/-- Wherever its denominator is nonzero, the logistic curve satisfies
`N' = r N (1 − N/K)`. -/
theorem logistic_hasDerivAt {t : ℝ} (hd : logisticDen r K N₀ t ≠ 0) :
    HasDerivAt (logistic r K N₀) (r * logistic r K N₀ t * (1 - logistic r K N₀ t / K)) t := by
  have hE := ((hasDerivAt_id' t).const_mul (-r)).exp
  have hD : HasDerivAt (logisticDen r K N₀) ((K - N₀) * (exp (-r * t) * (-r * 1))) t :=
    (hE.const_mul (K - N₀)).const_add N₀
  have h := (hasDerivAt_const t (K * N₀)).div hD hd
  refine h.congr_deriv ?_
  by_cases hK : K = 0
  · simp [hK, logistic]
  simp only [logistic, logisticDen] at hd ⊢
  generalize exp (-r * t) = E at hd ⊢
  field_simp
  ring

/-- **Existence.** The logistic curve solves the model for `t ≥ 0`. -/
theorem logistic_solves (hN : 0 < N₀) (hK : 0 < K) (hr : 0 ≤ r) :
    LogisticModel r K N₀ (logistic r K N₀) := by
  refine ⟨fun t ht => logistic_hasDerivAt (logistic_den_pos hN hK hr ht).ne', ?_⟩
  simp only [logistic, logisticDen, mul_zero, exp_zero, mul_one]
  rw [show N₀ + (K - N₀) = K by ring]; field_simp

/-- **Uniqueness forward in time.** Any solution equals the logistic curve for `t ≥ 0`. -/
theorem logistic_unique (hN : 0 < N₀) (hK : 0 < K) (hr : 0 ≤ r) {N : ℝ → ℝ}
    (h : LogisticModel r K N₀ N) (t : ℝ) (ht : 0 ≤ t) : N t = logistic r K N₀ t := by
  obtain ⟨hN', h0⟩ := h
  have hL := (logistic_solves hN hK hr).1
  -- the difference `u = N − L` obeys `u' = (r − (r/K)(N + L)) u`
  have hu : ∀ s, 0 ≤ s → HasDerivAt (fun s => N s - logistic r K N₀ s)
      ((r - r / K * (N s + logistic r K N₀ s)) * (N s - logistic r K N₀ s)) s := by
    intro s hs
    refine ((hN' s hs).sub (hL s hs)).congr_deriv ?_
    field_simp
    ring
  have hg : ContinuousOn (fun s => r - r / K * (N s + logistic r K N₀ s)) (Ici 0) := by
    intro s hs
    exact (continuousAt_const.sub (continuousAt_const.mul
      ((hN' s hs).continuousAt.add (hL s hs).continuousAt))).continuousWithinAt
  have h00 : N 0 - logistic r K N₀ 0 = 0 := by
    rw [h0, (logistic_solves hN hK hr).2, sub_self]
  have := eq_zero_of_hasDerivAt_mul_Ici hu hg h00 t ht
  linarith

/-- **Approach to the carrying capacity**: `N(t) → K` as `t → ∞` (for `r > 0`). -/
theorem logistic_tendsto (hN : 0 < N₀) (hr : 0 < r) :
    Tendsto (logistic r K N₀) atTop (𝓝 K) := by
  have he : Tendsto (fun t => exp (-r * t)) atTop (𝓝 0) := by
    apply tendsto_exp_atBot.comp
    exact tendsto_id.const_mul_atTop_of_neg (by linarith)
  have hden : Tendsto (logisticDen r K N₀) atTop (𝓝 (N₀ + (K - N₀) * 0)) :=
    (he.const_mul (K - N₀)).const_add N₀
  rw [mul_zero, add_zero] at hden
  have := (tendsto_const_nhds (x := K * N₀)).div hden hN.ne'
  rwa [mul_div_assoc, div_self hN.ne', mul_one] at this

/-- **Linearisation by `u = 1/N`**: along the logistic curve,
`1/N − 1/K = (1/N₀ − 1/K) e^{−r t}`. -/
theorem logistic_inverse_linear (hN : 0 < N₀) (hK : 0 < K) (t : ℝ) :
    1 / logistic r K N₀ t - 1 / K = (1 / N₀ - 1 / K) * exp (-r * t) := by
  simp only [logistic, logisticDen]
  field_simp
  ring

/-! ## Units -/

open Dim

/-- `r t` is dimensionless when `r` is a rate. -/
theorem dim_rt : T⁻¹ * T = 1 := by dim_eq

end Stoodfast.Medicine

end

#print axioms Stoodfast.Medicine.logistic_solves
#print axioms Stoodfast.Medicine.logistic_unique
#print axioms Stoodfast.Medicine.logistic_tendsto
#print axioms Stoodfast.Medicine.logistic_inverse_linear
