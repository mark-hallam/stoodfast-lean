/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Physics layer · linear conservation laws of a system of rate equations

A recurring step across the library: a system of rate equations
`x₁' = f₁, …, xₙ' = fₙ` has right-hand sides whose weighted sum `w₁ f₁ + … + wₙ fₙ` is zero
at every time, so the weighted total `w₁ x₁ + … + wₙ xₙ` is constant. This is how total
enzyme, total matter in a reaction scheme, and the total population of an epidemic model are
shown to be conserved.

This file proves the fact once, for any finite family (`sum_const_of_hasDerivAt`), with the
two- and three-term cases spelled out because they are the ones used most.

The argument is the mean-value theorem: a function on the real line with zero derivative
everywhere is constant (Mathlib's `is_const_of_deriv_eq_zero`).

## Main results

* `sum_const_of_hasDerivAt`: if `xᵢ' = x'ᵢ` and `∑ wᵢ x'ᵢ(t) = 0` for all `t`, then
  `∑ wᵢ xᵢ(t) = ∑ wᵢ xᵢ(t₀)`.
* `add_const_of_hasDerivAt`, `add_add_const_of_hasDerivAt`: the two- and three-species
  totals `x + y` and `x + y + z`.
-/

noncomputable section

namespace Stoodfast.Physics.ODE

open Finset

/-- **Linear conservation law.** If each `x i` has derivative `x' i t` at every time and the
weighted sum of the derivatives `∑ wᵢ x'ᵢ(t)` vanishes at every time, then the weighted total
`∑ wᵢ xᵢ(t)` takes the same value at every pair of times. -/
theorem sum_const_of_hasDerivAt {ι : Type*} (s : Finset ι) (w : ι → ℝ) {x x' : ι → ℝ → ℝ}
    (hx : ∀ i ∈ s, ∀ t, HasDerivAt (x i) (x' i t) t)
    (hsum : ∀ t, ∑ i ∈ s, w i * x' i t = 0) (t₀ t : ℝ) :
    ∑ i ∈ s, w i * x i t = ∑ i ∈ s, w i * x i t₀ := by
  have hd : ∀ t, HasDerivAt (fun t => ∑ i ∈ s, w i * x i t) 0 t := by
    intro t
    rw [← hsum t]
    exact HasDerivAt.fun_sum fun i hi => (hx i hi t).const_mul (w i)
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t t₀

/-- **Two-species conservation.** If `x' = f`, `y' = g` and `f + g = 0` at every time, then
`x + y` is constant. -/
theorem add_const_of_hasDerivAt {x y f g : ℝ → ℝ} (hx : ∀ t, HasDerivAt x (f t) t)
    (hy : ∀ t, HasDerivAt y (g t) t) (h : ∀ t, f t + g t = 0) (t₀ t : ℝ) :
    x t + y t = x t₀ + y t₀ := by
  have := sum_const_of_hasDerivAt univ (fun _ => 1) (x := ![x, y]) (x' := ![f, g])
    (fun i _ t => by fin_cases i <;> simp [hx, hy]) (fun t => by simp [h]) t₀ t
  simpa using this

/-- **Three-species conservation.** If `x' = f`, `y' = g`, `z' = k` and `f + g + k = 0` at
every time, then `x + y + z` is constant. -/
theorem add_add_const_of_hasDerivAt {x y z f g k : ℝ → ℝ} (hx : ∀ t, HasDerivAt x (f t) t)
    (hy : ∀ t, HasDerivAt y (g t) t) (hz : ∀ t, HasDerivAt z (k t) t)
    (h : ∀ t, f t + g t + k t = 0) (t₀ t : ℝ) :
    x t + y t + z t = x t₀ + y t₀ + z t₀ := by
  have := sum_const_of_hasDerivAt univ (fun _ => 1) (x := ![x, y, z]) (x' := ![f, g, k])
    (fun i _ t => by fin_cases i <;> simp [hx, hy, hz])
    (fun t => by simp [Fin.sum_univ_three, h]) t₀ t
  simpa [Fin.sum_univ_three] using this

end Stoodfast.Physics.ODE

end

#print axioms Stoodfast.Physics.ODE.sum_const_of_hasDerivAt
#print axioms Stoodfast.Physics.ODE.add_add_const_of_hasDerivAt
