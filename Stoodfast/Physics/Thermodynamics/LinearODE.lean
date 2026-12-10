/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.ODE.FirstOrderLinear

/-!
# Physics layer · thermodynamics · a uniqueness lemma for first-order linear equations

Many integrated laws of thermodynamics (the adiabat of an ideal gas, the Clausius–Clapeyron
vapour-pressure curve, the van 't Hoff equation) are the solution of an equation of the form

  `f'(x) = g(x) · f(x)`   for all `x > 0`.

This file states, for the half-line `(0, ∞)` the thermodynamics files work on, that such an
equation has exactly one solution through a given point: if `G` is an antiderivative of `g`
on `(0, ∞)` then

  `f(x) = f(x₀) · exp (G x − G x₀)`.

This is pure mathematics (the integrating-factor method; any text on ordinary differential
equations, for example W. E. Boyce and R. C. DiPrima, *Elementary Differential Equations*,
section on first-order linear equations — section number to check). Both results are now
corollaries of the general statements in `Stoodfast.Physics.ODE.FirstOrderLinear` (any open
connected set); this file keeps their thermodynamics-facing names.

## Main results

* `eq_mul_exp_of_hasDerivAt_Ioi`: uniqueness and the closed form: a solution of
  `f' = g f` on `x > 0` is `f(x₀) · exp (G x − G x₀)`.
* `hasDerivAt_mul_exp`: the closed form really is a solution.

## Assumptions

Nothing beyond the stated hypotheses.

## Not proved

Nothing is claimed about equations on other domains.
-/

noncomputable section

namespace Stoodfast.Physics.Thermo

open Real Set

/-- **Uniqueness for `f' = g f` on `(0, ∞)`.** If `G' = g` and `f' = g f` at every `x > 0`,
then `f x = f x₀ · exp (G x − G x₀)` for all `x, x₀ > 0`. -/
theorem eq_mul_exp_of_hasDerivAt_Ioi {f G g : ℝ → ℝ} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hG : ∀ x, 0 < x → HasDerivAt G (g x) x)
    (hf : ∀ x, 0 < x → HasDerivAt f (g x * f x) x) (x : ℝ) (hx : 0 < x) :
    f x = f x₀ * exp (G x - G x₀) := by
  exact Physics.ODE.eq_mul_exp_of_hasDerivAt_on isOpen_Ioi (convex_Ioi 0).isPreconnected
    (fun y hy => hG y hy) (fun y hy => hf y hy) hx₀ hx

/-- **Existence.** The closed form `c · exp (G x − G x₀)` solves `f' = g f`. -/
theorem hasDerivAt_mul_exp {G : ℝ → ℝ} {g' : ℝ} (c x₀ x : ℝ) (hG : HasDerivAt G g' x) :
    HasDerivAt (fun y => c * exp (G y - G x₀)) (g' * (c * exp (G x - G x₀))) x := by
  exact Physics.ODE.hasDerivAt_mul_exp_sub c x₀ x hG

end Stoodfast.Physics.Thermo

end

#print axioms Stoodfast.Physics.Thermo.eq_mul_exp_of_hasDerivAt_Ioi
#print axioms Stoodfast.Physics.Thermo.hasDerivAt_mul_exp
