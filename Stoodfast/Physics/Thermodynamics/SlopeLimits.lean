/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Physics layer · thermodynamics · three standard first-order limits

Many "dilute" or "close to the reference" limits of thermodynamic formulas reduce to one of

  `(eˣ − 1)/x → 1` as `x → 0`,   `ln x/(x − 1) → 1` as `x → 1`,   and
  `f(y)/(y − x) → f'(x)` as `y → x` when `f(x) = 0`.

This file proves them once (pure mathematics: the definition of the derivative) so the
physics and chemistry files can reuse them.

## Main results

* `tendsto_slope_of_eq_zero`: if `f(x) = 0` and `f'(x) = d` then `f(y)/(y − x) → d` as
  `y → x`.
* `tendsto_exp_sub_one_div`: `(eˣ − 1)/x → 1` as `x → 0`.
* `tendsto_log_div_sub_one`: `ln x/(x − 1) → 1` as `x → 1`.
* `tendsto_exp_sub_one_div_of_tendsto`: `(e^g − 1)/g → 1` for any `g` tending to `0` through
  non-zero values.
* `tendsto_log_div_sub_one_of_tendsto`: `ln g/(g − 1) → 1` for any `g` tending to `1`
  through values `≠ 1`.

## Assumptions

Nothing.

## Not proved

Nothing beyond these statements.
-/

noncomputable section

namespace Stoodfast.Physics.Thermo

open Real Filter Topology

/-- If `f(x) = 0` and `f'(x) = d` then `f(y)/(y − x) → d` as `y → x`, `y ≠ x`. -/
theorem tendsto_slope_of_eq_zero {f : ℝ → ℝ} {d x : ℝ} (hf : HasDerivAt f d x)
    (h0 : f x = 0) : Tendsto (fun y => f y / (y - x)) (𝓝[≠] x) (𝓝 d) := by
  have h := hasDerivAt_iff_tendsto_slope.mp hf
  refine h.congr' (Eventually.of_forall fun y => ?_)
  rw [slope_def_field, h0, sub_zero]

/-- `(eˣ − 1)/x → 1` as `x → 0`. -/
theorem tendsto_exp_sub_one_div :
    Tendsto (fun x => (exp x - 1) / x) (𝓝[≠] 0) (𝓝 1) := by
  have h := tendsto_slope_of_eq_zero (f := fun x => exp x - 1) (x := 0)
    (by simpa using (hasDerivAt_exp 0).sub_const 1) (by simp)
  simpa using h

/-- `ln x/(x − 1) → 1` as `x → 1`. -/
theorem tendsto_log_div_sub_one :
    Tendsto (fun x => log x / (x - 1)) (𝓝[≠] 1) (𝓝 1) := by
  have h := tendsto_slope_of_eq_zero (f := log) (x := 1)
    (by simpa using hasDerivAt_log (one_ne_zero)) log_one
  simpa using h

/-- Composition: if `g → 0` through non-zero values then `(e^g − 1)/g → 1`. -/
theorem tendsto_exp_sub_one_div_of_tendsto {α : Type*} {l : Filter α} {g : α → ℝ}
    (hg : Tendsto g l (𝓝[≠] 0)) : Tendsto (fun a => (exp (g a) - 1) / g a) l (𝓝 1) :=
  tendsto_exp_sub_one_div.comp hg

/-- Composition: if `g → 1` through values `≠ 1` then `ln g/(g − 1) → 1`. -/
theorem tendsto_log_div_sub_one_of_tendsto {α : Type*} {l : Filter α} {g : α → ℝ}
    (hg : Tendsto g l (𝓝[≠] 1)) : Tendsto (fun a => log (g a) / (g a - 1)) l (𝓝 1) :=
  tendsto_log_div_sub_one.comp hg

end Stoodfast.Physics.Thermo

end

#print axioms Stoodfast.Physics.Thermo.tendsto_slope_of_eq_zero
#print axioms Stoodfast.Physics.Thermo.tendsto_exp_sub_one_div
#print axioms Stoodfast.Physics.Thermo.tendsto_log_div_sub_one
