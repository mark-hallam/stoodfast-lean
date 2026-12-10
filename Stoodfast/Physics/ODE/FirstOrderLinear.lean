/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Physics layer · first-order linear ordinary differential equations

Many laws in the library are, underneath, the same equation

  `y'(t) = g(t) · y(t)`   or, with constant coefficients,   `y'(t) = a · y(t) + b`:

first-order chemical decay, the one-compartment drug model, RC and RL circuits, Newton
cooling, the isothermal atmosphere, the ideal-gas adiabat and the van 't Hoff and
Clausius–Clapeyron equations. This file proves, once, that such an equation has exactly one
solution through a given point, and gives it in closed form. The specific laws are then
one-line corollaries.

This is pure mathematics: the integrating-factor method (W. E. Boyce and R. C. DiPrima,
*Elementary Differential Equations and Boundary Value Problems*, 10th ed., Wiley 2012,
Section 2.1). The proofs use only Mathlib's mean-value results (a function with zero
derivative on a connected open set is constant); no existence theorem for differential
equations is assumed.

## Main results

* `eq_mul_exp_of_hasDerivAt_on`: on an open connected set `s`, if `G' = g` and `y' = g y`,
  then `y x = y x₀ · exp (G x − G x₀)` (uniqueness with the closed form).
* `eq_mul_exp_of_hasDerivAt`: the same on the whole real line.
* `eq_mul_exp_integral`: with `g` continuous, `y t = y t₀ · exp (∫_{t₀}^t g)`.
* `const_coeff_unique`: `y' = a y` forces `y t = y t₀ · exp (a (t − t₀))`.
* `affine_unique`: `y' = a y + b` with `a ≠ 0` forces
  `y t = −b/a + (y t₀ + b/a) · exp (a (t − t₀))`.
* `relaxation_unique`: `y' = (y∞ − y)/τ` forces `y t = y∞ + (y t₀ − y∞) · exp (−(t − t₀)/τ)`.
* `hasDerivAt_mul_exp_sub`, `affine_solves`, `relaxation_solves`: the closed forms really
  are solutions (existence).
-/

noncomputable section

namespace Stoodfast.Physics.ODE

open Real Set

/-! ## Variable coefficient: `y' = g y` -/

/-- **Uniqueness for `y' = g y` on an open connected set.** If `G' = g` and `y' = g y` at
every point of the open, preconnected set `s`, then `y x = y x₀ · exp (G x − G x₀)` for all
`x, x₀ ∈ s`. -/
theorem eq_mul_exp_of_hasDerivAt_on {s : Set ℝ} (hs : IsOpen s) (hsc : IsPreconnected s)
    {y G g : ℝ → ℝ} (hG : ∀ x ∈ s, HasDerivAt G (g x) x)
    (hy : ∀ x ∈ s, HasDerivAt y (g x * y x) x) {x₀ x : ℝ} (hx₀ : x₀ ∈ s) (hx : x ∈ s) :
    y x = y x₀ * exp (G x - G x₀) := by
  set q : ℝ → ℝ := fun z => y z * exp (-G z) with hq
  have hqd : ∀ z ∈ s, HasDerivAt q 0 z := by
    intro z hz
    have h := (hy z hz).mul ((hG z hz).neg.exp)
    convert h using 1
    ring
  have hconst : q x = q x₀ :=
    hs.is_const_of_deriv_eq_zero hsc
      (fun z hz => (hqd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hqd z hz).deriv) hx hx₀
  simp only [hq] at hconst
  have h1 : y x = y x * exp (-G x) * exp (G x) := by
    rw [mul_assoc, ← exp_add]; simp
  rw [h1, hconst, mul_assoc, ← exp_add]
  congr 2
  ring

/-- **Uniqueness for `y' = g y` on the real line.** If `G' = g` and `y' = g y` everywhere,
then `y x = y x₀ · exp (G x − G x₀)`. -/
theorem eq_mul_exp_of_hasDerivAt {y G g : ℝ → ℝ} (hG : ∀ x, HasDerivAt G (g x) x)
    (hy : ∀ x, HasDerivAt y (g x * y x) x) (x₀ x : ℝ) :
    y x = y x₀ * exp (G x - G x₀) :=
  eq_mul_exp_of_hasDerivAt_on isOpen_univ isPreconnected_univ (fun x _ => hG x)
    (fun x _ => hy x) (mem_univ x₀) (mem_univ x)

/-- **Integrating factor with a continuous coefficient.** If `g` is continuous and
`y' = g y` everywhere, then `y t = y t₀ · exp (∫_{t₀}^t g)`. -/
theorem eq_mul_exp_integral {y g : ℝ → ℝ} (hg : Continuous g)
    (hy : ∀ t, HasDerivAt y (g t * y t) t) (t₀ t : ℝ) :
    y t = y t₀ * exp (∫ s in t₀..t, g s) := by
  have hG : ∀ t, HasDerivAt (fun t => ∫ s in t₀..t, g s) (g t) t := fun t =>
    (hg.integral_hasStrictDerivAt t₀ t).hasDerivAt
  rw [eq_mul_exp_of_hasDerivAt hG hy t₀ t, intervalIntegral.integral_same, sub_zero]

/-- **Existence for `y' = g y`.** `c · exp (G x − G x₀)` has derivative
`g' · (c · exp (G x − G x₀))` wherever `G' = g'`. -/
theorem hasDerivAt_mul_exp_sub {G : ℝ → ℝ} {g' : ℝ} (c x₀ x : ℝ) (hG : HasDerivAt G g' x) :
    HasDerivAt (fun y => c * exp (G y - G x₀)) (g' * (c * exp (G x - G x₀))) x := by
  have h := ((hG.sub_const (G x₀)).exp).const_mul c
  convert h using 1
  ring

/-! ## Constant coefficients: `y' = a y + b` -/

/-- **Uniqueness for `y' = a y`.** Any solution satisfies `y t = y t₀ · exp (a (t − t₀))`. -/
theorem const_coeff_unique {a : ℝ} {y : ℝ → ℝ} (hy : ∀ t, HasDerivAt y (a * y t) t)
    (t₀ t : ℝ) : y t = y t₀ * exp (a * (t - t₀)) := by
  have hG : ∀ t, HasDerivAt (fun t => a * t) a t := fun t => by
    simpa using (hasDerivAt_id' t).const_mul a
  rw [eq_mul_exp_of_hasDerivAt hG hy t₀ t, mul_sub]

/-- **Existence for `y' = a y`.** `c · exp (a (t − t₀))` solves it. -/
theorem const_coeff_solves (a c t₀ t : ℝ) :
    HasDerivAt (fun s => c * exp (a * (s - t₀))) (a * (c * exp (a * (t - t₀)))) t := by
  have h := ((((hasDerivAt_id' t).sub_const t₀).const_mul a).exp).const_mul c
  convert h using 1
  ring

/-- **Uniqueness for `y' = a y + b`** (`a ≠ 0`). Any solution satisfies
`y t = −b/a + (y t₀ + b/a) · exp (a (t − t₀))`: it relaxes exponentially towards (or away
from) the fixed point `−b/a`. -/
theorem affine_unique {a b : ℝ} (ha : a ≠ 0) {y : ℝ → ℝ}
    (hy : ∀ t, HasDerivAt y (a * y t + b) t) (t₀ t : ℝ) :
    y t = -b / a + (y t₀ + b / a) * exp (a * (t - t₀)) := by
  have hz : ∀ t, HasDerivAt (fun t => y t + b / a) (a * (y t + b / a)) t := fun t => by
    convert (hy t).add_const (b / a) using 1
    field_simp
  have := const_coeff_unique hz t₀ t
  rw [neg_div]
  linarith

/-- **Existence for `y' = a y + b`** (`a ≠ 0`). -/
theorem affine_solves {a : ℝ} (b : ℝ) (ha : a ≠ 0) (c t₀ t : ℝ) :
    HasDerivAt (fun s => -b / a + c * exp (a * (s - t₀)))
      (a * (-b / a + c * exp (a * (t - t₀))) + b) t := by
  convert (const_coeff_solves a c t₀ t).const_add (-b / a) using 1
  field_simp
  ring

/-- **Uniqueness for the relaxation equation `y' = (y∞ − y)/τ`** (`τ ≠ 0`): any solution
satisfies `y t = y∞ + (y t₀ − y∞) · exp (−(t − t₀)/τ)`. -/
theorem relaxation_unique {τ yinf : ℝ} (hτ : τ ≠ 0) {y : ℝ → ℝ}
    (hy : ∀ t, HasDerivAt y ((yinf - y t) / τ) t) (t₀ t : ℝ) :
    y t = yinf + (y t₀ - yinf) * exp (-(t - t₀) / τ) := by
  have ha : -1 / τ ≠ 0 := by simpa using hτ
  have h := affine_unique ha (b := yinf / τ)
    (fun t => (hy t).congr_deriv (by field_simp; ring)) t₀ t
  have e1 : -(yinf / τ) / (-1 / τ) = yinf := by field_simp
  have e2 : yinf / τ / (-1 / τ) = -yinf := by field_simp
  have e3 : -1 / τ * (t - t₀) = -(t - t₀) / τ := by ring
  rw [e1, e2, e3, ← sub_eq_add_neg] at h
  exact h

/-- **Existence for the relaxation equation** (`τ ≠ 0`). -/
theorem relaxation_solves {τ : ℝ} (hτ : τ ≠ 0) (yinf c t₀ t : ℝ) :
    HasDerivAt (fun s => yinf + c * exp (-(s - t₀) / τ))
      ((yinf - (yinf + c * exp (-(t - t₀) / τ))) / τ) t := by
  have hl : HasDerivAt (fun s => -(s - t₀) / τ) (-1 / τ) t := by
    simpa using (((hasDerivAt_id' t).sub_const t₀).neg).div_const τ
  have h := ((hl.exp).const_mul c).const_add yinf
  convert h using 1
  field_simp
  ring

end Stoodfast.Physics.ODE

end

#print axioms Stoodfast.Physics.ODE.eq_mul_exp_of_hasDerivAt_on
#print axioms Stoodfast.Physics.ODE.eq_mul_exp_integral
#print axioms Stoodfast.Physics.ODE.affine_unique
#print axioms Stoodfast.Physics.ODE.relaxation_unique
