/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · mechanics · a body dropped in a rotating frame (Coriolis deflection)

**The model.** In a frame rotating at constant angular speed `ω`, at latitude `λ`, with local
axes east (`x`), north (`y`) and up (`z`), the rotation vector is `ω (0, cos λ, sin λ)` and a
body under uniform effective gravity `g` obeys `a = −g ẑ − 2 Ω × v`, that is

  `vx' = 2ω (vy sin λ − vz cos λ)`,  `vy' = −2ω vx sin λ`,  `vz' = −g + 2ω vx cos λ`

(L. D. Landau and E. M. Lifshitz, *Mechanics*, 3rd ed., §39, to check the section number).

## Main results

* `eastDeflection_solves` (spec `coriolis-falling-body-deflection`): the spec's eastward
  displacement `x = g cos λ (2ωt − sin 2ωt)/(4ω²)` together with the velocity components
  `eastVelocity`, `northVelocity`, `upVelocity` satisfies all three equations of motion exactly,
  with `x' = vx`.
* `released_from_rest`: at `t = 0` the displacement and all three velocity components vanish.

## Assumptions

Uniform effective gravity (the centrifugal term absorbed into `g`), constant `ω ≠ 0`, no air
resistance; the frame's axes are fixed at the release point.

## Not proved

Uniqueness of the solution (it follows from linear ODE theory, not formalised here); the
slow-rotation limit `ω g t³ cos λ/3` and the fast-rotation drift of the spec.
-/

noncomputable section

namespace Stoodfast.Fields.Mechanics.RotatingFrame

open Real Filter

/-- The spec's eastward deflection `x = g cos λ (2ωt − sin 2ωt)/(4ω²)`. -/
def eastDeflection (g ω lam t : ℝ) : ℝ :=
  g * cos lam * (2 * ω * t - sin (2 * ω * t)) / (4 * ω ^ 2)

/-- Eastward velocity `vx = g cos λ (1 − cos 2ωt)/(2ω)`. -/
def eastVelocity (g ω lam t : ℝ) : ℝ := g * cos lam * (1 - cos (2 * ω * t)) / (2 * ω)

/-- Northward velocity `vy = −g sin λ cos λ (t − sin 2ωt/(2ω))`. -/
def northVelocity (g ω lam t : ℝ) : ℝ :=
  -g * sin lam * cos lam * (t - sin (2 * ω * t) / (2 * ω))

/-- Upward velocity `vz = −g t + g cos² λ (t − sin 2ωt/(2ω))`. -/
def upVelocity (g ω lam t : ℝ) : ℝ :=
  -g * t + g * cos lam ^ 2 * (t - sin (2 * ω * t) / (2 * ω))

/-- **The spec's deflection solves the equations of motion with the Coriolis force.** -/
theorem eastDeflection_solves (g lam : ℝ) {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    HasDerivAt (eastDeflection g ω lam) (eastVelocity g ω lam t) t ∧
      HasDerivAt (eastVelocity g ω lam)
        (2 * ω * (northVelocity g ω lam t * sin lam - upVelocity g ω lam t * cos lam)) t ∧
      HasDerivAt (northVelocity g ω lam) (-2 * ω * eastVelocity g ω lam t * sin lam) t ∧
      HasDerivAt (upVelocity g ω lam) (-g + 2 * ω * eastVelocity g ω lam t * cos lam) t := by
  have hsin : HasDerivAt (fun τ : ℝ => sin (2 * ω * τ)) (cos (2 * ω * t) * (2 * ω * 1)) t :=
    ((hasDerivAt_id t).const_mul (2 * ω)).sin
  have hcos : HasDerivAt (fun τ : ℝ => cos (2 * ω * τ)) (-sin (2 * ω * t) * (2 * ω * 1)) t :=
    ((hasDerivAt_id t).const_mul (2 * ω)).cos
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := ((((hasDerivAt_id t).const_mul (2 * ω)).sub hsin).const_mul
      (g * cos lam)).div_const (4 * ω ^ 2)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun r => rfl)).congr_deriv ?_
    unfold eastVelocity
    field_simp
    ring
  · have h := ((hcos.const_sub 1).const_mul (g * cos lam)).div_const (2 * ω)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun r => rfl)).congr_deriv ?_
    have key : northVelocity g ω lam t * sin lam - upVelocity g ω lam t * cos lam =
        g * cos lam * t -
          g * cos lam * (sin lam ^ 2 + cos lam ^ 2) * (t - sin (2 * ω * t) / (2 * ω)) := by
      unfold northVelocity upVelocity
      ring
    rw [key, sin_sq_add_cos_sq]
    field_simp
    ring
  · have h := ((hasDerivAt_id t).sub (hsin.div_const (2 * ω))).const_mul
      (-g * sin lam * cos lam)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun r => rfl)).congr_deriv ?_
    unfold eastVelocity
    field_simp
  · have h := ((hasDerivAt_id t).const_mul (-g)).add
      (((hasDerivAt_id t).sub (hsin.div_const (2 * ω))).const_mul (g * cos lam ^ 2))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun r => rfl)).congr_deriv ?_
    unfold eastVelocity
    field_simp

/-- Released from rest at the origin: at `t = 0` the deflection and the velocity vanish. -/
theorem released_from_rest (g ω lam : ℝ) :
    eastDeflection g ω lam 0 = 0 ∧ eastVelocity g ω lam 0 = 0 ∧
      northVelocity g ω lam 0 = 0 ∧ upVelocity g ω lam 0 = 0 := by
  simp [eastDeflection, eastVelocity, northVelocity, upVelocity]

end Stoodfast.Fields.Mechanics.RotatingFrame

#print axioms Stoodfast.Fields.Mechanics.RotatingFrame.eastDeflection_solves
#print axioms Stoodfast.Fields.Mechanics.RotatingFrame.released_from_rest
