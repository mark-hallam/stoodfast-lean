/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · fluids · Stokes' second problem (oscillating plate)

**The model.** A viscous fluid fills the half-space `y > 0` above a flat plate that moves in
its own plane with velocity `U₀ cos(ω t)`. The velocity `u(y, t)` parallel to the plate obeys
the diffusion equation `∂u/∂t = ν ∂²u/∂y²` with no slip at the plate (G. K. Batchelor,
*An Introduction to Fluid Dynamics*, 1967, §4.3, to check the section number).

## Main results

* `stokesSecond_solves` (spec `stokes-second-problem`): the spec's profile
  `u = U₀ exp(−y√(ω/2ν)) cos(ω t − y√(ω/2ν))` has `y`-derivative `stokesSecondDy`, second
  `y`-derivative `stokesSecondDyy`, and time derivative `ν · stokesSecondDyy`: it solves the
  diffusion equation exactly.
* `stokesSecond_wall` (spec `limits[0]`): at the plate the fluid moves with the plate.
* `abs_stokesSecond_le`: the amplitude is at most `|U₀| exp(−y√(ω/2ν))`, so the motion decays
  over the penetration depth `√(2ν/ω)`.

## Assumptions

`ω > 0`, `ν > 0`; the periodic state after start-up transients have died away.

## Not proved

Uniqueness of the bounded periodic solution; the low-frequency limit of the spec (a limit in
a second variable); the wall shear stress.
-/

noncomputable section

namespace Stoodfast.Fields.Fluids.OscillatingPlate

open Real Filter

/-- The spec's velocity profile `u = U₀ exp(−y k) cos(ω t − y k)` with `k = √(ω/(2ν))`. -/
def stokesSecond (U0 ω ν y t : ℝ) : ℝ :=
  U0 * exp (-y * √(ω / (2 * ν))) * cos (ω * t - y * √(ω / (2 * ν)))

/-- First derivative in `y`: `∂u/∂y = U₀ k exp(−y k) (sin(ω t − y k) − cos(ω t − y k))`. -/
def stokesSecondDy (U0 ω ν y t : ℝ) : ℝ :=
  U0 * √(ω / (2 * ν)) * exp (-y * √(ω / (2 * ν))) *
    (sin (ω * t - y * √(ω / (2 * ν))) - cos (ω * t - y * √(ω / (2 * ν))))

/-- Second derivative in `y`: `∂²u/∂y² = −U₀ (ω/ν) exp(−y k) sin(ω t − y k)`. -/
def stokesSecondDyy (U0 ω ν y t : ℝ) : ℝ :=
  -(U0 * (ω / ν) * exp (-y * √(ω / (2 * ν))) * sin (ω * t - y * √(ω / (2 * ν))))

/-- **The profile solves the diffusion equation** `∂u/∂t = ν ∂²u/∂y²`: its `y`-derivative is
`stokesSecondDy`, the `y`-derivative of that is `stokesSecondDyy`, and its time derivative is
`ν · stokesSecondDyy`. -/
theorem stokesSecond_solves (U0 : ℝ) {ω ν : ℝ} (hω : 0 < ω) (hν : 0 < ν) (y t : ℝ) :
    HasDerivAt (fun s => stokesSecond U0 ω ν s t) (stokesSecondDy U0 ω ν y t) y ∧
      HasDerivAt (fun s => stokesSecondDy U0 ω ν s t) (stokesSecondDyy U0 ω ν y t) y ∧
      HasDerivAt (fun τ => stokesSecond U0 ω ν y τ) (ν * stokesSecondDyy U0 ω ν y t) t := by
  have hk2 : √(ω / (2 * ν)) ^ 2 = ω / (2 * ν) := Real.sq_sqrt (by positivity)
  have hk : ω / ν = 2 * √(ω / (2 * ν)) ^ 2 := by
    rw [hk2]
    field_simp
  unfold stokesSecondDyy
  rw [hk]
  set k : ℝ := √(ω / (2 * ν)) with hkdef
  have he : HasDerivAt (fun s : ℝ => exp (-s * k)) (exp (-y * k) * (-1 * k)) y :=
    ((hasDerivAt_id y).neg.mul_const k).exp
  have hc : HasDerivAt (fun s : ℝ => cos (ω * t - s * k))
      (-sin (ω * t - y * k) * -(1 * k)) y :=
    (((hasDerivAt_id y).mul_const k).const_sub (ω * t)).cos
  have hs : HasDerivAt (fun s : ℝ => sin (ω * t - s * k))
      (cos (ω * t - y * k) * -(1 * k)) y :=
    (((hasDerivAt_id y).mul_const k).const_sub (ω * t)).sin
  refine ⟨?_, ?_, ?_⟩
  · have h := (he.const_mul U0).mul hc
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun r => rfl)).congr_deriv ?_
    unfold stokesSecondDy
    ring
  · have h := (he.const_mul (U0 * k)).mul (hs.sub hc)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun r => rfl)).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  · have h := ((((hasDerivAt_id t).const_mul ω).sub_const (y * k)).cos).const_mul
      (U0 * exp (-y * k))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun r => rfl)).congr_deriv ?_
    have hω' : ω = 2 * ν * k ^ 2 := by
      rw [hkdef, hk2]
      field_simp
    simp only [id]
    linear_combination (-(U0 * exp (-y * k) * sin (ω * t - y * k))) * hω'

/-- No slip (spec `limits[0]`): at the plate, `u(0, t) = U₀ cos(ω t)`. -/
theorem stokesSecond_wall (U0 ω ν t : ℝ) : stokesSecond U0 ω ν 0 t = U0 * cos (ω * t) := by
  simp [stokesSecond]

/-- The velocity amplitude decays with height: `|u| ≤ |U₀| exp(−y √(ω/(2ν)))`. -/
theorem abs_stokesSecond_le (U0 ω ν y t : ℝ) :
    |stokesSecond U0 ω ν y t| ≤ |U0| * exp (-y * √(ω / (2 * ν))) := by
  unfold stokesSecond
  rw [abs_mul, abs_mul, abs_of_pos (exp_pos _)]
  calc |U0| * exp (-y * √(ω / (2 * ν))) * |cos (ω * t - y * √(ω / (2 * ν)))|
      ≤ |U0| * exp (-y * √(ω / (2 * ν))) * 1 :=
        mul_le_mul_of_nonneg_left (abs_cos_le_one _) (by positivity)
    _ = |U0| * exp (-y * √(ω / (2 * ν))) := mul_one _

end Stoodfast.Fields.Fluids.OscillatingPlate

#print axioms Stoodfast.Fields.Fluids.OscillatingPlate.stokesSecond_solves
#print axioms Stoodfast.Fields.Fluids.OscillatingPlate.stokesSecond_wall
#print axioms Stoodfast.Fields.Fluids.OscillatingPlate.abs_stokesSecond_le
