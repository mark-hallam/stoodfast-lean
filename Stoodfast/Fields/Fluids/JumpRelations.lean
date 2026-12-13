/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · fluids · jump relations from the conservation laws

Three closed forms that are pure consequences of the integral balances of mass, momentum and
energy across a sudden change of state: the hydraulic jump, the sudden expansion of a duct and
the shock wave. In each case the balances are hypotheses and the closed form is the conclusion.

## Main results

* `sequentDepth_derived` (spec `hydraulic-jump-sequent-depth`): mass and momentum balance across
  a jump in a horizontal rectangular channel force the Bélanger depth
  `y₂ = y₁ (√(1 + 8 V₁²/(g y₁)) − 1)/2`.
* `sequentDepth_critical`: at upstream Froude number one (`V₁² = g y₁`) the depth is unchanged.
* `bordaCarnot_derived` (spec `borda-carnot-expansion-loss`): continuity, the momentum balance
  with the upstream pressure acting on the whole downstream area, and the definition of head loss
  give `h_L = V₁²/(2g) (1 − A₁/A₂)²`.
* `bordaCarnot_reservoir`: `h_L → V₁²/(2g)` as `A₂ → ∞` (spec `limits[0]`).
* `hugoniot_energy_derived` (spec `hugoniot-energy-jump`): the three Rankine–Hugoniot jump
  conditions give `e₂ − e₁ = (p₁ + p₂)(v₁ − v₂)/2`, for any equation of state.

## Assumptions

Hydraulic jump: horizontal frictionless rectangular channel, hydrostatic pressure and uniform
velocity at both sections (H. Chanson, *The Hydraulics of Open Channel Flow*, 2nd ed., 2004,
to check). Sudden expansion: uniform velocities, upstream pressure on the whole face of the
expansion, no wall friction (the Borda–Carnot assumptions). Shock: steady one-dimensional flow
with mass flux `m`, velocities `u = m v` (Courant and Friedrichs, *Supersonic Flow and Shock
Waves*, 1948, to check).

## Not proved

The balances themselves (they are the hypotheses); the head loss of the hydraulic jump; the
strong- and weak-jump expansions of the hydraulic-jump spec; the strong- and weak-shock forms
of the Hugoniot spec, which are approximations in a second variable.
-/

noncomputable section

namespace Stoodfast.Fields.Fluids.JumpRelations

open Real Filter Topology

/-! ## Hydraulic jump -/

/-- Bélanger sequent depth `y₂ = y₁ (√(1 + 8 V₁²/(g y₁)) − 1)/2`. -/
def sequentDepth (g y1 V1 : ℝ) : ℝ := y1 * (√(1 + 8 * V1 ^ 2 / (g * y1)) - 1) / 2

/-- **Bélanger equation derived.** In a horizontal rectangular channel let the depths be
`y₁ ≠ y₂` (both positive) and the mean velocities `V₁, V₂`. Mass balance `V₁ y₁ = V₂ y₂` and
momentum balance `V₁ y₁ V₁ + g y₁²/2 = V₁ y₁ V₂ + g y₂²/2` (per unit width and density) force
`y₂` to be the sequent depth. -/
theorem sequentDepth_derived {g y1 y2 V1 V2 : ℝ} (hg : 0 < g) (h1 : 0 < y1) (h2 : 0 < y2)
    (hne : y2 ≠ y1) (hmass : V1 * y1 = V2 * y2)
    (hmom : V1 * y1 * V1 + g * y1 ^ 2 / 2 = V1 * y1 * V2 + g * y2 ^ 2 / 2) :
    y2 = sequentDepth g y1 V1 := by
  have hq : 2 * V1 ^ 2 * y1 = g * y2 * (y2 + y1) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination (2 * y2) * hmom - (2 * V1 * y1) * hmass
  have hsq : 1 + 8 * V1 ^ 2 / (g * y1) = ((2 * y2 + y1) / y1) ^ 2 := by
    have h8 : 8 * V1 ^ 2 / (g * y1) = 4 * y2 * (y2 + y1) / y1 ^ 2 := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      linear_combination (4 * y1) * hq
    rw [h8]
    field_simp
    ring
  unfold sequentDepth
  rw [hsq, Real.sqrt_sq (by positivity)]
  field_simp
  ring

/-- At upstream Froude number one (`V₁² = g y₁`) the sequent depth equals the upstream depth:
there is no jump. -/
theorem sequentDepth_critical {g y1 V1 : ℝ} (hg : 0 < g) (h1 : 0 < y1) (hF : V1 ^ 2 = g * y1) :
    sequentDepth g y1 V1 = y1 := by
  unfold sequentDepth
  rw [hF, mul_div_cancel_right₀ _ (by positivity)]
  rw [show (1 : ℝ) + 8 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ring

/-! ## Sudden expansion (Borda–Carnot) -/

/-- Borda–Carnot head loss `h_L = V₁²/(2g) (1 − A₁/A₂)²`. -/
def bordaCarnot (g v1 A1 A2 : ℝ) : ℝ := v1 ^ 2 / (2 * g) * (1 - A1 / A2) ^ 2

/-- **Borda–Carnot loss derived.** Continuity `v₁ A₁ = v₂ A₂`, the momentum balance with the
upstream pressure `p₁` acting on the whole downstream area,
`p₁ A₂ + ρ v₁² A₁ = p₂ A₂ + ρ v₂² A₂`, and the definition of the head loss by the mechanical
energy balance `p₁/(ρ g) + v₁²/(2g) = p₂/(ρ g) + v₂²/(2g) + h_L` give the spec's formula. -/
theorem bordaCarnot_derived {g ρ v1 v2 A1 A2 p1 p2 hL : ℝ} (hg : g ≠ 0) (hρ : ρ ≠ 0)
    (hA2 : A2 ≠ 0) (hcont : v1 * A1 = v2 * A2)
    (hmom : p1 * A2 + ρ * v1 ^ 2 * A1 = p2 * A2 + ρ * v2 ^ 2 * A2)
    (hen : p1 / (ρ * g) + v1 ^ 2 / (2 * g) = p2 / (ρ * g) + v2 ^ 2 / (2 * g) + hL) :
    hL = bordaCarnot g v1 A1 A2 := by
  have h1 : p1 + ρ * v1 * v2 = p2 + ρ * v2 ^ 2 := by
    apply mul_right_cancel₀ hA2
    linear_combination hmom - ρ * v1 * hcont
  have hv2 : v2 = v1 * A1 / A2 := by
    field_simp
    linarith
  have hp : p1 = p2 + ρ * (v2 ^ 2 - v1 * v2) := by linarith
  have hL' : hL = (p1 - p2) / (ρ * g) + (v1 ^ 2 - v2 ^ 2) / (2 * g) := by
    linear_combination -hen
  rw [hL', hp, hv2]
  unfold bordaCarnot
  field_simp
  ring

/-- Discharge into a large reservoir (spec `limits[0]`): `h_L → V₁²/(2g)` as `A₂ → ∞`. -/
theorem bordaCarnot_reservoir (g v1 A1 : ℝ) :
    Tendsto (fun A2 => bordaCarnot g v1 A1 A2) atTop (𝓝 (v1 ^ 2 / (2 * g))) := by
  have h : Tendsto (fun A2 : ℝ => A1 / A2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have := (((tendsto_const_nhds (x := (1 : ℝ))).sub h).pow 2).const_mul (v1 ^ 2 / (2 * g))
  simpa [bordaCarnot] using this

/-! ## Shock wave (Rankine–Hugoniot) -/

/-- **Hugoniot energy relation derived.** With mass flux `m` (so the velocities relative to the
shock are `m v₁`, `m v₂`), the momentum jump condition `p₁ + m (m v₁) = p₂ + m (m v₂)` and the
energy jump condition `e₁ + p₁ v₁ + (m v₁)²/2 = e₂ + p₂ v₂ + (m v₂)²/2` give
`e₂ − e₁ = (p₁ + p₂)(v₁ − v₂)/2`. No equation of state is used. -/
theorem hugoniot_energy_derived {m p1 p2 v1 v2 e1 e2 : ℝ}
    (hmom : p1 + m * (m * v1) = p2 + m * (m * v2))
    (hen : e1 + p1 * v1 + (m * v1) ^ 2 / 2 = e2 + p2 * v2 + (m * v2) ^ 2 / 2) :
    e2 - e1 = (p1 + p2) * (v1 - v2) / 2 := by
  linear_combination (-1 : ℝ) * hen + ((v1 + v2) / 2) * hmom

end Stoodfast.Fields.Fluids.JumpRelations

#print axioms Stoodfast.Fields.Fluids.JumpRelations.sequentDepth_derived
#print axioms Stoodfast.Fields.Fluids.JumpRelations.sequentDepth_critical
#print axioms Stoodfast.Fields.Fluids.JumpRelations.bordaCarnot_derived
#print axioms Stoodfast.Fields.Fluids.JumpRelations.bordaCarnot_reservoir
#print axioms Stoodfast.Fields.Fluids.JumpRelations.hugoniot_energy_derived
