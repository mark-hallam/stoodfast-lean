/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Dimension

/-!
# Physics layer · continuum mechanics · steady circular Couette flow between rotating cylinders

**The model.** An incompressible Newtonian fluid of viscosity `μ` fills the gap `r₁ ≤ r ≤ r₂`
between two long coaxial cylinders turning at angular velocities `Ω₁` (inner) and `Ω₂` (outer).
For steady, purely azimuthal flow `v = v(r)` the azimuthal Navier–Stokes equation reduces to

  `d/dr ( (1/r) d/dr (r v) ) = 0`,

with no slip `v(r₁) = Ω₁ r₁`, `v(r₂) = Ω₂ r₂`. The shear stress is
`τ_{rθ} = μ r d/dr (v/r) = μ (v' − v/r)`, and the torque that must be applied to the inner
cylinder (length `L`) to keep it turning is `T = −2π r² L τ_{rθ}`, which is the same at every
radius. Sources: L. D. Landau and E. M. Lifshitz, *Fluid Mechanics*, 2nd ed. (Pergamon, 1987),
§18 (flow between rotating cylinders; problem numbering to check); G. K. Batchelor,
*An Introduction to Fluid Dynamics* (Cambridge, 1967), §4.5 (section number to check);
R. B. Bird, W. E. Stewart, E. N. Lightfoot, *Transport Phenomena*, 2nd ed. (Wiley, 2002),
Example 3.6-3 (tangential annular flow; example number to check).

The equation is written in derivative-pair form: `v` has derivative `v'` and
`v' + v/r` (that is `(1/r) d/dr (r v)`) has derivative `0` on `[r₁, r₂]`.

## Main results

* `couette_unique`: two solutions with the same wall values agree on `[r₁, r₂]`, and so do
  their derivatives.
* `couetteProfile_solves`, `couetteProfile_noSlip`: `v = A r + B/r` with
  `A = (Ω₂ r₂² − Ω₁ r₁²)/(r₂² − r₁²)`, `B = (Ω₁ − Ω₂) r₁² r₂²/(r₂² − r₁²)` is a solution.
* `couette_torque_eq` (main theorem): for every solution, at every radius of the gap,
  `T = 4π μ L (Ω₁ − Ω₂) r₁² r₂² / (r₂² − r₁²)`.
* `dim_torque`: units.

## Assumptions

The reduced equation and no slip (definitions); `0 < r₁ < r₂`; end effects neglected
(infinitely long cylinders, torque per length `L`).

## Not proved

The reduction from Navier–Stokes; stability (Taylor vortices appear above a critical speed
and the formula then fails).
-/

noncomputable section

namespace Stoodfast.Physics.Continuum

open Real Set

/-- Steady circular Couette flow on `[r₁, r₂]`, derivative-pair form of
`d/dr ((1/r) d/dr (r v)) = 0` (Landau & Lifshitz, *Fluid Mechanics*, §18). -/
def SolvesCouette (v v' : ℝ → ℝ) (r₁ r₂ : ℝ) : Prop :=
  ∀ r ∈ Icc r₁ r₂, HasDerivAt v (v' r) r ∧ HasDerivAt (fun s => v' s + v s / s) 0 r

/-- Shear stress `τ_{rθ} = μ (v' − v/r)` (Landau & Lifshitz, *Fluid Mechanics*, §15 and §18). -/
def shearStress (μ : ℝ) (v v' : ℝ → ℝ) (r : ℝ) : ℝ := μ * (v' r - v r / r)

/-- Torque that drives the inner cylinder, transmitted across the cylinder of radius `r`:
`T = −2π r L · r · τ_{rθ}` (force per area times area `2π r L` times arm `r`). -/
def drivingTorque (μ L : ℝ) (v v' : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(2 * π * r * L * r * shearStress μ v v' r)

/-- **Uniqueness.** Two solutions on `[r₁, r₂]`, `0 < r₁ < r₂`, with equal wall values agree, and
so do their derivatives. -/
theorem couette_unique {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h12 : r₁ < r₂) {u u' v v' : ℝ → ℝ}
    (hu : SolvesCouette u u' r₁ r₂) (hv : SolvesCouette v v' r₁ r₂)
    (ha : u r₁ = v r₁) (hb : u r₂ = v r₂) :
    ∀ r ∈ Icc r₁ r₂, u r = v r ∧ u' r = v' r := by
  -- `d' + d/r = C` with `d = u − v`.
  have hf : ∀ r ∈ Icc r₁ r₂,
      HasDerivAt (fun s => (u' s + u s / s) - (v' s + v s / s)) 0 r := by
    intro r hr
    have := (hu r hr).2.sub (hv r hr).2
    rwa [sub_self] at this
  have hC := constant_of_has_deriv_right_zero
    (fun r hr => (hf r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hf r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
  set C := (u' r₁ + u r₁ / r₁) - (v' r₁ + v r₁ / r₁) with hCdef
  -- `r d − C r²/2` is constant.
  have hg : ∀ r ∈ Icc r₁ r₂, HasDerivAt (fun s => s * (u s - v s) - C * s ^ 2 / 2) 0 r := by
    intro r hr
    have hr0 : 0 < r := h1.trans_le hr.1
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    have := ((hasDerivAt_id' r).mul ((hu r hr).1.sub (hv r hr).1)).sub
      ((h2.const_mul C).div_const 2)
    convert this using 1
    have hc := hC r hr
    rw [← hc]
    simp only [Pi.sub_apply]
    field_simp
    ring
  have hK := constant_of_has_deriv_right_zero
    (fun r hr => (hg r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hg r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
  have hbI := hK r₂ ⟨h12.le, le_rfl⟩
  simp only [ha, hb, sub_self, mul_zero, zero_sub] at hbI
  have hC0 : C = 0 := by
    have : C * ((r₂ - r₁) * (r₂ + r₁)) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exfalso
      rcases mul_eq_zero.1 h with h' | h' <;> linarith
  intro r hr
  have hr0 : 0 < r := h1.trans_le hr.1
  have h3 := hK r hr
  simp only [ha, hC0, sub_self, mul_zero, zero_mul, zero_div, sub_zero] at h3
  have hd : u r = v r := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h hr0.ne'
    · linarith
  refine ⟨hd, ?_⟩
  have := hC r hr
  rw [hC0, hd] at this
  linarith

/-- Coefficient `A = (Ω₂ r₂² − Ω₁ r₁²)/(r₂² − r₁²)` of the solid-body part. -/
def couetteA (Ω₁ Ω₂ r₁ r₂ : ℝ) : ℝ := (Ω₂ * r₂ ^ 2 - Ω₁ * r₁ ^ 2) / (r₂ ^ 2 - r₁ ^ 2)

/-- Coefficient `B = (Ω₁ − Ω₂) r₁² r₂²/(r₂² − r₁²)` of the irrotational part. -/
def couetteB (Ω₁ Ω₂ r₁ r₂ : ℝ) : ℝ := (Ω₁ - Ω₂) * r₁ ^ 2 * r₂ ^ 2 / (r₂ ^ 2 - r₁ ^ 2)

/-- The circular Couette profile `v(r) = A r + B / r` (Landau & Lifshitz, *Fluid Mechanics*,
§18). -/
def couetteProfile (Ω₁ Ω₂ r₁ r₂ : ℝ) (r : ℝ) : ℝ :=
  couetteA Ω₁ Ω₂ r₁ r₂ * r + couetteB Ω₁ Ω₂ r₁ r₂ / r

/-- Its derivative `A − B/r²`. -/
def couetteProfile' (Ω₁ Ω₂ r₁ r₂ : ℝ) (r : ℝ) : ℝ :=
  couetteA Ω₁ Ω₂ r₁ r₂ - couetteB Ω₁ Ω₂ r₁ r₂ / r ^ 2

/-- The profile `v = A r + B/r` solves the reduced Couette equation on `[r₁, r₂]`. -/
theorem couetteProfile_solves (Ω₁ Ω₂ : ℝ) {r₁ r₂ : ℝ} (h1 : 0 < r₁) :
    SolvesCouette (couetteProfile Ω₁ Ω₂ r₁ r₂) (couetteProfile' Ω₁ Ω₂ r₁ r₂) r₁ r₂ := by
  intro r hr
  have hr0 : 0 < r := h1.trans_le hr.1
  set A := couetteA Ω₁ Ω₂ r₁ r₂
  set B := couetteB Ω₁ Ω₂ r₁ r₂
  constructor
  · have := ((hasDerivAt_id' r).const_mul A).add ((hasDerivAt_inv hr0.ne').const_mul B)
    change HasDerivAt (fun s => A * s + B / s) _ r
    convert this using 1
    · funext s; simp [div_eq_mul_inv]
    · simp only [couetteProfile', A, B]; field_simp; ring
  · -- `v' + v/r = 2A` near `r`
    have hev : (fun s => couetteProfile' Ω₁ Ω₂ r₁ r₂ s + couetteProfile Ω₁ Ω₂ r₁ r₂ s / s)
        =ᶠ[nhds r] fun _ => 2 * A := by
      filter_upwards [lt_mem_nhds hr0] with s hs
      simp only [couetteProfile', couetteProfile, A]
      field_simp
      ring
    exact (hasDerivAt_const r (2 * A)).congr_of_eventuallyEq hev

/-- The profile `v = A r + B/r` meets the no-slip conditions `v(r₁) = Ω₁ r₁`,
`v(r₂) = Ω₂ r₂`. -/
theorem couetteProfile_noSlip (Ω₁ Ω₂ : ℝ) {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h12 : r₁ < r₂) :
    couetteProfile Ω₁ Ω₂ r₁ r₂ r₁ = Ω₁ * r₁ ∧ couetteProfile Ω₁ Ω₂ r₁ r₂ r₂ = Ω₂ * r₂ := by
  have hd : r₂ ^ 2 - r₁ ^ 2 ≠ 0 := by nlinarith
  have h2 : 0 < r₂ := h1.trans h12
  constructor <;>
  · simp only [couetteProfile, couetteA, couetteB]
    field_simp
    ring

/-- **Main theorem (torque between rotating cylinders).** For `0 < r₁ < r₂`, every solution of
the circular Couette equation with no slip on both cylinders transmits, across every cylinder
`r₁ ≤ r ≤ r₂`, the torque `T = 4π μ L (Ω₁ − Ω₂) r₁² r₂² / (r₂² − r₁²)`. -/
theorem couette_torque_eq {μ L Ω₁ Ω₂ r₁ r₂ : ℝ} (h1 : 0 < r₁) (h12 : r₁ < r₂)
    {v v' : ℝ → ℝ} (hv : SolvesCouette v v' r₁ r₂) (hw1 : v r₁ = Ω₁ * r₁)
    (hw2 : v r₂ = Ω₂ * r₂) :
    ∀ r ∈ Icc r₁ r₂, drivingTorque μ L v v' r =
      4 * π * μ * L * (Ω₁ - Ω₂) * r₁ ^ 2 * r₂ ^ 2 / (r₂ ^ 2 - r₁ ^ 2) := by
  have hbc := couetteProfile_noSlip Ω₁ Ω₂ h1 h12
  have heq := couette_unique h1 h12 hv (couetteProfile_solves Ω₁ Ω₂ h1)
    (hw1.trans hbc.1.symm) (hw2.trans hbc.2.symm)
  intro r hr
  have hr0 : 0 < r := h1.trans_le hr.1
  have hd : r₂ ^ 2 - r₁ ^ 2 ≠ 0 := by nlinarith
  obtain ⟨e1, e2⟩ := heq r hr
  simp only [drivingTorque, shearStress, e1, e2, couetteProfile, couetteProfile', couetteA,
    couetteB]
  field_simp
  ring

open Stoodfast.Dim in
/-- `μ L Ω r²` is a torque (an energy, N m). -/
theorem dim_torque : viscosity * L * T⁻¹ * L ^ (2 : ℤ) = energy := by dim_eq

end Stoodfast.Physics.Continuum

end

#print axioms Stoodfast.Physics.Continuum.couette_unique
#print axioms Stoodfast.Physics.Continuum.couette_torque_eq
