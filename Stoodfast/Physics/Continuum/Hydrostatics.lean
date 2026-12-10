/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Dimension
import Stoodfast.Physics.ODE.FirstOrderLinear

/-!
# Physics layer · continuum mechanics · hydrostatic balance

**The model.** A fluid at rest under uniform gravity `g` (acting in the `−z` direction) has a
pressure field that depends on height only and obeys hydrostatic balance

  `dp/dz = −ρ(z) g`.

Sources: G. K. Batchelor, *An Introduction to Fluid Dynamics* (Cambridge, 1967), §1.4 (fluid at
rest; section number to check); L. D. Landau and E. M. Lifshitz, *Fluid Mechanics*, 2nd ed.
(Pergamon, 1987), §3 (hydrostatics).

## Main results

* `incompressible_unique` (main theorem): for constant density `ρ`, the only pressure profile
  on `[0, H]` in hydrostatic balance with `p(0) = p₀` is `p(z) = p₀ − ρ g z`.
* `incompressible_solves`: that profile is a solution.
* `isothermal_unique`: for an ideal gas at constant temperature, `ρ = p M / (R T)`, the only
  positive-height solution through `p(z₀)` is `p(z) = p(z₀) exp(−M g (z − z₀)/(R T))`
  (direct proof: `p(z) exp(M g (z − z₀)/(R T))` has zero derivative).
* `dim_hydrostatic`: units (`ρ g z` is a pressure).

## Assumptions

Fluid at rest; uniform `g`; the density law stated in each theorem.

## Not proved

Anything about fluids in motion, variable gravity, or stratified stability.
-/

noncomputable section

namespace Stoodfast.Physics.Continuum

open Real Set

/-- Hydrostatic balance `dp/dz = −ρ(z) g` at every height in `S` (Batchelor 1967, §1.4;
Landau & Lifshitz, *Fluid Mechanics*, §3). -/
def Hydrostatic (p ρ : ℝ → ℝ) (g : ℝ) (S : Set ℝ) : Prop :=
  ∀ z ∈ S, HasDerivAt p (-(ρ z) * g) z

/-- The linear pressure profile of a liquid of constant density, `p(z) = p₀ − ρ g z`. -/
def liquidPressure (p₀ ρ g z : ℝ) : ℝ := p₀ - ρ * g * z

/-- The linear profile `p(z) = p₀ − ρ g z` is in hydrostatic balance (constant density `ρ`)
at every height. -/
theorem incompressible_solves (p₀ ρ g : ℝ) (S : Set ℝ) :
    Hydrostatic (liquidPressure p₀ ρ g) (fun _ => ρ) g S := by
  intro z _
  have := ((hasDerivAt_id' z).const_mul (ρ * g)).const_sub p₀
  change HasDerivAt (fun x => p₀ - ρ * g * x) _ z
  convert this using 1; ring

/-- **Main theorem (incompressible hydrostatics).** For constant density `ρ`, any pressure profile
in hydrostatic balance on `[0, H]` with `p(0) = p₀` equals `p₀ − ρ g z` there. -/
theorem incompressible_unique {p : ℝ → ℝ} {p₀ ρ g H : ℝ}
    (hp : Hydrostatic p (fun _ => ρ) g (Icc 0 H)) (h0 : p 0 = p₀) :
    ∀ z ∈ Icc 0 H, p z = liquidPressure p₀ ρ g z := by
  have hd : ∀ z ∈ Icc 0 H, HasDerivAt (fun s => p s - liquidPressure p₀ ρ g s) 0 z := by
    intro z hz
    have := (hp z hz).sub (incompressible_solves p₀ ρ g (Icc 0 H) z hz)
    rwa [sub_self] at this
  have hK := constant_of_has_deriv_right_zero
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hd z (Ico_subset_Icc_self hz)).hasDerivWithinAt)
  intro z hz
  have := hK z hz
  simp only [liquidPressure, h0, mul_zero, sub_zero, sub_self] at this
  unfold liquidPressure; linarith

/-- The isothermal ideal-gas density `ρ = p M / (R T)` (Landau & Lifshitz, *Fluid Mechanics*,
§3, barometric formula). -/
def isothermalDensity (p : ℝ → ℝ) (M R T : ℝ) (z : ℝ) : ℝ := p z * M / (R * T)

/-- **Isothermal atmosphere.** Any pressure profile in hydrostatic balance with the isothermal
ideal-gas density on all heights equals `p(z₀) exp(−M g (z − z₀)/(R T))`. -/
theorem isothermal_unique {p : ℝ → ℝ} {M R T g : ℝ}
    (hp : Hydrostatic p (isothermalDensity p M R T) g univ) (z₀ z : ℝ) :
    p z = p z₀ * exp (-(M * g / (R * T)) * (z - z₀)) := by
  refine Physics.ODE.const_coeff_unique (fun s => (hp s (mem_univ s)).congr_deriv ?_) z₀ z
  simp only [isothermalDensity]
  ring

open Stoodfast.Dim in
/-- `ρ g z` is a pressure. -/
theorem dim_hydrostatic : (M * L ^ (-3 : ℤ)) * acceleration * L = pressure := by dim_eq

end Stoodfast.Physics.Continuum

end

#print axioms Stoodfast.Physics.Continuum.incompressible_unique
#print axioms Stoodfast.Physics.Continuum.isothermal_unique
