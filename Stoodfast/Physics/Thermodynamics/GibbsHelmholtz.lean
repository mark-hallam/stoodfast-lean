/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Thermodynamics.HeatCapacity

/-!
# Physics layer · thermodynamics · the Gibbs–Helmholtz relation

At fixed pressure, let the enthalpy `H(T)` and entropy `S(T)` of a system (or the
differences `ΔH`, `ΔS` between two states of it) obey

  `dH/dT = C_p(T)`   and   `dS/dT = C_p(T) / T`,

and let `G = H − T S` be the Gibbs energy (H. B. Callen, *Thermodynamics and an Introduction
to Thermostatistics*, 2nd ed., Wiley 1985, ch. 5 — section to check; P. Atkins, J. de Paula
and J. Keeler, *Atkins' Physical Chemistry*, 11th ed., OUP 2018, Topic 3D, Eq. 3D.5 for
`G = H − TS` and Topic 3E for the Gibbs–Helmholtz equation, Eq. 3E.10 — to check).

## Main definitions

* `gibbs`: the Gibbs energy `G(T) = H(T) − T S(T)`.
* `gibbsMK`: the Gibbs energy for the Maier–Kelley heat capacity `C_p = a + bT + c/T²`.

## Main results

* `gibbs_hasDerivAt`: `dG/dT = −S(T)` (the heat-capacity terms cancel).
* `gibbs_helmholtz`: the Gibbs–Helmholtz equation `d(G/T)/dT = −H(T)/T²`, for *any*
  heat capacity (not only a constant one).
* `neg_gibbs_div_RT_hasDerivAt`: the form used by chemistry and phase equilibrium:
  `d/dT (−G/(R T)) = H(T)/(R T²)`.
* `gibbsMK_eq`: the closed form of `G(T)` for the Maier–Kelley heat capacity.
* `gibbsMK_const`: the closed form for a constant heat capacity,
  `G(T) = H₀ − T S₀ + C_p ((T − T₀) − T ln(T/T₀))`.
* `gibbsMK_hasDerivAt`: `dG/dT = −S` for the Maier–Kelley closed form.
* `gibbs_unique`: this closed form is the only `G = H − TS` built from an `H`, `S` obeying
  the two heat-capacity relations with given values at `T₀`.
* `dim_gibbs_helmholtz`: the units of `d(G/T)/dT = −H/T²` agree.

## Assumptions

Only the two heat-capacity relations and the definition `G = H − TS` (no phase change in
the temperature range).

## Not proved

The relations `dH/dT = C_p`, `dS/dT = C_p/T` themselves (they are the
definition of `C_p` at constant pressure together with `dH = T dS` at fixed pressure).
-/

noncomputable section

namespace Stoodfast.Physics.Thermo

open Real Set

/-- The Gibbs energy `G(T) = H(T) − T S(T)` (Atkins 11th ed., Topic 3D). -/
def gibbs (H S : ℝ → ℝ) (T : ℝ) : ℝ := H T - T * S T

/-- **`dG/dT = −S`.** If `H' = C_p` and `S' = C_p/T` at `T ≠ 0`, then `G' = −S`. -/
theorem gibbs_hasDerivAt {H S : ℝ → ℝ} {Cp T : ℝ} (hT : T ≠ 0) (hH : HasDerivAt H Cp T)
    (hS : HasDerivAt S (Cp / T) T) : HasDerivAt (gibbs H S) (-S T) T := by
  have h := hH.sub ((hasDerivAt_id' T).mul hS)
  change HasDerivAt (fun x => H x - x * S x) _ T
  convert h using 1
  field_simp
  ring

/-- **Gibbs–Helmholtz equation.** `d(G/T)/dT = −H(T)/T²`. -/
theorem gibbs_helmholtz {H S : ℝ → ℝ} {Cp T : ℝ} (hT : T ≠ 0) (hH : HasDerivAt H Cp T)
    (hS : HasDerivAt S (Cp / T) T) :
    HasDerivAt (fun x => gibbs H S x / x) (-H T / T ^ 2) T := by
  have h := (gibbs_hasDerivAt hT hH hS).div (hasDerivAt_id' T) hT
  convert h using 1
  simp only [gibbs]
  field_simp
  ring

/-- **Gibbs–Helmholtz, scaled by `−1/R`.** `d/dT (−G/(R T)) = H(T)/(R T²)`. -/
theorem neg_gibbs_div_RT_hasDerivAt {H S : ℝ → ℝ} {Cp T R : ℝ} (hR : R ≠ 0) (hT : T ≠ 0)
    (hH : HasDerivAt H Cp T) (hS : HasDerivAt S (Cp / T) T) :
    HasDerivAt (fun x => -gibbs H S x / (R * x)) (H T / (R * T ^ 2)) T := by
  have h := ((gibbs_helmholtz hT hH hS).div_const R).neg
  have hev : (fun x => -gibbs H S x / (R * x)) = fun x => -(gibbs H S x / x / R) := by
    funext x
    rw [div_div, mul_comm x R, neg_div]
  rw [hev]
  convert h using 1
  field_simp

/-! ## Closed forms -/

/-- Gibbs energy for a Maier–Kelley heat capacity, from `H₀`, `S₀` at `T₀`. -/
def gibbsMK (H₀ S₀ a b c T₀ : ℝ) : ℝ → ℝ :=
  gibbs (enthalpyMK H₀ a b c T₀) (entropyMK S₀ a b c T₀)

/-- The Maier–Kelley Gibbs energy written out: `G(T) = H(T) − T S(T)` with the closed forms
of `H` and `S` for `C_p = a + bT + c/T²`. -/
theorem gibbsMK_eq (H₀ S₀ a b c T₀ T : ℝ) :
    gibbsMK H₀ S₀ a b c T₀ T =
      (H₀ + a * (T - T₀) + b / 2 * (T ^ 2 - T₀ ^ 2) - c * (1 / T - 1 / T₀))
        - T * (S₀ + a * log (T / T₀) + b * (T - T₀) - c / 2 * (1 / T ^ 2 - 1 / T₀ ^ 2)) :=
  rfl

/-- **Constant heat capacity:** `G(T) = H₀ − T S₀ + C_p ((T − T₀) − T ln(T/T₀))`. -/
theorem gibbsMK_const (H₀ S₀ Cp T₀ T : ℝ) :
    gibbsMK H₀ S₀ Cp 0 0 T₀ T = H₀ - T * S₀ + Cp * ((T - T₀) - T * log (T / T₀)) := by
  simp only [gibbsMK, gibbs, enthalpyMK_const, entropyMK_const]
  ring

/-- `dG/dT = −S` for the Maier–Kelley closed form. -/
theorem gibbsMK_hasDerivAt (H₀ S₀ a b c T₀ T : ℝ) (hT₀ : 0 < T₀) (hT : 0 < T) :
    HasDerivAt (gibbsMK H₀ S₀ a b c T₀) (-entropyMK S₀ a b c T₀ T) T :=
  gibbs_hasDerivAt hT.ne' (enthalpyMK_hasDerivAt H₀ a b c T₀ T hT.ne')
    (entropyMK_hasDerivAt S₀ a b c T₀ T hT₀ hT)

/-- **Uniqueness.** If `H' = C_p`, `S' = C_p/T` on `T > 0` with the Maier–Kelley `C_p` and
`H(T₀) = H₀`, `S(T₀) = S₀`, then `G = H − TS` is the closed form `gibbsMK`. -/
theorem gibbs_unique {H S : ℝ → ℝ} {H₀ S₀ a b c T₀ : ℝ} (hT₀ : 0 < T₀)
    (hH : ∀ T, 0 < T → HasDerivAt H (cpMK a b c T) T)
    (hS : ∀ T, 0 < T → HasDerivAt S (cpMK a b c T / T) T) (hH0 : H T₀ = H₀)
    (hS0 : S T₀ = S₀) (T : ℝ) (hT : 0 < T) :
    gibbs H S T = gibbsMK H₀ S₀ a b c T₀ T := by
  simp only [gibbsMK, gibbs, enthalpyMK_unique hT₀ hH hH0 T hT,
    entropyMK_unique hT₀ hS hS0 T hT]

/-! ## Units -/

open Dim

/-- `G/T` has the unit of an entropy, and `H/T²` that of entropy per kelvin, as
`d(G/T)/dT = −H/T²` requires. -/
theorem dim_gibbs_helmholtz : molarEnergy / Θ / Θ = molarEnergy / Θ ^ (2 : ℤ) := by dim_eq

end Stoodfast.Physics.Thermo

end

#print axioms Stoodfast.Physics.Thermo.gibbs_hasDerivAt
#print axioms Stoodfast.Physics.Thermo.gibbs_helmholtz
#print axioms Stoodfast.Physics.Thermo.neg_gibbs_div_RT_hasDerivAt
#print axioms Stoodfast.Physics.Thermo.gibbsMK_const
#print axioms Stoodfast.Physics.Thermo.gibbs_unique
#print axioms Stoodfast.Physics.Thermo.dim_gibbs_helmholtz
