/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Homogeneity

/-!
# Chemistry: how an equilibrium constant changes with temperature (van 't Hoff)

**What the formula says.** For a chemical reaction with standard reaction enthalpy `ΔH₁`
at temperature `T₁` and a constant standard heat-capacity change `ΔCp`, the equilibrium
constant at a new temperature `T₂` is (Stoodfast spec `vant-hoff-equilibrium-constant`)

  `ln (K₂ / K₁) = (ΔH₁ / R)(1/T₁ − 1/T₂) + (ΔCp / R)(ln (T₂/T₁) + T₁/T₂ − 1)`,

and with `ΔCp = 0` this is the everyday van 't Hoff form `ln (K₂/K₁) = −(ΔH/R)(1/T₂ − 1/T₁)`.

## Definitions used

Each from the textbook, none assumed as an axiom.

* Standard reaction Gibbs energy `ΔG°(T) = ΔH°(T) − T ΔS°(T)`
  (P. Atkins, J. de Paula and J. Keeler, *Atkins' Physical Chemistry*, 11th ed., OUP 2018,
  Topic 3D, definition of the Gibbs energy G = H − TS).
* Equilibrium constant from `ΔG° = −R T ln K`, i.e. `K(T) = exp(−ΔG°(T) / (R T))`
  (Atkins, 11th ed., Topic 6A, Eq. 6A.14).
* Heat-capacity change: `dΔH°/dT = ΔCp` (Kirchhoff's law, Atkins Topic 2C, Eq. 2C.7a) and
  `dΔS°/dT = ΔCp / T` (Atkins Topic 3B, variation of entropy with temperature, Eq. 3B.6).

## Main results

* `gibbs_helmholtz_vant_hoff`: the *general* van 't Hoff equation
  `d(ln K)/dT = ΔH°(T) / (R T²)` for *any* differentiable `ΔH°`, `ΔS°` obeying the two
  heat-capacity relations above (it does not need `ΔCp` constant).
* `kirchhoff_H`, `kirchhoff_S`: with constant `ΔCp`, the closed forms
  `ΔH°(T) = ΔH₁ + ΔCp (T − T₁)` and `ΔS°(T) = ΔS₁ + ΔCp ln(T/T₁)` satisfy those relations.
* `vant_hoff_integrated`: the spec's closed form for `ln K₂ − ln K₁` follows exactly.
* `spec_integral_eq`: the integral in the spec's `exact` expression equals that closed
  form (fundamental theorem of calculus), so the spec and the derivation agree.
* `vant_hoff_constant_enthalpy`: the everyday form is the `ΔCp = 0` case.
* `dim_H_over_RT`, `dim_Cp_over_R`: units; the exponents are dimensionless.

## Limit of the claim

This is exact thermodynamics given the definitions. That `ΔCp` is
constant over the temperature range is a modelling assumption stated as a hypothesis.
-/

noncomputable section

namespace Stoodfast.Feasibility.Chemistry

open Real Set intervalIntegral

/-- `ln K(T) = −ΔG°(T)/(R T)` with `ΔG° = ΔH° − T ΔS°` (Atkins 11th ed., 3D and 6A.14). -/
def lnK (R : ℝ) (H S : ℝ → ℝ) (T : ℝ) : ℝ := -(H T - T * S T) / (R * T)

/-- **General van 't Hoff equation (via Gibbs–Helmholtz).** If `ΔH°' = ΔCp(T)` and
`ΔS°' = ΔCp(T)/T`, then `d(ln K)/dT = ΔH°(T)/(R T²)`. -/
theorem gibbs_helmholtz_vant_hoff (R : ℝ) (H S Cp : ℝ → ℝ) (T : ℝ) (hR : R ≠ 0)
    (hT : T ≠ 0) (hH : HasDerivAt H (Cp T) T) (hS : HasDerivAt S (Cp T / T) T) :
    HasDerivAt (lnK R H S) (H T / (R * T ^ 2)) T := by
  have hinv : HasDerivAt (fun x => (R * x)⁻¹) (-(R * 1) / (R * T) ^ 2) T :=
    ((hasDerivAt_id' T).const_mul R).inv (by simp [hR, hT])
  have h := (hH.neg.mul hinv).add (hS.div_const R)
  have hev : lnK R H S =ᶠ[nhds T] ((-H * fun x => (R * x)⁻¹) + fun x => S x / R) := by
    filter_upwards [eventually_ne_nhds hT] with x hx
    simp only [lnK, Pi.add_apply, Pi.mul_apply, Pi.neg_apply]
    field_simp
    ring
  have h2 := h.congr_of_eventuallyEq hev
  convert h2 using 1
  simp only [Pi.neg_apply]
  field_simp
  ring

/-- Closed-form standard reaction enthalpy for constant `ΔCp` (integrated Kirchhoff law). -/
def Hc (H₁ Cp T₁ : ℝ) (T : ℝ) : ℝ := H₁ + Cp * (T - T₁)
/-- Closed-form standard reaction entropy for constant `ΔCp`. -/
def Sc (S₁ Cp T₁ : ℝ) (T : ℝ) : ℝ := S₁ + Cp * log (T / T₁)

/-- Kirchhoff's law holds for the closed form: `dΔH°/dT = ΔCp`. -/
theorem kirchhoff_H (H₁ Cp T₁ T : ℝ) : HasDerivAt (Hc H₁ Cp T₁) Cp T := by
  have h : HasDerivAt (Hc H₁ Cp T₁) (Cp * 1) T := by
    unfold Hc
    exact (((hasDerivAt_id' T).sub_const T₁).const_mul Cp).const_add H₁
  simpa using h

/-- The entropy relation holds for the closed form: `dΔS°/dT = ΔCp / T` (for `T, T₁ > 0`). -/
theorem kirchhoff_S (S₁ Cp T₁ T : ℝ) (hT₁ : 0 < T₁) (hT : 0 < T) :
    HasDerivAt (Sc S₁ Cp T₁) (Cp / T) T := by
  have hd : HasDerivAt (fun x => x / T₁) (1 / T₁) T := (hasDerivAt_id' T).div_const T₁
  have hl : HasDerivAt (Sc S₁ Cp T₁) (Cp * (1 / T₁ / (T / T₁))) T := by
    unfold Sc
    exact ((hd.log (by positivity)).const_mul Cp).const_add S₁
  convert hl using 1
  field_simp

/-- **Integrated van 't Hoff equation with constant `ΔCp`** (the Stoodfast spec's form). -/
theorem vant_hoff_integrated (R H₁ S₁ Cp T₁ T₂ : ℝ) (hR : R ≠ 0) (hT₁ : 0 < T₁)
    (hT₂ : 0 < T₂) :
    lnK R (Hc H₁ Cp T₁) (Sc S₁ Cp T₁) T₂ - lnK R (Hc H₁ Cp T₁) (Sc S₁ Cp T₁) T₁ =
      H₁ / R * (1 / T₁ - 1 / T₂) + Cp / R * (log (T₂ / T₁) + T₁ / T₂ - 1) := by
  simp only [lnK, Hc, Sc, div_self hT₁.ne', log_one]
  field_simp
  ring

/-- **The spec's integral equals the closed form.** The spec writes
`ln(K₂/K₁) = ∫₁^{T₂/T₁} (ΔH₁ + ΔCp T₁ (u − 1)) / (R T₁ u²) du`. -/
theorem spec_integral_eq (R H₁ Cp T₁ T₂ : ℝ) (hR : R ≠ 0) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    ∫ u in (1:ℝ)..(T₂ / T₁), (H₁ + Cp * T₁ * (u - 1)) / (R * T₁ * u ^ 2) =
      H₁ / R * (1 / T₁ - 1 / T₂) + Cp / R * (log (T₂ / T₁) + T₁ / T₂ - 1) := by
  -- antiderivative F(u) = −H₁/(R T₁ u) + (ΔCp/R)(ln u + 1/u)
  set F : ℝ → ℝ := fun u => -H₁ / (R * T₁) * u⁻¹ + Cp / R * (log u + u⁻¹)
  have hpos : ∀ u ∈ uIcc (1:ℝ) (T₂ / T₁), 0 < u := by
    intro u hu
    rcases Set.mem_uIcc.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩
    · linarith
    · exact lt_of_lt_of_le (by positivity) h1
  have hderiv : ∀ u ∈ uIcc (1:ℝ) (T₂ / T₁),
      HasDerivAt F ((H₁ + Cp * T₁ * (u - 1)) / (R * T₁ * u ^ 2)) u := by
    intro u hu
    have hu0 : u ≠ 0 := (hpos u hu).ne'
    have h1 := ((hasDerivAt_inv hu0).const_mul (-H₁ / (R * T₁))).add
      (((hasDerivAt_log hu0).add (hasDerivAt_inv hu0)).const_mul (Cp / R))
    convert h1 using 1
    field_simp
    ring
  have hcont : ContinuousOn (fun u => (H₁ + Cp * T₁ * (u - 1)) / (R * T₁ * u ^ 2))
      (uIcc (1:ℝ) (T₂ / T₁)) := by
    exact (continuousOn_const.add (continuousOn_const.mul
      (continuousOn_id.sub continuousOn_const))).div
      (continuousOn_const.mul (continuousOn_id.pow 2))
      (fun u hu => mul_ne_zero (mul_ne_zero hR hT₁.ne') (pow_ne_zero 2 (hpos u hu).ne'))
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  simp only [F, inv_one, log_one, log_div hT₂.ne' hT₁.ne']
  field_simp
  ring

/-- **Everyday van 't Hoff form** (`ΔCp = 0`): `ln(K₂/K₁) = −(ΔH/R)(1/T₂ − 1/T₁)`. -/
theorem vant_hoff_constant_enthalpy (R H₁ S₁ T₁ T₂ : ℝ) (hR : R ≠ 0) (hT₁ : 0 < T₁)
    (hT₂ : 0 < T₂) :
    lnK R (Hc H₁ 0 T₁) (Sc S₁ 0 T₁) T₂ - lnK R (Hc H₁ 0 T₁) (Sc S₁ 0 T₁) T₁ =
      -(H₁ / R) * (1 / T₂ - 1 / T₁) := by
  rw [vant_hoff_integrated R H₁ S₁ 0 T₁ T₂ hR hT₁ hT₂]
  ring

/-- The general van 't Hoff equation holds for the constant-`ΔCp` model. -/
theorem vant_hoff_differential_constant_Cp (R H₁ S₁ Cp T₁ T : ℝ) (hR : R ≠ 0)
    (hT₁ : 0 < T₁) (hT : 0 < T) :
    HasDerivAt (lnK R (Hc H₁ Cp T₁) (Sc S₁ Cp T₁)) (Hc H₁ Cp T₁ T / (R * T ^ 2)) T :=
  gibbs_helmholtz_vant_hoff R _ _ (fun _ => Cp) T hR hT.ne' (kirchhoff_H H₁ Cp T₁ T)
    (kirchhoff_S S₁ Cp T₁ T hT₁ hT)

/-! ## Units -/

open Dim

/-- `ΔH / (R T)` is dimensionless (molar energy over molar gas constant times temperature). -/
theorem dim_H_over_RT : molarEnergy / (molarEntropy * Θ) = 1 := div_RT_eq_one_iff.2 rfl
/-- `ΔCp / R` is dimensionless. -/
theorem dim_Cp_over_R : molarEntropy / molarEntropy = 1 := div_self_eq_one _
/-- `ΔS / R` is dimensionless, so `ln K = −ΔH/(RT) + ΔS/R` is a pure number. -/
theorem dim_S_over_R : molarEntropy / molarEntropy = 1 := div_self_eq_one _

end Stoodfast.Feasibility.Chemistry

end

#print axioms Stoodfast.Feasibility.Chemistry.gibbs_helmholtz_vant_hoff
#print axioms Stoodfast.Feasibility.Chemistry.vant_hoff_integrated
#print axioms Stoodfast.Feasibility.Chemistry.spec_integral_eq
#print axioms Stoodfast.Feasibility.Chemistry.vant_hoff_differential_constant_Cp
#print axioms Stoodfast.Feasibility.Chemistry.dim_H_over_RT
