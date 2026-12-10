/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Thermodynamics.PhaseEquilibrium

/-!
# Chemistry layer · chemical equilibrium: equilibrium constant, van 't Hoff, Kirchhoff

**Definitions (from the textbook; none is an axiom).**
* Standard reaction Gibbs energy `Δ_rG°(T) = Δ_rH°(T) − T Δ_rS°(T)` — the physics-layer
  `gibbs` (P. Atkins, J. de Paula and J. Keeler, *Atkins' Physical Chemistry*, 11th ed., OUP
  2018, Topic 3D).
* Equilibrium constant from `Δ_rG° = −R T ln K` (Atkins Topic 6A, Eq. 6A.14 — to check):
  `K(T) = exp(−Δ_rG°(T)/(R T))`.
* Heat-capacity change `dΔ_rH°/dT = Δ_rC_p` (Kirchhoff's law, Atkins Topic 2C, Eq. 2C.7a —
  to check) and `dΔ_rS°/dT = Δ_rC_p/T` (Atkins Topic 3B — to check).

## Main definitions

* `lnK`, `equilibriumConstant`: `ln K = −Δ_rG°/(R T)` and `K = exp(ln K)`.
* `vantHoffK`: the Stoodfast spec `vant-hoff-equilibrium-constant`, exact form.
* `kirchhoffH`: the spec `kirchhoff-reaction-enthalpy`, exact form.

## Main results

* `neg_RT_log_K`: `Δ_rG° = −R T ln K` holds for the definition (round trip).
* `vant_hoff`: the general van 't Hoff equation `d ln K/dT = Δ_rH°(T)/(R T²)` for any heat
  capacity, re-homed on the physics-layer Gibbs–Helmholtz relation.
* `vantHoffK_eq`: the integral in `vantHoffK` evaluated.
* `vantHoffK_of_gibbs`: the spec follows from the definitions with constant `Δ_rC_p`.
* `vantHoffK_unique`: the only solution of the van 't Hoff differential equation.
* `vantHoffK_const_enthalpy`, `tendsto_vantHoffK_dCp`: the `Δ_rC_p → 0` limit, exactly and
  as a limit.
* `kirchhoffH_eq`: the integral in `kirchhoffH` evaluated.
* `kirchhoffH_unique`: the only `Δ_rH` with `dΔ_rH/dT = Δa + Δb T + Δc/T²` and the given
  value at `T₀`.
* `kirchhoffH_const_cp`, `kirchhoffH_zero_cp`: its two limits.

## Assumptions

The definitions above; the heat-capacity change, where it enters, is the Maier–Kelley form
`Δa + Δb T + Δc/T²` (constant if `Δb = Δc = 0`). No phase change.

## Not proved

Activity models and standard-state conventions behind `K`.
-/

noncomputable section

namespace Stoodfast.Chemistry

open Real Set Filter Topology Stoodfast.Physics.Thermo

/-! ## Equilibrium constant -/

/-- `ln K(T) = −Δ_rG°(T)/(R T)` (Atkins 11th ed., Eq. 6A.14). -/
def lnK (R : ℝ) (H S : ℝ → ℝ) (T : ℝ) : ℝ := -gibbs H S T / (R * T)

/-- `K(T) = exp(−Δ_rG°(T)/(R T))`. -/
def equilibriumConstant (R : ℝ) (H S : ℝ → ℝ) (T : ℝ) : ℝ := exp (lnK R H S T)

/-- `Δ_rG° = −R T ln K`. -/
theorem neg_RT_log_K (R : ℝ) (H S : ℝ → ℝ) (T : ℝ) (hR : R ≠ 0) (hT : T ≠ 0) :
    gibbs H S T = -R * T * log (equilibriumConstant R H S T) := by
  rw [equilibriumConstant, log_exp, lnK]
  field_simp

/-- **General van 't Hoff equation** `d ln K/dT = Δ_rH°(T)/(R T²)` (via Gibbs–Helmholtz). -/
theorem vant_hoff {H S : ℝ → ℝ} {R Cp T : ℝ} (hR : R ≠ 0) (hT : T ≠ 0)
    (hH : HasDerivAt H Cp T) (hS : HasDerivAt S (Cp / T) T) :
    HasDerivAt (lnK R H S) (H T / (R * T ^ 2)) T :=
  neg_gibbs_div_RT_hasDerivAt hR hT hH hS

/-! ## The integrated van 't Hoff equation (spec `vant-hoff-equilibrium-constant`) -/

/-- The spec's exact form `K₁ exp(∫₁^{T₂/T₁} (ΔH + ΔC_p T₁ (u − 1))/(R T₁ u²) du)`. -/
def vantHoffK (K₁ dH dCp R T₁ T₂ : ℝ) : ℝ :=
  K₁ * exp (∫ u in (1:ℝ)..T₂ / T₁, (dH + dCp * T₁ * (u - 1)) / (R * T₁ * u ^ 2))

/-- The van 't Hoff and Clausius–Clapeyron integrals are the same function. -/
theorem vantHoffK_eq_vapourPressureCC (K₁ dH dCp R T₁ T₂ : ℝ) :
    vantHoffK K₁ dH dCp R T₁ T₂ = vapourPressureCC K₁ dH dCp R T₁ T₂ := rfl

/-- **Integral evaluated:**
`K₂ = K₁ exp((ΔH/R)(1/T₁ − 1/T₂) + (ΔC_p/R)(ln(T₂/T₁) + T₁/T₂ − 1))`. -/
theorem vantHoffK_eq (K₁ dH dCp R T₁ T₂ : ℝ) (hR : R ≠ 0) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    vantHoffK K₁ dH dCp R T₁ T₂ =
      K₁ * exp (dH / R * (1 / T₁ - 1 / T₂) + dCp / R * (log (T₂ / T₁) + T₁ / T₂ - 1)) :=
  vapourPressureCC_eq K₁ dH dCp R T₁ T₂ hR hT₁ hT₂

/-- **The spec follows from the definitions.** With `Δ_rH°(T) = ΔH + ΔC_p (T − T₁)` and
`Δ_rS°(T) = ΔS₁ + ΔC_p ln(T/T₁)` (the unique solutions of the heat-capacity relations with
constant `ΔC_p`, see `enthalpyMK_unique`), `K(T₂) = vantHoffK (K(T₁)) ΔH ΔC_p R T₁ T₂`. -/
theorem vantHoffK_of_gibbs (R dH S₁ dCp T₁ T₂ : ℝ) (hR : R ≠ 0) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    equilibriumConstant R (enthalpyMK dH dCp 0 0 T₁) (entropyMK S₁ dCp 0 0 T₁) T₂ =
      vantHoffK (equilibriumConstant R (enthalpyMK dH dCp 0 0 T₁) (entropyMK S₁ dCp 0 0 T₁) T₁)
        dH dCp R T₁ T₂ := by
  rw [vantHoffK_eq _ _ _ _ _ _ hR hT₁ hT₂]
  simp only [equilibriumConstant, ← exp_add]
  congr 1
  simp only [lnK, gibbs, enthalpyMK_const, entropyMK_const, div_self hT₁.ne', log_one]
  field_simp
  ring

/-- **Uniqueness.** Any `K` with `dK/dT = (ΔH + ΔC_p (T − T₁))/(R T²) · K` on `T > 0`
is the spec's closed form through `(T₁, K(T₁))`. -/
theorem vantHoffK_unique {K : ℝ → ℝ} {R dH dCp T₁ : ℝ} (hR : R ≠ 0) (hT₁ : 0 < T₁)
    (hK : ∀ T, 0 < T → HasDerivAt K ((dH + dCp * (T - T₁)) / (R * T ^ 2) * K T) T)
    (T₂ : ℝ) (hT₂ : 0 < T₂) : K T₂ = vantHoffK (K T₁) dH dCp R T₁ T₂ :=
  clausius_clapeyron_unique hR hT₁ hK T₂ hT₂

/-- **Limit `ΔC_p = 0`** (constant reaction enthalpy): `K₁ exp(−(ΔH/R)(1/T₂ − 1/T₁))`. -/
theorem vantHoffK_const_enthalpy (K₁ dH R T₁ T₂ : ℝ) (hR : R ≠ 0) (hT₁ : 0 < T₁)
    (hT₂ : 0 < T₂) :
    vantHoffK K₁ dH 0 R T₁ T₂ = K₁ * exp (-(dH / R) * (1 / T₂ - 1 / T₁)) := by
  rw [vantHoffK_eq_vapourPressureCC, vapourPressureCC_const_latent _ _ _ _ _ hR hT₁ hT₂]
  congr 2
  ring

/-- **`ΔC_p → 0`** as a limit. -/
theorem tendsto_vantHoffK_dCp (K₁ dH R T₁ T₂ : ℝ) (hR : R ≠ 0) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    Tendsto (fun d => vantHoffK K₁ dH d R T₁ T₂) (𝓝 0)
      (𝓝 (K₁ * exp (-(dH / R) * (1 / T₂ - 1 / T₁)))) := by
  rw [← vantHoffK_const_enthalpy K₁ dH R T₁ T₂ hR hT₁ hT₂, vantHoffK_eq_vapourPressureCC,
    vapourPressureCC_const_latent _ _ _ _ _ hR hT₁ hT₂]
  exact tendsto_vapourPressureCC_dCp K₁ dH R T₁ T₂ hR hT₁ hT₂

/-! ## Kirchhoff's law (spec `kirchhoff-reaction-enthalpy`) -/

/-- The spec's exact form `ΔH₀ + T₀ ∫₁^{T/T₀} (Δa + Δb T₀ s + Δc/(T₀ s)²) ds`. -/
def kirchhoffH (dH0 da db dc T₀ T : ℝ) : ℝ :=
  dH0 + T₀ * ∫ s in (1:ℝ)..T / T₀, (da + db * T₀ * s + dc / (T₀ * s) ^ 2)

/-- **Integral evaluated:** the Maier–Kelley enthalpy
`ΔH₀ + Δa (T − T₀) + (Δb/2)(T² − T₀²) − Δc (1/T − 1/T₀)`. -/
theorem kirchhoffH_eq (dH0 da db dc T₀ T : ℝ) (hT₀ : 0 < T₀) (hT : 0 < T) :
    kirchhoffH dH0 da db dc T₀ T = enthalpyMK dH0 da db dc T₀ T := by
  rw [kirchhoffH, integral_cpMK da db dc T₀ T hT₀ hT, enthalpyMK]
  ring

/-- **Derivation (uniqueness).** Any reaction enthalpy with `dΔH/dT = Δa + Δb T + Δc/T²`
on `T > 0` and `ΔH(T₀) = ΔH₀` equals the spec's expression. -/
theorem kirchhoffH_unique {H : ℝ → ℝ} {dH0 da db dc T₀ : ℝ} (hT₀ : 0 < T₀)
    (hH : ∀ T, 0 < T → HasDerivAt H (cpMK da db dc T) T) (h0 : H T₀ = dH0) (T : ℝ)
    (hT : 0 < T) : H T = kirchhoffH dH0 da db dc T₀ T := by
  rw [kirchhoffH_eq _ _ _ _ _ _ hT₀ hT]
  exact enthalpyMK_unique hT₀ hH h0 T hT

/-- **Limit: constant heat-capacity change** (`Δb = Δc = 0`): `ΔH₀ + Δa (T − T₀)`. -/
theorem kirchhoffH_const_cp (dH0 da T₀ T : ℝ) (hT₀ : 0 < T₀) (hT : 0 < T) :
    kirchhoffH dH0 da 0 0 T₀ T = dH0 + da * (T - T₀) := by
  rw [kirchhoffH_eq _ _ _ _ _ _ hT₀ hT, enthalpyMK_const]

/-- **Limit: no heat-capacity change**: `ΔH₀`. -/
theorem kirchhoffH_zero_cp (dH0 T₀ T : ℝ) (hT₀ : 0 < T₀) (hT : 0 < T) :
    kirchhoffH dH0 0 0 0 T₀ T = dH0 := by
  rw [kirchhoffH_eq _ _ _ _ _ _ hT₀ hT, enthalpyMK_zero]

/-! ## Units -/

open Dim

/-- `ΔH/(R T)` and `ΔC_p/R` are dimensionless, so `ln K` is a pure number. -/
theorem dim_vant_hoff_exponent :
    molarEnergy / (molarEntropy * Θ) = 1 ∧ molarEntropy / molarEntropy = 1 :=
  ⟨by dim_eq, by dim_eq⟩

/-- `T₀ · Δc/(T₀ s)²` with `Δc` in J K mol⁻¹ is a molar energy (the Kirchhoff integrand). -/
theorem dim_kirchhoff_c_term : Θ * (molarEnergy * Θ) / Θ ^ (2 : ℤ) = molarEnergy := by dim_eq

end Stoodfast.Chemistry

end

#print axioms Stoodfast.Chemistry.neg_RT_log_K
#print axioms Stoodfast.Chemistry.vant_hoff
#print axioms Stoodfast.Chemistry.vantHoffK_eq
#print axioms Stoodfast.Chemistry.vantHoffK_of_gibbs
#print axioms Stoodfast.Chemistry.vantHoffK_unique
#print axioms Stoodfast.Chemistry.vantHoffK_const_enthalpy
#print axioms Stoodfast.Chemistry.tendsto_vantHoffK_dCp
#print axioms Stoodfast.Chemistry.kirchhoffH_eq
#print axioms Stoodfast.Chemistry.kirchhoffH_unique
#print axioms Stoodfast.Chemistry.kirchhoffH_const_cp
#print axioms Stoodfast.Chemistry.kirchhoffH_zero_cp
#print axioms Stoodfast.Chemistry.dim_vant_hoff_exponent
