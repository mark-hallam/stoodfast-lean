/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Chemistry.Equilibrium

/-!
# Chemistry layer · electrochemistry: Nernst equation, cell voltage against temperature,
# concentration cell with transference

**Definitions (P. Atkins, J. de Paula and J. Keeler, *Atkins' Physical Chemistry*, 11th ed.,
OUP 2018, Topics 6A–6D; equation numbers to check).**
* Reaction Gibbs energy `Δ_rG = Δ_rG° + R T ln Q` (Topic 6A, Eq. 6A.10).
* Reversible cell: `Δ_rG = −n F E` and `Δ_rG° = −n F E°` (Topic 6C, Eq. 6C.2 and 6C.3).
* Temperature dependence: `Δ_rG°(T) = Δ_rH°(T) − T Δ_rS°(T)` with the Maier–Kelley
  heat-capacity change `Δ_rC_p = a + bT + c/T²` (physics-layer `HeatCapacity`,
  `GibbsHelmholtz`).
* Concentration cell with transference (a 1:1 electrolyte, electrodes reversible to the
  cation): `dE = (2 R T/F) t₋(a) d ln a±`, with the anion transference number
  `t₋(a) = t₀ + b √a` (A. J. Bard and L. R. Faulkner, *Electrochemical Methods*, 2nd ed.,
  Wiley 2001, section 2.3 — to check; the √a dependence is an empirical model).

## Main definitions

* `nernstPotential`: the Nernst potential `E° − (R T/(n F)) ln Q`.
* `cellVoltage`: the spec `reversible-cell-voltage-temperature`, exact form.
* `transferenceEMF`: the spec `transference-concentration-cell-emf`, exact form.

## Main results

* `nernst`: the Nernst equation `E = E° − (R T/(n F)) ln Q` from the three relations;
  `nernst_standard` (`Q = 1` gives `E°`) and `nernst_slope_form` (the same law written as
  `E° − R T ln Q/(n F)`).
* `cellVoltage_eq`: both integrals of `cellVoltage` evaluated.
* `cellVoltage_of_gibbs`: the spec follows from `E = −Δ_rG/(nF)` with any `Δ_rH`, `Δ_rS`
  obeying the heat-capacity relations.
* `cellVoltage_hasDerivAt`: `dE/dT = Δ_rS(T)/(n F)`.
* `cellVoltage_no_cp`, `cellVoltage_near_ref`: limits, the linear form and
  `E − [E(T₀) + ΔS₀ (T − T₀)/(nF)] = o(T − T₀)`.
* `transferenceEMF_eq`: integral evaluated, `(2RT/F)(t₀ ln(a₂/a₁) + 2b(√a₂ − √a₁))`.
* `transferenceEMF_hasDerivAt`: it solves `dE/d ln a₂ = (2RT/F) t₋(a₂)` (with `E = 0` at
  `a₂ = a₁`, `transferenceEMF_self`).
* `transferenceEMF_const`, `tendsto_transferenceEMF_b`: limits `b = 0` and `b → 0`.

## Assumptions

The relations above, as hypotheses or definitions; reversibility.

## Not proved

Liquid-junction models beyond the stated `t₋(a)`; activity coefficients.
-/

noncomputable section

namespace Stoodfast.Chemistry

open Real Set Filter Topology Asymptotics Stoodfast.Physics.Thermo

/-! ## Nernst equation (spec `nernst-electrode-potential`) -/

/-- **Nernst equation.** From `Δ_rG = Δ_rG° + R T ln Q`, `Δ_rG = −n F E`, `Δ_rG° = −n F E°`:
`E = E° − (R T/(n F)) ln Q`. -/
theorem nernst {ΔG ΔG₀ E E₀ R T n F Q : ℝ} (hn : n ≠ 0) (hF : F ≠ 0)
    (hG : ΔG = ΔG₀ + R * T * log Q) (hE : ΔG = -n * F * E) (hE₀ : ΔG₀ = -n * F * E₀) :
    E = E₀ - R * T / (n * F) * log Q := by
  rw [hE, hE₀] at hG
  field_simp
  linarith

/-- The Nernst potential. -/
def nernstPotential (E₀ R T n F Q : ℝ) : ℝ := E₀ - R * T / (n * F) * log Q

/-- **Standard-state activities** (`Q = 1`): `E = E°`. -/
theorem nernst_standard (E₀ R T n F : ℝ) : nernstPotential E₀ R T n F 1 = E₀ := by
  simp [nernstPotential]

/-- The same law with the slope written as `R T ln Q/(n F)`. -/
theorem nernst_slope_form (E₀ R T n F Q : ℝ) :
    nernstPotential E₀ R T n F Q = E₀ - R * T * log Q / (n * F) := by
  unfold nernstPotential
  ring

/-! ## Reversible cell voltage against temperature (spec
`reversible-cell-voltage-temperature`) -/

/-- The spec's exact form. -/
def cellVoltage (dH0 dS0 a b c n F T₀ T : ℝ) : ℝ :=
  -((dH0 + T₀ * ∫ u in (1:ℝ)..T / T₀, (a + b * T₀ * u + c / (T₀ ^ 2 * u ^ 2)))
    - T * (dS0 + ∫ u in (1:ℝ)..T / T₀, (a / u + b * T₀ + c / (T₀ ^ 2 * u ^ 3)))) / (n * F)

/-- **Both integrals evaluated:** `E(T) = −Δ_rG(T)/(n F)` with the Maier–Kelley
`Δ_rG = Δ_rH − T Δ_rS`. -/
theorem cellVoltage_eq (dH0 dS0 a b c n F T₀ T : ℝ) (hT₀ : 0 < T₀) (hT : 0 < T) :
    cellVoltage dH0 dS0 a b c n F T₀ T = -gibbsMK dH0 dS0 a b c T₀ T / (n * F) := by
  have hf : (fun u : ℝ => a + b * T₀ * u + c / (T₀ ^ 2 * u ^ 2)) =
      fun u => a + b * T₀ * u + c / (T₀ * u) ^ 2 := by
    funext u; rw [mul_pow]
  rw [cellVoltage, hf, integral_cpMK a b c T₀ T hT₀ hT, integral_cpMK_div a b c T₀ T hT₀ hT,
    gibbsMK_eq]
  ring

/-- **The spec follows from `E = −Δ_rG/(n F)`.** For any `Δ_rH`, `Δ_rS` with
`dΔ_rH/dT = Δ_rC_p`, `dΔ_rS/dT = Δ_rC_p/T` (Maier–Kelley) and values `ΔH₀`, `ΔS₀` at `T₀`. -/
theorem cellVoltage_of_gibbs {H S : ℝ → ℝ} {dH0 dS0 a b c n F T₀ : ℝ} (hT₀ : 0 < T₀)
    (hH : ∀ T, 0 < T → HasDerivAt H (cpMK a b c T) T)
    (hS : ∀ T, 0 < T → HasDerivAt S (cpMK a b c T / T) T) (hH0 : H T₀ = dH0)
    (hS0 : S T₀ = dS0) (T : ℝ) (hT : 0 < T) :
    -gibbs H S T / (n * F) = cellVoltage dH0 dS0 a b c n F T₀ T := by
  rw [cellVoltage_eq _ _ _ _ _ _ _ _ _ hT₀ hT, gibbs_unique hT₀ hH hS hH0 hS0 T hT]

/-- **Temperature coefficient** `dE/dT = Δ_rS(T)/(n F)`. -/
theorem cellVoltage_hasDerivAt (dH0 dS0 a b c n F T₀ T : ℝ) (hT₀ : 0 < T₀) (hT : 0 < T) :
    HasDerivAt (cellVoltage dH0 dS0 a b c n F T₀)
      (entropyMK dS0 a b c T₀ T / (n * F)) T := by
  have h := ((gibbsMK_hasDerivAt dH0 dS0 a b c T₀ T hT₀ hT).neg).div_const (n * F)
  rw [neg_neg] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hT] with x hx
  rw [cellVoltage_eq _ _ _ _ _ _ _ _ _ hT₀ hx, Pi.neg_apply]

/-- **Limit: no heat-capacity change** — the linear form `−(ΔH₀ − T ΔS₀)/(n F)`. -/
theorem cellVoltage_no_cp (dH0 dS0 n F T₀ T : ℝ) (hT₀ : 0 < T₀) (hT : 0 < T) :
    cellVoltage dH0 dS0 0 0 0 n F T₀ T = -(dH0 - T * dS0) / (n * F) := by
  rw [cellVoltage_eq _ _ _ _ _ _ _ _ _ hT₀ hT, gibbsMK_eq]
  ring

/-- **Limit: temperature close to the reference** —
`E(T) − [−(ΔH₀ − T₀ΔS₀)/(nF) + ΔS₀ (T − T₀)/(nF)] = o(T − T₀)`. -/
theorem cellVoltage_near_ref (dH0 dS0 a b c n F T₀ : ℝ) (hT₀ : 0 < T₀) :
    (fun T => cellVoltage dH0 dS0 a b c n F T₀ T -
        (-(dH0 - T₀ * dS0) / (n * F) + dS0 * (T - T₀) / (n * F))) =o[𝓝 T₀]
      fun T => T - T₀ := by
  have h := hasDerivAt_iff_isLittleO.mp (cellVoltage_hasDerivAt dH0 dS0 a b c n F T₀ T₀ hT₀ hT₀)
  rw [entropyMK_self _ _ _ _ _ hT₀.ne', cellVoltage_eq _ _ _ _ _ _ _ _ _ hT₀ hT₀] at h
  refine h.congr' (Eventually.of_forall fun T => ?_) (EventuallyEq.refl _ _)
  simp only [gibbsMK, gibbs, enthalpyMK_self, entropyMK_self _ _ _ _ _ hT₀.ne', smul_eq_mul]
  ring

/-! ## Concentration cell with transference (spec `transference-concentration-cell-emf`) -/

/-- The spec's exact form `(2 R T/F) ∫_{ln a₁}^{ln a₂} (t₀ + b e^{u/2}) du`. -/
def transferenceEMF (R T F t₀ b a₁ a₂ : ℝ) : ℝ :=
  2 * R * T / F * ∫ u in log a₁..log a₂, (t₀ + b * exp (u / 2))

/-- `u ↦ t₀ u + 2b e^{u/2}` is an antiderivative of `t₀ + b e^{u/2}`. -/
theorem hasDerivAt_transference_antideriv (t₀ b u : ℝ) :
    HasDerivAt (fun u => t₀ * u + 2 * b * exp (u / 2)) (t₀ + b * exp (u / 2)) u := by
  have h := ((hasDerivAt_id' u).const_mul t₀).add
    ((((hasDerivAt_id' u).div_const 2).exp).const_mul (2 * b))
  convert h using 1
  ring

/-- `∫ₓʸ (t₀ + b e^{u/2}) du = (t₀ y + 2b e^{y/2}) − (t₀ x + 2b e^{x/2})`. -/
theorem integral_transference (t₀ b x y : ℝ) :
    ∫ u in x..y, (t₀ + b * exp (u / 2)) =
      t₀ * y + 2 * b * exp (y / 2) - (t₀ * x + 2 * b * exp (x / 2)) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAt_transference_antideriv t₀ b u)
    (by apply Continuous.intervalIntegrable; fun_prop)

/-- For `a > 0`, `exp(ln a / 2) = √a`. -/
theorem exp_log_div_two {a : ℝ} (ha : 0 < a) : exp (log a / 2) = sqrt a := by
  rw [sqrt_eq_rpow, rpow_def_of_pos ha]
  ring_nf

/-- **Integral evaluated:** `(2RT/F)(t₀ ln(a₂/a₁) + 2b(√a₂ − √a₁))`. -/
theorem transferenceEMF_eq (R T F t₀ b a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    transferenceEMF R T F t₀ b a₁ a₂ =
      2 * R * T / F * (t₀ * log (a₂ / a₁) + 2 * b * (sqrt a₂ - sqrt a₁)) := by
  rw [transferenceEMF, integral_transference, exp_log_div_two ha₁, exp_log_div_two ha₂,
    log_div ha₂.ne' ha₁.ne']
  ring

/-- **The spec solves the cell model:** as a function of `ℓ = ln a₂`,
`dE/dℓ = (2RT/F) t₋(a₂)` with `t₋(a) = t₀ + b √a`, and `E = 0` when `a₂ = a₁`. -/
theorem transferenceEMF_hasDerivAt (R T F t₀ b a₁ ℓ : ℝ) :
    HasDerivAt (fun ℓ => transferenceEMF R T F t₀ b a₁ (exp ℓ))
      (2 * R * T / F * (t₀ + b * sqrt (exp ℓ))) ℓ := by
  have h := ((hasDerivAt_transference_antideriv t₀ b ℓ).sub_const
    (t₀ * log a₁ + 2 * b * exp (log a₁ / 2))).const_mul (2 * R * T / F)
  rw [← exp_log_div_two (exp_pos ℓ), log_exp]
  convert h using 1
  funext x
  simp only [transferenceEMF, log_exp, integral_transference]

/-- The cell with equal activities on both sides has zero EMF. -/
theorem transferenceEMF_self (R T F t₀ b a₁ : ℝ) : transferenceEMF R T F t₀ b a₁ a₁ = 0 := by
  simp [transferenceEMF]

/-- **Limit: constant transference number** (`b = 0`): `2 t₀ R T ln(a₂/a₁)/F`. -/
theorem transferenceEMF_const (R T F t₀ a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    transferenceEMF R T F t₀ 0 a₁ a₂ = 2 * t₀ * R * T / F * log (a₂ / a₁) := by
  rw [transferenceEMF_eq _ _ _ _ _ _ _ ha₁ ha₂]
  ring

/-- **`b → 0`** as a limit. -/
theorem tendsto_transferenceEMF_b (R T F t₀ a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    Tendsto (fun b => transferenceEMF R T F t₀ b a₁ a₂) (𝓝 0)
      (𝓝 (2 * t₀ * R * T / F * log (a₂ / a₁))) := by
  rw [← transferenceEMF_const R T F t₀ a₁ a₂ ha₁ ha₂]
  have hf : (fun b => transferenceEMF R T F t₀ b a₁ a₂) = fun b =>
      2 * R * T / F * (t₀ * log (a₂ / a₁) + 2 * b * (sqrt a₂ - sqrt a₁)) := by
    funext b; exact transferenceEMF_eq _ _ _ _ _ _ _ ha₁ ha₂
  rw [hf, transferenceEMF_eq _ _ _ _ _ _ _ ha₁ ha₂]
  exact (Continuous.tendsto (by fun_prop) 0)

/-! ## Units -/

open Dim

/-- `R T/(n F)` is a voltage. -/
theorem dim_RT_over_F : molarEntropy * Θ / (charge * N⁻¹) = voltage := by dim_eq
/-- `Δ_rG/(n F)` (molar energy over charge per mole) is a voltage. -/
theorem dim_gibbs_over_F : molarEnergy / (charge * N⁻¹) = voltage := by dim_eq

end Stoodfast.Chemistry

end

#print axioms Stoodfast.Chemistry.nernst
#print axioms Stoodfast.Chemistry.nernst_standard
#print axioms Stoodfast.Chemistry.cellVoltage_eq
#print axioms Stoodfast.Chemistry.cellVoltage_of_gibbs
#print axioms Stoodfast.Chemistry.cellVoltage_hasDerivAt
#print axioms Stoodfast.Chemistry.cellVoltage_no_cp
#print axioms Stoodfast.Chemistry.cellVoltage_near_ref
#print axioms Stoodfast.Chemistry.transferenceEMF_eq
#print axioms Stoodfast.Chemistry.transferenceEMF_hasDerivAt
#print axioms Stoodfast.Chemistry.transferenceEMF_const
#print axioms Stoodfast.Chemistry.tendsto_transferenceEMF_b
#print axioms Stoodfast.Chemistry.dim_RT_over_F
