/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Thermodynamics.GibbsHelmholtz
import Stoodfast.Physics.Thermodynamics.SlopeLimits
import Stoodfast.Units.Homogeneity

/-!
# Physics layer · thermodynamics · liquid–vapour equilibrium

**Clausius–Clapeyron.** A liquid is in equilibrium with its vapour when the two molar Gibbs
energies (chemical potentials) are equal. We model

* the liquid's chemical potential as a function `μ_liq(T)` of temperature only — this *is* the
  assumption that the liquid's molar volume is negligible (`(∂μ/∂p)_T = V_m ≈ 0`);
* the vapour as a perfect gas, `μ_vap(T, p) = μ°_vap(T) + R T ln(p/p°)`
  (P. Atkins, J. de Paula and J. Keeler, *Atkins' Physical Chemistry*, 11th ed., OUP 2018,
  Topic 3E, Eq. 3E.15 — to check);
* the standard Gibbs energy of vaporisation `μ°_vap(T) − μ_liq(T) = ΔH(T) − T ΔS(T)` with
  `dΔH/dT = ΔC_p`, `dΔS/dT = ΔC_p/T` (Topic 3D and the Gibbs–Helmholtz file).

Equality of chemical potentials along the curve `p(T)` then gives, through the
Gibbs–Helmholtz relation, the Clausius–Clapeyron equation `d ln p/dT = L(T)/(R T²)` with
`L = ΔH_vap` (Atkins Topic 4B, Eq. 4B.10 — to check).

**Kelvin equation.** A droplet of radius `r` holds its liquid at the extra Laplace pressure
`2γ/r`; for an incompressible liquid of molar volume `V_m` this raises its chemical potential
by `V_m · 2γ/r`, and equality with the perfect-gas vapour gives
`R T ln(p/p₀) = 2 γ V_m / r` (Atkins Topic 5B? — to check; any surface-chemistry text).

## Main definitions

* `ccExponent`: the closed-form exponent of the integrated Clausius–Clapeyron law.
* `vapourPressureCC`: the Stoodfast spec's exact integral form of the vapour pressure.
* `kelvinPressure`: `p₀ exp(2 γ V_m/(r R T))`.

## Main results

* `log_pressure_of_coexistence`: equal chemical potentials `μ_liq = μ°_vap + R T ln(p/p°)`
  give `ln p = ln p° − (μ°_vap − μ_liq)/(R T)`.
* `clausius_clapeyron`: the differential equation `d ln p/dT = L(T)/(R T²)` from equal
  chemical potentials (for any heat-capacity function).
* `vapourPressureCC_eq`: the spec's integral evaluated, `p = p₀ exp(ccExponent)`.
* `ccExponent_hasDerivAt`: the exponent has derivative `(L₀ + ΔC_p (T − T₀))/(R T²)`.
* `vapourPressure_of_coexistence`: the spec's formula follows from equal chemical
  potentials with `L(T) = L₀ + ΔC_p (T − T₀)`.
* `clausius_clapeyron_unique`: it is the only solution of the differential equation.
* `vapourPressureCC_const_latent`: `ΔC_p = 0` gives `p₀ exp(−(L₀/R)(1/T − 1/T₀))`.
* `tendsto_vapourPressureCC_dCp`: continuity as `ΔC_p → 0`.
* `vapourPressureCC_near_ref`: `p − p₀(1 + L₀(T − T₀)/(R T₀²)) = o(T − T₀)`.
* `kelvin_of_equilibrium`: from `R T ln(p/p₀) = V_m · 2γ/r` (equal chemical potentials),
  `p = p₀ exp(2 γ V_m/(r R T))`.
* `kelvin_flat`: `p → p₀` as `r → ∞`.
* `kelvin_large_droplet`: `(p − p₀)/(p₀ · 2γV_m/(rRT)) → 1` as `r → ∞`.
* `dim_latent_over_RT`: `L/(R T)` is dimensionless.
* `dim_kelvin_exponent`: the Kelvin exponent `2 γ V_m/(r R T)` is dimensionless.

## Assumptions

The models above, stated as hypotheses or definitions.

## Not proved

Non-ideal vapour, finite liquid volume, curvature dependence of `γ`.
-/

noncomputable section

namespace Stoodfast.Physics.Thermo

open Real Set Filter Topology Asymptotics

/-! ## Clausius–Clapeyron from equal chemical potentials -/

/-- Equal chemical potentials `μ_liq = μ°_vap + R T ln(p/p°)` fix `ln p`. -/
theorem log_pressure_of_coexistence {μl μv : ℝ} {R T p pstd : ℝ} (hR : R ≠ 0) (hT : T ≠ 0)
    (hp : 0 < p) (hstd : 0 < pstd) (hcoex : μl = μv + R * T * log (p / pstd)) :
    log p = log pstd + -(μv - μl) / (R * T) := by
  rw [log_div hp.ne' hstd.ne'] at hcoex
  field_simp
  linarith

/-- **Clausius–Clapeyron equation** `d ln p/dT = ΔH(T)/(R T²)`, from equal chemical
potentials on `T > 0` and `μ°_vap − μ_liq = ΔH − T ΔS`. -/
theorem clausius_clapeyron {μl μv p H S : ℝ → ℝ} {R pstd Cp T : ℝ} (hR : R ≠ 0)
    (hstd : 0 < pstd) (hT : 0 < T)
    (hp : ∀ T, 0 < T → 0 < p T)
    (hcoex : ∀ T, 0 < T → μl T = μv T + R * T * log (p T / pstd))
    (hG : ∀ T, 0 < T → μv T - μl T = gibbs H S T)
    (hH : HasDerivAt H Cp T) (hS : HasDerivAt S (Cp / T) T) :
    HasDerivAt (fun T => log (p T)) (H T / (R * T ^ 2)) T := by
  have h := (neg_gibbs_div_RT_hasDerivAt hR hT.ne' hH hS).const_add (log pstd)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hT] with x hx
  rw [log_pressure_of_coexistence hR (ne_of_gt hx) (hp x hx) hstd (hcoex x hx), hG x hx]

/-- The closed-form exponent of the integrated Clausius–Clapeyron law with a linear latent
heat `L(T) = L₀ + ΔC_p (T − T₀)`. -/
def ccExponent (R L₀ dCp T₀ T : ℝ) : ℝ :=
  L₀ / R * (1 / T₀ - 1 / T) + dCp / R * (log (T / T₀) + T₀ / T - 1)

/-- **The Stoodfast spec's exact form** (`clausius-clapeyron-vapour-pressure`):
`p₀ exp(∫₁^{T/T₀} (L₀ + ΔC_p T₀ (u − 1))/(R T₀ u²) du)`. -/
def vapourPressureCC (p₀ L₀ dCp R T₀ T : ℝ) : ℝ :=
  p₀ * exp (∫ u in (1:ℝ)..T / T₀, (L₀ + dCp * T₀ * (u - 1)) / (R * T₀ * u ^ 2))

/-- **The integral evaluated.** -/
theorem vapourPressureCC_eq (p₀ L₀ dCp R T₀ T : ℝ) (hR : R ≠ 0) (hT₀ : 0 < T₀) (hT : 0 < T) :
    vapourPressureCC p₀ L₀ dCp R T₀ T = p₀ * exp (ccExponent R L₀ dCp T₀ T) := by
  rw [vapourPressureCC, integral_linear_enthalpy_div_sq R L₀ dCp T₀ T hR hT₀ hT, ccExponent]

/-- The exponent vanishes at the reference temperature: `ccExponent … T₀ T₀ = 0`. -/
theorem ccExponent_self (R L₀ dCp T₀ : ℝ) (hT₀ : T₀ ≠ 0) : ccExponent R L₀ dCp T₀ T₀ = 0 := by
  simp [ccExponent, div_self hT₀]

/-- `d/dT ccExponent = (L₀ + ΔC_p (T − T₀))/(R T²)` for `T, T₀ > 0`: the exponent solves the
Clausius–Clapeyron equation with a linear latent heat. -/
theorem ccExponent_hasDerivAt (R L₀ dCp T₀ T : ℝ) (hR : R ≠ 0) (hT₀ : 0 < T₀) (hT : 0 < T) :
    HasDerivAt (ccExponent R L₀ dCp T₀) ((L₀ + dCp * (T - T₀)) / (R * T ^ 2)) T := by
  have hd : HasDerivAt (fun x => x / T₀) (1 / T₀) T := (hasDerivAt_id' T).div_const T₀
  have h := ((((hasDerivAt_inv hT.ne').neg).const_add (1 / T₀)).const_mul (L₀ / R)).add
    ((((hd.log (div_pos hT hT₀).ne').add
      ((hasDerivAt_inv hT.ne').const_mul T₀)).sub_const 1).const_mul (dCp / R))
  have hev : ccExponent R L₀ dCp T₀ =
      fun x => L₀ / R * (1 / T₀ + -x⁻¹) + dCp / R * (log (x / T₀) + T₀ * x⁻¹ - 1) := by
    funext x; simp only [ccExponent]; ring
  rw [hev]
  convert h using 1
  field_simp
  ring

/-- **The spec's formula follows from equal chemical potentials.** With the latent heat
`ΔH(T) = L₀ + ΔC_p (T − T₀)` and `ΔS(T) = ΔS₀ + ΔC_p ln(T/T₀)` (any `ΔS₀`), the coexistence
pressure is `p(T) = vapourPressureCC (p T₀) L₀ ΔC_p R T₀ T`. -/
theorem vapourPressure_of_coexistence {μl μv p : ℝ → ℝ} {R pstd L₀ S₀ dCp T₀ : ℝ}
    (hR : R ≠ 0) (hstd : 0 < pstd) (hT₀ : 0 < T₀) (hp : ∀ T, 0 < T → 0 < p T)
    (hcoex : ∀ T, 0 < T → μl T = μv T + R * T * log (p T / pstd))
    (hG : ∀ T, 0 < T → μv T - μl T =
      gibbs (enthalpyMK L₀ dCp 0 0 T₀) (entropyMK S₀ dCp 0 0 T₀) T)
    (T : ℝ) (hT : 0 < T) :
    p T = vapourPressureCC (p T₀) L₀ dCp R T₀ T := by
  rw [vapourPressureCC_eq _ _ _ _ _ _ hR hT₀ hT]
  have h1 := log_pressure_of_coexistence hR hT.ne' (hp T hT) hstd (hcoex T hT)
  have h0 := log_pressure_of_coexistence hR hT₀.ne' (hp T₀ hT₀) hstd (hcoex T₀ hT₀)
  rw [hG T hT] at h1
  rw [hG T₀ hT₀] at h0
  have hdiff : log (p T) = log (p T₀) + ccExponent R L₀ dCp T₀ T := by
    rw [h1, h0]
    simp only [gibbs, enthalpyMK_const, entropyMK_const, ccExponent, div_self hT₀.ne', log_one]
    field_simp
    ring
  rw [← exp_log (hp T hT), hdiff, exp_add, exp_log (hp T₀ hT₀)]

/-- **Uniqueness.** Any `p` with `dp/dT = (L₀ + ΔC_p (T − T₀))/(R T²) · p` on `T > 0`
(that is `d ln p/dT = L(T)/(R T²)`) is the spec's closed form through `(T₀, p(T₀))`. -/
theorem clausius_clapeyron_unique {p : ℝ → ℝ} {R L₀ dCp T₀ : ℝ} (hR : R ≠ 0) (hT₀ : 0 < T₀)
    (hp : ∀ T, 0 < T → HasDerivAt p ((L₀ + dCp * (T - T₀)) / (R * T ^ 2) * p T) T)
    (T : ℝ) (hT : 0 < T) :
    p T = vapourPressureCC (p T₀) L₀ dCp R T₀ T := by
  rw [vapourPressureCC_eq _ _ _ _ _ _ hR hT₀ hT,
    eq_mul_exp_of_hasDerivAt_Ioi hT₀ (fun x hx => ccExponent_hasDerivAt R L₀ dCp T₀ x hR hT₀ hx)
      hp T hT, ccExponent_self R L₀ dCp T₀ hT₀.ne', sub_zero]

/-! ## Limits -/

/-- **Constant latent heat** (`ΔC_p = 0`): `p = p₀ exp(−(L₀/R)(1/T − 1/T₀))`. -/
theorem vapourPressureCC_const_latent (p₀ L₀ R T₀ T : ℝ) (hR : R ≠ 0) (hT₀ : 0 < T₀)
    (hT : 0 < T) :
    vapourPressureCC p₀ L₀ 0 R T₀ T = p₀ * exp (-L₀ / R * (1 / T - 1 / T₀)) := by
  rw [vapourPressureCC_eq _ _ _ _ _ _ hR hT₀ hT, ccExponent]
  congr 2
  ring

/-- **`ΔC_p → 0`**: the vapour pressure tends to the constant-latent-heat form. -/
theorem tendsto_vapourPressureCC_dCp (p₀ L₀ R T₀ T : ℝ) (hR : R ≠ 0) (hT₀ : 0 < T₀)
    (hT : 0 < T) :
    Tendsto (fun d => vapourPressureCC p₀ L₀ d R T₀ T) (𝓝 0)
      (𝓝 (p₀ * exp (-L₀ / R * (1 / T - 1 / T₀)))) := by
  have hf : (fun d => vapourPressureCC p₀ L₀ d R T₀ T) =
      fun d => p₀ * exp (ccExponent R L₀ d T₀ T) := by
    funext d; exact vapourPressureCC_eq _ _ _ _ _ _ hR hT₀ hT
  rw [hf, ← vapourPressureCC_const_latent p₀ L₀ R T₀ T hR hT₀ hT,
    vapourPressureCC_eq _ _ _ _ _ _ hR hT₀ hT]
  apply Continuous.tendsto
  unfold ccExponent
  fun_prop

/-- **Temperature close to the reference:**
`p(T) − p₀ (1 + L₀ (T − T₀)/(R T₀²)) = o(T − T₀)` as `T → T₀`. -/
theorem vapourPressureCC_near_ref (p₀ L₀ dCp R T₀ : ℝ) (hR : R ≠ 0) (hT₀ : 0 < T₀) :
    (fun T => vapourPressureCC p₀ L₀ dCp R T₀ T - p₀ * (1 + L₀ * (T - T₀) / (R * T₀ ^ 2)))
      =o[𝓝 T₀] fun T => T - T₀ := by
  have hd : HasDerivAt (fun T => p₀ * exp (ccExponent R L₀ dCp T₀ T))
      (p₀ * (exp (ccExponent R L₀ dCp T₀ T₀) * ((L₀ + dCp * (T₀ - T₀)) / (R * T₀ ^ 2)))) T₀ :=
    ((ccExponent_hasDerivAt R L₀ dCp T₀ T₀ hR hT₀ hT₀).exp).const_mul p₀
  rw [ccExponent_self R L₀ dCp T₀ hT₀.ne'] at hd
  have h := hasDerivAt_iff_isLittleO.mp hd
  refine h.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [Ioi_mem_nhds hT₀] with x hx
  rw [vapourPressureCC_eq _ _ _ _ _ _ hR hT₀ hx, ccExponent_self R L₀ dCp T₀ hT₀.ne']
  simp only [exp_zero, smul_eq_mul]
  ring

/-! ## Kelvin equation for a droplet -/

/-- Kelvin vapour pressure over a droplet of radius `r`: `p₀ exp(2 γ V_m/(r R T))`. -/
def kelvinPressure (p₀ γ Vm r R T : ℝ) : ℝ := p₀ * exp (2 * γ * Vm / (r * R * T))

/-- **Kelvin equation from equal chemical potentials**: if
`R T ln(p/p₀) = V_m · (2γ/r)` (Laplace excess pressure on an incompressible liquid), then
`p = p₀ exp(2 γ V_m/(r R T))`. -/
theorem kelvin_of_equilibrium {p p₀ γ Vm r R T : ℝ} (hp : 0 < p) (hp₀ : 0 < p₀) (hR : R ≠ 0)
    (hT : T ≠ 0) (hr : r ≠ 0) (heq : R * T * log (p / p₀) = Vm * (2 * γ / r)) :
    p = kelvinPressure p₀ γ Vm r R T := by
  have hl : log (p / p₀) = 2 * γ * Vm / (r * R * T) := by
    have h2 : log (p / p₀) = Vm * (2 * γ / r) / (R * T) := by
      rw [← heq]; field_simp
    rw [h2]; field_simp
  unfold kelvinPressure
  rw [← hl, exp_log (div_pos hp hp₀)]
  field_simp

/-- The Kelvin exponent `2 γ V_m/(r R T)` tends to `0` as `r → ∞`. -/
theorem tendsto_kelvin_exponent (γ Vm R T : ℝ) :
    Tendsto (fun r => 2 * γ * Vm / (r * R * T)) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.const_mul (2 * γ * Vm / (R * T))
  rw [mul_zero] at h
  refine h.congr (fun r => ?_)
  ring

/-- **Flat surface**: `p → p₀` as `r → ∞`. -/
theorem kelvin_flat (p₀ γ Vm R T : ℝ) :
    Tendsto (fun r => kelvinPressure p₀ γ Vm r R T) atTop (𝓝 p₀) := by
  have h := ((continuous_exp.tendsto 0).comp (tendsto_kelvin_exponent γ Vm R T)).const_mul p₀
  rw [exp_zero, mul_one] at h
  exact h

/-- **Large droplet (linearised Kelvin equation)**:
`(p − p₀)/(p₀ · 2γV_m/(r R T)) → 1` as `r → ∞`. -/
theorem kelvin_large_droplet (p₀ γ Vm R T : ℝ) (hp₀ : p₀ ≠ 0) (hγ : 0 < γ) (hVm : 0 < Vm)
    (hR : 0 < R) (hT : 0 < T) :
    Tendsto (fun r => (kelvinPressure p₀ γ Vm r R T - p₀) / (p₀ * (2 * γ * Vm / (r * R * T))))
      atTop (𝓝 1) := by
  have hg : Tendsto (fun r => 2 * γ * Vm / (r * R * T)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_kelvin_exponent γ Vm R T, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact (by positivity : (0:ℝ) < 2 * γ * Vm / (r * R * T)).ne'
  refine (tendsto_exp_sub_one_div_of_tendsto hg).congr (fun r => ?_)
  unfold kelvinPressure
  rw [← mul_sub_one, mul_div_mul_left _ _ hp₀]

/-! ## Units -/

open Dim

/-- `L/(R T)` is dimensionless. -/
theorem dim_latent_over_RT : molarEnergy / (molarEntropy * Θ) = 1 :=
  div_RT_eq_one_iff.2 rfl
/-- The Kelvin exponent `2 γ V_m/(r R T)` is dimensionless (`γ` in N m⁻¹). -/
theorem dim_kelvin_exponent :
    force / L * (volume / N) / (L * molarEntropy * Θ) = 1 := by dim_eq

end Stoodfast.Physics.Thermo

end

#print axioms Stoodfast.Physics.Thermo.clausius_clapeyron
#print axioms Stoodfast.Physics.Thermo.vapourPressureCC_eq
#print axioms Stoodfast.Physics.Thermo.vapourPressure_of_coexistence
#print axioms Stoodfast.Physics.Thermo.clausius_clapeyron_unique
#print axioms Stoodfast.Physics.Thermo.vapourPressureCC_const_latent
#print axioms Stoodfast.Physics.Thermo.tendsto_vapourPressureCC_dCp
#print axioms Stoodfast.Physics.Thermo.vapourPressureCC_near_ref
#print axioms Stoodfast.Physics.Thermo.kelvin_of_equilibrium
#print axioms Stoodfast.Physics.Thermo.kelvin_flat
#print axioms Stoodfast.Physics.Thermo.kelvin_large_droplet
#print axioms Stoodfast.Physics.Thermo.dim_kelvin_exponent
