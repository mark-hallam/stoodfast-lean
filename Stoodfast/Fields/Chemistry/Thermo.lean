/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · chemistry · thermodynamic closed forms

Equilibrium constants, free-energy curves with a constant heat-capacity change, the
Szyszkowski surface-tension isotherm and the Fenske stage count, each tied to the
thermodynamic relation it comes from.

## Main results

* `gibbsK_unique`, `gibbsK_log`: `K = e^{−ΔG/(RT)}` is the one positive number with
  `ΔG = −RT ln K`; `gibbsK_high_temperature`: `K → 1` as `T → ∞`;
  `gibbsK_hasDerivAt_zero`: the tangent at `ΔG = 0` is `1 − ΔG/(RT)`.
* `hammett_eq_rpow`, `hammett_logb`: `e^{ρσ ln 10} = 10^{ρσ}`, so `log₁₀(k/k₀) = ρσ`;
  `hammett_hasDerivAt_zero`: the tangent at `σ = 0` is `1 + ρσ ln 10`.
* `gibbsConstCp_eq`, `enthalpyConstCp_hasDerivAt`, `entropyConstCp_hasDerivAt`,
  `gibbsConstCp_hasDerivAt`, `gibbsConstCp_melting`: the stability curve
  `ΔG(T) = ΔH (1 − T/T_m) + ΔC_p (T − T_m − T ln(T/T_m))` is `ΔH(T) − T ΔS(T)` with
  `dΔH/dT = ΔC_p`, `dΔS/dT = ΔC_p/T`, `dΔG/dT = −ΔS` and `ΔG(T_m) = 0`.
* `idealSolubility_eq`: the Schröder–van Laar solubility is `exp(−ΔG_fus(T)/(RT))` with that
  same free-energy curve; `idealSolubility_zero_dCp`: the everyday form at `ΔC_p = 0`.
* `szyszkowski_hasDerivAt`, `szyszkowski_gibbs_adsorption`, `szyszkowski_zero`: the
  Szyszkowski curve has the Langmuir surface excess `Γ_max K c/(1 + K c)` in the Gibbs
  adsorption equation `Γ = −(c/RT) dγ/dc`, and starts at the solvent value.
* `fenske_iff`: `α^N · x_B/(1 − x_B) = x_D/(1 − x_D)` exactly when `N` is the Fenske number.

## Assumptions

Ideal solution and constant `ΔC_p` (stability curve, solubility); Gibbs adsorption equation
for a dilute non-ionic solute (Szyszkowski); constant relative volatility, total reflux and
equilibrium stages, so that each stage multiplies `x/(1 − x)` by `α` (Fenske); a linear
free-energy relation (Hammett, empirical).

## Not proved

Why `ΔG = −RT ln K` holds; that `ΔC_p` is constant; the stage-by-stage column model; the
Hammett relation itself (empirical); the near-saturation limit of the Szyszkowski curve.
-/

noncomputable section

namespace Stoodfast.Fields.Chemistry.Thermo

open Real Filter Topology

/-! ## Equilibrium constant from the standard Gibbs energy -/

/-- Thermodynamic equilibrium constant, `K = e^{−ΔG/(RT)}`. -/
def gibbsK (R T dG : ℝ) : ℝ := exp (-dG / (R * T))

/-- `−RT ln K = ΔG` for the closed form. -/
theorem gibbsK_log {R T : ℝ} (dG : ℝ) (hR : R ≠ 0) (hT : T ≠ 0) :
    -(R * T) * log (gibbsK R T dG) = dG := by
  unfold gibbsK
  rw [log_exp]
  field_simp

/-- **Uniqueness.** A positive `K` with `ΔG = −RT ln K` is `e^{−ΔG/(RT)}`. -/
theorem gibbsK_unique {R T dG K : ℝ} (hR : R ≠ 0) (hT : T ≠ 0) (hK : 0 < K)
    (h : dG = -(R * T) * log K) : K = gibbsK R T dG := by
  unfold gibbsK
  have : -dG / (R * T) = log K := by
    rw [h]
    field_simp
  rw [this, exp_log hK]

/-- **High temperature** (spec `limits[1]`): `K → 1` as `T → ∞` at fixed `ΔG`. -/
theorem gibbsK_high_temperature {R : ℝ} (hR : 0 < R) (dG : ℝ) :
    Tendsto (fun T => gibbsK R T dG) atTop (𝓝 1) := by
  have h1 : Tendsto (fun T : ℝ => -dG / (R * T)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hR)
  have h2 := (continuous_exp.tendsto 0).comp h1
  rw [exp_zero] at h2
  exact h2

/-- **Small free energy** (spec `limits[0]`): `K` has slope `−1/(RT)` at `ΔG = 0`, so its
tangent there is `1 − ΔG/(RT)`. -/
theorem gibbsK_hasDerivAt_zero (R T : ℝ) :
    HasDerivAt (fun dG => gibbsK R T dG) (-1 / (R * T)) 0 := by
  have h := (((hasDerivAt_id' (0 : ℝ)).neg).div_const (R * T)).exp
  exact h.congr_deriv (by simp)

/-! ## Hammett equation -/

/-- Hammett ratio, `k/k₀ = e^{ρ σ ln 10}`. -/
def hammett (ρ σ : ℝ) : ℝ := exp (ρ * σ * log 10)

/-- The ratio is `10^{ρσ}`. -/
theorem hammett_eq_rpow (ρ σ : ℝ) : hammett ρ σ = (10 : ℝ) ^ (ρ * σ) := by
  unfold hammett
  rw [Real.rpow_def_of_pos (by norm_num)]
  ring_nf

/-- **The Hammett equation**: `log₁₀(k/k₀) = ρ σ`. -/
theorem hammett_logb (ρ σ : ℝ) : Real.logb 10 (hammett ρ σ) = ρ * σ := by
  rw [hammett_eq_rpow, Real.logb_rpow (by norm_num) (by norm_num)]

/-- **Weak substituent effect** (spec `limits[0]`): the slope in `σ` at `σ = 0` is
`ρ ln 10`, so the tangent there is `1 + ρ σ ln 10`. -/
theorem hammett_hasDerivAt_zero (ρ : ℝ) :
    HasDerivAt (fun σ => hammett ρ σ) (ρ * log 10) 0 := by
  have h := (((hasDerivAt_id' (0 : ℝ)).const_mul ρ).mul_const (log 10)).exp
  exact h.congr_deriv (by simp)

/-! ## Free energy with a constant heat-capacity change -/

/-- Free-energy change with constant `ΔC_p`, zero at `T_m`:
`ΔG(T) = ΔH (1 − T/T_m) + ΔC_p (T − T_m − T ln(T/T_m))`. -/
def gibbsConstCp (dH dCp Tm T : ℝ) : ℝ := dH * (1 - T / Tm) + dCp * (T - Tm - T * log (T / Tm))

/-- Enthalpy change with constant `ΔC_p` (Kirchhoff): `ΔH(T) = ΔH + ΔC_p (T − T_m)`. -/
def enthalpyConstCp (dH dCp Tm T : ℝ) : ℝ := dH + dCp * (T - Tm)

/-- Entropy change with constant `ΔC_p`: `ΔS(T) = ΔH/T_m + ΔC_p ln(T/T_m)`. -/
def entropyConstCp (dH dCp Tm T : ℝ) : ℝ := dH / Tm + dCp * log (T / Tm)

/-- `ΔG = ΔH(T) − T ΔS(T)`. -/
theorem gibbsConstCp_eq (dH dCp Tm T : ℝ) :
    gibbsConstCp dH dCp Tm T = enthalpyConstCp dH dCp Tm T - T * entropyConstCp dH dCp Tm T := by
  unfold gibbsConstCp enthalpyConstCp entropyConstCp
  ring

/-- `dΔH/dT = ΔC_p`. -/
theorem enthalpyConstCp_hasDerivAt (dH dCp Tm T : ℝ) :
    HasDerivAt (enthalpyConstCp dH dCp Tm) dCp T := by
  have h := (((hasDerivAt_id' T).sub_const Tm).const_mul dCp).const_add dH
  exact h.congr_deriv (mul_one _)

/-- `dΔS/dT = ΔC_p/T`. -/
theorem entropyConstCp_hasDerivAt (dH dCp : ℝ) {Tm T : ℝ} (hTm : 0 < Tm) (hT : 0 < T) :
    HasDerivAt (entropyConstCp dH dCp Tm) (dCp / T) T := by
  have h := ((((hasDerivAt_id' T).div_const Tm).log (div_ne_zero hT.ne' hTm.ne')).const_mul
    dCp).const_add (dH / Tm)
  exact h.congr_deriv (by field_simp)

/-- `dΔG/dT = −ΔS(T)`. -/
theorem gibbsConstCp_hasDerivAt (dH dCp : ℝ) {Tm T : ℝ} (hTm : 0 < Tm) (hT : 0 < T) :
    HasDerivAt (gibbsConstCp dH dCp Tm) (-entropyConstCp dH dCp Tm T) T := by
  have hH := enthalpyConstCp_hasDerivAt dH dCp Tm T
  have hS := (hasDerivAt_id' T).mul (entropyConstCp_hasDerivAt dH dCp hTm hT)
  have h := hH.sub hS
  have hfun : gibbsConstCp dH dCp Tm =
      enthalpyConstCp dH dCp Tm - fun y => y * entropyConstCp dH dCp Tm y := by
    funext y
    simp [gibbsConstCp_eq]
  have hc : T * (dCp / T) = dCp := by field_simp
  rw [hfun]
  exact h.congr_deriv (by rw [hc]; ring)

/-- `ΔG(T_m) = 0`: the two phases (or states) coexist at `T_m`. -/
theorem gibbsConstCp_melting (dH dCp : ℝ) {Tm : ℝ} (hTm : Tm ≠ 0) :
    gibbsConstCp dH dCp Tm Tm = 0 := by
  unfold gibbsConstCp
  rw [div_self hTm, log_one]
  ring

/-- **No heat-capacity change** (spec `limits[1]`, exact at `ΔC_p = 0`):
`ΔG = ΔH (1 − T/T_m)`. -/
theorem gibbsConstCp_zero_dCp (dH Tm T : ℝ) : gibbsConstCp dH 0 Tm T = dH * (1 - T / Tm) := by
  unfold gibbsConstCp
  ring

/-- **Near the melting temperature** (spec `limits[0]`): the slope of `ΔG` at `T_m` is
`−ΔH/T_m`, so the tangent there is `ΔH (T_m − T)/T_m`; `ΔC_p` enters only at second order. -/
theorem gibbsConstCp_hasDerivAt_melting (dH dCp : ℝ) {Tm : ℝ} (hTm : 0 < Tm) :
    HasDerivAt (gibbsConstCp dH dCp Tm) (-(dH / Tm)) Tm := by
  have h := gibbsConstCp_hasDerivAt dH dCp hTm hTm
  unfold entropyConstCp at h
  rwa [div_self hTm.ne', log_one, mul_zero, add_zero] at h

/-! ## Ideal solubility (Schröder–van Laar) -/

/-- Ideal mole-fraction solubility,
`x = exp(−ΔH/R (1/T − 1/T_m) + ΔC_p/R (T_m/T − 1 − ln(T_m/T)))`. -/
def idealSolubility (R dH dCp Tm T : ℝ) : ℝ :=
  exp (-dH / R * (1 / T - 1 / Tm) + dCp / R * (Tm / T - 1 - log (Tm / T)))

/-- **Solubility from the free energy of fusion.** The ideal solubility is
`exp(−ΔG_fus(T)/(RT))`, where `ΔG_fus` is the constant-`ΔC_p` free-energy curve that
vanishes at the melting point. -/
theorem idealSolubility_eq {R Tm T : ℝ} (dH dCp : ℝ) (hR : R ≠ 0) (hTm : 0 < Tm)
    (hT : 0 < T) :
    idealSolubility R dH dCp Tm T = exp (-gibbsConstCp dH dCp Tm T / (R * T)) := by
  unfold idealSolubility gibbsConstCp
  congr 1
  rw [Real.log_div hTm.ne' hT.ne', Real.log_div hT.ne' hTm.ne']
  field_simp
  ring

/-- **No heat-capacity difference** (spec `limits[0]`, exact at `ΔC_p = 0`):
`x = exp(−ΔH/R (1/T − 1/T_m))`. -/
theorem idealSolubility_zero_dCp (R dH Tm T : ℝ) :
    idealSolubility R dH 0 Tm T = exp (-dH / R * (1 / T - 1 / Tm)) := by
  unfold idealSolubility
  rw [zero_div, zero_mul, add_zero]

/-- At the melting point the ideal solubility is 1 (pure liquid solute). -/
theorem idealSolubility_melting (R dH dCp : ℝ) {Tm : ℝ} (hTm : Tm ≠ 0) :
    idealSolubility R dH dCp Tm Tm = 1 := by
  unfold idealSolubility
  rw [div_self hTm, log_one]
  simp

/-! ## Szyszkowski surface tension -/

/-- Szyszkowski isotherm, `γ(c) = γ₀ − R T Γ_max ln(1 + K c)`. -/
def szyszkowski (R T Γmax K gam0 c : ℝ) : ℝ := gam0 - R * T * Γmax * log (1 + K * c)

/-- `dγ/dc = −R T Γ_max K/(1 + K c)`. -/
theorem szyszkowski_hasDerivAt (R T Γmax gam0 : ℝ) {K c : ℝ} (h : 1 + K * c ≠ 0) :
    HasDerivAt (szyszkowski R T Γmax K gam0) (-(R * T * Γmax * K / (1 + K * c))) c := by
  have h1 := (((((hasDerivAt_id' c).const_mul K).const_add 1).log h).const_mul
    (R * T * Γmax)).const_sub gam0
  exact h1.congr_deriv (by ring)

/-- **Gibbs adsorption equation with a Langmuir monolayer.** The surface excess
`Γ = −(c/(RT)) dγ/dc` computed from the Szyszkowski curve is the Langmuir isotherm
`Γ_max K c/(1 + K c)`. -/
theorem szyszkowski_gibbs_adsorption {R T : ℝ} (Γmax K c : ℝ) (hR : R ≠ 0) (hT : T ≠ 0) :
    -(c / (R * T)) * -(R * T * Γmax * K / (1 + K * c)) = Γmax * K * c / (1 + K * c) := by
  field_simp

/-- At zero concentration the curve starts at the solvent value `γ₀`. -/
theorem szyszkowski_zero (R T Γmax K gam0 : ℝ) : szyszkowski R T Γmax K gam0 0 = gam0 := by
  simp [szyszkowski]

/-- **Dilute regime** (spec `limits[0]`): the slope at `c = 0` is `−R T Γ_max K`, so the
tangent there is `γ₀ − R T Γ_max K c`. -/
theorem szyszkowski_hasDerivAt_zero (R T Γmax K gam0 : ℝ) :
    HasDerivAt (szyszkowski R T Γmax K gam0) (-(R * T * Γmax * K)) 0 := by
  have h := szyszkowski_hasDerivAt R T Γmax gam0 (K := K) (c := 0) (by simp)
  simpa using h

/-! ## Fenske equation -/

/-- Fenske minimum number of stages, `N_min = ln(x_D/(1 − x_D) · (1 − x_B)/x_B)/ln α`. -/
def fenske (xD xB α : ℝ) : ℝ := log (xD / (1 - xD) * (1 - xB) / xB) / log α

/-- **Fenske's equation from the stage relation.** With constant relative volatility at
total reflux, `N` equilibrium stages multiply the ratio `x/(1 − x)` by `α^N`. The bottoms
ratio is carried to the distillate ratio exactly when `N` is the spec's expression. -/
theorem fenske_iff {xD xB α N : ℝ} (hD0 : 0 < xD) (hD1 : xD < 1) (hB0 : 0 < xB) (hB1 : xB < 1)
    (hα : 1 < α) :
    α ^ N * (xB / (1 - xB)) = xD / (1 - xD) ↔ N = fenske xD xB α := by
  have hα0 : 0 < α := by linarith
  have hlog : 0 < log α := Real.log_pos hα
  have h1D : 0 < 1 - xD := by linarith
  have h1B : 0 < 1 - xB := by linarith
  have hb : 0 < xB / (1 - xB) := by positivity
  have hQ : 0 < xD / (1 - xD) * (1 - xB) / xB := by positivity
  have hQe : xD / (1 - xD) / (xB / (1 - xB)) = xD / (1 - xD) * (1 - xB) / xB := by
    field_simp
  unfold fenske
  rw [← eq_div_iff hb.ne', hQe]
  constructor
  · intro h
    rw [eq_div_iff hlog.ne', ← h, Real.log_rpow hα0]
  · intro h
    have h2 : log α * N = log (xD / (1 - xD) * (1 - xB) / xB) := by
      rw [h]
      field_simp
    rw [Real.rpow_def_of_pos hα0, h2, exp_log hQ]

end Stoodfast.Fields.Chemistry.Thermo

#print axioms Stoodfast.Fields.Chemistry.Thermo.gibbsK_unique
#print axioms Stoodfast.Fields.Chemistry.Thermo.gibbsK_high_temperature
#print axioms Stoodfast.Fields.Chemistry.Thermo.hammett_logb
#print axioms Stoodfast.Fields.Chemistry.Thermo.gibbsConstCp_hasDerivAt
#print axioms Stoodfast.Fields.Chemistry.Thermo.gibbsConstCp_hasDerivAt_melting
#print axioms Stoodfast.Fields.Chemistry.Thermo.idealSolubility_eq
#print axioms Stoodfast.Fields.Chemistry.Thermo.szyszkowski_hasDerivAt
#print axioms Stoodfast.Fields.Chemistry.Thermo.fenske_iff
