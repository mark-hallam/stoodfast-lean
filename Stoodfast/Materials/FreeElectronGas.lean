/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.StatMech.FermiGas
import Stoodfast.Physics.StatMech.FermiDiracLimits

/-!
# Materials · heat capacity of the free-electron gas at fixed density

An ideal gas of electrons in a parabolic band (`FermiGas.lean`) has, per unit volume,

  `n = C (kT)^{3/2} F_{1/2}(η)`,  `u = C (kT)^{5/2} F_{3/2}(η)`.

The Fermi temperature `T_F` is fixed by the density: at `T = 0` all states up to
`E_F = k T_F` are full, `n = (2/3) C (k T_F)^{3/2}`. At fixed `n` the reduced chemical
potential `η` is then a function of `T`, and the spec's parametric form follows:

  `T = T_F (2/(3 F_{1/2}(η)))^{2/3}`,
  `c = d(u/n)/dT = k (5/2 · F_{3/2}/F_{1/2} − 9/2 · F_{1/2}/F_{−1/2})`.

## Main results

No `sorry`, no new axioms.

* `temperature_eq`, `density_paramT`: the fixed-density condition is equivalent to
  `T = T_F (2/(3F_{1/2}(η)))^{2/3}` (the spec's input map).
* `energyPerElectron_eq`: `u/n = kT F_{3/2}(η)/F_{1/2}(η)`.
* `hasDerivAt_paramT`: `dT/dη = −(T/3) F_{−1/2}/F_{1/2}` along the fixed-density curve
  (uses `fermi_hasDerivAt`: `F_j' = j F_{j−1}`).
* `heatCapacity_eq` (**the spec's target, derived**): if `η(T)` is the chemical potential at
  fixed density (it satisfies the density condition near `T₀` and is continuous at `T₀`),
  then `d(u/n)/dT` at `T₀` is `k (5/2 F_{3/2}/F_{1/2} − 9/2 F_{1/2}/F_{−1/2})` at `η(T₀)`
  (inverse-function rule plus chain rule).
* `nondegenerate_limit`: the target tends to `3/2 k` as `η → −∞` (classical equipartition;
  spec limit 2), from `FermiDiracLimits.fermi_ratio_tendsto_atBot`.

## Assumptions

The parabolic-band gas of `FermiGas.lean`; `n = (2/3) C (k T_F)^{3/2}` as the
definition of `T_F`; existence and continuity at `T₀` of the fixed-density chemical potential
`η(T)` (taken as a hypothesis: it exists because `T(η)` is continuous and strictly
decreasing, but that is not proved here).

## Not proved

Not proved here: the degenerate (Sommerfeld) limit `c ≈ (π²/2) k T/T_F` (spec limit 1); it
needs the `π²/6` Sommerfeld term of the half-integer integrals and is proved, for the same
target expression, in the separate file `Stoodfast/Materials/FreeElectronHeatCapacity.lean`
(which takes the expression as its definition; this file supplies its derivation).

## References

A. Sommerfeld, *Z. Phys.* 47, 1 (1928); N. W. Ashcroft and N. D. Mermin, *Solid
State Physics* (1976), ch. 2; J. S. Blakemore, *Solid-State Electron.* 25, 1067 (1982).
-/

noncomputable section

namespace Stoodfast.Materials.FreeElectronGas

open Real Filter Topology Set Stoodfast.Physics.FermiDirac Stoodfast.Physics.StatMech.FermiGas

/-- Density fixed by the Fermi temperature: `n = (2/3) C (k T_F)^{3/2}`. -/
def fermiDensity (C k TF : ℝ) : ℝ := C * (2 / 3) * (k * TF) ^ (3 / 2 : ℝ)

/-- Mean energy per electron `u/n`. -/
def energyPerElectron (C k T η : ℝ) : ℝ := energyDensity C k T η / density C k T η

/-- The spec's input map `T(η) = T_F (2/(3 F_{1/2}(η)))^{2/3}`. -/
def paramT (TF η : ℝ) : ℝ := TF * (2 / (3 * fermi (1 / 2) η)) ^ (2 / 3 : ℝ)

/-- The spec's target `k (5/2 F_{3/2}/F_{1/2} − 9/2 F_{1/2}/F_{−1/2})`. -/
def target (k η : ℝ) : ℝ :=
  k * (5 / 2 * fermi (3 / 2) η / fermi (1 / 2) η - 9 / 2 * fermi (1 / 2) η / fermi (-1 / 2) η)

/-- `F_{1/2}(η) > 0`. -/
lemma F12_pos (η : ℝ) : 0 < fermi (1 / 2) η := fermi_pos _ _ (by norm_num)
/-- `F_{3/2}(η) > 0`. -/
lemma F32_pos (η : ℝ) : 0 < fermi (3 / 2) η := fermi_pos _ _ (by norm_num)
/-- `F_{−1/2}(η) > 0`. -/
lemma Fm12_pos (η : ℝ) : 0 < fermi (-1 / 2) η := fermi_pos _ _ (by norm_num)

/-- The parametric temperature `T(η)` is positive when `T_F > 0`. -/
lemma paramT_pos {TF : ℝ} (hTF : 0 < TF) (η : ℝ) : 0 < paramT TF η := by
  have := F12_pos η
  unfold paramT; positivity

/-- At fixed density the temperature is `T_F (2/(3F_{1/2}(η)))^{2/3}`. -/
theorem temperature_eq {C k TF T η : ℝ} (hC : 0 < C) (hk : 0 < k) (hTF : 0 < TF) (hT : 0 < T)
    (h : density C k T η = fermiDensity C k TF) : T = paramT TF η := by
  have hF := F12_pos η
  rw [density_eq C η hk hT, fermiDensity, mul_rpow hk.le hT.le, mul_rpow hk.le hTF.le] at h
  have hk' : 0 < k ^ (3 / 2 : ℝ) := by positivity
  have h2 : T ^ (3 / 2 : ℝ) = 2 / (3 * fermi (1 / 2) η) * TF ^ (3 / 2 : ℝ) := by
    field_simp at h ⊢
    nlinarith [h]
  have h3 : T = (T ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
    rw [← rpow_mul hT.le]; norm_num
  rw [h3, h2, mul_rpow (by positivity) (by positivity), ← rpow_mul hTF.le, paramT]
  norm_num; ring

/-- Conversely `T(η)` satisfies the fixed-density condition. -/
theorem density_paramT {C k TF : ℝ} (hk : 0 < k) (hTF : 0 < TF) (η : ℝ) :
    density C k (paramT TF η) η = fermiDensity C k TF := by
  have hF := F12_pos η
  rw [density_eq C η hk (paramT_pos hTF η), fermiDensity, mul_rpow hk.le (paramT_pos hTF η).le,
    mul_rpow hk.le hTF.le, paramT, mul_rpow hTF.le (by positivity), ← rpow_mul (by positivity)]
  norm_num
  field_simp

/-- `u/n = kT F_{3/2}(η)/F_{1/2}(η)`. -/
theorem energyPerElectron_eq {C k T : ℝ} (hC : 0 < C) (hk : 0 < k) (hT : 0 < T) (η : ℝ) :
    energyPerElectron C k T η = k * T * (fermi (3 / 2) η / fermi (1 / 2) η) := by
  have hF := F12_pos η
  rw [energyPerElectron, energyDensity_eq C η hk hT, density_eq C η hk hT]
  have hkT : 0 < k * T := by positivity
  have : (k * T) ^ (5 / 2 : ℝ) = (k * T) ^ (3 / 2 : ℝ) * (k * T) := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, rpow_add_one hkT.ne']
  rw [this]
  have : 0 < (k * T) ^ (3 / 2 : ℝ) := by positivity
  field_simp

/-- Along the fixed-density curve, `dT/dη = −(T/3) F_{−1/2}/F_{1/2}`. -/
theorem hasDerivAt_paramT {TF : ℝ} (hTF : 0 < TF) (η : ℝ) :
    HasDerivAt (paramT TF)
      (-(paramT TF η / 3) * (fermi (-1 / 2) η / fermi (1 / 2) η)) η := by
  have hF := F12_pos η
  have hd := fermi_hasDerivAt (1 / 2) η (by norm_num)
  have hq : HasDerivAt (fun e => 2 / (3 * fermi (1 / 2) e))
      (-(2 * (3 * (1 / 2 * fermi (1 / 2 - 1) η))) / (3 * fermi (1 / 2) η) ^ 2) η := by
    have := (hd.const_mul 3).inv (by positivity)
    convert this.const_mul 2 using 1
    · funext e; simp [div_eq_mul_inv]
    · field_simp
  have hpow := (hq.rpow_const (p := (2 / 3 : ℝ)) (Or.inl (by positivity))).const_mul TF
  refine hpow.congr_deriv ?_
  have hq0 : 0 < 2 / (3 * fermi (1 / 2) η) := by positivity
  rw [rpow_sub_one hq0.ne', paramT]
  norm_num
  set X := (2 / (3 * fermi (1 / 2) η)) ^ (2 / 3 : ℝ)
  field_simp

/-- **Free-electron heat capacity, derived** (`materials/free-electron-heat-capacity`): at
fixed density, `d(u/n)/dT = k (5/2 F_{3/2}/F_{1/2} − 9/2 F_{1/2}/F_{−1/2})` evaluated at the
chemical potential `η(T₀)`, and `T₀ = T_F (2/(3F_{1/2}(η(T₀))))^{2/3}`. -/
theorem heatCapacity_eq {C k TF T₀ : ℝ} {ηf : ℝ → ℝ} (hC : 0 < C) (hk : 0 < k) (hTF : 0 < TF)
    (hT₀ : 0 < T₀) (hcont : ContinuousAt ηf T₀)
    (hfix : ∀ᶠ T in 𝓝 T₀, density C k T (ηf T) = fermiDensity C k TF) :
    HasDerivAt (fun T => energyPerElectron C k T (ηf T)) (target k (ηf T₀)) T₀ ∧
      T₀ = paramT TF (ηf T₀) := by
  set η₀ := ηf T₀ with hη₀
  have hTpar : ∀ᶠ T in 𝓝 T₀, paramT TF (ηf T) = T := by
    filter_upwards [hfix, Ioi_mem_nhds hT₀] with T hT hT0
    exact (temperature_eq hC hk hTF hT0 hT).symm
  have hT₀eq : T₀ = paramT TF η₀ := hTpar.self_of_nhds.symm
  have hFh := F12_pos η₀
  have hFm := Fm12_pos η₀
  have hF3 := F32_pos η₀
  set P' := -(paramT TF η₀ / 3) * (fermi (-1 / 2) η₀ / fermi (1 / 2) η₀) with hP'
  have hP'0 : P' ≠ 0 := by
    have := paramT_pos hTF η₀
    rw [hP']
    exact mul_ne_zero (neg_ne_zero.2 (by positivity)) (by positivity)
  have hη : HasDerivAt ηf P'⁻¹ T₀ :=
    HasDerivAt.of_local_left_inverse hcont (hasDerivAt_paramT hTF η₀) hP'0 hTpar
  -- the ratio `R(η) = F_{3/2}/F_{1/2}` and its derivative
  have hR : HasDerivAt (fun e => fermi (3 / 2) e / fermi (1 / 2) e)
      ((3 / 2 * fermi (3 / 2 - 1) η₀ * fermi (1 / 2) η₀ -
        fermi (3 / 2) η₀ * (1 / 2 * fermi (1 / 2 - 1) η₀)) / fermi (1 / 2) η₀ ^ 2) η₀ :=
    (fermi_hasDerivAt (3 / 2) η₀ (by norm_num)).div (fermi_hasDerivAt (1 / 2) η₀ (by norm_num))
      hFh.ne'
  have hRη := hR.comp T₀ hη
  have hG := ((hasDerivAt_id' T₀).const_mul k).mul hRη
  have heq : (fun T => energyPerElectron C k T (ηf T)) =ᶠ[𝓝 T₀]
      fun T => k * T * ((fun e => fermi (3 / 2) e / fermi (1 / 2) e) ∘ ηf) T := by
    filter_upwards [Ioi_mem_nhds hT₀] with T hT
    exact energyPerElectron_eq hC hk hT _
  refine ⟨(hG.congr_of_eventuallyEq heq).congr_deriv ?_, hT₀eq⟩
  rw [target, hP']
  simp only [Function.comp]
  rw [← hη₀]
  norm_num
  rw [← hT₀eq]
  have hFm' : fermi (-(1 / 2)) η₀ ≠ 0 := fermi_ne_zero _ _ (by norm_num)
  field_simp
  ring

/-- **Non-degenerate limit**: the target tends to `3/2 k` as `η → −∞` (equipartition). -/
theorem nondegenerate_limit (k : ℝ) : Tendsto (target k) atBot (𝓝 (3 / 2 * k)) := by
  have h1 := fermi_ratio_tendsto_atBot (3 / 2) (1 / 2) (by norm_num) (by norm_num)
  have h2 := fermi_ratio_tendsto_atBot (1 / 2) (-1 / 2) (by norm_num) (by norm_num)
  have g1 : Real.Gamma (3 / 2 + 1) = 3 / 2 * Real.Gamma (1 / 2 + 1) := by
    rw [Real.Gamma_add_one (by norm_num)]; norm_num
  have g2 : Real.Gamma (1 / 2 + 1) = 1 / 2 * Real.Gamma (-1 / 2 + 1) := by
    rw [Real.Gamma_add_one (by norm_num)]; norm_num
  have hg1 : 0 < Real.Gamma (1 / 2 + 1) := Real.Gamma_pos_of_pos (by norm_num)
  have hg2 : 0 < Real.Gamma (-1 / 2 + 1) := Real.Gamma_pos_of_pos (by norm_num)
  rw [g1, mul_div_assoc, div_self hg1.ne', mul_one] at h1
  rw [g2, mul_div_assoc, div_self hg2.ne', mul_one] at h2
  have h := ((h1.const_mul (5 / 2)).sub (h2.const_mul (9 / 2))).const_mul k
  have hv : k * (5 / 2 * (3 / 2) - 9 / 2 * (1 / 2)) = 3 / 2 * k := by ring
  rw [hv] at h
  refine h.congr fun η => ?_
  simp only [target]; ring

open Dim in
/-- `k (dimensionless)` is a heat capacity per electron, J K⁻¹. -/
theorem dim_c : SI.dim_k * (1 : Dim) = Dim.entropy := by dim_eq

end Stoodfast.Materials.FreeElectronGas

end

#print axioms Stoodfast.Materials.FreeElectronGas.temperature_eq
#print axioms Stoodfast.Materials.FreeElectronGas.density_paramT
#print axioms Stoodfast.Materials.FreeElectronGas.heatCapacity_eq
#print axioms Stoodfast.Materials.FreeElectronGas.nondegenerate_limit
