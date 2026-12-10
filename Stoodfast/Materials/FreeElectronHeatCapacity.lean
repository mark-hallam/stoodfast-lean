/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.StatMech.SommerfeldExpansion

/-!
# Materials · electronic heat capacity of a free-electron gas: its two limits

For an ideal three-dimensional Fermi gas at fixed density the heat capacity per electron is,
at any degeneracy (R. K. Pathria and P. D. Beale, *Statistical Mechanics*, 3rd ed. (2011),
ch. 8, written with unnormalised integrals `F_j = Γ(j+1) f_{j+1}`),

  `C_e = k_B (5/2 · F_{3/2}(η)/F_{1/2}(η) − 9/2 · F_{1/2}(η)/F_{−1/2}(η))`,

with the temperature fixed by the density through `T = T_F (2/(3 F_{1/2}(η)))^{2/3}`.
These two expressions are taken here as the spec's parametric definition (parameter `η`);
they are NOT derived in this file from the grand-canonical ensemble.

## Main results

* `spec_free_electron_heat_capacity_degenerate`: the Sommerfeld (metal) limit:
  `C_e / (π²/2 · k_B T/T_F) → 1` as `η → +∞` (A. Sommerfeld, *Z. Phys.* 47, 1 (1928);
  Ashcroft and Mermin, *Solid State Physics* (1976), ch. 2). It rests on the second-order
  Sommerfeld term for the half-integer orders `3/2, 1/2, −1/2`
  (`Stoodfast.Physics.FermiDirac.fermi_sommerfeld_second`).
* `spec_free_electron_heat_capacity_classical`: the classical limit `C_e → 3/2 k_B`
  as `η → −∞` (equipartition).

## Not proved

The heat-capacity formula itself from statistical mechanics; the
next-order correction `−3π²/10 (T/T_F)²`; that real metals are free-electron gases.
-/

noncomputable section

namespace Stoodfast.Materials.FreeElectron

open Real Filter Topology Stoodfast.Physics.FermiDirac

/-- Spec `free-electron-heat-capacity`, input: `T = T_F (2/(3 F_{1/2}(η)))^{2/3}`. -/
def temperature (TF η : ℝ) : ℝ := TF * (2 / (3 * fermi (1 / 2) η)) ^ (2 / 3 : ℝ)

/-- Spec `free-electron-heat-capacity`, target:
`C_e = k_B (5/2 F_{3/2}/F_{1/2} − 9/2 F_{1/2}/F_{−1/2})`. -/
def heatCapacity (kB η : ℝ) : ℝ :=
  kB * (5 / 2 * fermi (3 / 2) η / fermi (1 / 2) η - 9 / 2 * fermi (1 / 2) η / fermi (-1 / 2) η)

/-- **Degenerate (Sommerfeld) limit** of spec `free-electron-heat-capacity`:
`C_e / (π²/2 · k_B T / T_F) → 1` as `η → +∞`. -/
theorem spec_free_electron_heat_capacity_degenerate (kB TF : ℝ) (hkB : 0 < kB) (hTF : 0 < TF) :
    Tendsto (fun η => heatCapacity kB η / (π ^ 2 / 2 * kB * temperature TF η / TF)) atTop
      (𝓝 1) := by
  -- the normalised integrals `G_j = (j+1) F_j / η^{j+1}` and their second-order terms
  have r3 := fermi_sommerfeld_second (3 / 2) (by norm_num) (by norm_num)
  have r1 := fermi_sommerfeld_second (1 / 2) (by norm_num) (by norm_num)
  have rm := fermi_sommerfeld_second (-1 / 2) (by norm_num) (by norm_num)
  have hinv2 : Tendsto (fun η : ℝ => η⁻¹ ^ 2) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
    simpa using this
  have hG : ∀ (G : ℝ → ℝ) (c : ℝ), Tendsto (fun η => η ^ 2 * (G η - 1)) atTop (𝓝 c) →
      Tendsto G atTop (𝓝 1) := by
    intro G c h
    have := (h.mul hinv2).add_const 1
    rw [mul_zero, zero_add] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with η hη
    have h1 : η⁻¹ ^ 2 * η ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hη.ne', one_pow]
    linear_combination (G η - 1) * h1
  have g1 := hG (fun η => (1 / 2 + 1) * fermi (1 / 2) η / η ^ (1 / 2 + 1 : ℝ)) _ r1
  have gm := hG (fun η => (-1 / 2 + 1) * fermi (-1 / 2) η / η ^ (-1 / 2 + 1 : ℝ)) _ rm
  have g1p := g1.rpow_const (p := 2 / 3) (Or.inl one_ne_zero)
  rw [one_rpow] at g1p
  have hA := (r3.add rm).sub (r1.const_mul 2)
  have hB := ((r3.mul rm).sub (r1.pow 2)).mul hinv2
  have hC := ((hA.add hB).div (g1.mul gm) (by norm_num)).mul g1p
  have hlim := hC.const_mul (3 / 2 / (π ^ 2 / 2))
  have hval : 3 / 2 / (π ^ 2 / 2) * (((3 / 2 + 1) * (3 / 2) * π ^ 2 / 6 +
      (-1 / 2 + 1) * (-1 / 2) * π ^ 2 / 6 - 2 * ((1 / 2 + 1) * (1 / 2) * π ^ 2 / 6) +
      ((3 / 2 + 1) * (3 / 2) * π ^ 2 / 6 * ((-1 / 2 + 1) * (-1 / 2) * π ^ 2 / 6) -
        ((1 / 2 + 1) * (1 / 2) * π ^ 2 / 6) ^ 2) * 0) / (1 * 1) * 1) = (1:ℝ) := by
    have : π ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with η hη
  have hF3 := fermi_pos (3 / 2) η (by norm_num)
  have hF1 := fermi_pos (1 / 2) η (by norm_num)
  have hFm := fermi_pos (-1 / 2) η (by norm_num)
  have p5 : η ^ (3 / 2 + 1 : ℝ) = η * (η * η ^ (-1 / 2 + 1 : ℝ)) := by
    rw [show (3 / 2 + 1 : ℝ) = 1 + (1 + (-1 / 2 + 1)) by norm_num, rpow_add hη, rpow_add hη,
      rpow_one]
  have p3 : η ^ (1 / 2 + 1 : ℝ) = η * η ^ (-1 / 2 + 1 : ℝ) := by
    rw [show (1 / 2 + 1 : ℝ) = 1 + (-1 / 2 + 1) by norm_num, rpow_add hη, rpow_one]
  have hP1 : 0 < η ^ (-1 / 2 + 1 : ℝ) := rpow_pos_of_pos hη _
  set G1η := (1 / 2 + 1) * fermi (1 / 2) η / η ^ (1 / 2 + 1 : ℝ) with hG1η
  have hG1pos : 0 < G1η := by rw [hG1η]; positivity
  -- the temperature
  have hT : temperature TF η = TF * (η * G1η ^ (2 / 3 : ℝ))⁻¹ := by
    have e1 : 2 / (3 * fermi (1 / 2) η) = (η ^ (1 / 2 + 1 : ℝ) * G1η)⁻¹ := by
      rw [hG1η]; field_simp; ring
    have e2 : (η ^ (1 / 2 + 1 : ℝ)) ^ (2 / 3 : ℝ) = η := by
      rw [← rpow_mul hη.le]; norm_num
    rw [temperature, e1, inv_rpow (by positivity), mul_rpow (by positivity) hG1pos.le, e2]
  rw [heatCapacity, hT]
  simp only [Pi.div_apply]
  rw [← hG1η]
  have hq : 0 < G1η ^ (2 / 3 : ℝ) := rpow_pos_of_pos hG1pos _
  generalize G1η ^ (2 / 3 : ℝ) = q at hq ⊢
  rw [hG1η, p5, p3]
  generalize fermi (3 / 2) η = A at *
  generalize fermi (1 / 2) η = B at *
  generalize fermi (-1 / 2) η = C at *
  generalize η ^ (-1 / 2 + 1 : ℝ) = P at *
  field_simp
  ring

/-- **Classical (non-degenerate) limit** of spec `free-electron-heat-capacity`:
`C_e → 3/2 k_B` as `η → −∞` (equipartition). -/
theorem spec_free_electron_heat_capacity_classical (kB : ℝ) :
    Tendsto (fun η => heatCapacity kB η) atBot (𝓝 (3 / 2 * kB)) := by
  have h1 := (fermi_ratio_tendsto_atBot (3 / 2) (1 / 2) (by norm_num) (by norm_num)).const_mul
    (5 / 2 : ℝ)
  have h2 := (fermi_ratio_tendsto_atBot (1 / 2) (-1 / 2) (by norm_num) (by norm_num)).const_mul
    (9 / 2 : ℝ)
  have h := (h1.sub h2).const_mul kB
  have g32 : Real.Gamma (3 / 2 + 1) = 3 / 2 * (sqrt π / 2) := by
    rw [Real.Gamma_add_one (by norm_num), show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      gamma_half_add_one]
  rw [g32, gamma_half_add_one, gamma_neg_half_add_one] at h
  have hs : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hlim : kB * (5 / 2 * (3 / 2 * (sqrt π / 2) / (sqrt π / 2)) -
      9 / 2 * (sqrt π / 2 / sqrt π)) = 3 / 2 * kB := by
    field_simp; ring
  rw [hlim] at h
  refine h.congr (fun η => ?_)
  simp only [heatCapacity]; ring

end Stoodfast.Materials.FreeElectron

end

#print axioms Stoodfast.Materials.FreeElectron.spec_free_electron_heat_capacity_degenerate
#print axioms Stoodfast.Materials.FreeElectron.spec_free_electron_heat_capacity_classical
