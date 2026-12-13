/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · chemistry · exact equilibrium compositions from mass balances

Closed-form equilibrium compositions, each proved to be the one physically admissible
solution of its mass-action equation together with its mass balance. The mass-action law and
the balances are stated as equations; the closed forms are then derived from them.

## Main results

* `boundFraction_massAction`, `boundFraction_unique`: the 1:1 host-guest bound fraction
  `θ = (H₀ + G₀ + K_d − √((H₀ + G₀ + K_d)² − 4 H₀ G₀))/(2 H₀)` satisfies
  `(H₀ − θH₀)(G₀ − θH₀) = K_d · θH₀` with `0 ≤ θH₀ ≤ min(H₀, G₀)`, and is the only such value.
* `boundFraction_tight`: at `K_d = 0` with guest not in excess, `θ = G₀/H₀`.
* `commonIonSolubility_product`, `commonIonSolubility_unique`: `s = 2K_sp/(C + √(C² + 4K_sp))`
  is the positive solution of `s (s + C) = K_sp`; `commonIonSolubility_zero`: at `C = 0`
  it is `√K_sp`.
* `edtaFreeMetal_balance`, `edtaFreeMetal_unique`: the free metal concentration of the EDTA
  titration solves `K_f M (c_Y − c_M + M) = c_M − M` and is the only non-negative solution.
* `dissociation_iff`: for `A₂ ⇌ 2A` from pure `A₂`, the partial pressures satisfy
  `p_A² = K_p p_{A₂}` exactly when `α = √(K_p/(K_p + 4P))`.
* `ammoniaConversion_equilibrium`: the closed-form extent `ξ = 1 − 1/√(1 + 3√3 e^{−ΔG/2RT}
  P/(4P₀))` satisfies the mass-action law of `N₂ + 3H₂ ⇌ 2NH₃` for a 1:3 feed.

## Assumptions

Ideal solutions and ideal gas mixtures (activities equal concentrations or partial pressures
over the standard pressure); 1:1 stoichiometry where stated; a stoichiometric 1:3 feed for
ammonia; pure `A₂` initially for the dissociation.

## Not proved

That real systems are ideal; the limiting forms in which one concentration is much larger
than another (only the exact special cases named above); uniqueness of the ammonia extent.
-/

noncomputable section

namespace Stoodfast.Fields.Chemistry.Equilibria

open Real

/-! ## 1:1 binding with depletion -/

/-- Bound fraction of host in a 1:1 complex,
`θ = (H₀ + G₀ + K_d − √((H₀ + G₀ + K_d)² − 4 H₀ G₀))/(2 H₀)` (the spec's exact form). -/
def boundFraction (H0 G0 Kd : ℝ) : ℝ :=
  (H0 + G0 + Kd - √((H0 + G0 + Kd) ^ 2 - 4 * H0 * G0)) / (2 * H0)

/-- The discriminant `(H₀ + G₀ + K_d)² − 4 H₀ G₀` is non-negative. -/
lemma disc_nonneg {H0 G0 Kd : ℝ} (hH : 0 ≤ H0) (hG : 0 ≤ G0) (hK : 0 ≤ Kd) :
    0 ≤ (H0 + G0 + Kd) ^ 2 - 4 * H0 * G0 := by
  nlinarith [sq_nonneg (H0 - G0), mul_nonneg hK hH, mul_nonneg hK hG, sq_nonneg Kd]

/-- The complex concentration `c = θ H₀` in the form `(S − √(S² − 4H₀G₀))/2`. -/
lemma boundFraction_mul (H0 G0 Kd : ℝ) (hH : H0 ≠ 0) :
    boundFraction H0 G0 Kd * H0 =
      (H0 + G0 + Kd - √((H0 + G0 + Kd) ^ 2 - 4 * H0 * G0)) / 2 := by
  unfold boundFraction
  field_simp

/-- **Mass action with both mass balances.** With complex concentration `c = θ H₀`, free host
`H₀ − c` and free guest `G₀ − c`, the dissociation equilibrium `[H][G] = K_d [HG]` holds. -/
theorem boundFraction_massAction {H0 G0 Kd : ℝ} (hH : 0 < H0) (hG : 0 ≤ G0) (hK : 0 ≤ Kd) :
    (H0 - boundFraction H0 G0 Kd * H0) * (G0 - boundFraction H0 G0 Kd * H0) =
      Kd * (boundFraction H0 G0 Kd * H0) := by
  rw [boundFraction_mul H0 G0 Kd hH.ne']
  have hr := Real.sq_sqrt (disc_nonneg hH.le hG hK)
  linear_combination (1 / 4 : ℝ) * hr

/-- The complex concentration is admissible: `0 ≤ c`, `c ≤ H₀` and `c ≤ G₀`. -/
theorem boundFraction_bounds {H0 G0 Kd : ℝ} (hH : 0 < H0) (hG : 0 ≤ G0) (hK : 0 ≤ Kd) :
    0 ≤ boundFraction H0 G0 Kd * H0 ∧ boundFraction H0 G0 Kd * H0 ≤ H0 ∧
      boundFraction H0 G0 Kd * H0 ≤ G0 := by
  rw [boundFraction_mul H0 G0 Kd hH.ne']
  have hd := disc_nonneg hH.le hG hK
  have h1 : √((H0 + G0 + Kd) ^ 2 - 4 * H0 * G0) ≤ H0 + G0 + Kd := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [mul_nonneg hH.le hG]⟩
  have h2 : H0 + G0 + Kd - 2 * H0 ≤ √((H0 + G0 + Kd) ^ 2 - 4 * H0 * G0) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [mul_nonneg hK hH.le]))
  have h3 : H0 + G0 + Kd - 2 * G0 ≤ √((H0 + G0 + Kd) ^ 2 - 4 * H0 * G0) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [mul_nonneg hK hG]))
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Uniqueness.** Any complex concentration `c` that obeys the mass-action equation and
does not exceed either total (`c ≤ H₀`, `c ≤ G₀`) is the closed form, for `K_d > 0`. -/
theorem boundFraction_unique {H0 G0 Kd c : ℝ} (hH : 0 < H0) (hG : 0 ≤ G0) (hK : 0 < Kd)
    (hcH : c ≤ H0) (hcG : c ≤ G0) (hc : (H0 - c) * (G0 - c) = Kd * c) :
    c / H0 = boundFraction H0 G0 Kd := by
  have hx := boundFraction_massAction hH hG hK.le
  have hmul := boundFraction_mul H0 G0 Kd hH.ne'
  set x := boundFraction H0 G0 Kd * H0 with hxdef
  have hsq := Real.sqrt_nonneg ((H0 + G0 + Kd) ^ 2 - 4 * H0 * G0)
  have hprod : (c - x) * (c + x - (H0 + G0 + Kd)) = 0 := by linear_combination hc - hx
  rcases mul_eq_zero.mp hprod with h | h
  · rw [div_eq_iff hH.ne']
    linarith
  · exfalso
    linarith

/-- **Tight binding** (`K_d = 0`, guest not in excess): every guest is bound, `θ = G₀/H₀`. -/
theorem boundFraction_tight {H0 G0 : ℝ} (hH : 0 < H0) (hGH : G0 ≤ H0) :
    boundFraction H0 G0 0 = G0 / H0 := by
  unfold boundFraction
  have h : (H0 + G0 + 0) ^ 2 - 4 * H0 * G0 = (H0 - G0) ^ 2 := by ring
  rw [h, Real.sqrt_sq (by linarith)]
  field_simp
  ring

/-! ## Solubility with a common ion -/

/-- Molar solubility of a 1:1 salt with a common ion at concentration `C`,
`s = 2K_sp/(C + √(C² + 4K_sp))`. -/
def commonIonSolubility (Ksp C : ℝ) : ℝ := 2 * Ksp / (C + √(C ^ 2 + 4 * Ksp))

/-- The same solubility written as the quadratic root `(√(C² + 4K_sp) − C)/2`. -/
lemma commonIonSolubility_eq {Ksp C : ℝ} (hK : 0 < Ksp) (hC : 0 ≤ C) :
    commonIonSolubility Ksp C = (√(C ^ 2 + 4 * Ksp) - C) / 2 := by
  have hr := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ C ^ 2 + 4 * Ksp)
  have hpos : 0 < √(C ^ 2 + 4 * Ksp) := Real.sqrt_pos.mpr (by positivity)
  unfold commonIonSolubility
  rw [div_eq_div_iff (by positivity) two_ne_zero]
  linear_combination (-1 : ℝ) * hr

/-- The solubility is positive. -/
theorem commonIonSolubility_pos {Ksp C : ℝ} (hK : 0 < Ksp) (hC : 0 ≤ C) :
    0 < commonIonSolubility Ksp C := by
  have hpos : 0 < √(C ^ 2 + 4 * Ksp) := Real.sqrt_pos.mpr (by positivity)
  unfold commonIonSolubility
  positivity

/-- **Solubility product.** `s (s + C) = K_sp`: the cation concentration `s` times the anion
concentration `s + C` equals the solubility product. -/
theorem commonIonSolubility_product {Ksp C : ℝ} (hK : 0 < Ksp) (hC : 0 ≤ C) :
    commonIonSolubility Ksp C * (commonIonSolubility Ksp C + C) = Ksp := by
  rw [commonIonSolubility_eq hK hC]
  have hr := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ C ^ 2 + 4 * Ksp)
  linear_combination (1 / 4 : ℝ) * hr

/-- **Uniqueness.** The only positive `s` with `s (s + C) = K_sp` is the closed form. -/
theorem commonIonSolubility_unique {Ksp C s : ℝ} (hK : 0 < Ksp) (hC : 0 ≤ C) (hs : 0 < s)
    (h : s * (s + C) = Ksp) : s = commonIonSolubility Ksp C := by
  have hx := commonIonSolubility_product hK hC
  have hxpos := commonIonSolubility_pos hK hC
  set x := commonIonSolubility Ksp C
  have hprod : (s - x) * (s + x + C) = 0 := by linear_combination h - hx
  rcases mul_eq_zero.mp hprod with h1 | h1
  · linarith
  · exfalso
    linarith

/-- **No common ion** (spec limit, exact at `C = 0`): `s = √K_sp`. -/
theorem commonIonSolubility_zero {Ksp : ℝ} (hK : 0 < Ksp) :
    commonIonSolubility Ksp 0 = √Ksp :=
  (commonIonSolubility_unique hK le_rfl (Real.sqrt_pos.mpr hK)
    (by rw [add_zero]; exact Real.mul_self_sqrt hK.le)).symm

/-! ## EDTA titration -/

/-- Free metal concentration along an EDTA titration (the spec's exact form), with
`c_M = C_M0 V₀/(V₀ + V)` the diluted total metal and `c_Y = C_Y V/(V₀ + V)` the diluted
total EDTA. -/
def edtaFreeMetal (CM0 CY V0 V Kf : ℝ) : ℝ :=
  (√((1 + Kf * (CY * V - CM0 * V0) / (V0 + V)) ^ 2 + 4 * Kf * CM0 * V0 / (V0 + V)) -
    (1 + Kf * (CY * V - CM0 * V0) / (V0 + V))) / (2 * Kf)

/-- **Mass balance and complex formation.** With `[MY] = c_M − M` and free EDTA
`[Y] = c_Y − c_M + M`, the closed form satisfies `K_f [M][Y] = [MY]`. -/
theorem edtaFreeMetal_balance {CM0 CY V0 V Kf : ℝ} (hCM : 0 ≤ CM0) (hV0 : 0 < V0)
    (hV : 0 ≤ V) (hK : 0 < Kf) :
    Kf * edtaFreeMetal CM0 CY V0 V Kf *
        (CY * V / (V0 + V) - CM0 * V0 / (V0 + V) + edtaFreeMetal CM0 CY V0 V Kf) =
      CM0 * V0 / (V0 + V) - edtaFreeMetal CM0 CY V0 V Kf := by
  have hVV : 0 < V0 + V := by linarith
  have hb : Kf * (CY * V - CM0 * V0) / (V0 + V) =
      Kf * (CY * V / (V0 + V) - CM0 * V0 / (V0 + V)) := by ring
  have hm : 4 * Kf * CM0 * V0 / (V0 + V) = 4 * Kf * (CM0 * V0 / (V0 + V)) := by ring
  unfold edtaFreeMetal
  rw [hb, hm]
  set m := CM0 * V0 / (V0 + V) with hmdef
  set d := CY * V / (V0 + V) - m
  have hmn : 0 ≤ m := by positivity
  have hr := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (1 + Kf * d) ^ 2 + 4 * Kf * m)
  set r := √((1 + Kf * d) ^ 2 + 4 * Kf * m)
  field_simp
  linear_combination hr

/-- The free metal concentration is non-negative. -/
theorem edtaFreeMetal_nonneg {CM0 CY V0 V Kf : ℝ} (hCM : 0 ≤ CM0) (hV0 : 0 < V0)
    (hV : 0 ≤ V) (hK : 0 < Kf) : 0 ≤ edtaFreeMetal CM0 CY V0 V Kf := by
  have hVV : 0 < V0 + V := by linarith
  unfold edtaFreeMetal
  apply div_nonneg _ (by positivity)
  rw [sub_nonneg]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  have : 0 ≤ 4 * Kf * CM0 * V0 / (V0 + V) := by positivity
  linarith

/-- **Uniqueness.** With some metal present, the only non-negative `M` satisfying the
complex-formation balance is the closed form. -/
theorem edtaFreeMetal_unique {CM0 CY V0 V Kf M : ℝ} (hCM : 0 < CM0) (hV0 : 0 < V0)
    (hV : 0 ≤ V) (hK : 0 < Kf) (hM : 0 ≤ M)
    (h : Kf * M * (CY * V / (V0 + V) - CM0 * V0 / (V0 + V) + M) = CM0 * V0 / (V0 + V) - M) :
    M = edtaFreeMetal CM0 CY V0 V Kf := by
  have hx := edtaFreeMetal_balance (CY := CY) hCM.le hV0 hV hK
  have hx0 := edtaFreeMetal_nonneg (CY := CY) hCM.le hV0 hV hK
  have hVV : 0 < V0 + V := by linarith
  set x := edtaFreeMetal CM0 CY V0 V Kf
  have hm : 0 < CM0 * V0 / (V0 + V) := by positivity
  set m := CM0 * V0 / (V0 + V)
  set y := CY * V / (V0 + V)
  have hprod : (M - x) * (Kf * (M + x) + Kf * (y - m) + 1) = 0 := by
    linear_combination h - hx
  rcases mul_eq_zero.mp hprod with h1 | h1
  · linarith
  · exfalso
    have h2 : Kf * (y - m) = -1 - Kf * (M + x) := by linarith
    have h3 : Kf * M * x = -m := by
      have : Kf * M * (y - m + M) = M * (Kf * (y - m)) + Kf * M ^ 2 := by ring
      rw [this, h2] at h
      nlinarith
    nlinarith [mul_nonneg (mul_nonneg hK.le hM) hx0]

/-! ## Dissociation of a dimer gas, `A₂ ⇌ 2A` -/

/-- Degree of dissociation, `α = √(K_p/(K_p + 4P))`. -/
def dissociationDegree (Kp P : ℝ) : ℝ := √(Kp / (Kp + 4 * P))

/-- **Mass action for `A₂ ⇌ 2A`.** Starting from pure `A₂` with a fraction `a` dissociated
(`a > 0`), the mole fractions are `2a/(1 + a)` for `A` and `(1 − a)/(1 + a)` for `A₂`.
The partial pressures satisfy `p_A² = K_p · p_{A₂}` if and only if `a = √(K_p/(K_p + 4P))`. -/
theorem dissociation_iff {Kp P a : ℝ} (hK : 0 < Kp) (hP : 0 < P) (ha : 0 < a) :
    (2 * a / (1 + a) * P) ^ 2 = Kp * ((1 - a) / (1 + a) * P) ↔
      a = dissociationDegree Kp P := by
  have h1 : (2 * a / (1 + a) * P) ^ 2 - Kp * ((1 - a) / (1 + a) * P) =
      P * (a ^ 2 * (Kp + 4 * P) - Kp) / (1 + a) ^ 2 := by
    field_simp
    ring
  have hden : (0 : ℝ) < (1 + a) ^ 2 := by positivity
  have hKP : 0 < Kp + 4 * P := by linarith
  unfold dissociationDegree
  constructor
  · intro h
    have h0 : P * (a ^ 2 * (Kp + 4 * P) - Kp) / (1 + a) ^ 2 = 0 := by rw [← h1]; linarith
    have h2 : P * (a ^ 2 * (Kp + 4 * P) - Kp) = 0 := by
      rcases div_eq_zero_iff.mp h0 with h | h
      · exact h
      · exact absurd h hden.ne'
    have h3 : a ^ 2 * (Kp + 4 * P) - Kp = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h hP.ne'
      · exact h
    have h4 : Kp / (Kp + 4 * P) = a ^ 2 := by
      rw [div_eq_iff hKP.ne']
      linarith
    rw [h4, Real.sqrt_sq ha.le]
  · intro h
    have h4 : a ^ 2 = Kp / (Kp + 4 * P) := by
      rw [h, Real.sq_sqrt (by positivity)]
    have h3 : a ^ 2 * (Kp + 4 * P) - Kp = 0 := by
      rw [h4, div_mul_cancel₀ _ hKP.ne']
      ring
    have : (2 * a / (1 + a) * P) ^ 2 - Kp * ((1 - a) / (1 + a) * P) = 0 := by
      rw [h1, h3]
      simp
    linarith

/-- The closed-form degree of dissociation lies strictly between 0 and 1. -/
theorem dissociationDegree_mem {Kp P : ℝ} (hK : 0 < Kp) (hP : 0 < P) :
    0 < dissociationDegree Kp P ∧ dissociationDegree Kp P < 1 := by
  unfold dissociationDegree
  have hKP : 0 < Kp + 4 * P := by linarith
  refine ⟨Real.sqrt_pos.mpr (by positivity), ?_⟩
  rw [Real.sqrt_lt' zero_lt_one, div_lt_iff₀ hKP]
  linarith

/-! ## Ammonia synthesis, `N₂ + 3H₂ ⇌ 2NH₃` -/

/-- Equilibrium extent per mole of `N₂` fed,
`ξ = 1 − 1/√(1 + 3√3 e^{−ΔG/(2RT)} P/(4P₀))`. -/
def ammoniaConversion (R T dG P P0 : ℝ) : ℝ :=
  1 - 1 / √(1 + 3 * √3 * exp (-dG / (2 * R * T)) * P / (4 * P0))

/-- The extent lies in `[0, 1)`. -/
theorem ammoniaConversion_mem {R T dG P P0 : ℝ} (hP : 0 ≤ P) (hP0 : 0 < P0) :
    0 ≤ ammoniaConversion R T dG P P0 ∧ ammoniaConversion R T dG P P0 < 1 := by
  unfold ammoniaConversion
  have hq : 0 ≤ 3 * √3 * exp (-dG / (2 * R * T)) * P / (4 * P0) := by positivity
  have h1 : 1 ≤ √(1 + 3 * √3 * exp (-dG / (2 * R * T)) * P / (4 * P0)) := by
    rw [Real.one_le_sqrt]
    linarith
  have hpos : 0 < √(1 + 3 * √3 * exp (-dG / (2 * R * T)) * P / (4 * P0)) := by linarith
  refine ⟨?_, ?_⟩
  · rw [sub_nonneg, div_le_one hpos]
    exact h1
  · have : 0 < 1 / √(1 + 3 * √3 * exp (-dG / (2 * R * T)) * P / (4 * P0)) := by positivity
    linarith

/-- **Mass action for ammonia synthesis.** For a 1:3 feed with extent `ξ`, the mole fractions
are `y_{N₂} = (1 − ξ)/(4 − 2ξ)`, `y_{H₂} = 3(1 − ξ)/(4 − 2ξ)`, `y_{NH₃} = 2ξ/(4 − 2ξ)`. With
`K = e^{−ΔG/(RT)}` the closed-form extent satisfies
`(y_{NH₃} P/P₀)² = K · (y_{N₂} P/P₀) · (y_{H₂} P/P₀)³`. -/
theorem ammoniaConversion_equilibrium {R T dG P P0 : ℝ} (hP : 0 ≤ P) (hP0 : 0 < P0) :
    (2 * ammoniaConversion R T dG P P0 / (4 - 2 * ammoniaConversion R T dG P P0) * (P / P0)) ^ 2
      = exp (-dG / (R * T)) *
        ((1 - ammoniaConversion R T dG P P0) / (4 - 2 * ammoniaConversion R T dG P P0) *
          (P / P0)) *
        (3 * (1 - ammoniaConversion R T dG P P0) / (4 - 2 * ammoniaConversion R T dG P P0) *
          (P / P0)) ^ 3 := by
  have hE : exp (-dG / (R * T)) = exp (-dG / (2 * R * T)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hE]
  unfold ammoniaConversion
  set E := exp (-dG / (2 * R * T)) with hEdef
  have hEpos : 0 < E := exp_pos _
  have hxe : 3 * √3 * E * P / (4 * P0) = 3 * √3 * E / 4 * (P / P0) := by ring
  rw [hxe]
  set x := P / P0 with hx
  have hx0 : 0 ≤ x := by positivity
  set q := 3 * √3 * E / 4 * x with hq
  have hq0 : 0 ≤ q := by positivity
  have hs3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hq2 : q ^ 2 = 27 / 16 * E ^ 2 * x ^ 2 := by
    rw [hq]
    linear_combination (9 / 16 * E ^ 2 * x ^ 2) * hs3
  have hrpos : 0 < √(1 + q) := Real.sqrt_pos.mpr (by linarith)
  have hr2 : √(1 + q) ^ 2 = 1 + q := Real.sq_sqrt (by linarith)
  set w := 1 / √(1 + q) with hw
  have hwpos : 0 < w := by positivity
  have hw2 : w ^ 2 * (1 + q) = 1 := by
    rw [hw, div_pow, one_pow, hr2]
    field_simp
  have hone : 1 - w ^ 2 = q * w ^ 2 := by linarith
  have key : 16 * (1 - w ^ 2) ^ 2 = 27 * E ^ 2 * w ^ 4 * x ^ 2 := by
    rw [hone, mul_pow, hq2]
    ring
  have h1w : (0 : ℝ) < 1 + w := by linarith
  have hL : (2 * (1 - w) / (4 - 2 * (1 - w)) * x) ^ 2 =
      (1 - w) ^ 2 * x ^ 2 / (1 + w) ^ 2 := by
    have : 4 - 2 * (1 - w) = 2 * (1 + w) := by ring
    rw [this]
    field_simp
  have hRr : E ^ 2 * ((1 - (1 - w)) / (4 - 2 * (1 - w)) * x) *
      (3 * (1 - (1 - w)) / (4 - 2 * (1 - w)) * x) ^ 3 =
      27 * E ^ 2 * w ^ 4 * x ^ 4 / (16 * (1 + w) ^ 4) := by
    have : 4 - 2 * (1 - w) = 2 * (1 + w) := by ring
    rw [this]
    field_simp
    ring
  rw [hL, hRr, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (x ^ 2 * (1 + w) ^ 2) * key

end Stoodfast.Fields.Chemistry.Equilibria

#print axioms Stoodfast.Fields.Chemistry.Equilibria.boundFraction_unique
#print axioms Stoodfast.Fields.Chemistry.Equilibria.boundFraction_tight
#print axioms Stoodfast.Fields.Chemistry.Equilibria.commonIonSolubility_unique
#print axioms Stoodfast.Fields.Chemistry.Equilibria.commonIonSolubility_zero
#print axioms Stoodfast.Fields.Chemistry.Equilibria.edtaFreeMetal_unique
#print axioms Stoodfast.Fields.Chemistry.Equilibria.dissociation_iff
#print axioms Stoodfast.Fields.Chemistry.Equilibria.ammoniaConversion_equilibrium
