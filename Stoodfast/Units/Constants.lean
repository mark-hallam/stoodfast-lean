/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Quantity

/-!
# The SI defining constants (exact by definition since 20 May 2019)

Since the 2019 revision, the SI is defined by fixing the numerical values of seven
constants. Their values are *exact*: there is no measurement uncertainty, so they are
stored here as exact rational numbers, not floating-point approximations.

Source: BIPM, *SI Brochure*, 9th ed. (2019), Section 2.2, Table 1
("The seven defining constants of the SI").

Constants derived from them (gas constant R, Faraday constant F, ...) are exact too, as
products and quotients of exact numbers; they are proved equal to their CODATA exact values
below (CODATA 2018/2022 lists them as exact).

## Main definitions

* `SI.Exact.ΔνCs`, `SI.Exact.c`, `SI.Exact.h`, `SI.Exact.e`, `SI.Exact.k`, `SI.Exact.NA`,
  `SI.Exact.Kcd`: the exact rational values of the seven defining constants.
* `SI.ΔνCs`, `SI.c`, `SI.h`, `SI.e`, `SI.k_B`, `SI.N_A`, `SI.K_cd`: the same constants as
  dimensioned quantities; `SI.R`, `SI.F`: the molar gas and Faraday constants.

## Main results

* `SI.Exact.R_value`: `R = N_A k = 8.314 462 618 153 24` exactly.
* `SI.Exact.F_value`: `F = N_A e = 96 485.332 123 310 0184` exactly.
* `SI.R_val`, `SI.F_val`: the same values for the dimensioned quantities `R` and `F`.
* `SI.defining_constants_pos`: all seven defining constants are positive.
-/

noncomputable section

namespace Stoodfast.SI

open Dim

-- Exact rational values of the seven defining constants, in coherent SI units.
namespace Exact
/-- Caesium-133 hyperfine transition frequency ΔνCs = 9 192 631 770 Hz. -/
def ΔνCs : ℚ := 9192631770
/-- Speed of light in vacuum c = 299 792 458 m s⁻¹. -/
def c : ℚ := 299792458
/-- Planck constant h = 6.626 070 15 × 10⁻³⁴ J s. -/
def h : ℚ := 662607015 / 10 ^ 42
/-- Elementary charge e = 1.602 176 634 × 10⁻¹⁹ C. -/
def e : ℚ := 1602176634 / 10 ^ 28
/-- Boltzmann constant k = 1.380 649 × 10⁻²³ J K⁻¹. -/
def k : ℚ := 1380649 / 10 ^ 29
/-- Avogadro constant N_A = 6.022 140 76 × 10²³ mol⁻¹. -/
def NA : ℚ := 602214076 * 10 ^ 15
/-- Luminous efficacy of 540 THz radiation K_cd = 683 lm W⁻¹. -/
def Kcd : ℚ := 683

/-- Molar gas constant R = N_A k (exact). -/
def R : ℚ := NA * k
/-- Faraday constant F = N_A e (exact). -/
def F : ℚ := NA * e

/-- R = 8.314 462 618 153 24 J mol⁻¹ K⁻¹ exactly (CODATA 2018, listed as exact). -/
theorem R_value : R = 831446261815324 / 10 ^ 14 := by
  simp only [R, NA, k]; norm_num

/-- F = 96 485.332 123 310 0184 C mol⁻¹ exactly (CODATA 2018, listed as exact). -/
theorem F_value : F = 964853321233100184 / 10 ^ 13 := by
  simp only [F, NA, e]; norm_num
end Exact

/-- Dimension of the Planck constant: J s. -/ abbrev dim_h : Dim := energy * T
/-- Dimension of the Boltzmann constant: J K⁻¹. -/ abbrev dim_k : Dim := energy * Θ⁻¹
/-- Dimension of the Avogadro constant: mol⁻¹. -/ abbrev dim_NA : Dim := N⁻¹
/-- Dimension of luminous efficacy: lm W⁻¹ = cd sr W⁻¹ (steradian is dimensionless). -/
abbrev dim_Kcd : Dim := J * power⁻¹

/-- ΔνCs as a quantity (Hz). -/ def ΔνCs : Quantity frequency := ⟨Exact.ΔνCs⟩
/-- Speed of light as a quantity (m s⁻¹). -/ def c : Quantity velocity := ⟨Exact.c⟩
/-- Planck constant as a quantity (J s). -/ def h : Quantity dim_h := ⟨Exact.h⟩
/-- Elementary charge as a quantity (C). -/ def e : Quantity charge := ⟨Exact.e⟩
/-- Boltzmann constant as a quantity (J K⁻¹). -/ def k_B : Quantity dim_k := ⟨Exact.k⟩
/-- Avogadro constant as a quantity (mol⁻¹). -/ def N_A : Quantity dim_NA := ⟨Exact.NA⟩
/-- Luminous efficacy as a quantity (lm W⁻¹). -/ def K_cd : Quantity dim_Kcd := ⟨Exact.Kcd⟩

/-- Molar gas constant as a quantity: R = N_A k_B, of dimension J mol⁻¹ K⁻¹. -/
def R : Quantity molarEntropy := Quantity.cast (by dim_eq) (N_A * k_B)
/-- Faraday constant as a quantity: F = N_A e, of dimension C mol⁻¹. -/
def F : Quantity (charge * N⁻¹) := Quantity.cast (by dim_eq) (N_A * e)

/-- The value of the molar gas constant `R` is exactly `8.314 462 618 153 24`
(in J mol⁻¹ K⁻¹). -/
theorem R_val : R.val = (831446261815324 / 10 ^ 14 : ℚ) := by
  rw [← Exact.R_value]; simp [R, N_A, k_B, Exact.R]

/-- The value of the Faraday constant `F` is exactly `96 485.332 123 310 0184`
(in C mol⁻¹). -/
theorem F_val : F.val = (964853321233100184 / 10 ^ 13 : ℚ) := by
  rw [← Exact.F_value]; simp [F, N_A, e, Exact.F]

/-- All seven defining constants are positive. -/
theorem defining_constants_pos :
    0 < Exact.ΔνCs ∧ 0 < Exact.c ∧ 0 < Exact.h ∧ 0 < Exact.e ∧ 0 < Exact.k ∧
    0 < Exact.NA ∧ 0 < Exact.Kcd := by
  simp only [Exact.ΔνCs, Exact.c, Exact.h, Exact.e, Exact.k, Exact.NA, Exact.Kcd]
  norm_num

/-- Standard acceleration of gravity g_n = 9.806 65 m s⁻² (exact by convention:
3rd CGPM, 1901; CODATA lists it as exact). Not an SI defining constant. -/
def g_n : Quantity acceleration := ⟨(980665 / 100000 : ℚ)⟩

end Stoodfast.SI

end
