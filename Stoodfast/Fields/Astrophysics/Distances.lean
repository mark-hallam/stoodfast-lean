/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · astrophysics · flat ΛCDM distance integrals in closed form

The comoving-distance and lookback-time integrals of a flat matter-plus-Λ universe,
evaluated exactly in the two cases where they are elementary: matter only (Einstein–de
Sitter, `Ω_m = 1`) and no matter (de Sitter, `Ω_m = 0`).

Specs covered: `flat-lcdm-luminosity-distance`, `flat-lcdm-comoving-volume`,
`flat-lcdm-lookback-time`.

## Main results

* `integral_one_add_rpow`: `∫₀ᶻ (1 + x)^r dx = ((1 + z)^{r+1} − 1)/(r + 1)` for `z ≥ 0`,
  `r ≠ −1`.
* `comovingIntegral_deSitter`: at `Ω_m = 0` the integral `∫₀ᶻ dx/E(x)` is `z`.
* `comovingIntegral_eds`: at `Ω_m = 1` it is `2(1 − 1/√(1 + z))` (Mattig).
* `luminosityDistance_deSitter`, `luminosityDistance_eds`: `d_L = (1 + z) c z/H₀` and
  `d_L = (1 + z)(2c/H₀)(1 − 1/√(1 + z))`.
* `comovingVolume_deSitter`, `comovingVolume_eds`: the two stated closed forms of
  `V = (4π/3) D_C³`.
* `lookbackTime_eds`: at `Ω_m = 1` the lookback time is `2/(3H₀) (1 − (1 + z)^{−3/2})`.

## Assumptions

A spatially flat Friedmann universe of pressureless matter and a cosmological constant,
radiation neglected, with `E(z) = √(Ω_m(1 + z)³ + 1 − Ω_m)` (the specs' definition).

## Not proved

The low-redshift (Hubble-law) limits; the general-`Ω_m` integrals (elliptic); the high-redshift
age limit of the lookback time (the age itself is in `Cosmology.lean`).
-/

noncomputable section

namespace Stoodfast.Fields.Astrophysics.Distances

open Real MeasureTheory

/-- `∫₀ᶻ (1 + x)^r dx = ((1 + z)^{r+1} − 1)/(r + 1)` for `z ≥ 0` and `r ≠ −1`. -/
theorem integral_one_add_rpow {z r : ℝ} (hz : 0 ≤ z) (hr : r ≠ -1) :
    ∫ x in (0 : ℝ)..z, (1 + x) ^ r = ((1 + z) ^ (r + 1) - 1) / (r + 1) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc (1 + 0 : ℝ) (1 + z) := by
    rw [Set.uIcc_of_le (by linarith)]
    intro h
    have := h.1
    linarith
  rw [intervalIntegral.integral_comp_add_left (fun y => y ^ r) 1,
    integral_rpow (Or.inr ⟨hr, h0⟩), add_zero, one_rpow]

/-- For `y > 0`, `1/√(y³) = y^{−3/2}`. -/
lemma one_div_sqrt_cube {y : ℝ} (hy : 0 < y) : 1 / √(y ^ 3) = y ^ (-3 / 2 : ℝ) := by
  rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hy.le, one_div, ← rpow_neg hy.le]
  congr 1
  norm_num

/-- The spec's dimensionless comoving-distance integral `∫₀ᶻ dx/√(Ω_m(1 + x)³ + 1 − Ω_m)`. -/
def comovingIntegral (Om z : ℝ) : ℝ := ∫ x in (0 : ℝ)..z, 1 / √(Om * (1 + x) ^ 3 + 1 - Om)

/-- **De Sitter** (`Ω_m = 0`): the integrand is 1 and the integral is `z`. -/
theorem comovingIntegral_deSitter (z : ℝ) : comovingIntegral 0 z = z := by
  simp [comovingIntegral]

/-- **Einstein–de Sitter** (`Ω_m = 1`, Mattig): the integral is `2(1 − 1/√(1 + z))`. -/
theorem comovingIntegral_eds {z : ℝ} (hz : 0 ≤ z) :
    comovingIntegral 1 z = 2 * (1 - 1 / √(1 + z)) := by
  have hcongr : ∫ x in (0 : ℝ)..z, 1 / √(1 * (1 + x) ^ 3 + 1 - 1) =
      ∫ x in (0 : ℝ)..z, (1 + x) ^ (-3 / 2 : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hz] at hx
    have hy : 0 < 1 + x := by linarith [hx.1]
    simp only [one_mul, add_sub_cancel_right]
    exact one_div_sqrt_cube hy
  have hz1 : 0 < 1 + z := by linarith
  rw [comovingIntegral, hcongr, integral_one_add_rpow hz (by norm_num),
    show (-3 / 2 + 1 : ℝ) = -(1 / 2) by norm_num, rpow_neg hz1.le, ← sqrt_eq_rpow]
  field_simp
  ring

/-! ## Luminosity distance -/

/-- The spec's luminosity distance `(1 + z) (c/H₀) ∫₀ᶻ dx/E(x)`. -/
def luminosityDistance (z H0 Om c : ℝ) : ℝ := (1 + z) * c / H0 * comovingIntegral Om z

/-- **Empty de Sitter universe** (spec `limits[1]`): `d_L = (1 + z) c z/H₀`. -/
theorem luminosityDistance_deSitter (z H0 c : ℝ) :
    luminosityDistance z H0 0 c = (1 + z) * c * z / H0 := by
  rw [luminosityDistance, comovingIntegral_deSitter]
  ring

/-- **Einstein–de Sitter universe**: `d_L = (1 + z)(2c/H₀)(1 − 1/√(1 + z))` (Mattig). -/
theorem luminosityDistance_eds {z : ℝ} (H0 c : ℝ) (hz : 0 ≤ z) :
    luminosityDistance z H0 1 c = (1 + z) * (2 * c / H0) * (1 - 1 / √(1 + z)) := by
  rw [luminosityDistance, comovingIntegral_eds hz]
  ring

/-! ## Comoving volume -/

/-- The spec's all-sky comoving volume `(4π/3) ((c/H₀) ∫₀ᶻ dx/E(x))³`. -/
def comovingVolume (z H0 Om c : ℝ) : ℝ := 4 * π / 3 * (c / H0 * comovingIntegral Om z) ^ 3

/-- **Empty de Sitter** (spec `limits[2]`): `V = (4π/3)(c z/H₀)³`. -/
theorem comovingVolume_deSitter (z H0 c : ℝ) :
    comovingVolume z H0 0 c = 4 * π / 3 * (c * z / H0) ^ 3 := by
  rw [comovingVolume, comovingIntegral_deSitter]
  ring

/-- **Einstein–de Sitter** (spec `limits[1]`):
`V = (4π/3)((2c/H₀)(1 − 1/√(1 + z)))³`. -/
theorem comovingVolume_eds {z : ℝ} (H0 c : ℝ) (hz : 0 ≤ z) :
    comovingVolume z H0 1 c = 4 * π / 3 * (2 * c / H0 * (1 - 1 / √(1 + z))) ^ 3 := by
  rw [comovingVolume, comovingIntegral_eds hz]
  ring

/-! ## Lookback time -/

/-- The spec's lookback time `(1/H₀) ∫₀ᶻ dx/((1 + x) √(Ω_m(1 + x)³ + 1 − Ω_m))`. -/
def lookbackTime (z H0 Om : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..z, 1 / ((1 + x) * √(Om * (1 + x) ^ 3 + 1 - Om))) / H0

/-- **Einstein–de Sitter** (spec `limits[2]`): the lookback time is
`2/(3H₀) (1 − (1 + z)^{−3/2})`. -/
theorem lookbackTime_eds {z : ℝ} (H0 : ℝ) (hz : 0 ≤ z) :
    lookbackTime z H0 1 = 2 / (3 * H0) * (1 - (1 + z) ^ (-3 / 2 : ℝ)) := by
  have hcongr : ∫ x in (0 : ℝ)..z, 1 / ((1 + x) * √(1 * (1 + x) ^ 3 + 1 - 1)) =
      ∫ x in (0 : ℝ)..z, (1 + x) ^ (-5 / 2 : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hz] at hx
    have hy : 0 < 1 + x := by linarith [hx.1]
    simp only [one_mul, add_sub_cancel_right]
    rw [← div_div, div_eq_mul_inv, mul_comm, ← one_div (√((1 + x) ^ 3)), one_div_sqrt_cube hy]
    calc (1 + x) ^ (-3 / 2 : ℝ) * (1 / (1 + x))
        = (1 + x) ^ (-3 / 2 : ℝ) * (1 + x) ^ (-1 : ℝ) := by rw [rpow_neg_one, one_div]
      _ = (1 + x) ^ (-5 / 2 : ℝ) := by
        rw [← rpow_add hy]
        norm_num
  rw [lookbackTime, hcongr, integral_one_add_rpow hz (by norm_num),
    show (-5 / 2 + 1 : ℝ) = -3 / 2 by norm_num]
  field_simp
  ring

end Stoodfast.Fields.Astrophysics.Distances

end

#print axioms Stoodfast.Fields.Astrophysics.Distances.comovingIntegral_eds
#print axioms Stoodfast.Fields.Astrophysics.Distances.luminosityDistance_deSitter
#print axioms Stoodfast.Fields.Astrophysics.Distances.comovingVolume_eds
#print axioms Stoodfast.Fields.Astrophysics.Distances.lookbackTime_eds
