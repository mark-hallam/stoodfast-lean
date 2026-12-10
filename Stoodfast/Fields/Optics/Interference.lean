/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · optics · multiple-beam interference (Fabry–Pérot etalon, single thin film)

**Formulas (cited definitions, not derived here).**
* Airy transmission of a lossless etalon with identical mirrors of reflectance `R` and
  round-trip phase `δ`: `T = 1/(1 + 4R/(1 − R)² · sin²(δ/2))` (E. Hecht, *Optics*, 5th ed.,
  section on Fabry–Pérot interferometers; M. Born and E. Wolf, *Principles of Optics*, §7.6.1,
  to check).
* Normal-incidence reflectance of a film of index `n₁`, thickness `d` on a substrate `n₂`, in a
  medium `n₀`, with Fresnel amplitudes `r₁ = (n₀ − n₁)/(n₀ + n₁)`, `r₂ = (n₁ − n₂)/(n₁ + n₂)`:
  `R = (r₁² + r₂² + 2 r₁ r₂ cos(4π n₁ d/λ))/(1 + r₁² r₂² + 2 r₁ r₂ cos(4π n₁ d/λ))`
  (Born and Wolf, §1.6.4, to check).

## Main results

No `sorry`, no new axioms.
* `airy_resonance`: `T = 1` at every resonance `δ = 2π m`.
* `airy_antiresonance`: `T = (1 − R)²/(1 + R)²` at `δ = π` (exactly, for every `R ≠ 1`).
* `airy_pos`: `0 < T` for `R ≥ 0`.
* `airy_le_one`: `T ≤ 1` for `R ≥ 0`.
* `filmReflectance_zero_thickness`: at `d = 0` the film disappears: `R = ((n₀ − n₂)/(n₀ + n₂))²`.
* `filmReflectance_quarter_wave`: at `d = λ/(4 n₁)`, `R = ((n₀ n₂ − n₁²)/(n₀ n₂ + n₁²))²`
* `filmReflectance_antireflection`: so a quarter-wave layer with `n₁ = √(n₀ n₂)` is a perfect
  anti-reflection coating.

## Not proved

The multiple-beam summations that produce these formulas; absorbing
mirrors or films; oblique incidence.
-/

noncomputable section

namespace Stoodfast.Fields.Optics.Interference

open Real

/-- Airy transmission `T = 1/(1 + 4R/(1−R)² sin²(δ/2))` (spec `fabry-perot-airy-transmission`). -/
def airy (R δ : ℝ) : ℝ := 1 / (1 + 4 * R / (1 - R) ^ 2 * sin (δ / 2) ^ 2)

/-- Resonance (spec `limits[0]`): `T = 1` at `δ = 2π m`. -/
theorem airy_resonance (R : ℝ) (m : ℤ) : airy R (2 * π * m) = 1 := by
  unfold airy
  rw [show 2 * π * (m : ℝ) / 2 = m * π by ring, sin_int_mul_pi]
  simp

/-- Antiresonance (spec `limits[1]`): `T = (1 − R)²/(1 + R)²` at `δ = π`. -/
theorem airy_antiresonance {R : ℝ} (hR : R ≠ 1) (hR' : R ≠ -1) :
    airy R π = (1 - R) ^ 2 / (1 + R) ^ 2 := by
  unfold airy
  rw [sin_pi_div_two]
  have h1 : (1 - R) ≠ 0 := sub_ne_zero.2 (Ne.symm hR)
  have h2 : (1 + R) ≠ 0 := by intro h; apply hR'; linarith
  have e : 1 + 4 * R / (1 - R) ^ 2 * 1 ^ 2 = (1 + R) ^ 2 / (1 - R) ^ 2 := by field_simp; ring
  rw [e, one_div_div]

/-- The Airy transmission is positive for `R ≥ 0`. -/
theorem airy_pos {R : ℝ} (hR0 : 0 ≤ R) (δ : ℝ) : 0 < airy R δ := by
  unfold airy; positivity

/-- The Airy transmission is at most `1` for `R ≥ 0`. -/
theorem airy_le_one {R : ℝ} (hR0 : 0 ≤ R) (δ : ℝ) : airy R δ ≤ 1 := by
  unfold airy
  rw [div_le_one (by positivity)]
  have : 0 ≤ 4 * R / (1 - R) ^ 2 * sin (δ / 2) ^ 2 := by positivity
  linarith

/-- The spec's thin-film reflectance. -/
def filmReflectance (n0 n1 n2 d lam : ℝ) : ℝ :=
  (((n0 - n1) / (n0 + n1)) ^ 2 + ((n1 - n2) / (n1 + n2)) ^ 2 +
      2 * ((n0 - n1) / (n0 + n1)) * ((n1 - n2) / (n1 + n2)) * cos (4 * π * n1 * d / lam)) /
    (1 + ((n0 - n1) / (n0 + n1)) ^ 2 * ((n1 - n2) / (n1 + n2)) ^ 2 +
      2 * ((n0 - n1) / (n0 + n1)) * ((n1 - n2) / (n1 + n2)) * cos (4 * π * n1 * d / lam))

/-- Vanishing film (spec `limits[0]`): `R = ((n₀ − n₂)/(n₀ + n₂))²` at `d = 0`. -/
theorem filmReflectance_zero_thickness {n0 n1 n2 : ℝ} (h0 : 0 < n0) (h1 : 0 < n1) (h2 : 0 < n2)
    (lam : ℝ) : filmReflectance n0 n1 n2 0 lam = ((n0 - n2) / (n0 + n2)) ^ 2 := by
  unfold filmReflectance
  rw [mul_zero, zero_div, cos_zero, mul_one]
  have e1 : ((n0 - n1) / (n0 + n1)) ^ 2 + ((n1 - n2) / (n1 + n2)) ^ 2 +
      2 * ((n0 - n1) / (n0 + n1)) * ((n1 - n2) / (n1 + n2)) =
      (2 * n1 * (n0 - n2) / ((n0 + n1) * (n1 + n2))) ^ 2 := by field_simp; ring
  have e2 : 1 + ((n0 - n1) / (n0 + n1)) ^ 2 * ((n1 - n2) / (n1 + n2)) ^ 2 +
      2 * ((n0 - n1) / (n0 + n1)) * ((n1 - n2) / (n1 + n2)) =
      (2 * n1 * (n0 + n2) / ((n0 + n1) * (n1 + n2))) ^ 2 := by field_simp; ring
  rw [e1, e2, ← div_pow]
  congr 1
  field_simp

/-- Quarter-wave layer (spec `limits[1]`): at `d = λ/(4 n₁)`,
`R = ((n₀ n₂ − n₁²)/(n₀ n₂ + n₁²))²`. -/
theorem filmReflectance_quarter_wave {n0 n1 n2 lam : ℝ} (h0 : 0 < n0) (h1 : 0 < n1)
    (h2 : 0 < n2) (hl : lam ≠ 0) :
    filmReflectance n0 n1 n2 (lam / (4 * n1)) lam =
      ((n0 * n2 - n1 ^ 2) / (n0 * n2 + n1 ^ 2)) ^ 2 := by
  unfold filmReflectance
  rw [show 4 * π * n1 * (lam / (4 * n1)) / lam = π by field_simp, cos_pi, mul_neg_one]
  have e1 : ((n0 - n1) / (n0 + n1)) ^ 2 + ((n1 - n2) / (n1 + n2)) ^ 2 +
      -(2 * ((n0 - n1) / (n0 + n1)) * ((n1 - n2) / (n1 + n2))) =
      (2 * (n0 * n2 - n1 ^ 2) / ((n0 + n1) * (n1 + n2))) ^ 2 := by field_simp; ring
  have e2 : 1 + ((n0 - n1) / (n0 + n1)) ^ 2 * ((n1 - n2) / (n1 + n2)) ^ 2 +
      -(2 * ((n0 - n1) / (n0 + n1)) * ((n1 - n2) / (n1 + n2))) =
      (2 * (n0 * n2 + n1 ^ 2) / ((n0 + n1) * (n1 + n2))) ^ 2 := by field_simp; ring
  rw [e1, e2, ← div_pow]
  congr 1
  field_simp

/-- A quarter-wave layer of index `√(n₀ n₂)` reflects nothing. -/
theorem filmReflectance_antireflection {n0 n2 lam : ℝ} (h0 : 0 < n0) (h2 : 0 < n2)
    (hl : lam ≠ 0) :
    filmReflectance n0 (√(n0 * n2)) n2 (lam / (4 * √(n0 * n2))) lam = 0 := by
  rw [filmReflectance_quarter_wave h0 (Real.sqrt_pos.2 (by positivity)) h2 hl,
    Real.sq_sqrt (by positivity)]
  simp

end Stoodfast.Fields.Optics.Interference

#print axioms Stoodfast.Fields.Optics.Interference.airy_resonance
#print axioms Stoodfast.Fields.Optics.Interference.airy_antiresonance
#print axioms Stoodfast.Fields.Optics.Interference.airy_le_one
#print axioms Stoodfast.Fields.Optics.Interference.filmReflectance_zero_thickness
#print axioms Stoodfast.Fields.Optics.Interference.filmReflectance_quarter_wave
#print axioms Stoodfast.Fields.Optics.Interference.filmReflectance_antireflection
