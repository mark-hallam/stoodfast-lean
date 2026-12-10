/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · optics · Fraunhofer pattern of N identical slits

**Formula (cited definition).** For `N` slits of width `b` and spacing `d`, at angle `θ` and
wavelength `λ`, the normalised Fraunhofer intensity is the single-slit envelope times the
array factor (E. Hecht, *Optics*, multiple-slit section; M. Born and E. Wolf, §8.6, to check):

  `I = (∫₀¹ cos(π b sin θ u/λ) du)² · ((Σ_{n<N} cos(nφ))² + (Σ_{n<N} sin(nφ))²)/N²`,
  `φ = 2π d sin θ/λ`.

## Main results

No `sorry`, no new axioms.
* `envelope_eq_sinc`: `∫₀¹ cos(a u) du = sinc a` (`= sin a/a`, and `1` at `a = 0`).
* `arrayFactor_eq`: `(Σ cos nφ)² + (Σ sin nφ)² = sin²(Nφ/2)/sin²(φ/2)` whenever
  `sin(φ/2) ≠ 0` (telescoping product-to-sum identities).
* `intensity_narrow_slits`: as `b → 0`,
  `I → (sin(N π d sin θ/λ)/(N sin(π d sin θ/λ)))²` (ideal N-slit interference).
* `intensity_zero`: `I = 1` at `θ = 0`.
* `intensity_straight_through`: `I → 1` as `θ → 0`.

## Not proved

The Fraunhofer diffraction integral itself; obliquity factors.
-/

noncomputable section

namespace Stoodfast.Fields.Optics.Grating

open Real Filter Topology Finset

/-- The single-slit envelope `∫₀¹ cos(a u) du`. -/
theorem envelope_eq_sinc (a : ℝ) : ∫ u in (0 : ℝ)..1, cos (a * u) = sinc a := by
  rcases eq_or_ne a 0 with h | h
  · simp [h]
  · rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) h, integral_cos, mul_zero,
      mul_one, sin_zero, sub_zero, sinc_of_ne_zero h, smul_eq_mul]
    field_simp

/-- `2 sin(φ/2) Σ_{n<N} cos(nφ) = sin((N − ½)φ) + sin(φ/2)`. -/
lemma sum_cos_mul (φ : ℝ) (N : ℕ) :
    2 * sin (φ / 2) * ∑ n ∈ range N, cos (n * φ) = sin ((N - 1 / 2) * φ) + sin (φ / 2) := by
  induction N with
  | zero =>
    simp only [range_zero, sum_empty, mul_zero, CharP.cast_eq_zero, zero_sub]
    rw [show -(1 / 2 : ℝ) * φ = -(φ / 2) by ring, sin_neg]; ring
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    have e1 : ((n : ℝ) + 1 - 1 / 2) * φ = n * φ + φ / 2 := by ring
    have e2 : ((n : ℝ) - 1 / 2) * φ = n * φ - φ / 2 := by ring
    rw [e1, e2, sin_add, sin_sub]
    ring

/-- `2 sin(φ/2) Σ_{n<N} sin(nφ) = cos(φ/2) − cos((N − ½)φ)`. -/
lemma sum_sin_mul (φ : ℝ) (N : ℕ) :
    2 * sin (φ / 2) * ∑ n ∈ range N, sin (n * φ) = cos (φ / 2) - cos ((N - 1 / 2) * φ) := by
  induction N with
  | zero =>
    simp only [range_zero, sum_empty, mul_zero, CharP.cast_eq_zero, zero_sub]
    rw [show -(1 / 2 : ℝ) * φ = -(φ / 2) by ring, cos_neg]; ring
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    have e1 : ((n : ℝ) + 1 - 1 / 2) * φ = n * φ + φ / 2 := by ring
    have e2 : ((n : ℝ) - 1 / 2) * φ = n * φ - φ / 2 := by ring
    rw [e1, e2, cos_add, cos_sub]
    ring

/-- The array factor: `(Σ cos nφ)² + (Σ sin nφ)² = sin²(Nφ/2)/sin²(φ/2)`. -/
theorem arrayFactor_eq {φ : ℝ} (hφ : sin (φ / 2) ≠ 0) (N : ℕ) :
    (∑ n ∈ range N, cos (n * φ)) ^ 2 + (∑ n ∈ range N, sin (n * φ)) ^ 2 =
      sin (N * φ / 2) ^ 2 / sin (φ / 2) ^ 2 := by
  have hc := sum_cos_mul φ N
  have hs := sum_sin_mul φ N
  rw [eq_div_iff (pow_ne_zero 2 hφ)]
  have key : (2 * sin (φ / 2) * ∑ n ∈ range N, cos (n * φ)) ^ 2 +
      (2 * sin (φ / 2) * ∑ n ∈ range N, sin (n * φ)) ^ 2 = 4 * sin (N * φ / 2) ^ 2 := by
    rw [hc, hs]
    have hA : cos (((N : ℝ) - 1 / 2) * φ + φ / 2) = 1 - 2 * sin (N * φ / 2) ^ 2 := by
      rw [show ((N : ℝ) - 1 / 2) * φ + φ / 2 = 2 * (N * φ / 2) by ring, cos_two_mul,
        cos_sq']
      ring
    rw [cos_add] at hA
    nlinarith [sin_sq_add_cos_sq (((N : ℝ) - 1 / 2) * φ), sin_sq_add_cos_sq (φ / 2)]
  nlinarith [key]

/-- The spec's N-slit intensity. -/
def intensity (N : ℕ) (b d θ lam : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..1, cos (π * b * sin θ / lam * u)) ^ 2 *
    ((∑ n ∈ range N, cos (2 * π * n * d * sin θ / lam)) ^ 2 +
      (∑ n ∈ range N, sin (2 * π * n * d * sin θ / lam)) ^ 2) / (N : ℝ) ^ 2

/-- The intensity rewritten with `sinc` for the envelope and `nφ`, `φ = 2π d sin θ/λ`, in the
array sums. -/
lemma intensity_eq (N : ℕ) (b d θ lam : ℝ) :
    intensity N b d θ lam = sinc (π * b * sin θ / lam) ^ 2 *
      ((∑ n ∈ range N, cos (n * (2 * π * d * sin θ / lam))) ^ 2 +
        (∑ n ∈ range N, sin (n * (2 * π * d * sin θ / lam))) ^ 2) / (N : ℝ) ^ 2 := by
  unfold intensity
  rw [envelope_eq_sinc]
  have e : ∀ n : ℕ, 2 * π * (n : ℝ) * d * sin θ / lam = n * (2 * π * d * sin θ / lam) := by
    intro n; ring
  simp_rw [e]

/-- Narrow slits (spec `limits[0]`): as `b → 0`,
`I → (sin(N π d sin θ/λ)/(N sin(π d sin θ/λ)))²`. -/
theorem intensity_narrow_slits {N : ℕ} (hN : N ≠ 0) {d θ lam : ℝ}
    (hs : sin (π * d * sin θ / lam) ≠ 0) :
    Tendsto (fun b => intensity N b d θ lam) (𝓝 0)
      (𝓝 ((sin (N * π * d * sin θ / lam) / (N * sin (π * d * sin θ / lam))) ^ 2)) := by
  simp_rw [intensity_eq]
  have hc : Continuous (fun b => sinc (π * b * sin θ / lam)) :=
    continuous_sinc.comp (by fun_prop)
  have h := ((hc.tendsto 0).pow 2).mul_const
    (((∑ n ∈ range N, cos (n * (2 * π * d * sin θ / lam))) ^ 2 +
        (∑ n ∈ range N, sin (n * (2 * π * d * sin θ / lam))) ^ 2) / (N : ℝ) ^ 2)
  simp only [mul_zero, zero_mul, zero_div, sinc_zero, one_pow, one_mul] at h
  convert h using 1
  · funext b; ring
  · have hφ : sin (2 * π * d * sin θ / lam / 2) ≠ 0 := by
      rwa [show 2 * π * d * sin θ / lam / 2 = π * d * sin θ / lam by ring]
    rw [arrayFactor_eq hφ, show 2 * π * d * sin θ / lam / 2 = π * d * sin θ / lam by ring,
      show (N : ℝ) * (2 * π * d * sin θ / lam) / 2 = N * π * d * sin θ / lam by ring]
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    field_simp

/-- At `θ = 0` the intensity is exactly 1 (central principal maximum). -/
theorem intensity_zero {N : ℕ} (hN : N ≠ 0) (b d lam : ℝ) : intensity N b d 0 lam = 1 := by
  rw [intensity_eq]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  simp [hN']

/-- Straight through (spec `limits[1]`): `I → 1` as `θ → 0`. -/
theorem intensity_straight_through {N : ℕ} (hN : N ≠ 0) (b d lam : ℝ) :
    Tendsto (fun θ => intensity N b d θ lam) (𝓝 0) (𝓝 1) := by
  rw [← intensity_zero hN b d lam]
  have hc : Continuous (fun θ => intensity N b d θ lam) := by
    simp_rw [intensity_eq]
    have : Continuous (fun θ => sinc (π * b * sin θ / lam)) := continuous_sinc.comp (by fun_prop)
    fun_prop
  exact hc.tendsto 0

end Stoodfast.Fields.Optics.Grating

#print axioms Stoodfast.Fields.Optics.Grating.envelope_eq_sinc
#print axioms Stoodfast.Fields.Optics.Grating.arrayFactor_eq
#print axioms Stoodfast.Fields.Optics.Grating.intensity_narrow_slits
#print axioms Stoodfast.Fields.Optics.Grating.intensity_zero
#print axioms Stoodfast.Fields.Optics.Grating.intensity_straight_through
