/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · optics · unpolarised reflectance of an absorbing medium

**Formula (cited definition).** For a medium of complex index `N = n + i k` in vacuum, at angle
`θ`, with `D = n² − k² − sin²θ`, `Q = √(D² + 4n²k²)`, `a = √((Q + D)/2)`, `b² = (Q − D)/2`:
`R_s = ((cos θ − a)² + b²)/((cos θ + a)² + b²)`,
`R_p = R_s ((a − sin θ tan θ)² + b²)/((a + sin θ tan θ)² + b²)`, and `R = (R_s + R_p)/2`
(Fresnel equations for absorbing media: M. Born and E. Wolf, *Principles of Optics*, §14.2;
the `r_p = −r_s (u − sin θ tan θ)/(u + sin θ tan θ)` identity is in the spec's notes, to check).

## Main results

No `sorry`, no new axioms.
* `reflectance_normal`: at `θ = 0`, `R = ((n − 1)² + k²)/((n + 1)² + k²)` exactly (`n > 0`;
  at `n = k = 0` the spec's expression gives `1/2` through a `0/0` term).
* `reflectance_dielectric`: at `k = 0` with `sin²θ < n²` and `cos θ > 0`, `R` equals the
  average of the dielectric Fresnel reflectances
  `((cos θ − √(n² − sin²θ))/(cos θ + √(n² − sin²θ)))²` and
  `((n² cos θ − √(n² − sin²θ))/(n² cos θ + √(n² − sin²θ)))²` exactly (via
  `rs_mul_rp_factor`, a polynomial identity using `cos²θ = 1 − sin²θ`).

## Not proved

The grazing-incidence limit `R → 1` as `θ → π/2`; the derivation of the
Fresnel equations; total internal reflection (`sin²θ ≥ n²` with `k = 0`).
-/

noncomputable section

namespace Stoodfast.Fields.Optics.Fresnel

open Real

/-- The spec's unpolarised reflectance (written exactly as the spec's expression). -/
def reflectance (n k θ : ℝ) : ℝ :=
  ((cos θ - √((√((n ^ 2 - k ^ 2 - sin θ ^ 2) ^ 2 + 4 * n ^ 2 * k ^ 2)
        + n ^ 2 - k ^ 2 - sin θ ^ 2) / 2)) ^ 2
      + (√((n ^ 2 - k ^ 2 - sin θ ^ 2) ^ 2 + 4 * n ^ 2 * k ^ 2) - n ^ 2 + k ^ 2 + sin θ ^ 2) / 2) /
    ((cos θ + √((√((n ^ 2 - k ^ 2 - sin θ ^ 2) ^ 2 + 4 * n ^ 2 * k ^ 2)
        + n ^ 2 - k ^ 2 - sin θ ^ 2) / 2)) ^ 2
      + (√((n ^ 2 - k ^ 2 - sin θ ^ 2) ^ 2 + 4 * n ^ 2 * k ^ 2) - n ^ 2 + k ^ 2 + sin θ ^ 2) / 2) *
  (1 + ((√((√((n ^ 2 - k ^ 2 - sin θ ^ 2) ^ 2 + 4 * n ^ 2 * k ^ 2) + n ^ 2 - k ^ 2 - sin θ ^ 2) / 2)
          - sin θ * tan θ) ^ 2
        + (√((n ^ 2 - k ^ 2 - sin θ ^ 2) ^ 2 + 4 * n ^ 2 * k ^ 2)
          - n ^ 2 + k ^ 2 + sin θ ^ 2) / 2) /
      ((√((√((n ^ 2 - k ^ 2 - sin θ ^ 2) ^ 2 + 4 * n ^ 2 * k ^ 2) + n ^ 2 - k ^ 2 - sin θ ^ 2) / 2)
          + sin θ * tan θ) ^ 2
        + (√((n ^ 2 - k ^ 2 - sin θ ^ 2) ^ 2 + 4 * n ^ 2 * k ^ 2)
          - n ^ 2 + k ^ 2 + sin θ ^ 2) / 2)) / 2

/-- Normal incidence (spec `limits[0]`): `R = ((n − 1)² + k²)/((n + 1)² + k²)`. -/
theorem reflectance_normal {n : ℝ} (hn0 : 0 < n) (k : ℝ) :
    reflectance n k 0 = ((n - 1) ^ 2 + k ^ 2) / ((n + 1) ^ 2 + k ^ 2) := by
  have hn := hn0.le
  have hQ : √((n ^ 2 - k ^ 2) ^ 2 + 4 * n ^ 2 * k ^ 2) = n ^ 2 + k ^ 2 := by
    rw [show (n ^ 2 - k ^ 2) ^ 2 + 4 * n ^ 2 * k ^ 2 = (n ^ 2 + k ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have ha : √((n ^ 2 + k ^ 2 + n ^ 2 - k ^ 2) / 2) = n := by
    rw [show (n ^ 2 + k ^ 2 + n ^ 2 - k ^ 2) / 2 = n ^ 2 by ring, Real.sqrt_sq hn]
  have hden : 0 < (n + 1) ^ 2 + k ^ 2 := by positivity
  have h : 0 < n ^ 2 + k ^ 2 := by positivity
  unfold reflectance
  simp only [sin_zero, cos_zero, tan_zero, mul_zero, sub_zero, add_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [hQ, ha, show (n ^ 2 + k ^ 2 - n ^ 2 + k ^ 2) / 2 = k ^ 2 by ring]
  rw [show (n ^ 2 + k ^ 2) / (n ^ 2 + k ^ 2) = (1 : ℝ) by rw [div_self h.ne']]
  ring

/-- The polynomial identity behind the dielectric limit: with `n² = a² + S`, `c² = 1 − S`,
`(c − a)/(c + a) · (ac − S)/(ac + S) = −(n²c − a)/(n²c + a)`. -/
lemma rs_mul_rp_factor {a c S : ℝ} (hc : c ^ 2 = 1 - S) (h1 : c + a ≠ 0) (h2 : a * c + S ≠ 0)
    (h3 : (a ^ 2 + S) * c + a ≠ 0) :
    (c - a) / (c + a) * ((a * c - S) / (a * c + S)) =
      -(((a ^ 2 + S) * c - a) / ((a ^ 2 + S) * c + a)) := by
  rw [div_mul_div_comm, neg_div', div_eq_div_iff (mul_ne_zero h1 h2) h3]
  linear_combination (2 * a * c * (S + a ^ 2)) * hc

-- The hypothesis `hn` is unused by the proof but kept: the statement is kept stable.
set_option linter.unusedVariables false in
/-- Non-absorbing medium (spec `limits[1]`): at `k = 0`, `R` is the average of the dielectric
Fresnel reflectances. -/
theorem reflectance_dielectric {n θ : ℝ} (hn : 0 < n) (hc : 0 < cos θ)
    (hs : sin θ ^ 2 < n ^ 2) :
    reflectance n 0 θ =
      (((cos θ - √(n ^ 2 - sin θ ^ 2)) / (cos θ + √(n ^ 2 - sin θ ^ 2))) ^ 2 +
        ((n ^ 2 * cos θ - √(n ^ 2 - sin θ ^ 2)) /
          (n ^ 2 * cos θ + √(n ^ 2 - sin θ ^ 2))) ^ 2) / 2 := by
  set S := sin θ ^ 2 with hS
  set c := cos θ with hcdef
  have hD : 0 < n ^ 2 - S := by linarith
  set a := √(n ^ 2 - S) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 hD
  have ha2 : a ^ 2 = n ^ 2 - S := Real.sq_sqrt hD.le
  have hQ : √((n ^ 2 - 0 ^ 2 - S) ^ 2 + 4 * n ^ 2 * 0 ^ 2) = n ^ 2 - S := by
    rw [show (n ^ 2 - 0 ^ 2 - S) ^ 2 + 4 * n ^ 2 * 0 ^ 2 = (n ^ 2 - S) ^ 2 by ring,
      Real.sqrt_sq hD.le]
  have hA : √((n ^ 2 - S + n ^ 2 - 0 ^ 2 - S) / 2) = a := by
    rw [ha]; congr 1; ring
  have hB : (n ^ 2 - S - n ^ 2 + 0 ^ 2 + S) / 2 = 0 := by ring
  have htan : sin θ * tan θ = S / c := by
    rw [tan_eq_sin_div_cos, hS, hcdef]; ring
  have hc2 : c ^ 2 = 1 - S := by rw [hcdef, hS]; linarith [sin_sq_add_cos_sq θ]
  unfold reflectance
  rw [← hS, ← hcdef, hQ, hA, hB, htan]
  simp only [add_zero]
  have hn2 : n ^ 2 = a ^ 2 + S := by linarith
  have hS0 : 0 ≤ S := sq_nonneg _
  have hkey := rs_mul_rp_factor (a := a) (c := c) (S := S) hc2 (by positivity) (by positivity)
    (by positivity)
  have hrp : (a - S / c) ^ 2 / (a + S / c) ^ 2 = ((a * c - S) / (a * c + S)) ^ 2 := by
    rw [← div_pow]; congr 1; field_simp
  rw [hrp, hn2]
  have hsq : ((c - a) / (c + a)) ^ 2 * ((a * c - S) / (a * c + S)) ^ 2 =
      (((a ^ 2 + S) * c - a) / ((a ^ 2 + S) * c + a)) ^ 2 := by
    rw [← mul_pow, hkey, neg_sq]
  rw [← div_pow]
  rw [mul_add, mul_one, hsq]

end Stoodfast.Fields.Optics.Fresnel

#print axioms Stoodfast.Fields.Optics.Fresnel.reflectance_normal
#print axioms Stoodfast.Fields.Optics.Fresnel.rs_mul_rp_factor
#print axioms Stoodfast.Fields.Optics.Fresnel.reflectance_dielectric
