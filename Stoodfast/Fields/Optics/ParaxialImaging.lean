/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · optics · paraxial imaging and three one-equation designs

Closed forms of first-order (paraxial) optics, each derived from the equation that defines
it (E. Hecht, *Optics*, 5th ed., Pearson 2017, chapters 5 and 6 — to check), with the
real-is-positive sign convention of the library specs.

## Main results

* `thin_lens_image`: `1/s + 1/s' = 1/f` gives `s' = s f/(s − f)`
  (spec `thin-lens-conjugate-equation`); `tendsto_thin_lens_distant`: `s' → f` as `s → ∞`.
* `mirror_image`: `1/s + 1/s' = 2/R` gives `s' = s R/(2s − R)`
  (spec `paraxial-spherical-mirror`); `tendsto_mirror_distant`: `s' → R/2` as `s → ∞`.
* `lensmaker`: adding the paraxial refraction equations of the two surfaces of a thin lens
  gives `1/s + 1/s' = 1/f` with `f = 1/((n − 1)(c₁ − c₂))` (spec `lensmaker-equation`).
* `achromat_crown_power`: `φ₁ + φ₂ = φ` and `φ₁/V₁ + φ₂/V₂ = 0` give `φ₁ = φ V₁/(V₁ − V₂)`
  (spec `achromatic-doublet-powers`); `tendsto_achromat_dispersion_free`: `φ₁ → φ` as
  `V₁ → ∞`.
* `zone_plate_radius`: the half-wave path condition `√(r² + f²) = f + n λ/2` gives
  `r = √(n λ f + n² λ²/4)` (spec `fresnel-zone-plate-zone-radii`).
* `fresnel_drag`: the relativistic sum of `c/n` and the medium speed `v` has derivative
  `1 − 1/n²` in `v` at `v = 0` (spec `fresnel-drag-coefficient`).
* `laser_threshold_iff`: the round-trip condition `R₁ R₂ e^{2(g − α)L} = 1` holds exactly when
  `g = α + ln(1/(R₁R₂))/(2L)` (spec `laser-threshold-gain`).

## Assumptions

Paraxial rays; thin elements in contact; the Gaussian conjugate equations, the achromatism
condition, the zone-plate path condition, the velocity-addition law and the round-trip gain
condition enter as hypotheses or definitions.

## Not proved

The paraxial refraction equation of a single spherical surface; anything beyond first order
(aberrations); dispersion in the Fresnel drag (the Lorentz term).
-/

noncomputable section

namespace Stoodfast.Fields.Optics.ParaxialImaging

open Real Filter Topology

/-! ## Conjugate distances -/

/-- A general limit used for the distant-object cases: `s c/(a s − b) → c/a` as `s → ∞`. -/
lemma tendsto_mul_div_affine (a b c : ℝ) (ha : a ≠ 0) :
    Tendsto (fun s : ℝ => s * c / (a * s - b)) atTop (𝓝 (c / a)) := by
  have h : Tendsto (fun s : ℝ => b / s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 := (tendsto_const_nhds (x := c)).div ((tendsto_const_nhds (x := a)).sub h)
    (by simpa using ha)
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  by_cases h0 : a * s - b = 0
  · have : a - b / s = 0 := by
      field_simp
      linarith
    simp [h0, this]
  · have : a - b / s ≠ 0 := by
      intro h1
      apply h0
      field_simp at h1
      linarith
    simp only [Pi.div_apply]
    field_simp

/-- **Thin-lens image distance** (spec `thin-lens-conjugate-equation`): the Gaussian
equation `1/s + 1/s' = 1/f` gives `s' = s f/(s − f)`. -/
theorem thin_lens_image {s s' f : ℝ} (hs : s ≠ 0) (hs' : s' ≠ 0) (hf : f ≠ 0) (hsf : s ≠ f)
    (h : 1 / s + 1 / s' = 1 / f) : s' = s * f / (s - f) := by
  have h1 : s - f ≠ 0 := sub_ne_zero.mpr hsf
  field_simp at h ⊢
  linear_combination -h

/-- Spec limit "distant object": the image distance tends to `f` as `s → ∞`. -/
theorem tendsto_thin_lens_distant (f : ℝ) :
    Tendsto (fun s : ℝ => s * f / (s - f)) atTop (𝓝 f) := by
  simpa using tendsto_mul_div_affine 1 f f one_ne_zero

/-- **Spherical-mirror image distance** (spec `paraxial-spherical-mirror`): the mirror
equation `1/s + 1/s' = 2/R` gives `s' = s R/(2s − R)`. -/
theorem mirror_image {s s' R : ℝ} (hs : s ≠ 0) (hs' : s' ≠ 0) (hR : R ≠ 0) (hsR : 2 * s ≠ R)
    (h : 1 / s + 1 / s' = 2 / R) : s' = s * R / (2 * s - R) := by
  have h1 : 2 * s - R ≠ 0 := sub_ne_zero.mpr hsR
  rw [eq_div_iff h1]
  field_simp at h
  linear_combination -h

/-- Spec limit "object at infinity": the image distance tends to the paraxial focus `R/2`. -/
theorem tendsto_mirror_distant (R : ℝ) :
    Tendsto (fun s : ℝ => s * R / (2 * s - R)) atTop (𝓝 (R / 2)) :=
  tendsto_mul_div_affine 2 R R two_ne_zero

/-- **Lensmaker's equation** (spec `lensmaker-equation`). A thin lens of index `n` in a medium
of index 1: the first surface (curvature `c₁`) images the object at `s` to an intermediate
point at `s₁` inside the glass, `1/s + n/s₁ = (n − 1) c₁`; the second surface (curvature `c₂`)
takes that point as a virtual object, `−n/s₁ + 1/s' = (1 − n) c₂`. Adding the two gives the
Gaussian equation with focal length `1/((n − 1)(c₁ − c₂))`. -/
theorem lensmaker {n c1 c2 s s1 s' : ℝ}
    (hsurf1 : 1 / s + n / s1 = (n - 1) * c1) (hsurf2 : -n / s1 + 1 / s' = (1 - n) * c2) :
    1 / s + 1 / s' = 1 / (1 / ((n - 1) * (c1 - c2))) := by
  rw [one_div_one_div]
  have : -n / s1 = -(n / s1) := neg_div _ _
  linear_combination hsurf1 + hsurf2 - this

/-! ## Achromatic doublet -/

/-- **Crown power of a thin achromatic doublet** (spec `achromatic-doublet-powers`). Total
power `φ₁ + φ₂ = φ` and equal C and F focal lengths `φ₁/V₁ + φ₂/V₂ = 0` force
`φ₁ = φ V₁/(V₁ − V₂)`. -/
theorem achromat_crown_power {phi phi1 phi2 V1 V2 : ℝ} (hV1 : V1 ≠ 0) (hV2 : V2 ≠ 0)
    (hV : V1 ≠ V2) (hpower : phi1 + phi2 = phi) (hachromat : phi1 / V1 + phi2 / V2 = 0) :
    phi1 = phi * V1 / (V1 - V2) := by
  have h1 : V1 - V2 ≠ 0 := sub_ne_zero.mpr hV
  rw [eq_div_iff h1, ← hpower]
  field_simp at hachromat
  linear_combination -hachromat

/-- Spec limit "dispersion-free crown": `φ₁ → φ` as `V₁ → ∞`. -/
theorem tendsto_achromat_dispersion_free (phi V2 : ℝ) :
    Tendsto (fun V1 : ℝ => phi * V1 / (V1 - V2)) atTop (𝓝 phi) := by
  have h := tendsto_mul_div_affine 1 V2 phi one_ne_zero
  simp only [one_mul, div_one] at h
  refine h.congr fun V1 => ?_
  rw [mul_comm]

/-! ## Fresnel zone plate -/

/-- **Zone radii of a Fresnel zone plate** (spec `fresnel-zone-plate-zone-radii`). If the
path from the edge of zone `n` (radius `r ≥ 0`) to the focus exceeds the on-axis path `f` by
`n` half-wavelengths, `√(r² + f²) = f + n λ/2`, then `r = √(n λ f + n² λ²/4)`. -/
theorem zone_plate_radius {r f n lam : ℝ} (hr : 0 ≤ r)
    (hpath : √(r ^ 2 + f ^ 2) = f + n * lam / 2) :
    r = √(n * lam * f + n ^ 2 * lam ^ 2 / 4) := by
  have h1 : r ^ 2 + f ^ 2 = (f + n * lam / 2) ^ 2 := by
    rw [← hpath, sq_sqrt (by positivity)]
  have h2 : n * lam * f + n ^ 2 * lam ^ 2 / 4 = r ^ 2 := by linear_combination -h1
  rw [h2, sqrt_sq hr]

/-! ## Fresnel drag -/

/-- The relativistic sum of the light speed `c/n` in a medium at rest and the medium speed
`v` (collinear): `(c/n + v)/(1 + v/(n c))`. -/
def lightSpeedInMovingMedium (c n v : ℝ) : ℝ := (c / n + v) / (1 + v / (n * c))

/-- **Fresnel drag coefficient** (spec `fresnel-drag-coefficient`). The speed of light in a
moving non-dispersive medium is `c/n` at `v = 0`, and its first-order change with the medium
speed is `1 − 1/n²`. -/
theorem fresnel_drag {c n : ℝ} (hc : c ≠ 0) (hn : n ≠ 0) :
    lightSpeedInMovingMedium c n 0 = c / n ∧
      HasDerivAt (lightSpeedInMovingMedium c n) (1 - 1 / n ^ 2) 0 := by
  refine ⟨by simp [lightSpeedInMovingMedium], ?_⟩
  have hnum : HasDerivAt (fun v : ℝ => c / n + v) 1 0 := (hasDerivAt_id' 0).const_add _
  have hden : HasDerivAt (fun v : ℝ => 1 + v / (n * c)) (1 / (n * c)) 0 :=
    ((hasDerivAt_id' 0).div_const _).const_add _
  have h := hnum.div hden (by simp)
  refine HasDerivAt.congr_deriv (f := lightSpeedInMovingMedium c n) h ?_
  field_simp
  ring

/-! ## Laser threshold -/

/-- **Threshold gain of a two-mirror laser** (spec `laser-threshold-gain`). The round-trip
condition `R₁ R₂ e^{2(g − α)L} = 1` holds exactly when `g = α + ln(1/(R₁R₂))/(2L)`. -/
theorem laser_threshold_iff {g alpha R1 R2 L : ℝ} (hR1 : 0 < R1) (hR2 : 0 < R2) (hL : 0 < L) :
    R1 * R2 * exp (2 * (g - alpha) * L) = 1 ↔ g = alpha + log (1 / (R1 * R2)) / (2 * L) := by
  have hR : 0 < R1 * R2 := mul_pos hR1 hR2
  constructor
  · intro h
    have h1 : exp (2 * (g - alpha) * L) = 1 / (R1 * R2) := by
      rw [eq_div_iff hR.ne']
      linear_combination h
    have h2 : 2 * (g - alpha) * L = log (1 / (R1 * R2)) := by
      rw [← h1, log_exp]
    rw [← h2]
    field_simp
    ring
  · intro h
    have h2 : 2 * (g - alpha) * L = log (1 / (R1 * R2)) := by
      rw [h]
      field_simp
      ring
    rw [h2, exp_log (by positivity)]
    field_simp

end Stoodfast.Fields.Optics.ParaxialImaging

#print axioms Stoodfast.Fields.Optics.ParaxialImaging.thin_lens_image
#print axioms Stoodfast.Fields.Optics.ParaxialImaging.tendsto_thin_lens_distant
#print axioms Stoodfast.Fields.Optics.ParaxialImaging.mirror_image
#print axioms Stoodfast.Fields.Optics.ParaxialImaging.tendsto_mirror_distant
#print axioms Stoodfast.Fields.Optics.ParaxialImaging.lensmaker
#print axioms Stoodfast.Fields.Optics.ParaxialImaging.achromat_crown_power
#print axioms Stoodfast.Fields.Optics.ParaxialImaging.zone_plate_radius
#print axioms Stoodfast.Fields.Optics.ParaxialImaging.fresnel_drag
#print axioms Stoodfast.Fields.Optics.ParaxialImaging.laser_threshold_iff
