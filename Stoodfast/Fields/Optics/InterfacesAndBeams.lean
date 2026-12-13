/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · optics · refraction at a plane interface and Gaussian-beam closed forms

Snell's law `n_i sin θ_i = n_t sin θ_t` and its three named angles, the escape-cone fraction
that follows from the critical angle, and two closed forms for the fundamental Gaussian beam
(E. Hecht, *Optics*, 5th ed., Pearson 2017, chapter 4 — to check; A. E. Siegman, *Lasers*,
University Science Books 1986, chapter 17 — to check).

## Main results

* `snell_refraction_angle`, `snell_unique`: `θ_t = arcsin(n_i sin θ_i/n_t)` satisfies Snell's
  law and is the only angle in `[−π/2, π/2]` that does (spec `snells-law`);
  `snell_matched`: equal indices give `θ_t = θ_i` (a spec limit).
* `critical_angle_grazing`, `no_refraction_beyond_critical`: at `θ_c = arcsin(n₂/n₁)` the
  refracted ray is at grazing emergence, and for `θ_c < θ ≤ π/2` Snell's law has no real
  solution (spec `critical-angle`).
* `brewster_snell`, `brewster_no_p_reflection`: at `θ_B = arctan(n₂/n₁)` the refracted ray is
  at `π/2 − θ_B` and the Fresnel p-amplitude vanishes (spec `brewster-angle`).
* `escape_cone_fraction`: the solid-angle fraction of an isotropic source inside the critical
  cone, `(1/4π)∫₀^{θ_c} 2π sin θ dθ`, is `(1 − √(1 − (n₂/n₁)²))/2`
  (spec `dielectric-escape-cone-fraction`); `escape_cone_matched`: `1/2` at `n₂ = n₁`.
* `gaussian_aperture_fraction`: integrating the Gaussian intensity over a centred disc of
  radius `a` gives `1 − e^{−2a²/w²}` (spec `gaussian-beam-aperture-transmission`);
  `tendsto_gaussian_aperture_large`: the fraction tends to 1 as `a → ∞`.
* `beamRadius_waist`, `tendsto_beamRadius_far`: `w(0) = w₀` and `w(z)/z → λ/(π w₀)` as
  `z → ∞` (spec `gaussian-beam-radius`, both limits).

## Assumptions

Snell's law and the Fresnel p-amplitude `(n₂ cos θ_i − n₁ cos θ_t)/(n₂ cos θ_i + n₁ cos θ_t)`
as definitions; isotropic emission and loss-free transmission inside the escape cone (Fresnel
losses ignored, as in the spec); the TEM00 intensity `(2P/(π w²)) e^{−2r²/w²}`.

## Not proved

Snell's law from Maxwell's equations; the Fresnel coefficients; the paraxial wave equation
behind the Gaussian beam.
-/

noncomputable section

namespace Stoodfast.Fields.Optics.InterfacesAndBeams

open Real Filter Topology Set

/-! ## Snell's law -/

/-- **Snell's law, existence** (spec `snells-law`). When `|n_i sin θ_i/n_t| ≤ 1` the angle
`arcsin(n_i sin θ_i/n_t)` satisfies `n_i sin θ_i = n_t sin θ_t`. -/
theorem snell_refraction_angle {ni nt thetai : ℝ} (hnt : nt ≠ 0)
    (h1 : -1 ≤ ni * sin thetai / nt) (h2 : ni * sin thetai / nt ≤ 1) :
    ni * sin thetai = nt * sin (arcsin (ni * sin thetai / nt)) := by
  rw [sin_arcsin h1 h2]
  field_simp

/-- **Snell's law, uniqueness.** Any angle in `[−π/2, π/2]` satisfying
`n_i sin θ_i = n_t sin θ_t` is the spec's `arcsin(n_i sin θ_i/n_t)`. -/
theorem snell_unique {ni nt thetai thetat : ℝ} (hnt : nt ≠ 0)
    (hsnell : ni * sin thetai = nt * sin thetat) (hlo : -(π / 2) ≤ thetat)
    (hhi : thetat ≤ π / 2) : thetat = arcsin (ni * sin thetai / nt) := by
  have : ni * sin thetai / nt = sin thetat := by
    rw [hsnell]
    field_simp
  rw [this, arcsin_sin hlo hhi]

/-- Spec limit "matched refractive indices": the ray is undeviated. -/
theorem snell_matched {n thetai : ℝ} (hn : n ≠ 0) (hlo : -(π / 2) ≤ thetai)
    (hhi : thetai ≤ π / 2) : arcsin (n * sin thetai / n) = thetai := by
  rw [mul_div_cancel_left₀ _ hn, arcsin_sin hlo hhi]

/-! ## Critical angle -/

/-- **Critical angle, grazing emergence** (spec `critical-angle`). At incidence
`arcsin(n₂/n₁)` (with `0 < n₂ ≤ n₁`) Snell's law gives `sin θ_t = 1`: the refracted ray runs
along the interface. -/
theorem critical_angle_grazing {n1 n2 : ℝ} (hn2 : 0 < n2) (h : n2 ≤ n1) :
    n1 * sin (arcsin (n2 / n1)) = n2 * sin (π / 2) := by
  have hn1 : 0 < n1 := hn2.trans_le h
  rw [sin_arcsin (by linarith [div_pos hn2 hn1]) ((div_le_one hn1).mpr h), sin_pi_div_two]
  field_simp

/-- **Total internal reflection beyond the critical angle.** For incidence
`arcsin(n₂/n₁) < θ ≤ π/2`, the required `sin θ_t = n₁ sin θ/n₂` exceeds 1, so no real
refracted angle exists. -/
theorem no_refraction_beyond_critical {n1 n2 theta : ℝ} (hn2 : 0 < n2) (h : n2 ≤ n1)
    (hc : arcsin (n2 / n1) < theta) (hhi : theta ≤ π / 2) (thetat : ℝ) :
    n1 * sin theta ≠ n2 * sin thetat := by
  have hn1 : 0 < n1 := hn2.trans_le h
  have hlo : -(π / 2) ≤ theta := (neg_pi_div_two_le_arcsin _).trans hc.le
  have hsin : n2 / n1 < sin theta := by
    have := strictMonoOn_sin ⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩
      ⟨hlo, hhi⟩ hc
    rwa [sin_arcsin (by linarith [div_pos hn2 hn1]) ((div_le_one hn1).mpr h)] at this
  have h1 : n2 < n1 * sin theta := by
    rw [div_lt_iff₀ hn1] at hsin
    linarith
  have h2 : n2 * sin thetat ≤ n2 := by
    nlinarith [sin_le_one thetat]
  linarith

/-! ## Brewster's angle -/

/-- **Brewster's angle and Snell's law** (spec `brewster-angle`). At incidence
`θ_B = arctan(n₂/n₁)` the refracted ray is at `π/2 − θ_B`: reflected and refracted rays are
perpendicular. -/
theorem brewster_snell {n1 n2 : ℝ} (hn1 : n1 ≠ 0) :
    n1 * sin (arctan (n2 / n1)) = n2 * sin (π / 2 - arctan (n2 / n1)) := by
  have hc : cos (arctan (n2 / n1)) ≠ 0 := (cos_arctan_pos _).ne'
  have ht : sin (arctan (n2 / n1)) = n2 / n1 * cos (arctan (n2 / n1)) := by
    have := tan_arctan (n2 / n1)
    rw [tan_eq_sin_div_cos] at this
    field_simp at this ⊢
    linear_combination this
  rw [sin_pi_div_two_sub, ht]
  field_simp

/-- **No reflection of p-polarised light at Brewster's angle.** With the refracted angle
`π/2 − θ_B` of `brewster_snell`, the Fresnel p-amplitude
`(n₂ cos θ_i − n₁ cos θ_t)/(n₂ cos θ_i + n₁ cos θ_t)` is zero at `θ_i = arctan(n₂/n₁)`. -/
theorem brewster_no_p_reflection {n1 n2 : ℝ} (hn1 : n1 ≠ 0) :
    (n2 * cos (arctan (n2 / n1)) - n1 * cos (π / 2 - arctan (n2 / n1))) /
      (n2 * cos (arctan (n2 / n1)) + n1 * cos (π / 2 - arctan (n2 / n1))) = 0 := by
  have h := brewster_snell (n2 := n2) hn1
  rw [sin_pi_div_two_sub] at h
  rw [cos_pi_div_two_sub, h, sub_self, zero_div]

/-! ## Escape cone -/

/-- **Escape-cone fraction** (spec `dielectric-escape-cone-fraction`). The fraction of the
full solid angle `4π` inside a cone of half-angle `θ_c = arcsin(n₂/n₁)`,
`(1/4π) ∫₀^{θ_c} 2π sin θ dθ`, is `(1 − √(1 − (n₂/n₁)²))/2`. -/
theorem escape_cone_fraction (n1 n2 : ℝ) :
    1 / (4 * π) * ∫ theta in (0 : ℝ)..arcsin (n2 / n1), 2 * π * sin theta =
      (1 - √(1 - (n2 / n1) ^ 2)) / 2 := by
  rw [intervalIntegral.integral_const_mul, integral_sin, cos_zero, cos_arcsin]
  field_simp
  ring

/-- Spec limit "index-matched interface": with `n₂ = n₁` half of the light (the whole forward
hemisphere) is inside the cone. -/
theorem escape_cone_matched {n : ℝ} (hn : n ≠ 0) : (1 - √(1 - (n / n) ^ 2)) / 2 = 1 / 2 := by
  rw [div_self hn]
  norm_num

/-! ## Gaussian beam through a circular aperture -/

/-- **Power fraction through a centred aperture** (spec
`gaussian-beam-aperture-transmission`). The TEM00 intensity of unit total power,
`(2/(π w²)) e^{−2r²/w²}`, integrated over the disc `r ≤ a` (area element `2π r dr`), gives
`1 − e^{−2a²/w²}`. -/
theorem gaussian_aperture_fraction {w : ℝ} (hw : w ≠ 0) (a : ℝ) :
    ∫ r in (0 : ℝ)..a, 2 / (π * w ^ 2) * exp (-2 * r ^ 2 / w ^ 2) * (2 * π * r) =
      1 - exp (-2 * a ^ 2 / w ^ 2) := by
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) a, HasDerivAt (fun r : ℝ => -exp (-2 * r ^ 2 / w ^ 2))
      (2 / (π * w ^ 2) * exp (-2 * r ^ 2 / w ^ 2) * (2 * π * r)) r := by
    intro r _
    have h1 : HasDerivAt (fun r : ℝ => -2 * r ^ 2 / w ^ 2) (-2 * (2 * r) / w ^ 2) r := by
      have := (((hasDerivAt_id' r).fun_pow 2).const_mul (-2 : ℝ)).div_const (w ^ 2)
      simpa using this
    convert h1.exp.neg using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    exp_zero]
  ring

/-- Spec limit "large aperture": the whole beam passes, `1 − e^{−2a²/w²} → 1` as `a → ∞`. -/
theorem tendsto_gaussian_aperture_large {w : ℝ} (hw : w ≠ 0) :
    Tendsto (fun a : ℝ => 1 - exp (-2 * a ^ 2 / w ^ 2)) atTop (𝓝 1) := by
  have hpos : 0 < 2 / w ^ 2 := by positivity
  have h1 : Tendsto (fun a : ℝ => 2 / w ^ 2 * a ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).const_mul_atTop hpos
  have h2 : Tendsto (fun a : ℝ => exp (-(2 / w ^ 2 * a ^ 2))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp h1
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub h2
  rw [sub_zero] at h3
  refine h3.congr fun a => ?_
  congr 2
  ring

/-! ## Gaussian beam radius -/

/-- The spec's beam radius `w(z) = w₀ √(1 + (λ z/(π w₀²))²)`. -/
def beamRadius (w0 lam z : ℝ) : ℝ := w0 * √(1 + (lam * z / (π * w0 ^ 2)) ^ 2)

/-- Spec limit "at the waist": `w(0) = w₀`. -/
theorem beamRadius_waist (w0 lam : ℝ) : beamRadius w0 lam 0 = w0 := by
  simp [beamRadius]

/-- Spec limit "far from the waist" (`gaussian-beam-radius`): the beam becomes a cone,
`w(z)/z → λ/(π w₀)` as `z → ∞`. -/
theorem tendsto_beamRadius_far {w0 lam : ℝ} (hw0 : 0 < w0) (hlam : 0 ≤ lam) :
    Tendsto (fun z : ℝ => beamRadius w0 lam z / z) atTop (𝓝 (lam / (π * w0))) := by
  have hc : 0 ≤ lam / (π * w0 ^ 2) := by positivity
  have h1 : Tendsto (fun z : ℝ => 1 / z ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have h2 := ((h1.add (tendsto_const_nhds (x := (lam / (π * w0 ^ 2)) ^ 2))).sqrt).const_mul w0
  rw [zero_add, sqrt_sq hc] at h2
  have e : w0 * (lam / (π * w0 ^ 2)) = lam / (π * w0) := by
    field_simp
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with z hz
  have hz2 : 1 / z ^ 2 + (lam / (π * w0 ^ 2)) ^ 2 =
      (1 + (lam * z / (π * w0 ^ 2)) ^ 2) / z ^ 2 := by
    field_simp
  rw [beamRadius, hz2, sqrt_div (by positivity), sqrt_sq hz.le]
  ring

end Stoodfast.Fields.Optics.InterfacesAndBeams

#print axioms Stoodfast.Fields.Optics.InterfacesAndBeams.snell_refraction_angle
#print axioms Stoodfast.Fields.Optics.InterfacesAndBeams.snell_unique
#print axioms Stoodfast.Fields.Optics.InterfacesAndBeams.no_refraction_beyond_critical
#print axioms Stoodfast.Fields.Optics.InterfacesAndBeams.brewster_no_p_reflection
#print axioms Stoodfast.Fields.Optics.InterfacesAndBeams.escape_cone_fraction
#print axioms Stoodfast.Fields.Optics.InterfacesAndBeams.gaussian_aperture_fraction
#print axioms Stoodfast.Fields.Optics.InterfacesAndBeams.tendsto_gaussian_aperture_large
#print axioms Stoodfast.Fields.Optics.InterfacesAndBeams.tendsto_beamRadius_far
