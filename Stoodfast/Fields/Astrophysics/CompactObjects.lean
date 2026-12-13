/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · astrophysics · black-hole orbits, redshift and the chirp time

Closed forms around compact objects.

Specs covered: `kerr-photon-orbit-radius`, `kerr-isco-radius`,
`schwarzschild-gravitational-redshift`, `gravitational-wave-chirp-coalescence-time`.

## Main results

* `kerrPhoton_cubic`: the spec's photon-orbit radius solves `r (r − 3 r_g)² = 4 χ² r_g³`
  (`r_g = GM/c²`), the equatorial circular-photon-orbit condition of the Kerr metric, for
  every `|χ| ≤ 1`.
* `kerrPhoton_zero`, `kerrPhoton_one`, `kerrPhoton_neg_one`: `3 r_g` without spin, `r_g` and
  `4 r_g` at extremal prograde and retrograde spin.
* `kerrIsco_zero`, `kerrIsco_one`: the innermost stable circular orbit is `6 r_g` without
  spin and `r_g` at extremal spin.
* `redshift_identity`: `(1 + z)² (1 − 2GM/(R c²)) = 1`.
* `redshift_weak_field`: as a function of the compactness `x = GM/(R c²)`, `z` vanishes at
  `x = 0` with slope 1, so `z ≈ GM/(R c²)`.
* `integral_chirp`: `∫₀¹ u^{5/3} du = 3/8`.
* `chirpTime_eq`: the spec's expression with that integral is `(5/256)(π f)^{−8/3} K^{−5/3}`,
  `K = G M_c/c³`.
* `chirpTime_hasDerivAt`: this time-to-coalescence obeys `dt/df = −1/ḟ` with the quadrupole
  chirp rate `ḟ = (96/5) π^{8/3} K^{5/3} f^{11/3}`.

## Assumptions

The Kerr photon-orbit cubic and the Bardeen–Press–Teukolsky ISCO expression are taken from
the literature (J. M. Bardeen, W. H. Press and S. A. Teukolsky, *Astrophys. J.* 178, 347
(1972), equation numbers to check); the leading-order quadrupole chirp rate is the stated
model equation.

## Not proved

The geodesic derivation of the photon-orbit cubic and of the ISCO formula; which root of the
cubic is the prograde photon orbit (the special values agree with the known ones); the
slow-rotation and near-extremal expansions; post-Newtonian corrections to the chirp.
-/

noncomputable section

namespace Stoodfast.Fields.Astrophysics.CompactObjects

open Real Filter Topology

/-! ## Kerr equatorial photon orbit -/

/-- The spec's photon-orbit radius `2GM/c² (1 + cos((2/3) arccos(−χ)))`. -/
def kerrPhoton (G M c chi : ℝ) : ℝ := 2 * G * M / c ^ 2 * (1 + cos (2 / 3 * arccos (-chi)))

/-- **Solves the photon-orbit cubic.** With `r_g = GM/c²`, the spec's radius satisfies
`r (r − 3 r_g)² = 4 χ² r_g³` for `|χ| ≤ 1`. -/
theorem kerrPhoton_cubic {chi : ℝ} (G M c : ℝ) (h1 : -1 ≤ chi) (h2 : chi ≤ 1) :
    kerrPhoton G M c chi * (kerrPhoton G M c chi - 3 * (G * M / c ^ 2)) ^ 2 =
      4 * chi ^ 2 * (G * M / c ^ 2) ^ 3 := by
  set φ := 2 / 3 * arccos (-chi) with hφ
  have h3 : cos (3 * φ) = 2 * chi ^ 2 - 1 := by
    have : 3 * φ = 2 * arccos (-chi) := by rw [hφ]; ring
    rw [this, cos_two_mul, cos_arccos (by linarith) (by linarith)]
    ring
  rw [cos_three_mul] at h3
  have hr : kerrPhoton G M c chi = G * M / c ^ 2 * (2 * (1 + cos φ)) := by
    rw [kerrPhoton]
    ring
  rw [hr]
  linear_combination 2 * (G * M / c ^ 2) ^ 3 * h3

/-- **No spin**: the photon sphere `3GM/c²`. -/
theorem kerrPhoton_zero (G M c : ℝ) : kerrPhoton G M c 0 = 3 * G * M / c ^ 2 := by
  have : (2 / 3 * (π / 2) : ℝ) = π / 3 := by ring
  rw [kerrPhoton, neg_zero, arccos_zero, this, cos_pi_div_three]
  ring

/-- **Extremal prograde spin**: `GM/c²`. -/
theorem kerrPhoton_one (G M c : ℝ) : kerrPhoton G M c 1 = G * M / c ^ 2 := by
  have : (2 / 3 * π : ℝ) = π - π / 3 := by ring
  rw [kerrPhoton, arccos_neg_one, this, cos_pi_sub, cos_pi_div_three]
  ring

/-- **Extremal retrograde spin**: `4GM/c²`. -/
theorem kerrPhoton_neg_one (G M c : ℝ) : kerrPhoton G M c (-1) = 4 * G * M / c ^ 2 := by
  rw [kerrPhoton, neg_neg, arccos_one, mul_zero, cos_zero]
  ring

/-! ## Kerr innermost stable circular orbit -/

/-- The auxiliary `Z₁ = 1 + (1 − χ²)^{1/3} ((1 + χ)^{1/3} + (1 − χ)^{1/3})`. -/
def kerrZ1 (chi : ℝ) : ℝ :=
  1 + (1 - chi ^ 2) ^ (1 / 3 : ℝ) * ((1 + chi) ^ (1 / 3 : ℝ) + (1 - chi) ^ (1 / 3 : ℝ))

/-- The auxiliary `Z₂ = √(3χ² + Z₁²)`. -/
def kerrZ2 (chi : ℝ) : ℝ := √(3 * chi ^ 2 + kerrZ1 chi ^ 2)

/-- The spec's prograde ISCO radius
`GM/c² (3 + Z₂ − √((3 − Z₁)(3 + Z₁ + 2 Z₂)))`. -/
def kerrIsco (G M c chi : ℝ) : ℝ :=
  G * M / c ^ 2 * (3 + kerrZ2 chi - √((3 - kerrZ1 chi) * (3 + kerrZ1 chi + 2 * kerrZ2 chi)))

/-- **No spin** (spec `limits[0]`): the Schwarzschild value `6GM/c²`. -/
theorem kerrIsco_zero (G M c : ℝ) : kerrIsco G M c 0 = 6 * G * M / c ^ 2 := by
  have hz1 : kerrZ1 0 = 3 := by
    simp only [kerrZ1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      add_zero, one_rpow]
    norm_num
  have hz2 : kerrZ2 0 = 3 := by
    rw [kerrZ2, hz1, show (3 * (0 : ℝ) ^ 2 + 3 ^ 2) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [kerrIsco, hz1, hz2, sub_self, zero_mul, sqrt_zero]
  ring

/-- **Extremal spin** (the endpoint of spec `limits[2]`): `GM/c²`. -/
theorem kerrIsco_one (G M c : ℝ) : kerrIsco G M c 1 = G * M / c ^ 2 := by
  have hz1 : kerrZ1 1 = 1 := by
    simp only [kerrZ1, one_pow, sub_self]
    rw [zero_rpow (by norm_num)]
    ring
  have hz2 : kerrZ2 1 = 2 := by
    rw [kerrZ2, hz1, show (3 * (1 : ℝ) ^ 2 + 1 ^ 2) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [kerrIsco, hz1, hz2, show ((3 - 1) * (3 + 1 + 2 * 2) : ℝ) = 4 ^ 2 by norm_num,
    sqrt_sq (by norm_num)]
  ring

/-! ## Schwarzschild surface redshift -/

/-- The spec's redshift `(1 − 2GM/(R c²))^{−1/2} − 1`. -/
def redshift (G M R c : ℝ) : ℝ := (1 - 2 * G * M / (R * c ^ 2)) ^ (-1 / 2 : ℝ) - 1

/-- `(1 + z)² (1 − 2GM/(R c²)) = 1`: the redshift factor is the inverse square root of the
metric coefficient, outside the horizon. -/
theorem redshift_identity {G M R c : ℝ} (h : 0 < 1 - 2 * G * M / (R * c ^ 2)) :
    (1 + redshift G M R c) ^ 2 * (1 - 2 * G * M / (R * c ^ 2)) = 1 := by
  rw [redshift, add_sub_cancel, ← rpow_natCast, ← rpow_mul h.le,
    show (-1 / 2 * ((2 : ℕ) : ℝ) : ℝ) = -1 by norm_num, rpow_neg_one, inv_mul_cancel₀ h.ne']

/-- **Weak field** (spec `limits[0]`): in terms of the compactness `x = GM/(R c²)` the
redshift is `(1 − 2x)^{−1/2} − 1`, which vanishes at `x = 0` with slope 1. -/
theorem redshift_weak_field :
    HasDerivAt (fun x : ℝ => (1 - 2 * x) ^ (-1 / 2 : ℝ) - 1) 1 0 := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_sub 1
  have h2 := (h1.rpow_const (p := (-1 / 2 : ℝ)) (Or.inl (by norm_num))).sub_const 1
  refine h2.congr_deriv ?_
  norm_num

/-! ## Chirp time to coalescence -/

/-- The defining integral: `∫₀¹ u^{5/3} du = 3/8`. -/
theorem integral_chirp : ∫ u in (0 : ℝ)..1, u ^ (5 / 3 : ℝ) = 3 / 8 := by
  rw [integral_rpow (Or.inl (by norm_num))]
  norm_num

/-- The spec's exact expression
`(5/96) π^{−8/3} K^{−5/3} f^{−8/3} ∫₀¹ u^{5/3} du`, with `K = G M_c/c³`. -/
def chirpTime (G Mc c f : ℝ) : ℝ :=
  5 / 96 * π ^ (-8 / 3 : ℝ) * (G * Mc / c ^ 3) ^ (-5 / 3 : ℝ) * f ^ (-8 / 3 : ℝ) *
    ∫ u in (0 : ℝ)..1, u ^ (5 / 3 : ℝ)

/-- **Closed form** (spec `limits[0]`): `t = (5/256)(π f)^{−8/3} (G M_c/c³)^{−5/3}`. -/
theorem chirpTime_eq {f : ℝ} (G Mc c : ℝ) (hf : 0 ≤ f) :
    chirpTime G Mc c f =
      5 / 256 * (π * f) ^ (-8 / 3 : ℝ) * (G * Mc / c ^ 3) ^ (-5 / 3 : ℝ) := by
  rw [chirpTime, integral_chirp, mul_rpow pi_pos.le hf]
  ring

/-- **Solves the chirp equation.** With the quadrupole rate
`ḟ = (96/5) π^{8/3} K^{5/3} f^{11/3}`, the time to coalescence obeys `dt/df = −1/ḟ`. -/
theorem chirpTime_hasDerivAt {G Mc c f : ℝ} (hK : 0 < G * Mc / c ^ 3) (hf : 0 < f) :
    HasDerivAt (chirpTime G Mc c)
      (-1 / (96 / 5 * π ^ (8 / 3 : ℝ) * (G * Mc / c ^ 3) ^ (5 / 3 : ℝ) * f ^ (11 / 3 : ℝ))) f := by
  have h := ((hasDerivAt_rpow_const (p := (-8 / 3 : ℝ)) (Or.inl hf.ne')).const_mul
    (5 / 96 * π ^ (-8 / 3 : ℝ) * (G * Mc / c ^ 3) ^ (-5 / 3 : ℝ))).mul_const
    (∫ u in (0 : ℝ)..1, u ^ (5 / 3 : ℝ))
  refine h.congr_deriv ?_
  have e1 : π ^ (-8 / 3 : ℝ) = (π ^ (8 / 3 : ℝ))⁻¹ := by
    rw [← rpow_neg pi_pos.le]
    norm_num
  have e2 : (G * Mc / c ^ 3) ^ (-5 / 3 : ℝ) = ((G * Mc / c ^ 3) ^ (5 / 3 : ℝ))⁻¹ := by
    rw [← rpow_neg hK.le]
    norm_num
  have e3 : f ^ (-8 / 3 - 1 : ℝ) = (f ^ (11 / 3 : ℝ))⁻¹ := by
    rw [← rpow_neg hf.le]
    norm_num
  have p1 : 0 < π ^ (8 / 3 : ℝ) := rpow_pos_of_pos pi_pos _
  have p2 : 0 < (G * Mc / c ^ 3) ^ (5 / 3 : ℝ) := rpow_pos_of_pos hK _
  have p3 : 0 < f ^ (11 / 3 : ℝ) := rpow_pos_of_pos hf _
  rw [integral_chirp, e1, e2, e3]
  field_simp

end Stoodfast.Fields.Astrophysics.CompactObjects

end

#print axioms Stoodfast.Fields.Astrophysics.CompactObjects.kerrPhoton_cubic
#print axioms Stoodfast.Fields.Astrophysics.CompactObjects.kerrPhoton_one
#print axioms Stoodfast.Fields.Astrophysics.CompactObjects.kerrIsco_zero
#print axioms Stoodfast.Fields.Astrophysics.CompactObjects.kerrIsco_one
#print axioms Stoodfast.Fields.Astrophysics.CompactObjects.redshift_identity
#print axioms Stoodfast.Fields.Astrophysics.CompactObjects.redshift_weak_field
#print axioms Stoodfast.Fields.Astrophysics.CompactObjects.chirpTime_eq
#print axioms Stoodfast.Fields.Astrophysics.CompactObjects.chirpTime_hasDerivAt
