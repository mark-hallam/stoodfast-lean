/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · optics · summed multiple reflections: slab, integrating sphere, microring, Lyot filter

Two library formulas are geometric series of incoherently added passes; they are summed here
(`HasSum`). Two more are closed-form transmission functions whose exact special values,
bounds and product identity are proved (E. Hecht, *Optics*, 5th ed., Pearson 2017 — to
check; A. Yariv and P. Yeh, *Photonics*, 6th ed., Oxford 2007 — to check).

## Main results

* `hasSum_slab_transmittance`: the passes `(1 − R)² e^{−αd} (R² e^{−2αd})^k` sum to
  `(1 − R)² e^{−αd}/(1 − R² e^{−2αd})` (spec `incoherent-slab-transmittance`);
  `slab_transparent`: at `α = 0` this is `(1 − R)/(1 + R)` (a spec limit).
* `hasSum_sphere_radiance`: the wall radiance contributions `Φ ρ (ρ(1 − f))^k/(π A)` sum to
  `Φ ρ/(π A (1 − ρ(1 − f)))` (spec `integrating-sphere-radiance-multiplier`).
* `microring_resonance`, `microring_critical_coupling`, `microring_full_cross_coupling`,
  `microring_decoupled`, `microring_nonneg`, `microring_le_one`: for the all-pass ring
  (spec `microring-resonator-transmission`): on resonance `T = ((a − r)/(1 − a r))²`, zero at
  critical coupling `a = r`; `T = a²` at `r = 0`; `T = 1` at `r = 1`; `0 ≤ T ≤ 1`.
* `lyot_eq_sin_ratio`: `cos²x cos²2x cos²4x cos²8x = (sin 16x/(16 sin x))²`
  (spec `lyot-filter-transmission`); `lyot_peak`: `T = 1` at every `x = mπ`.

## Assumptions

Slab: equal face reflectance `R`, intensities add (no interference), Beer–Lambert absorption
`e^{−αd}` per pass. Sphere: Lambertian wall, each reflection keeps the fraction `ρ(1 − f)` of
the flux. Microring and Lyot filter: the closed-form transmissions are taken as definitions.

## Not proved

The coherent (Airy) slab; the coupled-mode derivation of the microring response; the Jones
calculus of the Lyot stages; the spec's small-retardance Gaussian approximation.
-/

noncomputable section

namespace Stoodfast.Fields.Optics.MultipleReflection

open Real

/-! ## Absorbing slab, incoherent passes -/

/-- **Incoherent slab transmittance** (spec `incoherent-slab-transmittance`). The beam that
has made `k` internal round trips leaves with intensity `(1 − R)² e^{−αd} (R² e^{−2αd})^k`;
the sum over `k` is the spec's closed form. -/
theorem hasSum_slab_transmittance {R alpha d : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1)
    (had : 0 ≤ alpha * d) :
    HasSum (fun k : ℕ => (1 - R) ^ 2 * exp (-alpha * d) * (R ^ 2 * exp (-2 * alpha * d)) ^ k)
      ((1 - R) ^ 2 * exp (-alpha * d) / (1 - R ^ 2 * exp (-2 * alpha * d))) := by
  have he : exp (-2 * alpha * d) ≤ 1 := by
    rw [exp_le_one_iff]
    linarith
  have hq0 : 0 ≤ R ^ 2 * exp (-2 * alpha * d) := by positivity
  have hq1 : R ^ 2 * exp (-2 * alpha * d) < 1 := by
    have : R ^ 2 < 1 := by nlinarith
    have hp := exp_pos (-2 * alpha * d)
    nlinarith
  have h := (hasSum_geometric_of_lt_one hq0 hq1).mul_left ((1 - R) ^ 2 * exp (-alpha * d))
  rwa [← div_eq_mul_inv] at h

/-- Spec limit "transparent slab": with `α = 0` the summed transmittance is
`(1 − R)/(1 + R)`. -/
theorem slab_transparent {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (d : ℝ) :
    (1 - R) ^ 2 * exp (-0 * d) / (1 - R ^ 2 * exp (-2 * 0 * d)) = (1 - R) / (1 + R) := by
  have h1 : (1 : ℝ) - R ≠ 0 := by linarith
  have h2 : (1 : ℝ) + R ≠ 0 := by linarith
  have h3 : (1 : ℝ) - R ^ 2 ≠ 0 := by
    have : (1 : ℝ) - R ^ 2 = (1 - R) * (1 + R) := by ring
    rw [this]
    exact mul_ne_zero h1 h2
  simp only [neg_zero, zero_mul, mul_zero, exp_zero, mul_one]
  field_simp
  ring

/-! ## Integrating sphere -/

/-- **Wall radiance of an integrating sphere** (spec
`integrating-sphere-radiance-multiplier`). After the first reflection the flux `Φ ρ` is spread
uniformly; each further reflection keeps the fraction `ρ(1 − f)`. A Lambertian wall of area
`A` carrying reflected flux `F` has radiance `F/(π A)`, so the contributions
`Φ ρ (ρ(1 − f))^k/(π A)` sum to the spec's closed form. -/
theorem hasSum_sphere_radiance {Phi rho f A : ℝ} (h0 : 0 ≤ rho * (1 - f))
    (h1 : rho * (1 - f) < 1) :
    HasSum (fun k : ℕ => Phi * rho * (rho * (1 - f)) ^ k / (π * A))
      (Phi * rho / (π * A * (1 - rho * (1 - f)))) := by
  have h := ((hasSum_geometric_of_lt_one h0 h1).mul_left (Phi * rho)).div_const (π * A)
  convert h using 1
  rw [← div_eq_mul_inv, div_div, mul_comm (1 - rho * (1 - f))]

/-! ## All-pass microring resonator -/

/-- The spec's through-port transmission
`(a² − 2 a r cos φ + r²)/(1 − 2 a r cos φ + a² r²)`. -/
def microring (a r phi : ℝ) : ℝ :=
  (a ^ 2 - 2 * a * r * cos phi + r ^ 2) / (1 - 2 * a * r * cos phi + a ^ 2 * r ^ 2)

/-- On resonance (`φ = 0`) the transmission is `((a − r)/(1 − a r))²`. -/
theorem microring_resonance (a r : ℝ) : microring a r 0 = ((a - r) / (1 - a * r)) ^ 2 := by
  rw [microring, cos_zero, div_pow]
  congr 1 <;> ring

/-- Critical coupling: with `a = r` the resonant transmission is zero. -/
theorem microring_critical_coupling (a : ℝ) : microring a a 0 = 0 := by
  rw [microring_resonance]
  simp

/-- Spec limit "full cross-coupling": at `r = 0` the transmission is `a²`. -/
theorem microring_full_cross_coupling (a phi : ℝ) : microring a 0 phi = a ^ 2 := by
  simp [microring]

/-- The denominator of the microring transmission is positive for `0 ≤ a, r < 1`. -/
lemma microring_den_pos {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (phi : ℝ) : 0 < 1 - 2 * a * r * cos phi + a ^ 2 * r ^ 2 := by
  have har : a * r < 1 := by nlinarith
  have h0 : 0 ≤ a * r := mul_nonneg ha0 hr0
  have hc := cos_le_one phi
  nlinarith [mul_le_mul_of_nonneg_left hc h0, sq_nonneg (1 - a * r), sq_pos_of_pos
    (sub_pos.mpr har)]

/-- Spec limit "weak coupling": at `r = 1` the bus is transparent, `T = 1`, whenever the
denominator is non-zero. -/
theorem microring_decoupled {a phi : ℝ} (h : 1 - 2 * a * cos phi + a ^ 2 ≠ 0) :
    microring a 1 phi = 1 := by
  rw [microring, div_eq_one_iff_eq (by simpa using h)]
  ring

/-- The transmission is non-negative for `0 ≤ a, r < 1`. -/
theorem microring_nonneg {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (phi : ℝ) : 0 ≤ microring a r phi := by
  refine div_nonneg ?_ (microring_den_pos ha0 ha1 hr0 hr1 phi).le
  have h0 : 0 ≤ a * r := mul_nonneg ha0 hr0
  have hc := cos_le_one phi
  nlinarith [mul_le_mul_of_nonneg_left hc h0, sq_nonneg (a - r)]

/-- The transmission is at most 1 for `0 ≤ a, r < 1` (a passive ring). -/
theorem microring_le_one {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (phi : ℝ) : microring a r phi ≤ 1 := by
  rw [microring, div_le_one (microring_den_pos ha0 ha1 hr0 hr1 phi)]
  have : 0 ≤ (1 - a ^ 2) * (1 - r ^ 2) :=
    mul_nonneg (by nlinarith) (by nlinarith)
  nlinarith

/-! ## Four-stage Lyot filter -/

/-- The spec's transmission as a function of `x = π Δn d/λ`:
`cos²x · cos²2x · cos²4x · cos²8x`. -/
def lyot (x : ℝ) : ℝ := cos x ^ 2 * cos (2 * x) ^ 2 * cos (4 * x) ^ 2 * cos (8 * x) ^ 2

/-- The product of the four stage cosines: `16 sin x cos x cos 2x cos 4x cos 8x = sin 16x`. -/
lemma sin_sixteen_mul (x : ℝ) :
    sin (16 * x) = 16 * sin x * cos x * cos (2 * x) * cos (4 * x) * cos (8 * x) := by
  have h16 : sin (16 * x) = 2 * sin (8 * x) * cos (8 * x) := by
    rw [← sin_two_mul]; ring_nf
  have h8 : sin (8 * x) = 2 * sin (4 * x) * cos (4 * x) := by
    rw [← sin_two_mul]; ring_nf
  have h4 : sin (4 * x) = 2 * sin (2 * x) * cos (2 * x) := by
    rw [← sin_two_mul]; ring_nf
  rw [h16, h8, h4, sin_two_mul]
  ring

/-- **Lyot filter as a grating-like ratio** (spec `lyot-filter-transmission`). Away from the
zeros of `sin x`, the four-stage product equals `(sin 16x/(16 sin x))²`, the exact form behind
the spec's sinc-squared passband. -/
theorem lyot_eq_sin_ratio {x : ℝ} (hx : sin x ≠ 0) :
    lyot x = (sin (16 * x) / (16 * sin x)) ^ 2 := by
  rw [sin_sixteen_mul, lyot]
  field_simp

/-- At every `x = mπ` (integer `m`) all four stages transmit fully: `T = 1`. -/
theorem lyot_peak (m : ℤ) : lyot (m * π) = 1 := by
  have h : ∀ k : ℤ, cos (k * π) ^ 2 = 1 := by
    intro k
    have hs : sin (k * π) = 0 := sin_int_mul_pi k
    nlinarith [sin_sq_add_cos_sq (k * π)]
  have h2 : cos (2 * (m * π)) ^ 2 = 1 := by
    have := h (2 * m); push_cast at this; rwa [mul_assoc] at this
  have h4 : cos (4 * (m * π)) ^ 2 = 1 := by
    have := h (4 * m); push_cast at this; rwa [mul_assoc] at this
  have h8 : cos (8 * (m * π)) ^ 2 = 1 := by
    have := h (8 * m); push_cast at this; rwa [mul_assoc] at this
  rw [lyot, h m, h2, h4, h8]
  norm_num

end Stoodfast.Fields.Optics.MultipleReflection

#print axioms Stoodfast.Fields.Optics.MultipleReflection.hasSum_slab_transmittance
#print axioms Stoodfast.Fields.Optics.MultipleReflection.slab_transparent
#print axioms Stoodfast.Fields.Optics.MultipleReflection.hasSum_sphere_radiance
#print axioms Stoodfast.Fields.Optics.MultipleReflection.microring_resonance
#print axioms Stoodfast.Fields.Optics.MultipleReflection.microring_le_one
#print axioms Stoodfast.Fields.Optics.MultipleReflection.microring_nonneg
#print axioms Stoodfast.Fields.Optics.MultipleReflection.lyot_eq_sin_ratio
#print axioms Stoodfast.Fields.Optics.MultipleReflection.lyot_peak
