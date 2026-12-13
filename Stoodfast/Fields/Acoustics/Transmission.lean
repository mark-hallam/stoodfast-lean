/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · acoustics · transmission, barriers, horns and radiators

Closed-form transmission and radiation formulas of linear acoustics with their limits
(L. E. Kinsler, A. R. Frey, A. B. Coppens and J. V. Sanders, *Fundamentals of Acoustics*,
4th ed., chapters 6, 7 and 13, to check; Z. Maekawa, *Appl. Acoust.* 1, 157 (1968), to check).

## Main results

No `sorry`, no new axioms.
* `massLaw_sub_tendsto`: the normal-incidence mass law minus `20 log₁₀(π f m/(ρ c))` tends to
  `0` as `f → ∞` (the 6 dB per octave law).
* `maekawa_sub_tendsto`: `10 log₁₀(3 + 20N) − 10 log₁₀(20N) → 0` as `N → ∞`.
* `layerTransmission_zero`, `layerTransmission_quarter`, `layerTransmission_matched`,
  `layerTransmission_le_one`: thin layer, quarter-wave layer, perfect quarter-wave matching
  when `Z₂² = Z₁ Z₃`, and `T ≤ 1` for positive impedances.
* `tubeAbsorption_eq`: the two-microphone absorption coefficient equals
  `−4 H_i sin(ks)/((cos(ks) − H_r)² + (sin(ks) − H_i)²)` exactly; `tubeAbsorption_anechoic`
  and `tubeAbsorption_real` are the anechoic (`α = 1`) and real-`H` (`α = 0`) cases.
* `hornResistance_tendsto`, `hornResistance_cutoff`: the exponential-horn throat resistance
  tends to `ρ c` at high frequency and vanishes at cutoff.
* `sphereResistance_tendsto_atTop`, `sphereResistance_ratio_tendsto_zero`: large- and
  small-sphere limits of the pulsating-sphere radiation resistance.

## Assumptions

Each formula is taken as a definition (plane waves at normal incidence, lossless fluids,
infinite exponential horn, Maekawa's chart fit).

## Not proved

The derivations of the formulas from the wave equation; the spec's first-order (asymptotic)
limits that are not listed above.
-/

noncomputable section

namespace Stoodfast.Fields.Acoustics.Transmission

open Real Filter Topology

/-! ## A logarithm lemma -/

/-- `ln(a + x) − ln x → 0` as `x → ∞`. -/
lemma log_add_sub_log_tendsto (a : ℝ) :
    Tendsto (fun x : ℝ => log (a + x) - log x) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ => 1 + a / x) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := a)).div_atTop tendsto_id
    simpa using this.const_add 1
  have h1 := h0.log one_ne_zero
  rw [log_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (|a| + 1)] with x hx
  have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hx
  have hax : 0 < a + x := by
    have := neg_abs_le a
    linarith
  rw [← Real.log_div hax.ne' hx0.ne']
  congr 1
  field_simp
  ring

/-! ## Normal-incidence mass law -/

/-- Normal-incidence mass law `TL = 10 log₁₀(1 + (π f m/(ρ c))²)`. -/
def massLaw (f m ρ c : ℝ) : ℝ := 10 * log (1 + (π * f * m / (ρ * c)) ^ 2) / log 10

/-- **Mass-controlled limit** (spec `limits[0]`): `TL − 20 log₁₀(π f m/(ρ c)) → 0` as
`f → ∞`. -/
theorem massLaw_sub_tendsto {m ρ c : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (hc : 0 < c) :
    Tendsto (fun f => massLaw f m ρ c - 20 * log (π * f * m / (ρ * c)) / log 10) atTop
      (𝓝 0) := by
  have hx : Tendsto (fun f : ℝ => (π * f * m / (ρ * c)) ^ 2) atTop atTop := by
    have h1 : Tendsto (fun f : ℝ => π * m / (ρ * c) * f) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    refine ((tendsto_pow_atTop two_ne_zero).comp h1).congr fun f => ?_
    simp only [Function.comp_apply]
    ring
  have h := (((log_add_sub_log_tendsto 1).comp hx).const_mul 10).div_const (log 10)
  rw [mul_zero, zero_div] at h
  refine h.congr fun f => ?_
  simp only [Function.comp_apply, massLaw, Real.log_pow]
  push_cast
  ring

/-! ## Maekawa barrier -/

/-- Maekawa's thin-barrier insertion loss `IL = 10 log₁₀(3 + 20N)`. -/
def maekawa (N : ℝ) : ℝ := 10 * log (3 + 20 * N) / log 10

/-- **Deep shadow** (spec `limits[0]`): `IL − 10 log₁₀(20N) → 0` as `N → ∞`. -/
theorem maekawa_sub_tendsto :
    Tendsto (fun N => maekawa N - 10 * log (20 * N) / log 10) atTop (𝓝 0) := by
  have hx : Tendsto (fun N : ℝ => 20 * N) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have h := (((log_add_sub_log_tendsto 3).comp hx).const_mul 10).div_const (log 10)
  rw [mul_zero, zero_div] at h
  refine h.congr fun N => ?_
  simp only [Function.comp_apply, maekawa]
  ring

/-! ## Fluid layer between two fluids -/

/-- Power transmission through a layer at normal incidence,
`T = 4 Z₁ Z₃/((Z₁ + Z₃)² cos²(kd) + (Z₂ + Z₁ Z₃/Z₂)² sin²(kd))`. -/
def layerTransmission (Z1 Z2 Z3 kd : ℝ) : ℝ :=
  4 * Z1 * Z3 / ((Z1 + Z3) ^ 2 * cos kd ^ 2 + (Z2 + Z1 * Z3 / Z2) ^ 2 * sin kd ^ 2)

/-- Thin layer (spec `limits[0]`): at `kd = 0` the layer disappears. -/
theorem layerTransmission_zero (Z1 Z2 Z3 : ℝ) :
    layerTransmission Z1 Z2 Z3 0 = 4 * Z1 * Z3 / (Z1 + Z3) ^ 2 := by
  simp [layerTransmission]

/-- Quarter-wave layer (spec `limits[1]`): at `kd = π/2`,
`T = 4 Z₁ Z₃ Z₂²/(Z₂² + Z₁ Z₃)²`. -/
theorem layerTransmission_quarter {Z2 : ℝ} (Z1 Z3 : ℝ) (h2 : Z2 ≠ 0) :
    layerTransmission Z1 Z2 Z3 (π / 2) = 4 * Z1 * Z3 * Z2 ^ 2 / (Z2 ^ 2 + Z1 * Z3) ^ 2 := by
  simp only [layerTransmission, cos_pi_div_two, sin_pi_div_two]
  rcases eq_or_ne (Z2 ^ 2 + Z1 * Z3) 0 with h | h
  · have : Z2 + Z1 * Z3 / Z2 = 0 := by
      field_simp
      linear_combination h
    rw [this, h]
    simp
  · have h' : Z2 + Z1 * Z3 / Z2 ≠ 0 := by
      intro h0
      apply h
      field_simp at h0
      linear_combination h0
    field_simp
    ring

/-- **Quarter-wave matching.** If `Z₂² = Z₁ Z₃` (positive impedances) a quarter-wave layer
transmits all the power. -/
theorem layerTransmission_matched {Z1 Z2 Z3 : ℝ} (h1 : 0 < Z1) (h2 : 0 < Z2) (h3 : 0 < Z3)
    (h : Z2 ^ 2 = Z1 * Z3) : layerTransmission Z1 Z2 Z3 (π / 2) = 1 := by
  rw [layerTransmission_quarter Z1 Z3 h2.ne', div_eq_one_iff_eq (by positivity)]
  linear_combination (-(Z2 ^ 2 - Z1 * Z3)) * h

/-- **Energy bound.** For positive impedances the transmitted fraction is at most `1`. -/
theorem layerTransmission_le_one {Z1 Z2 Z3 : ℝ} (h1 : 0 < Z1) (h2 : 0 < Z2) (h3 : 0 < Z3)
    (kd : ℝ) : layerTransmission Z1 Z2 Z3 kd ≤ 1 := by
  unfold layerTransmission
  have hw : Z2 * (Z1 * Z3 / Z2) = Z1 * Z3 := by field_simp
  have hD : (Z1 + Z3) ^ 2 * cos kd ^ 2 + (Z2 + Z1 * Z3 / Z2) ^ 2 * sin kd ^ 2 =
      4 * Z1 * Z3 + (Z1 - Z3) ^ 2 * cos kd ^ 2 + (Z2 - Z1 * Z3 / Z2) ^ 2 * sin kd ^ 2 := by
    linear_combination 4 * Z1 * Z3 * sin_sq_add_cos_sq kd + 4 * sin kd ^ 2 * hw
  rw [hD]
  have hpos : 0 < 4 * Z1 * Z3 := by positivity
  rw [div_le_one (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (Z1 - Z3)) (sq_nonneg (cos kd)),
    mul_nonneg (sq_nonneg (Z2 - Z1 * Z3 / Z2)) (sq_nonneg (sin kd))]

/-! ## Two-microphone impedance tube -/

/-- Two-microphone absorption coefficient `α = 1 − |R|²` with
`|R|² = ((H_r − cos ks)² + (H_i + sin ks)²)/((cos ks − H_r)² + (sin ks − H_i)²)`. -/
def tubeAbsorption (k s Hr Hi : ℝ) : ℝ :=
  1 - ((Hr - cos (k * s)) ^ 2 + (Hi + sin (k * s)) ^ 2) /
    ((cos (k * s) - Hr) ^ 2 + (sin (k * s) - Hi) ^ 2)

/-- **Exact closed form.** Whenever `H ≠ exp(i k s)`,
`α = −4 H_i sin(ks)/((cos ks − H_r)² + (sin ks − H_i)²)`. -/
theorem tubeAbsorption_eq {k s Hr Hi : ℝ}
    (h : (cos (k * s) - Hr) ^ 2 + (sin (k * s) - Hi) ^ 2 ≠ 0) :
    tubeAbsorption k s Hr Hi =
      -4 * Hi * sin (k * s) / ((cos (k * s) - Hr) ^ 2 + (sin (k * s) - Hi) ^ 2) := by
  unfold tubeAbsorption
  field_simp
  ring

/-- Anechoic termination (spec `limits[1]`): `H = exp(−i k s)` gives `α = 1`. -/
theorem tubeAbsorption_anechoic (k s : ℝ) :
    tubeAbsorption k s (cos (k * s)) (-sin (k * s)) = 1 := by
  simp [tubeAbsorption]

/-- A real transfer function (`H_i = 0`, rigid termination) gives `α = 0`. -/
theorem tubeAbsorption_real {k s Hr : ℝ}
    (h : (cos (k * s) - Hr) ^ 2 + sin (k * s) ^ 2 ≠ 0) : tubeAbsorption k s Hr 0 = 0 := by
  rw [tubeAbsorption_eq (by simpa using h)]
  simp

/-! ## Exponential horn -/

/-- Throat resistance per unit area of an infinite exponential horn,
`R = ρ c √(1 − (m c/(4π f))²)`. -/
def hornResistance (ρ c m f : ℝ) : ℝ := ρ * c * √(1 - (m * c / (4 * π * f)) ^ 2)

/-- High frequency (spec `limits[0]`): `R → ρ c` as `f → ∞`. -/
theorem hornResistance_tendsto (ρ c m : ℝ) :
    Tendsto (fun f => hornResistance ρ c m f) atTop (𝓝 (ρ * c)) := by
  have h0 : Tendsto (fun f : ℝ => m * c / (4 * π * f)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by positivity))
  have h1 := (((h0.pow 2).const_sub 1).sqrt).const_mul (ρ * c)
  simpa [hornResistance] using h1

/-- At the cutoff frequency `f = m c/(4π)` the throat resistance vanishes. -/
theorem hornResistance_cutoff {c m : ℝ} (ρ : ℝ) (hc : 0 < c) (hm : 0 < m) :
    hornResistance ρ c m (m * c / (4 * π)) = 0 := by
  unfold hornResistance
  have : m * c / (4 * π * (m * c / (4 * π))) = 1 := by field_simp
  rw [this]
  simp

/-! ## Pulsating sphere -/

/-- Radiation resistance of a pulsating sphere,
`R = ρ c 4π a² (ka)²/(1 + (ka)²)` with `ka = 2π f a/c`. -/
def sphereResistance (ρ c a f : ℝ) : ℝ :=
  ρ * c * 4 * π * a ^ 2 * (2 * π * f * a / c) ^ 2 / (1 + (2 * π * f * a / c) ^ 2)

/-- Large sphere (spec `limits[1]`): `R → ρ c 4π a²` as `f → ∞`. -/
theorem sphereResistance_tendsto_atTop {c a : ℝ} (ρ : ℝ) (hc : 0 < c) (ha : 0 < a) :
    Tendsto (fun f => sphereResistance ρ c a f) atTop (𝓝 (ρ * c * 4 * π * a ^ 2)) := by
  have hx : Tendsto (fun f : ℝ => 1 + (2 * π * f * a / c) ^ 2) atTop atTop := by
    have h1 : Tendsto (fun f : ℝ => 2 * π * a / c * f) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    refine tendsto_atTop_add_const_left _ _
      (((tendsto_pow_atTop two_ne_zero).comp h1).congr fun f => ?_)
    simp only [Function.comp_apply]
    ring
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hx).const_sub 1
  have h2 := h.const_mul (ρ * c * 4 * π * a ^ 2)
  rw [sub_zero, mul_one] at h2
  refine h2.congr fun f => ?_
  unfold sphereResistance
  have : 1 + (2 * π * f * a / c) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Small sphere (spec `limits[0]`): the ratio of `R` to `ρ c k² a² · 4π a²` tends to `1` as
`f → 0`. -/
theorem sphereResistance_ratio_tendsto_zero {ρ c a : ℝ} (hρ : ρ ≠ 0) (hc : c ≠ 0)
    (ha : a ≠ 0) :
    Tendsto (fun f => sphereResistance ρ c a f /
      (ρ * c * (2 * π * f / c) ^ 2 * a ^ 2 * (4 * π * a ^ 2))) (𝓝[≠] 0) (𝓝 1) := by
  have hcont : Continuous fun f : ℝ => 1 / (1 + (2 * π * f * a / c) ^ 2) :=
    Continuous.div continuous_const
      (by fun_prop : Continuous fun f : ℝ => 1 + (2 * π * f * a / c) ^ 2)
      (fun f => (by positivity : (0 : ℝ) < 1 + (2 * π * f * a / c) ^ 2).ne')
  have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  simp only [mul_zero, zero_mul, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with f hf
  have hf' : f ≠ 0 := hf
  have : 1 + (2 * π * f * a / c) ^ 2 ≠ 0 := by positivity
  unfold sphereResistance
  field_simp

end Stoodfast.Fields.Acoustics.Transmission

end

#print axioms Stoodfast.Fields.Acoustics.Transmission.massLaw_sub_tendsto
#print axioms Stoodfast.Fields.Acoustics.Transmission.maekawa_sub_tendsto
#print axioms Stoodfast.Fields.Acoustics.Transmission.layerTransmission_le_one
#print axioms Stoodfast.Fields.Acoustics.Transmission.layerTransmission_matched
#print axioms Stoodfast.Fields.Acoustics.Transmission.tubeAbsorption_eq
#print axioms Stoodfast.Fields.Acoustics.Transmission.hornResistance_tendsto
#print axioms Stoodfast.Fields.Acoustics.Transmission.sphereResistance_tendsto_atTop
#print axioms Stoodfast.Fields.Acoustics.Transmission.sphereResistance_ratio_tendsto_zero
