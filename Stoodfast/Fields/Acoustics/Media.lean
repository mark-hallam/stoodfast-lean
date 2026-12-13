/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · acoustics · sound in mixtures, bubbles and seawater

Wood's sound speed of a bubbly liquid, the sound speed of humid air, the Minnaert bubble
resonance with surface tension, and Thorp's empirical absorption of sound in seawater
(A. B. Wood, *A Textbook of Sound*, 1930, to check; M. Minnaert, *Phil. Mag.* 16, 235 (1933),
to check; W. H. Thorp, *J. Acoust. Soc. Am.* 42, 270 (1967), to check).

## Main results

No `sorry`, no new axioms.
* `wood_compressibility`: Wood's speed satisfies `1/(ρ_mix c²) = α/(ρ_g c_g²) +
  (1 − α)/(ρ_l c_l²)` (volume-weighted compressibilities add).
* `wood_zero`, `wood_one`: pure liquid gives `c_l`, pure gas gives `c_g`.
* `humidAir_dry`, `humidAir_vapour`: `x_w = 0` gives `√(γ_a R T/M_a)` and `x_w = 1` gives
  `√(γ_w R T/M_w)`.
* `minnaert_no_tension`: with no surface tension the resonance is `√(3κ p₀/ρ)/(2π R)`.
* `minnaert_tension_only`: with `p₀ = 0` it is `√((6κ − 2) σ/(ρ R³))/(2π)`.
* `thorp_div_sq_tendsto_atTop`, `thorp_div_sq_tendsto_zero`: `α(f)/f²` tends to the viscous
  coefficient as `f → ∞` and to the sum of all three coefficients as `f → 0`.

## Assumptions

The formulas are taken as definitions. Thorp's formula is an empirical fit; only its limits
are proved.

## Not proved

The mixture theory behind Wood's formula, the Rayleigh–Plesset origin of the Minnaert
frequency, or that Thorp's fit describes real seawater.
-/

noncomputable section

namespace Stoodfast.Fields.Acoustics.Media

open Real Filter Topology

/-! ## Wood's bubbly-liquid sound speed -/

/-- Wood's sound speed of a gas–liquid mixture with gas volume fraction `α`:
`c = 1/√((α ρ_g + (1 − α) ρ_l)(α/(ρ_g c_g²) + (1 − α)/(ρ_l c_l²)))`. -/
def wood (α ρg ρl cg cl : ℝ) : ℝ :=
  1 / √((α * ρg + (1 - α) * ρl) * (α / (ρg * cg ^ 2) + (1 - α) / (ρl * cl ^ 2)))

/-- **Compressibilities add.** For `0 ≤ α ≤ 1` and positive densities and speeds,
`1/(ρ_mix c²) = α/(ρ_g c_g²) + (1 − α)/(ρ_l c_l²)` with `ρ_mix = α ρ_g + (1 − α) ρ_l`. -/
theorem wood_compressibility {α ρg ρl cg cl : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (hρg : 0 < ρg)
    (hρl : 0 < ρl) (hcg : 0 < cg) (hcl : 0 < cl) :
    1 / ((α * ρg + (1 - α) * ρl) * wood α ρg ρl cg cl ^ 2) =
      α / (ρg * cg ^ 2) + (1 - α) / (ρl * cl ^ 2) := by
  have h1' : 0 ≤ 1 - α := by linarith
  have hρ : 0 < α * ρg + (1 - α) * ρl := by
    rcases h0.eq_or_lt with h | h
    · subst h; simpa using hρl
    · have := mul_pos h hρg
      have := mul_nonneg h1' hρl.le
      linarith
  have hκ : 0 < α / (ρg * cg ^ 2) + (1 - α) / (ρl * cl ^ 2) := by
    rcases h0.eq_or_lt with h | h
    · subst h
      have : 0 < 1 / (ρl * cl ^ 2) := by positivity
      simpa using this
    · have : 0 < α / (ρg * cg ^ 2) := by positivity
      have : 0 ≤ (1 - α) / (ρl * cl ^ 2) := by positivity
      linarith
  unfold wood
  rw [div_pow, one_pow, Real.sq_sqrt (mul_pos hρ hκ).le]
  field_simp

/-- Pure liquid (spec `limits[0]`): `α = 0` gives `c_l`. -/
theorem wood_zero {ρl cl : ℝ} (ρg cg : ℝ) (hρl : 0 < ρl) (hcl : 0 < cl) :
    wood 0 ρg ρl cg cl = cl := by
  unfold wood
  have : (0 * ρg + (1 - 0) * ρl) * (0 / (ρg * cg ^ 2) + (1 - 0) / (ρl * cl ^ 2)) =
      (1 / cl) ^ 2 := by
    field_simp
    ring
  rw [this, Real.sqrt_sq (by positivity)]
  field_simp

/-- Pure gas (spec `limits[2]`): `α = 1` gives `c_g`. -/
theorem wood_one {ρg cg : ℝ} (ρl cl : ℝ) (hρg : 0 < ρg) (hcg : 0 < cg) :
    wood 1 ρg ρl cg cl = cg := by
  unfold wood
  have : (1 * ρg + (1 - 1) * ρl) * (1 / (ρg * cg ^ 2) + (1 - 1) / (ρl * cl ^ 2)) =
      (1 / cg) ^ 2 := by
    field_simp
    ring
  rw [this, Real.sqrt_sq (by positivity)]
  field_simp

/-! ## Humid air -/

/-- Sound speed of an ideal-gas mixture of dry air and water vapour,
`c = √((1 + 1/((1 − x)/(γ_a − 1) + x/(γ_w − 1))) R T/((1 − x) M_a + x M_w))`. -/
def humidAir (x γa γw Ma Mw R T : ℝ) : ℝ :=
  √((1 + 1 / ((1 - x) / (γa - 1) + x / (γw - 1))) * R * T / ((1 - x) * Ma + x * Mw))

/-- Dry air (spec `limits[0]`): `x_w = 0` gives `√(γ_a R T/M_a)`. -/
theorem humidAir_dry {γa : ℝ} (γw Ma Mw R T : ℝ) (hγ : γa ≠ 1) :
    humidAir 0 γa γw Ma Mw R T = √(γa * R * T / Ma) := by
  have h : γa - 1 ≠ 0 := sub_ne_zero.2 hγ
  unfold humidAir
  congr 1
  have : 1 + 1 / ((1 - 0) / (γa - 1) + 0 / (γw - 1)) = γa := by
    field_simp
    ring
  rw [this]
  simp

/-- Pure water vapour (spec `limits[1]`): `x_w = 1` gives `√(γ_w R T/M_w)`. -/
theorem humidAir_vapour {γw : ℝ} (γa Ma Mw R T : ℝ) (hγ : γw ≠ 1) :
    humidAir 1 γa γw Ma Mw R T = √(γw * R * T / Mw) := by
  have h : γw - 1 ≠ 0 := sub_ne_zero.2 hγ
  unfold humidAir
  congr 1
  have : 1 + 1 / ((1 - 1) / (γa - 1) + 1 / (γw - 1)) = γw := by
    field_simp
    ring
  rw [this]
  simp

/-! ## Minnaert bubble resonance -/

/-- Bubble resonance frequency with surface tension,
`f = √((3κ (p₀ + 2σ/R) − 2σ/R)/(ρ R²))/(2π)`. -/
def minnaert (κ p0 σ ρ R : ℝ) : ℝ :=
  √((3 * κ * (p0 + 2 * σ / R) - 2 * σ / R) / (ρ * R ^ 2)) / (2 * π)

/-- Large bubble (spec `limits[0]`): with `σ = 0`, `f = √(3κ p₀/ρ)/(2π R)`. -/
theorem minnaert_no_tension {R : ℝ} (κ p0 ρ : ℝ) (hR : 0 < R) :
    minnaert κ p0 0 ρ R = √(3 * κ * p0 / ρ) / (2 * π * R) := by
  unfold minnaert
  have : (3 * κ * (p0 + 2 * 0 / R) - 2 * 0 / R) / (ρ * R ^ 2) = 3 * κ * p0 / ρ / R ^ 2 := by
    simp only [mul_zero, zero_div, add_zero, sub_zero]
    rw [div_div]
  rw [this, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hR.le]
  field_simp

/-- Very small bubble (spec `limits[1]`): with `p₀ = 0`,
`f = √((6κ − 2) σ/(ρ R³))/(2π)`. -/
theorem minnaert_tension_only {R : ℝ} (κ σ ρ : ℝ) (hR : R ≠ 0) :
    minnaert κ 0 σ ρ R = √((6 * κ - 2) * σ / (ρ * R ^ 3)) / (2 * π) := by
  unfold minnaert
  congr 2
  rcases eq_or_ne ρ 0 with h | h
  · subst h; simp
  · field_simp
    ring

/-! ## Thorp absorption in seawater -/

/-- Thorp's absorption coefficient in dB/km, frequency `f` in kHz:
`α = (0.1 f²/(1 + f²) + 40 f²/(4100 + f²) + 2.75·10⁻⁴ f²)/0.9144`. -/
def thorp (f : ℝ) : ℝ :=
  (0.1 * f ^ 2 / (1 + f ^ 2) + 40 * f ^ 2 / (4100 + f ^ 2) + 2.75e-4 * f ^ 2) / 0.9144

/-- For `f ≠ 0`, `α/f² = (0.1/(1 + f²) + 40/(4100 + f²) + 2.75·10⁻⁴)/0.9144`. -/
lemma thorp_div_sq {f : ℝ} (hf : f ≠ 0) :
    thorp f / f ^ 2 = (0.1 / (1 + f ^ 2) + 40 / (4100 + f ^ 2) + 2.75e-4) / 0.9144 := by
  have h1 : 1 + f ^ 2 ≠ 0 := by positivity
  have h2 : 4100 + f ^ 2 ≠ 0 := by positivity
  unfold thorp
  field_simp

/-- High frequency (spec `limits[0]`): `α/f² → 2.75·10⁻⁴/0.9144`. -/
theorem thorp_div_sq_tendsto_atTop :
    Tendsto (fun f => thorp f / f ^ 2) atTop (𝓝 (2.75e-4 / 0.9144)) := by
  have hsq : Tendsto (fun f : ℝ => f ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have h1 : Tendsto (fun f : ℝ => 0.1 / (1 + f ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ hsq)
  have h2 : Tendsto (fun f : ℝ => 40 / (4100 + f ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ hsq)
  have h := (((h1.add h2).add_const 2.75e-4).div_const 0.9144)
  rw [add_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with f hf
  exact (thorp_div_sq hf.ne').symm

/-- Low frequency (spec `limits[1]`): `α/f² → (0.1 + 40/4100 + 2.75·10⁻⁴)/0.9144` as
`f → 0`. -/
theorem thorp_div_sq_tendsto_zero :
    Tendsto (fun f => thorp f / f ^ 2) (𝓝[≠] 0)
      (𝓝 ((0.1 + 40 / 4100 + 2.75e-4) / 0.9144)) := by
  have hcont : Continuous fun f : ℝ =>
      (0.1 / (1 + f ^ 2) + 40 / (4100 + f ^ 2) + 2.75e-4) / 0.9144 := by
    have c1 : Continuous fun f : ℝ => (0.1 : ℝ) / (1 + f ^ 2) :=
      Continuous.div continuous_const (by fun_prop : Continuous fun f : ℝ => 1 + f ^ 2)
        (fun f => (by positivity : (0 : ℝ) < 1 + f ^ 2).ne')
    have c2 : Continuous fun f : ℝ => (40 : ℝ) / (4100 + f ^ 2) :=
      Continuous.div continuous_const (by fun_prop : Continuous fun f : ℝ => 4100 + f ^ 2)
        (fun f => (by positivity : (0 : ℝ) < 4100 + f ^ 2).ne')
    exact ((c1.add c2).add continuous_const).div_const _
  have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with f hf
  exact (thorp_div_sq hf).symm

end Stoodfast.Fields.Acoustics.Media

end

#print axioms Stoodfast.Fields.Acoustics.Media.wood_compressibility
#print axioms Stoodfast.Fields.Acoustics.Media.wood_zero
#print axioms Stoodfast.Fields.Acoustics.Media.humidAir_dry
#print axioms Stoodfast.Fields.Acoustics.Media.minnaert_no_tension
#print axioms Stoodfast.Fields.Acoustics.Media.thorp_div_sq_tendsto_atTop
#print axioms Stoodfast.Fields.Acoustics.Media.thorp_div_sq_tendsto_zero
