/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Constants

/-!
# Air pressure with height when temperature falls linearly (barometric formula, lapse rate)

**What the formula says.** In an atmosphere of ideal gas (molar mass `M`) in hydrostatic
balance under constant gravity `g`, whose temperature falls linearly with height,
`T(h) = T0 − L h` (lapse rate `L > 0`), the pressure at height `h` is

  `p(h) = p0 · (1 − L h / T0) ^ (g M / (R L))`,

where `p0` is the pressure at `h = 0` and `R` is the molar gas constant.

## The model

Definitions, not axioms:
* hydrostatic balance `dp/dh = −ρ g`;
* ideal-gas density `ρ = p M / (R T)`;
* linear temperature profile `T(h) = T0 − L h`.

## References

*U.S. Standard Atmosphere, 1976* (NOAA-S/T 76-1562), Part 1, §1.3 (hydrostatic equation,
equation of state, pressure in a layer of constant lapse rate; equation numbers to be traced);
J. M. Wallace and P. V. Hobbs, *Atmospheric Science: An Introductory Survey*, 2nd ed.
(Academic Press, 2006), §3.2 (the hydrostatic equation) and §3.1 (gas laws).

## Main results

* `pressure_solves_hydrostatic` (main existence theorem): for `h < T0/L` the formula
  satisfies `dp/dh = −ρ g` with `ρ = p M /(R T(h))`, i.e. `dp/dh = −p M g /(R (T0 − L h))`,
  and `p(0) = p0`.
* `pressure_unique` (main uniqueness theorem): any pressure profile obeying hydrostatic
  balance with the ideal-gas density on `[0, H]` (with `H < T0/L`) and `p(0) = p0` equals
  the formula there. Proof: `p(h) · (1 − L h/T0)^(−gM/(RL))` has zero derivative.
* `pressure_tendsto_isothermal`: as `L → 0⁺` the formula tends to the isothermal law
  `p0 · exp(−g M h /(R T0))`.
* `standardAtmosphere_solves`: the existence theorem with the exact SI values of `g_n`
  and `R`.
* `exponent_dimensionless` (`g M/(R L)` is a pure number) and `lapse_term_dimensionless`
  (`L h / T0` is a pure number): units.
* `dim_density`, `dim_hydrostatic`: the ideal-gas density is a mass density and the
  hydrostatic equation is dimensionally consistent.

## Assumptions

Real numbers; `g, M, R, T0, L > 0` (and `p0` arbitrary). Constant gravity,
geopotential height, dry ideal gas of fixed `M`, linear `T`: these are the definitions of the
model, not axioms. The formula is only meaningful below `h = T0/L`, where `T` would reach 0.

## Not proved

The isothermal case as a separate ODE theorem (only obtained as a limit); the
small-height linear limit; the 1976 Standard Atmosphere numerical table values; the layers
above 11 km (other lapse rates).
-/

noncomputable section

namespace Stoodfast.Feasibility.EarthScience

open Real Set Filter Topology

/-! ## Definitions -/

/-- Linear temperature profile `T(h) = T0 − L h`, lapse rate `L = −dT/dh`
(*U.S. Standard Atmosphere, 1976*, NOAA-S/T 76-1562, Part 1, Table 4, layer 0–11 km;
Wallace & Hobbs, *Atmospheric Science*, 2nd ed., 2006, §3.2). -/
def temperature (T0 L h : ℝ) : ℝ := T0 - L * h

/-- Ideal-gas density `ρ = p M / (R T)` (*U.S. Standard Atmosphere, 1976*, Part 1, §1.3;
Wallace & Hobbs, 2006, §3.1, ideal gas equation). -/
def idealGasDensity (p M R T : ℝ) : ℝ := p * M / (R * T)

/-- Hydrostatic balance `dp/dh = −ρ g` at every height in `S`
(*U.S. Standard Atmosphere, 1976*, Part 1, §1.3; Wallace & Hobbs, 2006, §3.2). -/
def Hydrostatic (p ρ : ℝ → ℝ) (g : ℝ) (S : Set ℝ) : Prop :=
  ∀ h ∈ S, HasDerivAt p (-(ρ h) * g) h

/-- The density field of an ideal gas with pressure profile `p` in the linear-lapse
atmosphere. -/
def densityProfile (p : ℝ → ℝ) (M R T0 L : ℝ) (h : ℝ) : ℝ :=
  idealGasDensity (p h) M R (temperature T0 L h)

/-- The barometric formula for a layer of constant lapse rate:
`p(h) = p0 (1 − L h / T0)^(g M /(R L))` (*U.S. Standard Atmosphere, 1976*, Part 1, §1.3;
Wallace & Hobbs, 2006, §3.2). -/
def pressure (p0 T0 L g M R : ℝ) (h : ℝ) : ℝ := p0 * (1 - L * h / T0) ^ (g * M / (R * L))

/-! ## Existence: the formula satisfies the model -/

/-- The derivative of the barometric formula, for `h < T0/L`:
`dp/dh = −p M g /(R (T0 − L h))`. -/
theorem pressure_hasDerivAt {p0 T0 L g M R h : ℝ} (hT0 : 0 < T0) (hL : 0 < L) (hR : 0 < R)
    (hh : h < T0 / L) :
    HasDerivAt (pressure p0 T0 L g M R)
      (-(pressure p0 T0 L g M R h * M * g / (R * (T0 - L * h)))) h := by
  have hx : 0 < 1 - L * h / T0 := by
    rw [lt_div_iff₀ hL] at hh
    rw [sub_pos, div_lt_one hT0]; linarith
  have hTh : 0 < T0 - L * h := by
    rw [lt_div_iff₀ hL] at hh; linarith
  set n := g * M / (R * L)
  have hlin : HasDerivAt (fun s => 1 - L * s / T0) (-(L / T0)) h := by
    have := (((hasDerivAt_id' h).const_mul L).div_const T0).const_sub 1
    convert this using 1; ring
  have := (hlin.rpow_const (p := n) (Or.inl hx.ne')).const_mul p0
  change HasDerivAt (fun y => p0 * (1 - L * y / T0) ^ n) _ h
  convert this using 1
  unfold pressure
  rw [rpow_sub_one hx.ne']
  simp only [n]
  have hx' : 1 - L * h / T0 = (T0 - L * h) / T0 := by field_simp
  rw [hx']
  field_simp

/-- **Main theorem (existence).** Let `g, M, R, T0, L > 0`. Below the height `T0/L` where the
temperature would reach zero, the barometric formula obeys hydrostatic balance with the
ideal-gas density of the linear-lapse atmosphere, and equals `p0` at `h = 0`. -/
theorem pressure_solves_hydrostatic (p0 : ℝ) {T0 L g M R : ℝ} (hT0 : 0 < T0) (hL : 0 < L)
    (hR : 0 < R) :
    Hydrostatic (pressure p0 T0 L g M R) (densityProfile (pressure p0 T0 L g M R) M R T0 L) g
        (Iio (T0 / L)) ∧
      pressure p0 T0 L g M R 0 = p0 := by
  refine ⟨fun h hh => ?_, by simp [pressure]⟩
  convert pressure_hasDerivAt (p0 := p0) (g := g) (M := M) hT0 hL hR hh using 1
  simp only [densityProfile, idealGasDensity, temperature]
  ring

/-! ## Uniqueness -/

/-- **Main theorem (uniqueness).** Let `g, M, R, T0, L > 0` and `0 ≤ H < T0/L`. Any pressure
profile `q` in hydrostatic balance with ideal-gas density on `[0, H]` and with `q(0) = p0`
equals the barometric formula on `[0, H]`. -/
theorem pressure_unique {p0 T0 L g M R H : ℝ} (hT0 : 0 < T0) (hL : 0 < L) (hR : 0 < R)
    (hH : H < T0 / L) {q : ℝ → ℝ} (hq : Hydrostatic q (densityProfile q M R T0 L) g (Icc 0 H))
    (hq0 : q 0 = p0) : ∀ h ∈ Icc 0 H, q h = pressure p0 T0 L g M R h := by
  set n := g * M / (R * L)
  have hxpos : ∀ h, h < T0 / L → 0 < 1 - L * h / T0 := by
    intro h hh
    rw [lt_div_iff₀ hL] at hh
    rw [sub_pos, div_lt_one hT0]; linarith
  -- `f(h) = q(h) · (1 − L h/T0)^(−n)` has zero derivative on `[0, H]`.
  have hf : ∀ h ∈ Icc 0 H, HasDerivAt (fun s => q s * (1 - L * s / T0) ^ (-n)) 0 h := by
    intro h hh
    have hlt : h < T0 / L := hh.2.trans_lt hH
    have hx := hxpos h hlt
    have hlin : HasDerivAt (fun s => 1 - L * s / T0) (-(L / T0)) h := by
      have := (((hasDerivAt_id' h).const_mul L).div_const T0).const_sub 1
      convert this using 1; ring
    have := (hq h hh).mul (hlin.rpow_const (p := -n) (Or.inl hx.ne'))
    convert this using 1
    simp only [densityProfile, idealGasDensity, temperature, n]
    rw [rpow_sub_one hx.ne']
    have hTh : T0 - L * h ≠ 0 := by
      have : T0 - L * h = T0 * (1 - L * h / T0) := by field_simp
      rw [this]; exact mul_ne_zero hT0.ne' hx.ne'
    have hx' : 1 - L * h / T0 = (T0 - L * h) / T0 := by field_simp
    rw [hx']
    field_simp
    ring
  have hconst := constant_of_has_deriv_right_zero
    (fun r hr => (hf r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hf r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
  intro h hh
  have hlt : h < T0 / L := hh.2.trans_lt hH
  have hx := hxpos h hlt
  have e := hconst h hh
  simp only [mul_zero, zero_div, sub_zero, one_rpow, mul_one, hq0] at e
  unfold pressure
  rw [← e, rpow_neg hx.le, mul_assoc, inv_mul_cancel₀ (rpow_pos_of_pos hx n).ne', mul_one]

/-! ## The isothermal limit `L → 0⁺` -/

/-- **Isothermal limit.** As the lapse rate `L → 0⁺` (with `g, M, R, T0 > 0` and `h` fixed) the
barometric formula tends to the isothermal law `p0 · exp(−g M h /(R T0))`
(Wallace & Hobbs, 2006, §3.2, scale height). -/
theorem pressure_tendsto_isothermal (p0 h : ℝ) {T0 g M R : ℝ} (hT0 : 0 < T0) (hg : 0 < g)
    (hM : 0 < M) (hR : 0 < R) :
    Tendsto (fun L => pressure p0 T0 L g M R h) (𝓝[>] 0)
      (𝓝 (p0 * exp (-(g * M * h / (R * T0))))) := by
  set t := -(g * M * h / (R * T0))
  -- the exponent `y = gM/(RL)` tends to `+∞` as `L → 0⁺`
  have hy : Tendsto (fun L : ℝ => g * M / R * L⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
  have hlim := (Real.tendsto_one_add_div_rpow_exp t).comp hy
  apply Tendsto.const_mul p0
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with L (hL : 0 < L)
  simp only [Function.comp, t]
  congr 1
  · field_simp
    ring
  · field_simp

/-! ## With the exact SI constants -/

/-- The existence theorem with standard gravity `g_n = 9.806 65 m s⁻²` and the exact molar gas
constant `R = N_A k`. -/
theorem standardAtmosphere_solves (p0 M : ℝ) {T0 L : ℝ} (hT0 : 0 < T0) (hL : 0 < L) :
    Hydrostatic (pressure p0 T0 L SI.g_n.val M SI.R.val)
        (densityProfile (pressure p0 T0 L SI.g_n.val M SI.R.val) M SI.R.val T0 L) SI.g_n.val
        (Iio (T0 / L)) ∧
      pressure p0 T0 L SI.g_n.val M SI.R.val 0 = p0 :=
  pressure_solves_hydrostatic p0 hT0 hL (by rw [SI.R_val]; norm_num)

/-! ## Units -/

open Stoodfast.Dim

/-- Dimension of molar mass, kg mol⁻¹. -/ abbrev molarMass : Dim := M * N⁻¹
/-- Dimension of the lapse rate `L = −dT/dh`, K m⁻¹. -/ abbrev lapseRate : Dim := Θ / L

/-- The exponent `g M /(R L)` is a pure number. -/
theorem exponent_dimensionless :
    Dimensionless (acceleration * molarMass / (molarEntropy * lapseRate)) := by
  unfold Dimensionless; dim_eq

/-- `L h / T0` is a pure number (so `1 − L h/T0` makes sense). -/
theorem lapse_term_dimensionless : Dimensionless (lapseRate * L / Θ) := by
  unfold Dimensionless; dim_eq

/-- The ideal-gas density `p M /(R T)` has dimension of mass density, kg m⁻³. -/
theorem dim_density : Dim.pressure * molarMass / (molarEntropy * Θ) = M * L ^ (-3 : ℤ) := by
  dim_eq

/-- Hydrostatic balance is dimensionally consistent: `dp/dh` and `ρ g` are both pressure per
length. -/
theorem dim_hydrostatic : Dim.pressure / L = M * L ^ (-3 : ℤ) * acceleration := by dim_eq

end Stoodfast.Feasibility.EarthScience

end

#print axioms Stoodfast.Feasibility.EarthScience.pressure_solves_hydrostatic
#print axioms Stoodfast.Feasibility.EarthScience.pressure_unique
#print axioms Stoodfast.Feasibility.EarthScience.pressure_tendsto_isothermal
#print axioms Stoodfast.Feasibility.EarthScience.standardAtmosphere_solves
#print axioms Stoodfast.Feasibility.EarthScience.exponent_dimensionless
