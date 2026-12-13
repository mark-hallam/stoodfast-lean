/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · thermodynamics · free expansion and throttling of a van der Waals gas

The van der Waals equation of state `p = n R T/(V − n b) − a n²/V²` (molar form
`p = R T/(V − b) − a/V²`), with the general thermodynamic identities
`(∂U/∂V)_T = T (∂p/∂T)_V − p`, `(∂V/∂T)_p = −(∂p/∂T)_V/(∂p/∂V)_T`,
`C_p = C_V − T (∂p/∂T)_V²/(∂p/∂V)_T` and `μ_JT = (T (∂V/∂T)_p − V)/C_p`
(H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed., Wiley 1985,
chapters 6 and 7 — to check).

## Main results

* `vdw_internal_pressure`: for the van der Waals gas `T (∂p/∂T)_V − p = a n²/V²`.
* `hasDerivAt_vdwEnergy`: `U(T, V) = C_v T − a n²/V` has `(∂U/∂V)_T = a n²/V²`.
* `joule_expansion_cooling`: at constant `U`, `T₂ − T₁ = −(a n²/C_v)(1/V₁ − 1/V₂)`
  (spec `joule-expansion-van-der-waals-cooling`).
* `tendsto_joule_expansion_unbounded`: the spec's limit `V₂ → ∞`, `−a n²/(C_v V₁)`.
* `hasDerivAt_vdwPressure_T`, `hasDerivAt_vdwPressure_V`: the two partial derivatives of the
  molar equation of state.
* `joule_thomson_vdw`: `μ_JT` built from those derivatives equals the spec's closed form
  (spec `joule-thomson-coefficient-van-der-waals`).
* `inversion_temperature`: on the inversion curve `R T b V² = 2 a (V − b)²`, upper branch
  `V ≥ 3 b`, `T = (2a/(R b)) ((2 + √(1 − 3 p b²/a))/3)²`
  (spec `joule-thomson-inversion-temperature`).
* `inversion_low_pressure`, `inversion_tip`: the spec's two limits, exactly: `2a/(R b)` at
  `p = 0` and `8a/(9 R b)` at `p = a/(3 b²)`.

## Assumptions

The van der Waals equation of state; a heat capacity `C_v` independent of temperature for
the free expansion; the thermodynamic identities quoted above, which enter as the definitions
of the quantities computed.

## Not proved

The thermodynamic identities themselves (they need a formal theory of state functions); that
any real gas obeys the van der Waals equation.
-/

noncomputable section

namespace Stoodfast.Fields.Thermodynamics.VanDerWaalsExpansion

open Real Filter Topology

/-! ## Free (Joule) expansion -/

/-- The van der Waals pressure of `n` moles, `p = n R T/(V − n b) − a n²/V²`. -/
def vdwPressureN (a b n R T V : ℝ) : ℝ := n * R * T / (V - n * b) - a * n ^ 2 / V ^ 2

/-- **Internal pressure of the van der Waals gas.** `(∂p/∂T)_V = n R/(V − n b)`, and
`T (∂p/∂T)_V − p = a n²/V²`: the right side of `(∂U/∂V)_T = T (∂p/∂T)_V − p`. -/
theorem vdw_internal_pressure (a b n R T V : ℝ) :
    HasDerivAt (fun τ => vdwPressureN a b n R τ V) (n * R / (V - n * b)) T ∧
      T * (n * R / (V - n * b)) - vdwPressureN a b n R T V = a * n ^ 2 / V ^ 2 := by
  refine ⟨?_, ?_⟩
  · have h := (((hasDerivAt_id' T).const_mul (n * R)).div_const (V - n * b)).sub_const
      (a * n ^ 2 / V ^ 2)
    simpa [vdwPressureN] using h
  · unfold vdwPressureN
    ring

/-- The internal energy of a van der Waals gas with constant heat capacity,
`U = C_v T − a n²/V`. -/
def vdwEnergy (a n Cv T V : ℝ) : ℝ := Cv * T - a * n ^ 2 / V

/-- `U = C_v T − a n²/V` has `(∂U/∂V)_T = a n²/V²`, the internal pressure of
`vdw_internal_pressure`, and `(∂U/∂T)_V = C_v`. -/
theorem hasDerivAt_vdwEnergy (a n Cv T : ℝ) {V : ℝ} (hV : V ≠ 0) :
    HasDerivAt (fun v => vdwEnergy a n Cv T v) (a * n ^ 2 / V ^ 2) V ∧
      HasDerivAt (fun τ => vdwEnergy a n Cv τ V) Cv T := by
  refine ⟨?_, ?_⟩
  · have h := ((hasDerivAt_inv hV).const_mul (a * n ^ 2)).const_sub (Cv * T)
    convert h using 1
    · funext v
      simp [vdwEnergy, div_eq_mul_inv]
    · field_simp
  · have h := ((hasDerivAt_id' T).const_mul Cv).sub_const (a * n ^ 2 / V)
    simpa [vdwEnergy] using h

/-- **Joule expansion of a van der Waals gas** (spec `joule-expansion-van-der-waals-cooling`).
Expansion into a vacuum does no work and exchanges no heat, so `U` is unchanged; then
`T₂ − T₁ = −(a n²/C_v)(1/V₁ − 1/V₂)`. -/
theorem joule_expansion_cooling {a n Cv T₁ T₂ V₁ V₂ : ℝ} (hCv : Cv ≠ 0)
    (hU : vdwEnergy a n Cv T₁ V₁ = vdwEnergy a n Cv T₂ V₂) :
    T₂ - T₁ = -(a * n ^ 2 / Cv) * (1 / V₁ - 1 / V₂) := by
  unfold vdwEnergy at hU
  field_simp
  linear_combination -hU

/-- Spec limit "expansion into an unbounded vacuum": as `V₂ → ∞` the temperature change tends
to `−a n²/(C_v V₁)`. -/
theorem tendsto_joule_expansion_unbounded (a n Cv V₁ : ℝ) :
    Tendsto (fun V₂ : ℝ => -(a * n ^ 2 / Cv) * (1 / V₁ - 1 / V₂)) atTop
      (𝓝 (-a * n ^ 2 / (Cv * V₁))) := by
  have h : Tendsto (fun V₂ : ℝ => 1 / V₂) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 := ((tendsto_const_nhds (x := 1 / V₁)).sub h).const_mul (-(a * n ^ 2 / Cv))
  convert h2 using 2
  rw [sub_zero]
  ring

/-! ## Throttling (Joule–Thomson) -/

/-- The molar van der Waals pressure `p = R T/(V − b) − a/V²`. -/
def vdwPressure (a b R T V : ℝ) : ℝ := R * T / (V - b) - a / V ^ 2

/-- `(∂p/∂T)_V = R/(V − b)` for the molar van der Waals equation. -/
theorem hasDerivAt_vdwPressure_T (a b R T V : ℝ) :
    HasDerivAt (fun τ => vdwPressure a b R τ V) (R / (V - b)) T := by
  have h := (((hasDerivAt_id' T).const_mul R).div_const (V - b)).sub_const (a / V ^ 2)
  simpa [vdwPressure] using h

/-- `(∂p/∂V)_T = −R T/(V − b)² + 2a/V³` for the molar van der Waals equation. -/
theorem hasDerivAt_vdwPressure_V (a R T : ℝ) {b V : ℝ} (hV : V ≠ 0) (hVb : V - b ≠ 0) :
    HasDerivAt (fun v => vdwPressure a b R T v) (-(R * T) / (V - b) ^ 2 + 2 * a / V ^ 3) V := by
  have h1 := ((hasDerivAt_id' V).sub_const b).fun_inv hVb
  have h2 := ((hasDerivAt_id' V).fun_pow 2).fun_inv (pow_ne_zero 2 hV)
  have h := (h1.const_mul (R * T)).sub (h2.const_mul a)
  convert h using 1
  · funext v
    simp [vdwPressure, div_eq_mul_inv]
  · simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    field_simp
    ring

/-- **Joule–Thomson coefficient of a van der Waals gas**
(spec `joule-thomson-coefficient-van-der-waals`). With `pT = (∂p/∂T)_V` and
`pV = (∂p/∂V)_T` as in `hasDerivAt_vdwPressure_T` and `hasDerivAt_vdwPressure_V`,
`(∂V/∂T)_p = −pT/pV`, `C_p = C_v − T pT²/pV`, and `μ_JT = (T (∂V/∂T)_p − V)/C_p` equals
`V (2a(V − b)² − R T b V²)/(C_v (R T V³ − 2a(V − b)²) + R² T V³)`. -/
theorem joule_thomson_vdw {a b R T V Cv pT pV : ℝ} (hV : V ≠ 0) (hVb : V - b ≠ 0)
    (hpT : pT = R / (V - b)) (hpV : pV = -(R * T) / (V - b) ^ 2 + 2 * a / V ^ 3)
    (hstable : pV ≠ 0) :
    (T * (-pT / pV) - V) / (Cv - T * pT ^ 2 / pV) =
      V * (2 * a * (V - b) ^ 2 - R * T * b * V ^ 2) /
        (Cv * (R * T * V ^ 3 - 2 * a * (V - b) ^ 2) + R ^ 2 * T * V ^ 3) := by
  obtain ⟨N, hNdef⟩ : ∃ N, N = R * T * V ^ 3 - 2 * a * (V - b) ^ 2 := ⟨_, rfl⟩
  have hpV' : pV = -N / (V ^ 3 * (V - b) ^ 2) := by
    rw [hpV, hNdef]; field_simp; ring
  have hN : N ≠ 0 := by
    intro h0
    apply hstable
    rw [hpV', h0]
    simp
  have e1 : T * pT ^ 2 / pV = -(R ^ 2 * T * V ^ 3) / N := by
    rw [hpV', hpT]; field_simp
  have e2 : -pT / pV = R * V ^ 3 * (V - b) / N := by
    rw [hpV', hpT]; field_simp
  have e3 : Cv - -(R ^ 2 * T * V ^ 3) / N = (Cv * N + R ^ 2 * T * V ^ 3) / N := by
    field_simp
    ring
  have e4 : T * (R * V ^ 3 * (V - b) / N) - V =
      V * (2 * a * (V - b) ^ 2 - R * T * b * V ^ 2) / N := by
    field_simp
    rw [hNdef]
    ring
  rw [← hNdef, e1, e2, e3, e4, div_div_div_cancel_right₀ hN]

/-- The spec's inversion temperature `(2a/(R b)) ((2 + √(1 − 3 p b²/a))/3)²`. -/
def inversionTemperature (a b R p : ℝ) : ℝ :=
  2 * a / (R * b) * ((2 + √(1 - 3 * p * b ^ 2 / a)) / 3) ^ 2

/-- **Inversion temperature against pressure** (spec `joule-thomson-inversion-temperature`).
At a state `(T, V)` of the van der Waals gas where the Joule–Thomson coefficient vanishes
(the numerator of `joule_thomson_vdw` is zero: `R T b V² = 2a(V − b)²`), on the upper branch
`V ≥ 3b`, the temperature is the spec's function of the pressure. -/
theorem inversion_temperature {a b R T V p : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : 0 < R)
    (hV : 3 * b ≤ V) (hp : p = vdwPressure a b R T V)
    (hinv : R * T * b * V ^ 2 = 2 * a * (V - b) ^ 2) :
    T = inversionTemperature a b R p := by
  have hV0 : 0 < V := by linarith
  have hVb : 0 < V - b := by linarith
  have hT : T = 2 * a * (V - b) ^ 2 / (R * b * V ^ 2) := by
    field_simp
    linear_combination hinv
  have h1 : 1 - 3 * p * b ^ 2 / a = ((V - 3 * b) / V) ^ 2 := by
    rw [hp, vdwPressure, hT]
    field_simp
    ring
  have h2 : √(((V - 3 * b) / V) ^ 2) = (V - 3 * b) / V :=
    sqrt_sq (div_nonneg (by linarith) hV0.le)
  rw [inversionTemperature, h1, h2, hT]
  field_simp
  ring

/-- Spec limit "low pressure": at `p = 0` the inversion temperature is `2a/(R b)`. -/
theorem inversion_low_pressure (a b R : ℝ) : inversionTemperature a b R 0 = 2 * a / (R * b) := by
  simp only [inversionTemperature, mul_zero, zero_mul, zero_div, sub_zero, sqrt_one]
  norm_num

/-- Spec limit "tip of the inversion curve": at `p = a/(3b²)` the inversion temperature is
`8a/(9 R b)`. -/
theorem inversion_tip {a b : ℝ} (R : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    inversionTemperature a b R (a / (3 * b ^ 2)) = 8 * a / (9 * R * b) := by
  have h : 1 - 3 * (a / (3 * b ^ 2)) * b ^ 2 / a = 0 := by
    field_simp
    ring
  rw [inversionTemperature, h, sqrt_zero]
  ring

end Stoodfast.Fields.Thermodynamics.VanDerWaalsExpansion

#print axioms Stoodfast.Fields.Thermodynamics.VanDerWaalsExpansion.vdw_internal_pressure
#print axioms Stoodfast.Fields.Thermodynamics.VanDerWaalsExpansion.joule_expansion_cooling
#print axioms
  Stoodfast.Fields.Thermodynamics.VanDerWaalsExpansion.tendsto_joule_expansion_unbounded
#print axioms Stoodfast.Fields.Thermodynamics.VanDerWaalsExpansion.hasDerivAt_vdwPressure_V
#print axioms Stoodfast.Fields.Thermodynamics.VanDerWaalsExpansion.joule_thomson_vdw
#print axioms Stoodfast.Fields.Thermodynamics.VanDerWaalsExpansion.inversion_temperature
#print axioms Stoodfast.Fields.Thermodynamics.VanDerWaalsExpansion.inversion_low_pressure
#print axioms Stoodfast.Fields.Thermodynamics.VanDerWaalsExpansion.inversion_tip
