/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Quantum specs: relativistic electron wavelength, Morse levels, Landau–Zener probability,
# Bose–Einstein condensate fraction, Breit–Rabi formula

## Main results

Spec `relativistic-electron-wavelength` (derived + limits):
* `electron_wavelength`: with de Broglie's `λ = h/p`, the relativistic energy–momentum relation
  `E² = p²c² + m²c⁴` and total energy `E = m c² + e V`,
  `λ = h/sqrt(2*m_e*e*V*(1 + e*V/(2*m_e*c**2)))`.
* `electron_lambda_low`: the ratio to `h/√(2 m e V)` tends to 1 as `V → 0⁺`.
* `electron_lambda_high`: the ratio to `h c/(e V)` tends to 1 as `V → ∞`.

Spec `morse-oscillator-energy-levels` (limits):
* `morse_harmonic`: the levels tend to `ħω(v + 1/2)` as `D_e → ∞`.
* `morse_shift`: the anharmonic shift is exactly `−(ħω(v + 1/2))²/(4 D_e)`.

Spec `landau-zener-transition-probability` (limits):
* `landau_zener_weak`: `(1 − P)/(2π a²/(ħ|α|)) → 1` as `a → 0` (first-order perturbation
  theory).

Spec `bose-einstein-condensate-fraction` (identity + limit):
* `bec_fraction_eq`: with `T_c` defined by `n λ(T_c)³ = ζ(3/2)`, the fraction equals
  `1 − (T/T_c)^(3/2)`.
* `bec_fraction_cold`: it tends to 1 as `T → 0⁺`.

Spec `breit-rabi-hyperfine-zeeman` (limits):
* `breit_rabi_weak`: the energy at `B = 0` is `hν I/(2I + 1)` and its derivative there is
  `m μ_B (g_I + (g_J − g_I)/(2I + 1))` (weak-field linear Zeeman effect).
* `breit_rabi_strong`: for `g_J > g_I` the difference from the hyperfine Paschen–Back form
  tends to 0 as `B → ∞`.

## Assumptions

The spec formulas for the Morse levels, the Landau–Zener probability, the
condensate fraction and the Breit–Rabi energy (their quantum-mechanical derivations are not
formalised); for the electron wavelength, de Broglie's relation and special relativity.

## Not proved

The Schrödinger/Dirac derivations behind these formulas.
-/

noncomputable section

namespace Stoodfast.Fields.Quantum

open Real Set Filter Topology

/-! ## `relativistic-electron-wavelength` -/

/-- **Spec `relativistic-electron-wavelength`, derived.** If an electron of mass `m` has
total energy `E = m c² + e V` and momentum `p ≥ 0` with `E² = p² c² + m² c⁴` (special
relativity), its de Broglie wavelength `h/p` is
`h/sqrt(2*m_e*e*V*(1 + e*V/(2*m_e*c**2)))` (L. de Broglie (1924); A. Einstein (1905);
textbook form e.g. D. B. Williams and C. B. Carter, *Transmission Electron Microscopy*,
§1.4, to check). -/
theorem electron_wavelength {m e V c h p : ℝ} (hm : 0 < m) (hc : 0 < c) (hp : 0 ≤ p)
    (hE : (m * c ^ 2 + e * V) ^ 2 = p ^ 2 * c ^ 2 + m ^ 2 * c ^ 4) :
    h / p = h / √(2 * m * e * V * (1 + e * V / (2 * m * c ^ 2))) := by
  have hp2 : p ^ 2 = 2 * m * e * V * (1 + e * V / (2 * m * c ^ 2)) := by
    have hc2 : c ^ 2 ≠ 0 := by positivity
    field_simp
    nlinarith [hE]
  rw [← hp2, sqrt_sq hp]

/-- The spec's wavelength. -/
def electronLambda (m e c h V : ℝ) : ℝ := h / √(2 * m * e * V * (1 + e * V / (2 * m * c ^ 2)))

/-- **Limit "low voltage (non-relativistic)".** `λ/(h/√(2 m e V)) → 1` as `V → 0⁺`. -/
theorem electron_lambda_low {m e c h : ℝ} (hm : 0 < m) (he : 0 < e) (hc : 0 < c) (hh : 0 < h) :
    Tendsto (fun V => electronLambda m e c h V / (h / √(2 * m * e * V))) (𝓝[>] 0) (𝓝 1) := by
  have hcont : Tendsto (fun V : ℝ => 1 / √(1 + e * V / (2 * m * c ^ 2))) (𝓝 0)
      (𝓝 (1 / √(1 + e * 0 / (2 * m * c ^ 2)))) := by
    apply ContinuousAt.tendsto
    apply ContinuousAt.div continuousAt_const _ (by simp)
    exact (continuousAt_const.add ((continuousAt_const.mul continuousAt_id).div_const _)).sqrt
  simp only [mul_zero, zero_div, add_zero, sqrt_one, div_one] at hcont
  apply (hcont.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with V hV
  have hV' : (0:ℝ) < V := hV
  unfold electronLambda
  have h1 : 0 ≤ 2 * m * e * V := by positivity
  have h2 : 0 < 1 + e * V / (2 * m * c ^ 2) := by positivity
  rw [sqrt_mul h1]
  have := sqrt_pos.2 h2
  have := sqrt_pos.2 (show 0 < 2 * m * e * V by positivity)
  field_simp

/-- **Limit "ultra-relativistic".** `λ/(h c/(e V)) → 1` as `V → ∞`. -/
theorem electron_lambda_high {m e c h : ℝ} (hm : 0 < m) (he : 0 < e) (hc : 0 < c) (hh : 0 < h) :
    Tendsto (fun V => electronLambda m e c h V / (h * c / (e * V))) atTop (𝓝 1) := by
  -- the ratio is 1/√(2 m c²/(e V) + 1)
  have hx : Tendsto (fun V : ℝ => 2 * m * c ^ 2 / (e * V)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop he)
  have hcont : Tendsto (fun x : ℝ => 1 / √(x + 1)) (𝓝 0) (𝓝 (1 / √(0 + 1))) := by
    apply ContinuousAt.tendsto
    apply ContinuousAt.div continuousAt_const _ (by simp)
    exact (continuousAt_id.add continuousAt_const).sqrt
  simp only [zero_add, sqrt_one, div_one] at hcont
  apply (hcont.comp hx).congr'
  filter_upwards [eventually_gt_atTop 0] with V hV
  have heV : 0 < e * V := mul_pos he hV
  have e1 : 2 * m * e * V * (1 + e * V / (2 * m * c ^ 2)) =
      (e * V / c) ^ 2 * (2 * m * c ^ 2 / (e * V) + 1) := by
    field_simp
  have hpos : 0 < 2 * m * c ^ 2 / (e * V) + 1 := by positivity
  simp only [Function.comp, electronLambda]
  rw [e1, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
  have := sqrt_pos.2 hpos
  field_simp

/-! ## `morse-oscillator-energy-levels` -/

/-- The spec's Morse levels `hbar*omega*(v + 1/2) - (hbar*omega*(v + 1/2))**2/(4*D_e)`
(P. M. Morse, Phys. Rev. 34, 57 (1929)). -/
def morseLevel (ħ ω v De : ℝ) : ℝ := ħ * ω * (v + 1 / 2) - (ħ * ω * (v + 1 / 2)) ^ 2 / (4 * De)

/-- **Spec `morse-oscillator-energy-levels`, limit "harmonic (deep well)".** As `D_e → ∞` the
levels tend to the harmonic `ħω(v + 1/2)`. -/
theorem morse_harmonic (ħ ω v : ℝ) :
    Tendsto (fun De => morseLevel ħ ω v De) atTop (𝓝 (ħ * ω * (v + 1 / 2))) := by
  have h : Tendsto (fun De : ℝ => (ħ * ω * (v + 1 / 2)) ^ 2 / (4 * De)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  have := (tendsto_const_nhds (x := ħ * ω * (v + 1 / 2))).sub h
  rw [sub_zero] at this
  exact this

/-- The anharmonic shift is exactly `−(ħω(v + 1/2))²/(4 D_e)`, so `D_e (E − ħω(v + 1/2))` is
independent of `D_e` (an identity of the spec's expression). -/
theorem morse_shift (ħ ω v De : ℝ) (hDe : De ≠ 0) :
    De * (morseLevel ħ ω v De - ħ * ω * (v + 1 / 2)) = -(ħ * ω * (v + 1 / 2)) ^ 2 / 4 := by
  unfold morseLevel; field_simp; ring

/-! ## `landau-zener-transition-probability` -/

/-- **Spec `landau-zener-transition-probability`, limit "fast sweep / weak coupling".**
With `P = exp(-2*pi*a**2/(hbar*abs(alpha)))` (L. D. Landau (1932); C. Zener, Proc. R. Soc.
A 137, 696 (1932)), `(1 − P)/(2π a²/(ħ|α|)) → 1` as `a → 0`, `a ≠ 0`
(`ħ > 0`, `α ≠ 0`). -/
theorem landau_zener_weak {ħ α : ℝ} (hħ : 0 < ħ) (hα : α ≠ 0) :
    Tendsto (fun a => (1 - exp (-2 * π * a ^ 2 / (ħ * |α|))) / (2 * π * a ^ 2 / (ħ * |α|)))
      (𝓝[≠] 0) (𝓝 1) := by
  have hpos : 0 < ħ * |α| := mul_pos hħ (abs_pos.2 hα)
  -- (1 − exp(−x))/x → 1 as x → 0, from the derivative of exp at 0
  have hs := hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_exp 0)
  simp only [zero_add, exp_zero, smul_eq_mul] at hs
  have hx : Tendsto (fun a => -(2 * π * a ^ 2 / (ħ * |α|))) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun a => -(2 * π * a ^ 2 / (ħ * |α|))) (𝓝 0)
          (𝓝 (-(2 * π * 0 ^ 2 / (ħ * |α|)))) := by
        apply Continuous.tendsto; fun_prop
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha
      have : a ≠ 0 := ha
      have : 0 < 2 * π * a ^ 2 / (ħ * |α|) := by positivity
      exact neg_ne_zero.2 this.ne'
  apply (hs.comp hx).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have : a ≠ 0 := ha
  have hq : 2 * π * a ^ 2 / (ħ * |α|) ≠ 0 := by positivity
  simp only [Function.comp]
  rw [show -2 * π * a ^ 2 / (ħ * |α|) = -(2 * π * a ^ 2 / (ħ * |α|)) by ring]
  field_simp
  ring

/-! ## `bose-einstein-condensate-fraction` -/

/-- `ζ(3/2)` as a real number (Riemann zeta, Mathlib's `riemannZeta`). -/
def zeta32 : ℝ := (riemannZeta ((3 / 2 : ℝ) : ℂ)).re

/-- `ζ(3/2) > 0`. -/
theorem zeta32_pos : 0 < zeta32 := riemannZeta_re_pos_of_one_lt (by norm_num)

/-- Thermal de Broglie wavelength `λ = h/√(2π m k_B T)`. -/
def thermalLambda (h m kB T : ℝ) : ℝ := h / √(2 * π * m * kB * T)

/-- The spec's condensate fraction `1 - zeta(3/2)/(n*(h/sqrt(2*pi*m*k_B*T))^3)`
(A. Einstein, Sitzungsber. Preuss. Akad. Wiss. (1925); K. Huang, *Statistical Mechanics*,
2nd ed., §12.3, to check). -/
def becFraction (h m kB n T : ℝ) : ℝ := 1 - zeta32 / (n * thermalLambda h m kB T ^ 3)

/-- Condensation temperature, defined by `n λ(T_c)³ = ζ(3/2)`:
`T_c = (h²/(2π m k_B)) (n/ζ(3/2))^(2/3)`. -/
def becTc (h m kB n : ℝ) : ℝ := h ^ 2 / (2 * π * m * kB) * (n / zeta32) ^ (2 / 3 : ℝ)

/-- **Spec `bose-einstein-condensate-fraction`, identity.** For positive `h, m, k_B, n, T`,
the spec's fraction equals `1 − (T/T_c)^(3/2)`. -/
theorem bec_fraction_eq {h m kB n T : ℝ} (hh : 0 < h) (hm : 0 < m) (hk : 0 < kB) (hn : 0 < n)
    (hT : 0 < T) : becFraction h m kB n T = 1 - (T / becTc h m kB n) ^ (3 / 2 : ℝ) := by
  have hz := zeta32_pos
  have hπ := pi_pos
  have hA : 0 < 2 * π * m * kB := by positivity
  unfold becFraction becTc thermalLambda
  congr 1
  set A := 2 * π * m * kB with hAdef
  set X := (n / zeta32) ^ (2 / 3 : ℝ) with hXdef
  have hX : 0 < X := by positivity
  have hX32 : X ^ (3 / 2 : ℝ) = n / zeta32 := by
    rw [hXdef, ← rpow_mul (by positivity)]; norm_num
  have hs : √(A * T) ^ 3 = (A * T) ^ (3 / 2 : ℝ) := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
  have hh3 : (h ^ 2) ^ (3 / 2 : ℝ) = h ^ 3 := by
    rw [← rpow_natCast h 2, ← rpow_mul hh.le]; norm_num
  have e1 : T / (h ^ 2 / A * X) = (A * T / h ^ 2) / X := by field_simp
  rw [e1, div_rpow (by positivity) hX.le, div_rpow (by positivity) (by positivity), hh3, hX32,
    div_pow, hs]
  have : 0 < (A * T) ^ (3 / 2 : ℝ) := by positivity
  field_simp

/-- **Spec `bose-einstein-condensate-fraction`, limit "deep in the condensed phase".**
The fraction tends to 1 as `T → 0⁺`. -/
theorem bec_fraction_cold {h m kB n : ℝ} (hh : 0 < h) (hm : 0 < m) (hk : 0 < kB) (hn : 0 < n) :
    Tendsto (fun T => becFraction h m kB n T) (𝓝[>] 0) (𝓝 1) := by
  have hTc : 0 < becTc h m kB n := by
    unfold becTc
    have := zeta32_pos
    have := pi_pos
    positivity
  have h1 : Tendsto (fun T => (T / becTc h m kB n) ^ (3 / 2 : ℝ)) (𝓝 0) (𝓝 0) := by
    have : Tendsto (fun T => (T / becTc h m kB n) ^ (3 / 2 : ℝ)) (𝓝 0)
        (𝓝 ((0 / becTc h m kB n) ^ (3 / 2 : ℝ))) := by
      apply Continuous.tendsto
      exact (continuous_id.div_const _).rpow_const (fun _ => Or.inr (by norm_num))
    simpa using this
  have := ((tendsto_const_nhds (x := (1:ℝ))).sub h1).mono_left (nhdsWithin_le_nhds (a := 0)
    (s := Ioi 0))
  rw [sub_zero] at this
  apply this.congr'
  filter_upwards [self_mem_nhdsWithin] with T hT
  exact (bec_fraction_eq hh hm hk hn hT).symm

/-! ## `breit-rabi-hyperfine-zeeman` -/

/-- The spec's Breit–Rabi energy, with `μ_B = e ħ/(2 m_e)` written `μB`
(G. Breit and I. I. Rabi, Phys. Rev. 38, 2082 (1931)). -/
def breitRabi (h ν I gJ gI μB m B : ℝ) : ℝ :=
  -h * ν / (2 * (2 * I + 1)) + gI * μB * m * B +
    (h * ν / 2) * √(1 + 4 * m * ((gJ - gI) * μB * B / (h * ν)) / (2 * I + 1) +
      ((gJ - gI) * μB * B / (h * ν)) ^ 2)

/-- **Spec `breit-rabi-hyperfine-zeeman`, limit "weak field".** At `B = 0` the energy is
`hν I/(2I + 1)` and `dE/dB = m μ_B (g_I + (g_J − g_I)/(2I + 1))`: the spec's weak-field form
`h*nu*I/(2*I + 1) + m*mu_B*B*(g_I + (g_J - g_I)/(2*I + 1))` is its tangent line. -/
theorem breit_rabi_weak {h ν I gJ gI μB m : ℝ} (hhν : h * ν ≠ 0) (hI : 2 * I + 1 ≠ 0) :
    breitRabi h ν I gJ gI μB m 0 = h * ν * I / (2 * I + 1) ∧
    HasDerivAt (breitRabi h ν I gJ gI μB m) (m * μB * (gI + (gJ - gI) / (2 * I + 1))) 0 := by
  constructor
  · unfold breitRabi; simp; field_simp; ring
  · set x : ℝ → ℝ := fun B => (gJ - gI) * μB * B / (h * ν) with hx
    have hxd : HasDerivAt x ((gJ - gI) * μB / (h * ν)) 0 := by
      have := ((hasDerivAt_id (0:ℝ)).const_mul ((gJ - gI) * μB)).div_const (h * ν)
      simpa [hx] using this
    have hin : HasDerivAt (fun B => 1 + 4 * m * x B / (2 * I + 1) + x B ^ 2)
        (4 * m * ((gJ - gI) * μB / (h * ν)) / (2 * I + 1) +
          2 * x 0 * ((gJ - gI) * μB / (h * ν))) 0 := by
      have := (((hxd.const_mul (4 * m)).div_const (2 * I + 1)).const_add 1).add (hxd.pow 2)
      convert this using 1; simp
    have hx0 : x 0 = 0 := by simp [hx]
    have hval : 1 + 4 * m * x 0 / (2 * I + 1) + x 0 ^ 2 = 1 := by rw [hx0]; ring
    have hsq := (hin.sqrt (by rw [hval]; norm_num)).const_mul (h * ν / 2)
    have hlin : HasDerivAt (fun B => -h * ν / (2 * (2 * I + 1)) + gI * μB * m * B)
        (gI * μB * m) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_mul (gI * μB * m)).const_add
        (-h * ν / (2 * (2 * I + 1)))
    have htot := hlin.add hsq
    unfold breitRabi
    refine htot.congr_deriv ?_
    rw [hval, hx0, sqrt_one]
    have hh' : h ≠ 0 := left_ne_zero_of_mul hhν
    have hν' : ν ≠ 0 := right_ne_zero_of_mul hhν
    field_simp
    ring

/-- `√(x² + b x + 1) − (x + b/2) → 0` as `x → ∞`. -/
theorem sqrt_quad_sub (b : ℝ) :
    Tendsto (fun x : ℝ => √(1 + b * x + x ^ 2) - (x + b / 2)) atTop (𝓝 0) := by
  -- = (1 − b²/4)/(√(…) + x + b/2), and the denominator → ∞
  have hden : Tendsto (fun x : ℝ => √(1 + b * x + x ^ 2) + (x + b / 2)) atTop atTop := by
    exact tendsto_atTop_add_left_of_le _ 0 (fun x => sqrt_nonneg _)
      (tendsto_atTop_add_const_right _ _ tendsto_id)
  have := (tendsto_const_nhds (x := 1 - b ^ 2 / 4)).div_atTop hden
  apply this.congr'
  filter_upwards [eventually_gt_atTop (|b| + 1)] with x hx
  have hb : -|b| ≤ b := neg_abs_le b
  have hxp : 0 < x + b / 2 := by linarith [abs_nonneg b]
  have hxb : 0 < x + b := by linarith [abs_nonneg b]
  have hx0 : 0 < x := by linarith [abs_nonneg b]
  have hq : 0 ≤ 1 + b * x + x ^ 2 := by nlinarith [mul_pos hx0 hxb]
  have hs : √(1 + b * x + x ^ 2) ^ 2 = 1 + b * x + x ^ 2 := sq_sqrt hq
  have hpos : 0 < √(1 + b * x + x ^ 2) + (x + b / 2) := by positivity
  rw [div_eq_iff hpos.ne']
  linear_combination -hs

/-- **Spec `breit-rabi-hyperfine-zeeman`, limit "strong field (hyperfine Paschen–Back)".**
For `h ν > 0`, `μ_B > 0` and `g_J > g_I`, the energy minus
`g_J*mu_B*B/2 + g_I*mu_B*(m - 1/2)*B + h*nu*(2*m - 1)/(2*(2*I + 1))` tends to 0 as
`B → ∞`. -/
theorem breit_rabi_strong {h ν I gJ gI μB m : ℝ} (hhν : 0 < h * ν) (hμ : 0 < μB)
    (hg : gI < gJ) (hI : 0 < 2 * I + 1) :
    Tendsto (fun B => breitRabi h ν I gJ gI μB m B -
      (gJ * μB * B / 2 + gI * μB * (m - 1 / 2) * B + h * ν * (2 * m - 1) / (2 * (2 * I + 1))))
      atTop (𝓝 0) := by
  have hk : 0 < (gJ - gI) * μB / (h * ν) := by
    have : 0 < gJ - gI := by linarith
    positivity
  have hx : Tendsto (fun B : ℝ => (gJ - gI) * μB * B / (h * ν)) atTop atTop := by
    have := tendsto_id.const_mul_atTop hk
    apply this.congr; intro B; simp only [id]; ring
  have := ((sqrt_quad_sub (4 * m / (2 * I + 1))).comp hx).const_mul (h * ν / 2)
  rw [mul_zero] at this
  apply this.congr
  intro B
  simp only [Function.comp, breitRabi]
  rw [show 1 + 4 * m * ((gJ - gI) * μB * B / (h * ν)) / (2 * I + 1) +
      ((gJ - gI) * μB * B / (h * ν)) ^ 2 = 1 + 4 * m / (2 * I + 1) *
      ((gJ - gI) * μB * B / (h * ν)) + ((gJ - gI) * μB * B / (h * ν)) ^ 2 by ring]
  generalize √(1 + 4 * m / (2 * I + 1) * ((gJ - gI) * μB * B / (h * ν)) +
    ((gJ - gI) * μB * B / (h * ν)) ^ 2) = S
  have hh' : h ≠ 0 := left_ne_zero_of_mul hhν.ne'
  have hν' : ν ≠ 0 := right_ne_zero_of_mul hhν.ne'
  field_simp
  ring

end Stoodfast.Fields.Quantum

end

#print axioms Stoodfast.Fields.Quantum.electron_wavelength
#print axioms Stoodfast.Fields.Quantum.electron_lambda_low
#print axioms Stoodfast.Fields.Quantum.electron_lambda_high
#print axioms Stoodfast.Fields.Quantum.morse_harmonic
#print axioms Stoodfast.Fields.Quantum.landau_zener_weak
#print axioms Stoodfast.Fields.Quantum.bec_fraction_eq
#print axioms Stoodfast.Fields.Quantum.bec_fraction_cold
#print axioms Stoodfast.Fields.Quantum.breit_rabi_weak
#print axioms Stoodfast.Fields.Quantum.breit_rabi_strong
