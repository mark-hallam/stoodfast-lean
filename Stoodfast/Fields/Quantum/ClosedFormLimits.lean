/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · quantum · limits of eight closed forms

Each formula is taken as a definition (it is the spec's exact expression) and its stated
limits are proved from that expression.

* Compton shift `Δλ = (h/(m c))(1 − cos θ)` (spec `compton-scattering-wavelength-shift`).
* Bogoliubov spectrum `E = √(ε(ε + 2μ))`, `ε = ħ²k²/(2m)` (spec
  `bogoliubov-excitation-spectrum`).
* Width of a free Gaussian wave packet (spec `gaussian-wave-packet-spreading`).
* Landé g-factor (spec `lande-g-factor`).
* Power-broadened linewidth `Γ√(1 + 2Ω²/Γ²)` (spec `power-broadened-linewidth`).
* Detuned Rabi probability (spec `rabi-oscillation-detuned-probability`).
* Zeeman level of a p-state doublet at any field (spec
  `fine-structure-zeeman-intermediate-field`).
* Sommerfeld Coulomb enhancement `2πη/(1 − e^{−2πη})` (spec
  `sommerfeld-coulomb-enhancement-factor`).

## Main results

No `sorry`, no new axioms.
* `compton_backscatter`: `Δλ(π) = 2h/(m c)`; `compton_small_angle`: `Δλ/θ² → h/(2 m c)` as
  `θ → 0`.
* `bogoliubov_factor`: `E = ħk√(μ/m) · √(1 + ħ²k²/(4mμ))`; `bogoliubov_phonon`:
  `E/(ħk√(μ/m)) → 1` as `k → 0⁺`; `bogoliubov_free_particle`: `E − (ε + μ) → 0` as `k → ∞`.
* `packetWidth_zero`: the width is `σ₀` at `t = 0`; `packetWidth_long_time`:
  `σ(t)/t → ħ√(1 + C²)/(2mσ₀)` as `t → ∞`.
* `landeG_orbital`, `landeG_spin`, `landeG_stretched`, `landeG_large_L`: `g = 1` for `S = 0`,
  `J = L`; `g = 2` for `L = 0`, `J = S`; `g = 1 + S/(L + S)` exactly for `J = L + S`, hence
  `(g − 1)/(S/L) → 1` as `L → ∞`.
* `powerWidth_zero`, `powerWidth_high_power`: width `Γ` at `Ω = 0`; width/(√2 Ω) → 1 as
  `Ω → ∞`.
* `rabi_resonance`: at `Δ = 0` the probability is `sin²(Ωt/2)`; `rabi_nonneg`,
  `rabi_le_amplitude`: `0 ≤ P ≤ Ω²/(Ω² + Δ²)`.
* `zeemanLevel_zero_field`: the level is `ΔE/3` at `B = 0`; `zeemanLevel_strong_field`:
  level minus the Paschen–Back value `g_s eħB/(4m)` tends to 0 as `B → ∞`.
* `sommerfeld_strong`: `S/(2πη) → 1` as `η → ∞`; `sommerfeld_weak`: `S → 1` as `η → 0`.

## Assumptions

The formulas themselves (definitions). Sign and positivity hypotheses are on each theorem.

## Not proved

Any derivation of these formulas from quantum mechanics (Compton kinematics, Bogoliubov
theory, the free Schrödinger propagator, the Wigner–Eckart theorem, the optical Bloch
equations, the Breit–Rabi diagonalisation, the Coulomb wave function at the origin); the
first-order terms `1 + πη` of the Sommerfeld factor and the weak-field Landé slope of the
Zeeman level; the weak-drive limit of the Rabi formula.
-/

noncomputable section

namespace Stoodfast.Fields.Quantum.ClosedFormLimits

open Real Filter Topology Set

/-! ## Two analytic lemmas -/

/-- `(1 − cos θ)/θ² → 1/2` as `θ → 0`, `θ ≠ 0`. -/
lemma one_sub_cos_div_sq_tendsto :
    Tendsto (fun θ : ℝ => (1 - cos θ) / θ ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hd : HasDerivAt (fun θ : ℝ => sin (θ / 2)) (1 / 2) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).div_const 2).sin
  have hs := hd.tendsto_slope_zero
  simp only [zero_add, zero_div, sin_zero, sub_zero, smul_eq_mul] at hs
  have h := (hs.pow 2).const_mul 2
  rw [show (2 : ℝ) * (1 / 2) ^ 2 = 1 / 2 by norm_num] at h
  refine h.congr (fun t => ?_)
  have hc : cos t = 1 - 2 * sin (t / 2) ^ 2 := by
    have h1 := cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h1
    rw [h1, sin_sq]
    ring
  rw [hc]
  ring

/-- `√(y² + c) − y → 0` as `y → ∞`, for every real `c`. -/
lemma sqrt_sq_add_sub_tendsto (c : ℝ) :
    Tendsto (fun y : ℝ => √(y ^ 2 + c) - y) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun y : ℝ => -(|c| / y))
    (h := fun y : ℝ => |c| / y) ?_ ?_ ?_ ?_
  · simpa using ((tendsto_const_nhds (x := |c|)).div_atTop tendsto_id).neg
  · exact tendsto_const_nhds.div_atTop tendsto_id
  · filter_upwards [eventually_gt_atTop (|c| + 1)] with y hy
    have hy0 : 0 < y := by linarith [abs_nonneg c]
    have hd0 : 0 ≤ |c| / y := by positivity
    have hdm : |c| / y * y = |c| := div_mul_cancel₀ _ hy0.ne'
    have hdy : |c| / y ≤ y := by
      rw [div_le_iff₀ hy0]
      nlinarith [abs_nonneg c]
    have := Real.abs_le_sqrt (show (y - |c| / y) ^ 2 ≤ y ^ 2 + c by
      nlinarith [mul_le_mul_of_nonneg_left hdy hd0, neg_abs_le c])
    linarith [le_abs_self (y - |c| / y)]
  · filter_upwards [eventually_gt_atTop 0] with y hy
    have hd0 : 0 ≤ |c| / y := by positivity
    have hdm : |c| / y * y = |c| := div_mul_cancel₀ _ hy.ne'
    have : √(y ^ 2 + c) ≤ y + |c| / y :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [le_abs_self c, sq_nonneg (|c| / y)]⟩
    linarith

/-! ## Compton scattering -/

/-- Compton wavelength shift `(h/(m c))(1 − cos θ)`. -/
def comptonShift (h m c θ : ℝ) : ℝ := h / (m * c) * (1 - cos θ)

/-- Backscattering (spec `limits[1]`): at `θ = π` the shift is `2h/(m c)`. -/
theorem compton_backscatter (h m c : ℝ) : comptonShift h m c π = 2 * h / (m * c) := by
  rw [comptonShift, cos_pi]
  ring

/-- Small angle (spec `limits[0]`): `Δλ/θ² → h/(2 m c)` as `θ → 0`. -/
theorem compton_small_angle (h m c : ℝ) :
    Tendsto (fun θ => comptonShift h m c θ / θ ^ 2) (𝓝[≠] 0) (𝓝 (h / (2 * m * c))) := by
  have hl := one_sub_cos_div_sq_tendsto.const_mul (h / (m * c))
  rw [show h / (m * c) * (1 / 2) = h / (2 * m * c) by ring] at hl
  refine hl.congr (fun θ => ?_)
  simp only [comptonShift]
  ring

/-! ## Bogoliubov spectrum -/

/-- Bogoliubov excitation energy `√(ε(ε + 2μ))` with `ε = ħ²k²/(2m)`. -/
def bogoliubov (hbar m μ k : ℝ) : ℝ :=
  √(hbar ^ 2 * k ^ 2 / (2 * m) * (hbar ^ 2 * k ^ 2 / (2 * m) + 2 * μ))

/-- **Sound-like factorisation.** `E = ħk√(μ/m) · √(1 + ħ²k²/(4mμ))` for `k ≥ 0`. -/
theorem bogoliubov_factor {hbar m μ k : ℝ} (hh : 0 < hbar) (hm : 0 < m) (hμ : 0 < μ)
    (hk : 0 ≤ k) :
    bogoliubov hbar m μ k =
      hbar * k * √(μ / m) * √(1 + hbar ^ 2 * k ^ 2 / (4 * m * μ)) := by
  have e : hbar ^ 2 * k ^ 2 / (2 * m) * (hbar ^ 2 * k ^ 2 / (2 * m) + 2 * μ) =
      (hbar * k) ^ 2 * (μ / m * (1 + hbar ^ 2 * k ^ 2 / (4 * m * μ))) := by
    field_simp
    ring
  rw [bogoliubov, e, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity),
    sqrt_mul (by positivity)]
  ring

/-- Phonon limit (spec `limits[0]`): `E/(ħk√(μ/m)) → 1` as `k → 0⁺`. -/
theorem bogoliubov_phonon {hbar m μ : ℝ} (hh : 0 < hbar) (hm : 0 < m) (hμ : 0 < μ) :
    Tendsto (fun k => bogoliubov hbar m μ k / (hbar * k * √(μ / m))) (𝓝[>] 0) (𝓝 1) := by
  have hcont : Continuous (fun k : ℝ => √(1 + hbar ^ 2 * k ^ 2 / (4 * m * μ))) := by fun_prop
  have h0 : Tendsto (fun k : ℝ => √(1 + hbar ^ 2 * k ^ 2 / (4 * m * μ))) (𝓝[>] 0) (𝓝 1) := by
    have := hcont.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      add_zero, sqrt_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk' : (0 : ℝ) < k := hk
  have hs : √(μ / m) ≠ 0 := (sqrt_pos.2 (div_pos hμ hm)).ne'
  rw [bogoliubov_factor hh hm hμ hk'.le]
  field_simp

/-- Free-particle limit (spec `limits[1]`): `E − (ħ²k²/(2m) + μ) → 0` as `k → ∞`. -/
theorem bogoliubov_free_particle {hbar m : ℝ} (hh : 0 < hbar) (hm : 0 < m) (μ : ℝ) :
    Tendsto (fun k => bogoliubov hbar m μ k - (hbar ^ 2 * k ^ 2 / (2 * m) + μ)) atTop
      (𝓝 0) := by
  have hy : Tendsto (fun k : ℝ => hbar ^ 2 * k ^ 2 / (2 * m) + μ) atTop atTop :=
    tendsto_atTop_add_const_right _ μ
      (((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by positivity)).atTop_div_const
        (by positivity))
  refine ((sqrt_sq_add_sub_tendsto (-μ ^ 2)).comp hy).congr (fun k => ?_)
  simp only [Function.comp_apply, bogoliubov]
  rw [show (hbar ^ 2 * k ^ 2 / (2 * m) + μ) ^ 2 + -μ ^ 2 =
    hbar ^ 2 * k ^ 2 / (2 * m) * (hbar ^ 2 * k ^ 2 / (2 * m) + 2 * μ) by ring]

/-! ## Free Gaussian wave packet -/

/-- Width of a free Gaussian wave packet with initial width `σ₀` and chirp `C`:
`σ₀ √((1 − Cħt/(2mσ₀²))² + (ħt/(2mσ₀²))²)`. -/
def packetWidth (hbar m σ0 C t : ℝ) : ℝ :=
  σ0 * √((1 - C * hbar * t / (2 * m * σ0 ^ 2)) ^ 2 + (hbar * t / (2 * m * σ0 ^ 2)) ^ 2)

/-- Short time (spec `limits[1]`): the width is `σ₀` at `t = 0`. -/
theorem packetWidth_zero (hbar m σ0 C : ℝ) : packetWidth hbar m σ0 C 0 = σ0 := by
  simp [packetWidth]

/-- Long time (spec `limits[0]`): `σ(t)/t → ħ√(1 + C²)/(2mσ₀)` as `t → ∞`. -/
theorem packetWidth_long_time {hbar m σ0 : ℝ} (hh : 0 < hbar) (hm : 0 < m) (hσ : 0 < σ0)
    (C : ℝ) :
    Tendsto (fun t => packetWidth hbar m σ0 C t / t) atTop
      (𝓝 (hbar * √(1 + C ^ 2) / (2 * m * σ0))) := by
  have ha : 0 < hbar / (2 * m * σ0 ^ 2) := by positivity
  have h1 : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hl := ((((h1.sub_const (C * (hbar / (2 * m * σ0 ^ 2)))).pow 2).add_const
    ((hbar / (2 * m * σ0 ^ 2)) ^ 2)).sqrt).const_mul σ0
  have elim : σ0 * √((0 - C * (hbar / (2 * m * σ0 ^ 2))) ^ 2 + (hbar / (2 * m * σ0 ^ 2)) ^ 2) =
      hbar * √(1 + C ^ 2) / (2 * m * σ0) := by
    rw [show (0 - C * (hbar / (2 * m * σ0 ^ 2))) ^ 2 + (hbar / (2 * m * σ0 ^ 2)) ^ 2 =
      (hbar / (2 * m * σ0 ^ 2)) ^ 2 * (1 + C ^ 2) by ring, sqrt_mul (sq_nonneg _),
      sqrt_sq ha.le]
    field_simp
  rw [elim] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have e : (1 - C * hbar * t / (2 * m * σ0 ^ 2)) ^ 2 + (hbar * t / (2 * m * σ0 ^ 2)) ^ 2 =
      t ^ 2 * ((1 / t - C * (hbar / (2 * m * σ0 ^ 2))) ^ 2 + (hbar / (2 * m * σ0 ^ 2)) ^ 2) := by
    field_simp
  rw [packetWidth, e, sqrt_mul (sq_nonneg _), sqrt_sq ht.le]
  field_simp

/-! ## Landé g-factor -/

/-- Landé g-factor `1 + (J(J+1) + S(S+1) − L(L+1))/(2J(J+1))`. -/
def landeG (L S J : ℝ) : ℝ := 1 + (J * (J + 1) + S * (S + 1) - L * (L + 1)) / (2 * J * (J + 1))

/-- Pure orbital angular momentum (spec `limits[0]`): `g = 1` for `S = 0`, `J = L`. -/
theorem landeG_orbital (L : ℝ) : landeG L 0 L = 1 := by
  simp [landeG]

/-- Pure spin (spec `limits[1]`): `g = 2` for `L = 0`, `J = S`. -/
theorem landeG_spin {S : ℝ} (hS : S ≠ 0) (hS1 : S + 1 ≠ 0) : landeG 0 S S = 2 := by
  unfold landeG
  field_simp
  ring

/-- Stretched state `J = L + S`: `g = 1 + S/(L + S)` exactly. -/
theorem landeG_stretched {L S : ℝ} (h0 : L + S ≠ 0) (h1 : L + S + 1 ≠ 0) :
    landeG L S (L + S) = 1 + S / (L + S) := by
  unfold landeG
  field_simp
  ring

/-- Large orbital angular momentum (spec `limits[2]`): for `J = L + S`,
`(g − 1)/(S/L) → 1` as `L → ∞`. -/
theorem landeG_large_L {S : ℝ} (hS : S ≠ 0) :
    Tendsto (fun L => (landeG L S (L + S) - 1) / (S / L)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun L : ℝ => S / L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hl := (tendsto_const_nhds (x := (1 : ℝ))).div (h1.const_add 1) (by norm_num)
  rw [add_zero, div_one] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (|S| + 1)] with L hL
  have hL0 : 0 < L := by linarith [abs_nonneg S]
  have h0 : 0 < L + S := by linarith [neg_abs_le S]
  have h2 : 0 < L + S + 1 := by linarith
  rw [landeG_stretched h0.ne' h2.ne', Pi.div_apply]
  field_simp
  ring

/-! ## Power broadening -/

/-- Power-broadened linewidth `Γ√(1 + 2Ω²/Γ²)`. -/
def powerWidth (Γ Ω : ℝ) : ℝ := Γ * √(1 + 2 * Ω ^ 2 / Γ ^ 2)

/-- Low power (spec `limits[0]`): the width is the natural width `Γ` at `Ω = 0`. -/
theorem powerWidth_zero (Γ : ℝ) : powerWidth Γ 0 = Γ := by
  simp [powerWidth]

/-- High power (spec `limits[1]`): width/(√2 Ω) → 1 as `Ω → ∞`. -/
theorem powerWidth_high_power {Γ : ℝ} (hΓ : 0 < Γ) :
    Tendsto (fun Ω => powerWidth Γ Ω / (√2 * Ω)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun Ω : ℝ => Γ ^ 2 / (2 * Ω ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).const_mul_atTop two_pos)
  have hl := (h1.add_const 1).sqrt
  rw [zero_add, sqrt_one] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Ω hΩ
  have h2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  have hs2 : (0 : ℝ) < √2 := sqrt_pos.2 two_pos
  have e : Γ ^ 2 / (2 * Ω ^ 2) + 1 = (1 + 2 * Ω ^ 2 / Γ ^ 2) * (Γ / (√2 * Ω)) ^ 2 := by
    rw [div_pow, mul_pow, h2]
    field_simp
  rw [e, sqrt_mul (by positivity), sqrt_sq (by positivity), powerWidth]
  ring

/-! ## Detuned Rabi oscillation -/

/-- Detuned Rabi transition probability `Ω²/(Ω² + Δ²) · sin²(√(Ω² + Δ²) t/2)`. -/
def rabi (Ω Δ t : ℝ) : ℝ := Ω ^ 2 / (Ω ^ 2 + Δ ^ 2) * sin (√(Ω ^ 2 + Δ ^ 2) * t / 2) ^ 2

/-- Resonance (spec `limits[0]`): at `Δ = 0` the probability is `sin²(Ωt/2)`. -/
theorem rabi_resonance {Ω : ℝ} (hΩ : Ω ≠ 0) (t : ℝ) : rabi Ω 0 t = sin (Ω * t / 2) ^ 2 := by
  have hΩ2 : Ω ^ 2 ≠ 0 := pow_ne_zero 2 hΩ
  simp only [rabi, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [div_self hΩ2, one_mul, sqrt_sq_eq_abs]
  rcases abs_choice Ω with h | h
  · rw [h]
  · rw [h, show -Ω * t / 2 = -(Ω * t / 2) by ring, sin_neg, neg_sq]

/-- The probability is non-negative. -/
theorem rabi_nonneg (Ω Δ t : ℝ) : 0 ≤ rabi Ω Δ t := by
  unfold rabi
  positivity

/-- The probability never exceeds the amplitude `Ω²/(Ω² + Δ²)`. -/
theorem rabi_le_amplitude (Ω Δ t : ℝ) : rabi Ω Δ t ≤ Ω ^ 2 / (Ω ^ 2 + Δ ^ 2) :=
  mul_le_of_le_one_right (by positivity) (sin_sq_le_one _)

/-! ## Zeeman effect of a p-state doublet -/

/-- Energy of the `m_j = 1/2` level of a p-state fine-structure doublet (splitting `DE`) in a
field `B`: `−DE/6 + eħB/(4m) + √((DE/3 + (g_s − 1)eħB/(2m))²/4 + 2DE²/9)`. -/
def zeemanLevel (e hbar m DE g B : ℝ) : ℝ :=
  -DE / 6 + e * hbar * B / (4 * m) +
    √((DE / 3 + (g - 1) * e * hbar * B / (2 * m)) ^ 2 / 4 + 2 * DE ^ 2 / 9)

/-- Zero field: the level sits at `DE/3` (the upper, `j = 3/2`, level of the doublet). -/
theorem zeemanLevel_zero_field {DE : ℝ} (hDE : 0 ≤ DE) (e hbar m g : ℝ) :
    zeemanLevel e hbar m DE g 0 = DE / 3 := by
  simp only [zeemanLevel, mul_zero, zero_div, add_zero]
  rw [show (DE / 3) ^ 2 / 4 + 2 * DE ^ 2 / 9 = (DE / 2) ^ 2 by ring, sqrt_sq (by positivity)]
  ring

/-- Strong field (spec `limits[1]`, Paschen–Back): the level minus `g_s eħB/(4m)` tends to 0
as `B → ∞`. -/
theorem zeemanLevel_strong_field {e hbar m g : ℝ} (he : 0 < e) (hh : 0 < hbar) (hm : 0 < m)
    (hg : 1 < g) (DE : ℝ) :
    Tendsto (fun B => zeemanLevel e hbar m DE g B - g * e * hbar * B / (4 * m)) atTop
      (𝓝 0) := by
  have hk : 0 < (g - 1) * e * hbar / (2 * m) / 2 := by
    have : 0 < g - 1 := by linarith
    positivity
  have hy : Tendsto (fun B : ℝ => (DE / 3 + (g - 1) * e * hbar * B / (2 * m)) / 2) atTop
      atTop := by
    refine (tendsto_atTop_add_const_left _ (DE / 6) (tendsto_id.const_mul_atTop hk)).congr
      (fun B => ?_)
    simp only [id]
    ring
  refine ((sqrt_sq_add_sub_tendsto (2 * DE ^ 2 / 9)).comp hy).congr (fun B => ?_)
  simp only [Function.comp_apply, zeemanLevel]
  rw [show ((DE / 3 + (g - 1) * e * hbar * B / (2 * m)) / 2) ^ 2 =
    (DE / 3 + (g - 1) * e * hbar * B / (2 * m)) ^ 2 / 4 by ring]
  ring

/-! ## Sommerfeld enhancement -/

/-- Sommerfeld Coulomb enhancement factor `2πη/(1 − e^{−2πη})`, as a function of the
Sommerfeld parameter `η = z e²/(4π ε₀ ħ v)`. -/
def sommerfeldFactor (η : ℝ) : ℝ := 2 * π * η / (1 - exp (-2 * π * η))

/-- Strong coupling (spec `limits[1]`): `S/(2πη) → 1` as `η → ∞`. -/
theorem sommerfeld_strong : Tendsto (fun η => sommerfeldFactor η / (2 * π * η)) atTop (𝓝 1) := by
  have hx : Tendsto (fun η : ℝ => 2 * π * η) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_exp_neg_atTop_nhds_zero.comp hx))
    (by norm_num)
  rw [sub_zero, div_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with η hη
  have hpos : 0 < 2 * π * η := by positivity
  have hlt := Real.exp_lt_exp.2 (show -(2 * π * η) < 0 by linarith)
  rw [exp_zero] at hlt
  have hne : 1 - exp (-(2 * π * η)) ≠ 0 := by linarith
  simp only [Pi.div_apply, Function.comp_apply, sommerfeldFactor]
  rw [show -2 * π * η = -(2 * π * η) by ring]
  field_simp

/-- Weak coupling (spec `limits[0]`, leading order): `S → 1` as `η → 0`. -/
theorem sommerfeld_weak : Tendsto sommerfeldFactor (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun η : ℝ => 1 - exp (-2 * π * η)) (2 * π) 0 := by
    have hl : HasDerivAt (fun η : ℝ => -2 * π * η) (-2 * π) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (-2 * π)
    have h := (hl.exp).const_sub 1
    simpa using h
  have hs := hd.tendsto_slope_zero
  simp only [zero_add, mul_zero, exp_zero, sub_self, sub_zero, smul_eq_mul] at hs
  have hl := (hs.inv₀ (by positivity)).const_mul (2 * π)
  rw [mul_inv_cancel₀ (by positivity)] at hl
  refine hl.congr (fun η => ?_)
  simp only [sommerfeldFactor]
  rw [mul_inv, inv_inv]
  ring

end Stoodfast.Fields.Quantum.ClosedFormLimits

#print axioms Stoodfast.Fields.Quantum.ClosedFormLimits.compton_small_angle
#print axioms Stoodfast.Fields.Quantum.ClosedFormLimits.bogoliubov_phonon
#print axioms Stoodfast.Fields.Quantum.ClosedFormLimits.bogoliubov_free_particle
#print axioms Stoodfast.Fields.Quantum.ClosedFormLimits.packetWidth_long_time
#print axioms Stoodfast.Fields.Quantum.ClosedFormLimits.landeG_large_L
#print axioms Stoodfast.Fields.Quantum.ClosedFormLimits.powerWidth_high_power
#print axioms Stoodfast.Fields.Quantum.ClosedFormLimits.rabi_resonance
#print axioms Stoodfast.Fields.Quantum.ClosedFormLimits.zeemanLevel_strong_field
#print axioms Stoodfast.Fields.Quantum.ClosedFormLimits.sommerfeld_strong
#print axioms Stoodfast.Fields.Quantum.ClosedFormLimits.sommerfeld_weak
