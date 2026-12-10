/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Mechanics.DrivenOscillator
import Stoodfast.Physics.Mechanics.EllipticK

/-!
# Mechanics specs about oscillators: resonance peak, large-amplitude pendulums, Duffing
# frequency, Euler column post-buckling

## Main results

Spec `driven-oscillator-resonance-peak` (derived):
* `resonance_peak_spec`: from the steady state of `m ẍ = −k x − c ẋ + F₀ cos Ωt`
  (`DrivenOscillator.lean`), the largest amplitude ratio is the spec's
  `1/sqrt((1 - (1 - 2*zr^2))^2 + (2*zr)^2*(1 - 2*zr^2))`, reached at `r² = 1 − 2 zr²`.
* `resonancePeak_light_damping`: the peak over `1/(2 zr)` tends to 1 as `zr → 0`.
* `resonancePeak_edge`: the peak tends to `1` as `zr → 1/√2`.

Specs `pendulum-period-large-amplitude`, `physical-pendulum-large-amplitude` (limits):
* `pendulum_small_amplitude`, `physPendulum_small_amplitude`: the spec's period
  `4*sqrt(L/g)*K(sin(theta0/2)^2)` tends to `2*pi*sqrt(L/g)` as `theta0 → 0`.
* `pendulum_first_correction`: more precisely `(T/T₀ − 1)/theta0² → 1/16` (the classical
  first correction).

Spec `duffing-oscillator-frequency` (limits):
* `duffing_small_amplitude`: `(ω − w0 (1 + 3βA²/(8 w0²)))/A² → 0` as `A → 0`, the
  Lindstedt–Poincaré first-order limit.

Spec `euler-elastica-postbuckling` (limits):
* `elastica_euler_load`: `4*B/L^2*K(k^2)^2 → pi^2*B/L^2` as `k → 0` (Euler load).
* `elastica_koiter`: the Koiter branch, `(P − P_E (1 + π²δ²/(8L²)))/k² → 0`.

## Assumptions

The spec formulas themselves for the pendulums, Duffing and elastica (their
derivations from energy conservation by elliptic substitution are not formalised here).

## Not proved

The near-inverted (logarithmic) limits of the pendulum periods; the
large-amplitude Duffing limit; the derivation of the elliptic-integral formulas.
-/

noncomputable section

namespace Stoodfast.Fields.Mechanics

open Real Set Filter Topology Stoodfast.Physics.Mechanics

/-! ## `driven-oscillator-resonance-peak` -/

/-- The spec's expression. -/
def resonancePeak (zr : ℝ) : ℝ :=
  1 / √((1 - (1 - 2 * zr ^ 2)) ^ 2 + (2 * zr) ^ 2 * (1 - 2 * zr ^ 2))

/-- **Spec `driven-oscillator-resonance-peak`, derived.** For `0 < zr`, `2 zr² < 1`, the
amplitude ratio `1/√((1 − r²)² + (2 zr r)²)` of the steady driven motion is largest at
`r = √(1 − 2 zr²)`, and its value there is the spec's expression. -/
theorem resonance_peak_spec {zr : ℝ} (h0 : 0 < zr) (h1 : 2 * zr ^ 2 < 1) :
    ampRatio zr (√(1 - 2 * zr ^ 2)) = resonancePeak zr ∧
      ∀ r, ampRatio zr r ≤ resonancePeak zr := by
  have hs : √(1 - 2 * zr ^ 2) ^ 2 = 1 - 2 * zr ^ 2 := sq_sqrt (by linarith)
  have e : ampRatio zr (√(1 - 2 * zr ^ 2)) = resonancePeak zr := by
    unfold ampRatio resonancePeak
    rw [mul_pow, hs]
  exact ⟨e, fun r => e ▸ resonance_max h0 h1 r⟩

-- the statement is kept stable; an unused hypothesis stays in the signature
set_option linter.unusedVariables false in
/-- The peak equals `1/(2 zr √(1 − zr²))`. -/
theorem resonancePeak_closed {zr : ℝ} (h0 : 0 < zr) (h1 : zr ^ 2 < 1) :
    resonancePeak zr = 1 / (2 * zr * √(1 - zr ^ 2)) := by
  unfold resonancePeak
  have : (1 - (1 - 2 * zr ^ 2)) ^ 2 + (2 * zr) ^ 2 * (1 - 2 * zr ^ 2) =
      (2 * zr) ^ 2 * (1 - zr ^ 2) := by
    ring
  rw [this, sqrt_mul (by positivity), sqrt_sq (by positivity)]

/-- **Limit "light damping".** `resonancePeak zr / (1/(2 zr)) → 1` as `zr → 0⁺`. -/
theorem resonancePeak_light_damping :
    Tendsto (fun zr => resonancePeak zr / (1 / (2 * zr))) (𝓝[>] 0) (𝓝 1) := by
  have hc : Tendsto (fun zr : ℝ => 1 / √(1 - zr ^ 2)) (𝓝 0) (𝓝 (1 / √(1 - 0 ^ 2))) := by
    apply ContinuousAt.tendsto
    apply ContinuousAt.div continuousAt_const (by fun_prop)
    simp
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, sqrt_one,
    div_one] at hc
  apply (hc.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with zr h0 h1
  have h0' : (0:ℝ) < zr := h0
  have h1' : zr < 1 := h1
  rw [resonancePeak_closed h0' (by nlinarith)]
  have : 0 < √(1 - zr ^ 2) := sqrt_pos.2 (by nlinarith)
  field_simp

/-- **Limit "edge of resonance".** `resonancePeak zr → 1` as `zr → 1/√2`. -/
theorem resonancePeak_edge : Tendsto resonancePeak (𝓝 (1 / √2)) (𝓝 1) := by
  have h2 : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num
  have hv :
      (1 - (1 - 2 * (1 / √2 : ℝ) ^ 2)) ^ 2 + (2 * (1 / √2)) ^ 2 * (1 - 2 * (1 / √2) ^ 2) = 1 := by
    rw [mul_pow, h2]; norm_num
  have hc : ContinuousAt resonancePeak (1 / √2) := by
    unfold resonancePeak
    apply ContinuousAt.div continuousAt_const (by fun_prop)
    rw [hv]; simp
  have := hc.tendsto
  unfold resonancePeak at this ⊢
  rwa [hv, sqrt_one, div_one] at this

/-! ## Large-amplitude pendulums -/

/-- The spec's period of the simple pendulum,
`4*sqrt(L/g)*integral(1/sqrt(1 - sin(theta0/2)**2*sin(t)**2), t, 0, pi/2)`. -/
def pendulumPeriod (L g θ0 : ℝ) : ℝ :=
  4 * √(L / g) * ∫ t in (0:ℝ)..(π / 2), 1 / √(1 - sin (θ0 / 2) ^ 2 * sin t ^ 2)

/-- The pendulum period is `4 √(L/g) K(sin²(θ₀/2))`, with `K` the complete elliptic integral
of the first kind (`ellipticK`). -/
theorem pendulumPeriod_eq (L g θ0 : ℝ) :
    pendulumPeriod L g θ0 = 4 * √(L / g) * ellipticK (sin (θ0 / 2) ^ 2) := rfl

/-- `sin²(θ/2) → 0` within `[0, ∞)` as `θ → 0`. -/
theorem sin_half_sq_tendsto : Tendsto (fun θ : ℝ => sin (θ / 2) ^ 2) (𝓝 0) (𝓝[≥] 0) := by
  apply tendsto_nhdsWithin_iff.2 ⟨_, Eventually.of_forall fun θ => Set.mem_Ici.2 (sq_nonneg _)⟩
  have : Tendsto (fun θ : ℝ => sin (θ / 2) ^ 2) (𝓝 0) (𝓝 (sin (0 / 2) ^ 2)) :=
    (by fun_prop : Continuous fun θ : ℝ => sin (θ / 2) ^ 2).tendsto 0
  simpa using this

/-- **Spec `pendulum-period-large-amplitude`, limit "small amplitude".**
`T(θ₀) → 2π √(L/g)` as `θ₀ → 0`. -/
theorem pendulum_small_amplitude (L g : ℝ) :
    Tendsto (fun θ0 => pendulumPeriod L g θ0) (𝓝 0) (𝓝 (2 * π * √(L / g))) := by
  have := (ellipticK_tendsto_zero.comp sin_half_sq_tendsto).const_mul (4 * √(L / g))
  rw [show 4 * √(L / g) * (π / 2) = 2 * π * √(L / g) by ring] at this
  exact this

/-- `sin²(θ/2)/θ² → 1/4` as `θ → 0`. -/
theorem sin_half_sq_div_sq :
    Tendsto (fun θ : ℝ => sin (θ / 2) ^ 2 / θ ^ 2) (𝓝[≠] 0) (𝓝 (1 / 4)) := by
  have hc : Tendsto (fun θ : ℝ => sinc (θ / 2) ^ 2 / 4) (𝓝 0) (𝓝 (sinc (0 / 2) ^ 2 / 4)) :=
    ((continuous_sinc.comp (continuous_id.div_const 2)).pow 2 |>.div_const 4).tendsto 0
  simp only [zero_div, sinc_zero, one_pow] at hc
  apply (hc.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ' : θ ≠ 0 := hθ
  rw [sinc_of_ne_zero (by simpa using hθ')]
  field_simp
  ring

/-- `sin²(θ/2) > 0` for `0 < |θ| < 2π`; so near `0`, away from `0`, it tends to `0⁺`. -/
theorem sin_half_sq_tendsto_pos :
    Tendsto (fun θ : ℝ => sin (θ / 2) ^ 2) (𝓝[≠] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun θ : ℝ => sin (θ / 2) ^ 2) (𝓝 0) (𝓝 (sin (0 / 2) ^ 2)) :=
      (by fun_prop : Continuous fun θ : ℝ => sin (θ / 2) ^ 2).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0:ℝ) pi_pos)]
      with θ h1 h2
    have hθ : θ ≠ 0 := h1
    have hb : |θ / 2| < π := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h2
      rw [abs_div, abs_two]; linarith [pi_pos]
    have hs : 0 < sinc (θ / 2) := sinc_pos hb
    rw [sinc_of_ne_zero (by simpa using hθ)] at hs
    have : sin (θ / 2) ≠ 0 := by
      intro h; rw [h, zero_div] at hs; exact lt_irrefl _ hs
    exact Set.mem_Ioi.2 (by positivity)

/-- **First correction to the pendulum period.** `(T/T₀ − 1)/θ₀² → 1/16` as `θ₀ → 0`, where
`T₀ = 2π √(L/g)`: `T = T₀ (1 + θ₀²/16 + o(θ₀²))`. -/
theorem pendulum_first_correction {L g : ℝ} (hL : 0 < L) (hg : 0 < g) :
    Tendsto (fun θ0 => (pendulumPeriod L g θ0 / (2 * π * √(L / g)) - 1) / θ0 ^ 2) (𝓝[≠] 0)
      (𝓝 (1 / 16)) := by
  have hK := ellipticK_first_order.comp sin_half_sq_tendsto_pos
  have := (hK.mul sin_half_sq_div_sq).const_mul (2 / π)
  rw [show 2 / π * (π / 8 * (1 / 4)) = 1 / 16 by field_simp; ring] at this
  apply this.congr'
  filter_upwards [sin_half_sq_tendsto_pos.eventually self_mem_nhdsWithin, self_mem_nhdsWithin]
    with θ hm hθ
  have hm' : 0 < sin (θ / 2) ^ 2 := hm
  have hθ' : θ ≠ 0 := hθ
  have hs : 0 < √(L / g) := sqrt_pos.2 (div_pos hL hg)
  simp only [Function.comp, pendulumPeriod_eq]
  generalize sin (θ / 2) ^ 2 = m at hm' ⊢
  field_simp
  ring

/-- The spec's period of the physical pendulum,
`4*sqrt(I/(m*g*d))*integral(1/sqrt(1 - sin(theta0/2)**2*sin(t)**2), t, 0, pi/2)`. -/
def physPendulumPeriod (I m g d θ0 : ℝ) : ℝ :=
  4 * √(I / (m * g * d)) * ∫ t in (0:ℝ)..(π / 2), 1 / √(1 - sin (θ0 / 2) ^ 2 * sin t ^ 2)

/-- **Spec `physical-pendulum-large-amplitude`, limit "small amplitude".** It is the simple
pendulum with equivalent length `I/(m d)` (Huygens' centre of oscillation). -/
theorem physPendulum_small_amplitude (I m g d : ℝ) :
    Tendsto (fun θ0 => physPendulumPeriod I m g d θ0) (𝓝 0)
      (𝓝 (2 * π * √(I / (m * g * d)))) := by
  have := (ellipticK_tendsto_zero.comp sin_half_sq_tendsto).const_mul (4 * √(I / (m * g * d)))
  rw [show 4 * √(I / (m * g * d)) * (π / 2) = 2 * π * √(I / (m * g * d)) by ring] at this
  exact this

-- the statement is kept stable; an unused hypothesis stays in the signature
set_option linter.unusedVariables false in
/-- The physical pendulum is the simple pendulum of length `I/(m d)`. -/
theorem physPendulum_eq_simple (I m g d θ0 : ℝ) (hd : d ≠ 0) (hm : m ≠ 0) :
    physPendulumPeriod I m g d θ0 = pendulumPeriod (I / (m * d)) g θ0 := by
  unfold physPendulumPeriod pendulumPeriod
  congr 3
  rw [div_div, mul_right_comm]

/-! ## `duffing-oscillator-frequency` -/

/-- The spec's frequency
`pi*sqrt(w0^2 + beta*A^2)/`
`(2*integral(1/sqrt(1 - beta*A^2/(2*(w0^2 + beta*A^2))*sin(t)^2), t, 0, pi/2))`. -/
def duffingFreq (w0 β A : ℝ) : ℝ :=
  π * √(w0 ^ 2 + β * A ^ 2) /
    (2 * ∫ t in (0:ℝ)..(π / 2), 1 / √(1 - β * A ^ 2 / (2 * (w0 ^ 2 + β * A ^ 2)) * sin t ^ 2))

/-- **Spec `duffing-oscillator-frequency`, limit "small amplitude".** For `w0, β > 0`,
`(ω(A) − w0 (1 + 3βA²/(8 w0²)))/A² → 0` as `A → 0`: the Lindstedt–Poincaré frequency is
exact to first order in `A²`. -/
theorem duffing_small_amplitude {w0 β : ℝ} (hw : 0 < w0) (hβ : 0 < β) :
    Tendsto (fun A => (duffingFreq w0 β A - w0 * (1 + 3 * β * A ^ 2 / (8 * w0 ^ 2))) / A ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
  set c := β / w0 ^ 2 with hc
  set mA : ℝ → ℝ := fun A => β * A ^ 2 / (2 * (w0 ^ 2 + β * A ^ 2)) with hmA
  -- the parameter tends to 0⁺, and `m/A² → c/2`
  have hm0 : Tendsto mA (𝓝 0) (𝓝 0) := by
    have : Tendsto mA (𝓝 0) (𝓝 (β * 0 ^ 2 / (2 * (w0 ^ 2 + β * 0 ^ 2)))) := by
      apply ContinuousAt.tendsto
      simp only [hmA]
      fun_prop (disch := positivity)
    simpa using this
  have hmpos : Tendsto mA (𝓝[≠] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2 ⟨hm0.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with A hA
    have : A ≠ 0 := hA
    change 0 < β * A ^ 2 / (2 * (w0 ^ 2 + β * A ^ 2))
    positivity
  have hmA2 : Tendsto (fun A => mA A / A ^ 2) (𝓝[≠] 0) (𝓝 (c / 2)) := by
    have : Tendsto (fun A : ℝ => β / (2 * (w0 ^ 2 + β * A ^ 2))) (𝓝 0)
        (𝓝 (β / (2 * (w0 ^ 2 + β * 0 ^ 2)))) := by
      apply ContinuousAt.tendsto
      fun_prop (disch := positivity)
    rw [show β / (2 * (w0 ^ 2 + β * 0 ^ 2)) = c / 2 by rw [hc]; simp; field_simp] at this
    apply (this.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with A hA
    have : A ≠ 0 := hA
    simp only [hmA]; field_simp
  -- K(m) → π/2 and (K(m) − π/2)/m → π/8
  have hK0 : Tendsto (fun A => ellipticK (mA A)) (𝓝[≠] 0) (𝓝 (π / 2)) :=
    ellipticK_tendsto_zero.comp (tendsto_nhdsWithin_mono_right Ioi_subset_Ici_self hmpos)
  have hK1 : Tendsto (fun A => (ellipticK (mA A) - π / 2) / mA A) (𝓝[≠] 0) (𝓝 (π / 8)) :=
    ellipticK_first_order.comp hmpos
  -- the square root: (√(1 + c A²) − 1)/A² → c/2
  have hsq : Tendsto (fun A : ℝ => (√(1 + c * A ^ 2) - 1) / A ^ 2) (𝓝[≠] 0) (𝓝 (c / 2)) := by
    have : Tendsto (fun A : ℝ => c / (√(1 + c * A ^ 2) + 1)) (𝓝 0)
        (𝓝 (c / (√(1 + c * 0 ^ 2) + 1))) := by
      apply ContinuousAt.tendsto
      fun_prop (disch := positivity)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      sqrt_one] at this
    rw [show c / (1 + 1) = c / 2 by ring] at this
    apply (this.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with A hA
    have hA' : A ≠ 0 := hA
    have h1 : 0 ≤ 1 + c * A ^ 2 := by positivity
    have hs : √(1 + c * A ^ 2) ^ 2 = 1 + c * A ^ 2 := sq_sqrt h1
    have hp : 0 < √(1 + c * A ^ 2) + 1 := by positivity
    field_simp
    nlinarith [hs]
  -- assemble: ω/w0 = √(1 + cA²) · (π/2)/K(m)
  have hfin := ((((hsq.const_mul (π / 2)).sub (hK1.mul hmA2)).mul
    (hK0.inv₀ (by positivity))).sub_const (3 * c / 8)).const_mul w0
  have hval : w0 * ((π / 2 * (c / 2) - π / 8 * (c / 2)) * (π / 2)⁻¹ - 3 * c / 8) = 0 := by
    field_simp; ring
  rw [hval] at hfin
  apply hfin.congr'
  filter_upwards [self_mem_nhdsWithin, hmpos.eventually self_mem_nhdsWithin,
    hK0.eventually (lt_mem_nhds (show (0:ℝ) < π / 2 by positivity))] with A hA hm hK
  have hA' : A ≠ 0 := hA
  have hm' : 0 < mA A := hm
  have hK' : 0 < ellipticK (mA A) := hK
  have hw2 : 0 < w0 ^ 2 := by positivity
  have hroot : √(w0 ^ 2 + β * A ^ 2) = w0 * √(1 + c * A ^ 2) := by
    rw [← sqrt_sq hw.le, ← sqrt_mul (by positivity), sqrt_sq hw.le, hc]
    congr 1; field_simp
  change _ = (duffingFreq w0 β A - w0 * (1 + 3 * β * A ^ 2 / (8 * w0 ^ 2))) / A ^ 2
  unfold duffingFreq
  rw [show (∫ t in (0:ℝ)..(π / 2), 1 / √(1 - β * A ^ 2 / (2 * (w0 ^ 2 + β * A ^ 2)) * sin t ^ 2))
    = ellipticK (mA A) from rfl, hroot]
  have hc' : 3 * β * A ^ 2 / (8 * w0 ^ 2) = 3 * c * A ^ 2 / 8 := by rw [hc]; ring
  rw [hc']
  field_simp
  ring

/-! ## `euler-elastica-postbuckling` -/

/-- The spec's load `4*B/L^2*integral(1/sqrt(1 - k^2*sin(t)^2), t, 0, pi/2)^2`. -/
def elasticaLoad (B L k : ℝ) : ℝ :=
  4 * B / L ^ 2 * (∫ t in (0:ℝ)..(π / 2), 1 / √(1 - k ^ 2 * sin t ^ 2)) ^ 2

/-- **Spec `euler-elastica-postbuckling`, limit "onset of buckling (Euler load)".**
`P(k) → π² B/L²` as `k → 0`. -/
theorem elastica_euler_load (B L : ℝ) :
    Tendsto (fun k => elasticaLoad B L k) (𝓝 0) (𝓝 (π ^ 2 * B / L ^ 2)) := by
  have hk : Tendsto (fun k : ℝ => k ^ 2) (𝓝 0) (𝓝[≥] 0) := by
    apply tendsto_nhdsWithin_iff.2 ⟨_, Eventually.of_forall fun k => Set.mem_Ici.2 (sq_nonneg k)⟩
    simpa using ((continuous_pow 2).tendsto (0:ℝ))
  have := ((ellipticK_tendsto_zero.comp hk).pow 2).const_mul (4 * B / L ^ 2)
  rw [show 4 * B / L ^ 2 * (π / 2) ^ 2 = π ^ 2 * B / L ^ 2 by ring] at this
  exact this

/-- **Spec `euler-elastica-postbuckling`, limit "initial post-buckling (Koiter)".** With the
mid-span deflection `δ = k L / K(k²)` (the spec's `delta`),
`(P − (π² B/L²)(1 + π² δ²/(8 L²)))/k² → 0` as `k → 0`. -/
theorem elastica_koiter {B L : ℝ} (hL : L ≠ 0) :
    Tendsto (fun k => (elasticaLoad B L k -
        π ^ 2 * B / L ^ 2 * (1 + π ^ 2 * (k * L / ellipticK (k ^ 2)) ^ 2 / (8 * L ^ 2))) / k ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
  have hk : Tendsto (fun k : ℝ => k ^ 2) (𝓝[≠] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((continuous_pow 2).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k hk
      have : k ≠ 0 := hk
      change 0 < k ^ 2; positivity
  have hK0 : Tendsto (fun k => ellipticK (k ^ 2)) (𝓝[≠] 0) (𝓝 (π / 2)) :=
    ellipticK_tendsto_zero.comp (tendsto_nhdsWithin_mono_right Ioi_subset_Ici_self hk)
  have hK1 : Tendsto (fun k => (ellipticK (k ^ 2) - π / 2) / k ^ 2) (𝓝[≠] 0) (𝓝 (π / 8)) :=
    ellipticK_first_order.comp hk
  -- P − P_E(1 + …) = 4B/L² [ (K − π/2)(K + π/2) − (π²/4)·π² k²/(8 K²)·… ]
  have hlim := ((hK1.mul (hK0.add (tendsto_const_nhds (x := π / 2)))).sub
    ((hK0.pow 2).inv₀ (by positivity) |>.const_mul (π ^ 4 / 32))).const_mul (4 * B / L ^ 2)
  have hval : 4 * B / L ^ 2 * (π / 8 * (π / 2 + π / 2) - π ^ 4 / 32 * ((π / 2) ^ 2)⁻¹) = 0 := by
    field_simp; ring
  rw [hval] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin,
    hK0.eventually (lt_mem_nhds (show (0:ℝ) < π / 2 by positivity))] with k hk hK
  have hk' : k ≠ 0 := hk
  have hK' : 0 < ellipticK (k ^ 2) := hK
  unfold elasticaLoad
  rw [show (∫ t in (0:ℝ)..(π / 2), 1 / √(1 - k ^ 2 * sin t ^ 2)) = ellipticK (k ^ 2) from rfl]
  field_simp
  ring

end Stoodfast.Fields.Mechanics

end

#print axioms Stoodfast.Fields.Mechanics.resonance_peak_spec
#print axioms Stoodfast.Fields.Mechanics.resonancePeak_light_damping
#print axioms Stoodfast.Fields.Mechanics.resonancePeak_edge
#print axioms Stoodfast.Fields.Mechanics.pendulum_small_amplitude
#print axioms Stoodfast.Fields.Mechanics.pendulum_first_correction
#print axioms Stoodfast.Fields.Mechanics.physPendulum_small_amplitude
#print axioms Stoodfast.Fields.Mechanics.duffing_small_amplitude
#print axioms Stoodfast.Fields.Mechanics.elastica_euler_load
#print axioms Stoodfast.Fields.Mechanics.elastica_koiter
