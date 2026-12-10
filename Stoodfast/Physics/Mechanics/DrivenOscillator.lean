/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Mechanics.Newton

/-!
# The damped, harmonically driven oscillator: steady state and resonance peak

**What this file says.** A mass `m` on a spring `k` with viscous damping `c`, pushed by a
force `F₀ cos(Ω t)`, obeys `m ẍ = −k x − c ẋ + F₀ cos(Ω t)`. It has the steady (periodic)
motion `x(t) = A cos Ωt + B sin Ωt` with

  `A = F₀ (k − mΩ²)/D`, `B = F₀ c Ω / D`, `D = (k − mΩ²)² + (cΩ)²`,

whose amplitude is `F₀/√D`. In the dimensionless variables `ω₀ = √(k/m)`, `r = Ω/ω₀`,
`ζ = c/(2√(k m))` this is `(F₀/k) / √((1 − r²)² + (2ζr)²)`. For `ζ < 1/√2` the amplitude
ratio is largest at `r² = 1 − 2ζ²`.

**The model.** `NewtonSecondLaw` (from `Newton.lean`) with the force `drivenForce`
(Lord Rayleigh, *The Theory of Sound*, vol. 1 (1877), §46, to check; Landau & Lifshitz,
*Mechanics*, 3rd ed., §26, eqs. (26.1)–(26.6), to check).

## Main results

* `driven_steady_solves`: the steady motion obeys Newton's law at every time (`D > 0`).
* `driven_amplitude_sq`: `A² + B² = F₀²/D`.
* `D_normalised`: `D = k² ((1 − r²)² + (2ζr)²)` in the dimensionless variables.
* `resonance_complete_square`: `(1 − s)² + (2ζ)² s = (s − (1 − 2ζ²))² + 4ζ²(1 − ζ²)` for
  every `s`, so the left side is at least `4ζ²(1 − ζ²)`, with equality at `s = 1 − 2ζ²`.
* `resonance_max`: for `0 < ζ < 1/√2` the amplitude ratio `1/√((1 − r²)² + (2ζ r)²)` is
  largest at `r² = 1 − 2ζ²`.

## Not proved

That every solution approaches the steady one (the transient decays); the
behaviour for `ζ ≥ 1/√2` beyond the inequality above.
-/

noncomputable section

namespace Stoodfast.Physics.Mechanics

open Real Set

/-- Spring, viscous damping and harmonic drive: `F = −k x − c v + F₀ cos(Ω t)`
(Landau & Lifshitz, *Mechanics*, §26, eq. (26.1); number to check). -/
def drivenForce (k c F0 Ω : ℝ) : ℝ → ℝ → ℝ → ℝ := fun t x v => -(k * x) - c * v + F0 * cos (Ω * t)

/-- `D = (k − mΩ²)² + (cΩ)²`. -/
def drivenD (m k c Ω : ℝ) : ℝ := (k - m * Ω ^ 2) ^ 2 + (c * Ω) ^ 2

/-- Cosine coefficient of the steady motion. -/
def drivenA (m k c F0 Ω : ℝ) : ℝ := F0 * (k - m * Ω ^ 2) / drivenD m k c Ω

/-- Sine coefficient of the steady motion. -/
def drivenB (m k c F0 Ω : ℝ) : ℝ := F0 * (c * Ω) / drivenD m k c Ω

/-- **The steady state solves the driven equation.** If `D ≠ 0` the motion
`A cos Ωt + B sin Ωt` obeys `m ẍ = −k x − c ẋ + F₀ cos Ωt` at every time. -/
theorem driven_steady_solves {m k c F0 Ω : ℝ} (hD : drivenD m k c Ω ≠ 0) :
    NewtonSecondLaw m (drivenForce k c F0 Ω)
      (fun t => drivenA m k c F0 Ω * cos (Ω * t) + drivenB m k c F0 Ω * sin (Ω * t))
      (fun t => -(drivenA m k c F0 Ω * Ω) * sin (Ω * t) + drivenB m k c F0 Ω * Ω * cos (Ω * t))
      (fun t => -(Ω ^ 2) * (drivenA m k c F0 Ω * cos (Ω * t) + drivenB m k c F0 Ω * sin (Ω * t)))
      univ := by
  intro t _
  refine ⟨hasDerivAt_cos_sin Ω _ _ t, ?_, ?_⟩
  · have h := hasDerivAt_cos_sin Ω (drivenB m k c F0 Ω * Ω) (-(drivenA m k c F0 Ω * Ω)) t
    have e : (fun t => -(drivenA m k c F0 Ω * Ω) * sin (Ω * t) +
        drivenB m k c F0 Ω * Ω * cos (Ω * t)) = fun s => drivenB m k c F0 Ω * Ω * cos (Ω * s) +
        -(drivenA m k c F0 Ω * Ω) * sin (Ω * s) := by funext s; ring
    rw [e]; convert h using 1; ring
  · have hA : (k - m * Ω ^ 2) * drivenA m k c F0 Ω + c * Ω * drivenB m k c F0 Ω = F0 := by
      simp only [drivenA, drivenB]; field_simp; unfold drivenD; ring
    have hB : (k - m * Ω ^ 2) * drivenB m k c F0 Ω - c * Ω * drivenA m k c F0 Ω = 0 := by
      simp only [drivenA, drivenB]; field_simp; ring
    simp only [drivenForce]
    linear_combination cos (Ω * t) * hA + sin (Ω * t) * hB

/-- **Amplitude.** `A² + B² = F₀²/D`. -/
theorem driven_amplitude_sq {m k c F0 Ω : ℝ} (hD : drivenD m k c Ω ≠ 0) :
    drivenA m k c F0 Ω ^ 2 + drivenB m k c F0 Ω ^ 2 = F0 ^ 2 / drivenD m k c Ω := by
  unfold drivenA drivenB
  field_simp
  unfold drivenD
  ring

/-- **Dimensionless form.** With `ω₀ = √(k/m)`, `r = Ω/ω₀` and `ζ = c/(2√(k m))`,
`D = k² ((1 − r²)² + (2ζr)²)`. -/
theorem D_normalised {m k c Ω : ℝ} (hm : 0 < m) (hk : 0 < k) :
    drivenD m k c Ω =
      k ^ 2 * ((1 - (Ω / √(k / m)) ^ 2) ^ 2 + (2 * (c / (2 * √(k * m))) * (Ω / √(k / m))) ^ 2) := by
  have h1 : √(k / m) ^ 2 = k / m := sq_sqrt (div_pos hk hm).le
  have h2 : √(k * m) ^ 2 = k * m := sq_sqrt (mul_pos hk hm).le
  have s1 : √(k / m) ≠ 0 := (sqrt_pos.2 (div_pos hk hm)).ne'
  have s2 : √(k * m) ≠ 0 := (sqrt_pos.2 (mul_pos hk hm)).ne'
  unfold drivenD
  simp only [div_pow, mul_pow, h1, h2]
  field_simp

/-- **Where the resonance peak is.** For every `s` (standing for `r²`),
`(1 − s)² + (2ζ)² s = (s − (1 − 2ζ²))² + 4ζ²(1 − ζ²)`; hence the denominator of the
amplitude ratio is smallest, and the ratio largest, at `s = 1 − 2ζ²`. -/
theorem resonance_complete_square (ζ s : ℝ) :
    (1 - s) ^ 2 + (2 * ζ) ^ 2 * s = (s - (1 - 2 * ζ ^ 2)) ^ 2 + 4 * ζ ^ 2 * (1 - ζ ^ 2) := by
  ring

/-- The amplitude ratio `1/√((1 − r²)² + (2ζr)²)`. -/
def ampRatio (ζ r : ℝ) : ℝ := 1 / √((1 - r ^ 2) ^ 2 + (2 * ζ * r) ^ 2)

/-- **The resonance peak is the maximum.** For `0 < ζ < 1/√2` the amplitude ratio at
`r* = √(1 − 2ζ²)` is at least its value at every other `r`. -/
theorem resonance_max {ζ : ℝ} (hζ : 0 < ζ) (hζ' : 2 * ζ ^ 2 < 1) (r : ℝ) :
    ampRatio ζ r ≤ ampRatio ζ (√(1 - 2 * ζ ^ 2)) := by
  have hs : √(1 - 2 * ζ ^ 2) ^ 2 = 1 - 2 * ζ ^ 2 := sq_sqrt (by linarith)
  unfold ampRatio
  have e1 : (1 - r ^ 2) ^ 2 + (2 * ζ * r) ^ 2 =
      (r ^ 2 - (1 - 2 * ζ ^ 2)) ^ 2 + 4 * ζ ^ 2 * (1 - ζ ^ 2) := by ring
  have e2 : (1 - √(1 - 2 * ζ ^ 2) ^ 2) ^ 2 + (2 * ζ * √(1 - 2 * ζ ^ 2)) ^ 2 =
      4 * ζ ^ 2 * (1 - ζ ^ 2) := by rw [mul_pow, hs]; ring
  rw [e1, e2]
  have hpos : 0 < 4 * ζ ^ 2 * (1 - ζ ^ 2) := by
    have : ζ ^ 2 < 1 := by nlinarith
    have : 0 < 1 - ζ ^ 2 := by linarith
    positivity
  apply one_div_le_one_div_of_le (sqrt_pos.2 hpos)
  apply sqrt_le_sqrt
  nlinarith [sq_nonneg (r ^ 2 - (1 - 2 * ζ ^ 2))]

end Stoodfast.Physics.Mechanics

end

#print axioms Stoodfast.Physics.Mechanics.driven_steady_solves
#print axioms Stoodfast.Physics.Mechanics.driven_amplitude_sq
#print axioms Stoodfast.Physics.Mechanics.D_normalised
#print axioms Stoodfast.Physics.Mechanics.resonance_max
