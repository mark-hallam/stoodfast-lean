/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · mechanics · four closed forms derived from their defining equations

Each formula below is the solution of an algebraic equation that states the mechanics; the
equation is the hypothesis and the spec's closed form is the conclusion.

## Main results

* `dampingRatio_derived`, `dampingRatio_inverse`, `dampingRatio_range` (spec
  `log-decrement-damping-ratio`): `δ = 2π ζ/√(1 − ζ²)` with `0 ≤ ζ < 1` holds if and only if
  `ζ = δ/√(4π² + δ²)`; the result always lies in `[0, 1)`.
* `impactFactor_derived`, `impactFactor_sudden` (spec `dynamic-impact-load-factor`): the energy
  balance `W (h + δ) = k δ²/2` with `W = k δ_st` forces `δ/δ_st = 1 + √(1 + 2h/δ_st)`; the
  factor is exactly 2 for `h = 0` (spec `limits[0]`).
* `lowerMode_characteristic`, `lowerMode_heavyLowerBob` (spec `double-pendulum-normal-modes`):
  the spec's frequency satisfies the characteristic equation
  `(m₁ + m₂)(g − l₁ ω²)(g − l₂ ω²) − m₂ l₁ l₂ ω⁴ = 0` of the linearised double pendulum; for
  `m₁ = 0` it is exactly `√(g/(l₁ + l₂))` (spec `limits[0]`).
* `pistonPosition_derived`, `pistonPosition_tdc`, `pistonPosition_bdc` (spec
  `slider-crank-piston-position`): the rigid-rod constraint forces the spec's displacement; it
  is `0` at top dead centre and `2r` at bottom dead centre.

## Assumptions

Damping: free decay of a viscously damped oscillator, for which the logarithmic decrement is
`δ = 2π ζ/√(1 − ζ²)` (standard; S. S. Rao, *Mechanical Vibrations*, to check the section).
Impact: massless linear structure, no energy lost at impact. Double pendulum: the linearised
equations of motion `(m₁ + m₂) l₁ θ₁'' + m₂ l₂ θ₂'' + (m₁ + m₂) g θ₁ = 0`,
`l₁ θ₁'' + l₂ θ₂'' + g θ₂ = 0` (Landau and Lifshitz, *Mechanics*, §23, to check), whose
normal-mode determinant is the characteristic equation above. Slider-crank: in-line mechanism,
rigid rod of length `L`, crank pin at `(r cos θ, r sin θ)`.

## Not proved

That the spec's double-pendulum root is the lower of the two roots; the linearisation itself;
the light-damping and high-drop expansions; the small-angle expansion of the piston position.
-/

noncomputable section

namespace Stoodfast.Fields.Mechanics.ExactInversions

open Real

/-! ## Damping ratio from the logarithmic decrement -/

/-- Damping ratio `ζ = δ/√(4π² + δ²)`. -/
def dampingRatio (δ : ℝ) : ℝ := δ / √(4 * π ^ 2 + δ ^ 2)

/-- **Derived.** If `0 ≤ ζ < 1` and the logarithmic decrement is `δ = 2π ζ/√(1 − ζ²)`, then
`ζ = δ/√(4π² + δ²)`. -/
theorem dampingRatio_derived {ζ δ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ < 1)
    (hδ : δ = 2 * π * ζ / √(1 - ζ ^ 2)) : ζ = dampingRatio δ := by
  have hpos : 0 < 1 - ζ ^ 2 := by nlinarith
  have hs : 0 < √(1 - ζ ^ 2) := Real.sqrt_pos.mpr hpos
  have hs2 : √(1 - ζ ^ 2) ^ 2 = 1 - ζ ^ 2 := Real.sq_sqrt hpos.le
  have hδ2 : δ ^ 2 * √(1 - ζ ^ 2) ^ 2 = (2 * π * ζ) ^ 2 := by
    rw [hδ, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hs.ne')]
  have key : 4 * π ^ 2 + δ ^ 2 = (2 * π / √(1 - ζ ^ 2)) ^ 2 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 hs.ne')]
    linear_combination hδ2 + (4 * π ^ 2) * hs2
  unfold dampingRatio
  rw [key, Real.sqrt_sq (by positivity), hδ]
  field_simp

/-- **Converse.** For every `δ` the spec's `ζ` reproduces the decrement:
`2π ζ/√(1 − ζ²) = δ`. -/
theorem dampingRatio_inverse (δ : ℝ) :
    2 * π * dampingRatio δ / √(1 - dampingRatio δ ^ 2) = δ := by
  have hD : 0 < √(4 * π ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hD2 : √(4 * π ^ 2 + δ ^ 2) ^ 2 = 4 * π ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
  have e : 1 - dampingRatio δ ^ 2 = (2 * π / √(4 * π ^ 2 + δ ^ 2)) ^ 2 := by
    unfold dampingRatio
    rw [div_pow, div_pow, eq_div_iff (pow_ne_zero 2 hD.ne'), sub_mul,
      div_mul_cancel₀ _ (pow_ne_zero 2 hD.ne')]
    linear_combination hD2
  rw [e, Real.sqrt_sq (by positivity)]
  unfold dampingRatio
  field_simp

/-- The damping ratio obtained from a non-negative decrement lies in `[0, 1)`: the motion is
underdamped. -/
theorem dampingRatio_range {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ dampingRatio δ ∧ dampingRatio δ < 1 := by
  have hD : 0 < √(4 * π ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  unfold dampingRatio
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hD, Real.lt_sqrt hδ]
  nlinarith [pi_pos]

/-! ## Impact factor of a dropped mass -/

/-- Impact factor `n = 1 + √(1 + 2h/δ_st)`. -/
def impactFactor (h δst : ℝ) : ℝ := 1 + √(1 + 2 * h / δst)

/-- **Derived from energy conservation.** A weight `W = k δ_st` falls through `h` and
compresses a linear structure of stiffness `k` by `δ > 0` at the lowest point:
`W (h + δ) = k δ²/2`. Then `δ/δ_st` is the spec's impact factor. -/
theorem impactFactor_derived {k h δst δ : ℝ} (hk : 0 < k) (hst : 0 < δst) (hh : 0 ≤ h)
    (hδ : 0 < δ) (hen : k * δst * (h + δ) = k * δ ^ 2 / 2) :
    δ / δst = impactFactor h δst := by
  have h2 : δst * (h + δ) = δ ^ 2 / 2 :=
    mul_left_cancel₀ hk.ne' (by linear_combination hen)
  have hsq : (δ / δst - 1) ^ 2 = 1 + 2 * h / δst := by
    field_simp
    linear_combination (-2 : ℝ) * h2
  have hn : 0 < δ / δst := by positivity
  have hd : 0 ≤ 2 * h / δst := by positivity
  have hge : 0 ≤ δ / δst - 1 := by
    by_contra hlt
    rw [not_le] at hlt
    nlinarith
  unfold impactFactor
  rw [← hsq, Real.sqrt_sq hge]
  ring

/-- Suddenly applied load (spec `limits[0]`): for zero drop height the factor is exactly 2. -/
theorem impactFactor_sudden (δst : ℝ) : impactFactor 0 δst = 2 := by
  unfold impactFactor
  rw [mul_zero, zero_div, add_zero, Real.sqrt_one]
  norm_num

/-! ## Double pendulum, lower normal mode -/

/-- Lower normal-mode angular frequency
`ω = √(2g/((l₁ + l₂) + √((l₁ + l₂)² − 4 m₁ l₁ l₂/(m₁ + m₂))))`. -/
def lowerMode (m1 m2 l1 l2 g : ℝ) : ℝ :=
  √(2 * g / ((l1 + l2) + √((l1 + l2) ^ 2 - 4 * m1 * l1 * l2 / (m1 + m2))))

/-- The quantity under the inner square root is never negative for positive data. -/
lemma disc_nonneg {m1 m2 l1 l2 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) :
    0 ≤ (l1 + l2) ^ 2 - 4 * m1 * l1 * l2 / (m1 + m2) := by
  have hM : 0 < m1 + m2 := by positivity
  rw [sub_nonneg, div_le_iff₀ hM]
  nlinarith [mul_nonneg hm1.le (sq_nonneg (l1 - l2)), mul_nonneg hm2.le (sq_nonneg (l1 + l2))]

/-- **The spec's frequency is a normal-mode frequency**: it satisfies the characteristic
equation `(m₁ + m₂)(g − l₁ ω²)(g − l₂ ω²) − m₂ l₁ l₂ ω⁴ = 0` of the linearised double
pendulum. -/
theorem lowerMode_characteristic {m1 m2 l1 l2 g : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2)
    (hl1 : 0 < l1) (hl2 : 0 < l2) (hg : 0 < g) :
    (m1 + m2) * (g - l1 * lowerMode m1 m2 l1 l2 g ^ 2) * (g - l2 * lowerMode m1 m2 l1 l2 g ^ 2)
      - m2 * l1 * l2 * lowerMode m1 m2 l1 l2 g ^ 4 = 0 := by
  have hM : 0 < m1 + m2 := by positivity
  set S : ℝ := √((l1 + l2) ^ 2 - 4 * m1 * l1 * l2 / (m1 + m2)) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hS2 : (m1 + m2) * S ^ 2 = (m1 + m2) * (l1 + l2) ^ 2 - 4 * m1 * l1 * l2 := by
    rw [hS, Real.sq_sqrt (disc_nonneg hm1 hm2)]
    field_simp
  have ht : 0 < l1 + l2 + S := by positivity
  have hw : lowerMode m1 m2 l1 l2 g ^ 2 = 2 * g / (l1 + l2 + S) := by
    unfold lowerMode
    rw [Real.sq_sqrt (by positivity)]
  have h4 : lowerMode m1 m2 l1 l2 g ^ 4 = (lowerMode m1 m2 l1 l2 g ^ 2) ^ 2 := by ring
  rw [h4, hw]
  field_simp
  linear_combination (g ^ 2) * hS2

/-- Heavy lower bob (the end `m₁ = 0` of spec `limits[0]`): the frequency is exactly that of a
single pendulum of length `l₁ + l₂`. -/
theorem lowerMode_heavyLowerBob {m2 l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) (g : ℝ) :
    lowerMode 0 m2 l1 l2 g = √(g / (l1 + l2)) := by
  unfold lowerMode
  rw [show (l1 + l2) ^ 2 - 4 * 0 * l1 * l2 / (0 + m2) = (l1 + l2) ^ 2 by simp,
    Real.sqrt_sq (by positivity)]
  congr 1
  field_simp
  ring

/-! ## Slider-crank piston position -/

/-- Piston displacement from top dead centre,
`s = r (1 − cos θ) + L − √(L² − r² sin² θ)`. -/
def pistonPosition (r L θ : ℝ) : ℝ := r * (1 - cos θ) + L - √(L ^ 2 - r ^ 2 * sin θ ^ 2)

/-- **Derived from the rigid rod.** With the crank pin at `(r cos θ, r sin θ)` and the piston
pin on the cylinder axis at `x_p ≥ r cos θ`, a rod of length `L` requires
`(x_p − r cos θ)² + (r sin θ)² = L²`. The displacement from top dead centre, `(r + L) − x_p`,
is then the spec's formula. -/
theorem pistonPosition_derived {r L θ xp : ℝ} (hx : r * cos θ ≤ xp)
    (hrod : (xp - r * cos θ) ^ 2 + (r * sin θ) ^ 2 = L ^ 2) :
    (r + L) - xp = pistonPosition r L θ := by
  unfold pistonPosition
  rw [show L ^ 2 - r ^ 2 * sin θ ^ 2 = (xp - r * cos θ) ^ 2 by rw [← hrod]; ring,
    Real.sqrt_sq (by linarith)]
  ring

/-- Top dead centre: `s = 0` at `θ = 0`. -/
theorem pistonPosition_tdc (r : ℝ) {L : ℝ} (hL : 0 ≤ L) : pistonPosition r L 0 = 0 := by
  unfold pistonPosition
  rw [cos_zero, sin_zero, show L ^ 2 - r ^ 2 * 0 ^ 2 = L ^ 2 by ring, Real.sqrt_sq hL]
  ring

/-- Bottom dead centre: `s = 2r` (the stroke) at `θ = π`. -/
theorem pistonPosition_bdc (r : ℝ) {L : ℝ} (hL : 0 ≤ L) : pistonPosition r L π = 2 * r := by
  unfold pistonPosition
  rw [cos_pi, sin_pi, show L ^ 2 - r ^ 2 * 0 ^ 2 = L ^ 2 by ring, Real.sqrt_sq hL]
  ring

end Stoodfast.Fields.Mechanics.ExactInversions

#print axioms Stoodfast.Fields.Mechanics.ExactInversions.dampingRatio_derived
#print axioms Stoodfast.Fields.Mechanics.ExactInversions.dampingRatio_inverse
#print axioms Stoodfast.Fields.Mechanics.ExactInversions.dampingRatio_range
#print axioms Stoodfast.Fields.Mechanics.ExactInversions.impactFactor_derived
#print axioms Stoodfast.Fields.Mechanics.ExactInversions.lowerMode_characteristic
#print axioms Stoodfast.Fields.Mechanics.ExactInversions.lowerMode_heavyLowerBob
#print axioms Stoodfast.Fields.Mechanics.ExactInversions.pistonPosition_derived
#print axioms Stoodfast.Fields.Mechanics.ExactInversions.pistonPosition_bdc
