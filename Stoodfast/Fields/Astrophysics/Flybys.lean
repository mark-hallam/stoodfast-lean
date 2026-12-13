/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Fields.Astrophysics.Orbits

/-!
# Fields · astrophysics · the bi-elliptic transfer and the gravity assist

Specs covered: `bi-elliptic-transfer-delta-v`, `gravity-assist-turning-angle`.

## Main results

* `biElliptic_eq_hohmann`: with the intermediate radius equal to the final radius the
  three-burn total is exactly the Hohmann total of `Orbits.lean` (spec `limits[0]`).
* `flyby_chord`: turning a velocity of magnitude `v` through the angle `δ` changes it by a
  vector of length `2 v sin(δ/2)`.
* `flyby_eccentricity`: for a hyperbola with `r_p = a(e − 1)` and `v∞² = μ/a`,
  `e = 1 + r_p v∞²/μ`.
* `flyby_dv`: with `sin(δ/2) = 1/e`, the velocity change `2 v∞ sin(δ/2)` is the spec's
  `2 v∞/(1 + r_p v∞²/μ)`.
* `flybyDv_le_reversal`, `flybyDv_le_impulse`: it is at most `2 v∞` (full reversal) and at
  most the impulse-approximation value `2μ/(r_p v∞)`.

## Assumptions

Impulsive burns between coplanar circular orbits (the bi-elliptic expression is taken as the
definition; the Hohmann expression it reduces to is derived in `Orbits.lean`); a Keplerian
hyperbola about the planet with the standard relations `r_p = a(e − 1)`, `v∞² = μ/a` and
asymptote half-angle `sin(δ/2) = 1/e`, taken as hypotheses.

## Not proved

The vis-viva derivation of the three bi-elliptic burns; the bi-parabolic limit; the hyperbola
geometry behind `sin(δ/2) = 1/e`.
-/

noncomputable section

namespace Stoodfast.Fields.Astrophysics.Flybys

open Real

/-! ## Bi-elliptic transfer -/

/-- The spec's total `Δv` of the three-burn bi-elliptic transfer. -/
def biElliptic (mu r1 r2 rb : ℝ) : ℝ :=
  √(mu / r1) * (√(2 * rb / (r1 + rb)) - 1) +
    √(2 * mu / rb) * (√(r2 / (r2 + rb)) - √(r1 / (r1 + rb))) +
    √(mu / r2) * (√(2 * rb / (r2 + rb)) - 1)

/-- **Reduction to Hohmann** (spec `limits[0]`): with `r_b = r₂` the third burn vanishes and
the total is exactly the Hohmann transfer's. -/
theorem biElliptic_eq_hohmann {G M r1 r2 : ℝ} (hGM : 0 < G * M) (h1 : 0 < r1) (h2 : 0 < r2) :
    biElliptic (G * M) r1 r2 r2 = hohmannDV G M r1 r2 := by
  have hW : √(2 * r2 / (r2 + r2)) = 1 := by
    rw [show 2 * r2 / (r2 + r2) = 1 by field_simp; ring, sqrt_one]
  have hXY : √(2 * (G * M) / r2) * √(r2 / (r2 + r2)) = √(G * M / r2) := by
    rw [← sqrt_mul (by positivity)]
    congr 1
    field_simp
    ring
  have hXZ : √(2 * (G * M) / r2) * √(r1 / (r1 + r2)) =
      √(G * M / r2) * √(2 * r1 / (r1 + r2)) := by
    rw [← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]
    congr 1
    field_simp
  rw [biElliptic, hohmannDV, hW]
  linear_combination hXY - hXZ

/-! ## Gravity assist -/

/-- The spec's flyby velocity change `2 v∞/(1 + r_p v∞²/μ)`. -/
def flybyDv (v rp mu : ℝ) : ℝ := 2 * v / (1 + rp * v ^ 2 / mu)

/-- **Chord of the turn.** A planar velocity `(v, 0)` turned through `δ` to
`(v cos δ, v sin δ)` changes by a vector of squared length `(2 v sin(δ/2))²`. -/
theorem flyby_chord (v δ : ℝ) :
    (v * cos δ - v) ^ 2 + (v * sin δ) ^ 2 = (2 * v * sin (δ / 2)) ^ 2 := by
  have h := sin_sq_eq_half_sub (δ / 2)
  rw [show 2 * (δ / 2) = δ by ring] at h
  linear_combination v ^ 2 * sin_sq_add_cos_sq δ - 4 * v ^ 2 * h

/-- **Eccentricity of the flyby hyperbola.** From `r_p = a(e − 1)` and `v∞² = μ/a`. -/
theorem flyby_eccentricity {v rp mu a e : ℝ} (ha : a ≠ 0) (hmu : mu ≠ 0)
    (hrp : rp = a * (e - 1)) (hv : v ^ 2 = mu / a) : e = 1 + rp * v ^ 2 / mu := by
  rw [hrp, hv]
  field_simp
  ring

/-- **Derived.** With the hyperbola relations and the turn half-angle `sin(δ/2) = 1/e`, the
velocity change `2 v∞ sin(δ/2)` is the spec's expression. -/
theorem flyby_dv {v rp mu a e δ : ℝ} (ha : a ≠ 0) (hmu : mu ≠ 0)
    (hrp : rp = a * (e - 1)) (hv : v ^ 2 = mu / a) (hδ : sin (δ / 2) = 1 / e) :
    2 * v * sin (δ / 2) = flybyDv v rp mu := by
  rw [hδ, flybyDv, ← flyby_eccentricity ha hmu hrp hv]
  ring

/-- **Slow close flyby** (spec `limits[1]`) as a bound: the change never exceeds the full
reversal `2 v∞`. -/
theorem flybyDv_le_reversal {v rp mu : ℝ} (hv : 0 ≤ v) (hrp : 0 ≤ rp) (hmu : 0 < mu) :
    flybyDv v rp mu ≤ 2 * v := by
  have h : 0 ≤ rp * v ^ 2 / mu := by positivity
  rw [flybyDv, div_le_iff₀ (by linarith)]
  nlinarith

/-- **Fast or distant flyby** (spec `limits[0]`) as a bound: the change never exceeds the
impulse-approximation value `2μ/(r_p v∞)`. -/
theorem flybyDv_le_impulse {v rp mu : ℝ} (hv : 0 < v) (hrp : 0 < rp) (hmu : 0 < mu) :
    flybyDv v rp mu ≤ 2 * mu / (rp * v) := by
  have h : 0 < rp * v ^ 2 / mu := by positivity
  have e : 2 * mu / (rp * v) = 2 * v / (rp * v ^ 2 / mu) := by
    field_simp
  rw [e, flybyDv]
  exact div_le_div_of_nonneg_left (by positivity) h (by linarith)

end Stoodfast.Fields.Astrophysics.Flybys

end

#print axioms Stoodfast.Fields.Astrophysics.Flybys.biElliptic_eq_hohmann
#print axioms Stoodfast.Fields.Astrophysics.Flybys.flyby_chord
#print axioms Stoodfast.Fields.Astrophysics.Flybys.flyby_dv
#print axioms Stoodfast.Fields.Astrophysics.Flybys.flybyDv_le_impulse
