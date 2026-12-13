/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · electromagnetism · closed-form fields of finite straight and circular sources

Four textbook closed forms that all contain the factor `x/√(x² + R²)` (the sine of the angle
subtended by an end of the source): the on-axis field of a uniformly charged disk, the on-axis
field of a uniformly magnetised cylinder, the field of a finite straight wire and the field of
a finite line charge (D. J. Griffiths, *Introduction to Electrodynamics*, 4th ed., chapters 2
and 5, to check). The closed forms are taken as definitions; their stated limits are proved.

## Main results

No `sorry`, no new axioms.
* `tendsto_div_sqrt_sq_add`: `x/√(x² + R²) → 1` as `x → ∞`.
* `diskField_wide`: charged disk, `R → ∞`: `E → σ/(2ε₀)` (the infinite sheet).
* `diskField_far`: charged disk, `z → ∞`: `E/(σR²/(4ε₀z²)) → 1` (the point charge).
* `magnetField_long_rod`, `magnetField_pole_face`: cylindrical magnet, `L → ∞`:
  `B → (B_r/2)(1 − z/√(z² + R²))`, which is `B_r/2` on the pole face `z = 0`.
* `wireField_infinite`: finite wire, both ends to infinity: `B → μ₀I/(2πρ)`.
* `wireField_semi_infinite`: one end at the foot, the other to infinity: `B → μ₀I/(4πρ)`.
* `lineChargeField_arctan`: with end angles `θᵢ = arctan(lᵢ/r)` the line-charge field is
  `λ/(4πε₀r)·(l₁/√(l₁² + r²) + l₂/√(l₂² + r²))`.
* `lineChargeField_infinite`, `lineChargeField_semi_infinite`: the values at right-angle ends.

## Assumptions

The four closed forms (statics, uniform charge, magnetisation or current, field point on the
axis or on a perpendicular through the source) are definitions here.

## Not proved

The Coulomb and Biot–Savart integrals that give the closed forms; the far-field (dipole) and
thin-disk limits of the magnet; the short-wire and short-line limits.
-/

noncomputable section

namespace Stoodfast.Fields.Electromagnetism.AxialFields

open Real Filter Topology

/-- For `x > 0`, `x/√(x² + R²) = 1/√(1 + R²/x²)`. -/
lemma div_sqrt_sq_add_eq {x : ℝ} (hx : 0 < x) (R : ℝ) :
    x / √(x ^ 2 + R ^ 2) = 1 / √(1 + R ^ 2 / x ^ 2) := by
  have h : x ^ 2 + R ^ 2 = x ^ 2 * (1 + R ^ 2 / x ^ 2) := by field_simp
  have hpos : 0 < √(1 + R ^ 2 / x ^ 2) := sqrt_pos.2 (by positivity)
  rw [h, sqrt_mul (sq_nonneg x), sqrt_sq hx.le]
  field_simp

/-- `x/√(x² + R²) → 1` as `x → ∞`: seen from far along the line, the end subtends a right
angle. -/
theorem tendsto_div_sqrt_sq_add (R : ℝ) :
    Tendsto (fun x : ℝ => x / √(x ^ 2 + R ^ 2)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun x : ℝ => R ^ 2 / x ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have h1 : Tendsto (fun x : ℝ => 1 / √(1 + R ^ 2 / x ^ 2)) atTop (𝓝 (1 / √(1 + 0))) :=
    tendsto_const_nhds.div ((tendsto_const_nhds.add h0).sqrt) (by simp)
  simp only [add_zero, sqrt_one, div_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact (div_sqrt_sq_add_eq hx R).symm

/-- `z/√(z² + R²) → 0` as `R → ∞`. -/
theorem tendsto_div_sqrt_sq_add_radius (z : ℝ) :
    Tendsto (fun R : ℝ => z / √(z ^ 2 + R ^ 2)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp ?_)
  exact tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)

/-! ## Uniformly charged disk (spec `charged-disk-axial-field`) -/

/-- On-axis field of a uniformly charged disk: `E = σ/(2ε₀)·(1 − z/√(z² + R²))`. -/
def diskField (σ ε0 z R : ℝ) : ℝ := σ / (2 * ε0) * (1 - z / √(z ^ 2 + R ^ 2))

/-- Wide disk (spec `limits[0]`): `E → σ/(2ε₀)` as `R → ∞`, the infinite-sheet field. -/
theorem diskField_wide (σ ε0 z : ℝ) :
    Tendsto (fun R => diskField σ ε0 z R) atTop (𝓝 (σ / (2 * ε0))) := by
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_div_sqrt_sq_add_radius z)).const_mul
    (σ / (2 * ε0))
  simpa [diskField] using h

/-- For `z > 0`: `1 − z/√(z² + R²) = R²/(√(z² + R²)·(√(z² + R²) + z))`. -/
lemma one_sub_div_sqrt {z : ℝ} (hz : 0 < z) (R : ℝ) :
    1 - z / √(z ^ 2 + R ^ 2) = R ^ 2 / (√(z ^ 2 + R ^ 2) * (√(z ^ 2 + R ^ 2) + z)) := by
  have hs : 0 < √(z ^ 2 + R ^ 2) := sqrt_pos.2 (by positivity)
  have hsq : √(z ^ 2 + R ^ 2) ^ 2 = z ^ 2 + R ^ 2 := sq_sqrt (by positivity)
  have h2 : √(z ^ 2 + R ^ 2) + z ≠ 0 := by positivity
  field_simp
  linear_combination hsq

/-- Far field (spec `limits[1]`): as `z → ∞` the disk field over the point-charge form
`σR²/(4ε₀z²)` (total charge `πR²σ`) tends to one. -/
theorem diskField_far {σ ε0 R : ℝ} (hσ : σ ≠ 0) (hε : ε0 ≠ 0) (hR : R ≠ 0) :
    Tendsto (fun z => diskField σ ε0 z R / (σ * R ^ 2 / (4 * ε0 * z ^ 2))) atTop (𝓝 1) := by
  have hu := tendsto_div_sqrt_sq_add R
  have h : Tendsto (fun z : ℝ => 2 * (z / √(z ^ 2 + R ^ 2)) ^ 2 / (1 + z / √(z ^ 2 + R ^ 2)))
      atTop (𝓝 (2 * 1 ^ 2 / (1 + 1))) :=
    ((hu.pow 2).const_mul 2).div (tendsto_const_nhds.add hu) (by norm_num)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with z hz
  have hs : 0 < √(z ^ 2 + R ^ 2) := sqrt_pos.2 (by positivity)
  have h2 : √(z ^ 2 + R ^ 2) + z ≠ 0 := by positivity
  rw [diskField, one_sub_div_sqrt hz R]
  field_simp
  norm_num

/-! ## Cylindrical permanent magnet (spec `cylindrical-magnet-axial-field`) -/

/-- On-axis flux density at distance `z` from the pole face of a uniformly magnetised cylinder
of length `L`, radius `R`, remanence `B_r`:
`B = (B_r/2)·((z + L)/√((z + L)² + R²) − z/√(z² + R²))`. -/
def magnetField (z L R Br : ℝ) : ℝ :=
  Br / 2 * ((z + L) / √((z + L) ^ 2 + R ^ 2) - z / √(z ^ 2 + R ^ 2))

/-- Very long rod: as `L → ∞`, `B → (B_r/2)·(1 − z/√(z² + R²))`. -/
theorem magnetField_long_rod (z R Br : ℝ) :
    Tendsto (fun L => magnetField z L R Br) atTop
      (𝓝 (Br / 2 * (1 - z / √(z ^ 2 + R ^ 2)))) := by
  have h1 : Tendsto (fun L : ℝ => (z + L) / √((z + L) ^ 2 + R ^ 2)) atTop (𝓝 1) :=
    (tendsto_div_sqrt_sq_add R).comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  exact (h1.sub tendsto_const_nhds).const_mul _

/-- Pole face of a very long rod (spec `limits[2]`): at `z = 0`, `B → B_r/2` as `L → ∞`. -/
theorem magnetField_pole_face (R Br : ℝ) :
    Tendsto (fun L => magnetField 0 L R Br) atTop (𝓝 (Br / 2)) := by
  simpa using magnetField_long_rod 0 R Br

/-! ## Finite straight wire (spec `finite-straight-wire-magnetic-field`) -/

/-- Field of a straight current `I` at perpendicular distance `ρ`, the foot of the
perpendicular dividing the wire into lengths `l₁` and `l₂`:
`B = μ₀I/(4πρ)·(l₁/√(l₁² + ρ²) + l₂/√(l₂² + ρ²))`. -/
def wireField (μ0 I ρ l1 l2 : ℝ) : ℝ :=
  μ0 * I / (4 * π * ρ) * (l1 / √(l1 ^ 2 + ρ ^ 2) + l2 / √(l2 ^ 2 + ρ ^ 2))

/-- Infinite wire (spec `limits[0]`): as both ends go to infinity, `B → μ₀I/(2πρ)`. -/
theorem wireField_infinite (μ0 I ρ : ℝ) :
    Tendsto (fun p : ℝ × ℝ => wireField μ0 I ρ p.1 p.2) (atTop ×ˢ atTop)
      (𝓝 (μ0 * I / (2 * π * ρ))) := by
  have h := ((tendsto_div_sqrt_sq_add ρ).comp (tendsto_fst (f := atTop) (g := atTop))).add
    ((tendsto_div_sqrt_sq_add ρ).comp (tendsto_snd (f := atTop) (g := atTop)))
  have h2 := h.const_mul (μ0 * I / (4 * π * ρ))
  have e : μ0 * I / (4 * π * ρ) * (1 + 1) = μ0 * I / (2 * π * ρ) := by
    rw [show (4 : ℝ) * π * ρ = 2 * (2 * π * ρ) by ring, ← div_div]
    ring
  rw [e] at h2
  exact h2

/-- Semi-infinite wire (spec `limits[1]`): one end at the foot (`l₁ = 0`), the other to
infinity: `B → μ₀I/(4πρ)`. -/
theorem wireField_semi_infinite (μ0 I ρ : ℝ) :
    Tendsto (fun l2 => wireField μ0 I ρ 0 l2) atTop (𝓝 (μ0 * I / (4 * π * ρ))) := by
  have h := (tendsto_div_sqrt_sq_add ρ).const_mul (μ0 * I / (4 * π * ρ))
  simpa [wireField] using h

/-! ## Finite line charge (spec `finite-line-charge-electric-field`) -/

/-- Radial field of a uniform finite line charge at perpendicular distance `r`, the ends seen
at angles `θ₁`, `θ₂` from the perpendicular: `E_r = λ/(4πε₀r)·(sin θ₁ + sin θ₂)`. -/
def lineChargeField (lam ε0 r θ1 θ2 : ℝ) : ℝ :=
  lam / (4 * π * ε0 * r) * (sin θ1 + sin θ2)

/-- The angle form and the length form agree: if the ends lie at distances `l₁`, `l₂` along
the line from the foot of the perpendicular, so that `θᵢ = arctan(lᵢ/r)`, then
`E_r = λ/(4πε₀r)·(l₁/√(l₁² + r²) + l₂/√(l₂² + r²))`. -/
theorem lineChargeField_arctan (lam ε0 l1 l2 : ℝ) {r : ℝ} (hr : 0 < r) :
    lineChargeField lam ε0 r (arctan (l1 / r)) (arctan (l2 / r)) =
      lam / (4 * π * ε0 * r) * (l1 / √(l1 ^ 2 + r ^ 2) + l2 / √(l2 ^ 2 + r ^ 2)) := by
  have key : ∀ l : ℝ, sin (arctan (l / r)) = l / √(l ^ 2 + r ^ 2) := by
    intro l
    have h : l ^ 2 + r ^ 2 = r ^ 2 * (1 + (l / r) ^ 2) := by field_simp; ring
    have hpos : 0 < √(1 + (l / r) ^ 2) := sqrt_pos.2 (by positivity)
    rw [sin_arctan, h, sqrt_mul (sq_nonneg r), sqrt_sq hr.le]
    field_simp
  rw [lineChargeField, key, key]

/-- Infinite line charge (spec `limits[0]`): with both ends at right angles the field is
`λ/(2πε₀r)`. -/
theorem lineChargeField_infinite (lam ε0 r : ℝ) :
    lineChargeField lam ε0 r (π / 2) (π / 2) = lam / (2 * π * ε0 * r) := by
  rw [lineChargeField, sin_pi_div_two,
    show (4 : ℝ) * π * ε0 * r = 2 * (2 * π * ε0 * r) by ring, ← div_div]
  ring

/-- Semi-infinite line charge (spec `limits[2]`): one end at the foot, the other at a right
angle: `E_r = λ/(4πε₀r)`. -/
theorem lineChargeField_semi_infinite (lam ε0 r : ℝ) :
    lineChargeField lam ε0 r 0 (π / 2) = lam / (4 * π * ε0 * r) := by
  simp [lineChargeField]

end Stoodfast.Fields.Electromagnetism.AxialFields

#print axioms Stoodfast.Fields.Electromagnetism.AxialFields.diskField_wide
#print axioms Stoodfast.Fields.Electromagnetism.AxialFields.diskField_far
#print axioms Stoodfast.Fields.Electromagnetism.AxialFields.magnetField_pole_face
#print axioms Stoodfast.Fields.Electromagnetism.AxialFields.wireField_infinite
#print axioms Stoodfast.Fields.Electromagnetism.AxialFields.wireField_semi_infinite
#print axioms Stoodfast.Fields.Electromagnetism.AxialFields.lineChargeField_arctan
