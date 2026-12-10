/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Dimension

/-!
# Physics layer · electromagnetism · symmetric electrostatics (modest scope)

**Scope.** The full Maxwell equations (vector fields, divergence theorem, boundary-value
problems) are *out of scope* here. This file only records the fields that Gauss's law gives in
the three highly symmetric geometries (point/sphere, infinite line, infinite plane) and the
potentials and capacitances that follow by one-dimensional calculus. The symmetric fields are
*definitions* (the standard consequences of Gauss's law plus symmetry), not derived from
Maxwell's equations.

Sources: D. J. Griffiths, *Introduction to Electrodynamics*, 4th ed. (Cambridge, 2017),
§2.2 (Gauss's law, examples 2.3–2.6, numbers to check), §2.3 (potential), §2.5.4 and
example 2.11 (capacitors; numbers to check); J. D. Jackson, *Classical Electrodynamics*,
3rd ed. (Wiley, 1999), §1.3–1.5 and §1.13.

## Main definitions

* `coulombField`, `coulombPotential`: the point-charge field and potential.
* `lineField`: the field of an infinite line charge.
* `sheetField`: the field of an infinite charged sheet.

## Main results

* `gauss_sphere`: the Coulomb field `E = q/(4π ε r²)` has flux `4π r² E = q/ε` through every
  sphere (Gauss's law in spherical symmetry, as an identity).
* `coulombPotential_hasDerivAt`: `V = q/(4π ε r)` satisfies `−dV/dr = E`.
* `sphere_capacitance`: an isolated sphere of radius `R` has `C = q / V(R) = 4π ε R`.
* `gauss_line`: the line-charge field `λ/(2π ε r)` has flux `λ/ε` per unit length.
* `line_potentialDifference`: `∫_a^b E dr = λ/(2π ε) ln(b/a)` for the line-charge field.
* `coaxial_capacitance`: a coaxial capacitor has `C/ℓ = 2π ε / ln(b/a)`.
* `parallelPlate_capacitance`: with the sheet field `E = σ/ε` and `V = E d`, `C = Q/V = ε A/d`.
* `dim_coulombField`: the Coulomb field has the dimension of an electric field.
* `dim_capacitance`: `ε A/d` has the dimension of a capacitance.

## Assumptions

The symmetric field formulas above (definitions); linear isotropic medium of permittivity
`ε > 0`.

## Not proved

Maxwell's equations in general; fringing fields; anything time-dependent.
-/

noncomputable section

namespace Stoodfast.Physics.EM

open Real Set intervalIntegral

/-- Coulomb field of a point charge (or outside a spherically symmetric charge `q`):
`E(r) = q / (4π ε r²)` (Griffiths, *Introduction to Electrodynamics*, §2.1–2.2). -/
def coulombField (q ε r : ℝ) : ℝ := q / (4 * π * ε * r ^ 2)

/-- Coulomb potential `V(r) = q / (4π ε r)` (Griffiths, §2.3). -/
def coulombPotential (q ε r : ℝ) : ℝ := q / (4 * π * ε * r)

/-- **Gauss's law, spherical symmetry.** `4π r² E(r) = q/ε` for `r ≠ 0`. -/
theorem gauss_sphere (q : ℝ) {ε r : ℝ} (hε : ε ≠ 0) (hr : r ≠ 0) :
    4 * π * r ^ 2 * coulombField q ε r = q / ε := by
  unfold coulombField
  field_simp

/-- **Potential.** `−dV/dr = E` at every `r ≠ 0`. -/
theorem coulombPotential_hasDerivAt (q : ℝ) {ε r : ℝ} (hε : ε ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (coulombPotential q ε) (-coulombField q ε r) r := by
  have h := ((hasDerivAt_inv hr).const_mul (q / (4 * π * ε)))
  have : coulombPotential q ε = fun s => q / (4 * π * ε) * s⁻¹ := by
    funext s; unfold coulombPotential; field_simp
  rw [this]
  convert h using 1
  unfold coulombField
  field_simp

/-- **Capacitance of an isolated sphere.** `q / V(R) = 4π ε R`. -/
theorem sphere_capacitance {q ε R : ℝ} (hq : q ≠ 0) (hε : ε ≠ 0) (hR : R ≠ 0) :
    q / coulombPotential q ε R = 4 * π * ε * R := by
  unfold coulombPotential
  field_simp

/-- Field of an infinite line charge `λ` per unit length: `E(r) = λ / (2π ε r)`
(Griffiths, §2.2, example on a long line charge). -/
def lineField (lam ε r : ℝ) : ℝ := lam / (2 * π * ε * r)

/-- **Gauss's law, cylindrical symmetry.** Flux per unit length `2π r E(r) = λ/ε`. -/
theorem gauss_line (lam : ℝ) {ε r : ℝ} (hε : ε ≠ 0) (hr : r ≠ 0) :
    2 * π * r * lineField lam ε r = lam / ε := by
  unfold lineField
  field_simp

/-- **Potential difference of a line charge.** `∫_a^b E dr = λ/(2π ε) · ln(b/a)` for
`0 < a`, `0 < b`. -/
theorem line_potentialDifference (lam ε : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ r in a..b, lineField lam ε r = lam / (2 * π * ε) * log (b / a) := by
  have : (fun r => lineField lam ε r) = fun r => lam / (2 * π * ε) * r⁻¹ := by
    funext r; unfold lineField; rw [div_mul_eq_div_div, div_eq_mul_inv]
  rw [this, intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb]

/-- **Coaxial capacitance per unit length.** `λ / ΔV = 2π ε / ln(b/a)` for `0 < a < b`. -/
theorem coaxial_capacitance {lam ε a b : ℝ} (hlam : lam ≠ 0) (hε : ε ≠ 0) (ha : 0 < a)
    (hab : a < b) :
    lam / ∫ r in a..b, lineField lam ε r = 2 * π * ε / log (b / a) := by
  rw [line_potentialDifference lam ε ha (ha.trans hab)]
  have : log (b / a) ≠ 0 := by
    apply ne_of_gt; apply log_pos; rw [one_lt_div ha]; exact hab
  field_simp

/-- Field between large parallel plates with surface charge `±σ`: `E = σ / ε`
(Griffiths, §2.2, two infinite planes). -/
def sheetField (σ ε : ℝ) : ℝ := σ / ε

/-- **Parallel-plate capacitor.** With charge `Q = σ A` and voltage `V = E d`,
`C = Q / V = ε A / d`. -/
theorem parallelPlate_capacitance {σ ε A d : ℝ} (hσ : σ ≠ 0) (hε : ε ≠ 0) (hd : d ≠ 0) :
    σ * A / (sheetField σ ε * d) = ε * A / d := by
  unfold sheetField
  field_simp

open Stoodfast.Dim in
/-- Permittivity has dimension `A² s⁴ kg⁻¹ m⁻³`. -/
abbrev permittivity : Dim := charge ^ (2 : ℤ) / (force * L ^ (2 : ℤ))

open Stoodfast.Dim in
/-- `q / (ε r²)` is an electric field (V m⁻¹). -/
theorem dim_coulombField : charge / (permittivity * L ^ (2 : ℤ)) = voltage / L := by dim_eq

open Stoodfast.Dim in
/-- `ε A / d` is a capacitance (C V⁻¹). -/
theorem dim_capacitance : permittivity * L ^ (2 : ℤ) / L = charge / voltage := by dim_eq

end Stoodfast.Physics.EM

end

#print axioms Stoodfast.Physics.EM.gauss_sphere
#print axioms Stoodfast.Physics.EM.coulombPotential_hasDerivAt
#print axioms Stoodfast.Physics.EM.sphere_capacitance
#print axioms Stoodfast.Physics.EM.line_potentialDifference
#print axioms Stoodfast.Physics.EM.coaxial_capacitance
#print axioms Stoodfast.Physics.EM.parallelPlate_capacitance
