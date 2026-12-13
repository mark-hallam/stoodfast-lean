/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · mechanics · stress and contact closed forms: identities and exact limits

## Main results

* `vonMises_eq_sqrt_three_J2`, `vonMises_uniaxial`, `vonMises_pureShear`,
  `vonMises_equibiaxial`, `vonMises_hydrostatic` (spec `von-mises-equivalent-stress`): the
  equivalent stress is `√(3 J₂)` with `J₂` the second invariant of the deviatoric principal
  stresses; the spec's three limits hold exactly; adding a pressure changes nothing.
* `kirschHoop_edge_side`, `kirschHoop_edge_axis`, `kirschHoop_farField` (spec
  `kirsch-circular-hole-stress`): at the hole edge the hoop stress is `3 Sx − Sy` at `θ = π/2`
  and `3 Sy − Sx` at `θ = 0` (so `3 Sx` in uniaxial tension, spec `limits[1]`); far from the
  hole at `θ = 0` it tends to `Sy` (spec `limits[0]`).
* `mooneyRivlin_unstretched`, `mooneyRivlin_smallStrain` (spec `mooney-rivlin-uniaxial-stress`):
  zero stress at `λ = 1` and slope `6 (C₁ + C₂)` there (spec `limits[0]`).
* `autofrettage_firstYield`, `autofrettage_collapse`, `autofrettage_hasDerivAt`,
  `autofrettage_slope_nonneg` (spec `autofrettage-elastic-plastic-cylinder`): the spec's two
  end values, and the pressure never decreases as the plastic zone grows.
* `jkrLoad_quadratic`, `jkrRadius_cube`, `jkrRadius_hertz`, `jkrRadius_zeroLoad` (spec
  `jkr-adhesive-contact-radius`): the Hertz-equivalent load `P₁` in the spec's bracket solves
  the JKR equation `(P₁ − P)² = 6π w R P₁`; `a³ = 3 R P₁/(4 E*)`; both spec limits are exact.
* `gurson_yield`, `gurson_dense`, `gurson_zeroMean` (spec `gurson-porous-yield-surface`): the
  spec's stress satisfies Gurson's yield condition
  `(Σ_eq/σ₀)² + 2 f cosh(3 Σ_m/(2 σ₀)) − 1 − f² = 0`; both spec limits are exact.

## Assumptions

Each formula is taken as the definition, exactly as the spec's `exact` expression; the
equations they are checked against (the `J₂` definition, the JKR load equation of Johnson,
Kendall and Roberts, *Proc. R. Soc. Lond. A* 324, 301 (1971), and Gurson's yield function,
*J. Eng. Mater. Technol.* 99, 2 (1977), to check) are stated in the theorems.

## Not proved

The elasticity solutions behind the formulas (Kirsch's stress field, the Tresca
elastic-plastic cylinder, the JKR energy balance, Gurson's limit analysis); the large-extension
limit of the Mooney–Rivlin spec; the thick-wall limit of the autofrettage spec.
-/

noncomputable section

namespace Stoodfast.Fields.Mechanics.StressClosedForms

open Real Filter Topology

/-! ## von Mises equivalent stress -/

/-- von Mises stress from the principal stresses,
`σ_v = √(((σ₁ − σ₂)² + (σ₂ − σ₃)² + (σ₃ − σ₁)²)/2)`. -/
def vonMises (s1 s2 s3 : ℝ) : ℝ := √(((s1 - s2) ^ 2 + (s2 - s3) ^ 2 + (s3 - s1) ^ 2) / 2)

/-- Second invariant of the deviatoric stress in principal axes: `J₂ = (s₁² + s₂² + s₃²)/2`
with `sᵢ = σᵢ − (σ₁ + σ₂ + σ₃)/3`. -/
def J2 (s1 s2 s3 : ℝ) : ℝ :=
  ((s1 - (s1 + s2 + s3) / 3) ^ 2 + (s2 - (s1 + s2 + s3) / 3) ^ 2 +
    (s3 - (s1 + s2 + s3) / 3) ^ 2) / 2

/-- **The von Mises stress is `√(3 J₂)`.** -/
theorem vonMises_eq_sqrt_three_J2 (s1 s2 s3 : ℝ) : vonMises s1 s2 s3 = √(3 * J2 s1 s2 s3) := by
  unfold vonMises J2
  congr 1
  ring

/-- Uniaxial tension (spec `limits[0]`): `σ_v = σ`. -/
theorem vonMises_uniaxial {σ : ℝ} (hσ : 0 ≤ σ) : vonMises σ 0 0 = σ := by
  unfold vonMises
  rw [show ((σ - 0) ^ 2 + (0 - 0) ^ 2 + (0 - σ) ^ 2) / 2 = σ ^ 2 by ring, Real.sqrt_sq hσ]

/-- Pure shear (spec `limits[1]`): principal stresses `(τ, 0, −τ)` give `σ_v = √3 τ`. -/
theorem vonMises_pureShear {τ : ℝ} (hτ : 0 ≤ τ) : vonMises τ 0 (-τ) = √3 * τ := by
  unfold vonMises
  rw [show ((τ - 0) ^ 2 + (0 - -τ) ^ 2 + (-τ - τ) ^ 2) / 2 = 3 * τ ^ 2 by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq hτ]

/-- Equibiaxial tension (spec `limits[2]`): `(σ, σ, 0)` gives `σ_v = σ`. -/
theorem vonMises_equibiaxial {σ : ℝ} (hσ : 0 ≤ σ) : vonMises σ σ 0 = σ := by
  unfold vonMises
  rw [show ((σ - σ) ^ 2 + (σ - 0) ^ 2 + (0 - σ) ^ 2) / 2 = σ ^ 2 by ring, Real.sqrt_sq hσ]

/-- A superposed hydrostatic stress does not change the von Mises stress. -/
theorem vonMises_hydrostatic (s1 s2 s3 p : ℝ) :
    vonMises (s1 + p) (s2 + p) (s3 + p) = vonMises s1 s2 s3 := by
  unfold vonMises
  congr 1
  ring

/-! ## Kirsch hoop stress around a circular hole -/

/-- Hoop stress `σ_θ = (Sx + Sy)/2 (1 + a²/r²) − (Sx − Sy)/2 (1 + 3a⁴/r⁴) cos 2θ`. -/
def kirschHoop (Sx Sy a r θ : ℝ) : ℝ :=
  (Sx + Sy) / 2 * (1 + a ^ 2 / r ^ 2) - (Sx - Sy) / 2 * (1 + 3 * a ^ 4 / r ^ 4) * cos (2 * θ)

/-- Hole edge at `θ = π/2`: `σ_θ = 3 Sx − Sy`; with `Sy = 0` this is the stress concentration
factor 3 (spec `limits[1]`). -/
theorem kirschHoop_edge_side (Sx Sy : ℝ) {a : ℝ} (ha : a ≠ 0) :
    kirschHoop Sx Sy a a (π / 2) = 3 * Sx - Sy := by
  unfold kirschHoop
  rw [show 2 * (π / 2) = π by ring, cos_pi]
  field_simp
  ring

/-- Hole edge at `θ = 0`: `σ_θ = 3 Sy − Sx`. -/
theorem kirschHoop_edge_axis (Sx Sy : ℝ) {a : ℝ} (ha : a ≠ 0) :
    kirschHoop Sx Sy a a 0 = 3 * Sy - Sx := by
  unfold kirschHoop
  rw [mul_zero, cos_zero]
  field_simp
  ring

/-- Far field (spec `limits[0]`): at `θ = 0` the hoop stress tends to `Sy` as `r → ∞`. -/
theorem kirschHoop_farField (Sx Sy a : ℝ) :
    Tendsto (fun r => kirschHoop Sx Sy a r 0) atTop (𝓝 Sy) := by
  have h2 : Tendsto (fun r : ℝ => a ^ 2 / r ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have h4 : Tendsto (fun r : ℝ => 3 * a ^ 4 / r ^ 4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop four_ne_zero)
  have := (((tendsto_const_nhds (x := (1 : ℝ))).add h2).const_mul ((Sx + Sy) / 2)).sub
    ((((tendsto_const_nhds (x := (1 : ℝ))).add h4).const_mul ((Sx - Sy) / 2)).mul_const
      (cos (2 * 0)))
  have e : Sy = (Sx + Sy) / 2 * (1 + 0) - (Sx - Sy) / 2 * (1 + 0) * cos (2 * 0) := by
    rw [mul_zero, cos_zero]
    ring
  rw [← e] at this
  exact this

/-! ## Mooney–Rivlin uniaxial stress -/

/-- Nominal uniaxial stress `P = 2 (λ − λ⁻²)(C₁ + C₂/λ)`. -/
def mooneyRivlin (C1 C2 lam : ℝ) : ℝ := 2 * (lam - lam ^ (-2 : ℤ)) * (C1 + C2 / lam)

/-- No stress in the undeformed state, `λ = 1`. -/
theorem mooneyRivlin_unstretched (C1 C2 : ℝ) : mooneyRivlin C1 C2 1 = 0 := by
  simp [mooneyRivlin]

/-- Infinitesimal stretch (spec `limits[0]`): the stress–stretch slope at `λ = 1` is
`6 (C₁ + C₂)`, so `P ≈ 6 (C₁ + C₂)(λ − 1)`. -/
theorem mooneyRivlin_smallStrain (C1 C2 : ℝ) :
    HasDerivAt (mooneyRivlin C1 C2) (6 * (C1 + C2)) 1 := by
  have hz := hasDerivAt_zpow (-2) (1 : ℝ) (Or.inl one_ne_zero)
  have h := (((hasDerivAt_id (1 : ℝ)).sub hz).const_mul 2).mul
    (((hasDerivAt_const (1 : ℝ) C2).div (hasDerivAt_id (1 : ℝ)) one_ne_zero).const_add C1)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun r => rfl)).congr_deriv ?_
  simp only [id]
  norm_num

/-! ## Autofrettage of a thick cylinder -/

/-- Pressure that puts the elastic-plastic boundary at radius `r_p`:
`p = σ_Y (ln(r_p/r_i) + (r_o² − r_p²)/(2 r_o²))`. -/
def autofrettage (σY ri rp ro : ℝ) : ℝ :=
  σY * (Real.log (rp / ri) + (ro ^ 2 - rp ^ 2) / (2 * ro ^ 2))

/-- First yield at the bore (spec `limits[0]`): `r_p = r_i` gives `σ_Y (r_o² − r_i²)/(2 r_o²)`. -/
theorem autofrettage_firstYield (σY ro : ℝ) {ri : ℝ} (hri : ri ≠ 0) :
    autofrettage σY ri ri ro = σY * (ro ^ 2 - ri ^ 2) / (2 * ro ^ 2) := by
  unfold autofrettage
  rw [div_self hri, Real.log_one, zero_add]
  ring

/-- Fully plastic wall (spec `limits[1]`): `r_p = r_o` gives the collapse pressure
`σ_Y ln(r_o/r_i)`. -/
theorem autofrettage_collapse (σY ri ro : ℝ) :
    autofrettage σY ri ro ro = σY * Real.log (ro / ri) := by
  unfold autofrettage
  rw [sub_self, zero_div, add_zero]

/-- Derivative of the pressure with respect to the plastic radius:
`dp/dr_p = σ_Y (1/r_p − r_p/r_o²)`. -/
theorem autofrettage_hasDerivAt (σY : ℝ) {ri rp ro : ℝ} (hri : ri ≠ 0) (hrp : rp ≠ 0)
    (hro : ro ≠ 0) :
    HasDerivAt (fun x => autofrettage σY ri x ro) (σY * (1 / rp - rp / ro ^ 2)) rp := by
  have h1 := ((hasDerivAt_id rp).div_const ri).log (div_ne_zero hrp hri)
  have h2 := ((hasDerivAt_pow 2 rp).const_sub (ro ^ 2)).div_const (2 * ro ^ 2)
  have h := (h1.add h2).const_mul σY
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun r => rfl)).congr_deriv ?_
  simp only [id]
  push_cast
  field_simp
  ring

/-- The pressure does not decrease as the plastic zone grows, up to `r_p = r_o`: the collapse
pressure is the largest. -/
theorem autofrettage_slope_nonneg {σY rp ro : ℝ} (hσ : 0 ≤ σY) (hrp : 0 < rp) (h : rp ≤ ro) :
    0 ≤ σY * (1 / rp - rp / ro ^ 2) := by
  have hro : 0 < ro := lt_of_lt_of_le hrp h
  apply mul_nonneg hσ
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) hrp]
  nlinarith

/-! ## JKR adhesive contact -/

/-- Hertz-equivalent load of JKR theory, the bracket of the spec:
`P₁ = P + 3π w R + √(6π w R P + (3π w R)²)`. -/
def jkrLoad (P R w : ℝ) : ℝ :=
  P + 3 * π * w * R + √(6 * π * w * R * P + (3 * π * w * R) ^ 2)

/-- JKR contact radius `a = (3R/(4E*) · P₁)^(1/3)`. -/
def jkrRadius (P R w Es : ℝ) : ℝ := (3 * R / (4 * Es) * jkrLoad P R w) ^ (1 / 3 : ℝ)

/-- **The JKR load equation.** `P₁` solves `(P₁ − P)² = 6π w R P₁`, whenever the square root
is real. -/
theorem jkrLoad_quadratic {P R w : ℝ} (h : 0 ≤ 6 * π * w * R * P + (3 * π * w * R) ^ 2) :
    (jkrLoad P R w - P) ^ 2 = 6 * π * w * R * jkrLoad P R w := by
  unfold jkrLoad
  have := Real.sq_sqrt h
  linear_combination this

/-- The cube of the contact radius is `3 R P₁/(4 E*)` (Hertz's law at the load `P₁`). -/
theorem jkrRadius_cube {P R w Es : ℝ} (h : 0 ≤ 3 * R / (4 * Es) * jkrLoad P R w) :
    jkrRadius P R w Es ^ 3 = 3 * R / (4 * Es) * jkrLoad P R w := by
  unfold jkrRadius
  rw [← Real.rpow_natCast, ← Real.rpow_mul h]
  norm_num

/-- No adhesion (spec `limits[0]`): `w = 0` gives the Hertz radius `(3 P R/(4 E*))^(1/3)`. -/
theorem jkrRadius_hertz (P R Es : ℝ) :
    jkrRadius P R 0 Es = (3 * P * R / (4 * Es)) ^ (1 / 3 : ℝ) := by
  have h : jkrLoad P R 0 = P := by simp [jkrLoad]
  unfold jkrRadius
  rw [h]
  congr 1
  ring

/-- Zero load (spec `limits[1]`): `P = 0` gives `a = (9π w R²/(2 E*))^(1/3)`. -/
theorem jkrRadius_zeroLoad {R w : ℝ} (hR : 0 ≤ R) (hw : 0 ≤ w) (Es : ℝ) :
    jkrRadius 0 R w Es = (9 * π * w * R ^ 2 / (2 * Es)) ^ (1 / 3 : ℝ) := by
  have h : jkrLoad 0 R w = 6 * π * w * R := by
    unfold jkrLoad
    rw [mul_zero, zero_add, zero_add, Real.sqrt_sq (by positivity)]
    ring
  unfold jkrRadius
  rw [h]
  congr 1
  ring

/-! ## Gurson porous-metal yield surface -/

/-- Equivalent stress on the Gurson yield surface,
`Σ_eq = σ₀ √(1 + f² − 2 f cosh(3 Σ_m/(2 σ₀)))`. -/
def gursonStress (Sm f σ0 : ℝ) : ℝ := σ0 * √(1 + f ^ 2 - 2 * f * cosh (3 * Sm / (2 * σ0)))

/-- **Gurson's yield condition holds**: `(Σ_eq/σ₀)² + 2 f cosh(3 Σ_m/(2 σ₀)) − 1 − f² = 0`,
whenever the square root is real. -/
theorem gurson_yield {Sm f σ0 : ℝ} (hσ : σ0 ≠ 0)
    (h : 0 ≤ 1 + f ^ 2 - 2 * f * cosh (3 * Sm / (2 * σ0))) :
    (gursonStress Sm f σ0 / σ0) ^ 2 + 2 * f * cosh (3 * Sm / (2 * σ0)) - 1 - f ^ 2 = 0 := by
  unfold gursonStress
  rw [mul_div_cancel_left₀ _ hσ, Real.sq_sqrt h]
  ring

/-- Vanishing porosity (spec `limits[0]`): `f = 0` gives the matrix flow stress `σ₀`. -/
theorem gurson_dense (Sm σ0 : ℝ) : gursonStress Sm 0 σ0 = σ0 := by
  simp [gursonStress]

/-- Zero mean stress (spec `limits[1]`): `Σ_eq = σ₀ (1 − f)` for `f ≤ 1`. -/
theorem gurson_zeroMean {f : ℝ} (hf : f ≤ 1) (σ0 : ℝ) : gursonStress 0 f σ0 = σ0 * (1 - f) := by
  unfold gursonStress
  rw [mul_zero, zero_div, cosh_zero, show 1 + f ^ 2 - 2 * f * 1 = (1 - f) ^ 2 by ring,
    Real.sqrt_sq (by linarith)]

end Stoodfast.Fields.Mechanics.StressClosedForms

#print axioms Stoodfast.Fields.Mechanics.StressClosedForms.vonMises_eq_sqrt_three_J2
#print axioms Stoodfast.Fields.Mechanics.StressClosedForms.vonMises_pureShear
#print axioms Stoodfast.Fields.Mechanics.StressClosedForms.kirschHoop_edge_side
#print axioms Stoodfast.Fields.Mechanics.StressClosedForms.kirschHoop_farField
#print axioms Stoodfast.Fields.Mechanics.StressClosedForms.mooneyRivlin_smallStrain
#print axioms Stoodfast.Fields.Mechanics.StressClosedForms.autofrettage_hasDerivAt
#print axioms Stoodfast.Fields.Mechanics.StressClosedForms.autofrettage_slope_nonneg
#print axioms Stoodfast.Fields.Mechanics.StressClosedForms.jkrLoad_quadratic
#print axioms Stoodfast.Fields.Mechanics.StressClosedForms.jkrRadius_cube
#print axioms Stoodfast.Fields.Mechanics.StressClosedForms.jkrRadius_zeroLoad
#print axioms Stoodfast.Fields.Mechanics.StressClosedForms.gurson_yield
#print axioms Stoodfast.Fields.Mechanics.StressClosedForms.gurson_zeroMean
