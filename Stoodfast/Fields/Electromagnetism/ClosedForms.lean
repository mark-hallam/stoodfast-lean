/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · electromagnetism · five exact closed forms

Five library formulas, each tied to the model equation it comes from or to its stated limit.

## Main results

No `sorry`, no new axioms.
* Series RLC half-power frequency: `upperHalfPower_quadratic`, `upperHalfPower_reactance`
  (`ω₂L − 1/(ω₂C) = R`), `upperHalfPower_impedance_sq` (`|Z|² = 2R²`).
* Chu bound: `chuQ_small` (`Q·(ka)³ → 1` as `k → 0⁺`), `chuQ_large` (`Q·ka → 1` as `k → ∞`).
* Point charge and grounded sphere: `image_dist_sq`, `image_potential_zero` (Kelvin's image
  charge makes the sphere an equipotential at zero), `imageForce_eq_coulomb` (the spec formula
  is the Coulomb force between the charge and its image), `imageForce_near` (the plane-image
  limit as the gap closes).
* Eccentric coaxial line: `eccentricCoax_concentric` (zero offset gives the `log(b/a)` coax
  formula), `eccentricCoax_le_concentric` (an offset never raises the impedance).
* Onderdonk fusing current: `hasDerivAt_adiabaticRise` (the temperature rise solves the
  adiabatic heating equation with linearly rising resistivity), `fusingCurrent_reaches` (the
  spec current reaches the final temperature at exactly the time `t`),
  `fusingCurrent_constant_resistivity` (the `α → 0` limit).

## Assumptions

Lumped series RLC with ideal elements; the Chu–McLean expression for `Q` as a definition;
Coulomb's law and the method of images; the bipolar-coordinate impedance formula of the
eccentric line as a definition; adiabatic heating with resistivity `ρ_a (1 + α (T − T_a))`
and constant volumetric heat capacity.

## Not proved

The spherical-mode derivation of the Chu bound; the conformal-map derivation of the eccentric
line; uniqueness of the image solution (the uniqueness theorem of electrostatics).
-/

noncomputable section

namespace Stoodfast.Fields.Electromagnetism.ClosedForms

open Real Filter Topology

/-! ## Series RLC upper half-power frequency (spec `series-rlc-half-power-bandwidth`) -/

/-- Upper half-power angular frequency of a series RLC circuit:
`ω₂ = R/(2L) + √((R/(2L))² + 1/(LC))`. -/
def upperHalfPower (Rs L C : ℝ) : ℝ := Rs / (2 * L) + √((Rs / (2 * L)) ^ 2 + 1 / (L * C))

/-- `ω₂` is a root of `ω² − (R/L)ω − 1/(LC) = 0`. -/
theorem upperHalfPower_quadratic (Rs : ℝ) {L C : ℝ} (hL : 0 < L) (hC : 0 < C) :
    upperHalfPower Rs L C ^ 2 - Rs / L * upperHalfPower Rs L C - 1 / (L * C) = 0 := by
  rw [upperHalfPower]
  have hs : √((Rs / (2 * L)) ^ 2 + 1 / (L * C)) ^ 2 = (Rs / (2 * L)) ^ 2 + 1 / (L * C) :=
    sq_sqrt (by positivity)
  have e : Rs / L = 2 * (Rs / (2 * L)) := by field_simp
  rw [e]
  linear_combination hs

/-- `ω₂ > 0` for `R ≥ 0`. -/
theorem upperHalfPower_pos {Rs L C : ℝ} (hR : 0 ≤ Rs) (hL : 0 < L) (hC : 0 < C) :
    0 < upperHalfPower Rs L C := by
  rw [upperHalfPower]
  have : 0 < √((Rs / (2 * L)) ^ 2 + 1 / (L * C)) := sqrt_pos.2 (by positivity)
  positivity

/-- At `ω₂` the net reactance equals the resistance: `ω₂L − 1/(ω₂C) = R`. -/
theorem upperHalfPower_reactance {Rs L C : ℝ} (hR : 0 ≤ Rs) (hL : 0 < L) (hC : 0 < C) :
    upperHalfPower Rs L C * L - 1 / (upperHalfPower Rs L C * C) = Rs := by
  have hq := upperHalfPower_quadratic Rs hL hC
  have hω := upperHalfPower_pos hR hL hC
  set ω := upperHalfPower Rs L C
  have h1 : L * C * ω ^ 2 - Rs * C * ω - 1 = 0 := by
    have : L * C * (ω ^ 2 - Rs / L * ω - 1 / (L * C)) = 0 := by rw [hq, mul_zero]
    field_simp at this
    linear_combination this
  field_simp
  linear_combination h1

/-- Half power: at `ω₂` the squared impedance `R² + (ωL − 1/(ωC))²` is `2R²`, so the current
is `1/√2` of its resonant peak. -/
theorem upperHalfPower_impedance_sq {Rs L C : ℝ} (hR : 0 ≤ Rs) (hL : 0 < L) (hC : 0 < C) :
    Rs ^ 2 + (upperHalfPower Rs L C * L - 1 / (upperHalfPower Rs L C * C)) ^ 2 = 2 * Rs ^ 2 := by
  rw [upperHalfPower_reactance hR hL hC]
  ring

/-! ## Chu bound (spec `chu-antenna-quality-factor`) -/

/-- Chu lower bound on the radiation `Q` (McLean's form): `Q = 1/(ka)³ + 1/(ka)`. -/
def chuQ (k a : ℝ) : ℝ := 1 / (k * a) ^ 3 + 1 / (k * a)

/-- Electrically small antenna (spec `limits[0]`): `Q·(ka)³ → 1` as `k → 0⁺`. -/
theorem chuQ_small {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun k => chuQ k a * (k * a) ^ 3) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous fun k : ℝ => 1 + (k * a) ^ 2 := by fun_prop
  have h : Tendsto (fun k : ℝ => 1 + (k * a) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk' : k ≠ 0 := ne_of_gt hk
  rw [chuQ]
  field_simp

/-- Electrically large sphere (spec `limits[1]`): `Q·ka → 1` as `k → ∞`. -/
theorem chuQ_large {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun k => chuQ k a * (k * a)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun k : ℝ => (1 / a ^ 2) / k ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have h := h0.add_const 1
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : k ≠ 0 := ne_of_gt hk
  rw [chuQ]
  field_simp

/-! ## Point charge near a grounded sphere (spec `grounded-sphere-image-force`) -/

/-- Force on a point charge `q` at gap `d` from a grounded conducting sphere of radius `R`:
`F = q² R (R + d)/(4π ε₀ d² (2R + d)²)`. -/
def imageForce (q ε0 R d : ℝ) : ℝ :=
  q ^ 2 * R * (R + d) / (4 * π * ε0 * d ^ 2 * (2 * R + d) ^ 2)

/-- Geometry of Kelvin's image point: for a point on the sphere of radius `R` at angle with
cosine `c` from the axis, the squared distance to the image point (at `R²/D` from the centre)
is `(R/D)²` times the squared distance to the charge (at `D` from the centre). -/
theorem image_dist_sq {R D : ℝ} (hD : D ≠ 0) (c : ℝ) :
    R ^ 2 + (R ^ 2 / D) ^ 2 - 2 * R * (R ^ 2 / D) * c =
      (R / D) ^ 2 * (R ^ 2 + D ^ 2 - 2 * R * D * c) := by
  field_simp
  ring

/-- Kelvin's image: the charge `q` at distance `D > R` from the centre together with the image
charge `−qR/D` at distance `R²/D` gives zero potential at every point of the sphere (the
common factor `1/(4πε₀)` is dropped). -/
theorem image_potential_zero (q : ℝ) {R D c : ℝ} (hR : 0 < R) (hRD : R < D) (hc : c ≤ 1) :
    q / √(R ^ 2 + D ^ 2 - 2 * R * D * c) +
      (-(q * R / D)) / √(R ^ 2 + (R ^ 2 / D) ^ 2 - 2 * R * (R ^ 2 / D) * c) = 0 := by
  have hD : 0 < D := hR.trans hRD
  have hpos : 0 < R ^ 2 + D ^ 2 - 2 * R * D * c := by
    have h1 : 0 < (D - R) ^ 2 := by nlinarith
    have h2 : 0 ≤ 2 * R * D * (1 - c) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have hs : 0 < √(R ^ 2 + D ^ 2 - 2 * R * D * c) := sqrt_pos.2 hpos
  rw [image_dist_sq hD.ne', sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
  field_simp
  ring

/-- The spec formula is the Coulomb attraction between the charge `q` and its image `qR/D`,
separated by `D − R²/D`, with `D = R + d`. -/
theorem imageForce_eq_coulomb (q : ℝ) {ε0 R d : ℝ} (hε : ε0 ≠ 0) (hR : 0 < R) (hd : 0 < d) :
    q * (q * R / (R + d)) / (4 * π * ε0 * ((R + d) - R ^ 2 / (R + d)) ^ 2) =
      imageForce q ε0 R d := by
  have h1 : R + d ≠ 0 := by positivity
  have h2 : (R + d) - R ^ 2 / (R + d) = d * (2 * R + d) / (R + d) := by
    field_simp
    ring
  have h3 : 2 * R + d ≠ 0 := by positivity
  rw [h2, imageForce]
  field_simp

/-- Very close to the surface (spec `limits[0]`): `F/(q²/(16π ε₀ d²)) → 1` as `d → 0⁺`, the
force on a charge in front of a grounded plane. -/
theorem imageForce_near {q ε0 R : ℝ} (hq : q ≠ 0) (hε : ε0 ≠ 0) (hR : 0 < R) :
    Tendsto (fun d => imageForce q ε0 R d / (q ^ 2 / (16 * π * ε0 * d ^ 2))) (𝓝[>] 0)
      (𝓝 1) := by
  have hc : ContinuousAt (fun d : ℝ => 4 * R * (R + d) / (2 * R + d) ^ 2) 0 := by
    have : (2 * R + 0) ^ 2 ≠ 0 := by positivity
    fun_prop (disch := assumption)
  have h : Tendsto (fun d : ℝ => 4 * R * (R + d) / (2 * R + d) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have h0 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have e : 4 * R * (R + 0) / (2 * R + 0) ^ 2 = 1 := by field_simp; ring
    rwa [e] at h0
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd' : (0 : ℝ) < d := hd
  have h3 : 2 * R + d ≠ 0 := by positivity
  rw [imageForce]
  field_simp
  ring

/-! ## Eccentric coaxial line (spec `eccentric-coax-impedance`) -/

/-- Characteristic impedance of a coaxial line with inner radius `a`, outer radius `b` and
axis offset `d`: `Z₀ = √(μ₀/(ε₀ ε_r))/(2π) · arcosh((a² + b² − d²)/(2ab))`. -/
def eccentricCoax (μ0 ε0 εr a b d : ℝ) : ℝ :=
  √(μ0 / (ε0 * εr)) / (2 * π) * arcosh ((a ^ 2 + b ^ 2 - d ^ 2) / (2 * a * b))

/-- `arcosh((a² + b²)/(2ab)) = log(b/a)` for `0 < a ≤ b`. -/
theorem arcosh_concentric {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    arcosh ((a ^ 2 + b ^ 2) / (2 * a * b)) = log (b / a) := by
  have hb : 0 < b := ha.trans_le hab
  have h1 : ((a ^ 2 + b ^ 2) / (2 * a * b)) ^ 2 - 1 = ((b ^ 2 - a ^ 2) / (2 * a * b)) ^ 2 := by
    field_simp
    ring
  have h2 : 0 ≤ (b ^ 2 - a ^ 2) / (2 * a * b) := div_nonneg (by nlinarith) (by positivity)
  rw [arcosh, h1, sqrt_sq h2]
  congr 1
  field_simp
  ring

/-- Zero offset (spec `limits[0]`): the concentric coaxial line,
`Z₀ = √(μ₀/(ε₀ ε_r))/(2π) · log(b/a)`. -/
theorem eccentricCoax_concentric (μ0 ε0 εr : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    eccentricCoax μ0 ε0 εr a b 0 = √(μ0 / (ε0 * εr)) / (2 * π) * log (b / a) := by
  rw [eccentricCoax, ← arcosh_concentric ha hab]
  simp

/-- An offset never raises the impedance: for `d² < a² + b²`,
`Z₀(d) ≤ Z₀(0)`. -/
theorem eccentricCoax_le_concentric (μ0 ε0 εr : ℝ) {a b d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : d ^ 2 < a ^ 2 + b ^ 2) :
    eccentricCoax μ0 ε0 εr a b d ≤ eccentricCoax μ0 ε0 εr a b 0 := by
  rw [eccentricCoax, eccentricCoax]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hx : 0 < (a ^ 2 + b ^ 2 - d ^ 2) / (2 * a * b) := div_pos (by linarith) (by positivity)
  have hy : 0 < (a ^ 2 + b ^ 2 - 0 ^ 2) / (2 * a * b) := by
    rw [zero_pow two_ne_zero, sub_zero]
    positivity
  rw [arcosh_le_arcosh hx hy]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg d]) (by positivity)

/-! ## Onderdonk fusing current (spec `onderdonk-fusing-current`) -/

/-- Onderdonk fusing current: `I = A √(C_v log(1 + α (T_f − T_a))/(ρ_a α t))`. -/
def fusingCurrent (A t Ta Tf Cv ρa α : ℝ) : ℝ :=
  A * √(Cv * log (1 + α * (Tf - Ta)) / (ρa * α * t))

/-- Temperature rise above ambient of a conductor heated adiabatically by a current density
`J`, with resistivity `ρ_a (1 + α θ)`: `θ(τ) = (exp(ρ_a α J² τ/C_v) − 1)/α`. -/
def adiabaticRise (ρa α Cv J τ : ℝ) : ℝ := (exp (ρa * α * J ^ 2 / Cv * τ) - 1) / α

/-- The rise starts from zero. -/
theorem adiabaticRise_zero (ρa α Cv J : ℝ) : adiabaticRise ρa α Cv J 0 = 0 := by
  simp [adiabaticRise]

/-- The rise solves the adiabatic heating equation `C_v θ' = ρ_a (1 + α θ) J²`. -/
theorem hasDerivAt_adiabaticRise (ρa Cv J τ : ℝ) {α : ℝ} (hα : α ≠ 0) :
    HasDerivAt (adiabaticRise ρa α Cv J)
      (ρa * (1 + α * adiabaticRise ρa α Cv J τ) * J ^ 2 / Cv) τ := by
  have h := ((((hasDerivAt_id' τ).const_mul (ρa * α * J ^ 2 / Cv)).exp).sub_const 1).div_const α
  unfold adiabaticRise
  convert h using 1
  field_simp
  ring

/-- The spec current is the fusing current of the model: with current density `I/A` the
temperature rise at time `t` is exactly `T_f − T_a`. -/
theorem fusingCurrent_reaches {A t Ta Tf Cv ρa α : ℝ} (hA : A ≠ 0) (ht : 0 < t) (hCv : 0 < Cv)
    (hρ : 0 < ρa) (hα : 0 < α) (hT : Ta ≤ Tf) :
    adiabaticRise ρa α Cv (fusingCurrent A t Ta Tf Cv ρa α / A) t = Tf - Ta := by
  have h1 : 0 < 1 + α * (Tf - Ta) := by nlinarith
  have hL : 0 ≤ log (1 + α * (Tf - Ta)) := log_nonneg (by nlinarith)
  have hJ : (fusingCurrent A t Ta Tf Cv ρa α / A) ^ 2 =
      Cv * log (1 + α * (Tf - Ta)) / (ρa * α * t) := by
    rw [fusingCurrent, mul_div_cancel_left₀ _ hA,
      sq_sqrt (div_nonneg (mul_nonneg hCv.le hL) (by positivity))]
  have h2 : ρa * α * (Cv * log (1 + α * (Tf - Ta)) / (ρa * α * t)) / Cv * t =
      log (1 + α * (Tf - Ta)) := by
    field_simp
  rw [adiabaticRise, hJ, h2, exp_log h1]
  field_simp
  ring

/-- Temperature-independent resistivity (spec `limits[0]`): as `α → 0`,
`I → A √(C_v (T_f − T_a)/(ρ_a t))`. -/
theorem fusingCurrent_constant_resistivity (A t Ta Tf Cv ρa : ℝ) :
    Tendsto (fun α => fusingCurrent A t Ta Tf Cv ρa α) (𝓝[≠] 0)
      (𝓝 (A * √(Cv * (Tf - Ta) / (ρa * t)))) := by
  have hd : HasDerivAt (fun α : ℝ => log (1 + α * (Tf - Ta))) (Tf - Ta) 0 := by
    have h := (((hasDerivAt_id' (0 : ℝ)).mul_const (Tf - Ta)).const_add 1).log (by simp)
    simpa using h
  have hs := hasDerivAt_iff_tendsto_slope.1 hd
  have h := ((hs.const_mul (Cv / (ρa * t))).sqrt).const_mul A
  have e : Cv / (ρa * t) * (Tf - Ta) = Cv * (Tf - Ta) / (ρa * t) := by ring
  rw [e] at h
  refine h.congr (fun α => ?_)
  rw [fusingCurrent, slope_def_field]
  congr 2
  simp only [zero_mul, add_zero, log_one, sub_zero]
  ring

end Stoodfast.Fields.Electromagnetism.ClosedForms

#print axioms Stoodfast.Fields.Electromagnetism.ClosedForms.upperHalfPower_reactance
#print axioms Stoodfast.Fields.Electromagnetism.ClosedForms.chuQ_small
#print axioms Stoodfast.Fields.Electromagnetism.ClosedForms.chuQ_large
#print axioms Stoodfast.Fields.Electromagnetism.ClosedForms.image_potential_zero
#print axioms Stoodfast.Fields.Electromagnetism.ClosedForms.imageForce_eq_coulomb
#print axioms Stoodfast.Fields.Electromagnetism.ClosedForms.imageForce_near
#print axioms Stoodfast.Fields.Electromagnetism.ClosedForms.eccentricCoax_concentric
#print axioms Stoodfast.Fields.Electromagnetism.ClosedForms.eccentricCoax_le_concentric
#print axioms Stoodfast.Fields.Electromagnetism.ClosedForms.hasDerivAt_adiabaticRise
#print axioms Stoodfast.Fields.Electromagnetism.ClosedForms.fusingCurrent_reaches
#print axioms Stoodfast.Fields.Electromagnetism.ClosedForms.fusingCurrent_constant_resistivity
