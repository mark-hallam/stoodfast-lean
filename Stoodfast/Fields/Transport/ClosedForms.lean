/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · transport · sums, integrals and limits in closed form

Transport formulas whose library spec is written with an infinite sum or an integral, or
whose content is a small linear model; each is stated exactly as in its spec.

## Main results

* `casimirZiman_eq`, `casimirZiman_diffuse`: the sum over specular reflections is the
  geometric series, `Λ = L (1 + p)/(1 − p)`, and `Λ = L` for diffuse walls
  (spec `casimir-ziman-boundary-scattering`).
* `stefanCorrection_eq`, `stefanCorrection_zero`, `stefanCorrection_tendsto_one`: the film
  integral evaluated, `Ξ = Φ/(e^Φ − 1)`, with `Ξ = 1` at and `Ξ → 1` near zero net flux
  (spec `stefan-flow-correction-factor`).
* `sutherland_no_slip`, `sutherland_tendsto_perfect_slip`: the no-slip (Stokes–Einstein) value
  and the perfect-slip limit `k_B T/(4π η a)` (spec `sutherland-einstein-slip-diffusivity`).
* `maxwellEucken_zero`, `maxwellEucken_one`, `maxwellEucken_insulating`,
  `maxwellEucken_hasDerivAt_zero`: end values, insulating inclusions and the dilute slope
  `3 k_c (k_d − k_c)/(k_d + 2 k_c)` (spec `maxwell-eucken-effective-conductivity`).
* `stefanMaxwell_solves`, `stefanMaxwell_equal`: the ternary flux formula solves the two
  independent Stefan–Maxwell equations; equal diffusivities give Fick's law
  (spec `stefan-maxwell-diffusion`).
* `danckwerts_eq`: the Gaussian integral evaluated, `k_L = √(D s)`
  (spec `danckwerts-surface-renewal-coefficient`).
* `knudsen_eq`: `(2/3) r √(8RT/(πM)) = (4/3) r √(2RT/(πM))`
  (spec `knudsen-pore-diffusivity`).

## Assumptions

`R`, `k_B` are real parameters. The Stefan–Maxwell equations for an ideal ternary mixture are
hypotheses of `stefanMaxwell_solves` (R. B. Bird, W. E. Stewart and E. N. Lightfoot,
*Transport Phenomena*, 2nd ed., Wiley 2002, chapter 24, to check). The other formulas are
definitions.

## Not proved

The kinetic or continuum derivations of the formulas; the strong-blowing and strong-suction
limits of the Stefan correction; the nearly-specular limit of the Casimir–Ziman path; the
perfectly-conducting limit of the Maxwell–Eucken formula.
-/

noncomputable section

namespace Stoodfast.Fields.Transport.ClosedForms

open Real Filter Topology MeasureTheory

/-! ## Casimir–Ziman boundary scattering -/

/-- Boundary mean free path with specularity `p`: `L (1 + 2 Σ_{n ≥ 1} pⁿ)`. -/
def casimirZiman (L p : ℝ) : ℝ := L * (1 + 2 * ∑' n : ℕ, p ^ (n + 1))

/-- **The sum over reflections in closed form**: `Λ = L (1 + p)/(1 − p)` for `0 ≤ p < 1`. -/
theorem casimirZiman_eq {p : ℝ} (L : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    casimirZiman L p = L * (1 + p) / (1 - p) := by
  unfold casimirZiman
  have h1 : (1 : ℝ) - p ≠ 0 := by linarith
  simp only [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hp0 hp1]
  field_simp
  ring

/-- Fully diffuse walls (spec `limits[0]`): `Λ = L` at `p = 0`. -/
theorem casimirZiman_diffuse (L : ℝ) : casimirZiman L 0 = L := by
  rw [casimirZiman_eq L le_rfl one_pos]
  simp

/-! ## Stefan flow correction factor -/

/-- High-flux correction factor of film theory, `1/∫₀¹ e^{Φ s} ds`. -/
def stefanCorrection (Φ : ℝ) : ℝ := 1 / ∫ s in (0 : ℝ)..1, exp (Φ * s)

/-- **The film integral evaluated**: `Ξ = Φ/(e^Φ − 1)` for `Φ ≠ 0`. -/
theorem stefanCorrection_eq {Φ : ℝ} (hΦ : Φ ≠ 0) : stefanCorrection Φ = Φ / (exp Φ - 1) := by
  unfold stefanCorrection
  have h : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => exp (Φ * s) / Φ) (exp (Φ * s)) s := by
    intro s _
    have := ((hasDerivAt_id s).const_mul Φ).exp.div_const Φ
    exact this.congr_deriv (by simp only [id_eq, mul_one]; field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _), mul_one, mul_zero, exp_zero, ← sub_div,
    one_div_div]

/-- No net flux: `Ξ = 1` at `Φ = 0`. -/
theorem stefanCorrection_zero : stefanCorrection 0 = 1 := by
  simp [stefanCorrection]

/-- Vanishing net flux (spec `limits[2]`, leading term): `Ξ → 1` as `Φ → 0`. -/
theorem stefanCorrection_tendsto_one : Tendsto stefanCorrection (𝓝[≠] 0) (𝓝 1) := by
  have h := ((hasDerivAt_exp 0).tendsto_slope_zero).inv₀ (by simp)
  rw [exp_zero, inv_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := by simpa using ht
  rw [stefanCorrection_eq ht0, zero_add, smul_eq_mul, mul_inv, inv_inv, div_eq_mul_inv]

/-! ## Sutherland–Einstein diffusivity with slip -/

/-- Diffusivity of a sphere of radius `a` with Navier slip length `b`:
`k_B T/(6π η a) · (1 + 3b/a)/(1 + 2b/a)`. -/
def sutherlandEinstein (kB T η a b : ℝ) : ℝ :=
  kB * T / (6 * π * η * a) * (1 + 3 * b / a) / (1 + 2 * b / a)

/-- No slip (spec `limits[0]`): the Stokes–Einstein value. -/
theorem sutherland_no_slip (kB T η a : ℝ) :
    sutherlandEinstein kB T η a 0 = kB * T / (6 * π * η * a) := by
  simp [sutherlandEinstein]

/-- Perfect slip (spec `limits[1]`): as `b → ∞` the diffusivity tends to
`k_B T/(4π η a)`. -/
theorem sutherland_tendsto_perfect_slip {a : ℝ} (kB T η : ℝ) (ha : 0 < a) :
    Tendsto (fun b => sutherlandEinstein kB T η a b) atTop (𝓝 (kB * T / (4 * π * η * a))) := by
  have h0 : Tendsto (fun b : ℝ => a / b) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h : Tendsto (fun b : ℝ => kB * T / (6 * π * η * a) * ((a / b + 3) / (a / b + 2))) atTop
      (𝓝 (kB * T / (6 * π * η * a) * ((0 + 3) / (0 + 2)))) :=
    ((h0.add_const 3).div (h0.add_const 2) (by norm_num)).const_mul _
  have e : kB * T / (4 * π * η * a) = kB * T / (6 * π * η * a) * ((0 + 3) / (0 + 2)) := by ring
  rw [e]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  unfold sutherlandEinstein
  have h2 : a + 2 * b ≠ 0 := by positivity
  have core : (a / b + 3) / (a / b + 2) = (1 + 3 * b / a) / (1 + 2 * b / a) := by
    field_simp
  rw [core]
  ring

/-! ## Maxwell–Eucken effective conductivity -/

/-- Effective conductivity of a dilute dispersion of spheres (conductivity `k_d`, volume
fraction `v`) in a continuous phase `k_c`. -/
def maxwellEucken (kc kd v : ℝ) : ℝ :=
  kc * (2 * kc + kd - 2 * v * (kc - kd)) / (2 * kc + kd + v * (kc - kd))

/-- No dispersed phase: `k_eff = k_c`. -/
theorem maxwellEucken_zero {kc kd : ℝ} (h : 2 * kc + kd ≠ 0) : maxwellEucken kc kd 0 = kc := by
  unfold maxwellEucken
  simp only [mul_zero, zero_mul, sub_zero, add_zero]
  exact mul_div_cancel_right₀ _ h

/-- Dispersed phase only: `k_eff = k_d` at `v = 1`. -/
theorem maxwellEucken_one {kc : ℝ} (kd : ℝ) (h : kc ≠ 0) : maxwellEucken kc kd 1 = kd := by
  unfold maxwellEucken
  have e1 : 2 * kc + kd - 2 * 1 * (kc - kd) = 3 * kd := by ring
  have e2 : 2 * kc + kd + 1 * (kc - kd) = 3 * kc := by ring
  rw [e1, e2]
  field_simp

/-- Insulating spheres or voids (spec `limits[1]`): `k_eff = 2 k_c (1 − v)/(2 + v)` at
`k_d = 0`. -/
theorem maxwellEucken_insulating {kc : ℝ} (v : ℝ) (h : kc ≠ 0) :
    maxwellEucken kc 0 v = kc * 2 * (1 - v) / (2 + v) := by
  unfold maxwellEucken
  have e1 : 2 * kc + 0 - 2 * v * (kc - 0) = kc * (2 * (1 - v)) := by ring
  have e2 : 2 * kc + 0 + v * (kc - 0) = kc * (2 + v) := by ring
  rw [e1, e2, mul_div_assoc, mul_div_mul_left _ _ h]
  ring

/-- Dilute dispersion (spec `limits[0]`): at `v = 0` the slope in `v` is
`3 k_c (k_d − k_c)/(k_d + 2 k_c)`, so `k_eff ≈ k_c (1 + 3 v (k_d − k_c)/(k_d + 2 k_c))`. -/
theorem maxwellEucken_hasDerivAt_zero {kc kd : ℝ} (h : 2 * kc + kd ≠ 0) :
    HasDerivAt (fun v => maxwellEucken kc kd v) (3 * kc * (kd - kc) / (kd + 2 * kc)) 0 := by
  have hN : HasDerivAt (fun v : ℝ => kc * (2 * kc + kd - 2 * v * (kc - kd)))
      (kc * -(2 * 1 * (kc - kd))) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (kc - kd)).const_sub (2 * kc + kd)).const_mul
      kc
  have hD : HasDerivAt (fun v : ℝ => 2 * kc + kd + v * (kc - kd)) (1 * (kc - kd)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const (kc - kd)).const_add (2 * kc + kd)
  have h0 : 2 * kc + kd + 0 * (kc - kd) ≠ 0 := by simpa using h
  have hq := hN.div hD h0
  refine hq.congr_deriv ?_
  simp only [zero_mul, mul_zero, add_zero, sub_zero, one_mul, mul_one]
  rw [show kd + 2 * kc = 2 * kc + kd by ring]
  field_simp
  ring

/-! ## Stefan–Maxwell diffusion in a ternary mixture -/

/-- Flux of species 1 in an ideal ternary mixture from the two independent mole-fraction
gradients `g₁`, `g₂`. -/
def stefanMaxwellFlux (ct x1 x2 D12 D13 D23 g1 g2 : ℝ) : ℝ :=
  -ct * ((x1 / D12 + (1 - x1) / D23) * g1 + x1 * (1 / D12 - 1 / D13) * g2) /
    ((x2 / D12 + (1 - x2) / D13) * (x1 / D12 + (1 - x1) / D23) -
      x1 * x2 * (1 / D12 - 1 / D13) * (1 / D12 - 1 / D23))

/-- **The flux formula solves the Stefan–Maxwell equations.** If the mole fractions sum to
one, the diffusion fluxes sum to zero, and the fluxes satisfy the Stefan–Maxwell equations
for species 1 and 2, then (when the determinant is not zero) `J₁` is the spec's expression. -/
theorem stefanMaxwell_solves {ct x1 x2 x3 D12 D13 D23 g1 g2 J1 J2 J3 : ℝ}
    (hx : x1 + x2 + x3 = 1) (hJ : J1 + J2 + J3 = 0)
    (h1 : -ct * g1 = (x2 * J1 - x1 * J2) / D12 + (x3 * J1 - x1 * J3) / D13)
    (h2 : -ct * g2 = (x1 * J2 - x2 * J1) / D12 + (x3 * J2 - x2 * J3) / D23)
    (hdet : (x2 / D12 + (1 - x2) / D13) * (x1 / D12 + (1 - x1) / D23) -
      x1 * x2 * (1 / D12 - 1 / D13) * (1 / D12 - 1 / D23) ≠ 0) :
    J1 = stefanMaxwellFlux ct x1 x2 D12 D13 D23 g1 g2 := by
  obtain rfl : x3 = 1 - x1 - x2 := by linarith
  obtain rfl : J3 = -J1 - J2 := by linarith
  unfold stefanMaxwellFlux
  rw [eq_div_iff hdet]
  linear_combination (-(x1 / D12 + (1 - x1) / D23)) * h1 + (-(x1 * (1 / D12 - 1 / D13))) * h2

/-- Equal binary diffusivities (spec `limits[0]`): Fick's law `J₁ = −c_t D g₁`. -/
theorem stefanMaxwell_equal {D : ℝ} (ct x1 x2 g1 g2 : ℝ) (hD : D ≠ 0) :
    stefanMaxwellFlux ct x1 x2 D D D g1 g2 = -ct * D * g1 := by
  unfold stefanMaxwellFlux
  have e1 : x1 / D + (1 - x1) / D = 1 / D := by ring
  have e2 : x2 / D + (1 - x2) / D = 1 / D := by ring
  rw [sub_self, e1, e2, mul_zero, zero_mul, mul_zero, add_zero, sub_zero]
  field_simp

/-! ## Danckwerts surface-renewal coefficient -/

/-- Danckwerts mass-transfer coefficient written with the Gaussian integral as in the spec,
`√(D s/π) ∫₀^∞ 2 e^{−v²} dv`. -/
def danckwerts (D s : ℝ) : ℝ := √(D * s / π) * ∫ v in Set.Ioi (0 : ℝ), 2 * exp (-(v ^ 2))

/-- **The integral evaluated**: `k_L = √(D s)` (both of the spec's limits). -/
theorem danckwerts_eq {D s : ℝ} (h : 0 ≤ D * s) : danckwerts D s = √(D * s) := by
  unfold danckwerts
  have hg : ∫ v in Set.Ioi (0 : ℝ), exp (-(v ^ 2)) = √π / 2 := by
    have := integral_gaussian_Ioi 1
    simpa using this
  have hπ : 0 < √π := sqrt_pos.mpr pi_pos
  rw [integral_const_mul, hg, sqrt_div h]
  field_simp

/-! ## Knudsen pore diffusivity -/

/-- Knudsen diffusivity in a pore of radius `r`: `(2/3) r √(8RT/(πM))`. -/
def knudsen (r R T M : ℝ) : ℝ := 2 / 3 * r * √(8 * R * T / (π * M))

/-- The equivalent form quoted in the spec's limits: `(4/3) r √(2RT/(πM))`. -/
theorem knudsen_eq (r R T M : ℝ) : knudsen r R T M = 4 / 3 * r * √(2 * R * T / (π * M)) := by
  unfold knudsen
  rw [show 8 * R * T / (π * M) = 2 ^ 2 * (2 * R * T / (π * M)) by ring,
    sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  ring

end Stoodfast.Fields.Transport.ClosedForms

#print axioms Stoodfast.Fields.Transport.ClosedForms.casimirZiman_eq
#print axioms Stoodfast.Fields.Transport.ClosedForms.stefanCorrection_eq
#print axioms Stoodfast.Fields.Transport.ClosedForms.stefanCorrection_tendsto_one
#print axioms Stoodfast.Fields.Transport.ClosedForms.sutherland_tendsto_perfect_slip
#print axioms Stoodfast.Fields.Transport.ClosedForms.maxwellEucken_hasDerivAt_zero
#print axioms Stoodfast.Fields.Transport.ClosedForms.stefanMaxwell_solves
#print axioms Stoodfast.Fields.Transport.ClosedForms.danckwerts_eq
#print axioms Stoodfast.Fields.Transport.ClosedForms.knudsen_eq
