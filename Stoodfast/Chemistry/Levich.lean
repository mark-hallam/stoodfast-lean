/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Constants

/-!
# Chemistry layer · the Levich rotating-disk limiting current

The spec writes the mass-transport-limited current density at a rotating disk as

  `j = n F c D / (√(ν/ω) · ∫₀^∞ exp(−0.510232618867 (ν/D) t³/3) dt)`,

the leading-order (large Schmidt number) solution of the convective-diffusion equation near the
disk, where the axial velocity is quadratic in the distance from the wall with von Kármán's
coefficient `0.510232618867`. This file evaluates the integral in closed form with Euler's Gamma
function (`∫₀^∞ e^{−b t³} dt = b^{−1/3} Γ(4/3)`, Mathlib's `integral_exp_neg_mul_rpow`) and
proves the spec's closed form

  `j = n F c D^{2/3} ω^{1/2} ν^{−1/6} / (Γ(4/3) (3/0.510232618867)^{1/3})`,

i.e. the Levich equation `j = 0.6205 n F c D^{2/3} ω^{1/2} ν^{−1/6}`.

Sources: V. G. Levich, *Physicochemical Hydrodynamics* (Prentice-Hall, 1962), ch. II §11
(to check); A. J. Bard and L. R. Faulkner, *Electrochemical Methods*, 2nd ed., section 9.3
(eq. 9.3.22) (to check); T. von Kármán, *Z. Angew. Math. Mech.* 1 (1921) 233 (the velocity
field).

## Main results

* `levich_integral`: the Gamma-function evaluation `∫₀^∞ e^{−b t³} dt = b^{−1/3} Γ(4/3)`.
* `spec_levich_closed_form`: the spec's exact expression equals the closed form.
* `dim_levich`: units.

## Assumptions

The spec's integral representation (leading order in `Sc^{-1/3}`).

## Not proved

The convective-diffusion boundary-layer derivation itself; von Kármán's constant
`0.510232618867` (a numerical solution of the von Kármán ODEs, taken as given); Newman's
finite-Schmidt-number correction (an independent fit, not a limit of the exact expression).
-/

noncomputable section

namespace Stoodfast.Chemistry.Levich

open Real MeasureTheory Set

/-- **The Gamma-function evaluation**: `∫₀^∞ exp(−b t³) dt = b^{−1/3} Γ(4/3)` for `b > 0`. -/
theorem levich_integral {b : ℝ} (hb : 0 < b) :
    ∫ t in Ioi (0:ℝ), exp (-b * t ^ 3) = b ^ (-(1:ℝ) / 3) * Gamma (4 / 3) := by
  have h := integral_exp_neg_mul_rpow (p := 3) (by norm_num) hb
  rw [show (1:ℝ) / 3 + 1 = 4 / 3 by norm_num] at h
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only
  rw [show (t:ℝ) ^ (3:ℝ) = t ^ (3:ℕ) by exact_mod_cast rpow_natCast t 3]

/-- **The spec's integral form equals the Levich closed form.** -/
theorem spec_levich_closed_form {n F c D nu omega : ℝ} (hD : 0 < D) (hnu : 0 < nu)
    (homega : 0 < omega) :
    n * F * c * D / (sqrt (nu / omega) *
        ∫ t in Ioi (0:ℝ), exp (-0.510232618867 * (nu / D) * t ^ 3 / 3)) =
      n * F * c * D ^ ((2:ℝ) / 3) * omega ^ ((1:ℝ) / 2) * nu ^ (-(1:ℝ) / 6) /
        (Gamma (4 / 3) * (3 / 0.510232618867) ^ ((1:ℝ) / 3)) := by
  set β : ℝ := 0.510232618867
  have hβ : 0 < β := by norm_num [β]
  set b := β / 3 * nu * D⁻¹ with hbdef
  have hb : 0 < b := by positivity
  have hint : ∫ t in Ioi (0:ℝ), exp (-β * (nu / D) * t ^ 3 / 3) =
      b ^ (-(1:ℝ) / 3) * Gamma (4 / 3) := by
    rw [← levich_integral hb]
    congr 1; funext t; congr 1; rw [hbdef]; field_simp
  rw [hint]
  -- rpow bookkeeping
  have hb3 : b ^ (-(1:ℝ) / 3) =
      (3 / β) ^ ((1:ℝ) / 3) * D ^ ((1:ℝ) / 3) * nu ^ (-(1:ℝ) / 3) := by
    rw [hbdef, mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
      inv_rpow hD.le, ← rpow_neg hD.le, show -(-(1:ℝ) / 3) = 1 / 3 by ring,
      show (β / 3) ^ (-(1:ℝ) / 3) = (3 / β) ^ ((1:ℝ) / 3) by
        rw [show -(1:ℝ) / 3 = -(1 / 3) by ring, rpow_neg (by positivity),
          ← inv_rpow (by positivity), inv_div]]
    ring
  have hsq : sqrt (nu / omega) = nu ^ ((1:ℝ) / 2) * (omega ^ ((1:ℝ) / 2))⁻¹ := by
    rw [sqrt_eq_rpow, div_rpow hnu.le homega.le, div_eq_mul_inv]
  have hD3 : D = D ^ ((1:ℝ) / 3) * D ^ ((2:ℝ) / 3) := by
    rw [← rpow_add hD]; norm_num
  have hnu6 : nu ^ ((1:ℝ) / 2) * nu ^ (-(1:ℝ) / 3) = (nu ^ (-(1:ℝ) / 6))⁻¹ := by
    rw [← rpow_add hnu, ← rpow_neg hnu.le]; norm_num
  rw [hb3, hsq]
  have h1 := rpow_pos_of_pos hD ((1:ℝ) / 3)
  have h2 := rpow_pos_of_pos hD ((2:ℝ) / 3)
  have h3 := rpow_pos_of_pos hnu ((1:ℝ) / 2)
  have h4 := rpow_pos_of_pos hnu (-(1:ℝ) / 3)
  have h5 := rpow_pos_of_pos hnu (-(1:ℝ) / 6)
  have h6 := rpow_pos_of_pos homega ((1:ℝ) / 2)
  have h7 : 0 < (3 / β) ^ ((1:ℝ) / 3) := rpow_pos_of_pos (by positivity) _
  have hG : 0 < Gamma (4 / 3) := Gamma_pos_of_pos (by norm_num)
  have h4' : nu ^ (-(1:ℝ) / 3) = (nu ^ (-(1:ℝ) / 6))⁻¹ / nu ^ ((1:ℝ) / 2) := by
    rw [← hnu6]; field_simp
  nth_rewrite 1 [hD3]
  rw [h4']
  field_simp

/-! ## Units -/

open Dim

/-- `F c D^{2/3} ω^{1/2} ν^{−1/6}` is a current density (A m⁻²). -/
theorem dim_levich :
    (charge * N⁻¹) * concentration * diffusivity.qpow (2 / 3) * frequency.qpow (1 / 2) *
      diffusivity.qpow (-1 / 6) = I * L ^ (-2 : ℤ) := by
  dim_eq

end Stoodfast.Chemistry.Levich

end

#print axioms Stoodfast.Chemistry.Levich.levich_integral
#print axioms Stoodfast.Chemistry.Levich.spec_levich_closed_form
#print axioms Stoodfast.Chemistry.Levich.dim_levich
