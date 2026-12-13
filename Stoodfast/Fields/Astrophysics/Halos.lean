/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · astrophysics · halos and lenses

The singular isothermal sphere, the Navarro–Frenk–White (NFW) circular velocity and the
point-lens magnification.

Specs covered: `isothermal-sphere-density-profile`, `nfw-circular-velocity`,
`point-lens-microlensing-magnification`.

## Main results

* `sisMass_hasDerivAt`, `sis_hydrostatic`: the density `σ²/(2πG r²)` with enclosed mass
  `2σ² r/G` satisfies mass continuity `M' = 4π r² ρ` and isothermal hydrostatic equilibrium
  `σ² ρ' = −ρ G M/r²`.
* `sis_flat_rotation`: its circular speed squared `G M(r)/r` is `2σ²` at every radius.
* `nfwMu_hasDerivAt`: the NFW mass function `μ(x) = ln(1 + x) − x/(1 + x)` has derivative
  `x/(1 + x)²`, the NFW density shape times `x²`.
* `nfwMu_pos`: `μ(c) > 0` for `c > 0`.
* `nfw_virial`: at `r = r₂₀₀` the circular speed is exactly `√(G M₂₀₀/r₂₀₀)`.
* `pointLens_sq`, `one_lt_pointLens`: `A² = 1 + 4/(u²(u² + 4))`, so `A > 1`.
* `pointLens_high`, `pointLens_weak`: `A u → 1` as `u → 0` and `A → 1` as `u → ∞`.

## Assumptions

A self-gravitating gas with constant velocity dispersion in hydrostatic equilibrium (the
equations are stated in the theorems); the NFW density profile; the point-mass lens
magnification formula as the definition (the lens equation is not formalised).

## Not proved

That the regular isothermal sphere approaches the singular one; the NFW inner-cusp limit;
the second-order weak-lensing form `1 + 2/u⁴`.
-/

noncomputable section

namespace Stoodfast.Fields.Astrophysics.Halos

open Real Filter Topology

/-! ## Singular isothermal sphere -/

/-- The spec's density `ρ(r) = σ²/(2πG r²)`. -/
def sisDensity (sigma G r : ℝ) : ℝ := sigma ^ 2 / (2 * π * G * r ^ 2)

/-- Mass enclosed within radius `r`, `M(r) = 2σ² r/G`. -/
def sisMass (sigma G r : ℝ) : ℝ := 2 * sigma ^ 2 * r / G

/-- **Mass continuity.** `M'(r) = 4π r² ρ(r)`. -/
theorem sisMass_hasDerivAt {G r : ℝ} (sigma : ℝ) (hG : G ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (sisMass sigma G) (4 * π * r ^ 2 * sisDensity sigma G r) r := by
  have hpi : π ≠ 0 := pi_ne_zero
  have h := ((hasDerivAt_id' r).const_mul (2 * sigma ^ 2)).div_const G
  refine h.congr_deriv ?_
  simp only [sisDensity]
  field_simp
  ring

/-- **Isothermal hydrostatic equilibrium.** `ρ'(r) = −ρ(r) G M(r)/(σ² r²)`, i.e.
`σ² dρ/dr = −ρ G M/r²` with pressure `P = σ² ρ`. -/
theorem sis_hydrostatic {sigma G r : ℝ} (hs : sigma ≠ 0) (hG : G ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (sisDensity sigma G)
      (-(sisDensity sigma G r * G * sisMass sigma G r) / (sigma ^ 2 * r ^ 2)) r := by
  have hpi : π ≠ 0 := pi_ne_zero
  have hden : 2 * π * G * r ^ 2 ≠ 0 := by positivity
  have h := (hasDerivAt_const r (sigma ^ 2)).div
    ((hasDerivAt_pow 2 r).const_mul (2 * π * G)) hden
  refine h.congr_deriv ?_
  simp only [sisDensity, sisMass]
  norm_num
  field_simp

/-- **Flat rotation curve.** The circular speed squared `G M(r)/r` equals `2σ²`. -/
theorem sis_flat_rotation {G r : ℝ} (sigma : ℝ) (hG : G ≠ 0) (hr : r ≠ 0) :
    G * sisMass sigma G r / r = 2 * sigma ^ 2 := by
  simp only [sisMass]
  field_simp

/-! ## NFW circular velocity -/

/-- The NFW mass function `μ(x) = ln(1 + x) − x/(1 + x)`. -/
def nfwMu (x : ℝ) : ℝ := log (1 + x) - x / (1 + x)

/-- The spec's circular velocity
`√(G M₂₀₀/r · μ(c r/r₂₀₀)/μ(c))`. -/
def nfwVc (G M200 r r200 c : ℝ) : ℝ := √(G * M200 / r * nfwMu (c * r / r200) / nfwMu c)

/-- `μ'(x) = x/(1 + x)²`: the enclosed mass grows as the NFW density `∝ 1/(x(1 + x)²)` times
`x²`. -/
theorem nfwMu_hasDerivAt {x : ℝ} (hx : -1 < x) : HasDerivAt nfwMu (x / (1 + x) ^ 2) x := by
  have h1 : 1 + x ≠ 0 := by linarith
  have ha := (hasDerivAt_id' x).const_add 1
  have h := (ha.log h1).sub ((hasDerivAt_id' x).div ha h1)
  refine h.congr_deriv ?_
  field_simp
  ring

/-- The mass function is positive for `c > 0`. -/
theorem nfwMu_pos {c : ℝ} (hc : 0 < c) : 0 < nfwMu c := by
  have h1 : 0 < 1 + c := by linarith
  have h2 : (1 + c)⁻¹ ≠ 1 := by
    intro h
    rw [inv_eq_one] at h
    linarith
  have h := log_lt_sub_one_of_pos (inv_pos.mpr h1) h2
  rw [log_inv] at h
  have e : c / (1 + c) = 1 - (1 + c)⁻¹ := by
    field_simp
    ring
  rw [nfwMu, e]
  linarith

/-- **At the virial radius** (spec `limits[1]`): `v_c(r₂₀₀) = √(G M₂₀₀/r₂₀₀)` exactly. -/
theorem nfw_virial {r200 c : ℝ} (G M200 : ℝ) (hr : r200 ≠ 0) (hc : 0 < c) :
    nfwVc G M200 r200 r200 c = √(G * M200 / r200) := by
  rw [nfwVc, mul_div_cancel_right₀ _ hr, mul_div_assoc, div_self (nfwMu_pos hc).ne', mul_one]

/-! ## Point-lens magnification -/

/-- Point-lens magnification as a function of `w = u²`: `(w + 2)/(√w √(w + 4))`. -/
def pointLens (w : ℝ) : ℝ := (w + 2) / (√w * √(w + 4))

/-- The spec's magnification at time `t`, with `u² = u₀² + ((t − t₀)/t_E)²`. -/
def magnification (u0 t t0 tE : ℝ) : ℝ := pointLens (u0 ^ 2 + ((t - t0) / tE) ^ 2)

/-- The magnification is positive. -/
theorem pointLens_pos {w : ℝ} (hw : 0 < w) : 0 < pointLens w := by
  unfold pointLens
  positivity

/-- `A² = 1 + 4/(u²(u² + 4))`. -/
theorem pointLens_sq {w : ℝ} (hw : 0 < w) : pointLens w ^ 2 = 1 + 4 / (w * (w + 4)) := by
  rw [pointLens, div_pow, mul_pow, sq_sqrt hw.le, sq_sqrt (by linarith)]
  field_simp
  ring

/-- **The lens always brightens.** `A > 1` for every finite separation. -/
theorem one_lt_pointLens {w : ℝ} (hw : 0 < w) : 1 < pointLens w := by
  have h1 : 1 < pointLens w ^ 2 := by
    rw [pointLens_sq hw]
    have : 0 < 4 / (w * (w + 4)) := by positivity
    linarith
  have hp := pointLens_pos hw
  by_contra h
  have h' : pointLens w ≤ 1 := not_lt.mp h
  nlinarith

/-- **High magnification** (spec `limits[0]`): `A u → 1` as `u → 0`, i.e. `A ≈ 1/u`. -/
theorem pointLens_high : Tendsto (fun w => pointLens w * √w) (𝓝[>] 0) (𝓝 1) := by
  have h4 : √((0 : ℝ) + 4) = 2 := by
    rw [show ((0 : ℝ) + 4) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hg : Tendsto (fun w : ℝ => (w + 2) / √(w + 4)) (𝓝 0) (𝓝 ((0 + 2) / √(0 + 4))) :=
    (tendsto_id.add_const 2).div (tendsto_id.add_const 4).sqrt (by rw [h4]; norm_num)
  rw [h4] at hg
  norm_num at hg
  refine (hg.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : 0 < w := hw
  have hs : √w ≠ 0 := (sqrt_pos.mpr hw').ne'
  have hs4 : √(w + 4) ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
  simp only [pointLens]
  field_simp

/-- **Weak lensing** (spec `limits[1]`, leading order): `A → 1` as `u → ∞`. -/
theorem pointLens_weak : Tendsto pointLens atTop (𝓝 1) := by
  have ha : Tendsto (fun w : ℝ => 4 / w) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hb : Tendsto (fun w : ℝ => 1 / (w + 4)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 4 tendsto_id)
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add (ha.mul hb)).sqrt
  rw [mul_zero, add_zero, sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  rw [div_mul_div_comm, mul_one, ← pointLens_sq hw, sqrt_sq (pointLens_pos hw).le]

end Stoodfast.Fields.Astrophysics.Halos

end

#print axioms Stoodfast.Fields.Astrophysics.Halos.sis_hydrostatic
#print axioms Stoodfast.Fields.Astrophysics.Halos.sisMass_hasDerivAt
#print axioms Stoodfast.Fields.Astrophysics.Halos.nfwMu_hasDerivAt
#print axioms Stoodfast.Fields.Astrophysics.Halos.nfw_virial
#print axioms Stoodfast.Fields.Astrophysics.Halos.one_lt_pointLens
#print axioms Stoodfast.Fields.Astrophysics.Halos.pointLens_high
#print axioms Stoodfast.Fields.Astrophysics.Halos.pointLens_weak
