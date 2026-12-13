/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · electrochemistry · electrolytes, solvation and cell resistance

Closed forms from electrolyte theory, each stated exactly as in its library spec, with the
spec's limits proved from the exact expression and, where the model is short, the formula
derived from the model.

## Main results

* `ambipolar_of_zero_current`: the Nernst–Hartley salt diffusivity
  `(z₊ + z₋) D₊ D₋ / (z₊ D₊ + z₋ D₋)` follows from the two Nernst–Planck fluxes,
  electroneutrality and zero current (spec `ambipolar-binary-electrolyte-diffusivity`).
* `ambipolar_equal`, `ambipolar_tendsto_fast_cation`, `ambipolar_symmetric_fast_cation`:
  its two stated limits.
* `born_eq_self_energy_difference`, `born_tendsto_conductor`: the Born solvation energy is the
  difference of two charging energies, and tends to `−z²e²/(8π ε₀ a)` as `ε_r → ∞`
  (spec `born-solvation-energy`).
* `marcus_tendsto_far_apart`, `marcus_tendsto_polar`: both stated limits of the Marcus
  outer-sphere reorganization energy (spec `marcus-outer-sphere-reorganization-energy`).
* `newman_tendsto_distant`, `newman_finite_distance`: Newman's disk resistance tends to
  `1/(4 κ r₀)`, and equals that value minus `arctan(1/ξ)/(2π κ r₀)` exactly
  (spec `newman-disk-ohmic-resistance`).
* `peukert_exponent_one`, `peukert_rated`, `peukert_invariant`: Peukert's law reduces to
  `C/I` at `k = 1`, gives the rated time at the rated current, and `I^k t` does not depend on
  the current (spec `peukert-law`).
* `warburg_symmetric`, `warburg_tendsto_excess_reduced`: the two stated limits of the
  semi-infinite Warburg impedance magnitude (spec `semi-infinite-warburg-impedance`).

## Assumptions

Physical constants (`F`, `R`, `e`, `ε₀`) enter as real parameters, so every statement holds
for their SI values. The Nernst–Planck flux law for dilute ions is a hypothesis of
`ambipolar_of_zero_current`. The Born, Marcus, Newman, Peukert and Warburg formulas are taken
as definitions (Bard and Faulkner, *Electrochemical Methods*, 2nd ed., Wiley 2001, and Newman
and Thomas-Alyea, *Electrochemical Systems*, 3rd ed., Wiley 2004; sections to check).

## Not proved

The continuum electrostatics behind the Born and Marcus formulas, the potential problem behind
Newman's resistance, the diffusion problem behind the Warburg impedance, and Peukert's law
itself (it is empirical). Newman's third stated limit (thin layer) is not formalised.
-/

noncomputable section

namespace Stoodfast.Fields.Electrochemistry.Electrolytes

open Real Filter Topology

/-- `c / x → 0` as `x → ∞`. -/
lemma tendsto_const_div_id_atTop (c : ℝ) : Tendsto (fun x : ℝ => c / x) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

/-! ## Ambipolar (Nernst–Hartley) diffusivity of a binary electrolyte -/

/-- The salt diffusion coefficient `(z₊ + z₋) D₊ D₋ / (z₊ D₊ + z₋ D₋)` of a binary electrolyte
(charge numbers as magnitudes). -/
def ambipolar (zp zn Dp Dn : ℝ) : ℝ := (zp + zn) * Dp * Dn / (zp * Dp + zn * Dn)

/-- **Nernst–Hartley relation, derived.** Let a salt of concentration `c` give `νp c` cations
and `νn c` anions with `zp νp = zn νn` (electroneutrality). Write `g` for the salt
concentration gradient and `X` for `c F E /(R T)` with `E` the potential gradient. If the ion
fluxes obey the Nernst–Planck law, `Jp = −Dp (νp g + zp νp X)` and
`Jn = −Dn (νn g − zn νn X)`, and no current flows (`zp Jp = zn Jn`), then the cation flux is
`−D_amb · νp g` with `D_amb` the ambipolar diffusivity: the salt diffuses with one
coefficient. -/
theorem ambipolar_of_zero_current {zp zn Dp Dn νp νn g X Jp Jn : ℝ} (hzp : 0 < zp)
    (hzn : 0 < zn) (hDp : 0 < Dp) (hDn : 0 < Dn) (hνp : 0 < νp)
    (hneut : zp * νp = zn * νn)
    (hJp : Jp = -Dp * (νp * g + zp * νp * X)) (hJn : Jn = -Dn * (νn * g - zn * νn * X))
    (hzero : zp * Jp = zn * Jn) :
    Jp = -ambipolar zp zn Dp Dn * (νp * g) := by
  subst hJp hJn
  have hden : zp * Dp + zn * Dn ≠ 0 := by positivity
  have hq : zp * νp ≠ 0 := by positivity
  have h0 : zp * νp * (X * (zp * Dp + zn * Dn) - (Dn - Dp) * g) = 0 := by
    linear_combination (-1 : ℝ) * hzero + Dn * (zn * X - g) * hneut
  have hX : X * (zp * Dp + zn * Dn) - (Dn - Dp) * g = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hq
    · exact h
  unfold ambipolar
  have hr : -((zp + zn) * Dp * Dn / (zp * Dp + zn * Dn)) * (νp * g) =
      -((zp + zn) * Dp * Dn * (νp * g)) / (zp * Dp + zn * Dn) := by ring
  rw [hr, eq_div_iff hden]
  linear_combination (-Dp * νp * zp) * hX

/-- Equal ionic diffusivities (spec `limits[0]`): the salt diffuses as either ion does. -/
theorem ambipolar_equal {zp zn D : ℝ} (hz : zp + zn ≠ 0) (hD : D ≠ 0) :
    ambipolar zp zn D D = D := by
  unfold ambipolar
  have h : zp * D + zn * D ≠ 0 := by rw [← add_mul]; exact mul_ne_zero hz hD
  rw [div_eq_iff h]
  ring

/-- Very fast cation: as `D₊ → ∞` the salt diffusivity tends to `(z₊ + z₋) D₋ / z₊`; the slow
anion controls. -/
theorem ambipolar_tendsto_fast_cation {zp zn Dn : ℝ} (hzp : 0 < zp) (hzn : 0 ≤ zn)
    (hDn : 0 ≤ Dn) :
    Tendsto (fun Dp => ambipolar zp zn Dp Dn) atTop (𝓝 ((zp + zn) * Dn / zp)) := by
  have h0 : Tendsto (fun Dp : ℝ => zn * Dn / Dp) atTop (𝓝 0) := tendsto_const_div_id_atTop _
  have h1 : Tendsto (fun Dp : ℝ => (zp + zn) * Dn / (zp + zn * Dn / Dp)) atTop
      (𝓝 ((zp + zn) * Dn / (zp + 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add h0) (by simpa using hzp.ne')
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Dp hDp
  unfold ambipolar
  have h2 : zp * Dp + zn * Dn ≠ 0 := by positivity
  have h3 : zp + zn * Dn / Dp = (zp * Dp + zn * Dn) / Dp := by field_simp
  rw [h3, div_div_eq_mul_div]
  ring

/-- Very fast cation in a symmetric (`z:z`) salt (spec `limits[1]`): the limit is `2 D₋`. -/
theorem ambipolar_symmetric_fast_cation {z Dn : ℝ} (hz : 0 < z) (hDn : 0 ≤ Dn) :
    Tendsto (fun Dp => ambipolar z z Dp Dn) atTop (𝓝 (2 * Dn)) := by
  have h := ambipolar_tendsto_fast_cation (Dn := Dn) hz hz.le hDn
  have e : (z + z) * Dn / z = 2 * Dn := by rw [div_eq_iff hz.ne']; ring
  rwa [e] at h

/-! ## Born solvation energy -/

/-- Born solvation energy of an ion of charge `z e` and radius `a` in a solvent of relative
permittivity `ε_r`: `−z² e² (1 − 1/ε_r)/(8π ε₀ a)`. -/
def born (z e eps0 a epsr : ℝ) : ℝ := -z ^ 2 * e ^ 2 * (1 - 1 / epsr) / (8 * π * eps0 * a)

/-- The Born energy is the charging (self) energy `q²/(8π ε a)` of the sphere in the solvent
minus the same in vacuum. -/
theorem born_eq_self_energy_difference (z e eps0 a epsr : ℝ) :
    born z e eps0 a epsr =
      (z * e) ^ 2 / (8 * π * (eps0 * epsr) * a) - (z * e) ^ 2 / (8 * π * eps0 * a) := by
  unfold born
  ring

/-- Conductor limit (spec `limits[0]`): as `ε_r → ∞` the Born energy tends to
`−z² e²/(8π ε₀ a)`. -/
theorem born_tendsto_conductor (z e eps0 a : ℝ) :
    Tendsto (fun epsr => born z e eps0 a epsr) atTop
      (𝓝 (-z ^ 2 * e ^ 2 / (8 * π * eps0 * a))) := by
  have h := ((((tendsto_const_div_id_atTop 1).const_sub 1).const_mul
    (-z ^ 2 * e ^ 2)).div_const (8 * π * eps0 * a))
  simp only [sub_zero, mul_one] at h
  exact h

/-! ## Marcus outer-sphere reorganization energy -/

/-- Marcus two-sphere outer reorganization energy
`e²/(4π ε₀) (1/(2a₁) + 1/(2a₂) − 1/R)(1/ε_op − 1/ε_s)`. -/
def marcusLambda (e eps0 a1 a2 R epsop epss : ℝ) : ℝ :=
  e ^ 2 / (4 * π * eps0) * (1 / (2 * a1) + 1 / (2 * a2) - 1 / R) * (1 / epsop - 1 / epss)

/-- Reactants far apart (spec `limits[0]`): as `R → ∞` the cross term drops out. -/
theorem marcus_tendsto_far_apart (e eps0 a1 a2 epsop epss : ℝ) :
    Tendsto (fun R => marcusLambda e eps0 a1 a2 R epsop epss) atTop
      (𝓝 (e ^ 2 / (8 * π * eps0) * (1 / a1 + 1 / a2) * (1 / epsop - 1 / epss))) := by
  have h := ((((tendsto_const_div_id_atTop 1).const_sub (1 / (2 * a1) + 1 / (2 * a2))).const_mul
    (e ^ 2 / (4 * π * eps0))).mul_const (1 / epsop - 1 / epss))
  have e' : e ^ 2 / (8 * π * eps0) * (1 / a1 + 1 / a2) * (1 / epsop - 1 / epss) =
      e ^ 2 / (4 * π * eps0) * (1 / (2 * a1) + 1 / (2 * a2) - 0) * (1 / epsop - 1 / epss) := by
    ring
  rw [e']
  exact h

/-- Very polar solvent (spec `limits[1]`): as `ε_s → ∞` the Pekar factor tends to
`1/ε_op`. -/
theorem marcus_tendsto_polar (e eps0 a1 a2 R epsop : ℝ) :
    Tendsto (fun epss => marcusLambda e eps0 a1 a2 R epsop epss) atTop
      (𝓝 (e ^ 2 / (4 * π * eps0) * (1 / (2 * a1) + 1 / (2 * a2) - 1 / R) / epsop)) := by
  have h := (((tendsto_const_div_id_atTop 1).const_sub (1 / epsop)).const_mul
    (e ^ 2 / (4 * π * eps0) * (1 / (2 * a1) + 1 / (2 * a2) - 1 / R)))
  have e' : e ^ 2 / (4 * π * eps0) * (1 / (2 * a1) + 1 / (2 * a2) - 1 / R) / epsop =
      e ^ 2 / (4 * π * eps0) * (1 / (2 * a1) + 1 / (2 * a2) - 1 / R) * (1 / epsop - 0) := by
    ring
  rw [e']
  exact h

/-! ## Newman's ohmic resistance of a disk electrode -/

/-- Resistance between a disk of radius `r₀` and a counter-electrode on the oblate-spheroidal
surface `ξ = ξ_c`, in a medium of conductivity `κ`: `arctan ξ_c /(2π κ r₀)`. -/
def newmanResistance (κ r0 ξ : ℝ) : ℝ := arctan ξ / (2 * π * κ * r0)

/-- Distant counter-electrode (spec `limits[0]`): the resistance tends to Newman's
`1/(4 κ r₀)`. -/
theorem newman_tendsto_distant {κ r0 : ℝ} (hκ : 0 < κ) (hr : 0 < r0) :
    Tendsto (fun ξ => newmanResistance κ r0 ξ) atTop (𝓝 (1 / (4 * κ * r0))) := by
  have h := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).div_const (2 * π * κ * r0)
  have e' : 1 / (4 * κ * r0) = π / 2 / (2 * π * κ * r0) := by
    rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [e']
  exact h

/-- Exact finite-distance form: for `ξ > 0`,
`R = 1/(4 κ r₀) − arctan(1/ξ)/(2π κ r₀)`. Since `arctan(1/ξ) ≤ 1/ξ`, this gives the spec's
second limit `1/(4 κ r₀) − 1/(2π κ r₀ ξ)` to first order in `1/ξ`. -/
theorem newman_finite_distance {κ r0 ξ : ℝ} (hκ : 0 < κ) (hr : 0 < r0) (hξ : 0 < ξ) :
    newmanResistance κ r0 ξ = 1 / (4 * κ * r0) - arctan (1 / ξ) / (2 * π * κ * r0) := by
  unfold newmanResistance
  rw [one_div ξ, arctan_inv_of_pos hξ]
  field_simp
  ring

/-! ## Peukert's law -/

/-- Peukert discharge time `H (C/(I H))^k` at constant current `I`, for rated capacity `C` at
rated time `H` and Peukert exponent `k`. -/
def peukert (I H C k : ℝ) : ℝ := H * (C / (I * H)) ^ k

/-- Ideal battery (spec `limits[0]`): at `k = 1` the time is `C/I`. -/
theorem peukert_exponent_one {I H C : ℝ} (hH : H ≠ 0) : peukert I H C 1 = C / I := by
  unfold peukert
  rw [rpow_one]
  field_simp

/-- Discharge at the rated current `I = C/H` (spec `limits[1]`) lasts the rated time `H`. -/
theorem peukert_rated {H C : ℝ} (hH : H ≠ 0) (hC : C ≠ 0) (k : ℝ) :
    peukert (C / H) H C k = H := by
  unfold peukert
  have h : C / (C / H * H) = 1 := by field_simp
  rw [h, one_rpow, mul_one]

/-- **Peukert's invariant.** `I^k · t` is the same at every current: it equals
`H (C/H)^k`. -/
theorem peukert_invariant {I H C : ℝ} (hI : 0 < I) (hH : 0 < H) (hC : 0 ≤ C) (k : ℝ) :
    I ^ k * peukert I H C k = H * (C / H) ^ k := by
  unfold peukert
  have h : C / (I * H) = C / H / I := by field_simp
  have hIk : I ^ k ≠ 0 := (rpow_pos_of_pos hI k).ne'
  rw [h, div_rpow (div_nonneg hC hH.le) hI.le]
  field_simp

/-! ## Semi-infinite Warburg impedance -/

/-- Magnitude of the semi-infinite Warburg impedance,
`(R T/(n² F² A √2)) (1/(C_O √D_O) + 1/(C_R √D_R)) √(2/ω)`. -/
def warburg (R T n F A CO CR DO DR ω : ℝ) : ℝ :=
  (R * T / (n ^ 2 * F ^ 2 * A * √2)) * (1 / (CO * √DO) + 1 / (CR * √DR)) * √(2 / ω)

/-- The `√2` factors cancel: `|Z_W| = (R T/(n² F² A)) (1/(C_O √D_O) + 1/(C_R √D_R))/√ω`. -/
theorem warburg_eq (R T n F A CO CR DO DR ω : ℝ) :
    warburg R T n F A CO CR DO DR ω =
      R * T / (n ^ 2 * F ^ 2 * A) * (1 / (CO * √DO) + 1 / (CR * √DR)) / √ω := by
  unfold warburg
  have h2 : √(2 : ℝ) ≠ 0 := by positivity
  rw [sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp

/-- Symmetric redox couple (spec `limits[1]`): equal concentrations and diffusivities. -/
theorem warburg_symmetric (R T n F A CO DO ω : ℝ) (hD : 0 ≤ DO) :
    warburg R T n F A CO CO DO DO ω = 2 * R * T / (n ^ 2 * F ^ 2 * A * CO * √(DO * ω)) := by
  rw [warburg_eq, sqrt_mul hD]
  ring

/-- Excess reduced species (spec `limits[0]`): as `C_R → ∞` only the oxidized species
limits the impedance. -/
theorem warburg_tendsto_excess_reduced (R T n F A CO DO ω : ℝ) {DR : ℝ} (hD : 0 ≤ DO) :
    Tendsto (fun CR => warburg R T n F A CO CR DO DR ω) atTop
      (𝓝 (R * T / (n ^ 2 * F ^ 2 * A * CO * √(DO * ω)))) := by
  have h0 : Tendsto (fun CR : ℝ => 1 / √DR / CR) atTop (𝓝 0) := tendsto_const_div_id_atTop _
  have h := (((h0.const_add (1 / (CO * √DO))).const_mul (R * T / (n ^ 2 * F ^ 2 * A))).div_const
    (√ω))
  have e : ∀ CR : ℝ, warburg R T n F A CO CR DO DR ω =
      R * T / (n ^ 2 * F ^ 2 * A) * (1 / (CO * √DO) + 1 / √DR / CR) / √ω := by
    intro CR
    rw [warburg_eq]
    ring
  simp only [e]
  convert h using 2
  rw [sqrt_mul hD]
  ring

end Stoodfast.Fields.Electrochemistry.Electrolytes

#print axioms Stoodfast.Fields.Electrochemistry.Electrolytes.ambipolar_of_zero_current
#print axioms Stoodfast.Fields.Electrochemistry.Electrolytes.ambipolar_symmetric_fast_cation
#print axioms Stoodfast.Fields.Electrochemistry.Electrolytes.born_tendsto_conductor
#print axioms Stoodfast.Fields.Electrochemistry.Electrolytes.marcus_tendsto_far_apart
#print axioms Stoodfast.Fields.Electrochemistry.Electrolytes.newman_finite_distance
#print axioms Stoodfast.Fields.Electrochemistry.Electrolytes.peukert_invariant
#print axioms Stoodfast.Fields.Electrochemistry.Electrolytes.warburg_tendsto_excess_reduced
