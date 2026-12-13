/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · electrochemistry · diffusion-controlled currents and transition times

Closed forms for diffusion to an electrode, each stated exactly as in its library spec, with
the spec's limits proved and the links between the formulas made explicit.

## Main results

* `cottrellSphere_tendsto_long_time`, `cottrellSphere_tendsto_planar`: the spherical Cottrell
  current tends to the steady state `n F A D c/r₀` at long time and to the planar Cottrell
  current `n F A c √(D/(π t))` at large radius (spec `cottrell-spherical-chronoamperometry`).
* `anson_hasDerivAt`: the Anson charge is an antiderivative in time of the spherical Cottrell
  current; `anson_tendsto_planar`: its large-radius limit
  (spec `anson-chronocoulometric-charge`).
* `sand_surface_concentration_zero`, `sand_constancy`: at the Sand time the surface
  concentration `c − 2 i √t/(n F √(π D))` is zero, and `i √τ/c = n F √(π D)/2` at every
  current (spec `sand-chronopotentiometric-transition-time`).
* `karaoglanoff_quarter`, `karaoglanoff_eq_early`, `karaoglanoff_tendsto_early`: the
  potential equals `E_q` at a quarter of the transition time; an exact split into the spec's
  early-time form plus a correction that vanishes as `t → 0`
  (spec `karaoglanoff-chronopotentiometric-potential`).
* `migration_binary`, `migration_tendsto_excess`: the migration-enhanced limiting current is
  twice the diffusion value with no supporting electrolyte and tends to the diffusion value
  with excess supporting electrolyte (spec `migration-enhanced-limiting-current`).
* `kouteckyLevich_tendsto_fast_kinetics`, `kouteckyLevich_tendsto_fast_rotation`,
  `kouteckyLevich_lt_kinetic`, `kouteckyLevich_lt_levich`: limits and bounds of the
  Koutecký–Levich current (spec `koutecky-levich-kinetic-current`).
* `concOverpotential_hasDerivAt_zero`, `exp_concOverpotential`: the concentration
  overpotential has slope `−R T/(n F i_L)` at zero current, and is exactly the Nernst
  potential of the surface-to-bulk ratio `1 − i/i_L`
  (spec `concentration-overpotential-limiting-current`).

## Assumptions

`F`, `R` are real parameters. The current, charge and potential laws are taken as definitions
(Bard and Faulkner, *Electrochemical Methods*, 2nd ed., Wiley 2001, chapters 1, 5, 8 and 9, to
check). The Sand surface-concentration law `c − 2 i √t/(n F √(π D))` is stated inside
`sand_surface_concentration_zero`.

## Not proved

The diffusion problems (Fick's second law with the stated boundary conditions) that these
closed forms solve; the spec's second limits for the Anson charge and the Karaoglanoff
potential.
-/

noncomputable section

namespace Stoodfast.Fields.Electrochemistry.DiffusionCurrents

open Real Filter Topology

/-- `D/√(π D t) = √(D/(π t))` for positive `D`, `t`. -/
lemma div_sqrt_pi_mul {D t : ℝ} (hD : 0 < D) (ht : 0 < t) : D / √(π * D * t) = √(D / (π * t)) := by
  have hpt : 0 < π * t := by positivity
  rw [show π * D * t = D * (π * t) by ring, sqrt_mul hD.le, sqrt_div hD.le,
    div_eq_div_iff (by positivity) (by positivity), ← mul_assoc, mul_self_sqrt hD.le]

/-! ## Cottrell current at a sphere and the Anson charge -/

/-- Diffusion-limited current at a sphere of radius `r₀`: `n F A D c (1/√(π D t) + 1/r₀)`. -/
def cottrellSphere (n F A D c t r0 : ℝ) : ℝ := n * F * A * D * c * (1 / √(π * D * t) + 1 / r0)

/-- Long time (spec `limits[1]`): the current tends to the steady state `n F A D c/r₀`. -/
theorem cottrellSphere_tendsto_long_time {D : ℝ} (n F A c r0 : ℝ) (hD : 0 < D) :
    Tendsto (fun t => cottrellSphere n F A D c t r0) atTop (𝓝 (n * F * A * D * c / r0)) := by
  have hs : Tendsto (fun t : ℝ => √(π * D * t)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop (by positivity : 0 < π * D))
  have h := (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hs).add_const (1 / r0)).const_mul
    (n * F * A * D * c)
  rw [zero_add, mul_one_div] at h
  exact h

/-- Large radius (spec `limits[0]`): the current tends to the planar Cottrell current
`n F A c √(D/(π t))`. -/
theorem cottrellSphere_tendsto_planar {D t : ℝ} (n F A c : ℝ) (hD : 0 < D) (ht : 0 < t) :
    Tendsto (fun r0 => cottrellSphere n F A D c t r0) atTop
      (𝓝 (n * F * A * c * √(D / (π * t)))) := by
  have h := (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).const_add
    (1 / √(π * D * t))).const_mul (n * F * A * D * c)
  have e : n * F * A * c * √(D / (π * t)) = n * F * A * D * c * (1 / √(π * D * t) + 0) := by
    rw [← div_sqrt_pi_mul hD ht]
    ring
  rw [e]
  exact h

/-- Chronocoulometric charge at a sphere with double-layer and adsorbed-species terms,
`n F A c (2 √(D t/π) + D t/r₀) + Q_dl + n F A Γ`. -/
def anson (n F A c D t r0 Qdl Γ : ℝ) : ℝ :=
  n * F * A * c * (2 * √(D * t / π) + D * t / r0) + Qdl + n * F * A * Γ

/-- **The Anson charge integrates the Cottrell current.** For `D, t > 0` the time derivative
of the charge is the spherical Cottrell current. -/
theorem anson_hasDerivAt {D t : ℝ} (n F A c r0 Qdl Γ : ℝ) (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (fun t => anson n F A c D t r0 Qdl Γ) (cottrellSphere n F A D c t r0) t := by
  have hlin : HasDerivAt (fun t : ℝ => D * t / π) (D * 1 / π) t :=
    ((hasDerivAt_id t).const_mul D).div_const π
  have hpos : 0 < D * t / π := by positivity
  have hsq := hlin.sqrt hpos.ne'
  have hlin2 : HasDerivAt (fun t : ℝ => D * t / r0) (D * 1 / r0) t :=
    ((hasDerivAt_id t).const_mul D).div_const r0
  have h := ((((hsq.const_mul 2).add hlin2).const_mul (n * F * A * c)).add_const Qdl).add_const
    (n * F * A * Γ)
  refine h.congr_deriv ?_
  unfold cottrellSphere
  have hs : √(π * D * t) = π * √(D * t / π) := by
    rw [show π * D * t = π ^ 2 * (D * t / π) by field_simp, sqrt_mul (by positivity),
      sqrt_sq pi_pos.le]
  have hsp : 0 < √(D * t / π) := sqrt_pos.mpr hpos
  have e1 : 2 * (D * 1 / π / (2 * √(D * t / π))) = D * (1 / √(π * D * t)) := by
    rw [hs]
    field_simp
  rw [e1]
  ring

/-- Planar electrode (spec `limits[0]`): as `r₀ → ∞` the charge tends to the Anson
equation `2 n F A c √(D t/π) + Q_dl + n F A Γ`. -/
theorem anson_tendsto_planar (n F A c D t Qdl Γ : ℝ) :
    Tendsto (fun r0 => anson n F A c D t r0 Qdl Γ) atTop
      (𝓝 (2 * n * F * A * c * √(D * t / π) + Qdl + n * F * A * Γ)) := by
  have h := (((((tendsto_const_nhds (x := D * t)).div_atTop tendsto_id).const_add
    (2 * √(D * t / π))).const_mul (n * F * A * c)).add_const Qdl).add_const (n * F * A * Γ)
  have e : 2 * n * F * A * c * √(D * t / π) + Qdl + n * F * A * Γ =
      n * F * A * c * (2 * √(D * t / π) + 0) + Qdl + n * F * A * Γ := by ring
  rw [e]
  exact h

/-! ## Sand transition time -/

/-- Sand transition time `π D (n F c/(2 i))²`, written with `arccos(−1)` for `π` as in the
spec. -/
def sandTime (n F c D i : ℝ) : ℝ := arccos (-1) * D * (n * F * c / (2 * i)) ^ 2

/-- `√τ = √(π D) · n F c/(2 i)` for positive parameters. -/
lemma sqrt_sandTime {n F c D i : ℝ} (hn : 0 < n) (hF : 0 < F) (hc : 0 < c) (hD : 0 < D)
    (hi : 0 < i) : √(sandTime n F c D i) = √(π * D) * (n * F * c / (2 * i)) := by
  unfold sandTime
  rw [arccos_neg_one, sqrt_mul (by positivity), sqrt_sq (by positivity)]

/-- **Sand equation, derived from its defining condition.** With the constant-flux surface
concentration `c(0, t) = c − 2 i √t/(n F √(π D))`, the surface concentration is zero at the
Sand time. -/
theorem sand_surface_concentration_zero {n F c D i : ℝ} (hn : 0 < n) (hF : 0 < F) (hc : 0 < c)
    (hD : 0 < D) (hi : 0 < i) :
    c - 2 * i * √(sandTime n F c D i) / (n * F * √(π * D)) = 0 := by
  rw [sqrt_sandTime hn hF hc hD hi]
  have hs : 0 < √(π * D) := by positivity
  field_simp
  ring

/-- **Sand constancy** (spec `limits[0]`): `i √τ/c = n F √(π D)/2`, the same at every
current. -/
theorem sand_constancy {n F c D i : ℝ} (hn : 0 < n) (hF : 0 < F) (hc : 0 < c) (hD : 0 < D)
    (hi : 0 < i) : i * √(sandTime n F c D i) / c = n * F * √(π * D) / 2 := by
  rw [sqrt_sandTime hn hF hc hD hi]
  field_simp

/-! ## Karaoglanoff potential–time curve -/

/-- Potential during constant-current electrolysis of a reversible couple,
`E_q + (R T/(n F)) ln((√τ − √t)/√t)`. -/
def karaoglanoff (Eq R T ne F τ t : ℝ) : ℝ := Eq + R * T / (ne * F) * log ((√τ - √t) / √t)

/-- **Quarter-transition potential.** At `t = τ/4` the potential is exactly `E_q`. -/
theorem karaoglanoff_quarter {τ : ℝ} (Eq R T ne F : ℝ) (hτ : 0 < τ) :
    karaoglanoff Eq R T ne F τ (τ / 4) = Eq := by
  have hq : √(τ / 4) = √τ / 2 := by
    rw [show τ / 4 = (√τ / 2) ^ 2 by rw [div_pow, sq_sqrt hτ.le]; norm_num]
    exact sqrt_sq (by positivity)
  have hs : 0 < √τ := sqrt_pos.mpr hτ
  have h1 : (√τ - √τ / 2) / (√τ / 2) = 1 := by
    field_simp
    ring
  unfold karaoglanoff
  rw [hq, h1, log_one, mul_zero, add_zero]

/-- Exact split for `0 < t < τ`: the spec's early-time form plus the correction
`(R T/(n F)) ln(1 − √(t/τ))`. -/
theorem karaoglanoff_eq_early {τ t : ℝ} (Eq R T ne F : ℝ) (ht : 0 < t) (htτ : t < τ) :
    karaoglanoff Eq R T ne F τ t =
      Eq + R * T / (2 * ne * F) * log (τ / t) + R * T / (ne * F) * log (1 - √(t / τ)) := by
  have hτ : 0 < τ := ht.trans htτ
  have hst : 0 < √t := sqrt_pos.mpr ht
  have hsτ : 0 < √τ := sqrt_pos.mpr hτ
  have hlt : √t < √τ := sqrt_lt_sqrt ht.le htτ
  have h1 : (√τ - √t) / √t = √τ / √t * (1 - √t / √τ) := by field_simp
  have h2 : log (√τ / √t) = log (τ / t) / 2 := by
    rw [← sqrt_div hτ.le, log_sqrt (div_pos hτ ht).le]
  have h3 : 0 < 1 - √t / √τ := sub_pos.mpr ((div_lt_one hsτ).mpr hlt)
  unfold karaoglanoff
  rw [h1, log_mul (div_pos hsτ hst).ne' h3.ne', h2, sqrt_div ht.le]
  ring

/-- Early time (spec `limits[0]`): the difference between the potential and
`E_q + (R T/(2 n F)) ln(τ/t)` tends to zero as `t → 0⁺`. -/
theorem karaoglanoff_tendsto_early {τ : ℝ} (Eq R T ne F : ℝ) (hτ : 0 < τ) :
    Tendsto (fun t => karaoglanoff Eq R T ne F τ t - (Eq + R * T / (2 * ne * F) * log (τ / t)))
      (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun t : ℝ => 1 - √(t / τ)) 0 := by fun_prop
  have hl : ContinuousAt (fun t : ℝ => log (1 - √(t / τ))) 0 := hc.log (by simp)
  have h := (hl.tendsto.const_mul (R * T / (ne * F))).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have e0 : R * T / (ne * F) * log (1 - √(0 / τ)) = 0 := by simp
  rw [e0] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hτ)] with t ht htτ
  rw [karaoglanoff_eq_early Eq R T ne F ht htτ]
  ring

/-! ## Migration-enhanced limiting current -/

/-- Limiting current density of a cation discharging from a solution with supporting
electrolyte ratio `r`: `(F D c_A/δ) · 2 √(1 + r)/(√(1 + r) + √r)`. -/
def migrationLimit (F D cA δ r : ℝ) : ℝ :=
  F * D * cA / δ * 2 * √(1 + r) / (√(1 + r) + √r)

/-- No supporting electrolyte (spec `limits[1]`): migration doubles the limiting current. -/
theorem migration_binary (F D cA δ : ℝ) : migrationLimit F D cA δ 0 = 2 * F * D * cA / δ := by
  unfold migrationLimit
  rw [add_zero, sqrt_one, sqrt_zero, add_zero]
  ring

/-- Excess supporting electrolyte (spec `limits[0]`): as `r → ∞` the limiting current tends
to the pure-diffusion value `F D c_A/δ`. -/
theorem migration_tendsto_excess (F D cA δ : ℝ) :
    Tendsto (fun r => migrationLimit F D cA δ r) atTop (𝓝 (F * D * cA / δ)) := by
  have h0 : Tendsto (fun r : ℝ => 1 / (1 + r)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h1 := (h0.const_sub 1).sqrt.const_add 1
  have h2 := (tendsto_const_nhds (x := (2 : ℝ))).div h1 (by rw [sub_zero, sqrt_one]; norm_num)
  have h3 := h2.const_mul (F * D * cA / δ)
  have e : F * D * cA / δ * (2 / (1 + √(1 - 0))) = F * D * cA / δ := by
    rw [sub_zero, sqrt_one]
    norm_num
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  unfold migrationLimit
  have hr1 : 0 < 1 + r := by linarith
  have hsr : 0 < √(1 + r) := sqrt_pos.mpr hr1
  have hfrac : 1 - 1 / (1 + r) = r / (1 + r) := by field_simp; ring
  have hq : √(1 - 1 / (1 + r)) = √r / √(1 + r) := by rw [hfrac, sqrt_div hr.le]
  have core : (2 : ℝ) / (1 + √r / √(1 + r)) = 2 * √(1 + r) / (√(1 + r) + √r) := by
    field_simp
  rw [Pi.div_apply, hq, core]
  ring

/-! ## Koutecký–Levich current -/

/-- The Levich coefficient `(0.510232618867/3)^(1/3)/Γ(4/3) ≈ 0.62048`. -/
def levichCoefficient : ℝ := (0.510232618867 / 3) ^ ((1 : ℝ) / 3) / Gamma (4 / 3)

/-- The Levich coefficient is positive. -/
lemma levichCoefficient_pos : 0 < levichCoefficient :=
  div_pos (rpow_pos_of_pos (by norm_num) _) (Gamma_pos_of_pos (by norm_num))

/-- Levich (mass-transport-limited) current at a rotating disk. -/
def levichCurrent (n F A D ω ν C : ℝ) : ℝ :=
  levichCoefficient * n * F * A * D ^ ((2 : ℝ) / 3) * ω ^ ((1 : ℝ) / 2) * ν ^ (-(1 : ℝ) / 6) * C

/-- Koutecký–Levich current: kinetic and mass-transport currents add as reciprocals,
`1/(1/i_k + 1/i_L)`. The spec's exact expression is
`kouteckyLevich i_k (levichCurrent n F A D ω ν C)`. -/
def kouteckyLevich (ik iL : ℝ) : ℝ := 1 / (1 / ik + 1 / iL)

/-- Fast kinetics (spec `limits[0]`): as `i_k → ∞` the current tends to the
mass-transport-limited current. -/
theorem kouteckyLevich_tendsto_fast_kinetics {iL : ℝ} (hL : iL ≠ 0) :
    Tendsto (fun ik => kouteckyLevich ik iL) atTop (𝓝 iL) := by
  have h0 : Tendsto (fun ik : ℝ => 1 / ik) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div (h0.add_const (1 / iL)) (by simpa using hL)
  simp only [zero_add, one_div_one_div] at h
  exact h

/-- Very fast rotation (spec `limits[1]`): as `ω → ∞` the current tends to the kinetic
current `i_k`. -/
theorem kouteckyLevich_tendsto_fast_rotation {n F A D ν C ik : ℝ} (hn : 0 < n) (hF : 0 < F)
    (hA : 0 < A) (hD : 0 < D) (hν : 0 < ν) (hC : 0 < C) (hik : ik ≠ 0) :
    Tendsto (fun ω => kouteckyLevich ik (levichCurrent n F A D ω ν C)) atTop (𝓝 ik) := by
  have hc := levichCoefficient_pos
  have hK : 0 < levichCoefficient * n * F * A * D ^ ((2 : ℝ) / 3) * ν ^ (-(1 : ℝ) / 6) * C := by
    positivity
  have hω : Tendsto (fun ω : ℝ => ω ^ ((1 : ℝ) / 2)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hL : Tendsto (fun ω => levichCurrent n F A D ω ν C) atTop atTop := by
    refine (hω.const_mul_atTop hK).congr fun ω => ?_
    unfold levichCurrent
    ring
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div
    (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hL).const_add (1 / ik)) (by simpa using hik)
  simp only [add_zero, one_div_one_div] at h
  exact h

/-- For positive currents, `1/(1/i_k + 1/i_L) = i_k i_L/(i_k + i_L)`. -/
theorem kouteckyLevich_eq {ik iL : ℝ} (hk : 0 < ik) (hL : 0 < iL) :
    kouteckyLevich ik iL = ik * iL / (ik + iL) := by
  unfold kouteckyLevich
  have h : ik + iL ≠ 0 := by positivity
  field_simp
  ring

/-- The measured current is below the kinetic current. -/
theorem kouteckyLevich_lt_kinetic {ik iL : ℝ} (hk : 0 < ik) (hL : 0 < iL) :
    kouteckyLevich ik iL < ik := by
  rw [kouteckyLevich_eq hk hL, div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos hk hk]

/-- The measured current is below the mass-transport-limited current. -/
theorem kouteckyLevich_lt_levich {ik iL : ℝ} (hk : 0 < ik) (hL : 0 < iL) :
    kouteckyLevich ik iL < iL := by
  rw [kouteckyLevich_eq hk hL, div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos hL hL]

/-! ## Concentration overpotential -/

/-- Concentration overpotential `(R T/(n F)) ln(1 − i/i_L)`. -/
def concOverpotential (R T n F i iL : ℝ) : ℝ := R * T / (n * F) * log (1 - i / iL)

/-- Small current (spec `limits[0]`): the overpotential vanishes at zero current with slope
`−R T/(n F i_L)`, the linear mass-transfer resistance. -/
theorem concOverpotential_hasDerivAt_zero (R T n F iL : ℝ) :
    HasDerivAt (fun i => concOverpotential R T n F i iL) (-(R * T / (n * F)) / iL) 0 := by
  have h1 : HasDerivAt (fun i : ℝ => 1 - i / iL) (-(1 / iL)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).div_const iL).const_sub 1
  have h2 := (h1.log (by simp)).const_mul (R * T / (n * F))
  refine h2.congr_deriv ?_
  rw [zero_div, sub_zero, div_one]
  ring

/-- The overpotential is zero at zero current. -/
theorem concOverpotential_zero (R T n F iL : ℝ) : concOverpotential R T n F 0 iL = 0 := by
  simp [concOverpotential]

/-- **Nernst form.** For `i < i_L` the overpotential is the Nernst potential of the
surface-to-bulk concentration ratio: `exp(n F η_c/(R T)) = 1 − i/i_L`. -/
theorem exp_concOverpotential {R T n F i iL : ℝ} (hR : 0 < R) (hT : 0 < T) (hn : 0 < n)
    (hF : 0 < F) (hL : 0 < iL) (hi : i < iL) :
    exp (n * F * concOverpotential R T n F i iL / (R * T)) = 1 - i / iL := by
  unfold concOverpotential
  have e : n * F * (R * T / (n * F) * log (1 - i / iL)) / (R * T) = log (1 - i / iL) := by
    field_simp
  rw [e, exp_log (sub_pos.mpr ((div_lt_one hL).mpr hi))]

end Stoodfast.Fields.Electrochemistry.DiffusionCurrents

#print axioms Stoodfast.Fields.Electrochemistry.DiffusionCurrents.cottrellSphere_tendsto_planar
#print axioms Stoodfast.Fields.Electrochemistry.DiffusionCurrents.anson_hasDerivAt
#print axioms Stoodfast.Fields.Electrochemistry.DiffusionCurrents.sand_surface_concentration_zero
#print axioms Stoodfast.Fields.Electrochemistry.DiffusionCurrents.karaoglanoff_tendsto_early
#print axioms Stoodfast.Fields.Electrochemistry.DiffusionCurrents.migration_tendsto_excess
#print axioms
  Stoodfast.Fields.Electrochemistry.DiffusionCurrents.kouteckyLevich_tendsto_fast_rotation
#print axioms Stoodfast.Fields.Electrochemistry.DiffusionCurrents.exp_concOverpotential
