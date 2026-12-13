/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · electromagnetism · effective-medium mixing rules and cavity perturbation

Two mean-field mixing rules for the permittivity of a composite of spheres, each proved to be
the solution of its defining self-consistency equation, and the first-order cavity-perturbation
shift for a small ellipsoidal sample with its two large-contrast limits.

## Main results

No `sorry`, no new axioms.
* `maxwellGarnett_clausius_mossotti`, `maxwellGarnett_unique`: the Maxwell Garnett formula is
  the one solution of `(ε − ε_m)/(ε + 2ε_m) = f (ε_i − ε_m)/(ε_i + 2ε_m)`.
* `maxwellGarnett_conducting`: `ε_i → ∞` gives `ε_m (1 + 2f)/(1 − f)` (spec `limits[1]`).
* `bruggeman_quadratic`, `bruggeman_pos`, `bruggeman_self_consistent`, `bruggeman_unique`: the
  Bruggeman formula is the one positive solution of
  `f (ε₁ − ε)/(ε₁ + 2ε) + (1 − f)(ε₂ − ε)/(ε₂ + 2ε) = 0`.
* `cavityShift_large_permittivity`, `cavityShift_large_permeability`: the shift tends to
  `−(F_e/N_e + …)/2` and `−(… + F_m/N_m)/2` (spec `limits[1]`, `limits[2]`).

## Assumptions

Real, positive permittivities; the Clausius–Mossotti (Maxwell Garnett, *Phil. Trans. R. Soc.
A* 203, 385 (1904), to check) and symmetric Bruggeman (*Ann. Phys.* 416, 636 (1935), to
check) self-consistency conditions for spheres are the models; the cavity-perturbation formula
is a definition.

## Not proved

That a real composite obeys either mean-field model; the dilute first-order forms; the
perturbation theory behind the cavity formula.
-/

noncomputable section

namespace Stoodfast.Fields.Electromagnetism.Mixtures

open Real Filter Topology

/-! ## Maxwell Garnett (spec `maxwell-garnett-effective-permittivity`) -/

/-- Maxwell Garnett effective permittivity of a host `ε_m` with a volume fraction `f` of
spherical inclusions `ε_i`:
`ε_eff = ε_m (1 + 2fβ)/(1 − fβ)`, `β = (ε_i − ε_m)/(ε_i + 2ε_m)`. -/
def maxwellGarnett (f εi εm : ℝ) : ℝ :=
  εm * (1 + 2 * f * (εi - εm) / (εi + 2 * εm)) / (1 - f * (εi - εm) / (εi + 2 * εm))

/-- The Maxwell Garnett formula satisfies the Clausius–Mossotti mixing relation
`(ε_eff − ε_m)/(ε_eff + 2ε_m) = f (ε_i − ε_m)/(ε_i + 2ε_m)`. -/
theorem maxwellGarnett_clausius_mossotti {f εi εm : ℝ} (hm : εm ≠ 0)
    (hd : 1 - f * (εi - εm) / (εi + 2 * εm) ≠ 0) :
    (maxwellGarnett f εi εm - εm) / (maxwellGarnett f εi εm + 2 * εm) =
      f * (εi - εm) / (εi + 2 * εm) := by
  rw [maxwellGarnett]
  set β := f * (εi - εm) / (εi + 2 * εm) with hβ
  have e : 2 * f * (εi - εm) / (εi + 2 * εm) = 2 * β := by rw [hβ]; ring
  rw [e]
  have h3 : εm * (1 + 2 * β) / (1 - β) + 2 * εm = 3 * εm / (1 - β) := by
    field_simp
    ring
  have h4 : εm * (1 + 2 * β) / (1 - β) - εm = 3 * εm * β / (1 - β) := by
    field_simp
    ring
  rw [h3, h4]
  field_simp

/-- Uniqueness: a permittivity `ε` with `ε + 2ε_m ≠ 0` that satisfies the Clausius–Mossotti
mixing relation is the Maxwell Garnett value. -/
theorem maxwellGarnett_unique {f εi εm ε : ℝ} (hε : ε + 2 * εm ≠ 0)
    (hd : 1 - f * (εi - εm) / (εi + 2 * εm) ≠ 0)
    (h : (ε - εm) / (ε + 2 * εm) = f * (εi - εm) / (εi + 2 * εm)) :
    ε = maxwellGarnett f εi εm := by
  rw [maxwellGarnett]
  set β := f * (εi - εm) / (εi + 2 * εm) with hβ
  have e : 2 * f * (εi - εm) / (εi + 2 * εm) = 2 * β := by rw [hβ]; ring
  rw [e, eq_div_iff hd]
  rw [div_eq_iff hε] at h
  linear_combination h

/-- `(ε_i − ε_m)/(ε_i + 2ε_m) → 1` as `ε_i → ∞`. -/
lemma tendsto_polarisability (εm : ℝ) :
    Tendsto (fun εi : ℝ => (εi - εm) / (εi + 2 * εm)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun εi : ℝ => 3 * εm / (εi + 2 * εm)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (-(2 * εm))] with εi hi
  have : εi + 2 * εm ≠ 0 := by linarith
  rw [eq_div_iff this, sub_mul, div_mul_cancel₀ _ this]
  ring

/-- Perfectly conducting inclusions (spec `limits[1]`): as `ε_i → ∞`,
`ε_eff → ε_m (1 + 2f)/(1 − f)`. -/
theorem maxwellGarnett_conducting {f : ℝ} (εm : ℝ) (hf : f ≠ 1) :
    Tendsto (fun εi => maxwellGarnett f εi εm) atTop (𝓝 (εm * (1 + 2 * f) / (1 - f))) := by
  have hβ := tendsto_polarisability εm
  have hnum : Tendsto (fun εi : ℝ => εm * (1 + 2 * f * ((εi - εm) / (εi + 2 * εm)))) atTop
      (𝓝 (εm * (1 + 2 * f * 1))) :=
    (tendsto_const_nhds.add (hβ.const_mul (2 * f))).const_mul εm
  have hden : Tendsto (fun εi : ℝ => 1 - f * ((εi - εm) / (εi + 2 * εm))) atTop
      (𝓝 (1 - f * 1)) := tendsto_const_nhds.sub (hβ.const_mul f)
  have h := hnum.div hden (by rw [mul_one]; exact sub_ne_zero.2 (Ne.symm hf))
  simp only [mul_one] at h
  refine h.congr (fun εi => ?_)
  simp only [maxwellGarnett, Pi.div_apply, mul_div_assoc]

/-! ## Bruggeman (spec `bruggeman-effective-medium-permittivity`) -/

/-- Bruggeman effective permittivity of a two-phase composite:
`ε = (b + √(b² + 8ε₁ε₂))/4`, `b = (3f − 1)ε₁ + (2 − 3f)ε₂`. -/
def bruggeman (ε1 ε2 f : ℝ) : ℝ :=
  ((3 * f - 1) * ε1 + (2 - 3 * f) * ε2 +
    √(((3 * f - 1) * ε1 + (2 - 3 * f) * ε2) ^ 2 + 8 * ε1 * ε2)) / 4

/-- The Bruggeman value is a root of `2ε² − bε − ε₁ε₂ = 0`. -/
theorem bruggeman_quadratic {ε1 ε2 : ℝ} (h1 : 0 < ε1) (h2 : 0 < ε2) (f : ℝ) :
    2 * bruggeman ε1 ε2 f ^ 2 - ((3 * f - 1) * ε1 + (2 - 3 * f) * ε2) * bruggeman ε1 ε2 f
      - ε1 * ε2 = 0 := by
  rw [bruggeman]
  set b := (3 * f - 1) * ε1 + (2 - 3 * f) * ε2
  have hs : √(b ^ 2 + 8 * ε1 * ε2) ^ 2 = b ^ 2 + 8 * ε1 * ε2 := sq_sqrt (by positivity)
  linear_combination (1 / 8) * hs

/-- For positive phase permittivities `|b| < √(b² + 8ε₁ε₂)`. -/
lemma abs_lt_sqrt_disc {ε1 ε2 : ℝ} (h1 : 0 < ε1) (h2 : 0 < ε2) (b : ℝ) :
    |b| < √(b ^ 2 + 8 * ε1 * ε2) := by
  have h : 0 < 8 * ε1 * ε2 := by positivity
  calc |b| = √(b ^ 2) := (sqrt_sq_eq_abs b).symm
    _ < √(b ^ 2 + 8 * ε1 * ε2) := sqrt_lt_sqrt (sq_nonneg b) (by linarith)

/-- The Bruggeman effective permittivity is positive. -/
theorem bruggeman_pos {ε1 ε2 : ℝ} (h1 : 0 < ε1) (h2 : 0 < ε2) (f : ℝ) :
    0 < bruggeman ε1 ε2 f := by
  rw [bruggeman]
  have h := abs_lt_sqrt_disc h1 h2 ((3 * f - 1) * ε1 + (2 - 3 * f) * ε2)
  have := neg_abs_le ((3 * f - 1) * ε1 + (2 - 3 * f) * ε2)
  linarith

/-- The Bruggeman value satisfies the symmetric self-consistency condition
`f (ε₁ − ε)/(ε₁ + 2ε) + (1 − f)(ε₂ − ε)/(ε₂ + 2ε) = 0`. -/
theorem bruggeman_self_consistent {ε1 ε2 : ℝ} (h1 : 0 < ε1) (h2 : 0 < ε2) (f : ℝ) :
    f * (ε1 - bruggeman ε1 ε2 f) / (ε1 + 2 * bruggeman ε1 ε2 f) +
      (1 - f) * (ε2 - bruggeman ε1 ε2 f) / (ε2 + 2 * bruggeman ε1 ε2 f) = 0 := by
  have hq := bruggeman_quadratic h1 h2 f
  have hp := bruggeman_pos h1 h2 f
  set e := bruggeman ε1 ε2 f
  have ha : ε1 + 2 * e ≠ 0 := by positivity
  have hb : ε2 + 2 * e ≠ 0 := by positivity
  field_simp
  linear_combination -hq

/-- Uniqueness: a positive `ε` satisfying the Bruggeman self-consistency condition is the
Bruggeman value. -/
theorem bruggeman_unique {ε1 ε2 ε : ℝ} (h1 : 0 < ε1) (h2 : 0 < ε2) (f : ℝ) (hε : 0 < ε)
    (h : f * (ε1 - ε) / (ε1 + 2 * ε) + (1 - f) * (ε2 - ε) / (ε2 + 2 * ε) = 0) :
    ε = bruggeman ε1 ε2 f := by
  have ha : ε1 + 2 * ε ≠ 0 := by positivity
  have hb : ε2 + 2 * ε ≠ 0 := by positivity
  have hq : 2 * ε ^ 2 - ((3 * f - 1) * ε1 + (2 - 3 * f) * ε2) * ε - ε1 * ε2 = 0 := by
    field_simp at h
    linear_combination -h
  have hq' := bruggeman_quadratic h1 h2 f
  have hlt := abs_lt_sqrt_disc h1 h2 ((3 * f - 1) * ε1 + (2 - 3 * f) * ε2)
  have hle := le_abs_self ((3 * f - 1) * ε1 + (2 - 3 * f) * ε2)
  have hfac : (ε - bruggeman ε1 ε2 f) *
      (2 * (ε + bruggeman ε1 ε2 f) - ((3 * f - 1) * ε1 + (2 - 3 * f) * ε2)) = 0 := by
    linear_combination hq - hq'
  have hpos : 0 < 2 * (ε + bruggeman ε1 ε2 f) - ((3 * f - 1) * ε1 + (2 - 3 * f) * ε2) := by
    rw [bruggeman]
    linarith
  rcases mul_eq_zero.1 hfac with h0 | h0
  · linarith
  · linarith

/-! ## Cavity perturbation (spec `cavity-perturbation-frequency-shift`) -/

/-- First-order fractional frequency shift of a cavity loaded with a small ellipsoidal sample:
`δf/f = −((ε_r − 1)/(1 + N_e(ε_r − 1))·F_e + (μ_r − 1)/(1 + N_m(μ_r − 1))·F_m)/2`. -/
def cavityShift (εr μr Ne Nm Fe Fm : ℝ) : ℝ :=
  -((εr - 1) / (1 + Ne * (εr - 1)) * Fe + (μr - 1) / (1 + Nm * (μr - 1)) * Fm) / 2

/-- `(x − 1)/(1 + N(x − 1)) → 1/N` as `x → ∞` (`N ≠ 0`): the internal field of a strongly
polarisable ellipsoid is limited by its depolarisation factor. -/
lemma tendsto_contrast {N : ℝ} (hN : N ≠ 0) :
    Tendsto (fun x : ℝ => (x - 1) / (1 + N * (x - 1))) atTop (𝓝 (1 / N)) := by
  have hx : Tendsto (fun x : ℝ => x - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
  have h0 : Tendsto (fun x : ℝ => (x - 1)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hx
  have h1 : Tendsto (fun x : ℝ => 1 / ((x - 1)⁻¹ + N)) atTop (𝓝 (1 / (0 + N))) :=
    tendsto_const_nhds.div (h0.add tendsto_const_nhds) (by simpa using hN)
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx1
  have : x - 1 ≠ 0 := by linarith
  field_simp

/-- Large permittivity (spec `limits[1]`): as `ε_r → ∞` the shift tends to
`−(F_e/N_e + (μ_r − 1)/(1 + N_m(μ_r − 1))·F_m)/2`; for a non-magnetic sample (`μ_r = 1`)
this is `−F_e/(2N_e)`. -/
theorem cavityShift_large_permittivity {Ne : ℝ} (hN : Ne ≠ 0) (μr Nm Fe Fm : ℝ) :
    Tendsto (fun εr => cavityShift εr μr Ne Nm Fe Fm) atTop
      (𝓝 (-(1 / Ne * Fe + (μr - 1) / (1 + Nm * (μr - 1)) * Fm) / 2)) :=
  ((((tendsto_contrast hN).mul_const Fe).add tendsto_const_nhds).neg).div_const 2

/-- The non-magnetic case of `cavityShift_large_permittivity`: the limit is `−F_e/(2N_e)`. -/
theorem cavityShift_large_permittivity_nonmagnetic {Ne : ℝ} (hN : Ne ≠ 0) (Nm Fe Fm : ℝ) :
    Tendsto (fun εr => cavityShift εr 1 Ne Nm Fe Fm) atTop (𝓝 (-Fe / (2 * Ne))) := by
  have h := cavityShift_large_permittivity hN 1 Nm Fe Fm
  have e : -(1 / Ne * Fe + (1 - 1) / (1 + Nm * (1 - 1)) * Fm) / 2 = -Fe / (2 * Ne) := by
    field_simp
    ring
  rwa [e] at h

/-- Large permeability (spec `limits[2]`): as `μ_r → ∞` the shift tends to
`−((ε_r − 1)/(1 + N_e(ε_r − 1))·F_e + F_m/N_m)/2`. -/
theorem cavityShift_large_permeability {Nm : ℝ} (hN : Nm ≠ 0) (εr Ne Fe Fm : ℝ) :
    Tendsto (fun μr => cavityShift εr μr Ne Nm Fe Fm) atTop
      (𝓝 (-((εr - 1) / (1 + Ne * (εr - 1)) * Fe + Fm / Nm) / 2)) := by
  have h := (((tendsto_const_nhds (x := (εr - 1) / (1 + Ne * (εr - 1)) * Fe)).add
    ((tendsto_contrast hN).mul_const Fm)).neg).div_const 2
  rw [one_div_mul_eq_div] at h
  exact h

end Stoodfast.Fields.Electromagnetism.Mixtures

#print axioms Stoodfast.Fields.Electromagnetism.Mixtures.maxwellGarnett_clausius_mossotti
#print axioms Stoodfast.Fields.Electromagnetism.Mixtures.maxwellGarnett_unique
#print axioms Stoodfast.Fields.Electromagnetism.Mixtures.maxwellGarnett_conducting
#print axioms Stoodfast.Fields.Electromagnetism.Mixtures.bruggeman_self_consistent
#print axioms Stoodfast.Fields.Electromagnetism.Mixtures.bruggeman_unique
#print axioms Stoodfast.Fields.Electromagnetism.Mixtures.cavityShift_large_permittivity
#print axioms Stoodfast.Fields.Electromagnetism.Mixtures.cavityShift_large_permeability
