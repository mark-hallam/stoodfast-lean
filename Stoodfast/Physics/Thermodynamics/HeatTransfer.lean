/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Physics layer · thermodynamics · two heat-transfer formulas: coaxial-disk view factor and
# fin efficiency with a convective tip

* **View factor** between coaxial parallel disks of radii `r₁` (emitter) and `r₂` at distance
  `h`: `F₁₂ = (X − √(X² − 4 (r₂/r₁)²))/2` with `X = 1 + (h² + r₂²)/r₁²` (F. P. Incropera et
  al., *Fundamentals of Heat and Mass Transfer*, 6th ed., Wiley 2007, Table 13.2 — to check).
* **Fin efficiency** of a straight rectangular fin of thickness `t`, length `L`, conductivity
  `k`, with convection `h` on the sides and the tip: with `m = √(2h/(k t))`,
  `η = k t m (sinh mL + (h/(k m)) cosh mL) / ((cosh mL + (h/(k m)) sinh mL) h (2L + t))`
  (Incropera et al., Table 3.4, case A, and Eq. 3.86 — to check).

## Main definitions

* `viewFactor`: the spec's exact coaxial-disk view factor.
* `finEfficiency`: the spec's exact fin efficiency with a convective tip.

## Main results

Limits of the spec expressions:
* `viewFactor_eq`: the rationalised form `F = 2c/(X + √(X² − 4c))`, `c = (r₂/r₁)²`.
* `viewFactor_close`: `F → 1` as `h → 0` when `r₂ > r₁`.
* `viewFactor_far`: `F/(r₂²/h²) → 1` as `h → ∞`.
* `viewFactor_small_emitter`: `F → r₂²/(h² + r₂²)` as `r₁ → 0⁺`.
* `finEfficiency_short`: `η → 1` as `L → 0`.
* `finEfficiency_long`: `η/(k t m/(h (2L + t))) → 1` as `L → ∞`.

## Assumptions

Nothing beyond the formulas (and positive dimensions).

## Not proved

The derivations of the two formulas (view-factor integral; fin equation);
the thin-fin limit of the fin efficiency.
-/

noncomputable section

namespace Stoodfast.Physics.Thermo

open Real Set Filter Topology

/-! ## Coaxial-disk view factor -/

/-- The spec's exact form. -/
def viewFactor (r1 r2 h : ℝ) : ℝ :=
  ((1 + (h ^ 2 + r2 ^ 2) / r1 ^ 2) -
    sqrt ((1 + (h ^ 2 + r2 ^ 2) / r1 ^ 2) ^ 2 - 4 * (r2 / r1) ^ 2)) / 2

/-- Rationalised form `F = 2c/(X + √(X² − 4c))`, `c = (r₂/r₁)²`, valid since `X ≥ 1 + c`. -/
theorem viewFactor_eq (r1 r2 h : ℝ) (h1 : 0 < r1) :
    viewFactor r1 r2 h = 2 * (r2 / r1) ^ 2 /
      ((1 + (h ^ 2 + r2 ^ 2) / r1 ^ 2) +
        sqrt ((1 + (h ^ 2 + r2 ^ 2) / r1 ^ 2) ^ 2 - 4 * (r2 / r1) ^ 2)) := by
  set X := 1 + (h ^ 2 + r2 ^ 2) / r1 ^ 2 with hX
  set c := (r2 / r1) ^ 2 with hc
  have hcX : 1 + c ≤ X := by
    rw [hX, hc, div_pow, add_div]
    have : 0 ≤ h ^ 2 / r1 ^ 2 := by positivity
    linarith
  have hc0 : 0 ≤ c := by positivity
  have hD : 0 ≤ X ^ 2 - 4 * c := by
    have : (1 + c) ^ 2 ≤ X ^ 2 := by nlinarith
    nlinarith [sq_nonneg (c - 1)]
  have hXpos : 0 < X := by linarith
  have hsum : 0 < X + sqrt (X ^ 2 - 4 * c) := by positivity
  rw [viewFactor, ← hX, ← hc, eq_div_iff hsum.ne']
  have hs := sq_sqrt hD
  nlinarith [hs]

/-- **Close disks, larger receiver** (`r₂ > r₁`): `F → 1` as `h → 0`. -/
theorem viewFactor_close (r1 r2 : ℝ) (h1 : 0 < r1) (h12 : r1 < r2) :
    Tendsto (fun h => viewFactor r1 r2 h) (𝓝 0) (𝓝 1) := by
  have hc : Continuous fun h => viewFactor r1 r2 h := by unfold viewFactor; fun_prop
  have h0 : viewFactor r1 r2 0 = 1 := by
    unfold viewFactor
    have e : (1 + ((0:ℝ) ^ 2 + r2 ^ 2) / r1 ^ 2) ^ 2 - 4 * (r2 / r1) ^ 2 =
        ((r2 / r1) ^ 2 - 1) ^ 2 := by
      field_simp; ring
    have hpos : 0 ≤ (r2 / r1) ^ 2 - 1 := by
      have : 1 ≤ r2 / r1 := (one_le_div h1).mpr h12.le
      nlinarith
    rw [e, sqrt_sq hpos]
    field_simp
    ring
  simpa [h0] using hc.tendsto 0

/-- `√(1 − y) → 1` as `y → 0`. -/
theorem tendsto_sqrt_one_sub {α : Type*} {l : Filter α} {y : α → ℝ} (hy : Tendsto y l (𝓝 0)) :
    Tendsto (fun a => sqrt (1 - y a)) l (𝓝 1) := by
  have h := (continuous_sqrt.tendsto (1 - 0)).comp (hy.const_sub 1)
  rw [sub_zero, sqrt_one] at h
  exact h

/-- Generic form: if `X → ∞`-like so that `c/X² → 0`, then `F · X/c → 1`. We state the two
spec limits directly. -/
theorem viewFactor_ratio (r1 r2 h : ℝ) (h1 : 0 < r1) :
    viewFactor r1 r2 h = 2 * ((r2 / r1) ^ 2 / (1 + (h ^ 2 + r2 ^ 2) / r1 ^ 2)) /
      (1 + sqrt (1 - 4 * (r2 / r1) ^ 2 / (1 + (h ^ 2 + r2 ^ 2) / r1 ^ 2) ^ 2)) := by
  rw [viewFactor_eq r1 r2 h h1]
  set X := 1 + (h ^ 2 + r2 ^ 2) / r1 ^ 2 with hX
  have hXpos : 0 < X := by rw [hX]; positivity
  have hs : sqrt (X ^ 2 - 4 * (r2 / r1) ^ 2) = X * sqrt (1 - 4 * (r2 / r1) ^ 2 / X ^ 2) := by
    rw [show X ^ 2 - 4 * (r2 / r1) ^ 2 = X ^ 2 * (1 - 4 * (r2 / r1) ^ 2 / X ^ 2) by
      field_simp, sqrt_mul (by positivity), sqrt_sq hXpos.le]
  rw [hs]
  have h2 : 0 < 1 + sqrt (1 - 4 * (r2 / r1) ^ 2 / X ^ 2) := by positivity
  field_simp

/-- **Far field:** `F/(r₂²/h²) → 1` as `h → ∞`. -/
theorem viewFactor_far (r1 r2 : ℝ) (h1 : 0 < r1) (h2 : 0 < r2) :
    Tendsto (fun h => viewFactor r1 r2 h / (r2 ^ 2 / h ^ 2)) atTop (𝓝 1) := by
  -- h²/(r₁² + h² + r₂²) → 1 and 4c/X² → 0
  have hX : Tendsto (fun h : ℝ => 1 + (h ^ 2 + r2 ^ 2) / r1 ^ 2) atTop atTop := by
    apply tendsto_atTop_add_const_left
    apply Tendsto.atTop_div_const (by positivity)
    exact tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
  have hy : Tendsto (fun h : ℝ => 4 * (r2 / r1) ^ 2 / (1 + (h ^ 2 + r2 ^ 2) / r1 ^ 2) ^ 2) atTop
      (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hX)
  have hfrac : Tendsto (fun h : ℝ => h ^ 2 / (r1 ^ 2 + h ^ 2 + r2 ^ 2)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun h : ℝ => (r1 ^ 2 + r2 ^ 2) / h ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    have h' := (tendsto_const_nhds (x := (1:ℝ))).div (hinv.const_add 1) (by norm_num)
    rw [add_zero, div_one] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with h hh
    simp only [Pi.div_apply]
    field_simp
    ring
  have hlim := (hfrac.const_mul 2).div ((tendsto_sqrt_one_sub hy).const_add 1) (by norm_num)
  norm_num at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with h hh
  simp only [Pi.div_apply]
  rw [viewFactor_ratio r1 r2 h h1]
  have e : (r2 / r1) ^ 2 / (1 + (h ^ 2 + r2 ^ 2) / r1 ^ 2) =
      r2 ^ 2 / h ^ 2 * (h ^ 2 / (r1 ^ 2 + h ^ 2 + r2 ^ 2)) := by
    field_simp; ring
  rw [e]
  have hr : r2 ^ 2 / h ^ 2 ≠ 0 := by positivity
  rw [div_div_eq_mul_div, div_mul_eq_mul_div, mul_comm (2 : ℝ), mul_assoc, mul_div_assoc,
    mul_div_assoc]
  field_simp

/-- **Small emitter:** `F → r₂²/(h² + r₂²)` as `r₁ → 0⁺`. -/
theorem viewFactor_small_emitter (r2 h : ℝ) (h2 : 0 < r2) (hh : 0 < h) :
    Tendsto (fun r1 => viewFactor r1 r2 h) (𝓝[>] 0) (𝓝 (r2 ^ 2 / (h ^ 2 + r2 ^ 2))) := by
  -- c/X = r₂²/(r₁² + h² + r₂²) and 4c/X² = 4 r₁² r₂²/(r₁² + h² + r₂²)²
  have hcX : Tendsto (fun r1 : ℝ => r2 ^ 2 / (r1 ^ 2 + h ^ 2 + r2 ^ 2)) (𝓝[>] 0)
      (𝓝 (r2 ^ 2 / (h ^ 2 + r2 ^ 2))) := by
    have h0 : Tendsto (fun r1 : ℝ => r2 ^ 2 / (r1 ^ 2 + h ^ 2 + r2 ^ 2)) (𝓝 0)
        (𝓝 (r2 ^ 2 / ((0:ℝ) ^ 2 + h ^ 2 + r2 ^ 2))) :=
      tendsto_const_nhds.div ((continuous_pow 2).tendsto 0 |>.add_const _ |>.add_const _)
        (by positivity)
    simpa using h0.mono_left nhdsWithin_le_nhds
  have hy : Tendsto (fun r1 : ℝ => 4 * r1 ^ 2 * r2 ^ 2 / (r1 ^ 2 + h ^ 2 + r2 ^ 2) ^ 2) (𝓝[>] 0)
      (𝓝 0) := by
    have h0 : Tendsto (fun r1 : ℝ => 4 * r1 ^ 2 * r2 ^ 2 / (r1 ^ 2 + h ^ 2 + r2 ^ 2) ^ 2) (𝓝 0)
        (𝓝 (4 * (0:ℝ) ^ 2 * r2 ^ 2 / ((0:ℝ) ^ 2 + h ^ 2 + r2 ^ 2) ^ 2)) :=
      ((show Continuous (fun r1 : ℝ => 4 * r1 ^ 2 * r2 ^ 2) by fun_prop).tendsto 0).div
        ((show Continuous (fun r1 : ℝ => (r1 ^ 2 + h ^ 2 + r2 ^ 2) ^ 2) by fun_prop).tendsto 0)
        (by positivity)
    simpa using h0.mono_left nhdsWithin_le_nhds
  have hlim := (hcX.const_mul 2).div ((tendsto_sqrt_one_sub hy).const_add 1) (by norm_num)
  rw [show 2 * (r2 ^ 2 / (h ^ 2 + r2 ^ 2)) / (1 + 1) = r2 ^ 2 / (h ^ 2 + r2 ^ 2) by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r1 (hr1 : 0 < r1)
  simp only [Pi.div_apply]
  rw [viewFactor_ratio r1 r2 h hr1]
  have e1 : (r2 / r1) ^ 2 / (1 + (h ^ 2 + r2 ^ 2) / r1 ^ 2) =
      r2 ^ 2 / (r1 ^ 2 + h ^ 2 + r2 ^ 2) := by
    field_simp; ring
  have e2 : 4 * (r2 / r1) ^ 2 / (1 + (h ^ 2 + r2 ^ 2) / r1 ^ 2) ^ 2 =
      4 * r1 ^ 2 * r2 ^ 2 / (r1 ^ 2 + h ^ 2 + r2 ^ 2) ^ 2 := by
    field_simp; ring
  rw [e1, e2]

/-! ## Fin efficiency with a convective tip -/

/-- The spec's exact form (`m = √(2h/(k t))`). -/
def finEfficiency (h k t L : ℝ) : ℝ :=
  k * t * sqrt (2 * h / (k * t)) *
    (sinh (sqrt (2 * h / (k * t)) * L) +
      h / (k * sqrt (2 * h / (k * t))) * cosh (sqrt (2 * h / (k * t)) * L)) /
    ((cosh (sqrt (2 * h / (k * t)) * L) +
      h / (k * sqrt (2 * h / (k * t))) * sinh (sqrt (2 * h / (k * t)) * L)) *
      h * (2 * L + t))

/-- **Very short fin:** `η → 1` as `L → 0`. -/
theorem finEfficiency_short (h k t : ℝ) (hh : 0 < h) (hk : 0 < k) (ht : 0 < t) :
    Tendsto (fun L => finEfficiency h k t L) (𝓝 0) (𝓝 1) := by
  set m := sqrt (2 * h / (k * t)) with hm
  have hmpos : 0 < m := sqrt_pos.mpr (by positivity)
  have hm2 : m ^ 2 = 2 * h / (k * t) := sq_sqrt (by positivity)
  have hcont : ContinuousAt (fun L => finEfficiency h k t L) 0 := by
    have hn : Continuous
        (fun L : ℝ => k * t * m * (sinh (m * L) + h / (k * m) * cosh (m * L))) := by
      fun_prop
    have hd : Continuous
        (fun L : ℝ => (cosh (m * L) + h / (k * m) * sinh (m * L)) * h * (2 * L + t)) := by
      fun_prop
    exact hn.continuousAt.div hd.continuousAt
      (by simp only [mul_zero, cosh_zero, sinh_zero, add_zero, zero_add]; positivity)
  have h0 : finEfficiency h k t 0 = 1 := by
    unfold finEfficiency
    simp only [← hm, mul_zero, sinh_zero, cosh_zero, zero_add, mul_one, add_zero]
    field_simp
  rw [← h0]
  exact hcont.tendsto

/-- **Very long fin:** `η/(k t m/(h (2L + t))) → 1` as `L → ∞`. -/
theorem finEfficiency_long (h k t : ℝ) (hh : 0 < h) (hk : 0 < k) (ht : 0 < t) :
    Tendsto (fun L => finEfficiency h k t L /
      (k * t * sqrt (2 * h / (k * t)) / (h * (2 * L + t)))) atTop (𝓝 1) := by
  set m := sqrt (2 * h / (k * t)) with hm
  have hmpos : 0 < m := sqrt_pos.mpr (by positivity)
  set β := h / (k * m) with hβ
  have hβpos : 0 < β := by positivity
  -- with v = e^{−mL} → 0 the ratio is ((1 − v²) + β(1 + v²))/((1 + v²) + β(1 − v²))
  have hv : Tendsto (fun L => exp (-(m * L))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hmpos))
  have hv2 : Tendsto (fun L => exp (-(m * L)) ^ 2) atTop (𝓝 0) := by
    simpa using hv.pow 2
  have hnum : Tendsto (fun L => (1 - exp (-(m * L)) ^ 2) + β * (1 + exp (-(m * L)) ^ 2)) atTop
      (𝓝 (1 + β)) := by
    simpa using (hv2.const_sub 1).add ((hv2.const_add 1).const_mul β)
  have hden : Tendsto (fun L => (1 + exp (-(m * L)) ^ 2) + β * (1 - exp (-(m * L)) ^ 2)) atTop
      (𝓝 (1 + β)) := by
    simpa using (hv2.const_add 1).add ((hv2.const_sub 1).const_mul β)
  have hlim := hnum.div hden (by positivity)
  rw [div_self (by positivity)] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  simp only [Pi.div_apply]
  set v := exp (-(m * L)) with hvdef
  have hvpos : 0 < v := exp_pos _
  have hE : exp (m * L) = v⁻¹ := by rw [hvdef, exp_neg, inv_inv]
  unfold finEfficiency
  rw [← hm, ← hβ, sinh_eq, cosh_eq, hE, ← hvdef]
  have hv1 : v < 1 := by rw [hvdef]; exact exp_lt_one_iff.mpr (by nlinarith)
  have hvsq : v ^ 2 < 1 := by nlinarith
  have h1 : 0 < 1 + v ^ 2 + β * (1 - v ^ 2) := by
    have : 0 < β * (1 - v ^ 2) := mul_pos hβpos (by linarith)
    nlinarith
  have h2 : 0 < (v⁻¹ + v) / 2 + β * ((v⁻¹ - v) / 2) := by
    have : 1 < v⁻¹ := (one_lt_inv₀ hvpos).mpr hv1
    have : 0 < β * ((v⁻¹ - v) / 2) := mul_pos hβpos (by linarith)
    have : 0 < v⁻¹ := by positivity
    linarith
  field_simp

end Stoodfast.Physics.Thermo

end

#print axioms Stoodfast.Physics.Thermo.viewFactor_eq
#print axioms Stoodfast.Physics.Thermo.viewFactor_close
#print axioms Stoodfast.Physics.Thermo.viewFactor_far
#print axioms Stoodfast.Physics.Thermo.viewFactor_small_emitter
#print axioms Stoodfast.Physics.Thermo.finEfficiency_short
#print axioms Stoodfast.Physics.Thermo.finEfficiency_long
