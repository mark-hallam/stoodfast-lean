/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · nuclear · criticality algebra, escape probability, dead time and barrier passage

Short closed forms of reactor statics and counting, each proved from the equation that
defines it.

Specs covered: `two-group-critical-buckling`, `subcritical-multiplication-factor`,
`modified-one-group-keff`, `wigner-rational-escape-probability`,
`nonparalyzable-dead-time-true-rate`, `hill-wheeler-fission-penetrability`.

## Main results

* `twoGroupBuckling_critical`: the spec's `B²` satisfies `(1 + τB²)(1 + L₂²B²) = k∞`.
* `twoGroupBuckling_unique`: it is the only non-negative root.
* `twoGroupBuckling_no_fast_migration`: at `τ = 0` it is exactly `(k∞ − 1)/L₂²`.
* `twoGroupBuckling_le`: `B² ≤ (k∞ − 1)/(τ + L₂²)`, the modified one-group value.
* `subcritical_hasSum`: `1/(1 − k)` is the sum of the fission generations `1 + k + k² + …`.
* `subcritical_first_order`: `1/(1 − k) = 1 + k + k²/(1 − k)`.
* `modifiedOneGroup_infinite`, `modifiedOneGroup_no_age`, `modifiedOneGroup_leakage`: the
  three stated limits of `k∞/(1 + (L² + τ)B²)`.
* `modifiedOneGroup_ge_twoGroup`: it is never below the two-group value
  `k∞/((1 + τB²)(1 + L²B²))`, and equals it when `τ L² B⁴ = 0`.
* `wigner_thin`, `wigner_thick`: `0 ≤ P − (1 − x) ≤ x²` and `0 ≤ 1/x − P ≤ 1/x²` with
  `x = Σ ℓ`: both limits with explicit error bounds.
* `deadTime_true_rate`, `deadTime_observed`: `m = n/(1 + nτ)` if and only if
  `n = m/(1 − mτ)` (for a physical rate).
* `deadTime_first_order`: `m/(1 − mτ) = m(1 + mτ) + m(mτ)²/(1 − mτ)`.
* `hillWheeler_above`, `hillWheeler_below`: `P → 1` far above the barrier and
  `P/e^{2πE/ħω} → 1` far below.
* `hillWheeler_symm`: `P(E) + P(−E) = 1`.

## Assumptions

Two-group bare-reactor diffusion theory without fast fission (criticality condition taken as
the defining equation); a non-paralyzable counter; the parabolic-barrier transmission formula
(taken as the definition).

## Not proved

The diffusion-theory derivation of the criticality condition; the quality of the Wigner
rational approximation against the exact escape probability; the quantum-mechanical
derivation of the Hill–Wheeler formula.
-/

noncomputable section

namespace Stoodfast.Fields.Nuclear.Criticality

open Real Filter Topology

/-! ## Two-group critical buckling -/

/-- The spec's two-group material buckling
`2(k∞ − 1)/((τ + L₂²) + √((τ + L₂²)² + 4 τ L₂² (k∞ − 1)))`. -/
def twoGroupBuckling (k tau L2 : ℝ) : ℝ :=
  2 * (k - 1) / ((tau + L2) + √((tau + L2) ^ 2 + 4 * tau * L2 * (k - 1)))

/-- **Solves the criticality condition.** `(1 + τB²)(1 + L₂²B²) = k∞`. -/
theorem twoGroupBuckling_critical {k tau L2 : ℝ} (hk : 1 ≤ k) (ht : 0 ≤ tau) (hL : 0 ≤ L2)
    (hpos : 0 < tau + L2) :
    (1 + tau * twoGroupBuckling k tau L2) * (1 + L2 * twoGroupBuckling k tau L2) = k := by
  have hdisc : 0 ≤ (tau + L2) ^ 2 + 4 * tau * L2 * (k - 1) := by
    have : 0 ≤ 4 * tau * L2 * (k - 1) := by
      have := sub_nonneg.mpr hk
      positivity
    positivity
  unfold twoGroupBuckling
  set s := √((tau + L2) ^ 2 + 4 * tau * L2 * (k - 1)) with hs
  have hs2 : s ^ 2 = (tau + L2) ^ 2 + 4 * tau * L2 * (k - 1) := Real.sq_sqrt hdisc
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hd : 0 < tau + L2 + s := by linarith
  have e1 : 1 + tau * (2 * (k - 1) / (tau + L2 + s)) =
      (tau + L2 + s + 2 * tau * (k - 1)) / (tau + L2 + s) := by
    field_simp
  have e2 : 1 + L2 * (2 * (k - 1) / (tau + L2 + s)) =
      (tau + L2 + s + 2 * L2 * (k - 1)) / (tau + L2 + s) := by
    field_simp
  rw [e1, e2, div_mul_div_comm, div_eq_iff (by positivity)]
  linear_combination (-(k - 1)) * hs2

/-- The buckling is non-negative for `k∞ ≥ 1`. -/
theorem twoGroupBuckling_nonneg {k tau L2 : ℝ} (hk : 1 ≤ k) (hpos : 0 < tau + L2) :
    0 ≤ twoGroupBuckling k tau L2 := by
  have := sub_nonneg.mpr hk
  unfold twoGroupBuckling
  positivity

/-- **Uniqueness.** A non-negative `B²` satisfying the criticality condition is the spec's. -/
theorem twoGroupBuckling_unique {k tau L2 B : ℝ} (hk : 1 ≤ k) (ht : 0 ≤ tau) (hL : 0 ≤ L2)
    (hpos : 0 < tau + L2) (hB : 0 ≤ B) (h : (1 + tau * B) * (1 + L2 * B) = k) :
    B = twoGroupBuckling k tau L2 := by
  have h' := twoGroupBuckling_critical hk ht hL hpos
  have hB' := twoGroupBuckling_nonneg hk hpos
  set B' := twoGroupBuckling k tau L2
  have hprod : (B - B') * (tau * L2 * (B + B') + (tau + L2)) = 0 := by
    linear_combination h - h'
  have hfac : 0 < tau * L2 * (B + B') + (tau + L2) := by positivity
  rcases mul_eq_zero.1 hprod with h0 | h0
  · linarith
  · exact absurd h0 hfac.ne'

/-- **No fast migration** (spec `limits[1]`): at `τ = 0` the buckling is exactly the
one-group value `(k∞ − 1)/L₂²`. -/
theorem twoGroupBuckling_no_fast_migration {L2 : ℝ} (k : ℝ) (hL : 0 < L2) :
    twoGroupBuckling k 0 L2 = (k - 1) / L2 := by
  simp only [twoGroupBuckling, zero_add, mul_zero, zero_mul, add_zero, Real.sqrt_sq hL.le]
  field_simp
  ring

/-- **Near critical** (spec `limits[0]`) as a bound: the two-group buckling never exceeds the
modified one-group value `(k∞ − 1)/(τ + L₂²)`. -/
theorem twoGroupBuckling_le {k tau L2 : ℝ} (hk : 1 ≤ k) (ht : 0 ≤ tau) (hL : 0 ≤ L2)
    (hpos : 0 < tau + L2) : twoGroupBuckling k tau L2 ≤ (k - 1) / (tau + L2) := by
  have hk' := sub_nonneg.mpr hk
  have hle : tau + L2 ≤ √((tau + L2) ^ 2 + 4 * tau * L2 * (k - 1)) := by
    apply Real.le_sqrt_of_sq_le
    have : 0 ≤ 4 * tau * L2 * (k - 1) := by positivity
    linarith
  unfold twoGroupBuckling
  rw [div_le_div_iff₀ (by linarith) hpos]
  nlinarith

/-! ## Subcritical multiplication -/

/-- **Derived as a sum over generations.** Each source neutron starts a chain with `kⁿ`
neutrons in generation `n`; for `0 ≤ k < 1` the total is the spec's `1/(1 − k)`. -/
theorem subcritical_hasSum {k : ℝ} (h0 : 0 ≤ k) (h1 : k < 1) :
    HasSum (fun n : ℕ => k ^ n) (1 / (1 - k)) := by
  simpa using hasSum_geometric_of_lt_one h0 h1

/-- **Deeply subcritical** (spec `limits[0]`): `1/(1 − k) = 1 + k + k²/(1 − k)`, so `1 + k`
is exact up to a term of second order. -/
theorem subcritical_first_order {k : ℝ} (h1 : k ≠ 1) :
    1 / (1 - k) = 1 + k + k ^ 2 / (1 - k) := by
  have : 1 - k ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  field_simp
  ring

/-! ## Modified one-group multiplication factor -/

/-- The spec's `k_eff = k∞/(1 + (L² + τ)B²)`. -/
def modifiedOneGroup (kinf tau L B2 : ℝ) : ℝ := kinf / (1 + (L ^ 2 + tau) * B2)

/-- **Infinite medium** (spec `limits[0]`): no leakage at `B² = 0`. -/
theorem modifiedOneGroup_infinite (kinf tau L : ℝ) : modifiedOneGroup kinf tau L 0 = kinf := by
  simp [modifiedOneGroup]

/-- **Vanishing Fermi age** (spec `limits[1]`): one-group theory. -/
theorem modifiedOneGroup_no_age (kinf L B2 : ℝ) :
    modifiedOneGroup kinf 0 L B2 = kinf / (1 + L ^ 2 * B2) := by
  simp [modifiedOneGroup]

/-- **Migration-dominated leakage** (spec `limits[2]`): `k_eff (L² + τ)B² → k∞` as
`B² → ∞`. -/
theorem modifiedOneGroup_leakage {tau L : ℝ} (kinf : ℝ) (hM : 0 < L ^ 2 + tau) :
    Tendsto (fun B2 => modifiedOneGroup kinf tau L B2 * ((L ^ 2 + tau) * B2)) atTop
      (𝓝 kinf) := by
  have h0 : Tendsto (fun B2 : ℝ => 1 / ((L ^ 2 + tau) * B2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hM)
  have h := (tendsto_const_nhds (x := kinf)).div
    (h0.add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)
  rw [zero_add, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B2 hB
  have hx : 0 < (L ^ 2 + tau) * B2 := by positivity
  simp only [Pi.div_apply, modifiedOneGroup]
  field_simp

/-- **Against two-group theory.** For non-negative `τ`, `L²B²` data the modified one-group
value is at least the two-group value `k∞/((1 + τB²)(1 + L²B²))`: it drops the positive
cross term `τ L² B⁴` from the denominator. -/
theorem modifiedOneGroup_ge_twoGroup {kinf tau L B2 : ℝ} (hk : 0 ≤ kinf) (ht : 0 ≤ tau)
    (hB : 0 ≤ B2) :
    kinf / ((1 + tau * B2) * (1 + L ^ 2 * B2)) ≤ modifiedOneGroup kinf tau L B2 := by
  unfold modifiedOneGroup
  apply div_le_div_of_nonneg_left hk (by positivity)
  nlinarith [mul_nonneg (mul_nonneg ht hB) (mul_nonneg (sq_nonneg L) hB)]

/-! ## Wigner rational escape probability -/

/-- The spec's Wigner rational approximation `1/(1 + Σ ℓ)`. -/
def wigner (Sigma ell : ℝ) : ℝ := 1 / (1 + Sigma * ell)

/-- **Optically thin** (spec `limits[0]`) with its error: `0 ≤ P − (1 − Σℓ) ≤ (Σℓ)²`. -/
theorem wigner_thin {Sigma ell : ℝ} (hS : 0 ≤ Sigma) (hl : 0 ≤ ell) :
    0 ≤ wigner Sigma ell - (1 - Sigma * ell) ∧
      wigner Sigma ell - (1 - Sigma * ell) ≤ (Sigma * ell) ^ 2 := by
  have hx : 0 ≤ Sigma * ell := by positivity
  have e : wigner Sigma ell - (1 - Sigma * ell) = (Sigma * ell) ^ 2 / (1 + Sigma * ell) := by
    unfold wigner
    field_simp
    ring
  rw [e]
  exact ⟨by positivity, div_le_self (by positivity) (by linarith)⟩

/-- **Optically thick** (spec `limits[1]`) with its error: `0 ≤ 1/(Σℓ) − P ≤ 1/(Σℓ)²`. -/
theorem wigner_thick {Sigma ell : ℝ} (hS : 0 < Sigma) (hl : 0 < ell) :
    0 ≤ 1 / (Sigma * ell) - wigner Sigma ell ∧
      1 / (Sigma * ell) - wigner Sigma ell ≤ 1 / (Sigma * ell) ^ 2 := by
  have hx : 0 < Sigma * ell := by positivity
  have e : 1 / (Sigma * ell) - wigner Sigma ell = 1 / ((Sigma * ell) * (1 + Sigma * ell)) := by
    unfold wigner
    field_simp
    ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  nlinarith

/-! ## Non-paralyzable dead time -/

/-- **Derived (inversion).** If the recorded rate is `m = n/(1 + nτ)` with `1 + nτ ≠ 0`, the
true rate is the spec's `n = m/(1 − mτ)`. -/
theorem deadTime_true_rate {n m tau : ℝ} (hden : 1 + n * tau ≠ 0) (h : m = n / (1 + n * tau)) :
    n = m / (1 - m * tau) := by
  have h1 : 1 - m * tau = 1 / (1 + n * tau) := by
    rw [h]
    field_simp
    ring
  rw [h1, h]
  field_simp

/-- Conversely, the spec's true rate reproduces the recorded rate (for `mτ ≠ 1`). -/
theorem deadTime_observed {m tau : ℝ} (hden : 1 - m * tau ≠ 0) :
    m = (m / (1 - m * tau)) / (1 + (m / (1 - m * tau)) * tau) := by
  have h1 : 1 + m / (1 - m * tau) * tau = 1 / (1 - m * tau) := by
    field_simp
    ring
  rw [h1]
  field_simp

/-- **First-order correction** (spec `limits[1]`), with its exact remainder:
`m/(1 − mτ) = m(1 + mτ) + m(mτ)²/(1 − mτ)`. -/
theorem deadTime_first_order {m tau : ℝ} (hden : 1 - m * tau ≠ 0) :
    m / (1 - m * tau) = m * (1 + m * tau) + m * (m * tau) ^ 2 / (1 - m * tau) := by
  field_simp
  ring

/-! ## Hill–Wheeler barrier penetrability -/

/-- The spec's transmission probability through an inverted parabolic barrier,
`1/(1 + e^{−2πE/ħω})`. -/
def hillWheeler (E hw : ℝ) : ℝ := 1 / (1 + exp (-2 * π * E / hw))

/-- `−2πE/ħω → −∞` as `E → ∞` (for `ħω > 0`). -/
lemma tendsto_exponent_atTop {hw : ℝ} (h : 0 < hw) :
    Tendsto (fun E : ℝ => -2 * π * E / hw) atTop atBot := by
  have hc : -(2 * π / hw) < 0 := by
    have := pi_pos
    have : 0 < 2 * π / hw := by positivity
    linarith
  refine (tendsto_id.const_mul_atTop_of_neg hc).congr fun E => ?_
  simp only [id]
  ring

/-- `−2πE/ħω → +∞` as `E → −∞` (for `ħω > 0`). -/
lemma tendsto_exponent_atBot {hw : ℝ} (h : 0 < hw) :
    Tendsto (fun E : ℝ => -2 * π * E / hw) atBot atTop := by
  have hc : -(2 * π / hw) < 0 := by
    have := pi_pos
    have : 0 < 2 * π / hw := by positivity
    linarith
  refine (tendsto_id.const_mul_atBot_of_neg hc).congr fun E => ?_
  simp only [id]
  ring

/-- **Far above the barrier** (spec `limits[1]`): `P → 1`. -/
theorem hillWheeler_above {hw : ℝ} (h : 0 < hw) :
    Tendsto (fun E => hillWheeler E hw) atTop (𝓝 1) := by
  have e := tendsto_exp_atBot.comp (tendsto_exponent_atTop h)
  have := (tendsto_const_nhds (x := (1 : ℝ))).div ((tendsto_const_nhds (x := (1 : ℝ))).add e)
    (by norm_num)
  rw [add_zero, div_one] at this
  exact this

/-- **Far below the barrier** (spec `limits[0]`): `P/e^{2πE/ħω} → 1` as `E → −∞`. -/
theorem hillWheeler_below {hw : ℝ} (h : 0 < hw) :
    Tendsto (fun E => hillWheeler E hw / exp (2 * π * E / hw)) atBot (𝓝 1) := by
  have e := (tendsto_exp_atTop.comp (tendsto_exponent_atBot h)).inv_tendsto_atTop
  have := (tendsto_const_nhds (x := (1 : ℝ))).div (e.add (tendsto_const_nhds (x := (1 : ℝ))))
    (by norm_num)
  rw [zero_add, div_one] at this
  refine this.congr fun E => ?_
  have hx : exp (2 * π * E / hw) = (exp (-2 * π * E / hw))⁻¹ := by
    rw [← exp_neg]
    congr 1
    ring
  have hp : 0 < exp (-2 * π * E / hw) := exp_pos _
  simp only [Pi.div_apply, Pi.inv_apply, Function.comp_apply, hillWheeler]
  rw [hx]
  field_simp

/-- **Symmetry about the barrier top.** `P(E) + P(−E) = 1`; in particular `P(0) = 1/2`. -/
theorem hillWheeler_symm (E hw : ℝ) : hillWheeler E hw + hillWheeler (-E) hw = 1 := by
  have hx : exp (-2 * π * -E / hw) = (exp (-2 * π * E / hw))⁻¹ := by
    rw [← exp_neg]
    congr 1
    ring
  have hp : 0 < exp (-2 * π * E / hw) := exp_pos _
  simp only [hillWheeler]
  rw [hx]
  field_simp
  ring

end Stoodfast.Fields.Nuclear.Criticality

end

#print axioms Stoodfast.Fields.Nuclear.Criticality.twoGroupBuckling_critical
#print axioms Stoodfast.Fields.Nuclear.Criticality.twoGroupBuckling_unique
#print axioms Stoodfast.Fields.Nuclear.Criticality.subcritical_hasSum
#print axioms Stoodfast.Fields.Nuclear.Criticality.modifiedOneGroup_leakage
#print axioms Stoodfast.Fields.Nuclear.Criticality.wigner_thin
#print axioms Stoodfast.Fields.Nuclear.Criticality.wigner_thick
#print axioms Stoodfast.Fields.Nuclear.Criticality.deadTime_true_rate
#print axioms Stoodfast.Fields.Nuclear.Criticality.hillWheeler_above
#print axioms Stoodfast.Fields.Nuclear.Criticality.hillWheeler_below
