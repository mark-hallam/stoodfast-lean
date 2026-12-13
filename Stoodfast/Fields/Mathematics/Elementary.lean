/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · mathematics · everyday exact formulas

Five formulas from the mathematics field of the library, each proved from the statement that
defines it.

## Main results

* `balance_closed`, `payment_derived`, `payment_perpetuity` (spec `loan-amortization-payment`):
  a balance that grows by interest `r` and falls by a level payment `A` each period is paid off
  after exactly `n` periods if and only if `A = P r/(1 − (1 + r)^(−n))`; `A → P r` as `n → ∞`.
* `doublingTime_derived`, `doublingTime_smallRate` (spec `rule-of-72-doubling-time`):
  `(1 + r)^t = 2` if and only if `t = ln 2/ln(1 + r)`; `r t → ln 2` as `r → 0` (rule of 69.3).
* `sagitta_derived`, `sagitta_chord`, `sagitta_bounds` (spec `sagitta-of-circular-arc`):
  Pythagoras forces the sagitta; intersecting-chords identity `s (2R − s) = c²/4`; the bounds
  `c²/(8R) ≤ s ≤ c²/(4R)`.
* `ellipsePerimeter_circle`, `ellipsePerimeter_flat` (spec `ellipse-perimeter-ramanujan`): the
  exact perimeter integral is `2π a` for `b = a` and `4a` for `b = 0` (the two ends of the spec's
  limits).
* `stirlingError_tendsto_zero` (spec `stirling-factorial`): along the natural numbers the
  logarithmic error of Stirling's formula tends to zero.

## Assumptions

Loan: interest is charged on the outstanding balance once per period and the payment is made at
the end of the period. Sagitta: `0 ≤ s ≤ R` (the minor arc).

## Not proved

Ramanujan's approximations to the ellipse perimeter and their error; the first-order small-rate
form of the loan payment; the `c²/(8R)` limit of the sagitta beyond the two-sided bound; the
`1/(12n)` rate and the series of the Stirling error, and the error for non-integer `n`.
-/

noncomputable section

namespace Stoodfast.Fields.Mathematics.Elementary

open Real Filter Topology

/-! ## Level payment on an amortizing loan -/

/-- Level payment `A = P r/(1 − (1 + r)^(−n))`. -/
def payment (P r : ℝ) (n : ℕ) : ℝ := P * r / (1 - (1 + r) ^ (-(n : ℤ)))

/-- **Balance after `k` payments.** If `B 0 = P` and `B (k+1) = (1 + r) B k − A`, then
`B k = (1 + r)^k P − A ((1 + r)^k − 1)/r`. -/
theorem balance_closed {P r A : ℝ} (hr : r ≠ 0) {B : ℕ → ℝ} (h0 : B 0 = P)
    (hstep : ∀ k, B (k + 1) = (1 + r) * B k - A) (k : ℕ) :
    B k = (1 + r) ^ k * P - A * ((1 + r) ^ k - 1) / r := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [hstep, ih, pow_succ]
    field_simp
    ring

/-- **The level payment derived.** With a positive rate and at least one period, the loan is
exactly paid off after `n` payments (`B n = 0`) if and only if the payment is the spec's `A`. -/
theorem payment_derived {P r A : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {B : ℕ → ℝ}
    (h0 : B 0 = P) (hstep : ∀ k, B (k + 1) = (1 + r) * B k - A) :
    B n = 0 ↔ A = payment P r n := by
  rw [balance_closed hr.ne' h0 hstep n]
  unfold payment
  rw [zpow_neg, zpow_natCast]
  set q : ℝ := (1 + r) ^ n with hq
  have hq1 : 1 < q := one_lt_pow₀ (by linarith) hn.ne'
  have hq0 : q ≠ 0 := by positivity
  have hq1' : q - 1 ≠ 0 := by linarith
  have h1 : 1 - q⁻¹ ≠ 0 := by
    have : 1 - q⁻¹ = (q - 1) / q := by field_simp
    rw [this]
    positivity
  constructor
  · intro h
    have h2 : A * (q - 1) / r = q * P := by linarith
    have h' : A * (q - 1) = q * P * r := by rwa [div_eq_iff hr.ne'] at h2
    rw [eq_div_iff h1]
    have e : A * (1 - q⁻¹) = A * (q - 1) * q⁻¹ := by field_simp
    rw [e, h']
    field_simp
  · intro h
    have h' : A * (1 - q⁻¹) = P * r := by rw [h]; field_simp
    have e : A * (q - 1) = A * (1 - q⁻¹) * q := by field_simp
    rw [e, h']
    field_simp
    ring

/-- Perpetuity (spec `limits[1]`): `A → P r` as the number of periods grows, for `r > 0`. -/
theorem payment_perpetuity (P : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => payment P r n) atTop (𝓝 (P * r)) := by
  have h : Tendsto (fun n : ℕ => ((1 + r) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by linarith))
  have := (tendsto_const_nhds (x := P * r)).div ((tendsto_const_nhds (x := (1 : ℝ))).sub h)
    (by norm_num)
  rw [sub_zero, div_one] at this
  refine this.congr fun n => ?_
  simp [payment]

/-! ## Doubling time at compound interest -/

/-- Doubling time `t = ln 2/ln(1 + r)`. -/
def doublingTime (r : ℝ) : ℝ := Real.log 2 / Real.log (1 + r)

/-- **Derived.** For a positive rate, `(1 + r)^t = 2` if and only if `t` is the spec's
doubling time. -/
theorem doublingTime_derived {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (1 + r) ^ t = 2 ↔ t = doublingTime r := by
  have h1 : (0 : ℝ) < 1 + r := by linarith
  have hl : 0 < Real.log (1 + r) := Real.log_pos (by linarith)
  unfold doublingTime
  rw [Real.rpow_def_of_pos h1, eq_div_iff hl.ne']
  constructor
  · intro h
    have := congrArg Real.log h
    rw [Real.log_exp] at this
    linarith
  · intro h
    rw [show Real.log (1 + r) * t = Real.log 2 by linarith, Real.exp_log two_pos]

/-- Small rate (spec `limits[1]`, the rule of 69.3): `r · t(r) → ln 2` as `r → 0`. -/
theorem doublingTime_smallRate :
    Tendsto (fun r : ℝ => r * doublingTime r) (𝓝[≠] 0) (𝓝 (Real.log 2)) := by
  have hd : HasDerivAt (fun r : ℝ => Real.log (1 + r)) 1 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
    simpa using this
  have hs : Tendsto (fun t : ℝ => t⁻¹ * Real.log (1 + t)) (𝓝[≠] 0) (𝓝 1) := by
    simpa using hd.tendsto_slope_zero
  have := (hs.inv₀ one_ne_zero).const_mul (Real.log 2)
  rw [inv_one, mul_one] at this
  refine this.congr fun r => ?_
  change Real.log 2 * (r⁻¹ * Real.log (1 + r))⁻¹ = r * (Real.log 2 / Real.log (1 + r))
  rw [mul_inv, inv_inv]
  ring

/-! ## Sagitta of a circular arc -/

/-- Sagitta `s = R − √(R² − c²/4)` of an arc of radius `R` over a chord `c`. -/
def sagitta (R c : ℝ) : ℝ := R - √(R ^ 2 - c ^ 2 / 4)

/-- **Derived from Pythagoras.** The midpoint of the chord is at distance `R − s` from the
centre and `c/2` from either end, so `(R − s)² + (c/2)² = R²`; with `s ≤ R` this forces the
spec's formula. -/
theorem sagitta_derived {R c s : ℝ} (hs : s ≤ R) (hp : (R - s) ^ 2 + (c / 2) ^ 2 = R ^ 2) :
    s = sagitta R c := by
  unfold sagitta
  rw [show R ^ 2 - c ^ 2 / 4 = (R - s) ^ 2 by linarith, Real.sqrt_sq (by linarith)]
  ring

/-- **Intersecting chords.** `s (2R − s) = c²/4` whenever the chord fits in the circle. -/
theorem sagitta_chord {R c : ℝ} (h : c ^ 2 / 4 ≤ R ^ 2) :
    sagitta R c * (2 * R - sagitta R c) = c ^ 2 / 4 := by
  unfold sagitta
  have := Real.sq_sqrt (sub_nonneg.mpr h)
  linear_combination (-1 : ℝ) * this

/-- **Two-sided bound.** `c²/(8R) ≤ s ≤ c²/(4R)`: the everyday parabolic rule `c²/(8R)` (spec
`limits[0]`) always underestimates the sagitta, by at most a factor of two. -/
theorem sagitta_bounds {R c : ℝ} (hR : 0 < R) (h : c ^ 2 / 4 ≤ R ^ 2) :
    c ^ 2 / (8 * R) ≤ sagitta R c ∧ sagitta R c ≤ c ^ 2 / (4 * R) := by
  have hch := sagitta_chord h
  have hq0 : 0 ≤ √(R ^ 2 - c ^ 2 / 4) := Real.sqrt_nonneg _
  have hqR : √(R ^ 2 - c ^ 2 / 4) ≤ R := by
    calc √(R ^ 2 - c ^ 2 / 4) ≤ √(R ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg c])
      _ = R := Real.sqrt_sq hR.le
  have hs0 : 0 ≤ sagitta R c := by unfold sagitta; linarith
  have hsR : sagitta R c ≤ R := by unfold sagitta; linarith
  constructor
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [le_div_iff₀ (by positivity)]
    nlinarith

/-! ## Perimeter of an ellipse -/

/-- Exact perimeter `P = 4 ∫₀^{π/2} √(a² cos² t + b² sin² t) dt`. -/
def ellipsePerimeter (a b : ℝ) : ℝ :=
  4 * ∫ t in (0 : ℝ)..π / 2, √(a ^ 2 * cos t ^ 2 + b ^ 2 * sin t ^ 2)

/-- Circle (`b = a`, the end of spec `limits[0]`): the perimeter is `2π a = π (a + b)`. -/
theorem ellipsePerimeter_circle {a : ℝ} (ha : 0 ≤ a) : ellipsePerimeter a a = 2 * π * a := by
  unfold ellipsePerimeter
  have h : ∀ t : ℝ, √(a ^ 2 * cos t ^ 2 + a ^ 2 * sin t ^ 2) = a := fun t => by
    rw [← mul_add, cos_sq_add_sin_sq, mul_one, Real.sqrt_sq ha]
  simp only [h, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Flat ellipse (`b = 0`, the end of spec `limits[1]`): the perimeter is `4a`. -/
theorem ellipsePerimeter_flat {a : ℝ} (ha : 0 ≤ a) : ellipsePerimeter a 0 = 4 * a := by
  unfold ellipsePerimeter
  have h : ∀ t ∈ Set.uIcc (0 : ℝ) (π / 2),
      √(a ^ 2 * cos t ^ 2 + 0 ^ 2 * sin t ^ 2) = a * cos t := by
    intro t ht
    rw [Set.uIcc_of_le (by positivity)] at ht
    have hc : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], ht.2⟩
    rw [show a ^ 2 * cos t ^ 2 + 0 ^ 2 * sin t ^ 2 = (a * cos t) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg ha hc)]
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const_mul, integral_cos]
  simp

/-! ## Stirling's formula -/

/-- Logarithmic error of Stirling's formula, `μ(n) = ln Γ(n+1) − ln(2π n)/2 − n ln n + n`. -/
def stirlingError (n : ℝ) : ℝ :=
  Real.log (Gamma (n + 1)) - Real.log (2 * π * n) / 2 - n * Real.log n + n

/-- For a positive natural number the error is `ln` of Mathlib's Stirling sequence
`n!/(√(2n) (n/e)ⁿ)` minus `ln √π`. -/
lemma stirlingError_eq {n : ℕ} (hn : 0 < n) :
    stirlingError n = Real.log (Stirling.stirlingSeq n) - Real.log (√π) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have e1 : Real.log (2 * π * n) = Real.log 2 + Real.log π + Real.log n := by
    rw [Real.log_mul (by positivity) hn'.ne', Real.log_mul (by positivity) pi_pos.ne']
  have e2 : Real.log (√(2 * n) * (n / rexp 1) ^ n) =
      (Real.log 2 + Real.log n) / 2 + n * (Real.log n - 1) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
      Real.log_pow, Real.log_div hn'.ne' (Real.exp_pos 1).ne', Real.log_exp,
      Real.log_mul (by positivity) hn'.ne']
  unfold stirlingError Stirling.stirlingSeq
  rw [Real.Gamma_nat_eq_factorial, Real.log_div hf.ne' (by positivity), e1, e2,
    Real.log_sqrt pi_pos.le]
  ring

/-- **Stirling's formula is asymptotically exact** (the content behind spec `limits[0]`,
`μ(n) ≈ 1/(12n) → 0`): the logarithmic error tends to zero along the natural numbers. -/
theorem stirlingError_tendsto_zero :
    Tendsto (fun n : ℕ => stirlingError n) atTop (𝓝 0) := by
  have hpi : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  have h := ((Real.continuousAt_log hpi).tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi).sub_const (Real.log (√π))
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (stirlingError_eq hn).symm

end Stoodfast.Fields.Mathematics.Elementary

#print axioms Stoodfast.Fields.Mathematics.Elementary.payment_derived
#print axioms Stoodfast.Fields.Mathematics.Elementary.payment_perpetuity
#print axioms Stoodfast.Fields.Mathematics.Elementary.doublingTime_derived
#print axioms Stoodfast.Fields.Mathematics.Elementary.doublingTime_smallRate
#print axioms Stoodfast.Fields.Mathematics.Elementary.sagitta_derived
#print axioms Stoodfast.Fields.Mathematics.Elementary.sagitta_bounds
#print axioms Stoodfast.Fields.Mathematics.Elementary.ellipsePerimeter_circle
#print axioms Stoodfast.Fields.Mathematics.Elementary.ellipsePerimeter_flat
#print axioms Stoodfast.Fields.Mathematics.Elementary.stirlingError_tendsto_zero
