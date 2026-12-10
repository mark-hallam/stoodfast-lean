/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Chemistry layer · Butler–Volmer kinetics: overpotential and the Stern–Geary relation

**Butler–Volmer equation.** For a one-step electrode reaction with exchange current density
`j₀` and transfer coefficients `α_a, α_c > 0`, the net (anodic-positive) current density at
overpotential `η` is

  `j = j₀ (exp(α_a u) − exp(−α_c u))`,   `u = F η/(R T)`.

The right side is a strictly increasing bijection of `u` onto `ℝ`, so the overpotential is
the **unique** root `η = (RT/F) u*(j/j₀)`. The spec writes this as
`R T/F · root(j/j₀ − exp(α_a u) + exp(−α_c u), u, ...)`.

Sources: J. A. V. Butler, *Trans. Faraday Soc.* 19 (1924) 729; T. Erdey-Grúz and M. Volmer,
*Z. Phys. Chem.* 150A (1930) 203; A. J. Bard and L. R. Faulkner, *Electrochemical Methods*,
2nd ed. (Wiley, 2001), eqs. 3.4.11 (Butler–Volmer), 3.4.12 (linear region) and 3.4.15
(Tafel) (equation numbers to check).

**Stern–Geary.** At a corroding electrode both branches obey Tafel kinetics about the
corrosion potential (Wagner–Traud): `i_net(ΔE) = i_corr (10^{ΔE/b_a} − 10^{−ΔE/b_c})`. With the
secant polarisation resistance `R_p = ΔE/i_net`, `i_corr = ΔE/(R_p (e^{ln10 ΔE/b_a} −
e^{−ln10 ΔE/b_c}))` exactly. Source: M. Stern and A. L. Geary, *J. Electrochem. Soc.* 104
(1957) 56–63.

## Main results

* `bv_strictMono`, `bv_surjective`: the Butler–Volmer curve is a strictly increasing
  bijection of `ℝ`.
* `spec_bv_unique_root`: existence and uniqueness of the root (so the spec's `root(...)` is
  well defined, whatever starting guess is used).
* `bv_symmetric_root`: for `α_a = α_c` the root is `2 asinh(j/(2j₀))/(α_a + α_c)` (the spec's
  starting guess is the exact answer in the symmetric case).
* `spec_bv_low_field`: `η / (RT j/(F j₀ (α_a + α_c))) → 1` as `j → 0⁺`.
* `spec_bv_tafel`: `η / ((RT/(α_a F)) ln(j/j₀)) → 1` as `j → ∞`.
* `spec_stern_geary_derived`, `spec_stern_geary_small_signal`, `spec_stern_geary_anodic`:
  the Stern–Geary secant formula, its small-signal limit and its large-anodic-step limit.

## Assumptions

Butler–Volmer kinetics (one-step, no mass-transport limitation, constant transfer
coefficients); Tafel behaviour of both corrosion branches.

## Not proved

The Butler–Volmer law from transition-state theory.
-/

noncomputable section

namespace Stoodfast.Chemistry.ButlerVolmer

open Real Filter Topology

/-- The Butler–Volmer current ratio `j/j₀ = exp(α_a u) − exp(−α_c u)`. -/
def bv (αa αc u : ℝ) : ℝ := exp (αa * u) - exp (-αc * u)

/-- The Butler–Volmer current ratio vanishes at zero overpotential. -/
theorem bv_zero (αa αc : ℝ) : bv αa αc 0 = 0 := by simp [bv]

/-- For `α_a, α_c > 0` the Butler–Volmer curve `u ↦ exp(α_a u) − exp(−α_c u)` is strictly
increasing. -/
theorem bv_strictMono {αa αc : ℝ} (ha : 0 < αa) (hc : 0 < αc) : StrictMono (bv αa αc) := by
  intro u v huv
  unfold bv
  have h1 : exp (αa * u) < exp (αa * v) := exp_lt_exp.mpr (by nlinarith)
  have h2 : exp (-αc * v) < exp (-αc * u) := exp_lt_exp.mpr (by nlinarith)
  linarith

/-- The Butler–Volmer curve is continuous. -/
theorem bv_continuous (αa αc : ℝ) : Continuous (bv αa αc) := by unfold bv; fun_prop

/-- The Butler–Volmer curve tends to `+∞` as `u → +∞`. -/
theorem bv_tendsto_atTop {αa αc : ℝ} (ha : 0 < αa) (hc : 0 < αc) :
    Tendsto (bv αa αc) atTop atTop := by
  have h1 : Tendsto (fun u => exp (αa * u)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)
  have h2 : Tendsto (fun u => -exp (-αc * u)) atTop (𝓝 (-0)) :=
    (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))).neg
  have := h1.atTop_add h2
  refine this.congr' ?_
  filter_upwards with u
  simp [bv, sub_eq_add_neg]

/-- The Butler–Volmer curve tends to `−∞` as `u → −∞`. -/
theorem bv_tendsto_atBot {αa αc : ℝ} (ha : 0 < αa) (hc : 0 < αc) :
    Tendsto (bv αa αc) atBot atBot := by
  have h1 : Tendsto (fun u => exp (αa * u)) atBot (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot ha)
  have h2 : Tendsto (fun u => -exp (-αc * u)) atBot atBot :=
    tendsto_neg_atTop_atBot.comp
      (tendsto_exp_atTop.comp (tendsto_id.const_mul_atBot_of_neg (by linarith)))
  have := h2.atBot_add h1
  refine this.congr' ?_
  filter_upwards with u
  simp [bv, sub_eq_add_neg, add_comm]

/-- The Butler–Volmer curve takes every real value. -/
theorem bv_surjective {αa αc : ℝ} (ha : 0 < αa) (hc : 0 < αc) : Function.Surjective (bv αa αc) :=
  (bv_continuous αa αc).surjective (bv_tendsto_atTop ha hc) (bv_tendsto_atBot ha hc)

/-- The Butler–Volmer curve as an order isomorphism of `ℝ`. -/
def bvIso {αa αc : ℝ} (ha : 0 < αa) (hc : 0 < αc) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (bv αa αc) (bv_strictMono ha hc) (bv_surjective ha hc)

/-- The unique root `u*(y)` of `y = exp(α_a u) − exp(−α_c u)`. -/
def bvRoot {αa αc : ℝ} (ha : 0 < αa) (hc : 0 < αc) (y : ℝ) : ℝ := (bvIso ha hc).symm y

/-- `bvRoot` inverts the curve: `bv α_a α_c (u*(y)) = y`. -/
theorem bv_bvRoot {αa αc : ℝ} (ha : 0 < αa) (hc : 0 < αc) (y : ℝ) :
    bv αa αc (bvRoot ha hc y) = y :=
  StrictMono.orderIsoOfSurjective_self_symm_apply _ _ _ y

/-- **Existence and uniqueness of the overpotential.** For `j₀, R, T, F > 0` there is exactly
one `u` with `j/j₀ − exp(α_a u) + exp(−α_c u) = 0`, and the overpotential `η = (RT/F) u` is
the only one satisfying the Butler–Volmer equation. -/
theorem spec_bv_unique_root {αa αc j j0 : ℝ} (ha : 0 < αa) (hc : 0 < αc) :
    ∃! u, j / j0 - exp (αa * u) + exp (-αc * u) = 0 := by
  refine ⟨bvRoot ha hc (j / j0), ?_, ?_⟩
  · have := bv_bvRoot ha hc (j / j0)
    unfold bv at this
    simp only; linarith
  · intro u hu
    apply (bv_strictMono ha hc).injective
    rw [bv_bvRoot]
    unfold bv; linarith

/-- The overpotential from the Butler–Volmer equation is `(RT/F) · u*(j/j₀)`. -/
theorem bv_overpotential_eq {αa αc j j0 R T F η : ℝ} (ha : 0 < αa) (hc : 0 < αc) (hR : 0 < R)
    (hT : 0 < T) (hF : 0 < F)
    (h : j / j0 = exp (αa * (F * η / (R * T))) - exp (-αc * (F * η / (R * T)))) :
    η = R * T / F * bvRoot ha hc (j / j0) := by
  have : bvRoot ha hc (j / j0) = F * η / (R * T) := by
    apply (bv_strictMono ha hc).injective
    rw [bv_bvRoot, h]; rfl
  rw [this]; field_simp

/-- **Symmetric closed form**: for `α_a = α_c` the root is `2 asinh(j/(2j₀))/(α_a + α_c)`. -/
theorem bv_symmetric_root {α j j0 : ℝ} (ha : 0 < α) :
    bvRoot ha ha (j / j0) = 2 * arsinh (j / (2 * j0)) / (α + α) := by
  apply (bv_strictMono ha ha).injective
  rw [bv_bvRoot]
  unfold bv
  rw [show α * (2 * arsinh (j / (2 * j0)) / (α + α)) = arsinh (j / (2 * j0)) by field_simp; ring,
    show -α * (2 * arsinh (j / (2 * j0)) / (α + α)) = -arsinh (j / (2 * j0)) by field_simp; ring]
  have := sinh_arsinh (j / (2 * j0))
  rw [sinh_eq] at this
  rcases eq_or_ne j0 0 with h0 | h0
  · subst h0; simp at this ⊢
  · field_simp at this ⊢; linarith

/-- The root is continuous and vanishes only at `0`. -/
theorem bvRoot_continuous {αa αc : ℝ} (ha : 0 < αa) (hc : 0 < αc) :
    Continuous (bvRoot ha hc) := (bvIso ha hc).symm.continuous

/-- The root at zero current is zero: `u*(0) = 0`. -/
theorem bvRoot_zero {αa αc : ℝ} (ha : 0 < αa) (hc : 0 < αc) : bvRoot ha hc 0 = 0 := by
  apply (bv_strictMono ha hc).injective
  rw [bv_bvRoot, bv_zero]

/-- A positive current ratio `y > 0` has a positive root `u*(y) > 0`. -/
theorem bvRoot_pos {αa αc : ℝ} (ha : 0 < αa) (hc : 0 < αc) {y : ℝ} (hy : 0 < y) :
    0 < bvRoot ha hc y := by
  have h := (bvIso ha hc).symm.strictMono hy
  have h0 := bvRoot_zero ha hc
  unfold bvRoot at h0 ⊢
  rw [h0] at h
  exact h

/-- **Low-field (linear) limit**: `η / (R T j/(F j₀ (α_a + α_c))) → 1` as `j → 0⁺`. -/
theorem spec_bv_low_field {αa αc j0 R T F : ℝ} (ha : 0 < αa) (hc : 0 < αc) (hj0 : 0 < j0)
    (hR : 0 < R) (hT : 0 < T) (hF : 0 < F) :
    Tendsto (fun j => R * T / F * bvRoot ha hc (j / j0) / (R * T * j / (F * j0 * (αa + αc))))
      (𝓝[>] 0) (𝓝 1) := by
  -- slope of `bv` at `0`
  have hd : HasDerivAt (bv αa αc) (αa + αc) 0 := by
    have h1 := ((hasDerivAt_id' (0:ℝ)).const_mul αa).exp
    have h2 := ((hasDerivAt_id' (0:ℝ)).const_mul (-αc)).exp
    convert h1.sub h2 using 1
    · funext x; simp [bv]
    · simp
  have hs := hd.tendsto_slope_zero_right
  simp only [zero_add, bv_zero, sub_zero, smul_eq_mul] at hs
  -- the root maps `0⁺` to `0⁺`
  have hy : Tendsto (fun j => j / j0) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have := ((continuous_id.div_const j0).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with j hj
      exact div_pos hj hj0
  have hr : Tendsto (bvRoot ha hc) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have := ((bvRoot_continuous ha hc).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      rwa [bvRoot_zero] at this
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact bvRoot_pos ha hc hy
  have hcomp := (hs.comp (hr.comp hy)).inv₀ (by positivity)
  have hfinal := hcomp.const_mul (αa + αc)
  rw [mul_inv_cancel₀ (by positivity)] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with j hj
  have hjpos : (0:ℝ) < j := hj
  simp only [Function.comp]
  rw [bv_bvRoot]
  have hr0 := bvRoot_pos ha hc (div_pos hjpos hj0)
  field_simp

/-- **Tafel limit**: `η / ((R T/(α_a F)) ln(j/j₀)) → 1` as `j → ∞`. -/
theorem spec_bv_tafel {αa αc j0 R T F : ℝ} (ha : 0 < αa) (hc : 0 < αc) (hj0 : 0 < j0)
    (hR : 0 < R) (hT : 0 < T) (hF : 0 < F) :
    Tendsto (fun j => R * T / F * bvRoot ha hc (j / j0) / (R * T / (αa * F) * log (j / j0)))
      atTop (𝓝 1) := by
  -- `log (bv u) / (α_a u) → 1` as `u → ∞`
  have hlog : Tendsto (fun u => log (bv αa αc u) / (αa * u)) atTop (𝓝 1) := by
    have hq : Tendsto (fun u => log (1 - exp (-(αa + αc) * u))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun u => 1 - exp (-(αa + αc) * u)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub
          (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith)))
      rw [sub_zero] at h0
      have := (continuousAt_log one_ne_zero).tendsto.comp h0
      rwa [log_one] at this
    have hinv : Tendsto (fun u => (αa * u)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop ha)
    have := (hq.mul hinv).const_add 1
    rw [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with u hu
    have hE : 0 < 1 - exp (-(αa + αc) * u) := by
      rw [sub_pos, exp_lt_one_iff]; nlinarith
    have hbv : bv αa αc u = exp (αa * u) * (1 - exp (-(αa + αc) * u)) := by
      unfold bv
      rw [mul_sub, mul_one, ← exp_add]; ring_nf
    rw [hbv, log_mul (exp_pos _).ne' hE.ne', log_exp]
    have : αa * u ≠ 0 := by positivity
    field_simp
  have hroot : Tendsto (fun j => bvRoot ha hc (j / j0)) atTop atTop :=
    ((bvIso ha hc).symm.tendsto_atTop).comp (tendsto_id.atTop_div_const hj0)
  have h := (hlog.comp hroot).inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  simp only [Function.comp]
  rw [bv_bvRoot]
  have hr0 := bvRoot_pos ha hc (div_pos hj hj0)
  field_simp

/-! ## Stern–Geary -/

/-- **Stern–Geary, derived**: if the net current at anodic step `ΔE` is the Wagner–Traud
sum of two Tafel branches and `R_p = ΔE / i_net` is the secant polarisation resistance, then
`i_corr` is the spec's expression. -/
theorem spec_stern_geary_derived {i_corr i_net R_p dE b_a b_c : ℝ} (hdE : 0 < dE)
    (hi : i_net ≠ 0) (hRp : R_p = dE / i_net)
    (hWT : i_net = i_corr * (exp (log 10 * dE / b_a) - exp (-log 10 * dE / b_c))) :
    i_corr = dE / (R_p * (exp (log 10 * dE / b_a) - exp (-log 10 * dE / b_c))) := by
  have hD : exp (log 10 * dE / b_a) - exp (-log 10 * dE / b_c) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hWT; exact hi hWT
  generalize exp (log 10 * dE / b_a) - exp (-log 10 * dE / b_c) = D at hD hWT ⊢
  subst hWT
  rw [hRp]
  have hc : i_corr ≠ 0 := by rintro rfl; simp at hi
  field_simp

/-- **Small-signal limit (Stern–Geary)**: as `ΔE → 0⁺` the secant formula tends to the
Stern–Geary value `b_a b_c/(ln 10 (b_a + b_c) R_p)` (ratio → 1). -/
theorem spec_stern_geary_small_signal {R_p b_a b_c : ℝ} (hR : 0 < R_p) (ha : 0 < b_a)
    (hc : 0 < b_c) :
    Tendsto (fun dE => dE / (R_p * (exp (log 10 * dE / b_a) - exp (-log 10 * dE / b_c))) /
      (b_a * b_c / (log 10 * (b_a + b_c) * R_p))) (𝓝[>] 0) (𝓝 1) := by
  set p := log 10 / b_a
  set q := log 10 / b_c
  have hl : 0 < log 10 := log_pos (by norm_num)
  have hd : HasDerivAt (fun x => exp (log 10 * x / b_a) - exp (-log 10 * x / b_c)) (p + q) 0 := by
    have h1 := ((hasDerivAt_id' (0:ℝ)).const_mul p).exp
    have h2 := ((hasDerivAt_id' (0:ℝ)).const_mul (-q)).exp
    convert h1.sub h2 using 1
    · funext x; simp only [p, q]; congr 1 <;> congr 1 <;> ring
    · simp
  have hs := hd.tendsto_slope_zero_right
  simp only [zero_add, mul_zero, zero_div, exp_zero, sub_self, sub_zero, smul_eq_mul] at hs
  have hpq : 0 < p + q := by positivity
  have h := (hs.inv₀ hpq.ne').const_mul (p + q)
  rw [mul_inv_cancel₀ hpq.ne'] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : (0:ℝ) < x := hx
  have hD : 0 < exp (log 10 * x / b_a) - exp (-log 10 * x / b_c) := by
    rw [sub_pos, exp_lt_exp]
    have : 0 < log 10 * x := by positivity
    have h1 : 0 < log 10 * x / b_a := by positivity
    have h2 : -log 10 * x / b_c < 0 := by
      rw [neg_mul, neg_div]; exact neg_neg_of_pos (by positivity)
    linarith
  simp only [p, q]
  field_simp
  ring

/-- **Large anodic step**: the secant formula over `ΔE/(R_p e^{ln10 ΔE/b_a})` tends to 1. -/
theorem spec_stern_geary_anodic {R_p b_a b_c : ℝ} (hR : 0 < R_p) (ha : 0 < b_a) (hc : 0 < b_c) :
    Tendsto (fun dE => dE / (R_p * (exp (log 10 * dE / b_a) - exp (-log 10 * dE / b_c))) /
      (dE / (R_p * exp (log 10 * dE / b_a)))) atTop (𝓝 1) := by
  have hl : 0 < log 10 := log_pos (by norm_num)
  set s := log 10 / b_a + log 10 / b_c
  have hspos : 0 < s := by positivity
  have h0 : Tendsto (fun x => 1 - exp (-s * x)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub
      (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith)))
  rw [sub_zero] at h0
  have h := h0.inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hsplit : exp (log 10 * x / b_a) - exp (-log 10 * x / b_c) =
      exp (log 10 * x / b_a) * (1 - exp (-s * x)) := by
    rw [mul_sub, mul_one, ← exp_add]
    congr 2
    simp only [s]; ring
  have hE : 0 < 1 - exp (-s * x) := by rw [sub_pos, exp_lt_one_iff]; nlinarith
  rw [hsplit]
  have := exp_pos (log 10 * x / b_a)
  field_simp

end Stoodfast.Chemistry.ButlerVolmer

end

#print axioms Stoodfast.Chemistry.ButlerVolmer.spec_bv_unique_root
#print axioms Stoodfast.Chemistry.ButlerVolmer.bv_overpotential_eq
#print axioms Stoodfast.Chemistry.ButlerVolmer.bv_symmetric_root
#print axioms Stoodfast.Chemistry.ButlerVolmer.spec_bv_low_field
#print axioms Stoodfast.Chemistry.ButlerVolmer.spec_bv_tafel
#print axioms Stoodfast.Chemistry.ButlerVolmer.spec_stern_geary_derived
#print axioms Stoodfast.Chemistry.ButlerVolmer.spec_stern_geary_small_signal
#print axioms Stoodfast.Chemistry.ButlerVolmer.spec_stern_geary_anodic
