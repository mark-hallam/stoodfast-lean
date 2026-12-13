/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Kinetics.Consecutive
import Stoodfast.Physics.ODE.FirstOrderLinear

/-!
# Fields · nuclear · radioactive decay chains, activation and radiocarbon dating

Radioactive decay is the first-order linear equation `N' = −λ N`; a chain `1 → 2 → 3 →` is
the consecutive first-order system of the kinetics layer with one more decaying member. This
file reuses the kinetics layer (`consA`, `consB` of `Physics/Kinetics/Consecutive.lean`) and
the first-order uniqueness theorem (`Physics/ODE/FirstOrderLinear.lean`).

Specs covered: `bateman-decay-chain`, `transient-equilibrium-activity-ratio`,
`neutron-activation-saturation`, `libby-radiocarbon-age`.

## Main results

* `bateman3_hasDerivAt`, `bateman3_zero`: the three-member Bateman sum solves
  `N₃' = λ₂ N₂ − λ₃ N₃`, `N₃(0) = 0`, with `N₂` the two-member Bateman function.
* `bateman3_unique`: it is the only solution.
* `bateman3_long_time`: `N₃(t) e^{λ₁ t} → N₀ λ₁ λ₂/((λ₂ − λ₁)(λ₃ − λ₁))` as `t → ∞` when the
  parent is the longest lived (spec limit "transient equilibrium with the parent").
* `activityRatio_eq`: the daughter-to-parent activity ratio `λ₂ N₂/(λ₁ N₁)` of the two-member
  chain is the spec's `λ₂/(λ₂ − λ₁) (1 − e^{−(λ₂ − λ₁) t})`.
* `activityRatio_tendsto`, `activityRatio_hasDerivAt_zero`: transient equilibrium
  `→ λ₂/(λ₂ − λ₁)` and early growth with slope `λ₂`.
* `product_hasDerivAt`, `activation_eq`, `activation_no_burnup`: the activation formula is
  `λ` times the solution of `P' = σ_act φ e^{−σ_a φ t} − λ P`, `P(0) = 0`, decayed for `t_d`;
  with no burnup (`σ_a = 0`) it is exactly the textbook saturation formula.
* `libby_age`: if the activity obeys `A' = −(ln 2/T) A`, the elapsed time is
  `−(T/ln 2) ln (A(t)/A(0))`.
* `libby_hasDerivAt_one`: the tangent at activity ratio 1 is `(T/ln 2)(1 − r)`.

## Assumptions

Each nuclide decays with a constant decay constant; the chain starts from pure parent; the
decay constants are pairwise different; the neutron flux is constant during irradiation and
the product's own neutron burnup is left out (as the spec states).

## Not proved

The short-time `t²` law and the nearly-stable-granddaughter limit of the Bateman sum; the
short-irradiation limit of the activation formula; that the radiocarbon activity ratio of a
real sample followed simple decay (reservoir and calibration effects).
-/

noncomputable section

namespace Stoodfast.Fields.Nuclear.DecayChains

open Real Filter Topology
open Stoodfast.Physics.Kinetics

/-- `e^{−k t} → 0` as `t → ∞` for `k > 0`. -/
lemma tendsto_exp_neg_mul {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t : ℝ => exp (-k * t)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))

/-! ## The three-member Bateman chain -/

/-- The spec's exact expression for the third chain member,
`N₃(t) = N₀ λ₁ λ₂ Σᵢ e^{−λᵢ t}/Πⱼ≠ᵢ (λⱼ − λᵢ)`. -/
def bateman3 (N0 l1 l2 l3 t : ℝ) : ℝ :=
  N0 * l1 * l2 * (exp (-l1 * t) / ((l2 - l1) * (l3 - l1)) +
    exp (-l2 * t) / ((l1 - l2) * (l3 - l2)) + exp (-l3 * t) / ((l1 - l3) * (l2 - l3)))

/-- The Bateman sum solves the third chain equation `N₃' = λ₂ N₂ − λ₃ N₃`, where `N₂` is the
two-member Bateman function of the kinetics layer. -/
theorem bateman3_hasDerivAt {l1 l2 l3 : ℝ} (N0 t : ℝ) (h12 : l1 ≠ l2) (h13 : l1 ≠ l3)
    (h23 : l2 ≠ l3) :
    HasDerivAt (bateman3 N0 l1 l2 l3)
      (l2 * consB l1 l2 N0 t - l3 * bateman3 N0 l1 l2 l3 t) t := by
  have e1 := ((hasDerivAt_id' t).const_mul (-l1)).exp
  have e2 := ((hasDerivAt_id' t).const_mul (-l2)).exp
  have e3 := ((hasDerivAt_id' t).const_mul (-l3)).exp
  have h := (((e1.div_const ((l2 - l1) * (l3 - l1))).add
    (e2.div_const ((l1 - l2) * (l3 - l2)))).add
    (e3.div_const ((l1 - l3) * (l2 - l3)))).const_mul (N0 * l1 * l2)
  have a1 : l2 - l1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  have a2 : l3 - l1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h13)
  have a3 : l1 - l2 ≠ 0 := sub_ne_zero.mpr h12
  have a4 : l3 - l2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h23)
  have a5 : l1 - l3 ≠ 0 := sub_ne_zero.mpr h13
  have a6 : l2 - l3 ≠ 0 := sub_ne_zero.mpr h23
  refine h.congr_deriv ?_
  simp only [consB, bateman3]
  field_simp
  ring

/-- No granddaughter atoms at the start: `N₃(0) = 0`. -/
theorem bateman3_zero {l1 l2 l3 : ℝ} (N0 : ℝ) (h12 : l1 ≠ l2) (h13 : l1 ≠ l3)
    (h23 : l2 ≠ l3) : bateman3 N0 l1 l2 l3 0 = 0 := by
  have a1 : l2 - l1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  have a2 : l3 - l1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h13)
  have a3 : l1 - l2 ≠ 0 := sub_ne_zero.mpr h12
  have a4 : l3 - l2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h23)
  have a5 : l1 - l3 ≠ 0 := sub_ne_zero.mpr h13
  have a6 : l2 - l3 ≠ 0 := sub_ne_zero.mpr h23
  have key : 1 / ((l2 - l1) * (l3 - l1)) + 1 / ((l1 - l2) * (l3 - l2)) +
      1 / ((l1 - l3) * (l2 - l3)) = 0 := by
    field_simp
    ring
  simp only [bateman3, mul_zero, exp_zero]
  rw [key, mul_zero]

/-- **Uniqueness.** Any `N₃` with `N₃' = λ₂ N₂ − λ₃ N₃` and `N₃(0) = 0`, fed by the two-member
Bateman function `N₂`, is the spec's Bateman sum. -/
theorem bateman3_unique {l1 l2 l3 N0 : ℝ} (h12 : l1 ≠ l2) (h13 : l1 ≠ l3) (h23 : l2 ≠ l3)
    {N3 : ℝ → ℝ} (hN : ∀ t, HasDerivAt N3 (l2 * consB l1 l2 N0 t - l3 * N3 t) t)
    (h0 : N3 0 = 0) (t : ℝ) : N3 t = bateman3 N0 l1 l2 l3 t := by
  have hd : ∀ s, HasDerivAt (fun s => N3 s - bateman3 N0 l1 l2 l3 s)
      (-l3 * (N3 s - bateman3 N0 l1 l2 l3 s)) s := fun s =>
    ((hN s).sub (bateman3_hasDerivAt N0 s h12 h13 h23)).congr_deriv (by ring)
  have := Physics.ODE.const_coeff_unique hd 0 t
  simp only [h0, bateman3_zero N0 h12 h13 h23, sub_self, zero_mul] at this
  linarith

/-- **Long time** (spec `limits[1]`): with the parent the longest lived (`λ₁ < λ₂`,
`λ₁ < λ₃`), `N₃(t) e^{λ₁ t} → N₀ λ₁ λ₂/((λ₂ − λ₁)(λ₃ − λ₁))`: the granddaughter follows the
parent's decay. -/
theorem bateman3_long_time {l1 l2 l3 : ℝ} (N0 : ℝ) (h12 : l1 < l2) (h13 : l1 < l3) :
    Tendsto (fun t => bateman3 N0 l1 l2 l3 t * exp (l1 * t)) atTop
      (𝓝 (N0 * l1 * l2 / ((l2 - l1) * (l3 - l1)))) := by
  have e2 := tendsto_exp_neg_mul (sub_pos.mpr h12)
  have e3 := tendsto_exp_neg_mul (sub_pos.mpr h13)
  have h := (((tendsto_const_nhds (x := 1 / ((l2 - l1) * (l3 - l1)))).add
    (e2.div_const ((l1 - l2) * (l3 - l2)))).add
    (e3.div_const ((l1 - l3) * (l2 - l3)))).const_mul (N0 * l1 * l2)
  have hlim : N0 * l1 * l2 * (1 / ((l2 - l1) * (l3 - l1)) + 0 / ((l1 - l2) * (l3 - l2)) +
      0 / ((l1 - l3) * (l2 - l3))) = N0 * l1 * l2 / ((l2 - l1) * (l3 - l1)) := by
    simp only [zero_div, add_zero]
    ring
  rw [hlim] at h
  refine h.congr fun t => ?_
  have x2 : exp (-(l2 - l1) * t) = exp (-l2 * t) * exp (l1 * t) := by
    rw [← exp_add]; congr 1; ring
  have x3 : exp (-(l3 - l1) * t) = exp (-l3 * t) * exp (l1 * t) := by
    rw [← exp_add]; congr 1; ring
  have x1 : exp (-l1 * t) * exp (l1 * t) = 1 := by
    rw [← exp_add]; simp
  simp only [bateman3]
  rw [x2, x3]
  have : exp (-l1 * t) / ((l2 - l1) * (l3 - l1)) * exp (l1 * t) =
      1 / ((l2 - l1) * (l3 - l1)) := by
    rw [div_mul_eq_mul_div, x1]
  linear_combination (-(N0 * l1 * l2)) * this

/-! ## Daughter-to-parent activity ratio -/

/-- The spec's exact activity ratio `A₂/A₁ = λ₂/(λ₂ − λ₁) (1 − e^{−(λ₂ − λ₁) t})`. -/
def activityRatio (l1 l2 t : ℝ) : ℝ := l2 / (l2 - l1) * (1 - exp (-(l2 - l1) * t))

/-- **Derived from the chain solution.** With parent `N₁ = N₀ e^{−λ₁ t}` and daughter the
two-member Bateman function, the activity ratio `λ₂ N₂/(λ₁ N₁)` is the spec's expression. -/
theorem activityRatio_eq {l1 l2 N0 : ℝ} (t : ℝ) (h1 : l1 ≠ 0) (h12 : l1 ≠ l2) (hN : N0 ≠ 0) :
    l2 * consB l1 l2 N0 t / (l1 * consA l1 N0 t) = activityRatio l1 l2 t := by
  have a1 : l2 - l1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  have x2 : exp (-l2 * t) = exp (-l1 * t) * exp (-(l2 - l1) * t) := by
    rw [← exp_add]; congr 1; ring
  have he : exp (-l1 * t) ≠ 0 := exp_ne_zero _
  simp only [consB, consA, activityRatio]
  rw [x2]
  field_simp

/-- **Transient equilibrium** (spec `limits[0]`): for `λ₂ > λ₁` the ratio tends to
`λ₂/(λ₂ − λ₁)`. -/
theorem activityRatio_tendsto {l1 l2 : ℝ} (h : l1 < l2) :
    Tendsto (activityRatio l1 l2) atTop (𝓝 (l2 / (l2 - l1))) := by
  have e := tendsto_exp_neg_mul (sub_pos.mpr h)
  have := ((tendsto_const_nhds (x := (1 : ℝ))).sub e).const_mul (l2 / (l2 - l1))
  rw [sub_zero, mul_one] at this
  exact this

/-- **Early growth** (spec `limits[1]`): the ratio starts at zero with slope `λ₂`, so it is
`λ₂ t` to first order. -/
theorem activityRatio_hasDerivAt_zero {l1 l2 : ℝ} (h : l1 ≠ l2) :
    activityRatio l1 l2 0 = 0 ∧ HasDerivAt (activityRatio l1 l2) l2 0 := by
  have a1 : l2 - l1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  refine ⟨by simp [activityRatio], ?_⟩
  have e := (((hasDerivAt_id' (0 : ℝ)).const_mul (-(l2 - l1))).exp.const_sub 1).const_mul
    (l2 / (l2 - l1))
  refine e.congr_deriv ?_
  simp only [mul_zero, exp_zero]
  field_simp

/-! ## Neutron activation with target burnup -/

/-- Product nuclei per initial target nucleus during irradiation,
`P(t) = σ_act φ/(λ − σ_a φ) (e^{−σ_a φ t} − e^{−λ t})`. -/
def product (sact sa phi lam t : ℝ) : ℝ :=
  sact * phi / (lam - sa * phi) * (exp (-(sa * phi) * t) - exp (-lam * t))

/-- The spec's exact activity per initial target nucleus after irradiating for `t_i` and
cooling for `t_d`. -/
def activation (sact sa phi lam ti td : ℝ) : ℝ :=
  lam * sact * phi / (lam - sa * phi) * (exp (-(sa * phi) * ti) - exp (-lam * ti)) *
    exp (-lam * td)

/-- The product inventory solves `P' = σ_act φ e^{−σ_a φ t} − λ P`: production from the
surviving target fraction `e^{−σ_a φ t}`, less decay. -/
theorem product_hasDerivAt {sa phi lam : ℝ} (sact t : ℝ) (h : lam ≠ sa * phi) :
    HasDerivAt (product sact sa phi lam)
      (sact * phi * exp (-(sa * phi) * t) - lam * product sact sa phi lam t) t := by
  have a1 : lam - sa * phi ≠ 0 := sub_ne_zero.mpr h
  have e1 := ((hasDerivAt_id' t).const_mul (-(sa * phi))).exp
  have e2 := ((hasDerivAt_id' t).const_mul (-lam)).exp
  refine ((e1.sub e2).const_mul (sact * phi / (lam - sa * phi))).congr_deriv ?_
  simp only [product]
  have key : sact * phi * exp (-(sa * phi) * t) =
      sact * phi / (lam - sa * phi) * ((lam - sa * phi) * exp (-(sa * phi) * t)) := by
    rw [div_mul_eq_mul_div, eq_div_iff a1]
    ring
  rw [key]
  ring

/-- No product at the start of irradiation. -/
theorem product_zero (sact sa phi lam : ℝ) : product sact sa phi lam 0 = 0 := by
  simp [product]

/-- The spec's expression is the activity `λ P(t_i)` at the end of irradiation, reduced by
free decay `e^{−λ t_d}` during cooling. -/
theorem activation_eq (sact sa phi lam ti td : ℝ) :
    activation sact sa phi lam ti td = lam * product sact sa phi lam ti * exp (-lam * td) := by
  simp only [activation, product]
  ring

/-- **No target burnup** (spec `limits[0]`): at `σ_a = 0` the expression is exactly the
textbook saturation formula `σ_act φ (1 − e^{−λ t_i}) e^{−λ t_d}`. -/
theorem activation_no_burnup {lam : ℝ} (sact phi ti td : ℝ) (h : lam ≠ 0) :
    activation sact 0 phi lam ti td = sact * phi * (1 - exp (-lam * ti)) * exp (-lam * td) := by
  simp only [activation, zero_mul, sub_zero, neg_zero, exp_zero]
  field_simp

/-! ## Radiocarbon age -/

/-- The spec's conventional radiocarbon age `−(T/ln 2) ln r` from the activity ratio `r`. -/
def libbyAge (T r : ℝ) : ℝ := -(T / log 2) * log r

/-- **Derived from first-order decay.** If the activity obeys `A' = −(ln 2/T) A` (half-life
`T ≠ 0`) and starts at `A(0) ≠ 0`, the time elapsed is the spec's age of the ratio
`A(t)/A(0)`. -/
theorem libby_age {T : ℝ} (hT : T ≠ 0) {A : ℝ → ℝ}
    (hA : ∀ t, HasDerivAt A (-(log 2 / T) * A t) t) (h0 : A 0 ≠ 0) (t : ℝ) :
    libbyAge T (A t / A 0) = t := by
  have h := Physics.ODE.const_coeff_unique hA 0 t
  have hl : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  rw [libbyAge, h, mul_div_cancel_left₀ _ h0, log_exp]
  field_simp
  ring

/-- **Near modern activity** (spec `limits[0]`, `limits[1]`): the age vanishes at ratio 1 and
has slope `−T/ln 2` there, so it is `(T/ln 2)(1 − r)` to first order on both sides. -/
theorem libby_hasDerivAt_one (T : ℝ) :
    libbyAge T 1 = 0 ∧ HasDerivAt (libbyAge T) (-(T / log 2)) 1 := by
  refine ⟨by simp [libbyAge], ?_⟩
  have := (hasDerivAt_log (one_ne_zero (α := ℝ))).const_mul (-(T / log 2))
  change HasDerivAt (fun r => -(T / log 2) * log r) _ 1
  exact this.congr_deriv (by simp)

end Stoodfast.Fields.Nuclear.DecayChains

end

#print axioms Stoodfast.Fields.Nuclear.DecayChains.bateman3_unique
#print axioms Stoodfast.Fields.Nuclear.DecayChains.bateman3_long_time
#print axioms Stoodfast.Fields.Nuclear.DecayChains.activityRatio_eq
#print axioms Stoodfast.Fields.Nuclear.DecayChains.activityRatio_tendsto
#print axioms Stoodfast.Fields.Nuclear.DecayChains.product_hasDerivAt
#print axioms Stoodfast.Fields.Nuclear.DecayChains.activation_no_burnup
#print axioms Stoodfast.Fields.Nuclear.DecayChains.libby_age
