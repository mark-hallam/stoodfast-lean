/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Kinetics.MassAction

/-!
# Physics layer · kinetics · consecutive first-order reactions `A → B → C`

Two elementary first-order steps in series, `A → B` (rate constant `k₁`) and `B → C`
(rate constant `k₂`), starting from pure `A`. By the law of mass action
(`massActionRate`, `MassAction.lean`)

  `dA/dt = −k₁ A`,  `dB/dt = k₁ A − k₂ B`,  `dC/dt = k₂ B`,  `A(0) = A₀`, `B(0) = C(0) = 0`.

For `k₁ ≠ k₂` the intermediate is the two-member Bateman function

  `B(t) = A₀ k₁/(k₂ − k₁) · (exp(−k₁ t) − exp(−k₂ t))`.

The same equations describe first-order drug absorption followed by first-order elimination
(`Stoodfast/Medicine/OralAbsorption.lean` reuses this file).

Sources:
* H. Bateman, *Proc. Cambridge Philos. Soc.* 15, 423 (1910) — general solution of a chain of
  first-order steps.
* P. Atkins, J. de Paula and J. Keeler, *Atkins' Physical Chemistry*, 11th ed. (OUP, 2018),
  Topic 17E (consecutive elementary reactions; peak time `ln(k₂/k₁)/(k₂ − k₁)`; the
  steady-state approximation) (topic letter to check).

## Main results

* `consecutive_total`: `A + B + C = A₀` (derived from the rate equations).
* `consecutive_solves`, `consecutive_unique`: the explicit triple solves the system and is
  its only solution (uniqueness reuses `firstOrder_unique` twice).
* `consB_deriv_eq_zero_iff`, `consB_le_peak`, `consB_peak_value`: the intermediate peaks at
  `t_max = ln(k₂/k₁)/(k₂ − k₁)`, that is its global maximum on `[0, ∞)`, and the peak height
  is `A₀ (k₁/k₂)^{k₂/(k₂ − k₁)}`.
* `consB_tendsto_steady_state`: for fixed `t > 0`, `B / (A₀ (k₁/k₂) e^{−k₁ t}) → 1` as
  `k₂ → ∞` (the steady-state approximation is the large-`k₂` limit).
* `consB_tendsto_short_time`: `B / (A₀ k₁ t) → 1` as `t → 0⁺`.
* `consB_tendsto_equal_rates`: `B → A₀ k₁ t e^{−k₁ t}` as `k₂ → k₁`.
* `consB_integral`: `∫₀^∞ B dt = A₀ / k₂`.

## Assumptions

Both steps are elementary and obey mass action (ideal, dilute, well mixed, isothermal);
`k₁ ≠ k₂` for the explicit formula.

## Not proved

That a real reaction is elementary; the equal-rate case is treated only as a limit of the
formula, not solved separately.
-/

noncomputable section

namespace Stoodfast.Physics.Kinetics

open Real Filter Topology Set MeasureTheory

/-- The consecutive first-order system `A → B → C` starting from pure `A`
(mass-action rates; Atkins, Topic 17E). -/
def Consecutive (k₁ k₂ A₀ : ℝ) (A B C : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt A (-(massActionRate k₁ [A t])) t) ∧
  (∀ t, HasDerivAt B (massActionRate k₁ [A t] - massActionRate k₂ [B t]) t) ∧
  (∀ t, HasDerivAt C (massActionRate k₂ [B t]) t) ∧
  A 0 = A₀ ∧ B 0 = 0 ∧ C 0 = 0

/-- The reactant, `A(t) = A₀ e^{−k₁ t}`. -/
def consA (k₁ A₀ t : ℝ) : ℝ := A₀ * exp (-k₁ * t)

/-- The intermediate (two-member Bateman function),
`B(t) = A₀ k₁/(k₂ − k₁) (e^{−k₁ t} − e^{−k₂ t})`. -/
def consB (k₁ k₂ A₀ t : ℝ) : ℝ := A₀ * k₁ / (k₂ - k₁) * (exp (-k₁ * t) - exp (-k₂ * t))

/-- The final product, `C = A₀ − A − B`. -/
def consC (k₁ k₂ A₀ t : ℝ) : ℝ := A₀ - consA k₁ A₀ t - consB k₁ k₂ A₀ t

/-- Peak time of the intermediate, `t_max = ln(k₂/k₁)/(k₂ − k₁)`. -/
def consTmax (k₁ k₂ : ℝ) : ℝ := log (k₂ / k₁) / (k₂ - k₁)

/-- The reactant `A(t) = A₀ e^{−k₁ t}` has derivative `−k₁ A(t)`. -/
theorem consA_hasDerivAt (k₁ A₀ t : ℝ) :
    HasDerivAt (consA k₁ A₀) (-(k₁ * consA k₁ A₀ t)) t := by
  have h : HasDerivAt (fun s => A₀ * exp (-k₁ * s)) (A₀ * (exp (-k₁ * t) * (-k₁ * 1))) t :=
    ((hasDerivAt_id' t).const_mul (-k₁)).exp.const_mul A₀
  exact h.congr_deriv (by simp only [consA]; ring)

/-- The derivative of the Bateman function,
`A₀ k₁/(k₂ − k₁) (−k₁ e^{−k₁ t} + k₂ e^{−k₂ t})`. -/
theorem consB_hasDerivAt (k₁ k₂ A₀ t : ℝ) :
    HasDerivAt (consB k₁ k₂ A₀)
      (A₀ * k₁ / (k₂ - k₁) * (-k₁ * exp (-k₁ * t) + k₂ * exp (-k₂ * t))) t := by
  have h1 := ((hasDerivAt_id' t).const_mul (-k₁)).exp
  have h2 := ((hasDerivAt_id' t).const_mul (-k₂)).exp
  have h : HasDerivAt (fun s => A₀ * k₁ / (k₂ - k₁) * (exp (-k₁ * s) - exp (-k₂ * s)))
      (A₀ * k₁ / (k₂ - k₁) * (exp (-k₁ * t) * (-k₁ * 1) - exp (-k₂ * t) * (-k₂ * 1))) t :=
    (h1.sub h2).const_mul (A₀ * k₁ / (k₂ - k₁))
  exact h.congr_deriv (by ring)

/-- The Bateman function satisfies `B' = k₁ A − k₂ B` (for `k₁ ≠ k₂`). -/
theorem consB_hasDerivAt' {k₁ k₂ : ℝ} (A₀ t : ℝ) (hk : k₁ ≠ k₂) :
    HasDerivAt (consB k₁ k₂ A₀) (k₁ * consA k₁ A₀ t - k₂ * consB k₁ k₂ A₀ t) t := by
  convert consB_hasDerivAt k₁ k₂ A₀ t using 1
  have : k₂ - k₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
  simp only [consA, consB]
  field_simp
  ring

/-- **Conservation of matter**, derived from the three rate equations: `A + B + C = A₀`. -/
theorem consecutive_total {k₁ k₂ A₀ : ℝ} {A B C : ℝ → ℝ} (h : Consecutive k₁ k₂ A₀ A B C)
    (t : ℝ) : A t + B t + C t = A₀ := by
  obtain ⟨hA, hB, hC, hA0, hB0, hC0⟩ := h
  have hd : ∀ s, HasDerivAt (fun s => A s + B s + C s) 0 s := by
    intro s
    convert ((hA s).add (hB s)).add (hC s) using 1
    simp only [massActionRate_one]; ring
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simpa [hA0, hB0, hC0] using this

/-- **Existence.** The explicit triple solves the consecutive system (for `k₁ ≠ k₂`). -/
theorem consecutive_solves {k₁ k₂ : ℝ} (A₀ : ℝ) (hk : k₁ ≠ k₂) :
    Consecutive k₁ k₂ A₀ (consA k₁ A₀) (consB k₁ k₂ A₀) (consC k₁ k₂ A₀) := by
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, by simp [consA], by simp [consB],
    by simp [consC, consA, consB]⟩
  · exact (consA_hasDerivAt k₁ A₀ t).congr_deriv (by simp)
  · exact (consB_hasDerivAt' A₀ t hk).congr_deriv (by simp)
  · have h := ((consA_hasDerivAt k₁ A₀ t).const_sub A₀).sub (consB_hasDerivAt' A₀ t hk)
    rw [massActionRate_one]
    exact h.congr_deriv (by ring)

/-- **Uniqueness.** Every solution of the consecutive system is the explicit one
(for `k₁ ≠ k₂`). The reactant is `firstOrder_unique`; the deviation of `B` from the Bateman
function decays with rate constant `k₂` from zero, so (again by `firstOrder_unique`) it is
zero. -/
theorem consecutive_unique {k₁ k₂ A₀ : ℝ} {A B C : ℝ → ℝ} (hk : k₁ ≠ k₂)
    (h : Consecutive k₁ k₂ A₀ A B C) (t : ℝ) :
    A t = consA k₁ A₀ t ∧ B t = consB k₁ k₂ A₀ t ∧ C t = consC k₁ k₂ A₀ t := by
  have htot := consecutive_total h
  obtain ⟨hA, hB, -, hA0, hB0, -⟩ := h
  have hAeq : ∀ s, A s = consA k₁ A₀ s := fun s => firstOrder_unique k₁ A₀ A ⟨hA, hA0⟩ s
  have hdec : FirstOrderDecay k₂ 0 (fun s => B s - consB k₁ k₂ A₀ s) := by
    refine ⟨fun s => ?_, by simp [hB0, consB]⟩
    convert (hB s).sub (consB_hasDerivAt' A₀ s hk) using 1
    simp only [massActionRate_one, hAeq s]; ring
  have hBt : B t = consB k₁ k₂ A₀ t := by
    have := firstOrder_unique _ _ _ hdec t
    simp at this; linarith
  refine ⟨hAeq t, hBt, ?_⟩
  have := htot t
  simp only [consC]; rw [← hAeq t, ← hBt]; linarith

/-! ## The peak of the intermediate -/

/-- At the peak time, `exp((k₂ − k₁) t_max) = k₂/k₁` (for `k₁, k₂ > 0`, `k₁ ≠ k₂`). -/
theorem consTmax_exp {k₁ k₂ : ℝ} (h₁ : 0 < k₁) (h₂ : 0 < k₂) (hk : k₁ ≠ k₂) :
    exp ((k₂ - k₁) * consTmax k₁ k₂) = k₂ / k₁ := by
  have : k₂ - k₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
  rw [consTmax, mul_div_cancel₀ _ this, exp_log (div_pos h₂ h₁)]

/-- The slope of `B` has the sign of `k₂ e^{−(k₂−k₁) t} − k₁`, times `A₀ k₁/(k₂ − k₁)`. -/
theorem consB_deriv_factor (k₁ k₂ A₀ t : ℝ) :
    A₀ * k₁ / (k₂ - k₁) * (-k₁ * exp (-k₁ * t) + k₂ * exp (-k₂ * t)) =
      A₀ * k₁ / (k₂ - k₁) * exp (-k₁ * t) * (k₂ * exp (-((k₂ - k₁) * t)) - k₁) := by
  have : exp (-k₂ * t) = exp (-k₁ * t) * exp (-((k₂ - k₁) * t)) := by
    rw [← exp_add]; ring_nf
  rw [this]; ring

/-- **Peak time.** For positive, unequal rate constants and `A₀ ≠ 0`, the intermediate is
stationary exactly at `t_max = ln(k₂/k₁)/(k₂ − k₁)`. -/
theorem consB_deriv_eq_zero_iff {k₁ k₂ A₀ : ℝ} (h₁ : 0 < k₁) (h₂ : 0 < k₂) (hk : k₁ ≠ k₂)
    (hA : A₀ ≠ 0) (t : ℝ) :
    deriv (consB k₁ k₂ A₀) t = 0 ↔ t = consTmax k₁ k₂ := by
  have hd : k₂ - k₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
  rw [(consB_hasDerivAt k₁ k₂ A₀ t).deriv, consB_deriv_factor]
  have hc : A₀ * k₁ / (k₂ - k₁) * exp (-k₁ * t) ≠ 0 := by
    have := h₁.ne'; have := exp_pos (-k₁ * t); positivity
  rw [mul_eq_zero, or_iff_right hc, sub_eq_zero]
  constructor
  · intro h
    have h' : exp ((k₂ - k₁) * t) = k₂ / k₁ := by
      have h3 : exp ((k₂ - k₁) * t) * exp (-((k₂ - k₁) * t)) = 1 := by
        rw [← exp_add]; simp
      rw [eq_div_iff h₁.ne']
      linear_combination k₂ * h3 - exp ((k₂ - k₁) * t) * h
    rw [consTmax, ← h', log_exp]; field_simp
  · intro ht
    have h' := consTmax_exp h₁ h₂ hk
    rw [← ht] at h'
    rw [exp_neg, h']; field_simp

/-- `B` is non-decreasing before the peak and non-increasing after it (for `A₀ ≥ 0`). -/
theorem consB_deriv_sign {k₁ k₂ A₀ : ℝ} (h₁ : 0 < k₁) (h₂ : 0 < k₂) (hk : k₁ ≠ k₂)
    (hA : 0 ≤ A₀) (t : ℝ) :
    (t ≤ consTmax k₁ k₂ → 0 ≤ deriv (consB k₁ k₂ A₀) t) ∧
    (consTmax k₁ k₂ ≤ t → deriv (consB k₁ k₂ A₀) t ≤ 0) := by
  rw [(consB_hasDerivAt k₁ k₂ A₀ t).deriv, consB_deriv_factor]
  have hT := consTmax_exp h₁ h₂ hk
  have he := exp_pos (-k₁ * t)
  -- `k₂ e^{−(k₂−k₁)t} − k₁ = k₁ (e^{(k₂−k₁)(t_max − t)} − 1)`
  have key : k₂ * exp (-((k₂ - k₁) * t)) - k₁ =
      k₁ * (exp ((k₂ - k₁) * (consTmax k₁ k₂ - t)) - 1) := by
    rw [show (k₂ - k₁) * (consTmax k₁ k₂ - t) = (k₂ - k₁) * consTmax k₁ k₂ + -((k₂ - k₁) * t)
      by ring, exp_add, hT]
    field_simp
  rw [key]
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · -- k₁ < k₂: prefactor ≥ 0, factor has the sign of t_max − t
    have hp : 0 ≤ A₀ * k₁ / (k₂ - k₁) * exp (-k₁ * t) := by
      have : 0 < k₂ - k₁ := by linarith
      positivity
    constructor
    · intro ht
      apply mul_nonneg hp (mul_nonneg h₁.le _)
      rw [sub_nonneg]; apply one_le_exp; nlinarith
    · intro ht
      apply mul_nonpos_of_nonneg_of_nonpos hp (mul_nonpos_of_nonneg_of_nonpos h₁.le _)
      rw [sub_nonpos]; apply exp_le_one_iff.mpr; nlinarith
  · -- k₂ < k₁: prefactor ≤ 0, factor has the opposite sign of t_max − t
    have hp : A₀ * k₁ / (k₂ - k₁) * exp (-k₁ * t) ≤ 0 := by
      have : k₂ - k₁ < 0 := by linarith
      apply mul_nonpos_of_nonpos_of_nonneg _ he.le
      apply div_nonpos_of_nonneg_of_nonpos (by positivity) this.le
    constructor
    · intro ht
      apply mul_nonneg_of_nonpos_of_nonpos hp (mul_nonpos_of_nonneg_of_nonpos h₁.le _)
      rw [sub_nonpos]; apply exp_le_one_iff.mpr; nlinarith
    · intro ht
      apply mul_nonpos_of_nonpos_of_nonneg hp (mul_nonneg h₁.le _)
      rw [sub_nonneg]; apply one_le_exp; nlinarith

/-- **The peak is the global maximum** of the intermediate over all time (for `A₀ ≥ 0`). -/
theorem consB_le_peak {k₁ k₂ A₀ : ℝ} (h₁ : 0 < k₁) (h₂ : 0 < k₂) (hk : k₁ ≠ k₂)
    (hA : 0 ≤ A₀) (t : ℝ) : consB k₁ k₂ A₀ t ≤ consB k₁ k₂ A₀ (consTmax k₁ k₂) := by
  have hdiff : Differentiable ℝ (consB k₁ k₂ A₀) := fun s =>
    (consB_hasDerivAt k₁ k₂ A₀ s).differentiableAt
  rcases le_total t (consTmax k₁ k₂) with ht | ht
  · have hmono : MonotoneOn (consB k₁ k₂ A₀) (Iic (consTmax k₁ k₂)) :=
      monotoneOn_of_deriv_nonneg (convex_Iic _) hdiff.continuous.continuousOn
        hdiff.differentiableOn (fun s hs => (consB_deriv_sign h₁ h₂ hk hA s).1
          (le_of_lt (by simpa using hs)))
    exact hmono (mem_Iic.mpr ht) (mem_Iic.mpr le_rfl) ht
  · have hanti : AntitoneOn (consB k₁ k₂ A₀) (Ici (consTmax k₁ k₂)) :=
      antitoneOn_of_deriv_nonpos (convex_Ici _) hdiff.continuous.continuousOn
        hdiff.differentiableOn (fun s hs => (consB_deriv_sign h₁ h₂ hk hA s).2
          (le_of_lt (by simpa using hs)))
    exact hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht

/-- **Peak height**: `B(t_max) = A₀ (k₁/k₂)^{k₂/(k₂ − k₁)}`. -/
theorem consB_peak_value {k₁ k₂ : ℝ} (A₀ : ℝ) (h₁ : 0 < k₁) (h₂ : 0 < k₂) (hk : k₁ ≠ k₂) :
    consB k₁ k₂ A₀ (consTmax k₁ k₂) = A₀ * (k₁ / k₂) ^ (k₂ / (k₂ - k₁)) := by
  have hd : k₂ - k₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
  have hr : 0 < k₁ / k₂ := div_pos h₁ h₂
  -- `e^{−k t_max} = (k₁/k₂)^{k/(k₂−k₁)}`
  have hexp : ∀ k : ℝ, exp (-k * consTmax k₁ k₂) = (k₁ / k₂) ^ (k / (k₂ - k₁)) := by
    intro k
    rw [rpow_def_of_pos hr, consTmax, log_div h₁.ne' h₂.ne', log_div h₂.ne' h₁.ne']
    congr 1; field_simp; ring
  rw [consB, hexp, hexp]
  have h1 : (k₁ / k₂) ^ (k₁ / (k₂ - k₁)) = (k₁ / k₂) ^ (k₂ / (k₂ - k₁)) * (k₂ / k₁) := by
    rw [show k₁ / (k₂ - k₁) = k₂ / (k₂ - k₁) + (-1 : ℝ) by field_simp; ring,
      rpow_add hr, rpow_neg_one, inv_div]
  rw [h1]
  field_simp

/-! ## Limits -/

/-- **Steady-state limit.** For fixed `t > 0`, `B / (A₀ (k₁/k₂) e^{−k₁ t}) → 1` as `k₂ → ∞`:
the steady-state approximation `B ≈ A₀ (k₁/k₂) e^{−k₁ t}` is the fast-second-step limit. -/
theorem consB_tendsto_steady_state {k₁ A₀ t : ℝ} (h₁ : 0 < k₁) (hA : A₀ ≠ 0) (ht : 0 < t) :
    Tendsto (fun k₂ => consB k₁ k₂ A₀ t / (A₀ * k₁ / k₂ * exp (-k₁ * t))) atTop (𝓝 1) := by
  -- for `k₂ > k₁` the ratio is `k₂/(k₂ − k₁) · (1 − e^{−(k₂ − k₁) t})`
  have hev : ∀ᶠ k₂ in atTop, (k₂ / (k₂ - k₁)) * (1 - exp (-((k₂ - k₁) * t))) =
      consB k₁ k₂ A₀ t / (A₀ * k₁ / k₂ * exp (-k₁ * t)) := by
    filter_upwards [eventually_gt_atTop k₁] with k₂ hk₂
    have h2 : (0 : ℝ) < k₂ := by linarith
    have hd : k₂ - k₁ ≠ 0 := by linarith
    have hsplit : exp (-k₂ * t) = exp (-k₁ * t) * exp (-((k₂ - k₁) * t)) := by
      rw [← exp_add]; ring_nf
    rw [consB, hsplit]
    have := exp_pos (-k₁ * t)
    field_simp
  refine Tendsto.congr' hev ?_
  have hsub : Tendsto (fun k₂ : ℝ => k₂ - k₁) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hfrac : Tendsto (fun k₂ : ℝ => k₂ / (k₂ - k₁)) atTop (𝓝 1) := by
    have h : Tendsto (fun k₂ : ℝ => 1 + k₁ / (k₂ - k₁)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsub)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop k₁] with k₂ hk₂
    have hd : k₂ - k₁ ≠ 0 := by linarith
    field_simp; ring
  have hexp : Tendsto (fun k₂ : ℝ => exp (-((k₂ - k₁) * t))) atTop (𝓝 0) := by
    apply tendsto_exp_atBot.comp
    apply tendsto_neg_atTop_atBot.comp
    exact hsub.atTop_mul_const ht
  have := hfrac.mul ((tendsto_const_nhds (x := (1:ℝ))).sub hexp)
  simpa using this

/-- **Short-time limit.** `B / (A₀ k₁ t) → 1` as `t → 0⁺`: the intermediate first builds up
linearly. -/
theorem consB_tendsto_short_time {k₁ k₂ A₀ : ℝ} (h₁ : k₁ ≠ 0) (hk : k₁ ≠ k₂) (hA : A₀ ≠ 0) :
    Tendsto (fun t => consB k₁ k₂ A₀ t / (A₀ * k₁ * t)) (𝓝[>] 0) (𝓝 1) := by
  have hd : k₂ - k₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
  have hD := consB_hasDerivAt k₁ k₂ A₀ 0
  have hs := hD.tendsto_slope_zero_right
  simp only [zero_add, consB, mul_zero, exp_zero, sub_self, mul_zero, smul_eq_mul,
    sub_zero] at hs
  have hval : A₀ * k₁ / (k₂ - k₁) * (-k₁ * 1 + k₂ * 1) = A₀ * k₁ := by field_simp; ring
  rw [hval] at hs
  have h2 := hs.div_const (A₀ * k₁)
  rw [div_self (mul_ne_zero hA h₁)] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [consB]
  have : t ≠ 0 := ne_of_gt ht
  field_simp

/-- **Equal-rate limit.** As `k₂ → k₁`, `B(t) → A₀ k₁ t e^{−k₁ t}`. -/
theorem consB_tendsto_equal_rates (k₁ A₀ t : ℝ) :
    Tendsto (fun k₂ => consB k₁ k₂ A₀ t) (𝓝[≠] k₁) (𝓝 (A₀ * k₁ * t * exp (-k₁ * t))) := by
  -- the slope of `k ↦ −e^{−k t}` at `k₁` is `t e^{−k₁ t}`
  have hf : HasDerivAt (fun k => -exp (-k * t)) (t * exp (-k₁ * t)) k₁ := by
    have h : HasDerivAt (fun k => -t * k) (-t * 1) k₁ := (hasDerivAt_id' k₁).const_mul (-t)
    have e : (fun k => -exp (-k * t)) = fun k => -exp (-t * k) := by funext k; ring_nf
    rw [e]
    exact h.exp.neg.congr_deriv (by rw [show -k₁ * t = -t * k₁ by ring]; ring)
  have hs := (hasDerivAt_iff_tendsto_slope.mp hf).const_mul (A₀ * k₁)
  convert hs using 1
  · funext k₂
    simp only [consB, slope_def_field]
    ring
  · ring_nf

/-- **Area under the intermediate's curve**: `∫₀^∞ B dt = A₀ / k₂`. -/
theorem consB_integral {k₁ k₂ : ℝ} (A₀ : ℝ) (h₁ : 0 < k₁) (h₂ : 0 < k₂) (hk : k₁ ≠ k₂) :
    ∫ t in Ioi (0:ℝ), consB k₁ k₂ A₀ t = A₀ / k₂ := by
  have hd : k₂ - k₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
  have i1 : IntegrableOn (fun t => exp (-k₁ * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have i2 : IntegrableOn (fun t => exp (-k₂ * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  simp only [consB]
  rw [integral_const_mul, integral_sub i1 i2, integral_exp_mul_Ioi (by linarith) 0,
    integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, exp_zero]
  field_simp

/-! ## Units -/

open Dim

/-- The Bateman prefactor `A₀ k₁/(k₂ − k₁)` is a concentration. -/
theorem dim_consB_prefactor : concentration * T⁻¹ / T⁻¹ = concentration := by dim_eq

/-- The peak time `ln(k₂/k₁)/(k₂ − k₁)` is a time. -/
theorem dim_consTmax : (1 : Dim) / T⁻¹ = T := by dim_eq

end Stoodfast.Physics.Kinetics

end

#print axioms Stoodfast.Physics.Kinetics.consecutive_solves
#print axioms Stoodfast.Physics.Kinetics.consecutive_unique
#print axioms Stoodfast.Physics.Kinetics.consB_le_peak
#print axioms Stoodfast.Physics.Kinetics.consB_peak_value
#print axioms Stoodfast.Physics.Kinetics.consB_tendsto_steady_state
#print axioms Stoodfast.Physics.Kinetics.consB_tendsto_short_time
#print axioms Stoodfast.Physics.Kinetics.consB_tendsto_equal_rates
#print axioms Stoodfast.Physics.Kinetics.consB_integral
