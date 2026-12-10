/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Mechanics.Newton

/-!
# Mechanics specs solved as model equations: a body falling with quadratic drag, and the
# capstan (belt-friction) equation

## Main results

Spec `falling-body-quadratic-drag` (solves-model, unique): with terminal speed `v_t`, the motion
`x = v_t**2/g*log(cosh(g*t/v_t))`, `v = v_t tanh(g t/v_t)`:
* `falling_solves`: obeys Newton's second law `ẍ = g (1 − ẋ²/v_t²)` from rest at the origin.
* `falling_unique`: every solution from rest at the origin equals it on any time interval
  `[0, T]` (by Grönwall's inequality, `linear_unique`).
* `falling_early`: `x/(g t²/2) → 1` as `t → 0⁺` (free fall).
* `falling_late`: `x − (v_t t − (v_t²/g) log 2) → 0` as `t → ∞` (terminal speed).

Spec `capstan-belt-friction` (solves-model, unique):
* `capstan`: the tension along the wrap with `dT/dθ = μ T` (Euler–Eytelwein) is
  `T(θ) = T(0) exp(μ θ)` and nothing else, so `T2/T1 = exp(mu*theta)`.
* `capstan_small`: `exp(x) = 1 + x + o(x)` (small `μ θ`).
* `capstan_frictionless`: `exp(μ θ) → 1` as `μ → 0`.

## Assumptions

The drag law `F = −m g v²/v_t²` (quadratic drag, constant `g`), and the belt
element balance `dT = μ T dθ` at impending slip.

## Not proved

That real bodies or belts obey these laws.
-/

noncomputable section

namespace Stoodfast.Fields.Mechanics

open Real Set Filter Topology Stoodfast.Physics.Mechanics

/-- A linear uniqueness lemma: on `[0, T]`, if `f(0) = 0` and `f' = h f` with `|h| ≤ K`, then
`f = 0` (Grönwall's inequality, as in Mathlib's
`eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right`). -/
theorem linear_unique {f f' h : ℝ → ℝ} {K T : ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t) (hlin : ∀ t ∈ Icc 0 T, f' t = h t * f t)
    (hK : ∀ t ∈ Icc 0 T, |h t| ≤ K) (h0 : f 0 = 0) : ∀ t ∈ Icc 0 T, f t = 0 := by
  apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f' := f') (K := K)
  · exact fun t ht => (hf t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  · exact h0
  · intro t ht
    have ht' := Ico_subset_Icc_self ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hlin t ht', abs_mul]
    exact mul_le_mul_of_nonneg_right (hK t ht') (abs_nonneg _)

/-! ## `falling-body-quadratic-drag` -/

/-- Quadratic drag with gravity, per unit mass times mass: `F = m g (1 − v²/v_t²)`
(Newton, *Principia*, Book II, Section 2 (resistance as the square of the speed);
the terminal speed `v_t` is where drag balances weight). -/
def quadDragForce (m g v_t : ℝ) : ℝ → ℝ → ℝ → ℝ := fun _ _ v => m * g * (1 - v ^ 2 / v_t ^ 2)

/-- The spec's distance fallen, `v_t**2/g*log(cosh(g*t/v_t))`. -/
def fallDistance (g v_t t : ℝ) : ℝ := v_t ^ 2 / g * log (cosh (g * t / v_t))

/-- The speed, `v_t tanh(g t/v_t)`. -/
def fallSpeed (g v_t t : ℝ) : ℝ := v_t * tanh (g * t / v_t)

/-- The derivative of `tanh` at `x` is `1/cosh² x`. -/
theorem hasDerivAt_tanh' (x : ℝ) : HasDerivAt tanh (1 / cosh x ^ 2) x := by
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  have e : (sinh / cosh) = tanh := by funext y; simp [tanh_eq_sinh_div_cosh]
  rw [e] at h
  refine h.congr_deriv ?_
  rw [← cosh_sq_sub_sinh_sq x]; ring

/-- **Spec `falling-body-quadratic-drag`, solves the model.** For `m, g, v_t > 0`, the
motion `x = (v_t²/g) log cosh(g t/v_t)`, `v = v_t tanh(g t/v_t)` obeys Newton's second law
with weight minus quadratic drag at every time, and starts from rest at the origin. -/
theorem falling_solves {m g v_t : ℝ} (hg : 0 < g) (hv : 0 < v_t) :
    NewtonSecondLaw m (quadDragForce m g v_t) (fallDistance g v_t) (fallSpeed g v_t)
      (fun t => g * (1 - fallSpeed g v_t t ^ 2 / v_t ^ 2)) univ ∧
    fallDistance g v_t 0 = 0 ∧ fallSpeed g v_t 0 = 0 := by
  have hg' := hg.ne'
  have hv' := hv.ne'
  refine ⟨fun t _ => ⟨?_, ?_, ?_⟩, by simp [fallDistance], by simp [fallSpeed]⟩
  · have hu : HasDerivAt (fun s => g * s / v_t) (g / v_t) t := by
      simpa using ((hasDerivAt_id t).const_mul g).div_const v_t
    have h := (((hasDerivAt_cosh _).comp t hu).log (cosh_pos _).ne').const_mul (v_t ^ 2 / g)
    refine h.congr_deriv ?_
    simp only [Function.comp, fallSpeed, tanh_eq_sinh_div_cosh]
    have := (cosh_pos (g * t / v_t)).ne'
    field_simp
  · have hu : HasDerivAt (fun s => g * s / v_t) (g / v_t) t := by
      simpa using ((hasDerivAt_id t).const_mul g).div_const v_t
    have h := ((hasDerivAt_tanh' (g * t / v_t)).comp t hu).const_mul v_t
    refine h.congr_deriv ?_
    have hc := (cosh_pos (g * t / v_t)).ne'
    have hcs := cosh_sq_sub_sinh_sq (g * t / v_t)
    simp only [fallSpeed, tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination -hcs
  · simp only [quadDragForce]; ring

/-- **Spec `falling-body-quadratic-drag`, uniqueness.** Any motion `(x, w)` from rest at the
origin that obeys `x' = w`, `w' = g (1 − w²/v_t²)` on `[0, T]` is the spec's motion there. -/
theorem falling_unique {g v_t T : ℝ} (hg : 0 < g) (hv : 0 < v_t) {x w a : ℝ → ℝ}
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (w t) t) (hw : ∀ t ∈ Icc 0 T, HasDerivAt w (a t) t)
    (hlaw : ∀ t ∈ Icc 0 T, a t = g * (1 - w t ^ 2 / v_t ^ 2)) (hx0 : x 0 = 0) (hw0 : w 0 = 0) :
    ∀ t ∈ Icc 0 T, x t = fallDistance g v_t t ∧ w t = fallSpeed g v_t t := by
  obtain ⟨hsol, hd0, hs0⟩ := falling_solves (m := 1) hg hv
  have hv2 : v_t ^ 2 ≠ 0 := by positivity
  have hcont : ContinuousOn (fun t => w t + fallSpeed g v_t t) (Icc 0 T) :=
    fun t ht => ((hw t ht).continuousAt.add
      (hsol t (mem_univ t)).2.1.continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  -- the speeds agree
  have hspeed := linear_unique (f := fun t => w t - fallSpeed g v_t t)
    (f' := fun t => a t - g * (1 - fallSpeed g v_t t ^ 2 / v_t ^ 2))
    (h := fun t => -(g / v_t ^ 2) * (w t + fallSpeed g v_t t)) (K := g / v_t ^ 2 * C) (T := T)
    (fun t ht => (hw t ht).sub (hsol t (mem_univ t)).2.1)
    (fun t ht => by rw [hlaw t ht]; field_simp; ring)
    (fun t ht => by
      rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hC t ht) (by positivity))
    (by simp [hw0, hs0])
  -- then the positions agree
  have hpos := linear_unique (f := fun t => x t - fallDistance g v_t t)
    (f' := fun t => w t - fallSpeed g v_t t) (h := fun _ => 0) (K := 0) (T := T)
    (fun t ht => (hx t ht).sub (hsol t (mem_univ t)).1)
    (fun t ht => by simpa using sub_eq_zero.1 (hspeed t ht) |> fun h => by rw [h]; ring)
    (fun t _ => by simp) (by simp [hx0, hd0])
  intro t ht
  exact ⟨sub_eq_zero.1 (hpos t ht), sub_eq_zero.1 (hspeed t ht)⟩

/-- `tanh u / u → 1` as `u → 0`. -/
theorem tanh_div_self : Tendsto (fun u => tanh u / u) (𝓝[≠] 0) (𝓝 1) := by
  have hs := hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_tanh' 0)
  simp only [zero_add, tanh_zero, sub_zero, smul_eq_mul, cosh_zero, one_pow, div_one] at hs
  apply hs.congr'
  filter_upwards with u
  rw [div_eq_inv_mul]

/-- `log cosh u / (u²/2) → 1` as `u → 0⁺`. -/
theorem log_cosh_div : Tendsto (fun u => log (cosh u) / (u ^ 2 / 2)) (𝓝[>] 0) (𝓝 1) := by
  have hf : ∀ u, HasDerivAt (fun u => log (cosh u)) (tanh u) u := by
    intro u
    have := (hasDerivAt_cosh u).log (cosh_pos u).ne'
    rw [tanh_eq_sinh_div_cosh]; exact this
  have hg : ∀ u : ℝ, HasDerivAt (fun u : ℝ => u ^ 2 / 2) u u := by
    intro u
    have := (hasDerivAt_pow 2 u).div_const 2
    convert this using 1; ring
  apply HasDerivAt.lhopital_zero_nhdsGT (f' := tanh) (g' := id)
    (Eventually.of_forall hf) (Eventually.of_forall hg)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact ne_of_gt hu
  · have : Tendsto (fun u => log (cosh u)) (𝓝 0) (𝓝 (log (cosh 0))) :=
      ((hf 0).continuousAt).tendsto
    simpa using this.mono_left nhdsWithin_le_nhds
  · have : Tendsto (fun u : ℝ => u ^ 2 / 2) (𝓝 0) (𝓝 ((0:ℝ) ^ 2 / 2)) :=
      ((hg 0).continuousAt).tendsto
    simpa using this.mono_left nhdsWithin_le_nhds
  · exact tanh_div_self.mono_left (nhdsWithin_mono _ (fun u (hu : 0 < u) => ne_of_gt hu))

/-- **Spec `falling-body-quadratic-drag`, limit "early time (free fall)".**
`x(t)/(g t²/2) → 1` as `t → 0⁺`. -/
theorem falling_early {g v_t : ℝ} (hg : 0 < g) (hv : 0 < v_t) :
    Tendsto (fun t => fallDistance g v_t t / (g * t ^ 2 / 2)) (𝓝[>] 0) (𝓝 1) := by
  have hu : Tendsto (fun t => g * t / v_t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t => g * t / v_t) (𝓝 0) (𝓝 (g * 0 / v_t)) :=
        ((continuous_const.mul continuous_id).div_const v_t).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_pos (mul_pos hg ht) hv
  apply (log_cosh_div.comp hu).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (t:ℝ) ≠ 0 := ne_of_gt ht
  simp only [Function.comp, fallDistance]
  field_simp

/-- **Spec `falling-body-quadratic-drag`, limit "late time".**
`x(t) − (v_t t − (v_t²/g) log 2) → 0` as `t → ∞`. -/
theorem falling_late {g v_t : ℝ} (hg : 0 < g) (hv : 0 < v_t) :
    Tendsto (fun t => fallDistance g v_t t - (v_t * t - v_t ^ 2 / g * log 2)) atTop (𝓝 0) := by
  -- log cosh u − u + log 2 = log (1 + exp (−2u))
  have key : ∀ u, log (cosh u) - u + log 2 = log (1 + exp (-2 * u)) := by
    intro u
    have h2c : 2 * cosh u = exp u * (1 + exp (-2 * u)) := by
      rw [cosh_eq, show -2 * u = -u + -u by ring, exp_add, exp_neg]
      field_simp
    have := congrArg log h2c
    rw [log_mul two_ne_zero (cosh_pos u).ne', log_mul (exp_pos u).ne' (by positivity),
      log_exp] at this
    linarith
  have hu : Tendsto (fun t => g * t / v_t) atTop atTop :=
    (tendsto_id.const_mul_atTop hg).atTop_div_const hv
  have he : Tendsto (fun u : ℝ => log (1 + exp (-2 * u))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => exp (-2 * u)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2:ℝ) < 0))
    have := (continuousAt_log (by norm_num : (1:ℝ) + 0 ≠ 0)).tendsto.comp (h1.const_add 1)
    simp only [add_zero, log_one] at this
    exact this
  have := (he.comp hu).const_mul (v_t ^ 2 / g)
  rw [mul_zero] at this
  apply this.congr
  intro t
  simp only [Function.comp, fallDistance]
  rw [← key]
  field_simp
  ring

/-! ## `capstan-belt-friction` -/

/-- **Spec `capstan-belt-friction`, solves the model, uniquely.** If the tension `T` along the
wrap satisfies `dT/dθ = μ T` on `[0, Θ]` (Euler–Eytelwein; J. A. Eytelwein (1808);
Shigley's *Mechanical Engineering Design*, band brakes, section to check), then
`T(Θ)/T(0) = exp(mu*theta)` with `theta = Θ`. -/
theorem capstan {T T' : ℝ → ℝ} {μ Θ : ℝ} (hΘ : 0 ≤ Θ)
    (hd : ∀ θ ∈ Icc 0 Θ, HasDerivAt T (T' θ) θ) (hlaw : ∀ θ ∈ Icc 0 Θ, T' θ = μ * T θ)
    (hT0 : 0 < T 0) : T Θ / T 0 = exp (μ * Θ) := by
  have hex : ∀ θ, HasDerivAt (fun θ => T 0 * exp (μ * θ)) (μ * (T 0 * exp (μ * θ))) θ := by
    intro θ
    have := ((hasDerivAt_id θ).const_mul μ).exp.const_mul (T 0)
    refine this.congr_deriv ?_
    simp only [id, mul_one]; ring
  have h := linear_unique (f := fun θ => T θ - T 0 * exp (μ * θ))
    (f' := fun θ => T' θ - μ * (T 0 * exp (μ * θ))) (h := fun _ => μ) (K := |μ|) (T := Θ)
    (fun θ hθ => (hd θ hθ).sub (hex θ)) (fun θ hθ => by rw [hlaw θ hθ]; ring)
    (fun _ _ => le_rfl) (by simp) Θ ⟨hΘ, le_rfl⟩
  rw [sub_eq_zero.1 h]
  field_simp

/-- **Limit "small friction or wrap angle".** `(exp x − (1 + x))/x → 0` as `x = μθ → 0`. -/
theorem capstan_small :
    Tendsto (fun x => (exp x - (1 + x)) / x) (𝓝[≠] 0) (𝓝 0) := by
  have hs := hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_exp 0)
  simp only [zero_add, exp_zero, smul_eq_mul] at hs
  have := hs.sub_const 1
  rw [sub_self] at this
  apply this.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have : x ≠ 0 := hx
  field_simp
  ring

/-- **Limit "zero friction".** `exp(μ θ) → 1` as `μ → 0`. -/
theorem capstan_frictionless (θ : ℝ) : Tendsto (fun μ => exp (μ * θ)) (𝓝 0) (𝓝 1) := by
  have : Tendsto (fun μ => exp (μ * θ)) (𝓝 0) (𝓝 (exp (0 * θ))) :=
    (continuous_exp.comp (continuous_id.mul continuous_const)).tendsto 0
  simpa using this

end Stoodfast.Fields.Mechanics

end

#print axioms Stoodfast.Fields.Mechanics.falling_solves
#print axioms Stoodfast.Fields.Mechanics.falling_unique
#print axioms Stoodfast.Fields.Mechanics.falling_early
#print axioms Stoodfast.Fields.Mechanics.falling_late
#print axioms Stoodfast.Fields.Mechanics.capstan
#print axioms Stoodfast.Fields.Mechanics.capstan_small
#print axioms Stoodfast.Fields.Mechanics.capstan_frictionless
