/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Continuum.CircularCouette
import Stoodfast.Physics.Continuum.UnidirectionalFlow

/-!
# Fields · fluids · slow viscous flows built on the unidirectional-flow root

Three specs, each tied to the continuum-mechanics root
(`Stoodfast.Physics.Continuum.CircularCouette` and `...UnidirectionalFlow`).

1. **Torque between rotating cylinders (circular Couette flow)**
   `T = 4π μ L Ω r₁² r₂² / (r₂² − r₁²)`. *Derived*: for every no-slip solution of the reduced
   azimuthal equation, at every radius (root theorem `couette_torque_eq`). Limits: the thin-gap
   ratio `T / (2π μ L Ω r₁³/(r₂ − r₁)) → 1` as `r₂ → r₁⁺`, and `T → 4π μ L Ω r₁²` as `r₂ → ∞`.
2. **Capillary rise with gravity (Washburn)**: the time to reach height `h = x h_eq`, with
   `h_eq = 2γ cos θ/(ρ g r)`, is
   `t = 16 μ γ cos θ/(ρ² g² r³) · (−x − ln(1 − x))`. *Solves the model*: the rise speed is the
   Hagen–Poiseuille mean velocity (root `meanVelocity_eq`) driven by the Laplace pressure minus
   the hydrostatic head over the column length `h`; every continuous solution `h(t)` of this
   equation with `h(0) = 0` satisfies `t = t(h(t)/h_eq)`. Limits: early time
   `t / (8 μ γ cos θ x² /(ρ² g² r³)) → 1` as `x → 0⁺`; late time: the difference from
   `16 μ γ cos θ/(ρ² g² r³)(−1 − ln(1 − x))` tends to `0` as `x → 1⁻`.
3. **Rectangular duct (Poiseuille flow)**
   `Q = h³ w G/(12 μ) (1 − 192 h/(π⁵ w) Σ_j tanh((2j + 1)π w/(2h))/(2j + 1)⁵)`.
   *Limit only*: `Q / (h³ w G/(12 μ)) → 1` as `w → ∞` (wide duct: plane Poiseuille flow per unit
   width, root `planePoiseuille_flowRate_eq`, times `w`).

## Main results

* `couetteTorque_derived`: every no-slip circular Couette solution transmits the spec torque
  across every cylinder of the gap.
* `couetteTorque_thinGap`, `couetteTorque_wideGap`: the thin-gap (`r₂ → r₁⁺`) and wide-gap
  (`r₂ → ∞`) limits of the torque.
* `washburn_time_eq`: along every Washburn solution, the elapsed time is the spec expression
  of the reached height.
* `washburn_early`, `washburn_late`: the early-time (`x → 0⁺`) and late-time (`x → 1⁻`)
  limits of the Washburn time.
* `ductFlowRate_wide`: the wide-duct limit `Q / (h³ w G/(12 μ)) → 1` as `w → ∞`.
* `duct_leading_eq_plane`: the leading term of the duct flow rate is the plane Poiseuille
  flow rate times `w`.

## Assumptions

The root models (definitions); for Washburn: fully developed Poiseuille flow behind
the meniscus, no inertia, constant contact angle (Lucas 1918, Washburn 1921; with gravity:
N. Fries and M. Dreyer, *J. Colloid Interface Sci.* 320 (2008) 259, to check).

## Not proved

The rectangular-duct series itself (the 2D Poisson problem is not formalised) and
its second (side-wall) limit; stability of Couette flow (Taylor vortices); the Washburn model's
derivation beyond the stated momentum balance.
-/

noncomputable section

namespace Stoodfast.Fields.Fluids.Viscous

open Real Set Filter Topology
open Stoodfast.Physics.Continuum

/-! ## 1. Torque between rotating cylinders -/

/-- Spec `taylor-couette-torque`: `4π μ L Ω r₁² r₂² / (r₂² − r₁²)`. -/
def couetteTorque (μ L Ω r₁ r₂ : ℝ) : ℝ := 4 * π * μ * L * Ω * r₁ ^ 2 * r₂ ^ 2 / (r₂ ^ 2 - r₁ ^ 2)

/-- **Derived.** For `0 < r₁ < r₂`, every no-slip solution of the circular Couette equation
(inner cylinder `Ω₁`, outer `Ω₂`) transmits the torque `couetteTorque μ L (Ω₁ − Ω₂) r₁ r₂`
across every cylinder of the gap. -/
theorem couetteTorque_derived {μ L Ω₁ Ω₂ r₁ r₂ : ℝ} (h1 : 0 < r₁) (h12 : r₁ < r₂)
    {v v' : ℝ → ℝ} (hv : SolvesCouette v v' r₁ r₂) (hw1 : v r₁ = Ω₁ * r₁)
    (hw2 : v r₂ = Ω₂ * r₂) :
    ∀ r ∈ Icc r₁ r₂, drivingTorque μ L v v' r = couetteTorque μ L (Ω₁ - Ω₂) r₁ r₂ := by
  intro r hr
  rw [couette_torque_eq h1 h12 hv hw1 hw2 r hr, couetteTorque]

/-- **Thin-gap limit.** `T / (2π μ L Ω r₁³/(r₂ − r₁)) → 1` as `r₂ → r₁⁺`. -/
theorem couetteTorque_thinGap {μ L Ω r₁ : ℝ} (hμ : μ ≠ 0) (hL : L ≠ 0) (hΩ : Ω ≠ 0) (h1 : 0 < r₁) :
    Tendsto (fun r₂ => couetteTorque μ L Ω r₁ r₂ / (2 * π * μ * L * Ω * r₁ ^ 3 / (r₂ - r₁)))
      (𝓝[>] r₁) (𝓝 1) := by
  have hc : ContinuousAt (fun r₂ : ℝ => 2 * r₂ ^ 2 / (r₁ * (r₂ + r₁))) r₁ :=
    ContinuousAt.div (f := fun r₂ : ℝ => 2 * r₂ ^ 2) (g := fun r₂ : ℝ => r₁ * (r₂ + r₁))
      (by fun_prop) (by fun_prop) (by positivity)
  have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi r₁))
  have hv : 2 * r₁ ^ 2 / (r₁ * (r₁ + r₁)) = 1 := by field_simp; ring
  rw [hv] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r₂ hr
  have hr : r₁ < r₂ := hr
  have hd : r₂ - r₁ ≠ 0 := sub_ne_zero.2 hr.ne'
  have hs : r₂ + r₁ ≠ 0 := by linarith
  unfold couetteTorque
  rw [show r₂ ^ 2 - r₁ ^ 2 = (r₂ - r₁) * (r₂ + r₁) by ring]
  field_simp
  ring

/-- **Wide-gap limit.** `T → 4π μ L Ω r₁²` as `r₂ → ∞` (a cylinder turning in unbounded fluid). -/
theorem couetteTorque_wideGap (μ L Ω r₁ : ℝ) :
    Tendsto (fun r₂ => couetteTorque μ L Ω r₁ r₂) atTop (𝓝 (4 * π * μ * L * Ω * r₁ ^ 2)) := by
  have hinv : Tendsto (fun r₂ : ℝ => (r₂ ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have h : Tendsto (fun r₂ : ℝ => 4 * π * μ * L * Ω * r₁ ^ 2 / (1 - r₁ ^ 2 * (r₂ ^ 2)⁻¹)) atTop
      (𝓝 (4 * π * μ * L * Ω * r₁ ^ 2 / (1 - r₁ ^ 2 * 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)) (by simp)
  rw [mul_zero, sub_zero, div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop |r₁|] with r₂ hr
  have hr0 : 0 < r₂ := lt_of_le_of_lt (abs_nonneg r₁) hr
  have hlt : r₁ ^ 2 < r₂ ^ 2 := by
    have := sq_lt_sq.2 (by rwa [abs_of_pos hr0] : |r₁| < |r₂|); exact this
  have hd : r₂ ^ 2 - r₁ ^ 2 ≠ 0 := by linarith
  have hd' : 1 - r₁ ^ 2 * (r₂ ^ 2)⁻¹ ≠ 0 := by
    rw [show 1 - r₁ ^ 2 * (r₂ ^ 2)⁻¹ = (r₂ ^ 2 - r₁ ^ 2) / r₂ ^ 2 by field_simp]
    exact div_ne_zero hd (by positivity)
  unfold couetteTorque
  field_simp

/-! ## 2. Capillary rise with gravity (Washburn) -/

/-- Equilibrium (Jurin) height `h_eq = 2γ cos θ / (ρ g r)`. -/
def jurinHeight (γ θ ρ g r : ℝ) : ℝ := 2 * γ * cos θ / (ρ * g * r)

/-- Rise speed of the meniscus: the Hagen–Poiseuille mean velocity `Q/(π r²)` (root
`pipeFlowRate`, `hagenPoiseuille`) for the pressure gradient `G = (2γ cos θ/r − ρ g h)/h`
(Laplace pressure minus hydrostatic head, over the column length `h`). -/
def riseSpeed (μ γ θ ρ g r h : ℝ) : ℝ :=
  pipeFlowRate (hagenPoiseuille ((2 * γ * cos θ / r - ρ * g * h) / h) μ r) r / (π * r ^ 2)

/-- The rise speed in closed form, `r² (2γ cos θ/r − ρ g h)/(8 μ h)`, via the root theorem
`meanVelocity_eq`. -/
theorem riseSpeed_eq {μ γ θ ρ g r h : ℝ} (hμ : μ ≠ 0) (hr : 0 < r) :
    riseSpeed μ γ θ ρ g r h = (2 * γ * cos θ / r - ρ * g * h) / h * r ^ 2 / (8 * μ) := by
  unfold riseSpeed
  rw [meanVelocity_eq hμ hr]

/-- Spec `washburn-capillary-rise-gravity`, target: the time at which `h = x h_eq`,
`t = 16 μ γ cos θ/(ρ² g² r³) (−x − ln(1 − x))`. -/
def washburnTime (μ γ θ ρ g r x : ℝ) : ℝ :=
  16 * μ * γ * cos θ / (ρ ^ 2 * g ^ 2 * r ^ 3) * (-x - log (1 - x))

/-- Derivative of the time–height relation `t(h) = washburnTime (h / h_eq)` is the reciprocal of
the rise speed, for `h < h_eq`. -/
theorem washburnTime_hasDerivAt {μ γ θ ρ g r h : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ) (hg : 0 < g)
    (hr : 0 < r) (hc : 0 < γ * cos θ) (hlt : h < jurinHeight γ θ ρ g r) :
    HasDerivAt (fun s => washburnTime μ γ θ ρ g r (s / jurinHeight γ θ ρ g r))
      (1 / riseSpeed μ γ θ ρ g r h) h := by
  set H := jurinHeight γ θ ρ g r with hH
  have hH0 : 0 < H := by
    simp only [hH, jurinHeight]
    have : 0 < 2 * γ * cos θ := by linarith
    positivity
  have h1 : 0 < 1 - h / H := by rw [sub_pos, div_lt_one hH0]; exact hlt
  have hx : HasDerivAt (fun s => s / H) (1 / H) h := by
    simpa using (hasDerivAt_id' h).div_const H
  have hlog := ((hx.const_sub 1).log h1.ne')
  have := ((hx.neg.sub hlog).const_mul (16 * μ * γ * cos θ / (ρ ^ 2 * g ^ 2 * r ^ 3)))
  refine this.congr_deriv ?_
  rw [riseSpeed_eq hμ.ne' hr]
  have hdiff : 2 * γ * cos θ / r - ρ * g * h = ρ * g * (H - h) := by
    simp only [hH, jurinHeight]; field_simp
  rw [hdiff]
  have hHh : H - h ≠ 0 := by linarith
  have hHv : H = 2 * γ * cos θ / (ρ * g * r) := rfl
  have hcos : cos θ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hc; exact lt_irrefl 0 hc
  have hγ : γ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hc; exact lt_irrefl 0 hc
  have hne : γ * cos θ * 2 - ρ * g * r * h ≠ 0 := by
    have : h * (ρ * g * r) < 2 * γ * cos θ := by
      rw [hHv, lt_div_iff₀ (by positivity)] at hlt; exact hlt
    linarith
  rw [show (1 - h / H) = (H - h) / H by field_simp]
  rw [hHv]
  field_simp
  ring

/-- The Washburn model: `h` is continuous on `[0, t₁]`, starts at `0`, stays in `(0, h_eq)` for
`t > 0`, and rises at the Poiseuille mean speed `dh/dt = riseSpeed(h)` for `0 < t < t₁`
(Washburn 1921 with the hydrostatic term; Fries & Dreyer 2008, to check). -/
structure WashburnSolution (μ γ θ ρ g r t₁ : ℝ) (h : ℝ → ℝ) : Prop where
  /-- The height is continuous on `[0, t₁]`. -/
  cont : ContinuousOn h (Icc 0 t₁)
  /-- The column starts empty: `h(0) = 0`. -/
  start : h 0 = 0
  /-- The height stays in `[0, h_eq)` on `[0, t₁]`. -/
  range : ∀ t ∈ Icc 0 t₁, 0 ≤ h t ∧ h t < jurinHeight γ θ ρ g r
  /-- For `0 < t < t₁` the height is positive and rises at the Poiseuille mean speed. -/
  ode : ∀ t ∈ Ioo 0 t₁, 0 < h t ∧ HasDerivAt h (riseSpeed μ γ θ ρ g r (h t)) t

/-- **Solves the model.** Along every Washburn solution, the elapsed time is the spec expression
of the reached height: `t = washburnTime (h(t)/h_eq)` for all `t ∈ [0, t₁]`. -/
theorem washburn_time_eq {μ γ θ ρ g r t₁ : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ) (hg : 0 < g) (hr : 0 < r)
    (hc : 0 < γ * cos θ) {h : ℝ → ℝ} (hs : WashburnSolution μ γ θ ρ g r t₁ h) :
    ∀ t ∈ Icc 0 t₁, washburnTime μ γ θ ρ g r (h t / jurinHeight γ θ ρ g r) = t := by
  set H := jurinHeight γ θ ρ g r with hH
  set F : ℝ → ℝ := fun t => washburnTime μ γ θ ρ g r (h t / H) - t
  -- `F` is continuous on `[0, t₁]`.
  have hFc : ContinuousOn F (Icc 0 t₁) := by
    have hH0 : 0 < H := by
      simp only [hH, jurinHeight]
      have : 0 < 2 * γ * cos θ := by linarith
      positivity
    apply ContinuousOn.sub _ continuousOn_id
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.sub (hs.cont.div_const H).neg
    apply ContinuousOn.log (continuousOn_const.sub (hs.cont.div_const H))
    intro t ht
    have := (hs.range t ht).2
    have : h t / H < 1 := by rw [div_lt_one hH0]; exact this
    change (1:ℝ) - h t / H ≠ 0
    exact (sub_pos.2 this).ne'
  -- `F' = 0` inside.
  have hFd : ∀ t ∈ Ioo 0 t₁, HasDerivAt F 0 t := by
    intro t ht
    obtain ⟨hpos, hd⟩ := hs.ode t ht
    have hlt := (hs.range t (Ioo_subset_Icc_self ht)).2
    have hT := washburnTime_hasDerivAt hμ hρ hg hr hc hlt
    have hv : riseSpeed μ γ θ ρ g r (h t) ≠ 0 := by
      rw [riseSpeed_eq hμ.ne' hr]
      have : 0 < 2 * γ * cos θ / r - ρ * g * h t := by
        have : ρ * g * h t < ρ * g * H := by
          apply mul_lt_mul_of_pos_left hlt (by positivity)
        have hHe : ρ * g * H = 2 * γ * cos θ / r := by
          simp only [hH, jurinHeight]; field_simp
        linarith
      positivity
    have := (hT.comp t hd).sub (hasDerivAt_id' t)
    have e : (1 / riseSpeed μ γ θ ρ g r (h t) * riseSpeed μ γ θ ρ g r (h t) - 1) = 0 := by
      field_simp; ring
    rw [e] at this
    exact this
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | htpos
  · subst h0
    simp [washburnTime, hs.start]
  · obtain ⟨c, _, hc'⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) htpos
      (hFc.mono (Icc_subset_Icc le_rfl ht.2))
      (fun x hx => hFd x ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩)
    have hF0 : F 0 = 0 := by simp [F, washburnTime, hs.start]
    rw [hF0, sub_zero] at hc'
    have : F t = 0 := by
      have := hc'.symm
      rwa [div_eq_zero_iff, or_iff_left (sub_ne_zero.2 htpos.ne')] at this
    simp only [F] at this
    linarith

/-- The cubic remainder bound for `−ln(1 − x)`. -/
lemma log_one_sub_remainder {x : ℝ} (hx : |x| < 1) :
    |x + x ^ 2 / 2 + log (1 - x)| ≤ |x| ^ 3 / (1 - |x|) := by
  have := Real.abs_log_sub_add_sum_range_le hx 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
  norm_num at this
  convert this using 3

/-- **Early-time limit (Lucas–Washburn).** `t / (8 μ γ cos θ x²/(ρ² g² r³)) → 1` as `x → 0⁺`,
so `h ∝ √t` at first. -/
theorem washburn_early {μ γ θ ρ g r : ℝ} (hμ : μ ≠ 0) (hρ : ρ ≠ 0) (hg : g ≠ 0) (hr : r ≠ 0)
    (hc : γ * cos θ ≠ 0) :
    Tendsto (fun x => washburnTime μ γ θ ρ g r x /
      (8 * μ * γ * cos θ * x ^ 2 / (ρ ^ 2 * g ^ 2 * r ^ 3))) (𝓝[>] 0) (𝓝 1) := by
  -- the ratio is `1 − 2 (x + x²/2 + ln(1 − x))/x²`
  have hrem : Tendsto (fun x : ℝ => (x + x ^ 2 / 2 + log (1 - x)) / x ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hb : Tendsto (fun x : ℝ => x / (1 - x)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun x : ℝ => x / (1 - x)) (𝓝 0) (𝓝 (0 / (1 - 0))) :=
        tendsto_id.div (tendsto_const_nhds.sub tendsto_id) (by norm_num)
      simpa using this.mono_left nhdsWithin_le_nhds
    apply squeeze_zero_norm' _ hb
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with x hx
    have hx0 : 0 < x := hx.1
    have hax : |x| < 1 := by rw [abs_of_pos hx0]; exact hx.2
    have := log_one_sub_remainder hax
    rw [abs_of_pos hx0] at this
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < x ^ 2)]
    rw [div_le_iff₀ (by positivity)]
    calc |x + x ^ 2 / 2 + log (1 - x)| ≤ x ^ 3 / (1 - x) := this
      _ = x / (1 - x) * x ^ 2 := by ring
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub (hrem.const_mul 2)
  rw [mul_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := (show (0:ℝ) < x from hx).ne'
  have hcos : cos θ ≠ 0 := by intro h0; apply hc; rw [h0, mul_zero]
  have hγ : γ ≠ 0 := by intro h0; apply hc; rw [h0, zero_mul]
  unfold washburnTime
  field_simp
  ring

/-- **Late-time limit.** As `x → 1⁻` the time differs from the logarithmic approach to the Jurin
height, `16 μ γ cos θ/(ρ² g² r³)(−1 − ln(1 − x))`, by a quantity tending to `0`. -/
theorem washburn_late (μ γ θ ρ g r : ℝ) :
    Tendsto (fun x => washburnTime μ γ θ ρ g r x -
      16 * μ * γ * cos θ / (ρ ^ 2 * g ^ 2 * r ^ 3) * (-1 - log (1 - x))) (𝓝[<] 1) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => 16 * μ * γ * cos θ / (ρ ^ 2 * g ^ 2 * r ^ 3) * (1 - x)) (𝓝 1)
      (𝓝 (16 * μ * γ * cos θ / (ρ ^ 2 * g ^ 2 * r ^ 3) * (1 - 1))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_id)
  rw [sub_self, mul_zero] at h
  apply (h.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards with x
  unfold washburnTime
  ring

/-! ## 3. Rectangular duct -/

/-- The side-wall series `Σ_j tanh((2j + 1)π w/(2h))/(2j + 1)⁵`. -/
def ductSeries (h w : ℝ) : ℝ := ∑' j : ℕ, tanh ((2 * j + 1) * π * w / (2 * h)) / (2 * j + 1) ^ 5

/-- Spec `rectangular-duct-poiseuille-flow`:
`Q = h³ w G/(12 μ) (1 − 192 h/(π⁵ w) Σ_j tanh((2j + 1)π w/(2h))/(2j + 1)⁵)`. -/
def ductFlowRate (h w μ G : ℝ) : ℝ :=
  h ^ 3 * w * G / (12 * μ) * (1 - 192 * h / (π ^ 5 * w) * ductSeries h w)

/-- The majorant series `Σ_j 1/(2j + 1)⁵` converges. -/
lemma summable_odd_inv_pow5 : Summable (fun j : ℕ => 1 / ((2 * (j : ℝ) + 1) ^ 5)) := by
  have hs : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 5) := by
    have := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 5) 1).2
      (Real.summable_one_div_nat_pow.2 (by norm_num))
    simpa using this
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hs
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]

/-- The side-wall series is bounded by its majorant, uniformly in `h, w`. -/
lemma abs_ductSeries_le (h w : ℝ) :
    |ductSeries h w| ≤ ∑' j : ℕ, 1 / ((2 * (j : ℝ) + 1) ^ 5) := by
  have hb : ∀ j : ℕ, ‖tanh ((2 * j + 1) * π * w / (2 * h)) / (2 * (j : ℝ) + 1) ^ 5‖ ≤
      1 / ((2 * (j : ℝ) + 1) ^ 5) := by
    intro j
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < (2 * j + 1) ^ 5)]
    exact div_le_div_of_nonneg_right (abs_tanh_lt_one _).le (by positivity)
  have := tsum_of_norm_bounded summable_odd_inv_pow5.hasSum hb
  simpa [ductSeries, Real.norm_eq_abs] using this

/-- **Wide-duct limit.** `Q / (h³ w G/(12 μ)) → 1` as `w → ∞` (plane Poiseuille flow, whose flow
rate per unit width `h³ G/(12 μ)` is the root theorem `planePoiseuille_flowRate_eq`). -/
theorem ductFlowRate_wide {h μ G : ℝ} (hh : 0 < h) (hμ : μ ≠ 0) (hG : G ≠ 0) :
    Tendsto (fun w => ductFlowRate h w μ G / (h ^ 3 * w * G / (12 * μ))) atTop (𝓝 1) := by
  set B := ∑' j : ℕ, 1 / ((2 * (j : ℝ) + 1) ^ 5)
  have hcorr : Tendsto (fun w => 192 * h / (π ^ 5 * w) * ductSeries h w) atTop (𝓝 0) := by
    have hw : Tendsto (fun w : ℝ => 192 * h / π ^ 5 * B * w⁻¹) atTop
        (𝓝 (192 * h / π ^ 5 * B * 0)) :=
      tendsto_const_nhds.mul tendsto_inv_atTop_zero
    rw [mul_zero] at hw
    apply squeeze_zero_norm' _ hw
    filter_upwards [eventually_gt_atTop 0] with w hw0
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 192 * h / (π ^ 5 * w))]
    calc 192 * h / (π ^ 5 * w) * |ductSeries h w| ≤ 192 * h / (π ^ 5 * w) * B :=
          mul_le_mul_of_nonneg_left (abs_ductSeries_le h w) (by positivity)
      _ = 192 * h / π ^ 5 * B * w⁻¹ := by field_simp
  have h1 := (tendsto_const_nhds (x := (1:ℝ))).sub hcorr
  rw [sub_zero] at h1
  apply h1.congr'
  filter_upwards [eventually_gt_atTop 0] with w hw0
  unfold ductFlowRate
  field_simp

/-- The leading factor is the plane-Poiseuille flow rate per unit width times the width: for any
no-slip solution `u` of the plane equation across the height, `w · ∫₀ʰ u = h³ w G/(12 μ)`. -/
theorem duct_leading_eq_plane {h w μ G : ℝ} (hμ : μ ≠ 0) (hh : 0 < h) {u u' : ℝ → ℝ}
    (hu : SolvesPlane G μ u u' 0 h) (h0 : u 0 = 0) (hh0 : u h = 0) :
    w * planeFlowRate u h = h ^ 3 * w * G / (12 * μ) := by
  rw [planePoiseuille_flowRate_eq hμ hh hu h0 hh0]
  ring

end Stoodfast.Fields.Fluids.Viscous

end

#print axioms Stoodfast.Fields.Fluids.Viscous.couetteTorque_derived
#print axioms Stoodfast.Fields.Fluids.Viscous.couetteTorque_thinGap
#print axioms Stoodfast.Fields.Fluids.Viscous.couetteTorque_wideGap
#print axioms Stoodfast.Fields.Fluids.Viscous.washburnTime_hasDerivAt
#print axioms Stoodfast.Fields.Fluids.Viscous.washburn_time_eq
#print axioms Stoodfast.Fields.Fluids.Viscous.washburn_early
#print axioms Stoodfast.Fields.Fluids.Viscous.washburn_late
#print axioms Stoodfast.Fields.Fluids.Viscous.ductFlowRate_wide
#print axioms Stoodfast.Fields.Fluids.Viscous.duct_leading_eq_plane
