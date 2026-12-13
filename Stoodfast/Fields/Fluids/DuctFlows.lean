/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Continuum.UnidirectionalFlow

/-!
# Fields · fluids · laminar flow rates in pipes, slots and films

Closed-form flow rates of fully developed viscous flow, each tied to the model equation it
comes from. The pipe case reuses the Physics-layer uniqueness theorem for the axisymmetric
momentum equation (`Stoodfast.Physics.Continuum.hagenPoiseuille_flowRate_eq`).

## Main results

* `hagenPoiseuilleSpec_eq` (spec `hagen-poiseuille-volume-flow`): the spec's expression, with its
  integral over the scaled radius, equals `π ΔP R⁴/(8 μ L)`.
* `hagenPoiseuilleSpec_derived`: every no-slip solution of the axisymmetric momentum equation
  with `G = ΔP/L` carries exactly the spec's flow rate.
* `buckinghamReiner_factor`, `buckinghamReiner_incipient`, `buckinghamReiner_nonneg` (spec
  `buckingham-reiner-pipe-flow`): the bracket is `(1 − ξ)²(ξ² + 2ξ + 3)/3`; divided by
  `2(1 − ξ)²` it tends to one as `ξ → 1` (incipient flow); the flow rate is never negative.
* `ellipseProfile_poisson`, `ellipseProfile_wall`, `ellipseQ_circle`, `ellipseQ_flat` (spec
  `elliptical-duct-poiseuille-flow`): the quadratic velocity profile satisfies `μ ∇²u = −G` and
  vanishes on the ellipse; the flow rate reduces to Hagen–Poiseuille for `a = b`; flat limit.
* `slipProfile_solves`, `slipProfile_wall`, `slipFlowRate_eq` (spec
  `slip-flow-microchannel-poiseuille`): the slip profile solves the plane momentum equation with
  Maxwell's first-order slip condition at both walls and carries the spec's flow rate.
* `squeezeTime_derived`, `squeezeTime_largeGap` (spec `squeeze-film-disk-approach-time`): every
  gap history obeying the Stefan squeeze-film law takes exactly the spec's time; `h₁ → ∞` limit.

## Assumptions

Steady, fully developed, incompressible Newtonian flow. Bingham pipe flow: the
Buckingham–Reiner formula is taken as the definition, with `ξ = 2 τ_y L/(ΔP a)` the ratio of
yield stress to wall shear stress. Slip flow: Maxwell's first-order condition
`u = ± ℓ ∂u/∂y` at the walls with slip length `ℓ = (2 − σ_v)/σ_v · λ`. Squeeze film: the
Stefan law `F = −3π μ R⁴ h'/(2 h³)` from lubrication theory (to check: O. Reynolds, *Phil.
Trans.* 177, 157 (1886)).

## Not proved

The plug-flow derivation of the Buckingham–Reiner formula; the integral of the elliptical
profile over the ellipse (the flow rate itself); the lubrication derivation of the Stefan law;
the kinetic-theory origin of the slip condition.
-/

noncomputable section

namespace Stoodfast.Fields.Fluids.DuctFlows

open Real Filter Topology Set intervalIntegral Stoodfast.Physics.Continuum

/-! ## Circular pipe -/

/-- The spec's expression `π ΔP R⁴/(2 μ L) ∫₀¹ (1 − s²) s ds`. -/
def hagenPoiseuilleSpec (dP R L μ : ℝ) : ℝ :=
  π * dP * R ^ 4 / (2 * μ * L) * ∫ s in (0 : ℝ)..1, (1 - s ^ 2) * s

/-- The profile integral is `∫₀¹ (1 − s²) s ds = 1/4`. -/
lemma integral_profile : ∫ s in (0 : ℝ)..1, (1 - s ^ 2) * s = 1 / 4 := by
  have h : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => s ^ 2 / 2 - s ^ 4 / 4)
      ((1 - s ^ 2) * s) s := by
    intro s _
    have := ((hasDerivAt_pow 2 s).div_const 2).sub ((hasDerivAt_pow 4 s).div_const 4)
    convert this using 1
    simp
    ring
  rw [integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

/-- Closed form (spec `limits[0]`): the spec's expression equals `π ΔP R⁴/(8 μ L)`. -/
theorem hagenPoiseuilleSpec_eq (dP R L μ : ℝ) :
    hagenPoiseuilleSpec dP R L μ = π * dP * R ^ 4 / (8 * μ * L) := by
  unfold hagenPoiseuilleSpec
  rw [integral_profile]
  ring

/-- **Derived.** Any velocity profile that solves the axisymmetric momentum equation on the
full pipe `[0, R]` with pressure gradient `G = ΔP/L` and no slip at the wall carries the spec's
flow rate. -/
theorem hagenPoiseuilleSpec_derived {dP R L μ : ℝ} (hμ : μ ≠ 0) (hL : L ≠ 0) (hR : 0 < R)
    {u u' : ℝ → ℝ} (hu : SolvesAxial (dP / L) μ u u' 0 R) (hwall : u R = 0) :
    pipeFlowRate u R = hagenPoiseuilleSpec dP R L μ := by
  rw [(hagenPoiseuille_flowRate_eq hμ hR hu hwall).2, hagenPoiseuilleSpec_eq]
  field_simp

/-! ## Bingham plastic in a pipe (Buckingham–Reiner) -/

/-- Buckingham–Reiner flow rate, with `ξ = 2 τ_y L/(ΔP a)` written out as in the spec. -/
def buckinghamReiner (a L dP τy μ : ℝ) : ℝ :=
  π * a ^ 4 * dP / (8 * μ * L) *
    (1 - (4 / 3) * (2 * τy * L / (dP * a)) + (1 / 3) * (2 * τy * L / (dP * a)) ^ 4)

/-- The Buckingham–Reiner bracket factorises: `1 − 4ξ/3 + ξ⁴/3 = (1 − ξ)²(ξ² + 2ξ + 3)/3`. -/
theorem buckinghamReiner_factor (ξ : ℝ) :
    1 - (4 / 3) * ξ + (1 / 3) * ξ ^ 4 = (1 - ξ) ^ 2 * (ξ ^ 2 + 2 * ξ + 3) / 3 := by
  ring

/-- Incipient flow (spec `limits[1]`): the bracket over `2(1 − ξ)²` tends to one as the yield
stress approaches the wall stress, `ξ → 1`; so `Q ≈ π a⁴ ΔP/(4 μ L) (1 − ξ)²` there. -/
theorem buckinghamReiner_incipient :
    Tendsto (fun ξ : ℝ => (1 - (4 / 3) * ξ + (1 / 3) * ξ ^ 4) / (2 * (1 - ξ) ^ 2))
      (𝓝[≠] 1) (𝓝 1) := by
  have hc : Tendsto (fun ξ : ℝ => (ξ ^ 2 + 2 * ξ + 3) / 6) (𝓝[≠] 1) (𝓝 1) := by
    have : Tendsto (fun ξ : ℝ => (ξ ^ 2 + 2 * ξ + 3) / 6) (𝓝 1) (𝓝 ((1 ^ 2 + 2 * 1 + 3) / 6)) :=
      (by fun_prop : Continuous fun ξ : ℝ => (ξ ^ 2 + 2 * ξ + 3) / 6).tendsto 1
    norm_num at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  have h1 : (1 - ξ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hξ)
  rw [buckinghamReiner_factor]
  field_simp
  ring

/-- The Buckingham–Reiner flow rate is non-negative for positive data (any yield stress). -/
theorem buckinghamReiner_nonneg {a L dP τy μ : ℝ} (ha : 0 < a) (hL : 0 < L) (hP : 0 < dP)
    (hτ : 0 ≤ τy) (hμ : 0 < μ) : 0 ≤ buckinghamReiner a L dP τy μ := by
  unfold buckinghamReiner
  rw [buckinghamReiner_factor]
  have hξ : 0 ≤ 2 * τy * L / (dP * a) := by positivity
  positivity

/-! ## Elliptical duct -/

/-- Velocity in an elliptical duct with semi-axes `a`, `b`:
`u = G a² b²/(2 μ (a² + b²)) (1 − x²/a² − y²/b²)`. -/
def ellipseProfile (G μ a b x y : ℝ) : ℝ :=
  G * a ^ 2 * b ^ 2 / (2 * μ * (a ^ 2 + b ^ 2)) * (1 - x ^ 2 / a ^ 2 - y ^ 2 / b ^ 2)

/-- Flow rate of the elliptical duct, `Q = π G a³ b³/(4 μ (a² + b²))`. -/
def ellipseQ (G μ a b : ℝ) : ℝ := π * G * a ^ 3 * b ^ 3 / (4 * μ * (a ^ 2 + b ^ 2))

/-- **The profile solves the momentum equation** `μ (∂²u/∂x² + ∂²u/∂y²) = −G`: the first
derivatives in `x` and `y` are `−2 C x/a²` and `−2 C y/b²`, their derivatives are `−2 C/a²`
and `−2 C/b²`, and these sum to `−G/μ`, where `C = G a² b²/(2 μ (a² + b²))`. -/
theorem ellipseProfile_poisson {G μ a b : ℝ} (hμ : μ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (x y : ℝ) :
    ∃ uxx uyy : ℝ,
      HasDerivAt (fun s => deriv (fun r => ellipseProfile G μ a b r y) s) uxx x ∧
      HasDerivAt (fun s => deriv (fun r => ellipseProfile G μ a b x r) s) uyy y ∧
      μ * (uxx + uyy) = -G := by
  set C : ℝ := G * a ^ 2 * b ^ 2 / (2 * μ * (a ^ 2 + b ^ 2)) with hC
  have hab : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  have hx : ∀ s, HasDerivAt (fun r => ellipseProfile G μ a b r y) (C * (-(2 * s) / a ^ 2)) s := by
    intro s
    have := ((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const (a ^ 2))).sub_const
      (y ^ 2 / b ^ 2)).const_mul C)
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun r => rfl)).congr_deriv ?_
    norm_num
    ring
  have hy : ∀ s, HasDerivAt (fun r => ellipseProfile G μ a b x r) (C * (-(2 * s) / b ^ 2)) s := by
    intro s
    have := ((((hasDerivAt_const s (1 - x ^ 2 / a ^ 2 : ℝ)).sub
      ((hasDerivAt_pow 2 s).div_const (b ^ 2)))).const_mul C)
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun r => rfl)).congr_deriv ?_
    norm_num
    ring
  refine ⟨C * (-2 / a ^ 2), C * (-2 / b ^ 2), ?_, ?_, ?_⟩
  · rw [show (fun s => deriv (fun r => ellipseProfile G μ a b r y) s) =
      fun s => C * (-(2 * s) / a ^ 2) from funext fun s => (hx s).deriv]
    have := ((((hasDerivAt_id x).const_mul 2).neg).div_const (a ^ 2)).const_mul C
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun r => rfl)).congr_deriv ?_
    norm_num
  · rw [show (fun s => deriv (fun r => ellipseProfile G μ a b x r) s) =
      fun s => C * (-(2 * s) / b ^ 2) from funext fun s => (hy s).deriv]
    have := ((((hasDerivAt_id y).const_mul 2).neg).div_const (b ^ 2)).const_mul C
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun r => rfl)).congr_deriv ?_
    norm_num
  · rw [hC]
    field_simp
    ring

/-- No slip: the profile vanishes on the wall `x²/a² + y²/b² = 1`. -/
theorem ellipseProfile_wall {G μ a b x y : ℝ} (hw : x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 = 1) :
    ellipseProfile G μ a b x y = 0 := by
  unfold ellipseProfile
  rw [show 1 - x ^ 2 / a ^ 2 - y ^ 2 / b ^ 2 = 0 by linarith, mul_zero]

/-- Circular pipe (spec `limits[0]`): for `a = b` the flow rate is exactly Hagen–Poiseuille,
`π G a⁴/(8 μ)`. -/
theorem ellipseQ_circle {G μ a : ℝ} (ha : a ≠ 0) :
    ellipseQ G μ a a = π * G * a ^ 4 / (8 * μ) := by
  unfold ellipseQ
  by_cases hμ : μ = 0
  · simp [hμ]
  · field_simp
    ring

/-- Very flat ellipse (spec `limits[1]`): `Q/(π G a b³/(4 μ)) → 1` as `b → 0`. -/
theorem ellipseQ_flat {G μ a : ℝ} (hG : G ≠ 0) (hμ : μ ≠ 0) (ha : a ≠ 0) :
    Tendsto (fun b : ℝ => ellipseQ G μ a b / (π * G * a * b ^ 3 / (4 * μ))) (𝓝[≠] 0) (𝓝 1) := by
  have hc : Tendsto (fun b : ℝ => a ^ 2 / (a ^ 2 + b ^ 2)) (𝓝[≠] 0) (𝓝 1) := by
    have : Tendsto (fun b : ℝ => a ^ 2 / (a ^ 2 + b ^ 2)) (𝓝 0) (𝓝 (a ^ 2 / (a ^ 2 + 0 ^ 2))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add ((continuous_pow 2).tendsto 0))
        (by positivity)
    rw [show a ^ 2 / (a ^ 2 + 0 ^ 2) = 1 by field_simp; ring] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hb' : b ≠ 0 := hb
  have hab : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  unfold ellipseQ
  field_simp

/-! ## Slip flow between parallel plates -/

/-- Slip length of Maxwell's first-order condition, `ℓ = (2 − σ_v)/σ_v · λ`. -/
def slipLength (σv lam : ℝ) : ℝ := (2 - σv) / σv * lam

/-- Velocity between plates at `y = 0` and `y = H` with slip length `ℓ`:
`u = G/(2μ) (y (H − y) + ℓ H)`. -/
def slipProfile (G μ H ℓ y : ℝ) : ℝ := G / (2 * μ) * (y * (H - y) + ℓ * H)

/-- Derivative of the slip profile, `u' = G/(2μ) (H − 2y)`. -/
def slipProfile' (G μ H y : ℝ) : ℝ := G / (2 * μ) * (H - 2 * y)

/-- The spec's flow rate per unit width, `q = G H³/(12 μ) (1 + 6 (2 − σ_v)/σ_v · λ/H)`. -/
def slipFlowRate (G H μ lam σv : ℝ) : ℝ :=
  G * H ^ 3 / (12 * μ) * (1 + 6 * (2 - σv) / σv * lam / H)

/-- **The slip profile solves the plane momentum equation** `μ u'' = −G`. -/
theorem slipProfile_solves (G : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (H ℓ y : ℝ) :
    HasDerivAt (slipProfile G μ H ℓ) (slipProfile' G μ H y) y ∧
      HasDerivAt (slipProfile' G μ H) (-(G / μ)) y := by
  constructor
  · have := ((((hasDerivAt_id y).mul ((hasDerivAt_id y).const_sub H)).add_const (ℓ * H)).const_mul
      (G / (2 * μ)))
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun r => rfl)).congr_deriv ?_
    simp only [slipProfile', id]
    ring
  · have := (((hasDerivAt_id y).const_mul 2).const_sub H).const_mul (G / (2 * μ))
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun r => rfl)).congr_deriv ?_
    field_simp

/-- **Maxwell slip at both walls**: `u(0) = ℓ u'(0)` and `u(H) = −ℓ u'(H)`. -/
theorem slipProfile_wall (G μ H ℓ : ℝ) :
    slipProfile G μ H ℓ 0 = ℓ * slipProfile' G μ H 0 ∧
      slipProfile G μ H ℓ H = -(ℓ * slipProfile' G μ H H) := by
  constructor <;> simp only [slipProfile, slipProfile'] <;> ring

/-- **Flow rate.** The slip profile with `ℓ = (2 − σ_v)/σ_v · λ` carries exactly the spec's
flow rate per unit width, `∫₀ᴴ u dy = G H³/(12 μ) (1 + 6 ℓ/H)`. -/
theorem slipFlowRate_eq (G : ℝ) {μ H σv : ℝ} (hμ : μ ≠ 0) (hH : H ≠ 0) (hσ : σv ≠ 0)
    (lam : ℝ) :
    planeFlowRate (slipProfile G μ H (slipLength σv lam)) H = slipFlowRate G H μ lam σv := by
  set ℓ := slipLength σv lam with hℓ
  have h : ∀ y ∈ uIcc (0 : ℝ) H, HasDerivAt
      (fun y : ℝ => G / (2 * μ) * (H * y ^ 2 / 2 - y ^ 3 / 3 + ℓ * H * y))
      (slipProfile G μ H ℓ y) y := by
    intro y _
    have := (((((hasDerivAt_pow 2 y).const_mul H).div_const 2).sub
      ((hasDerivAt_pow 3 y).div_const 3)).add ((hasDerivAt_id y).const_mul (ℓ * H))).const_mul
      (G / (2 * μ))
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun r => rfl)).congr_deriv ?_
    change G / (2 * μ) * (H * ((2 : ℕ) * y ^ 1) / 2 - (3 : ℕ) * y ^ 2 / 3 + ℓ * H * 1) =
      G / (2 * μ) * (y * (H - y) + ℓ * H)
    push_cast
    ring
  unfold planeFlowRate
  rw [integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by unfold slipProfile; fun_prop) _ _)]
  rw [hℓ]
  unfold slipFlowRate slipLength
  field_simp
  ring

/-! ## Squeeze film between two disks -/

/-- The spec's approach time `t = 3π μ R⁴/(4F) (1/h₂² − 1/h₁²)`. -/
def squeezeTime (μ R F h1 h2 : ℝ) : ℝ := 3 * π * μ * R ^ 4 / (4 * F) * (1 / h2 ^ 2 - 1 / h1 ^ 2)

/-- **Derived from the Stefan law.** If the gap `h(t) > 0` obeys
`h'(t) = −2 F h³/(3π μ R⁴)` (force balance `F = −3π μ R⁴ h'/(2h³)`) at every time, then the time
between any two instants is the spec's expression in the gaps at those instants. -/
theorem squeezeTime_derived {μ R F : ℝ} (hμ : 0 < μ) (hR : 0 < R) (hF : 0 < F) {h : ℝ → ℝ}
    (hpos : ∀ t, 0 < h t)
    (hode : ∀ t, HasDerivAt h (-(2 * F * h t ^ 3 / (3 * π * μ * R ^ 4))) t) (t1 t2 : ℝ) :
    t2 - t1 = squeezeTime μ R F (h t1) (h t2) := by
  set c : ℝ := 3 * π * μ * R ^ 4 / (4 * F) with hc
  have hd : ∀ t, HasDerivAt (fun t => c * (h t ^ 2)⁻¹ - t) 0 t := by
    intro t
    have hne : h t ^ 2 ≠ 0 := by have := hpos t; positivity
    have := ((((hode t).pow 2).inv hne).const_mul c).sub (hasDerivAt_id t)
    have h0 : h t ≠ 0 := (hpos t).ne'
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun r => rfl)).congr_deriv ?_
    change c * (-((2 : ℕ) * h t ^ 1 * -(2 * F * h t ^ 3 / (3 * π * μ * R ^ 4))) /
      (h t ^ 2) ^ 2) - 1 = 0
    rw [hc]
    push_cast
    field_simp
    ring
  have hconst := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) t1 t2
  unfold squeezeTime
  rw [← hc]
  simp only [one_div]
  linarith

/-- Large initial gap (spec `limits[0]`): `t → 3π μ R⁴/(4 F h₂²)` as `h₁ → ∞`. -/
theorem squeezeTime_largeGap (μ R F h2 : ℝ) :
    Tendsto (fun h1 => squeezeTime μ R F h1 h2) atTop
      (𝓝 (3 * π * μ * R ^ 4 / (4 * F * h2 ^ 2))) := by
  have h0 : Tendsto (fun h1 : ℝ => 1 / h1 ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have := ((tendsto_const_nhds (x := 1 / h2 ^ 2)).sub h0).const_mul
    (3 * π * μ * R ^ 4 / (4 * F))
  rw [sub_zero] at this
  have h2' : 3 * π * μ * R ^ 4 / (4 * F * h2 ^ 2) = 3 * π * μ * R ^ 4 / (4 * F) * (1 / h2 ^ 2) := by
    rw [div_mul_div_comm, mul_one]
  rw [h2']
  exact this

end Stoodfast.Fields.Fluids.DuctFlows

#print axioms Stoodfast.Fields.Fluids.DuctFlows.hagenPoiseuilleSpec_derived
#print axioms Stoodfast.Fields.Fluids.DuctFlows.buckinghamReiner_incipient
#print axioms Stoodfast.Fields.Fluids.DuctFlows.buckinghamReiner_nonneg
#print axioms Stoodfast.Fields.Fluids.DuctFlows.ellipseProfile_poisson
#print axioms Stoodfast.Fields.Fluids.DuctFlows.ellipseQ_flat
#print axioms Stoodfast.Fields.Fluids.DuctFlows.slipFlowRate_eq
#print axioms Stoodfast.Fields.Fluids.DuctFlows.squeezeTime_derived
#print axioms Stoodfast.Fields.Fluids.DuctFlows.squeezeTime_largeGap
