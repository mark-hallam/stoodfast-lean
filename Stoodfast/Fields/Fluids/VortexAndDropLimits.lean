/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · fluids · exact branches, extrema and limits of five closed forms

## Main results

* `rankine_core`, `rankine_outside` (spec `rankine-vortex-velocity`): the spec's single
  expression with an absolute value is exactly solid-body rotation `Γ r/(2π a²)` for `r ≤ a` and
  the free vortex `Γ/(2π r)` for `r ≥ a` (spec `limits[0]`, `limits[1]`, as identities).
* `rayleighBenard_min`, `rayleighBenard_critical` (spec
  `rayleigh-benard-critical-rayleigh-number`): the neutral curve `(a² + π²)³/a²` is at least
  `27π⁴/4` for every wavenumber, with equality at `a² = π²/2`: the critical Rayleigh number.
* `rayleighBenard_longWave`: `a² Ra(a) → π⁶` as `a → 0` (spec `limits[0]`).
* `lockhartMartinelli_liquid`, `lockhartMartinelli_gas` (spec
  `lockhart-martinelli-two-phase-multiplier`): `φ_L → 1` as `X → ∞`; `X φ_L → 1` as `X → 0⁺`.
* `liftSlope_infiniteAspect`, `liftSlope_smallAspect` (spec `prandtl-lifting-line-lift-slope`):
  `a → a₀` as `AR → ∞`; `a/AR → π/(1 + τ)` as `AR → 0⁺`.
* `hadamard_rigid`, `hadamard_bubble`, `hadamard_bounds` (spec
  `hadamard-rybczynski-drop-velocity`): the drop speed tends to Stokes' value as the inner
  viscosity grows, equals `3/2` of it for zero inner viscosity, and always lies between the two.

## Assumptions

Each formula is taken as the definition, exactly as the spec's `exact` expression. Chisholm's
`C`-form of the Lockhart–Martinelli correlation is empirical: only its limits are proved.

## Not proved

The physical derivations: the Rankine model, linear stability of the free–free layer (Rayleigh
1916), lifting-line theory, the Hadamard–Rybczynski Stokes-flow solution. The short-wave limit
of the Rayleigh–Bénard spec.
-/

noncomputable section

namespace Stoodfast.Fields.Fluids.VortexAndDropLimits

open Real Filter Topology

/-! ## Rankine vortex -/

/-- The spec's expression `Γ/(4π) (r/a² + 1/r − |r/a² − 1/r|)`. -/
def rankine (Γ a r : ℝ) : ℝ := Γ / (4 * π) * (r / a ^ 2 + 1 / r - |r / a ^ 2 - 1 / r|)

/-- Inside the core (`0 < r ≤ a`) the speed is solid-body rotation, `Γ r/(2π a²)`. -/
theorem rankine_core {Γ a r : ℝ} (hr : 0 < r) (hra : r ≤ a) :
    rankine Γ a r = Γ * r / (2 * π * a ^ 2) := by
  have ha : 0 < a := lt_of_lt_of_le hr hra
  have h : r / a ^ 2 - 1 / r ≤ 0 := by
    rw [sub_nonpos, div_le_div_iff₀ (by positivity) hr]
    nlinarith
  unfold rankine
  rw [abs_of_nonpos h]
  field_simp
  ring

/-- Outside the core (`0 < a ≤ r`) the speed is the free vortex, `Γ/(2π r)`. -/
theorem rankine_outside {Γ a r : ℝ} (ha : 0 < a) (har : a ≤ r) :
    rankine Γ a r = Γ / (2 * π * r) := by
  have hr : 0 < r := lt_of_lt_of_le ha har
  have h : 0 ≤ r / a ^ 2 - 1 / r := by
    rw [sub_nonneg, div_le_div_iff₀ hr (by positivity)]
    nlinarith
  unfold rankine
  rw [abs_of_nonneg h]
  field_simp
  ring

/-! ## Rayleigh–Bénard neutral curve (free–free boundaries) -/

/-- Marginal Rayleigh number at dimensionless wavenumber `a`: `Ra(a) = (a² + π²)³/a²`. -/
def rayleighBenard (a : ℝ) : ℝ := (a ^ 2 + π ^ 2) ^ 3 / a ^ 2

/-- **Critical Rayleigh number is a lower bound**: `27π⁴/4 ≤ Ra(a)` for every `a ≠ 0`. -/
theorem rayleighBenard_min {a : ℝ} (ha : a ≠ 0) : 27 * π ^ 4 / 4 ≤ rayleighBenard a := by
  unfold rayleighBenard
  have hx : 0 < a ^ 2 := by positivity
  rw [le_div_iff₀ hx]
  have hp : 0 < π ^ 2 := by positivity
  nlinarith [mul_nonneg (sq_nonneg (a ^ 2 - π ^ 2 / 2)) (by positivity : 0 ≤ a ^ 2 + 4 * π ^ 2)]

/-- **The bound is attained** at the critical wavenumber `a_c = π/√2`, that is `a² = π²/2`:
`Ra(a_c) = 27π⁴/4`. -/
theorem rayleighBenard_critical {a : ℝ} (ha : a ^ 2 = π ^ 2 / 2) :
    rayleighBenard a = 27 * π ^ 4 / 4 := by
  unfold rayleighBenard
  rw [ha]
  have hp : π ≠ 0 := pi_ne_zero
  field_simp
  ring

/-- Long-wavelength limit (spec `limits[0]`): `a² Ra(a) → π⁶` as `a → 0`, i.e. `Ra ≈ π⁶/a²`. -/
theorem rayleighBenard_longWave :
    Tendsto (fun a : ℝ => a ^ 2 * rayleighBenard a) (𝓝[≠] 0) (𝓝 (π ^ 6)) := by
  have hc : Tendsto (fun a : ℝ => (a ^ 2 + π ^ 2) ^ 3) (𝓝[≠] 0) (𝓝 (π ^ 6)) := by
    have : Tendsto (fun a : ℝ => (a ^ 2 + π ^ 2) ^ 3) (𝓝 0) (𝓝 ((0 ^ 2 + π ^ 2) ^ 3)) :=
      (by fun_prop : Continuous fun a : ℝ => (a ^ 2 + π ^ 2) ^ 3).tendsto 0
    rw [show ((0 : ℝ) ^ 2 + π ^ 2) ^ 3 = π ^ 6 by ring] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : a ≠ 0 := ha
  unfold rayleighBenard
  field_simp

/-! ## Lockhart–Martinelli multiplier (Chisholm form) -/

/-- Liquid-only two-phase multiplier `φ_L = √(1 + C/X + 1/X²)`. -/
def lockhartMartinelli (C X : ℝ) : ℝ := √(1 + C / X + 1 / X ^ 2)

/-- Liquid-dominated limit (spec `limits[1]`): `φ_L → 1` as `X → ∞`. -/
theorem lockhartMartinelli_liquid (C : ℝ) :
    Tendsto (fun X => lockhartMartinelli C X) atTop (𝓝 1) := by
  have h1 : Tendsto (fun X : ℝ => C / X) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun X : ℝ => 1 / X ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have := (((tendsto_const_nhds (x := (1 : ℝ))).add h1).add h2).sqrt
  simpa [lockhartMartinelli] using this

/-- Gas-dominated limit (spec `limits[0]`): `X φ_L → 1` as `X → 0⁺`, i.e. `φ_L ≈ 1/X`. -/
theorem lockhartMartinelli_gas (C : ℝ) :
    Tendsto (fun X => X * lockhartMartinelli C X) (𝓝[>] 0) (𝓝 1) := by
  have hc : Tendsto (fun X : ℝ => √(X ^ 2 + C * X + 1)) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun X : ℝ => √(X ^ 2 + C * X + 1)) (𝓝 0) (𝓝 (√(0 ^ 2 + C * 0 + 1))) :=
      (by fun_prop : Continuous fun X : ℝ => √(X ^ 2 + C * X + 1)).tendsto 0
    rw [show (0 : ℝ) ^ 2 + C * 0 + 1 = 1 by ring, Real.sqrt_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with X hX
  have hX' : (0 : ℝ) < X := hX
  unfold lockhartMartinelli
  have e : X * √(1 + C / X + 1 / X ^ 2) = √(X ^ 2 * (1 + C / X + 1 / X ^ 2)) := by
    rw [Real.sqrt_mul (sq_nonneg X), Real.sqrt_sq hX'.le]
  rw [e]
  congr 1
  field_simp

/-! ## Prandtl lifting-line lift slope -/

/-- Finite-wing lift-curve slope `a = a₀/(1 + a₀ (1 + τ)/(π AR))`. -/
def liftSlope (a0 τ AR : ℝ) : ℝ := a0 / (1 + a0 * (1 + τ) / (π * AR))

/-- Infinite aspect ratio (spec `limits[0]`): `a → a₀` as `AR → ∞`. -/
theorem liftSlope_infiniteAspect (a0 τ : ℝ) :
    Tendsto (fun AR => liftSlope a0 τ AR) atTop (𝓝 a0) := by
  have h : Tendsto (fun AR : ℝ => a0 * (1 + τ) / (π * AR)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop pi_pos)
  have := (tendsto_const_nhds (x := a0)).div ((tendsto_const_nhds (x := (1 : ℝ))).add h)
    (by norm_num)
  rw [add_zero, div_one] at this
  exact this

/-- Vanishing aspect ratio (spec `limits[1]`): `a/AR → π/(1 + τ)` as `AR → 0⁺`, for `a₀ > 0`
and `τ ≥ 0`; the section slope drops out. -/
theorem liftSlope_smallAspect {a0 τ : ℝ} (ha : 0 < a0) (hτ : 0 ≤ τ) :
    Tendsto (fun AR => liftSlope a0 τ AR / AR) (𝓝[>] 0) (𝓝 (π / (1 + τ))) := by
  have hne : (0 : ℝ) + a0 * (1 + τ) / π ≠ 0 := by positivity
  have hc : Tendsto (fun AR : ℝ => a0 / (AR + a0 * (1 + τ) / π)) (𝓝[>] 0)
      (𝓝 (a0 / (0 + a0 * (1 + τ) / π))) :=
    ((tendsto_const_nhds (x := a0)).div ((continuous_id.tendsto (0 : ℝ)).add tendsto_const_nhds)
      hne).mono_left nhdsWithin_le_nhds
  have key : a0 / (0 + a0 * (1 + τ) / π) = π / (1 + τ) := by
    have h1 : (1 + τ) ≠ 0 := by positivity
    field_simp
    ring
  rw [key] at hc
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with AR hAR
  have hAR' : (0 : ℝ) < AR := hAR
  have h2 : AR + a0 * (1 + τ) / π ≠ 0 := by positivity
  have h3 : 1 + a0 * (1 + τ) / (π * AR) ≠ 0 := by positivity
  unfold liftSlope
  field_simp

/-! ## Hadamard–Rybczynski drop -/

/-- Terminal speed of a fluid drop, `U = (2/3) g R² Δρ/μ · (μ + μ_p)/(2μ + 3μ_p)`. -/
def hadamard (g R Δρ μ μp : ℝ) : ℝ := (2 / 3) * g * R ^ 2 * Δρ / μ * (μ + μp) / (2 * μ + 3 * μp)

/-- Stokes' terminal speed of a rigid sphere, `2 g R² Δρ/(9 μ)`. -/
def stokesSpeed (g R Δρ μ : ℝ) : ℝ := 2 * g * R ^ 2 * Δρ / (9 * μ)

/-- Inviscid bubble (spec `limits[1]`): for zero inner viscosity the speed is exactly
`g R² Δρ/(3μ)`, which is `3/2` of Stokes' value. -/
theorem hadamard_bubble {g R Δρ μ : ℝ} (hμ : μ ≠ 0) :
    hadamard g R Δρ μ 0 = g * R ^ 2 * Δρ / (3 * μ) ∧
      hadamard g R Δρ μ 0 = 3 / 2 * stokesSpeed g R Δρ μ := by
  unfold hadamard stokesSpeed
  constructor <;> field_simp <;> ring

/-- Rigid sphere (spec `limits[0]`): `U → 2 g R² Δρ/(9μ)` (Stokes' law) as `μ_p → ∞`. -/
theorem hadamard_rigid {g R Δρ μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun μp => hadamard g R Δρ μ μp) atTop (𝓝 (stokesSpeed g R Δρ μ)) := by
  have h0 : Tendsto (fun μp : ℝ => μ / 3 / (2 * μ + 3 * μp)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop three_pos))
  have h1 := ((tendsto_const_nhds (x := (1 / 3 : ℝ))).add h0).const_mul
    ((2 / 3) * g * R ^ 2 * Δρ / μ)
  have key : (2 / 3) * g * R ^ 2 * Δρ / μ * (1 / 3 + 0) = stokesSpeed g R Δρ μ := by
    unfold stokesSpeed
    field_simp
    ring
  rw [key] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with μp hμp
  have h2 : 2 * μ + 3 * μp ≠ 0 := by positivity
  unfold hadamard
  field_simp
  ring

/-- **Bounds.** For non-negative inner viscosity and `g R² Δρ ≥ 0` the drop speed lies between
Stokes' value (rigid sphere) and `3/2` of it (inviscid bubble). -/
theorem hadamard_bounds {g R Δρ μ μp : ℝ} (hμ : 0 < μ) (hμp : 0 ≤ μp) (hd : 0 ≤ g * Δρ) :
    stokesSpeed g R Δρ μ ≤ hadamard g R Δρ μ μp ∧
      hadamard g R Δρ μ μp ≤ 3 / 2 * stokesSpeed g R Δρ μ := by
  have hk : 0 ≤ (2 / 3) * g * R ^ 2 * Δρ / μ := by
    have : 0 ≤ g * Δρ * R ^ 2 := mul_nonneg hd (sq_nonneg R)
    have h3 : (2 / 3) * g * R ^ 2 * Δρ / μ = (2 / 3) * (g * Δρ * R ^ 2) / μ := by ring
    rw [h3]
    positivity
  have hden : 0 < 2 * μ + 3 * μp := by positivity
  have hlo : 1 / 3 ≤ (μ + μp) / (2 * μ + 3 * μp) := by
    rw [le_div_iff₀ hden]
    linarith
  have hhi : (μ + μp) / (2 * μ + 3 * μp) ≤ 1 / 2 := by
    rw [div_le_iff₀ hden]
    linarith
  have e1 : hadamard g R Δρ μ μp =
      (2 / 3) * g * R ^ 2 * Δρ / μ * ((μ + μp) / (2 * μ + 3 * μp)) := by
    unfold hadamard
    ring
  have e2 : stokesSpeed g R Δρ μ = (2 / 3) * g * R ^ 2 * Δρ / μ * (1 / 3) := by
    unfold stokesSpeed
    field_simp
    ring
  rw [e1, e2]
  constructor
  · exact mul_le_mul_of_nonneg_left hlo hk
  · calc (2 / 3) * g * R ^ 2 * Δρ / μ * ((μ + μp) / (2 * μ + 3 * μp))
        ≤ (2 / 3) * g * R ^ 2 * Δρ / μ * (1 / 2) := mul_le_mul_of_nonneg_left hhi hk
      _ = 3 / 2 * ((2 / 3) * g * R ^ 2 * Δρ / μ * (1 / 3)) := by ring

end Stoodfast.Fields.Fluids.VortexAndDropLimits

#print axioms Stoodfast.Fields.Fluids.VortexAndDropLimits.rankine_core
#print axioms Stoodfast.Fields.Fluids.VortexAndDropLimits.rankine_outside
#print axioms Stoodfast.Fields.Fluids.VortexAndDropLimits.rayleighBenard_min
#print axioms Stoodfast.Fields.Fluids.VortexAndDropLimits.rayleighBenard_critical
#print axioms Stoodfast.Fields.Fluids.VortexAndDropLimits.rayleighBenard_longWave
#print axioms Stoodfast.Fields.Fluids.VortexAndDropLimits.lockhartMartinelli_gas
#print axioms Stoodfast.Fields.Fluids.VortexAndDropLimits.liftSlope_smallAspect
#print axioms Stoodfast.Fields.Fluids.VortexAndDropLimits.hadamard_rigid
#print axioms Stoodfast.Fields.Fluids.VortexAndDropLimits.hadamard_bounds
