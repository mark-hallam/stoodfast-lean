/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.ODE.FirstOrderLinear

/-!
# Fields · geophysics · geotherms, ground temperature waves, exposure ages, isotope ratios

Five closed forms that solve a stated differential equation. The uniqueness statements reuse
the library's first-order linear theory (`Stoodfast.Physics.ODE`). Sources: D. L. Turcotte and
G. Schubert, *Geodynamics*, 3rd ed., sections 4.6, 4.8 and 4.14 (to check); D. Lal, *Earth
Planet. Sci. Lett.* 104, 424 (1991) (to check); Lord Rayleigh, *Phil. Mag.* 42, 493 (1896)
(to check).

## Main results

No `sorry`, no new axioms.
* `exposureAge_of_model`: if `N' = P − k N` with `N 0 = 0` and `k = λ + ρ ε/Λ ≠ 0`, the
  spec's age formula `−ln(1 − N k/P)/k` applied to `N t` returns `t`.
* `exposureAge_tendsto`: the age tends to `N/P` as `k → 0` (no decay, no erosion).
* `condGeotherm_zero`, `condGeotherm_hasDerivAt`: the variable-conductivity geotherm has
  `T 0 = T₀` and `T' = (1 + β T)(q₀ − H z)/k₀`, that is the conductive heat flux
  `k₀/(1 + β T) · T'` equals `q₀ − H z`.
* `radGeotherm_zero`, `radGeotherm_hasDerivAt`, `radGeotherm_flux_hasDerivAt`,
  `radGeotherm_surface_flux`, `radGeotherm_flux_tendsto`: the exponential-source geotherm
  solves `k T'' = −A₀ exp(−z/h_r)` with `T 0 = T₀`, surface heat flow `q_m + A₀ h_r` and deep
  heat flow `q_m`.
* `tempWave_heat_equation`: the damped temperature wave solves `∂θ/∂t = κ ∂²θ/∂z²` with
  `δ = √(2κ/ω)`; `tempWave_surface` is the boundary value `ΔT cos(ω t)`.
* `rayleigh_fractionation`: if `dR/df = (α − 1) R/f` for `f > 0` and `R 1 = R₀`, then
  `R f = R₀ f^(α − 1)`.

## Assumptions

Each model equation is a hypothesis: steady one-dimensional heat conduction (Fourier's law)
with the stated conductivity and heat production; constant production, decay and erosion
rates and zero inherited nuclide; a well-mixed reservoir with a constant fractionation factor.

## Not proved

That the Earth obeys these models; the spec limits not listed above (for example the
constant-conductivity limit `β → 0`).
-/

noncomputable section

namespace Stoodfast.Fields.Geophysics.HeatAndDecay

open Real Filter Topology

/-! ## Cosmogenic exposure age with decay and erosion -/

/-- Exposure age from a nuclide concentration `N`, production rate `P`, decay constant `lam`,
rock density `ρ`, erosion rate `ε` and attenuation length `Λ`:
`t = −ln(1 − N (λ + ρ ε/Λ)/P)/(λ + ρ ε/Λ)`. -/
def exposureAge (N P lam ρ ε Λ : ℝ) : ℝ :=
  -log (1 - N * (lam + ρ * ε / Λ) / P) / (lam + ρ * ε / Λ)

/-- **The age formula inverts the build-up law.** If the concentration obeys
`N' = P − (λ + ρ ε/Λ) N` with `N 0 = 0`, then the spec's formula applied to `N t` gives back
`t`. -/
theorem exposureAge_of_model {P lam ρ ε Λ : ℝ} (hk : lam + ρ * ε / Λ ≠ 0) (hP : P ≠ 0)
    {N : ℝ → ℝ} (hN : ∀ t, HasDerivAt N (P - (lam + ρ * ε / Λ) * N t) t) (h0 : N 0 = 0)
    (t : ℝ) : exposureAge (N t) P lam ρ ε Λ = t := by
  set k := lam + ρ * ε / Λ with hkdef
  have hk' : -k ≠ 0 := neg_ne_zero.2 hk
  have h := Stoodfast.Physics.ODE.affine_unique hk' (b := P)
    (fun s => (hN s).congr_deriv (by ring)) 0 t
  rw [h0] at h
  have h1 : 1 - N t * k / P = exp (-k * t) := by
    rw [h]
    field_simp
    ring_nf
  unfold exposureAge
  rw [← hkdef, h1, Real.log_exp]
  field_simp

/-- No decay, no erosion (spec `limits[0]`): as `k = λ + ρ ε/Λ → 0` the age
`−ln(1 − N k/P)/k` tends to the simple exposure age `N/P`. -/
theorem exposureAge_tendsto (N P : ℝ) :
    Tendsto (fun k => -log (1 - N * k / P) / k) (𝓝[≠] 0) (𝓝 (N / P)) := by
  have hd : HasDerivAt (fun k : ℝ => -log (1 - N * k / P)) (N / P) 0 := by
    have h1 : HasDerivAt (fun k : ℝ => 1 - N * k / P) (-(N / P)) 0 := by
      have := (((hasDerivAt_id' (0 : ℝ)).const_mul N).div_const P).const_sub 1
      simpa using this
    have h2 := (h1.log (by norm_num)).neg
    convert h2 using 1
    norm_num
  have hs := hasDerivAt_iff_tendsto_slope.1 hd
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k _
  simp [slope_def_field]

/-! ## Geotherm with temperature-dependent conductivity -/

/-- Steady geotherm with conductivity `k(T) = k₀/(1 + β T)` and uniform heat production `H`:
`T(z) = ((1 + β T₀) exp(β (q₀ z − H z²/2)/k₀) − 1)/β`. -/
def condGeotherm (T0 q0 k0 β H z : ℝ) : ℝ :=
  ((1 + β * T0) * exp (β * (q0 * z - H * z ^ 2 / 2) / k0) - 1) / β

/-- Surface value: `T(0) = T₀`. -/
theorem condGeotherm_zero {β : ℝ} (T0 q0 k0 H : ℝ) (hβ : β ≠ 0) :
    condGeotherm T0 q0 k0 β H 0 = T0 := by
  unfold condGeotherm
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, exp_zero, mul_one]
  field_simp
  ring

/-- **Fourier's law with `k = k₀/(1 + β T)`.** The geotherm satisfies
`T'(z) = (1 + β T(z)) (q₀ − H z)/k₀`: the conductive flux `k₀/(1 + β T) · T'` is `q₀ − H z`,
the surface heat flow less the heat produced above depth `z`. -/
theorem condGeotherm_hasDerivAt {β : ℝ} (T0 q0 k0 H z : ℝ) (hβ : β ≠ 0) :
    HasDerivAt (fun x => condGeotherm T0 q0 k0 β H x)
      ((1 + β * condGeotherm T0 q0 k0 β H z) * (q0 - H * z) / k0) z := by
  have hin : HasDerivAt (fun x : ℝ => β * (q0 * x - H * x ^ 2 / 2) / k0)
      (β * (q0 - H * z) / k0) z := by
    have h1 : HasDerivAt (fun x : ℝ => q0 * x - H * x ^ 2 / 2) (q0 - H * z) z := by
      have := ((hasDerivAt_id' z).const_mul q0).sub
        ((((hasDerivAt_id' z).pow 2).const_mul H).div_const 2)
      convert this using 1
      simp
      ring
    exact (h1.const_mul β).div_const k0
  have h := (((hin.exp).const_mul (1 + β * T0)).sub_const 1).div_const β
  unfold condGeotherm
  convert h using 1
  field_simp
  ring

/-! ## Geotherm with exponentially decaying heat production -/

/-- Steady geotherm with heat production `A₀ exp(−z/h_r)` and basal heat flow `q_m`:
`T(z) = T₀ + q_m z/k + A₀ h_r²/k (1 − exp(−z/h_r))`. -/
def radGeotherm (T0 qm A0 hr k z : ℝ) : ℝ :=
  T0 + qm * z / k + A0 * hr ^ 2 / k * (1 - exp (-z / hr))

/-- Upward conductive heat flow of the exponential-source geotherm,
`q(z) = q_m + A₀ h_r exp(−z/h_r)`. -/
def radFlux (qm A0 hr z : ℝ) : ℝ := qm + A0 * hr * exp (-z / hr)

/-- Surface value: `T(0) = T₀`. -/
theorem radGeotherm_zero (T0 qm A0 hr k : ℝ) : radGeotherm T0 qm A0 hr k 0 = T0 := by
  simp [radGeotherm]

/-- `exp(−z/h_r)` has derivative `−exp(−z/h_r)/h_r`. -/
lemma hasDerivAt_exp_neg_div (hr z : ℝ) :
    HasDerivAt (fun x : ℝ => exp (-x / hr)) (-exp (-z / hr) / hr) z := by
  have h0 : HasDerivAt (fun x : ℝ => -x / hr) (-1 / hr) z := by
    simpa using ((hasDerivAt_id' z).neg).div_const hr
  have h := h0.exp
  convert h using 1
  ring

/-- **Fourier's law.** `k T'(z) = q(z)`: the temperature gradient is `radFlux/k`. -/
theorem radGeotherm_hasDerivAt {k : ℝ} (T0 qm A0 hr z : ℝ) (hk : k ≠ 0) :
    HasDerivAt (fun x => radGeotherm T0 qm A0 hr k x) (radFlux qm A0 hr z / k) z := by
  have h := ((((hasDerivAt_id' z).const_mul qm).div_const k).const_add T0).add
    (((hasDerivAt_exp_neg_div hr z).const_sub 1).const_mul (A0 * hr ^ 2 / k))
  unfold radGeotherm radFlux
  convert h using 1
  field_simp

/-- **Energy balance.** `q'(z) = −A₀ exp(−z/h_r)`: the heat flow falls with depth by exactly
the heat produced, so with Fourier's law `k T'' = −A(z)`. -/
theorem radGeotherm_flux_hasDerivAt {hr : ℝ} (qm A0 z : ℝ) (hhr : hr ≠ 0) :
    HasDerivAt (fun x => radFlux qm A0 hr x) (-(A0 * exp (-z / hr))) z := by
  have h := ((hasDerivAt_exp_neg_div hr z).const_mul (A0 * hr)).const_add qm
  unfold radFlux
  convert h using 1
  field_simp

/-- Surface heat flow: `q(0) = q_m + A₀ h_r`. -/
theorem radGeotherm_surface_flux (qm A0 hr : ℝ) : radFlux qm A0 hr 0 = qm + A0 * hr := by
  simp [radFlux]

/-- Deep heat flow: `q(z) → q_m` as `z → ∞` (for `h_r > 0`). -/
theorem radGeotherm_flux_tendsto {hr : ℝ} (qm A0 : ℝ) (hhr : 0 < hr) :
    Tendsto (fun z => radFlux qm A0 hr z) atTop (𝓝 qm) := by
  have h1 : Tendsto (fun z : ℝ => -z / hr) atTop atBot := by
    have := (tendsto_neg_atTop_atBot.comp tendsto_id).atBot_div_const hhr
    exact this
  have h2 := ((Real.tendsto_exp_atBot.comp h1).const_mul (A0 * hr)).const_add qm
  simpa [radFlux] using h2

/-! ## Periodic surface temperature wave -/

/-- Damped temperature wave with damping depth `d`:
`θ(z, t) = ΔT exp(−z/d) cos(ω t − z/d)`. The spec uses `d = √(2κ/ω)`. -/
def tempWave (DT d ω z t : ℝ) : ℝ := DT * exp (-z / d) * cos (ω * t - z / d)

/-- Surface boundary value (spec `limits[0]`): `θ(0, t) = ΔT cos(ω t)`. -/
theorem tempWave_surface (DT d ω t : ℝ) : tempWave DT d ω 0 t = DT * cos (ω * t) := by
  simp [tempWave]

/-- Time derivative: `∂θ/∂t = −ΔT ω exp(−z/d) sin(ω t − z/d)`. -/
theorem tempWave_hasDerivAt_time (DT d ω z t : ℝ) :
    HasDerivAt (fun s => tempWave DT d ω z s)
      (-(DT * ω * exp (-z / d) * sin (ω * t - z / d))) t := by
  have h := ((((hasDerivAt_id' t).const_mul ω).sub_const (z / d)).cos).const_mul
    (DT * exp (-z / d))
  unfold tempWave
  convert h using 1
  ring

/-- `x ↦ ω t − x/d` has derivative `−1/d`. -/
lemma hasDerivAt_phase (d ω t z : ℝ) :
    HasDerivAt (fun x : ℝ => ω * t - x / d) (-(1 / d)) z := by
  have h := ((hasDerivAt_id' z).div_const d).const_sub (ω * t)
  simpa using h

/-- Depth derivative: `∂θ/∂z = (ΔT/d) exp(−z/d) (sin(ω t − z/d) − cos(ω t − z/d))`. -/
theorem tempWave_hasDerivAt_depth (DT d ω z t : ℝ) :
    HasDerivAt (fun x => tempWave DT d ω x t)
      (DT / d * exp (-z / d) * (sin (ω * t - z / d) - cos (ω * t - z / d))) z := by
  have h := ((hasDerivAt_exp_neg_div d z).mul (hasDerivAt_phase d ω t z).cos).const_mul DT
  unfold tempWave
  simp only [mul_assoc]
  convert h using 1
  ring

/-- Second depth derivative: the derivative of `∂θ/∂z` is
`−(2ΔT/d²) exp(−z/d) sin(ω t − z/d)`. -/
theorem tempWave_hasDerivAt_depth_depth (DT d ω z t : ℝ) :
    HasDerivAt (fun x => DT / d * exp (-x / d) * (sin (ω * t - x / d) - cos (ω * t - x / d)))
      (-(2 * DT / d ^ 2 * exp (-z / d) * sin (ω * t - z / d))) z := by
  have h := ((hasDerivAt_exp_neg_div d z).mul
    ((hasDerivAt_phase d ω t z).sin.sub (hasDerivAt_phase d ω t z).cos)).const_mul (DT / d)
  simp only [mul_assoc]
  convert h using 1
  simp only [Pi.sub_apply]
  ring

/-- **The wave solves the heat equation.** With damping depth `d = √(2κ/ω)` (and `κ, ω > 0`)
the time derivative of `θ` equals `κ` times its second depth derivative. -/
theorem tempWave_heat_equation {κ ω : ℝ} (DT z t : ℝ) (hκ : 0 < κ) (hω : 0 < ω) :
    -(DT * ω * exp (-z / √(2 * κ / ω)) * sin (ω * t - z / √(2 * κ / ω))) =
      κ * -(2 * DT / √(2 * κ / ω) ^ 2 * exp (-z / √(2 * κ / ω)) *
        sin (ω * t - z / √(2 * κ / ω))) := by
  rw [Real.sq_sqrt (by positivity)]
  field_simp

/-! ## Rayleigh isotope fractionation -/

/-- **Rayleigh fractionation.** If the isotope ratio `R` of the remaining reservoir obeys
`dR/df = (α − 1) R/f` for every remaining fraction `f > 0`, and `R 1 = R₀`, then
`R f = R₀ f^(α − 1)`. -/
theorem rayleigh_fractionation {α R0 : ℝ} {R : ℝ → ℝ}
    (hR : ∀ f, 0 < f → HasDerivAt R ((α - 1) / f * R f) f) (h1 : R 1 = R0) {f : ℝ}
    (hf : 0 < f) : R f = R0 * f ^ (α - 1) := by
  have hG : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun x => (α - 1) * log x) ((α - 1) / x) x := by
    intro x hx
    have := (Real.hasDerivAt_log (ne_of_gt hx)).const_mul (α - 1)
    rwa [← div_eq_mul_inv] at this
  have h := Stoodfast.Physics.ODE.eq_mul_exp_of_hasDerivAt_on isOpen_Ioi
    (convex_Ioi (0 : ℝ)).isPreconnected hG (fun x hx => hR x hx)
    (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 hf)
  rw [h, h1, Real.log_one, mul_zero, sub_zero, Real.rpow_def_of_pos hf, mul_comm (α - 1)]

end Stoodfast.Fields.Geophysics.HeatAndDecay

end

#print axioms Stoodfast.Fields.Geophysics.HeatAndDecay.exposureAge_of_model
#print axioms Stoodfast.Fields.Geophysics.HeatAndDecay.exposureAge_tendsto
#print axioms Stoodfast.Fields.Geophysics.HeatAndDecay.condGeotherm_hasDerivAt
#print axioms Stoodfast.Fields.Geophysics.HeatAndDecay.radGeotherm_hasDerivAt
#print axioms Stoodfast.Fields.Geophysics.HeatAndDecay.radGeotherm_flux_hasDerivAt
#print axioms Stoodfast.Fields.Geophysics.HeatAndDecay.tempWave_hasDerivAt_depth_depth
#print axioms Stoodfast.Fields.Geophysics.HeatAndDecay.tempWave_heat_equation
#print axioms Stoodfast.Fields.Geophysics.HeatAndDecay.rayleigh_fractionation
