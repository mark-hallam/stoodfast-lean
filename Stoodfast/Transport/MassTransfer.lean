/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Constants

/-!
# Transport layer · diffusion and kinetic-theory transport coefficients

Specs linked (Nullius ledger library, `transport/`):

* `stefan-tube-evaporation` — **derived.** Steady evaporation of species A through a column
  of stagnant gas B. The model (R. B. Bird, W. E. Stewart and E. N. Lightfoot, *Transport
  Phenomena*, 2nd ed., Wiley 2002, §18.2; J. Stefan 1873): ideal gas of total molar
  concentration `c = P/(RT)`; B stagnant, so the molar flux of A is
  `N_A = −(c D/(1 − y)) dy/dz` (Fick's law with the bulk-flow term), and `N_A` is constant
  along the column (steady state, no reaction). Lean proves that any such mole-fraction
  profile with `y(0) = y₁`, `y(L) = y₂` forces the spec's flux
  `N_A = P D/(R T L) · ln((1 − y₂)/(1 − y₁))`, and proves the dilute (Fick) limit.
* `chapman-enskog-gas-viscosity`, `chapman-enskog-gas-diffusivity` — **limits.** The
  hard-sphere forms stated in the specs are proved equal to the general expressions at unit
  collision integral. The Chapman–Enskog solution of the Boltzmann equation itself is NOT
  derived (it needs the linearised Boltzmann collision operator).
* `renkin-hindered-pore-diffusion` — **identity + limit.** The spec's integral is evaluated,
  `∫₀^{1−λ} 2b db = (1 − λ)²` (the steric partition coefficient of a sphere in a cylinder),
  and the small-solute limit is proved as first-order agreement at `λ = 0`. The polynomial
  wall-drag factor is an empirical fit (Renkin 1954 / Bungay–Brenner type): not derived.

## Main results

* `stefan_flux`: any Stefan-tube profile with `y(0) = y₁`, `y(L) = y₂` carries the flux
  `N = P D/(R T L) · ln((1 − y₂)/(1 − y₁))`.
* `stefan_dilute_limit`: as both end mole fractions scale to `0`, the exact flux divided by
  Fick's flux tends to 1.
* `viscosity_hard_sphere`: the Chapman–Enskog viscosity at unit collision integral is the
  hard-sphere form.
* `diffusivity_hard_sphere`: the Chapman–Enskog diffusivity at unit collision integral is
  `3/(8 n σ²) · √(k_BT/(2π μ))` with `n = p/(k_B T)`.
* `partition_integral`: `∫₀^{1−λ} 2b db = (1 − λ)²`.
* `hindrance_small_solute`: the hindrance factor and `1 − 4.10444 λ` agree to first order at
  `λ = 0`.
-/

noncomputable section

namespace Stoodfast.Transport.MassTransfer

open Real Filter Topology Set

/-! ## Stefan tube -/

/-- **Stefan-tube model** (Bird, Stewart & Lightfoot 2002, §18.2). On `[0, L]` the mole
fraction `y` of the evaporating species stays below 1, and the constant molar flux `N`
satisfies `N = −(c D/(1 − y)) dy/dz` with `c = P/(RT)`. -/
def StefanModel (P R T D L N : ℝ) (y : ℝ → ℝ) : Prop :=
  (∀ z ∈ Icc 0 L, y z < 1) ∧
  ∀ z ∈ Icc 0 L, HasDerivAt y (-(N * (1 - y z)) / (P / (R * T) * D)) z

/-- **Stefan-tube flux, spec `stefan-tube-evaporation`.** Any profile obeying the model with
`y(0) = y₁` and `y(L) = y₂` carries the flux `N = P D/(R T L) · ln((1 − y₂)/(1 − y₁))`. -/
theorem stefan_flux (P R T D L N y₁ y₂ : ℝ) (y : ℝ → ℝ) (hP : 0 < P) (hR : 0 < R)
    (hT : 0 < T) (hD : 0 < D) (hL : 0 < L) (h : StefanModel P R T D L N y)
    (h0 : y 0 = y₁) (hLv : y L = y₂) :
    N = P * D / (R * T * L) * log ((1 - y₂) / (1 - y₁)) := by
  obtain ⟨hlt, hd⟩ := h
  set c := P / (R * T) * D with hc
  have hcpos : 0 < c := by positivity
  -- g(z) = ln(1 − y(z)) has constant derivative N/c
  have hg : ∀ z ∈ Icc 0 L, HasDerivAt (fun z => log (1 - y z)) (N / c) z := by
    intro z hz
    have h1 : HasDerivAt (fun z => 1 - y z) (0 - (-(N * (1 - y z)) / c)) z :=
      (hasDerivAt_const z 1).sub (hd z hz)
    have hne : 1 - y z ≠ 0 := by linarith [hlt z hz]
    have h2 := h1.log hne
    convert h2 using 1
    field_simp
    ring
  -- mean value: g(L) − g(0) = (N/c) L
  have hcont : ContinuousOn (fun z => log (1 - y z)) (Icc 0 L) :=
    fun z hz => (hg z hz).continuousAt.continuousWithinAt
  have hdiff : ∀ z ∈ Ioo 0 L, HasDerivAt (fun z => log (1 - y z)) (N / c) z :=
    fun z hz => hg z (Ioo_subset_Icc_self hz)
  obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope (fun z => log (1 - y z))
    (fun _ => N / c) hL hcont hdiff
  have hmv : log (1 - y₂) - log (1 - y₁) = N / c * L := by
    rw [← h0, ← hLv]; field_simp at hξ ⊢; linarith
  have h1 : 0 < 1 - y₁ := by rw [← h0]; linarith [hlt 0 ⟨le_refl _, hL.le⟩]
  have h2 : 0 < 1 - y₂ := by rw [← hLv]; linarith [hlt L ⟨hL.le, le_refl _⟩]
  rw [log_div h2.ne' h1.ne', hmv, hc]
  field_simp

/-- Fick-law flux for the same column, `P D (y₁ − y₂)/(R T L)`. -/
def fickFlux (P R T D L y₁ y₂ : ℝ) : ℝ := P * D * (y₁ - y₂) / (R * T * L)

/-- Exact Stefan flux as a function of the end mole fractions. -/
def stefanFlux (P R T D L y₁ y₂ : ℝ) : ℝ := P * D / (R * T * L) * log ((1 - y₂) / (1 - y₁))

/-- **Dilute limit (Fick's law).** Scale both end mole fractions by `ε` (with `y₁ ≠ y₂`):
as `ε → 0` the exact flux divided by Fick's flux tends to 1. -/
theorem stefan_dilute_limit (P R T D L a b : ℝ) (hP : 0 < P) (hR : 0 < R) (hT : 0 < T)
    (hD : 0 < D) (hL : 0 < L) (hab : a ≠ b) :
    Tendsto (fun ε => stefanFlux P R T D L (ε * a) (ε * b) / fickFlux P R T D L (ε * a) (ε * b))
      (𝓝[≠] 0) (𝓝 1) := by
  -- log((1 − εb)/(1 − εa)) / (ε (a − b)) → 1 : derivative of the log at ε = 0
  set g : ℝ → ℝ := fun ε => log (1 - ε * b) - log (1 - ε * a)
  have hg : HasDerivAt g (a - b) 0 := by
    have h1 : HasDerivAt (fun ε => 1 - ε * b) (0 - 1 * b) 0 :=
      (hasDerivAt_const _ _).sub ((hasDerivAt_id 0).mul_const b)
    have h2 : HasDerivAt (fun ε => 1 - ε * a) (0 - 1 * a) 0 :=
      (hasDerivAt_const _ _).sub ((hasDerivAt_id 0).mul_const a)
    have := (h1.log (by simp)).sub (h2.log (by simp))
    convert this using 1; simp; ring
  have hslope := hg.tendsto_slope_zero
  simp only [g, zero_mul, sub_zero, log_one, zero_add, smul_eq_mul] at hslope
  have hlim : Tendsto (fun ε => ε⁻¹ * (log (1 - ε * b) - log (1 - ε * a)) / (a - b))
      (𝓝[≠] 0) (𝓝 1) := by
    have := hslope.div_const (a - b)
    rwa [div_self (sub_ne_zero.mpr hab)] at this
  refine hlim.congr' ?_
  have hev : ∀ᶠ ε in 𝓝[≠] (0:ℝ), 0 < 1 - ε * a ∧ 0 < 1 - ε * b := by
    have hc : ContinuousAt (fun ε : ℝ => (1 - ε * a, 1 - ε * b)) 0 := by fun_prop
    have hpos : ∀ᶠ ε in 𝓝 (0:ℝ), 0 < 1 - ε * a ∧ 0 < 1 - ε * b := by
      have ha : ∀ᶠ ε in 𝓝 (0:ℝ), 0 < 1 - ε * a :=
        (continuous_const.sub (continuous_id.mul continuous_const)).continuousAt.eventually
          (lt_mem_nhds (by simp : (0:ℝ) < 1 - 0 * a))
      have hb : ∀ᶠ ε in 𝓝 (0:ℝ), 0 < 1 - ε * b :=
        (continuous_const.sub (continuous_id.mul continuous_const)).continuousAt.eventually
          (lt_mem_nhds (by simp : (0:ℝ) < 1 - 0 * b))
      exact ha.and hb
    exact nhdsWithin_le_nhds hpos
  filter_upwards [hev, self_mem_nhdsWithin] with ε ⟨ha, hb⟩ hε
  have hε' : ε ≠ 0 := hε
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  simp only [stefanFlux, fickFlux]
  rw [log_div hb.ne' ha.ne']
  field_simp

/-! ## Chapman–Enskog transport coefficients: hard-sphere forms -/

/-- Spec `chapman-enskog-gas-viscosity`, hard-sphere limit (`Ω₂₂* = 1`): the general
expression reduces to `5/16 · √(π (M/N_A) k_B T)/(π σ²)`. -/
theorem viscosity_hard_sphere (M NA kB T σ : ℝ) :
    5 / 16 * √(π * (M / NA) * kB * T) / (π * σ ^ 2 * 1) =
      5 / 16 * √(π * (M / NA) * kB * T) / (π * σ ^ 2) := by
  rw [mul_one]

/-- Spec `chapman-enskog-gas-diffusivity`, hard-sphere limit (`Ω_D = 1`): with number
density `n = p/(k_B T)`,
`(3/16) √(2π (k_BT)³/μ)/(p π σ²) = 3/(8 n σ²) · √(k_BT/(2π μ))`. -/
theorem diffusivity_hard_sphere (kB T p μ σ : ℝ) (hkB : 0 < kB) (hT : 0 < T) (hp : 0 < p)
    (hμ : 0 < μ) (hσ : 0 < σ) :
    (3 / 16) * √(2 * π * (kB * T) ^ 3 / μ) / (p * π * σ ^ 2 * 1) =
      3 / (8 * (p / (kB * T)) * σ ^ 2) * √(kB * T / (2 * π * μ)) := by
  have hx : 0 < kB * T := by positivity
  have hs : √(2 * π * (kB * T) ^ 3 / μ) = 2 * π * (kB * T) * √(kB * T / (2 * π * μ)) := by
    rw [show 2 * π * (kB * T) ^ 3 / μ = (2 * π * (kB * T)) ^ 2 * (kB * T / (2 * π * μ)) by
      field_simp]
    rw [sqrt_mul (by positivity), sqrt_sq (by positivity)]
  rw [hs]
  field_simp
  norm_num

/-! ## Renkin hindered diffusion -/

/-- Spec `renkin-hindered-pore-diffusion`: the hindrance factor, with the spec's integral. -/
def hindrance (lam : ℝ) : ℝ :=
  (∫ b in (0:ℝ)..(1 - lam), 2 * b) *
    (1 - 2.10444 * lam + 2.08877 * lam ^ 3 - 0.94813 * lam ^ 5 - 1.372 * lam ^ 6
      + 3.87 * lam ^ 8 - 4.19 * lam ^ 10)

/-- The spec's integral is the steric partition coefficient `(1 − λ)²` (Ferry 1936). -/
theorem partition_integral (lam : ℝ) : (∫ b in (0:ℝ)..(1 - lam), 2 * b) = (1 - lam) ^ 2 := by
  rw [intervalIntegral.integral_const_mul, integral_id]; ring

/-- **Small-solute limit, spec `renkin-hindered-pore-diffusion`.** The hindrance factor and
the spec's limiting form `1 − 4.10444 λ` agree at `λ = 0` to first order: same value and
same slope. -/
theorem hindrance_small_solute :
    hindrance 0 = 1 ∧ HasDerivAt hindrance (-4.10444) 0 := by
  have hfun : hindrance = fun lam => (1 - lam) ^ 2 *
      (1 - 2.10444 * lam + 2.08877 * lam ^ 3 - 0.94813 * lam ^ 5 - 1.372 * lam ^ 6
        + 3.87 * lam ^ 8 - 4.19 * lam ^ 10) := by
    funext lam; rw [hindrance, partition_integral]
  refine ⟨by rw [hfun]; norm_num, ?_⟩
  rw [hfun]
  have h := ((((hasDerivAt_id (0:ℝ)).const_sub 1).pow 2).mul
    (((((((((hasDerivAt_const (0:ℝ) (1:ℝ)).sub ((hasDerivAt_id 0).const_mul 2.10444)).add
      (((hasDerivAt_id 0).pow 3).const_mul 2.08877)).sub
      (((hasDerivAt_id 0).pow 5).const_mul 0.94813)).sub
      (((hasDerivAt_id 0).pow 6).const_mul 1.372)).add
      (((hasDerivAt_id 0).pow 8).const_mul 3.87)).sub
      (((hasDerivAt_id 0).pow 10).const_mul 4.19)))))
  convert h using 1
  · funext x; simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply, id]
  · norm_num

end Stoodfast.Transport.MassTransfer

end

#print axioms Stoodfast.Transport.MassTransfer.stefan_flux
#print axioms Stoodfast.Transport.MassTransfer.stefan_dilute_limit
#print axioms Stoodfast.Transport.MassTransfer.diffusivity_hard_sphere
#print axioms Stoodfast.Transport.MassTransfer.hindrance_small_solute
