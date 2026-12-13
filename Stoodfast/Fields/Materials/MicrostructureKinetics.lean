/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.ODE.FirstOrderLinear

/-!
# Fields · materials · solidification, transformation and work-hardening kinetics

Four closed forms of physical metallurgy, each tied to the first-order differential equation
it comes from (the general theory is in `Stoodfast.Physics.ODE`).

* Scheil–Gulliver segregation `C_s = k C₀ (1 − f_s)^(k−1)` (spec
  `scheil-gulliver-solidification`).
* Brody–Flemings microsegregation `C_s = C₀ k (1 − (1 − 2αk) f_s)^((k−1)/(1−2αk))` (spec
  `brody-flemings-microsegregation`).
* Johnson–Mehl–Avrami–Kolmogorov transformed fraction `X = 1 − exp(−(t/τ)^n)` (spec
  `jmak-avrami-transformed-fraction`).
* Kocks–Mecking dislocation density
  `ρ = (k₁/k₂ + (√ρ₀ − k₁/k₂) exp(−k₂ ε/2))²` (spec `kocks-mecking-dislocation-evolution`).

## Main results

No `sorry`, no new axioms.
* `liquid_eq_of_balance`, `scheil_of_balance`: the Scheil solute balance
  `(1 − f) C_L' = (1 − k) C_L` with `C_L(0) = C₀` forces `C_L = C₀ (1 − f)^(k−1)`, so the solid
  forming at the interface has the spec's composition `k C_L`.
* `scheil_zero`, `scheil_k_one`, `scheil_hasDerivAt_zero`: the spec's three limits (first
  solid `k C₀`; no segregation at `k = 1`; first-order slope `k C₀ (1 − k)` at `f_s = 0`).
* `brodyFlemings_alpha_zero`, `brodyFlemings_lever`, `brodyFlemings_zero`: at `α = 0` the
  formula is Scheil's, at `α = 1/2` it is the lever rule `C₀ k/(1 − (1 − k) f_s)`, at
  `f_s = 0` it is `C₀ k`.
* `jmak_n_one`, `jmak_tendsto_atTop`, `jmak_div_tendsto_zero`: first-order kinetics at
  `n = 1`; `X → 1` as `t → ∞`; `X/(t/τ)^n → 1` as `t → 0⁺`.
* `kmRoot_unique`, `kocksMecking_of_evolution`: the evolution law `s' = (k₁ − k₂ s)/2` for
  `s = √ρ` with `s(0) = √ρ₀` forces the spec's formula; `kocksMecking_hasDerivAt`: the formula
  solves `ρ' = k₁ √ρ − k₂ ρ` (written with the bracket `s` in place of `√ρ`);
  `kocksMecking_tendsto_atTop`: saturation at `(k₁/k₂)²`.

## Assumptions

Scheil: complete mixing in the liquid, no diffusion in the solid, constant partition
coefficient `k`, local equilibrium at the interface (the balance equation is a hypothesis).
Brody–Flemings and JMAK are taken as definitions. Kocks–Mecking: the storage and recovery
law `dρ/dε = k₁ √ρ − k₂ ρ` in the form for `s = √ρ` (a hypothesis).

## Not proved

The Brody–Flemings back-diffusion balance; the JMAK extended-volume argument; the
Kocks–Mecking limit `k₂ → 0`; that any real alloy follows these models.
-/

noncomputable section

namespace Stoodfast.Fields.Materials.MicrostructureKinetics

open Real Filter Topology Set

/-! ## Scheil–Gulliver -/

/-- Scheil–Gulliver composition of the solid forming at solid fraction `fs`:
`k C₀ (1 − fs)^(k−1)`. -/
def scheil (k C0 fs : ℝ) : ℝ := k * C0 * (1 - fs) ^ (k - 1)

/-- **The Scheil liquid composition from the solute balance.** If the liquid composition obeys
`C_L'(f) = (1 − k)/(1 − f) · C_L(f)` for all `f < 1` and `C_L(0) = C₀`, then
`C_L(f) = C₀ (1 − f)^(k−1)`. -/
theorem liquid_eq_of_balance {k C0 : ℝ} {CL : ℝ → ℝ}
    (hCL : ∀ f < 1, HasDerivAt CL ((1 - k) / (1 - f) * CL f) f) (h0 : CL 0 = C0)
    {f : ℝ} (hf : f < 1) : CL f = C0 * (1 - f) ^ (k - 1) := by
  have hG : ∀ x ∈ Iio (1 : ℝ),
      HasDerivAt (fun x => (k - 1) * log (1 - x)) ((1 - k) / (1 - x)) x := by
    intro x hx
    have hx' : (1 - x) ≠ 0 := by have := mem_Iio.mp hx; linarith
    have h := (((hasDerivAt_id' x).const_sub 1).log hx').const_mul (k - 1)
    convert h using 1
    field_simp
    ring
  have h := Stoodfast.Physics.ODE.eq_mul_exp_of_hasDerivAt_on isOpen_Iio isPreconnected_Iio hG
    (fun x hx => hCL x hx) (x₀ := 0) (x := f) (by simp) hf
  rw [h, h0]
  simp only [sub_zero, log_one, mul_zero]
  rw [rpow_def_of_pos (by linarith), mul_comm (log (1 - f))]

/-- **Scheil–Gulliver, derived.** Under the Scheil balance the solid forming at the interface,
`k C_L`, has the spec's composition. -/
theorem scheil_of_balance {k C0 : ℝ} {CL : ℝ → ℝ}
    (hCL : ∀ f < 1, HasDerivAt CL ((1 - k) / (1 - f) * CL f) f) (h0 : CL 0 = C0)
    {f : ℝ} (hf : f < 1) : k * CL f = scheil k C0 f := by
  rw [liquid_eq_of_balance hCL h0 hf, scheil]
  ring

/-- First solid to form (spec `limits[0]`): at `fs = 0` the composition is `k C₀`. -/
theorem scheil_zero (k C0 : ℝ) : scheil k C0 0 = k * C0 := by
  simp [scheil]

/-- No segregation (spec `limits[1]`): at `k = 1` the composition is `C₀` at every `fs`. -/
theorem scheil_k_one (C0 fs : ℝ) : scheil 1 C0 fs = C0 := by
  simp [scheil]

/-- Early solidification (spec `limits[2]`): the slope at `fs = 0` is `k C₀ (1 − k)`, so to
first order `C_s = k C₀ (1 + (1 − k) fs)`. -/
theorem scheil_hasDerivAt_zero (k C0 : ℝ) :
    HasDerivAt (fun fs => scheil k C0 fs) (k * C0 * (1 - k)) 0 := by
  have h1 : HasDerivAt (fun f : ℝ => 1 - f) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).const_sub 1
  have h := (h1.rpow_const (p := k - 1) (Or.inl (by norm_num))).const_mul (k * C0)
  simp only [scheil]
  convert h using 1
  simp only [sub_zero, one_rpow, mul_one]
  ring

/-! ## Brody–Flemings -/

/-- Brody–Flemings solid composition `C₀ k (1 − (1 − 2αk) fs)^((k−1)/(1−2αk))`. -/
def brodyFlemings (C0 k α fs : ℝ) : ℝ :=
  C0 * k * (1 - (1 - 2 * α * k) * fs) ^ ((k - 1) / (1 - 2 * α * k))

/-- No solid-state diffusion (spec `limits[0]`): at `α = 0` the formula is Scheil's. -/
theorem brodyFlemings_alpha_zero (C0 k fs : ℝ) :
    brodyFlemings C0 k 0 fs = scheil k C0 fs := by
  simp only [brodyFlemings, scheil, mul_zero, zero_mul, sub_zero, div_one, one_mul]
  ring

/-- Full back-diffusion (spec `limits[1]`): at `α = 1/2` the formula is the lever rule. -/
theorem brodyFlemings_lever {k : ℝ} (hk : k ≠ 1) (C0 fs : ℝ) :
    brodyFlemings C0 k (1 / 2) fs = C0 * k / (1 - (1 - k) * fs) := by
  have h1 : (1 - 2 * (1 / 2 : ℝ) * k) = 1 - k := by ring
  have h2 : (k - 1) / (1 - k) = -1 := by
    have h : (1 - k) ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
    rw [div_eq_iff h]
    ring
  rw [brodyFlemings, h1, h2, rpow_neg_one, div_eq_mul_inv]

/-- Onset of solidification (spec `limits[2]`): at `fs = 0` the composition is `C₀ k`. -/
theorem brodyFlemings_zero (C0 k α : ℝ) : brodyFlemings C0 k α 0 = C0 * k := by
  simp [brodyFlemings]

/-! ## Johnson–Mehl–Avrami–Kolmogorov -/

/-- JMAK transformed fraction `1 − exp(−(t/τ)^n)`. -/
def jmak (τ n t : ℝ) : ℝ := 1 - exp (-(t / τ) ^ n)

/-- `(1 − e^{−u})/u → 1` as `u → 0`, `u ≠ 0`. -/
lemma one_sub_exp_neg_div_tendsto :
    Tendsto (fun u : ℝ => (1 - exp (-u)) / u) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun u : ℝ => 1 - exp (-u)) 1 0 := by
    have h := ((hasDerivAt_neg' (0 : ℝ)).exp).const_sub 1
    simpa using h
  have h := hd.tendsto_slope_zero
  simp only [zero_add, neg_zero, exp_zero, sub_self, sub_zero, smul_eq_mul] at h
  refine h.congr (fun u => ?_)
  rw [div_eq_inv_mul]

/-- First-order kinetics (spec `limits[2]`): at `n = 1`, `X = 1 − exp(−t/τ)`. -/
theorem jmak_n_one (τ t : ℝ) : jmak τ 1 t = 1 - exp (-(t / τ)) := by
  simp [jmak]

/-- Late times (spec `limits[1]`): `X → 1` as `t → ∞`. -/
theorem jmak_tendsto_atTop {τ n : ℝ} (hτ : 0 < τ) (hn : 0 < n) :
    Tendsto (jmak τ n) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ => t / τ) atTop atTop := tendsto_id.atTop_div_const hτ
  have h2 : Tendsto (fun t : ℝ => (t / τ) ^ n) atTop atTop := (tendsto_rpow_atTop hn).comp h1
  have h3 : Tendsto (fun t : ℝ => exp (-(t / τ) ^ n)) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp h2
  have h4 := (tendsto_const_nhds (x := (1 : ℝ))).sub h3
  rw [sub_zero] at h4
  exact h4

/-- Early times (spec `limits[0]`): `X/(t/τ)^n → 1` as `t → 0⁺`. -/
theorem jmak_div_tendsto_zero {τ n : ℝ} (hτ : 0 < τ) (hn : 0 < n) :
    Tendsto (fun t => jmak τ n t / (t / τ) ^ n) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous (fun t : ℝ => (t / τ) ^ n) :=
    (Real.continuous_rpow_const hn.le).comp (continuous_id.div_const τ)
  have h0 : Tendsto (fun t : ℝ => (t / τ) ^ n) (𝓝[>] 0) (𝓝 0) := by
    have := hc.tendsto 0
    simp only [zero_div, zero_rpow hn.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun t : ℝ => (t / τ) ^ n) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0, by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (rpow_pos_of_pos (div_pos ht hτ) n).ne'⟩
  exact one_sub_exp_neg_div_tendsto.comp h1

/-! ## Kocks–Mecking -/

/-- The bracket of the Kocks–Mecking formula (the square root of the dislocation density):
`k₁/k₂ + (√ρ₀ − k₁/k₂) exp(−k₂ ε/2)`. -/
def kmRoot (k1 k2 ρ0 ε : ℝ) : ℝ := k1 / k2 + (√ρ0 - k1 / k2) * exp (-k2 * ε / 2)

/-- Kocks–Mecking dislocation density `(k₁/k₂ + (√ρ₀ − k₁/k₂) exp(−k₂ ε/2))²`. -/
def kocksMecking (k1 k2 ρ0 ε : ℝ) : ℝ := kmRoot k1 k2 ρ0 ε ^ 2

/-- **Uniqueness.** If `s` obeys `s' = (k₁ − k₂ s)/2` and `s(0) = √ρ₀`, then `s` is the
Kocks–Mecking bracket. A corollary of the general relaxation law. -/
theorem kmRoot_unique {k1 k2 ρ0 : ℝ} (hk2 : k2 ≠ 0) {s : ℝ → ℝ}
    (hs : ∀ ε, HasDerivAt s ((k1 - k2 * s ε) / 2) ε) (h0 : s 0 = √ρ0) (ε : ℝ) :
    s ε = kmRoot k1 k2 ρ0 ε := by
  have hτ : (2 / k2) ≠ 0 := div_ne_zero two_ne_zero hk2
  have h := Stoodfast.Physics.ODE.relaxation_unique hτ (yinf := k1 / k2)
    (fun t => (hs t).congr_deriv (by field_simp)) 0 ε
  rw [h, h0, kmRoot]
  congr 3
  rw [sub_zero]
  field_simp

/-- **Kocks–Mecking, derived.** If `s = √ρ` obeys `s' = (k₁ − k₂ s)/2` with `s(0) = √ρ₀`,
the density `s²` is the spec's formula. -/
theorem kocksMecking_of_evolution {k1 k2 ρ0 : ℝ} (hk2 : k2 ≠ 0) {s : ℝ → ℝ}
    (hs : ∀ ε, HasDerivAt s ((k1 - k2 * s ε) / 2) ε) (h0 : s 0 = √ρ0) (ε : ℝ) :
    s ε ^ 2 = kocksMecking k1 k2 ρ0 ε := by
  rw [kocksMecking, kmRoot_unique hk2 hs h0 ε]

/-- The bracket solves `s' = (k₁ − k₂ s)/2`. -/
theorem kmRoot_hasDerivAt {k2 : ℝ} (hk2 : k2 ≠ 0) (k1 ρ0 ε : ℝ) :
    HasDerivAt (fun x => kmRoot k1 k2 ρ0 x) ((k1 - k2 * kmRoot k1 k2 ρ0 ε) / 2) ε := by
  have hl : HasDerivAt (fun x : ℝ => -k2 * x / 2) (-k2 / 2) ε := by
    simpa using ((hasDerivAt_id' ε).const_mul (-k2)).div_const 2
  have h := ((hl.exp).const_mul (√ρ0 - k1 / k2)).const_add (k1 / k2)
  simp only [kmRoot]
  convert h using 1
  field_simp
  ring

/-- **The formula solves the evolution law** `ρ' = k₁ s − k₂ s²`, where `s` is the bracket
(equal to `√ρ` whenever the bracket is non-negative). -/
theorem kocksMecking_hasDerivAt {k2 : ℝ} (hk2 : k2 ≠ 0) (k1 ρ0 ε : ℝ) :
    HasDerivAt (fun x => kocksMecking k1 k2 ρ0 x)
      (k1 * kmRoot k1 k2 ρ0 ε - k2 * kmRoot k1 k2 ρ0 ε ^ 2) ε := by
  have h := (kmRoot_hasDerivAt hk2 k1 ρ0 ε).pow 2
  simp only [kocksMecking]
  convert h using 1
  norm_num
  ring

/-- Saturation (spec `limits[0]`): `ρ → (k₁/k₂)²` as `ε → ∞`. -/
theorem kocksMecking_tendsto_atTop {k2 : ℝ} (hk2 : 0 < k2) (k1 ρ0 : ℝ) :
    Tendsto (kocksMecking k1 k2 ρ0) atTop (𝓝 ((k1 / k2) ^ 2)) := by
  have h1 : Tendsto (fun ε : ℝ => k2 * ε / 2) atTop atTop :=
    (tendsto_id.const_mul_atTop hk2).atTop_div_const two_pos
  have h2 : Tendsto (fun ε : ℝ => exp (-k2 * ε / 2)) atTop (𝓝 0) := by
    refine (tendsto_exp_neg_atTop_nhds_zero.comp h1).congr (fun ε => ?_)
    simp only [Function.comp_apply]
    congr 1
    ring
  have h3 := ((h2.const_mul (√ρ0 - k1 / k2)).const_add (k1 / k2)).pow 2
  simp only [mul_zero, add_zero] at h3
  exact h3

end Stoodfast.Fields.Materials.MicrostructureKinetics

#print axioms Stoodfast.Fields.Materials.MicrostructureKinetics.scheil_of_balance
#print axioms Stoodfast.Fields.Materials.MicrostructureKinetics.scheil_hasDerivAt_zero
#print axioms Stoodfast.Fields.Materials.MicrostructureKinetics.brodyFlemings_lever
#print axioms Stoodfast.Fields.Materials.MicrostructureKinetics.jmak_tendsto_atTop
#print axioms Stoodfast.Fields.Materials.MicrostructureKinetics.jmak_div_tendsto_zero
#print axioms Stoodfast.Fields.Materials.MicrostructureKinetics.kocksMecking_of_evolution
#print axioms Stoodfast.Fields.Materials.MicrostructureKinetics.kocksMecking_hasDerivAt
#print axioms Stoodfast.Fields.Materials.MicrostructureKinetics.kocksMecking_tendsto_atTop
