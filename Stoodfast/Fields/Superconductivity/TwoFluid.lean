/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · superconductivity · two-fluid laws and simple interpolation formulas

Six closed forms from the phenomenology of superconductors (M. Tinkham, *Introduction to
Superconductivity*, 2nd ed., chapters 1 to 5, to check), each taken as a definition, with its
stated limits or its defining relation proved.

## Main results

No `sorry`, no new axioms.
* `gorterCasimir_zero`, `gorterCasimir_near_Tc`: the superfluid fraction `1 − (T/T_c)⁴` is one
  at `T = 0` and `ρ_s/(1 − T/T_c) → 4` as `T → T_c`.
* `parabolicHc_zero`, `parabolicHc_near_Tc`: `H_c = H₀(1 − (T/T_c)²)` is `H₀` at `T = 0` and
  `H_c/(1 − T/T_c) → 2H₀` as `T → T_c`.
* `surfaceResistance_normal`: with normal fraction one the two-fluid surface resistance is
  the classical skin-effect value `√(μ₀ω/(2σ_n))`.
* `pippard_inv`, `pippard_clean`, `pippard_dirty`: `1/ξ = 1/ξ₀ + 1/ℓ`, `ξ → ξ₀` as
  `ℓ → ∞`, `ξ → ℓ` as `ξ₀ → ∞`.
* `larkinOvchinnikov_zero`, `larkinOvchinnikov_le`, `larkinOvchinnikov_fast`:
  `σ(0) = σ_f`, `σ ≤ σ_f`, and `σ/(σ_f (v*/v)²) → 1` as `v → ∞`.
* `morelAnderson_inv`, `morelAnderson_no_retardation`, `morelAnderson_strong_retardation`:
  `1/μ* = 1/μ + log(ω_c/ω_ph)`, `μ* = μ` when `ω_c = ω_ph`, `μ* → 1/log(ω_c/ω_ph)` as
  `μ → ∞`.

## Assumptions

Each formula is the stated phenomenological law, as a definition.

## Not proved

Any microscopic derivation (BCS, Eliashberg, the Larkin–Ovchinnikov kinetic equation); the
dominant-superfluid limit of the surface resistance.
-/

noncomputable section

namespace Stoodfast.Fields.Superconductivity.TwoFluid

open Real Filter Topology

/-- For `T ≠ T_c` (with `T_c ≠ 0`), `1 − T/T_c ≠ 0`. -/
lemma one_sub_div_ne_zero {T Tc : ℝ} (hTc : Tc ≠ 0) (hT : T ≠ Tc) : 1 - T / Tc ≠ 0 := by
  intro h
  have h1 : T / Tc = 1 := by linarith
  exact hT ((div_eq_one_iff_eq hTc).1 h1)

/-! ## Gorter–Casimir superfluid fraction (spec `gorter-casimir-superfluid-density`) -/

/-- Gorter–Casimir two-fluid superfluid fraction `ρ_s = 1 − (T/T_c)⁴`. -/
def gorterCasimir (T Tc : ℝ) : ℝ := 1 - (T / Tc) ^ 4

/-- Zero temperature (spec `limits[0]`): `ρ_s = 1`. -/
theorem gorterCasimir_zero (Tc : ℝ) : gorterCasimir 0 Tc = 1 := by
  simp [gorterCasimir]

/-- Near the critical temperature (spec `limits[1]`): `ρ_s/(1 − T/T_c) → 4` as `T → T_c`. -/
theorem gorterCasimir_near_Tc {Tc : ℝ} (hTc : Tc ≠ 0) :
    Tendsto (fun T => gorterCasimir T Tc / (1 - T / Tc)) (𝓝[≠] Tc) (𝓝 4) := by
  have hc : Continuous fun T : ℝ => (1 + T / Tc) * (1 + (T / Tc) ^ 2) := by fun_prop
  have h := (hc.tendsto Tc).mono_left (nhdsWithin_le_nhds (s := {Tc}ᶜ))
  have e : (1 + Tc / Tc) * (1 + (Tc / Tc) ^ 2) = 4 := by rw [div_self hTc]; norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  rw [gorterCasimir, eq_div_iff (one_sub_div_ne_zero hTc hT)]
  ring

/-! ## Parabolic critical field (spec `two-fluid-parabolic-critical-field`) -/

/-- Two-fluid parabolic critical field `H_c = H₀ (1 − (T/T_c)²)`. -/
def parabolicHc (T Tc H0 : ℝ) : ℝ := H0 * (1 - (T / Tc) ^ 2)

/-- Low temperature (spec `limits[0]`): `H_c = H₀` at `T = 0`. -/
theorem parabolicHc_zero (Tc H0 : ℝ) : parabolicHc 0 Tc H0 = H0 := by
  simp [parabolicHc]

/-- Near the critical temperature (spec `limits[1]`): `H_c/(1 − T/T_c) → 2H₀` as
`T → T_c`. -/
theorem parabolicHc_near_Tc {Tc : ℝ} (hTc : Tc ≠ 0) (H0 : ℝ) :
    Tendsto (fun T => parabolicHc T Tc H0 / (1 - T / Tc)) (𝓝[≠] Tc) (𝓝 (2 * H0)) := by
  have hc : Continuous fun T : ℝ => H0 * (1 + T / Tc) := by fun_prop
  have h := (hc.tendsto Tc).mono_left (nhdsWithin_le_nhds (s := {Tc}ᶜ))
  have e : H0 * (1 + Tc / Tc) = 2 * H0 := by rw [div_self hTc]; ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  rw [parabolicHc, eq_div_iff (one_sub_div_ne_zero hTc hT)]
  ring

/-! ## Two-fluid surface resistance (spec `two-fluid-surface-resistance`) -/

/-- Local-limit surface resistance in the London two-fluid model with normal fraction `f_n`:
`R_s = σ₁ √((μ₀ω/2)/((σ₁² + σ₂²)(√(σ₁² + σ₂²) + σ₂)))`, `σ₁ = f_n σ_n`,
`σ₂ = (1 − f_n)/(μ₀ ω λ₀²)`. -/
def surfaceResistance (μ0 fn ω lam0 σn : ℝ) : ℝ :=
  fn * σn * √((μ0 * ω / 2) / (((fn * σn) ^ 2 + ((1 - fn) / (μ0 * ω * lam0 ^ 2)) ^ 2) *
    (√((fn * σn) ^ 2 + ((1 - fn) / (μ0 * ω * lam0 ^ 2)) ^ 2) + (1 - fn) / (μ0 * ω * lam0 ^ 2))))

/-- Normal state (spec `limits[0]`): at `f_n = 1` the surface resistance is the classical
skin-effect value `√(μ₀ω/(2σ_n))`. -/
theorem surfaceResistance_normal (μ0 ω lam0 : ℝ) {σn : ℝ} (hσ : 0 < σn) :
    surfaceResistance μ0 1 ω lam0 σn = √(μ0 * ω / (2 * σn)) := by
  have h0 : (1 - (1 : ℝ)) / (μ0 * ω * lam0 ^ 2) = 0 := by rw [sub_self, zero_div]
  have h1 : (μ0 * ω / 2) / (σn ^ 2 * σn) = (μ0 * ω / (2 * σn)) / σn ^ 2 := by
    field_simp
  rw [surfaceResistance, h0, one_mul, zero_pow two_ne_zero, add_zero, add_zero, sqrt_sq hσ.le, h1,
    sqrt_div' _ (sq_nonneg σn), sqrt_sq hσ.le]
  field_simp

/-! ## Pippard coherence length (spec `pippard-effective-coherence-length`) -/

/-- Pippard effective coherence length `ξ = ξ₀ ℓ/(ξ₀ + ℓ)`. -/
def pippard (ξ0 l : ℝ) : ℝ := ξ0 * l / (ξ0 + l)

/-- The Pippard length is symmetric in its two arguments. -/
theorem pippard_comm (ξ0 l : ℝ) : pippard ξ0 l = pippard l ξ0 := by
  rw [pippard, pippard, mul_comm, add_comm]

/-- Pippard's rule: `1/ξ = 1/ξ₀ + 1/ℓ`. -/
theorem pippard_inv {ξ0 l : ℝ} (hξ : 0 < ξ0) (hl : 0 < l) :
    1 / pippard ξ0 l = 1 / ξ0 + 1 / l := by
  have : ξ0 + l ≠ 0 := by positivity
  rw [pippard]
  field_simp
  ring

/-- Clean limit (spec `limits[0]`): `ξ → ξ₀` as `ℓ → ∞`. -/
theorem pippard_clean (ξ0 : ℝ) : Tendsto (fun l => pippard ξ0 l) atTop (𝓝 ξ0) := by
  have h0 : Tendsto (fun l : ℝ => ξ0 / l) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h := (tendsto_const_nhds (x := ξ0)).div (h0.add_const 1) (by norm_num)
  rw [zero_add, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-ξ0)] with l hl hl2
  have h1 : ξ0 + l ≠ 0 := by linarith
  have h2 : l ≠ 0 := hl.ne'
  rw [pippard, Pi.div_apply]
  field_simp

/-- Dirty limit (spec `limits[1]`): `ξ → ℓ` as `ξ₀ → ∞`. -/
theorem pippard_dirty (l : ℝ) : Tendsto (fun ξ0 => pippard ξ0 l) atTop (𝓝 l) :=
  (pippard_clean l).congr (fun ξ0 => pippard_comm l ξ0)

/-! ## Larkin–Ovchinnikov flux flow (spec `larkin-ovchinnikov-flux-flow-conductivity`) -/

/-- Larkin–Ovchinnikov velocity-dependent flux-flow conductivity
`σ = σ_f/(1 + (v/v*)²)`. -/
def larkinOvchinnikov (σf v vs : ℝ) : ℝ := σf / (1 + (v / vs) ^ 2)

/-- Low-velocity ohmic limit (spec `limits[0]`): `σ = σ_f` at `v = 0`. -/
theorem larkinOvchinnikov_zero (σf vs : ℝ) : larkinOvchinnikov σf 0 vs = σf := by
  simp [larkinOvchinnikov]

/-- The conductivity never exceeds its low-velocity value. -/
theorem larkinOvchinnikov_le {σf : ℝ} (hσ : 0 ≤ σf) (v vs : ℝ) :
    larkinOvchinnikov σf v vs ≤ σf := by
  rw [larkinOvchinnikov]
  exact div_le_self hσ (by nlinarith [sq_nonneg (v / vs)])

/-- High-velocity limit (spec `limits[1]`): `σ/(σ_f (v*/v)²) → 1` as `v → ∞`. -/
theorem larkinOvchinnikov_fast {σf vs : ℝ} (hσ : σf ≠ 0) (hvs : vs ≠ 0) :
    Tendsto (fun v => larkinOvchinnikov σf v vs / (σf * (vs / v) ^ 2)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun v : ℝ => vs ^ 2 / v ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div (h0.add_const 1) (by norm_num)
  rw [zero_add, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with v hv
  have h1 : 1 + (v / vs) ^ 2 ≠ 0 := by positivity
  have h2 : vs ^ 2 + v ^ 2 ≠ 0 := by positivity
  have h3 : v ≠ 0 := hv.ne'
  rw [larkinOvchinnikov, Pi.div_apply]
  field_simp

/-! ## Morel–Anderson pseudopotential (spec `morel-anderson-coulomb-pseudopotential`) -/

/-- Morel–Anderson Coulomb pseudopotential `μ* = μ/(1 + μ log(ω_c/ω_ph))`. -/
def morelAnderson (μ ωc ωph : ℝ) : ℝ := μ / (1 + μ * log (ωc / ωph))

/-- The renormalisation relation: `1/μ* = 1/μ + log(ω_c/ω_ph)`. -/
theorem morelAnderson_inv {μ ωc ωph : ℝ} (hμ : μ ≠ 0) (hd : 1 + μ * log (ωc / ωph) ≠ 0) :
    1 / morelAnderson μ ωc ωph = 1 / μ + log (ωc / ωph) := by
  rw [morelAnderson]
  field_simp

/-- No retardation (spec `limits[1]`): `μ* = μ` when the two cutoffs coincide. -/
theorem morelAnderson_no_retardation (μ : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    morelAnderson μ ω ω = μ := by
  simp [morelAnderson, div_self hω]

/-- Strong retardation (spec `limits[2]`): `μ* → 1/log(ω_c/ω_ph)` as `μ → ∞`, whatever the
bare repulsion. -/
theorem morelAnderson_strong_retardation {ωc ωph : ℝ} (hL : 0 < log (ωc / ωph)) :
    Tendsto (fun μ => morelAnderson μ ωc ωph) atTop (𝓝 (1 / log (ωc / ωph))) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div
    ((tendsto_inv_atTop_zero (𝕜 := ℝ)).add_const (log (ωc / ωph))) (by simpa using hL.ne')
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with μ hμ
  have h1 : 1 + μ * log (ωc / ωph) ≠ 0 := by positivity
  have h2 : μ ≠ 0 := hμ.ne'
  rw [morelAnderson, Pi.div_apply]
  field_simp

end Stoodfast.Fields.Superconductivity.TwoFluid

#print axioms Stoodfast.Fields.Superconductivity.TwoFluid.gorterCasimir_near_Tc
#print axioms Stoodfast.Fields.Superconductivity.TwoFluid.parabolicHc_near_Tc
#print axioms Stoodfast.Fields.Superconductivity.TwoFluid.surfaceResistance_normal
#print axioms Stoodfast.Fields.Superconductivity.TwoFluid.pippard_inv
#print axioms Stoodfast.Fields.Superconductivity.TwoFluid.pippard_clean
#print axioms Stoodfast.Fields.Superconductivity.TwoFluid.pippard_dirty
#print axioms Stoodfast.Fields.Superconductivity.TwoFluid.larkinOvchinnikov_fast
#print axioms Stoodfast.Fields.Superconductivity.TwoFluid.morelAnderson_inv
#print axioms Stoodfast.Fields.Superconductivity.TwoFluid.morelAnderson_strong_retardation
