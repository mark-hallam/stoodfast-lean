/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Continuum.IsentropicFlow
import Stoodfast.Physics.Continuum.JumpConditions

/-!
# Fields · fluids · compressible one-dimensional gas dynamics

Three formulas of one-dimensional gas dynamics, each proved through the continuum-mechanics root
(`Stoodfast.Physics.Continuum.IsentropicFlow` and `...JumpConditions`).

1. **Isentropic stagnation pressure** `p₀ = p (1 + (γ − 1) M²/2)^(γ/(γ − 1))`.
   *Derived* from energy conservation and the isentrope (root theorem
   `stagnationPressure_eq`). Limits: `p₀ = p` at `M = 0`, and the low-Mach increment
   `(p₀ − p) / (p γ M²/2) → 1` as `M → 0`.
2. **Normal-shock pressure ratio** `p₂/p₁ = 1 + 2γ/(γ + 1) (M₁² − 1)`.
   *Derived* from the Rankine–Hugoniot conditions (root theorem `normalShock_pressureRatio`).
   Limits: weak shock `(p₂/p₁ − 1) / (4γ/(γ + 1) (M₁ − 1)) → 1` as `M₁ → 1`; strong shock
   `(p₂/p₁) / (2γ M₁²/(γ + 1)) → 1` as `M₁ → ∞`.
3. **Rayleigh-flow choking stagnation temperature**
   `T₀/T₀* = 2(γ + 1) M² (1 + (γ − 1)M²/2) / (1 + γ M²)²`.
   *Derived* from mass and momentum conservation (root `rayleigh_temperatureRatio`) and the
   stagnation temperature (root `stagnationTemperature_ratio`), with the starred state sonic.
   Limits: `ratio / (2(γ + 1) M²) → 1` as `M → 0`; `ratio → (γ + 1)(γ − 1)/γ²` as `M → ∞`.
(The Fanno-flow choking length is in `Fanno.lean`.)

## Main results

* `stagnationPressure_derived`: the isentropic stagnation pressure formula, derived from
  energy conservation and the isentrope.
* `stagnationPressure_zero`, `stagnationPressure_lowMach`: `p₀ = p` at `M = 0`, and the
  low-Mach increment `(p₀ − p) / (p γ M²/2) → 1` as `M → 0`.
* `normalShock_derived`: the normal-shock pressure ratio, derived from the Rankine–Hugoniot
  conditions.
* `normalShock_weak`, `normalShock_strong`: the weak-shock (`M₁ → 1`) and strong-shock
  (`M₁ → ∞`) limits.
* `rayleighT0_derived`: the Rayleigh-flow choking stagnation-temperature ratio, derived from
  mass and momentum conservation with the starred state sonic.
* `rayleighT0_lowMach`, `rayleighT0_hypersonic`: its `M → 0` and `M → ∞` limits.

## Assumptions

Perfect gas, `γ > 1`, positive temperatures and pressures; the conservation laws
are definitions (see the root files).

## Not proved

The entropy condition for shocks.
-/

noncomputable section

namespace Stoodfast.Fields.Fluids.Compressible

open Real Set Filter Topology
open Stoodfast.Physics.Continuum

/-! ## Helpers -/

/-- `1 / M² → 0` as `M → ∞`. -/
lemma tendsto_inv_sq_atTop : Tendsto (fun M : ℝ => (M ^ 2)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)

/-- `M ↦ M²` sends punctured neighbourhoods of `0` to punctured neighbourhoods of `0`. -/
lemma tendsto_sq_nhdsNE_zero : Tendsto (fun M : ℝ => M ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have : Tendsto (fun M : ℝ => M ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with M hM
    exact pow_ne_zero 2 hM

/-! ## 1. Isentropic stagnation pressure -/

/-- Spec `isentropic-stagnation-pressure`: `p (1 + (γ − 1) M²/2)^(γ/(γ − 1))`. -/
def stagnationPressure (p M γ : ℝ) : ℝ := p * (1 + (γ - 1) * M ^ 2 / 2) ^ (γ / (γ - 1))

/-- **Derived.** Along an isentrope `P`, a gas at temperature `T > 0` moving at speed `u`,
Mach number `M = u / √(γ R T)`, has stagnation pressure `P(T₀) = stagnationPressure (P T) M γ`,
where `T₀` is fixed by energy conservation. -/
theorem stagnationPressure_derived {γ R T : ℝ} (hγ : 1 < γ) (hR : 0 < R) (hT : 0 < T) (u : ℝ)
    {P : ℝ → ℝ} (hP : Isentrope γ P) :
    P (stagnationTemperature γ R T u) = stagnationPressure (P T) (u / sqrt (γ * R * T)) γ := by
  rw [stagnationPressure_eq hγ hR hT u hP, stagnationPressure]
  have hγ0 : 0 < γ := by linarith
  have hpos : 0 < γ * R * T := by positivity
  rw [div_pow, sq_sqrt hpos.le]
  rfl

/-- Zero Mach number: `p₀ = p`. -/
theorem stagnationPressure_zero (p γ : ℝ) : stagnationPressure p 0 γ = p := by
  simp [stagnationPressure]

/-- **Low-Mach limit.** `(p₀ − p) / (p γ M²/2) → 1` as `M → 0` (`M ≠ 0`), i.e.
`p₀ = p (1 + γ M²/2) + o(M²)`. -/
theorem stagnationPressure_lowMach {p γ : ℝ} (hp : p ≠ 0) (hγ : 1 < γ) :
    Tendsto (fun M => (stagnationPressure p M γ - p) / (p * γ * M ^ 2 / 2)) (𝓝[≠] 0) (𝓝 1) := by
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hγ0 : γ ≠ 0 := by linarith
  set k := γ / (γ - 1)
  set f : ℝ → ℝ := fun s => (1 + (γ - 1) * s / 2) ^ k
  have hf : HasDerivAt f (γ / 2) 0 := by
    have hlin : HasDerivAt (fun s : ℝ => 1 + (γ - 1) * s / 2) ((γ - 1) / 2) 0 := by
      have := ((hasDerivAt_id' (0:ℝ)).const_mul (γ - 1)).div_const 2 |>.const_add 1
      convert this using 1; ring
    have := hlin.rpow_const (p := k) (Or.inl (by norm_num))
    convert this using 1
    simp only [k]; norm_num; field_simp
  have hs := (hasDerivAt_iff_tendsto_slope.1 hf).comp tendsto_sq_nhdsNE_zero
  have hlim := hs.div_const (γ / 2)
  rw [div_self (by positivity : γ / 2 ≠ 0)] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with M hM
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  simp only [Function.comp, slope, vsub_eq_sub, smul_eq_mul, stagnationPressure, f]
  simp only [mul_zero, zero_div, add_zero, one_rpow, sub_zero]
  field_simp
  ring

/-! ## 2. Normal shock -/

/-- Spec `normal-shock-pressure-ratio`: `1 + 2γ/(γ + 1) (M₁² − 1)`. -/
def normalShockRatio (M₁ γ : ℝ) : ℝ := 1 + 2 * γ / (γ + 1) * (M₁ ^ 2 - 1)

/-- **Derived.** If states 1 and 2 satisfy the Rankine–Hugoniot conditions with `v₂ ≠ v₁`,
then `p₂/p₁ = normalShockRatio M₁ γ` with `M₁ = u₁ / √(γ p₁ v₁)`. -/
theorem normalShock_derived {γ m p₁ v₁ u₁ p₂ v₂ u₂ : ℝ} (hγ : 1 < γ) (hp : 0 < p₁)
    (hv : 0 < v₁) (h : RankineHugoniot γ m p₁ v₁ u₁ p₂ v₂ u₂) (hne : v₂ ≠ v₁) :
    p₂ / p₁ = normalShockRatio (u₁ / sqrt (γ * p₁ * v₁)) γ := by
  have hγ0 : 0 < γ := by linarith
  rw [normalShock_pressureRatio hγ hp h hne, normalShockRatio, div_pow,
    sq_sqrt (by positivity)]

/-- **Weak-shock limit.** `(p₂/p₁ − 1) / (4γ/(γ + 1) (M₁ − 1)) → 1` as `M₁ → 1`. -/
theorem normalShock_weak {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun M₁ => (normalShockRatio M₁ γ - 1) / (4 * γ / (γ + 1) * (M₁ - 1))) (𝓝[≠] 1)
      (𝓝 1) := by
  have hc : Tendsto (fun M₁ : ℝ => (M₁ + 1) / 2) (𝓝[≠] 1) (𝓝 1) := by
    have : Tendsto (fun M₁ : ℝ => (M₁ + 1) / 2) (𝓝 1) (𝓝 ((1 + 1) / 2)) :=
      ((continuous_id.add continuous_const).div_const 2).tendsto 1
    norm_num at this
    exact this.mono_left nhdsWithin_le_nhds
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin] with M hM
  have hM1 : M - 1 ≠ 0 := sub_ne_zero.2 hM
  unfold normalShockRatio
  field_simp
  ring

/-- **Strong-shock limit.** `(p₂/p₁) / (2γ M₁²/(γ + 1)) → 1` as `M₁ → ∞`. -/
theorem normalShock_strong {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun M₁ => normalShockRatio M₁ γ / (2 * γ * M₁ ^ 2 / (γ + 1))) atTop (𝓝 1) := by
  have h : Tendsto (fun M₁ : ℝ => 1 + (1 - γ) / (2 * γ) * (M₁ ^ 2)⁻¹) atTop
      (𝓝 (1 + (1 - γ) / (2 * γ) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_sq_atTop)
  rw [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with M hM
  unfold normalShockRatio
  field_simp
  ring

/-! ## 3. Rayleigh flow: choking stagnation temperature -/

/-- Spec `rayleigh-flow-choking-temperature`:
`T₀/T₀* = 2(γ + 1) M² (1 + (γ − 1)/2 M²)/(1 + γ M²)²`. -/
def rayleighT0Ratio (M γ : ℝ) : ℝ :=
  2 * (γ + 1) * M ^ 2 * (1 + (γ - 1) / 2 * M ^ 2) / (1 + γ * M ^ 2) ^ 2

/-- **Derived.** Let state 1 (`p₁, T₁, u₁`) and a sonic state `*` (`p*, T*, u*` with
`u*² = γ R T*`) of a perfect gas be joined by mass and momentum conservation (the Rayleigh
line, specific volume `v = R T/p`). Then the ratio of their stagnation temperatures (energy
conservation) is `rayleighT0Ratio M₁ γ` with `M₁ = u₁ / √(γ R T₁)`. -/
theorem rayleighT0_derived {γ R m p₁ T₁ u₁ ps Ts us : ℝ} (hγ : 1 < γ) (hR : 0 < R)
    (hp₁ : 0 < p₁) (hT₁ : 0 < T₁) (hps : 0 < ps) (hTs : 0 < Ts) (hus : us ≠ 0)
    (hsonic : us ^ 2 = γ * R * Ts)
    (h : RayleighLine m p₁ (R * T₁ / p₁) u₁ ps (R * Ts / ps) us) :
    stagnationTemperature γ R T₁ u₁ / stagnationTemperature γ R Ts us =
      rayleighT0Ratio (u₁ / sqrt (γ * R * T₁)) γ := by
  have hγ0 : 0 < γ := by linarith
  have hT := rayleigh_temperatureRatio hγ0 hR hp₁ hT₁ hps hTs hus h
  have h1 := stagnationTemperature_ratio hγ hR hT₁ u₁
  have h2 := stagnationTemperature_ratio hγ hR hTs us
  have hMs : us ^ 2 / (γ * R * Ts) = 1 := by rw [hsonic]; field_simp
  rw [hMs] at hT
  unfold machSq at h1 h2
  rw [hMs] at h2
  rw [div_eq_iff hT₁.ne'] at h1
  rw [div_eq_iff hTs.ne'] at h2
  rw [h1, h2, rayleighT0Ratio, div_pow, sq_sqrt (by positivity)]
  set x := u₁ ^ 2 / (γ * R * T₁)
  have hx : 0 ≤ x := by positivity
  have hTT : T₁ = Ts * (x * (1 + γ) ^ 2 / (1 + γ * x) ^ 2) := by
    rw [div_eq_iff hTs.ne'] at hT
    rw [hT]; field_simp
  rw [hTT]
  have : 0 < 1 + γ * x := by positivity
  field_simp
  ring

/-- **Low-Mach limit.** `rayleighT0Ratio M γ / (2(γ + 1) M²) → 1` as `M → 0`. -/
theorem rayleighT0_lowMach {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (fun M => rayleighT0Ratio M γ / (2 * (γ + 1) * M ^ 2)) (𝓝[≠] 0) (𝓝 1) := by
  have hγ0 : 0 < γ := by linarith
  have hpos : ∀ M : ℝ, 0 < 1 + γ * M ^ 2 := fun M => by positivity
  have hc : Continuous fun M : ℝ => (1 + (γ - 1) / 2 * M ^ 2) / (1 + γ * M ^ 2) ^ 2 :=
    Continuous.div (f := fun M : ℝ => 1 + (γ - 1) / 2 * M ^ 2)
      (g := fun M : ℝ => (1 + γ * M ^ 2) ^ 2) (by fun_prop) (by fun_prop)
      (fun M => (pow_pos (hpos M) 2).ne')
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    one_pow, div_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with M hM
  have hγ1 : γ + 1 ≠ 0 := by linarith
  have := hpos M
  have hM' : M ≠ 0 := hM
  unfold rayleighT0Ratio
  field_simp

/-- **Hypersonic limit.** `rayleighT0Ratio M γ → (γ + 1)(γ − 1)/γ²` as `M → ∞`. -/
theorem rayleighT0_hypersonic {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (fun M => rayleighT0Ratio M γ) atTop (𝓝 ((γ + 1) * (γ - 1) / γ ^ 2)) := by
  have hγ0 : 0 < γ := by linarith
  set g : ℝ → ℝ := fun x => 2 * (γ + 1) * (x + (γ - 1) / 2) / (x + γ) ^ 2
  have hg : ContinuousAt g 0 :=
    ContinuousAt.div (f := fun x : ℝ => 2 * (γ + 1) * (x + (γ - 1) / 2))
      (g := fun x : ℝ => (x + γ) ^ 2) (by fun_prop) (by fun_prop)
      (by simp only [zero_add]; exact pow_ne_zero 2 hγ0.ne')
  have h := hg.tendsto.comp tendsto_inv_sq_atTop
  have hg0 : g 0 = (γ + 1) * (γ - 1) / γ ^ 2 := by simp only [g]; field_simp; ring
  rw [hg0] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with M hM
  simp only [Function.comp, g, rayleighT0Ratio]
  have : 0 < 1 + γ * M ^ 2 := by positivity
  field_simp

end Stoodfast.Fields.Fluids.Compressible

end

#print axioms Stoodfast.Fields.Fluids.Compressible.stagnationPressure_derived
#print axioms Stoodfast.Fields.Fluids.Compressible.stagnationPressure_lowMach
#print axioms Stoodfast.Fields.Fluids.Compressible.normalShock_derived
#print axioms Stoodfast.Fields.Fluids.Compressible.normalShock_weak
#print axioms Stoodfast.Fields.Fluids.Compressible.normalShock_strong
#print axioms Stoodfast.Fields.Fluids.Compressible.rayleighT0_derived
#print axioms Stoodfast.Fields.Fluids.Compressible.rayleighT0_lowMach
#print axioms Stoodfast.Fields.Fluids.Compressible.rayleighT0_hypersonic
