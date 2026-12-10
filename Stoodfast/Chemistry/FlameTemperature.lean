/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Chemistry.Equilibrium

/-!
# Chemistry layer · adiabatic flame temperature

**Model.** In an adiabatic, complete combustion at constant pressure, the heat released per
unit mass `q` heats the products from the initial temperature `T₀` to the adiabatic flame
temperature `T_ad`, so (first law, `dH = c_p dT`)

  `∫_{T₀}^{T_ad} c_p(T) dT = q`,   with `c_p(T) = a + b T`

(S. R. Turns, *An Introduction to Combustion*, 3rd ed., McGraw-Hill 2012, ch. 2, section on
adiabatic flame temperature — to check; the linear `c_p` is an empirical fit). The Stoodfast
spec `adiabatic-flame-temperature` writes this, with `x = T/T₀`, as the root of
`(T₀ ∫₁^x (a + b T₀ s) ds − q)/q`.

## Main definitions

* `flameResidual`: the spec's residual `(T₀ ∫₁^x (a + b T₀ s) ds − q)/q`.
* `flameTemperature`: `T₀ ×` the unique positive root of the residual.

## Main results

* `flameResidual_eq`: the residual's integral evaluated.
* `flameRoot_existsUnique`: for `a > 0`, `b ≥ 0`, `T₀ > 0`, `q > 0` the residual has
  exactly one positive root (and it lies in `[1, 1 + q/(a T₀)]`, the spec's starting guess
  being its upper end).
* `flame_energy_balance`: `flameTemperature` satisfies the energy balance
  `∫_{T₀}^{T_ad} (a + b T) dT = q`.
* `flame_rise`: `T_ad − T₀ > 0` with `(T_ad − T₀)(a + b T₀ + b (T_ad − T₀)/2) = q`.
* `tendsto_flame_b`: `b → 0⁺` gives `T_ad → T₀ + q/a`.
* `tendsto_flame_small_q`: as `q → 0⁺`, `(T_ad − T₀)/(q/(a + b T₀)) → 1`.

## Assumptions

The energy balance above; products' `c_p = a + b T` with `a > 0`, `b ≥ 0`.

## Not proved

Dissociation, heat loss, incomplete combustion.
-/

noncomputable section

namespace Stoodfast.Chemistry

open Real Set Filter Topology

/-- The spec's residual `(T₀ ∫₁^x (a + b T₀ s) ds − q)/q`. -/
def flameResidual (T₀ q a b x : ℝ) : ℝ := (T₀ * (∫ s in (1:ℝ)..x, (a + b * T₀ * s)) - q) / q

/-- The heat absorbed by the products, written in `x = T/T₀`. -/
def flameHeat (T₀ a b x : ℝ) : ℝ := T₀ * (a * (x - 1) + b * T₀ * (x ^ 2 - 1) / 2)

/-- `∫ₓʸ (a + c s) ds = (a y + c y²/2) − (a x + c x²/2)`. -/
theorem integral_linear_cp (a c x y : ℝ) :
    ∫ s in x..y, (a + c * s : ℝ) = a * y + c * y ^ 2 / 2 - (a * x + c * x ^ 2 / 2) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => a * s + c * s ^ 2 / 2)
    (fun s _ => ?_)
    (by apply Continuous.intervalIntegrable; fun_prop)
  have h := ((hasDerivAt_id' s).const_mul a).add (((hasDerivAt_id' s).pow 2).const_mul (c / 2))
  convert h using 1
  · funext y; simp only [Pi.add_apply, Pi.pow_apply]; ring
  · push_cast; ring

/-- **The residual's integral evaluated.** -/
theorem flameResidual_eq (T₀ q a b x : ℝ) :
    flameResidual T₀ q a b x = (flameHeat T₀ a b x - q) / q := by
  rw [flameResidual, integral_linear_cp a (b * T₀) 1 x, flameHeat]
  ring

/-- Difference of heats: `Q(y) − Q(x) = T₀ (y − x)(a + b T₀ (x + y)/2)`. -/
theorem flameHeat_sub (T₀ a b x y : ℝ) :
    flameHeat T₀ a b y - flameHeat T₀ a b x = T₀ * (y - x) * (a + b * T₀ * (x + y) / 2) := by
  unfold flameHeat; ring

/-- **Existence and uniqueness of the root.** -/
theorem flameRoot_existsUnique {T₀ q a b : ℝ} (hT₀ : 0 < T₀) (hq : 0 < q) (ha : 0 < a)
    (hb : 0 ≤ b) : ∃! x, 0 < x ∧ flameResidual T₀ q a b x = 0 := by
  have hres : ∀ x, flameResidual T₀ q a b x = 0 ↔ flameHeat T₀ a b x = q := by
    intro x
    rw [flameResidual_eq, div_eq_zero_iff, sub_eq_zero]
    exact ⟨fun h => h.resolve_right hq.ne', Or.inl⟩
  have hcont : Continuous (flameHeat T₀ a b) := by unfold flameHeat; fun_prop
  set u := 1 + q / (a * T₀)
  have hu : 1 ≤ u := by have : 0 < q / (a * T₀) := by positivity
                        linarith
  have h1 : flameHeat T₀ a b 1 = 0 := by simp [flameHeat]
  have hu' : q ≤ flameHeat T₀ a b u := by
    have hd := flameHeat_sub T₀ a b 1 u
    rw [h1, sub_zero] at hd
    rw [hd]
    have e : u - 1 = q / (a * T₀) := by simp [u]
    rw [e]
    have : T₀ * (q / (a * T₀)) * a = q := by field_simp
    have hnn : 0 ≤ T₀ * (q / (a * T₀)) * (b * T₀ * (1 + u) / 2) := by
      have : 0 ≤ 1 + u := by linarith
      positivity
    nlinarith
  obtain ⟨x, hx, hxq⟩ := intermediate_value_Icc hu hcont.continuousOn
    ⟨by rw [h1]; exact hq.le, hu'⟩
  refine ⟨x, ⟨by linarith [hx.1], (hres x).mpr hxq⟩, ?_⟩
  rintro y ⟨hy, hyr⟩
  rw [hres] at hyr
  have hd := flameHeat_sub T₀ a b x y
  rw [hyr, hxq, sub_self] at hd
  have hpos : 0 < a + b * T₀ * (x + y) / 2 := by
    have : 0 ≤ b * T₀ * (x + y) / 2 := by
      have : 0 ≤ x + y := by linarith [hx.1]
      positivity
    linarith
  have : y - x = 0 := by
    rcases mul_eq_zero.mp hd.symm with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hT₀.ne'
      · exact h
    · exact absurd h hpos.ne'
  linarith

open Classical in
/-- The (unique positive) root of the spec's residual. -/
def flameRoot (T₀ q a b : ℝ) : ℝ :=
  if h : ∃ x, 0 < x ∧ flameResidual T₀ q a b x = 0 then h.choose else 0

/-- The adiabatic flame temperature `T₀ · root` (the spec's exact form). -/
def flameTemperature (T₀ q a b : ℝ) : ℝ := T₀ * flameRoot T₀ q a b

/-- The chosen root is positive and zeroes the residual. -/
theorem flameRoot_spec {T₀ q a b : ℝ} (hT₀ : 0 < T₀) (hq : 0 < q) (ha : 0 < a) (hb : 0 ≤ b) :
    0 < flameRoot T₀ q a b ∧ flameResidual T₀ q a b (flameRoot T₀ q a b) = 0 := by
  have h := (flameRoot_existsUnique hT₀ hq ha hb).exists
  unfold flameRoot
  split
  · rename_i h'
    exact h'.choose_spec
  · contradiction

/-- **The flame temperature satisfies the energy balance** `∫_{T₀}^{T_ad} (a + b T) dT = q`. -/
theorem flame_energy_balance {T₀ q a b : ℝ} (hT₀ : 0 < T₀) (hq : 0 < q) (ha : 0 < a)
    (hb : 0 ≤ b) : ∫ T in T₀..flameTemperature T₀ q a b, (a + b * T) = q := by
  obtain ⟨_, hr⟩ := flameRoot_spec hT₀ hq ha hb
  rw [flameResidual_eq, div_eq_zero_iff, sub_eq_zero] at hr
  have hr' := hr.resolve_right hq.ne'
  unfold flameHeat at hr'
  rw [integral_linear_cp a b T₀ (flameTemperature T₀ q a b), flameTemperature]
  linear_combination hr'

/-- **Temperature rise.** `d = T_ad − T₀ > 0` and `d (a + b T₀ + b d/2) = q`. -/
theorem flame_rise {T₀ q a b : ℝ} (hT₀ : 0 < T₀) (hq : 0 < q) (ha : 0 < a) (hb : 0 ≤ b) :
    0 < flameTemperature T₀ q a b - T₀ ∧
      (flameTemperature T₀ q a b - T₀) * (a + b * T₀ + b * (flameTemperature T₀ q a b - T₀) / 2)
        = q := by
  obtain ⟨hpos, hr⟩ := flameRoot_spec hT₀ hq ha hb
  rw [flameResidual_eq, div_eq_zero_iff, sub_eq_zero] at hr
  have hr' := hr.resolve_right hq.ne'
  set x := flameRoot T₀ q a b
  have hbal : (T₀ * x - T₀) * (a + b * T₀ + b * (T₀ * x - T₀) / 2) = q := by
    rw [← hr', flameHeat]; ring
  refine ⟨?_, hbal⟩
  by_contra hle
  push Not at hle
  have h1 : 0 ≤ a + b * T₀ + b * (T₀ * x - T₀) / 2 := by
    have : 0 ≤ b * (T₀ * x) := by positivity
    nlinarith
  have : (T₀ * x - T₀) * (a + b * T₀ + b * (T₀ * x - T₀) / 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hle h1
  linarith

/-- The temperature rise is at most `q/a` (the constant-heat-capacity rise). -/
theorem flame_rise_le {T₀ q a b : ℝ} (hT₀ : 0 < T₀) (hq : 0 < q) (ha : 0 < a) (hb : 0 ≤ b) :
    flameTemperature T₀ q a b - T₀ ≤ q / a := by
  obtain ⟨hd, hbal⟩ := flame_rise hT₀ hq ha hb
  rw [le_div_iff₀ ha]
  have : 0 ≤ (flameTemperature T₀ q a b - T₀) *
      (b * T₀ + b * (flameTemperature T₀ q a b - T₀) / 2) := by
    positivity
  nlinarith

/-- The temperature rise in fixed-point form: `d = q/(a + b T₀ + b d/2)`. -/
theorem flame_rise_eq {T₀ q a b : ℝ} (hT₀ : 0 < T₀) (hq : 0 < q) (ha : 0 < a) (hb : 0 ≤ b) :
    flameTemperature T₀ q a b - T₀ =
      q / (a + b * T₀ + b * (flameTemperature T₀ q a b - T₀) / 2) := by
  obtain ⟨hd, hbal⟩ := flame_rise hT₀ hq ha hb
  have hden : 0 < a + b * T₀ + b * (flameTemperature T₀ q a b - T₀) / 2 := by positivity
  rw [eq_div_iff hden.ne', hbal]

/-- **Limit `b → 0⁺` (constant heat capacity):** `T_ad → T₀ + q/a`. -/
theorem tendsto_flame_b {T₀ q a : ℝ} (hT₀ : 0 < T₀) (hq : 0 < q) (ha : 0 < a) :
    Tendsto (fun b => flameTemperature T₀ q a b) (𝓝[≥] 0) (𝓝 (T₀ + q / a)) := by
  have hden : Tendsto (fun b : ℝ => a + b * T₀ + b * (q / a) / 2) (𝓝 0) (𝓝 a) := by
    have h := (Continuous.tendsto (show Continuous fun b : ℝ => a + b * T₀ + b * (q / a) / 2 by
      fun_prop) 0)
    simpa using h
  have hlow : Tendsto (fun b => T₀ + q / (a + b * T₀ + b * (q / a) / 2)) (𝓝[≥] 0)
      (𝓝 (T₀ + q / a)) :=
    ((tendsto_const_nhds.div hden ha.ne').const_add T₀).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with b (hb : 0 ≤ b)
    have hle := flame_rise_le hT₀ hq ha hb
    have hd := (flame_rise hT₀ hq ha hb).1
    have heq := flame_rise_eq hT₀ hq ha hb
    have hD1 : 0 < a + b * T₀ + b * (flameTemperature T₀ q a b - T₀) / 2 := by positivity
    have hcmp : a + b * T₀ + b * (flameTemperature T₀ q a b - T₀) / 2 ≤
        a + b * T₀ + b * (q / a) / 2 := by
      have := mul_le_mul_of_nonneg_left hle hb
      linarith
    have := div_le_div_of_nonneg_left hq.le hD1 hcmp
    linarith
  · filter_upwards [self_mem_nhdsWithin] with b (hb : 0 ≤ b)
    have := flame_rise_le hT₀ hq ha hb
    linarith

/-- **Limit `q → 0⁺` (small heat release):** `(T_ad − T₀)/(q/(a + b T₀)) → 1`. -/
theorem tendsto_flame_small_q {T₀ a b : ℝ} (hT₀ : 0 < T₀) (ha : 0 < a) (hb : 0 ≤ b) :
    Tendsto (fun q => (flameTemperature T₀ q a b - T₀) / (q / (a + b * T₀))) (𝓝[>] 0)
      (𝓝 1) := by
  have hd0 : Tendsto (fun q => flameTemperature T₀ q a b - T₀) (𝓝[>] 0) (𝓝 0) := by
    have hup : Tendsto (fun q : ℝ => q / a) (𝓝[>] 0) (𝓝 0) := by
      have h := ((continuous_id.div_const a).tendsto (0:ℝ))
      simpa using h.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
      exact (flame_rise hT₀ hq ha hb).1.le
    · filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
      exact flame_rise_le hT₀ hq ha hb
  have hAB : 0 < a + b * T₀ := by positivity
  have hlim := (tendsto_const_nhds (x := a + b * T₀)).div
    ((hd0.const_mul (b / 2)).const_add (a + b * T₀)) (by simpa using hAB.ne')
  simp only [mul_zero, add_zero, div_self hAB.ne'] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
  have heq := flame_rise_eq hT₀ hq ha hb
  have hd := (flame_rise hT₀ hq ha hb).1
  have hbal := (flame_rise hT₀ hq ha hb).2
  have hD : 0 < a + b * T₀ + b / 2 * (flameTemperature T₀ q a b - T₀) := by positivity
  simp only [Pi.div_apply]
  rw [div_eq_div_iff hD.ne' (div_ne_zero hq.ne' hAB.ne'), mul_div_cancel₀ _ hAB.ne']
  linear_combination -hbal

/-! ## Units -/

open Dim

/-- `c_p · T` with `c_p` in J kg⁻¹ K⁻¹ is a specific energy, the unit of `q`. -/
theorem dim_flame : (energy / M) / Θ * Θ = energy / M := by dim_eq

end Stoodfast.Chemistry

end

#print axioms Stoodfast.Chemistry.flameResidual_eq
#print axioms Stoodfast.Chemistry.flameRoot_existsUnique
#print axioms Stoodfast.Chemistry.flame_energy_balance
#print axioms Stoodfast.Chemistry.flame_rise
#print axioms Stoodfast.Chemistry.tendsto_flame_b
#print axioms Stoodfast.Chemistry.tendsto_flame_small_q
