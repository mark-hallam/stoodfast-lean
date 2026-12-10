/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Mechanics spec: ballistic range on a spherical planet — the flat-Earth limit

**What this file says.** The spec `spherical-earth-ballistic-range` gives the ground range of
a projectile launched at speed `v` and flight-path angle `θ` from a non-rotating spherical
planet of radius `R` with surface gravity `g` (an arc of a Kepler ellipse):

  `2 R arccos((1 − q cos²θ)/√(1 + q (q − 2) cos²θ))`,  `q = v²/(g R)`.

## Main results

* `ballistic_flat_earth`: for `v, g > 0` and `0 < θ < π/2`, the range tends to
  `v² sin(2θ)/g` as `R → ∞` (the flat-Earth range). The proof uses
  `sin(arccos X) = √(1 − X²) = q cos θ sin θ/√D` with `D = 1 + q(q − 2) cos²θ`
  (`ballistic_D_eq`, `one_sub_ballX_sq`), and `arccos X / sin(arccos X) → 1`
  (`div_sin_tendsto`).

## Assumptions

The spec's closed form (from the conic orbit through the launch point).

## Not proved

That closed form from Newton's laws.
-/

noncomputable section

namespace Stoodfast.Fields.Mechanics

open Real Set Filter Topology

/-- `D(q) = 1 + q (q − 2) cos²θ = (1 − q cos²θ)² + q² cos²θ sin²θ`. -/
theorem ballistic_D_eq (q θ : ℝ) :
    1 + q * (q - 2) * cos θ ^ 2 = (1 - q * cos θ ^ 2) ^ 2 + q ^ 2 * cos θ ^ 2 * sin θ ^ 2 := by
  have := sin_sq_add_cos_sq θ
  linear_combination (-(q ^ 2 * cos θ ^ 2)) * this

/-- The argument of `arccos`. -/
def ballX (q θ : ℝ) : ℝ := (1 - q * cos θ ^ 2) / √(1 + q * (q - 2) * cos θ ^ 2)

/-- If `D = 1 + q (q − 2) cos²θ > 0` then `1 − X² = (q cos θ sin θ)²/D`, where `X = ballX q θ`. -/
theorem one_sub_ballX_sq {q θ : ℝ} (hD : 0 < 1 + q * (q - 2) * cos θ ^ 2) :
    1 - ballX q θ ^ 2 = (q * cos θ * sin θ) ^ 2 / (1 + q * (q - 2) * cos θ ^ 2) := by
  unfold ballX
  rw [div_pow, sq_sqrt hD.le, eq_div_iff hD.ne', sub_mul, div_mul_cancel₀ _ hD.ne', one_mul,
    ballistic_D_eq]
  ring

/-- `y / sin y → 1` as `y → 0⁺`. -/
theorem div_sin_tendsto : Tendsto (fun y => y / sin y) (𝓝[>] 0) (𝓝 1) := by
  have := (tendsto_sin_div_nhdsNE_zero.mono_left (nhdsWithin_mono _
    (fun y (hy : y ∈ Ioi (0:ℝ)) => Set.mem_compl_singleton_iff.2
      (ne_of_gt (show (0:ℝ) < y from hy))))).inv₀
    one_ne_zero
  rw [inv_one] at this
  apply this.congr'
  filter_upwards with y
  rw [inv_div]

/-- **Spec `spherical-earth-ballistic-range`, limit "flat Earth".** For `v, g > 0` and
`0 < θ < π/2`, `2 R arccos(X) → v² sin(2θ)/g` as `R → ∞`. -/
theorem ballistic_flat_earth {v g θ : ℝ} (hv : 0 < v) (hg : 0 < g) (hθ0 : 0 < θ)
    (hθ1 : θ < π / 2) :
    Tendsto (fun R => 2 * R * arccos ((1 - v ^ 2 / (g * R) * cos θ ^ 2) /
      √(1 + v ^ 2 / (g * R) * (v ^ 2 / (g * R) - 2) * cos θ ^ 2))) atTop
      (𝓝 (v ^ 2 * sin (2 * θ) / g)) := by
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ1⟩
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
  -- q = v²/(g R) → 0⁺
  have hq : Tendsto (fun R : ℝ => v ^ 2 / (g * R)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop
      (tendsto_id.const_mul_atTop hg), ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    exact Set.mem_Ioi.2 (div_pos (by positivity) (mul_pos hg hR))
  -- X(q) → 1, so arccos X → 0⁺
  have hX : Tendsto (fun q => ballX q θ) (𝓝 0) (𝓝 1) := by
    have : ContinuousAt (fun q => ballX q θ) 0 := by
      unfold ballX
      exact ContinuousAt.div (f := fun q : ℝ => 1 - q * cos θ ^ 2)
        (g := fun q : ℝ => √(1 + q * (q - 2) * cos θ ^ 2)) (by fun_prop) (by fun_prop) (by simp)
    have h := this.tendsto
    simpa [ballX] using h
  have hD : ∀ q, 0 < q → 0 < 1 + q * (q - 2) * cos θ ^ 2 := by
    intro q hq
    rw [ballistic_D_eq]; positivity
  have hsinacos : ∀ q, 0 < q → sin (arccos (ballX q θ)) = q * cos θ * sin θ /
      √(1 + q * (q - 2) * cos θ ^ 2) := by
    intro q hq
    rw [sin_arccos, one_sub_ballX_sq (hD q hq), sqrt_div' _ (hD q hq).le, sqrt_sq (by positivity)]
  have hacos : Tendsto (fun q => arccos (ballX q θ)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuous_arccos.tendsto 1).comp (hX.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      rw [arccos_one] at this
      exact this
    · filter_upwards [self_mem_nhdsWithin] with q hq
      have hq' : (0:ℝ) < q := hq
      have h1 := hsinacos q hq'
      have h2 : 0 < sin (arccos (ballX q θ)) := by
        rw [h1]; have := hD q hq'; positivity
      rcases (arccos_nonneg (ballX q θ)).lt_or_eq with h | h
      · exact h
      · rw [← h, sin_zero] at h2; exact absurd h2 (lt_irrefl _)
  -- arccos X / q = (arccos X / sin(arccos X)) · cos θ sin θ/√D → cos θ sin θ
  have hsqD : Tendsto (fun q : ℝ => √(1 + q * (q - 2) * cos θ ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun q : ℝ => √(1 + q * (q - 2) * cos θ ^ 2)) (𝓝 0)
        (𝓝 (√(1 + 0 * (0 - 2) * cos θ ^ 2))) :=
      (by fun_prop : Continuous fun q : ℝ => √(1 + q * (q - 2) * cos θ ^ 2)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hlim := ((div_sin_tendsto.comp hacos).mul
    ((tendsto_const_nhds (x := cos θ * sin θ)).div hsqD one_ne_zero))
  rw [one_mul, div_one] at hlim
  have hfin := (hlim.comp hq).const_mul (2 * v ^ 2 / g)
  rw [show 2 * v ^ 2 / g * (cos θ * sin θ) = v ^ 2 * sin (2 * θ) / g by rw [sin_two_mul]; ring]
    at hfin
  apply hfin.congr'
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hq0 : 0 < v ^ 2 / (g * R) := div_pos (by positivity) (by positivity)
  simp only [Function.comp, Pi.div_apply]
  have h1 := hsinacos _ hq0
  have hsD := sqrt_pos.2 (hD _ hq0)
  have hsin_ne : sin (arccos (ballX (v ^ 2 / (g * R)) θ)) ≠ 0 := by
    rw [h1]; positivity
  rw [h1]
  change _ = 2 * R * arccos (ballX (v ^ 2 / (g * R)) θ)
  generalize arccos (ballX (v ^ 2 / (g * R)) θ) = A
  generalize √(1 + v ^ 2 / (g * R) * (v ^ 2 / (g * R) - 2) * cos θ ^ 2) = S at hsD ⊢
  have hR' := hR.ne'
  field_simp

end Stoodfast.Fields.Mechanics

end

#print axioms Stoodfast.Fields.Mechanics.ballistic_flat_earth
