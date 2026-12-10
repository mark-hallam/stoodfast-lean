/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Constants

/-!
# Chemistry layer · Bjerrum ion-pair association constant

  `K_A = 4π N_A L³ ∫₂^{L/a} e^y / y⁴ dy`,   `L = |z₁z₂| e² / (4π ε₀ ε_r k_B T)`,

(the Bjerrum length times the charge product; `a` is the contact distance; ions closer than
`q = L/2` count as paired).

Source: N. Bjerrum, *K. Dan. Vidensk. Selsk. Mat.-Fys. Medd.* 7 (1926) no. 9; R. A. Robinson
and R. H. Stokes, *Electrolyte Solutions*, 2nd ed., ch. 14 (to check).

## Main results

* `bjerrum_threshold`: near the threshold (`a → q⁻`, `q = L/2`), `K_A` divided by the spec's
  threshold form `4π N_A e² q² (q − a)` tends to 1 (fundamental theorem of calculus: the
  integrand at the lower limit `y = 2` is `e²/16`).
* `bjerrum_q_eq`: `L/2 = |z₁z₂| e²/(8π ε₀ ε_r k_B T)` (the spec's `q`).
* `dim_bjerrum`: `N_A L³` has the units of an association constant (m³ mol⁻¹).

## Not proved

The strong-association limit `K_A → 4π N_A a⁴ e^{L/a}/L` as `L/a → ∞` (an ∞/∞
asymptotic for which Mathlib has no L'Hôpital rule; it needs a dominated-convergence or
explicit-bound argument, left for later).

## Assumptions

Bjerrum's model (ions as charged spheres in a continuum, a sharp pairing cutoff at `q`).
-/

noncomputable section

namespace Stoodfast.Chemistry.Bjerrum

open Real Filter Topology Set

/-- The spec's `q = L/2`. -/
theorem bjerrum_q_eq (zz e eps0 eps_r k_B T : ℝ) :
    zz * e ^ 2 / (4 * π * eps0 * eps_r * k_B * T) / 2 =
      zz * e ^ 2 / (8 * π * eps0 * eps_r * k_B * T) := by
  rw [div_div]; ring_nf

/-- The integral `F(b) = ∫₂^b e^y/y⁴ dy` has derivative `e²/16` at `b = 2`. -/
theorem hasDerivAt_bjerrum_integral :
    HasDerivAt (fun b => ∫ y in (2:ℝ)..b, exp y / y ^ 4) (exp 2 / 2 ^ 4) 2 := by
  have hcont : ContinuousOn (fun y : ℝ => exp y / y ^ 4) (Ioi 0) := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    have h1 : Continuous (fun y : ℝ => exp y) := continuous_exp
    have h2 : Continuous (fun y : ℝ => y ^ 4) := continuous_pow 4
    exact h1.continuousAt.div h2.continuousAt (pow_ne_zero 4 (ne_of_gt hy))
  apply intervalIntegral.integral_hasDerivAt_right (IntervalIntegrable.refl)
  · exact hcont.stronglyMeasurableAtFilter isOpen_Ioi 2 (by norm_num)
  · exact hcont.continuousAt (Ioi_mem_nhds (by norm_num))

/-- **Threshold limit.** As `a → (L/2)⁻`,
`4π N_A L³ ∫₂^{L/a} e^y/y⁴ dy / (4π N_A e² (L/2)² (L/2 − a)) → 1`. -/
theorem bjerrum_threshold {N_A L : ℝ} (hN : 0 < N_A) (hL : 0 < L) :
    Tendsto (fun a => 4 * π * N_A * L ^ 3 * (∫ y in (2:ℝ)..L / a, exp y / y ^ 4) /
        (4 * π * N_A * exp 2 * (L / 2) ^ 2 * (L / 2 - a))) (𝓝[<] (L / 2)) (𝓝 1) := by
  have hs := hasDerivAt_bjerrum_integral.tendsto_slope_zero_right
  simp only [intervalIntegral.integral_same, sub_zero, smul_eq_mul] at hs
  -- `t(a) = L/a − 2 → 0⁺`
  have ht : Tendsto (fun a => L / a - 2) (𝓝[<] (L / 2)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : ContinuousAt (fun a => L / a - 2) (L / 2) :=
        (continuousAt_const.div continuousAt_id (by change L / 2 ≠ 0; positivity)).sub
          continuousAt_const
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (L / 2)))
      simpa [show L / (L / 2) - 2 = 0 by field_simp; norm_num] using this
    · filter_upwards [Ioo_mem_nhdsLT (show L / 4 < L / 2 by linarith)] with a ha
      have ha0 : 0 < a := by linarith [ha.1]
      rw [Set.mem_Ioi, sub_pos, lt_div_iff₀ ha0]; linarith [ha.2]
  -- the prefactor `8L/(e² a) → 16/e²`
  have hpre : Tendsto (fun a => 8 * L / (exp 2 * a)) (𝓝[<] (L / 2))
      (𝓝 (8 * L / (exp 2 * (L / 2)))) := by
    have hc : ContinuousAt (fun a => 8 * L / (exp 2 * a)) (L / 2) :=
      continuousAt_const.div (continuousAt_const.mul continuousAt_id)
        (by change exp 2 * (L / 2) ≠ 0; positivity)
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have h := hpre.mul (hs.comp ht)
  rw [show 8 * L / (exp 2 * (L / 2)) * (exp 2 / 2 ^ 4) = 1 by field_simp; norm_num] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show L / 4 < L / 2 by linarith)] with a ha
  have ha0 : 0 < a := by linarith [ha.1]
  have hqa : 0 < L / 2 - a := by linarith [ha.2]
  simp only [Function.comp]
  rw [show 2 + (L / a - 2) = L / a by ring]
  have hb : L / a - 2 = 2 * (L / 2 - a) / a := by field_simp
  rw [hb]
  field_simp
  ring

/-! ## Units -/

open Dim

/-- `N_A L³` is an association constant, m³ mol⁻¹. -/
theorem dim_bjerrum : N⁻¹ * L ^ (3 : ℤ) = concentration⁻¹ := by dim_eq

/-- The Bjerrum length is a length: `e²/(ε₀ k_B T)` with `ε₀` in F m⁻¹. -/
theorem dim_bjerrum_length :
    charge * charge / ((charge * charge * energy⁻¹ * L⁻¹) * (energy * Θ⁻¹) * Θ) = L := by dim_eq

end Stoodfast.Chemistry.Bjerrum

end

#print axioms Stoodfast.Chemistry.Bjerrum.bjerrum_q_eq
#print axioms Stoodfast.Chemistry.Bjerrum.hasDerivAt_bjerrum_integral
#print axioms Stoodfast.Chemistry.Bjerrum.bjerrum_threshold
#print axioms Stoodfast.Chemistry.Bjerrum.dim_bjerrum
