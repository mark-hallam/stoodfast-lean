/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Chemistry layer · Marcus–Hush–Chidsey electrode kinetics: the large-overpotential limit

The reduction rate constant at a metal electrode, integrating Marcus' Gaussian over the
Fermi–Dirac occupation of the metal states (energies in units of `k_B T`):

  `k(η) = A ∫_{−∞}^{∞} exp(−(x − λ/(k_BT) + eη/(k_BT))² / (4λ/(k_BT))) / (1 + eˣ) dx`.

Source: C. E. D. Chidsey, *Science* 251 (1991) 919–922; N. S. Hush, *J. Chem. Phys.* 28 (1958)
962; R. A. Marcus, *J. Chem. Phys.* 24 (1956) 966 (to check).

## Main results

* `spec_mhc_saturation`: as the (cathodic) overpotential `η → ∞` the rate saturates at
  `A √(4π λ/(k_B T))`: there is no Marcus inverted region at a metal electrode. Proof: shift
  the variable to the centre of the Gaussian, then dominated convergence (the Gaussian
  dominates, the Fermi factor tends to 1 pointwise), then the Gaussian integral.

## Not proved

The Marcus–Gerischer (large-`λ`) limit with its `π/sin` prefactor (a second-order
saddle-point expansion); the microscopic derivation of the integrand.
-/

noncomputable section

namespace Stoodfast.Chemistry.MarcusHushChidsey

open Real Filter Topology MeasureTheory

/-- **Saturation at large cathodic overpotential**: `k(η) → A √(4π λ/(k_B T))` as `η → ∞`. -/
theorem spec_mhc_saturation {A lam k_B T e : ℝ} (hl : 0 < lam) (hk : 0 < k_B) (hT : 0 < T)
    (he : 0 < e) :
    Tendsto (fun eta => A * ∫ x, exp (-(x - lam / (k_B * T) + e * eta / (k_B * T)) ^ 2 /
        (4 * lam / (k_B * T))) / (1 + exp x)) atTop
      (𝓝 (A * sqrt (4 * π * lam / (k_B * T)))) := by
  set ℓ := lam / (k_B * T) with hℓ
  have hℓpos : 0 < ℓ := by positivity
  set b := 1 / (4 * ℓ) with hb
  have hbpos : 0 < b := by positivity
  -- centre of the Gaussian, `s(η) = ℓ − eη/(k_B T) → −∞`
  set s : ℝ → ℝ := fun eta => ℓ - e * eta / (k_B * T) with hs
  have hs_bot : Tendsto s atTop atBot := by
    have : 0 < e / (k_B * T) := by positivity
    refine (tendsto_atBot_add_const_left _ ℓ (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop this))).congr' ?_
    filter_upwards with eta
    simp only [hs, Function.comp, id]; ring
  -- rewrite each integral around the centre
  have hshift : ∀ eta, ∫ x, exp (-(x - lam / (k_B * T) + e * eta / (k_B * T)) ^ 2 /
      (4 * lam / (k_B * T))) / (1 + exp x) =
      ∫ v, exp (-b * v ^ 2) / (1 + exp (v + s eta)) := by
    intro eta
    rw [← integral_add_right_eq_self
      (fun x => exp (-(x - lam / (k_B * T) + e * eta / (k_B * T)) ^ 2 /
        (4 * lam / (k_B * T))) / (1 + exp x)) (s eta)]
    congr 1; funext v
    congr 2
    simp only [hs, hb, hℓ]
    field_simp
    ring
  have hlim : Tendsto (fun eta => ∫ v, exp (-b * v ^ 2) / (1 + exp (v + s eta))) atTop
      (𝓝 (∫ v, exp (-b * v ^ 2) / (1 + 0))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun v => exp (-b * v ^ 2))
    · filter_upwards with eta
      apply Continuous.aestronglyMeasurable
      have h1 : Continuous (fun v : ℝ => exp (-b * v ^ 2)) := by fun_prop
      have h2 : Continuous (fun v : ℝ => 1 + exp (v + s eta)) := by fun_prop
      exact h1.div h2 (fun v => by have := exp_pos (v + s eta); linarith)
    · filter_upwards with eta
      filter_upwards with v
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      apply div_le_self (exp_pos _).le
      linarith [exp_pos (v + s eta)]
    · exact integrable_exp_neg_mul_sq hbpos
    · filter_upwards with v
      apply tendsto_const_nhds.div _ (by norm_num)
      apply tendsto_const_nhds.add
      exact tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ v hs_bot)
  simp only [add_zero, div_one, integral_gaussian] at hlim
  have h := hlim.const_mul A
  rw [show π / b = 4 * π * lam / (k_B * T) by rw [hb, hℓ]; field_simp] at h
  refine h.congr' (Eventually.of_forall fun eta => ?_)
  simp only
  rw [hshift eta]

end Stoodfast.Chemistry.MarcusHushChidsey

end

#print axioms Stoodfast.Chemistry.MarcusHushChidsey.spec_mhc_saturation
