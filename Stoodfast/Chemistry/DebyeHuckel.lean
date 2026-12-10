/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Chemistry.Electrolyte

/-!
# Chemistry layer · the Debye–Hückel activity coefficient (extended law)

  `γ± = exp(− |z₊z₋| e² κ / (8π ε₀ ε_r k_B T (1 + κ a)))`,
  `κ = √(2 e² N_A I/(ε₀ ε_r k_B T))`,

with ionic strength `I` (mol m⁻³) and ion-size parameter `a`. The screening constant `κ` is
the inverse of the Debye length of `Electrolyte.lean` (`kappa_eq_inv_debyeLength`).

Sources: P. Debye and E. Hückel, *Phys. Z.* 24 (1923) 185–206; R. A. Robinson and
R. H. Stokes, *Electrolyte Solutions*, 2nd ed. (Butterworths, 1959), ch. 4 (to check).

## Main results

* `kappa_eq_inv_debyeLength`: `κ = 1/λ_D`.
* `spec_debye_huckel_limiting_law`: dilute limit, `ln γ / ln γ_limiting → 1` as `I → 0⁺`,
  where `γ_limiting = exp(−|z₊z₋| e² κ/(8π ε₀ ε_r k_B T))` is the Debye–Hückel limiting law
  (the ratio is exactly `1/(1 + κ a)`).
* `spec_debye_huckel_short_screening`: `γ → exp(−|z₊z₋| e²/(8π ε₀ ε_r k_B T a))` as `I → ∞`
  (`κ a ≫ 1`).

## Assumptions

The formula itself.

## Not proved

Its derivation from the linearised Poisson–Boltzmann equation around a central ion and the
charging process (only the linearisation itself is proved, in `Electrolyte.lean`); the range
of validity of the law (it is a dilute-solution theory; the `I → ∞` statement is a property
of the formula, not of real solutions).
-/

noncomputable section

namespace Stoodfast.Chemistry.DebyeHuckel

open Real Filter Topology Stoodfast.Chemistry.Electrolyte

/-- The screening constant `κ = √(2 e² N_A I/(ε₀ ε_r k_B T))`. -/
def kappa (eps0 eps_r k_B T N_A e I : ℝ) : ℝ :=
  sqrt (2 * e ^ 2 * N_A * I / (eps0 * eps_r * k_B * T))

/-- `κ` is the inverse Debye length. -/
theorem kappa_eq_inv_debyeLength {eps0 eps_r k_B T N_A e I : ℝ} (h0 : 0 < eps0)
    (hr : 0 < eps_r) (hk : 0 < k_B) (hT : 0 < T) (hN : 0 < N_A) (he : 0 < e) (hI : 0 < I) :
    kappa eps0 eps_r k_B T N_A e I = 1 / debyeLength eps0 eps_r k_B T N_A e I := by
  unfold kappa debyeLength
  rw [one_div, ← sqrt_inv]
  congr 1
  field_simp

/-- The spec's activity coefficient. -/
def gammaDH (zz e N_A I eps0 eps_r k_B T a : ℝ) : ℝ :=
  exp (-zz * e ^ 2 * sqrt (2 * e ^ 2 * N_A * I / (eps0 * eps_r * k_B * T)) /
    (8 * π * eps0 * eps_r * k_B * T *
      (1 + a * sqrt (2 * e ^ 2 * N_A * I / (eps0 * eps_r * k_B * T)))))

/-- **Dilute limit (Debye–Hückel limiting law)**: `ln γ / ln γ_lim → 1` as `I → 0⁺`. -/
theorem spec_debye_huckel_limiting_law {zz e N_A eps0 eps_r k_B T a : ℝ} (hz : 0 < zz)
    (he : 0 < e) (hN : 0 < N_A) (h0 : 0 < eps0) (hr : 0 < eps_r) (hk : 0 < k_B) (hT : 0 < T)
    (ha : 0 ≤ a) :
    Tendsto (fun I => log (exp (-zz * e ^ 2 *
          sqrt (2 * e ^ 2 * N_A * I / (eps0 * eps_r * k_B * T)) /
        (8 * π * eps0 * eps_r * k_B * T *
          (1 + a * sqrt (2 * e ^ 2 * N_A * I / (eps0 * eps_r * k_B * T)))))) /
      log (exp (-zz * e ^ 2 * sqrt (2 * e ^ 2 * N_A * I / (eps0 * eps_r * k_B * T)) /
        (8 * π * eps0 * eps_r * k_B * T)))) (𝓝[>] 0) (𝓝 1) := by
  have hκ : Tendsto (fun I => sqrt (2 * e ^ 2 * N_A * I / (eps0 * eps_r * k_B * T))) (𝓝[>] 0)
      (𝓝 0) := by
    have : Continuous (fun I => sqrt (2 * e ^ 2 * N_A * I / (eps0 * eps_r * k_B * T))) := by
      fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h
  have hr1 : Tendsto (fun I => 1 / (1 + a * sqrt (2 * e ^ 2 * N_A * I / (eps0 * eps_r * k_B * T))))
      (𝓝[>] 0) (𝓝 (1 / (1 + a * 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add (hκ.const_mul a)) (by simp)
  simp only [mul_zero, add_zero, div_one] at hr1
  refine hr1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with I hI
  rw [log_exp, log_exp]
  have hs : 0 < sqrt (2 * e ^ 2 * N_A * I / (eps0 * eps_r * k_B * T)) :=
    sqrt_pos.mpr (by have : (0:ℝ) < I := hI; positivity)
  have h1 : 0 < 1 + a * sqrt (2 * e ^ 2 * N_A * I / (eps0 * eps_r * k_B * T)) := by positivity
  field_simp

/-- **Short screening length (`κ a ≫ 1`)**: `γ → exp(−zz e²/(8π ε₀ ε_r k_B T a))` as `I → ∞`. -/
theorem spec_debye_huckel_short_screening {zz e N_A eps0 eps_r k_B T a : ℝ} (he : 0 < e)
    (hN : 0 < N_A) (h0 : 0 < eps0) (hr : 0 < eps_r) (hk : 0 < k_B) (hT : 0 < T) (ha : 0 < a) :
    Tendsto (fun I => exp (-zz * e ^ 2 * sqrt (2 * e ^ 2 * N_A * I / (eps0 * eps_r * k_B * T)) /
        (8 * π * eps0 * eps_r * k_B * T *
          (1 + a * sqrt (2 * e ^ 2 * N_A * I / (eps0 * eps_r * k_B * T))))))
      atTop (𝓝 (exp (-zz * e ^ 2 / (8 * π * eps0 * eps_r * k_B * T * a)))) := by
  set C := 8 * π * eps0 * eps_r * k_B * T with hC
  have hCpos : 0 < C := by positivity
  have hκ : Tendsto (fun I => sqrt (2 * e ^ 2 * N_A * I / (eps0 * eps_r * k_B * T))) atTop
      atTop := by
    apply tendsto_sqrt_atTop.comp
    have : 0 < 2 * e ^ 2 * N_A / (eps0 * eps_r * k_B * T) := by positivity
    have h := tendsto_id.const_mul_atTop this
    refine h.congr' ?_
    filter_upwards with I
    simp only [id]; ring
  -- `κ/(1 + κ a) = 1/(κ⁻¹ + a) → 1/a`
  have hg : Tendsto (fun κ : ℝ => -zz * e ^ 2 / (C * (κ⁻¹ + a))) atTop
      (𝓝 (-zz * e ^ 2 / (C * (0 + a)))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.add_const a))
      (by rw [zero_add]; positivity)
  rw [zero_add] at hg
  refine ((continuous_exp.tendsto _).comp (hg.comp hκ)).congr' ?_
  filter_upwards [hκ.eventually (eventually_gt_atTop 0)] with I hI
  simp only [Function.comp]
  congr 1
  set κ := sqrt (2 * e ^ 2 * N_A * I / (eps0 * eps_r * k_B * T))
  field_simp

/-! ## Units -/

open Dim

/-- `e² κ/(ε₀ ε_r k_B T)` is dimensionless when `κ` is an inverse length. -/
theorem dim_debye_huckel_exponent :
    charge * charge * L⁻¹ / ((charge * charge * energy⁻¹ * L⁻¹) * (energy * Θ⁻¹) * Θ) = 1 := by
  dim_eq

end Stoodfast.Chemistry.DebyeHuckel

end

#print axioms Stoodfast.Chemistry.DebyeHuckel.kappa_eq_inv_debyeLength
#print axioms Stoodfast.Chemistry.DebyeHuckel.spec_debye_huckel_limiting_law
#print axioms Stoodfast.Chemistry.DebyeHuckel.spec_debye_huckel_short_screening
#print axioms Stoodfast.Chemistry.DebyeHuckel.dim_debye_huckel_exponent
