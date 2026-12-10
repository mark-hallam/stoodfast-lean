/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · nuclear · Doppler broadening of a Breit–Wigner resonance (the ψ function)

**Formula (cited definition).** For a target gas with Maxwellian thermal motion, the
Doppler-broadened single-level Breit–Wigner line shape is

  `ψ(x, ξ) = (1/√π) ∫_{−∞}^{∞} e^{−u²} / (1 + (x + 2u/ξ)²) du`,

with `x = 2(E − E₀)/Γ` and `ξ = Γ/Δ` (natural over Doppler width) (H. A. Bethe and
G. Placzek, *Phys. Rev.* 51, 450 (1937); J. R. Lamarsh, *Introduction to Nuclear Reactor
Theory* (1966), §2, to check). It is taken as a definition (the free-gas averaging is NOT
reproduced).

## Main results

No `sorry`, no new axioms.
* `psi_cold`: cold target, `ψ(x, ξ) → 1/(1 + x²)` as `ξ → ∞` (the bare Lorentzian), by
  dominated convergence and the Gaussian integral.
* `psi_hot`: hot target, `ψ(x, ξ) / ((√π ξ/2) e^{−x²ξ²/4}) → 1` as `ξ → 0⁺` (a Gaussian line
  of height `√π ξ/2`), by the substitution `u = (v − x) ξ/2`, dominated convergence and
  `∫ dv/(1 + v²) = π`.

## Not proved

The derivation from the free-gas model; the next correction term.
-/

noncomputable section

namespace Stoodfast.Fields.Nuclear.DopplerBroadening

open Real Filter Topology MeasureTheory

/-- `ψ(x, ξ) = (1/√π) ∫ e^{−u²}/(1 + (x + 2u/ξ)²) du`. -/
def psi (x ξ : ℝ) : ℝ := (∫ u, exp (-u ^ 2) / (1 + (x + 2 * u / ξ) ^ 2)) / √π

/-- The Gaussian `u ↦ e^{−u²}` is integrable on `ℝ`. -/
lemma integrable_gauss : Integrable (fun u : ℝ => exp (-u ^ 2)) := by
  simpa using integrable_exp_neg_mul_sq (b := 1) one_pos

/-- The Gaussian integral `∫ e^{−u²} du = √π`. -/
lemma integral_gauss : ∫ u : ℝ, exp (-u ^ 2) = √π := by
  simpa using integral_gaussian 1

/-- Cold target (spec `limits[0]`): `ψ(x, ξ) → 1/(1 + x²)` as `ξ → ∞`. -/
theorem psi_cold (x : ℝ) : Tendsto (psi x) atTop (𝓝 (1 / (1 + x ^ 2))) := by
  have hlim : Tendsto (fun ξ => ∫ u, exp (-u ^ 2) / (1 + (x + 2 * u / ξ) ^ 2)) atTop
      (𝓝 (∫ u, exp (-u ^ 2) / (1 + (x + 2 * 0) ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => exp (-u ^ 2))
      (Eventually.of_forall fun ξ => ?_) (Eventually.of_forall fun ξ => ?_) integrable_gauss ?_
    · exact (Continuous.aestronglyMeasurable (by
        refine continuous_exp.comp (continuous_neg.comp (continuous_pow 2)) |>.div ?_ ?_
        · fun_prop
        · intro u; positivity))
    · refine Eventually.of_forall fun u => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_self (exp_pos _).le (by nlinarith [sq_nonneg (x + 2 * u / ξ)])
    · refine Eventually.of_forall fun u => ?_
      have h : Tendsto (fun ξ : ℝ => 2 * u / ξ) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have := ((((h.const_add x).pow 2).const_add 1).inv₀ (by positivity)).const_mul (exp (-u ^ 2))
      simp only [mul_zero, add_zero] at this ⊢
      simpa [div_eq_mul_inv] using this
  have := hlim.div_const √π
  convert this using 2
  · rfl
  rw [mul_zero, add_zero, integral_div, integral_gauss]
  have : 0 < √π := Real.sqrt_pos.2 pi_pos
  field_simp

/-- The substitution `u = (v − x) ξ/2`. -/
lemma integral_subst (x : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∫ u, exp (-u ^ 2) / (1 + (x + 2 * u / ξ) ^ 2) =
      ξ / 2 * ∫ v, exp (-(ξ / 2 * (v - x)) ^ 2) / (1 + v ^ 2) := by
  set c := ξ / 2 with hc
  have hc0 : 0 < c := by positivity
  have h1 := Measure.integral_comp_mul_left
    (fun u : ℝ => exp (-u ^ 2) / (1 + (x + 2 * u / ξ) ^ 2)) c
  rw [abs_of_pos (inv_pos.2 hc0), smul_eq_mul] at h1
  have h2 : (fun w : ℝ => exp (-(c * w) ^ 2) / (1 + (x + 2 * (c * w) / ξ) ^ 2)) =
      fun w => (fun v : ℝ => exp (-(c * (v - x)) ^ 2) / (1 + v ^ 2)) (w + x) := by
    funext w
    simp only [add_sub_cancel_right]
    congr 2
    rw [hc]; field_simp; ring
  rw [h2, integral_add_right_eq_self
    (fun v : ℝ => exp (-(c * (v - x)) ^ 2) / (1 + v ^ 2)) x] at h1
  rw [h1, ← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]

/-- Hot target (spec `limits[1]`): `ψ / ((√π ξ/2) e^{−x²ξ²/4}) → 1` as `ξ → 0⁺`. -/
theorem psi_hot (x : ℝ) :
    Tendsto (fun ξ => psi x ξ / (√π * ξ / 2 * exp (-x ^ 2 * ξ ^ 2 / 4))) (𝓝[>] 0) (𝓝 1) := by
  set F : ℝ → ℝ → ℝ := fun ξ v => exp (-(ξ / 2 * (v - x)) ^ 2) * exp (x ^ 2 * ξ ^ 2 / 4) /
    (1 + v ^ 2) with hF
  have hlim : Tendsto (fun ξ => ∫ v, F ξ v) (𝓝[>] 0) (𝓝 (∫ v, (1 + v ^ 2)⁻¹)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun v => exp (x ^ 2) * (1 + v ^ 2)⁻¹) (Eventually.of_forall fun ξ => ?_) ?_
      (integrable_inv_one_add_sq.const_mul _) ?_
    · have hn : Continuous
          (fun v : ℝ => exp (-(ξ / 2 * (v - x)) ^ 2) * exp (x ^ 2 * ξ ^ 2 / 4)) := by
        fun_prop
      have hd : Continuous (fun v : ℝ => 1 + v ^ 2) := by fun_prop
      exact (hn.div hd (fun v => by positivity)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with ξ hξ
      refine Eventually.of_forall fun v => ?_
      simp only [hF]
      rw [Real.norm_of_nonneg (by positivity), ← exp_add, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (by positivity)
      have h1 : ξ ^ 2 / 4 ≤ 1 := by nlinarith [hξ.1, hξ.2]
      nlinarith [sq_nonneg (ξ / 2 * (v - x)), sq_nonneg x]
    · refine Eventually.of_forall fun v => ?_
      have hc : Continuous (fun ξ => F ξ v) := by simp only [hF]; fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [hF] using this
  rw [integral_univ_inv_one_add_sq] at hlim
  have := hlim.div_const π
  rw [div_self pi_ne_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ (hξ : 0 < ξ)
  unfold psi
  rw [integral_subst x hξ]
  have hF' : ∫ v, F ξ v = exp (x ^ 2 * ξ ^ 2 / 4) *
      ∫ v, exp (-(ξ / 2 * (v - x)) ^ 2) / (1 + v ^ 2) := by
    rw [← integral_const_mul]
    congr 1; funext v; simp only [hF]; ring
  rw [hF']
  have hs : 0 < √π := Real.sqrt_pos.2 pi_pos
  have hss : √π * √π = π := Real.mul_self_sqrt pi_pos.le
  rw [show -x ^ 2 * ξ ^ 2 / 4 = -(x ^ 2 * ξ ^ 2 / 4) by ring, exp_neg]
  generalize (∫ v, exp (-(ξ / 2 * (v - x)) ^ 2) / (1 + v ^ 2)) = J
  have := exp_pos (x ^ 2 * ξ ^ 2 / 4)
  field_simp
  rw [Real.sq_sqrt pi_pos.le]

end Stoodfast.Fields.Nuclear.DopplerBroadening

#print axioms Stoodfast.Fields.Nuclear.DopplerBroadening.psi_cold
#print axioms Stoodfast.Fields.Nuclear.DopplerBroadening.psi_hot
