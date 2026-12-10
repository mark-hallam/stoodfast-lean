/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Constants

/-!
# Chemistry layer · Henry's electrophoretic mobility: the Hückel limit

Henry's function for a sphere of radius `a` at low zeta potential, in Ohshima's closed form,

  `μ = (ε_r ε₀ ζ/η) (2/3) (1 + x²/16 − 5x³/48 − x⁴/96 + x⁵/96 + (x⁴/8 − x⁶/96) E(x))`,
  `x = κ a`,   `E(x) = ∫₀^∞ e^{−u}/(x + u) du`.

Sources: D. C. Henry, *Proc. R. Soc. Lond. A* 133 (1931) 106–129; H. Ohshima, *J. Colloid
Interface Sci.* 168 (1994) 269–271 (the closed form) (to check).

## Main results

* `expInt_nonneg`, `expInt_le`: `0 ≤ E(x) ≤ 1/x` for `x > 0` (so `E` is finite).
* `spec_henry_huckel`: **Hückel limit**, `μ → 2 ε_r ε₀ ζ/(3η)` as `x = κa → 0⁺`
  (the `E` terms vanish because `x⁴ E(x) ≤ x³`).
* `dim_henry_mobility`: `ε₀ ζ/η` is an electrophoretic mobility (m² V⁻¹ s⁻¹).

## Not proved

The Smoluchowski limit `μ → ε_r ε₀ ζ/η` as `κa → ∞` (it needs the asymptotic expansion of
`E(x)` to third order, `E(x) = 1/x − 1/x² + 2/x³ − …`, and a delicate cancellation);
Henry's derivation itself (linearised electrokinetics around a sphere).
-/

noncomputable section

namespace Stoodfast.Chemistry.Henry

open Real Filter Topology Set MeasureTheory

/-- The exponential integral appearing in Henry's function, `E(x) = ∫₀^∞ e^{−u}/(x + u) du`. -/
def expInt (x : ℝ) : ℝ := ∫ u in Ioi (0:ℝ), exp (-u) / (x + u)

/-- For `x > 0`, `u ↦ e^{−u}/(x + u)` is integrable on `(0, ∞)`. -/
theorem expInt_integrable {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u => exp (-u) / (x + u)) (Ioi 0) := by
  have hb : IntegrableOn (fun u => exp (-u) / x) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).div_const x
  refine hb.mono' ?_ ?_
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro u hu
    apply ContinuousAt.continuousWithinAt
    have hu' : (0:ℝ) < u := hu
    exact (continuous_exp.continuousAt.comp continuousAt_neg).div
      (continuousAt_const.add continuousAt_id) (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : (0:ℝ) < u := hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (exp_pos _).le hx (by linarith)

/-- For `x > 0`, `E(x) ≥ 0`. -/
theorem expInt_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ expInt x := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro u hu
  have hu' : (0:ℝ) < u := hu
  positivity

/-- For `x > 0`, `E(x) ≤ 1/x`. -/
theorem expInt_le {x : ℝ} (hx : 0 < x) : expInt x ≤ 1 / x := by
  have h : expInt x ≤ ∫ u in Ioi (0:ℝ), exp (-u) / x := by
    apply setIntegral_mono_on (expInt_integrable hx) ((integrableOn_exp_neg_Ioi 0).div_const x)
      measurableSet_Ioi
    intro u hu
    have hu' : (0:ℝ) < u := hu
    exact div_le_div_of_nonneg_left (exp_pos _).le hx (by linarith)
  rw [integral_div, integral_exp_neg_Ioi_zero] at h
  exact h

/-- **Hückel limit** of Henry's mobility (`x = κa → 0⁺`). -/
theorem spec_henry_huckel (eps_r eps0 zeta_p eta : ℝ) :
    Tendsto (fun x => eps_r * eps0 * zeta_p / eta * (2 / 3) *
        (1 + x ^ 2 / 16 - 5 * x ^ 3 / 48 - x ^ 4 / 96 + x ^ 5 / 96 +
          (x ^ 4 / 8 - x ^ 6 / 96) * ∫ u in Ioi (0:ℝ), exp (-u) / (x + u)))
      (𝓝[>] 0) (𝓝 (2 * eps_r * eps0 * zeta_p / (3 * eta))) := by
  -- the `E` term tends to `0`
  have hE : Tendsto (fun x => (x ^ 4 / 8 - x ^ 6 / 96) * expInt x) (𝓝[>] 0) (𝓝 0) := by
    have hb : Tendsto (fun x : ℝ => x ^ 3 / 8 + x ^ 5 / 96) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous (fun x : ℝ => x ^ 3 / 8 + x ^ 5 / 96) := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    apply squeeze_zero_norm' _ hb
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : (0:ℝ) < x := hx
    have h0 := expInt_nonneg hx0
    have h1 := expInt_le hx0
    rw [Real.norm_eq_abs, abs_mul]
    calc |x ^ 4 / 8 - x ^ 6 / 96| * |expInt x|
        ≤ (x ^ 4 / 8 + x ^ 6 / 96) * (1 / x) := by
          apply mul_le_mul _ _ (abs_nonneg _) (by positivity)
          · rw [abs_le]; constructor <;> nlinarith [pow_pos hx0 4, pow_pos hx0 6]
          · rw [abs_of_nonneg h0]; exact h1
      _ = x ^ 3 / 8 + x ^ 5 / 96 := by field_simp
  have hpoly : Tendsto (fun x : ℝ => 1 + x ^ 2 / 16 - 5 * x ^ 3 / 48 - x ^ 4 / 96 + x ^ 5 / 96)
      (𝓝[>] 0) (𝓝 1) := by
    have : Continuous (fun x : ℝ => 1 + x ^ 2 / 16 - 5 * x ^ 3 / 48 - x ^ 4 / 96 + x ^ 5 / 96) := by
      fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have h := (hpoly.add hE).const_mul (eps_r * eps0 * zeta_p / eta * (2 / 3))
  rw [add_zero, mul_one, show eps_r * eps0 * zeta_p / eta * (2 / 3) =
    2 * eps_r * eps0 * zeta_p / (3 * eta) by ring] at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  simp only [expInt]
  ring

/-! ## Units -/

open Dim

/-- `ε₀ ζ / η` (F m⁻¹ · V / (Pa s)) is a mobility, m² V⁻¹ s⁻¹. -/
theorem dim_henry_mobility :
    (charge * charge * energy⁻¹ * L⁻¹) * voltage / viscosity = mobility := by dim_eq

end Stoodfast.Chemistry.Henry

end

#print axioms Stoodfast.Chemistry.Henry.expInt_le
#print axioms Stoodfast.Chemistry.Henry.spec_henry_huckel
#print axioms Stoodfast.Chemistry.Henry.dim_henry_mobility
