/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Thermodynamics.IdealGas

/-!
# Physics layer · thermodynamics · the air-standard Diesel cycle

The air-standard Diesel cycle for `n` moles of an ideal gas with constant molar heat
capacities `C_V` and `C_p = γ C_V` (Y. A. Çengel and M. A. Boles, *Thermodynamics: An
Engineering Approach*, 8th ed., McGraw-Hill 2015, section 9-6 — to check):

1 → 2  reversible adiabatic compression from `V₁` to `V₂ = V₁/r`;
2 → 3  heat addition at constant pressure from `V₂` to `V₃ = r_c V₂`;
3 → 4  reversible adiabatic expansion from `V₃` back to `V₄ = V₁`;
4 → 1  heat rejection at constant volume.

Heat in `Q_in = n C_p (T₃ − T₂)`, heat out `Q_out = n C_V (T₄ − T₁)`, efficiency
`η = 1 − Q_out/Q_in`.

## Main definitions

* `dieselEfficiency`: `η = 1 − (r_c^γ − 1)/(γ r^(γ−1) (r_c − 1))`.

## Main results

* `diesel_efficiency`: with the two adiabats taken as *any* solutions of the adiabatic
  equation `dT/dV = −(γ − 1) T/V` (from `IdealGas`) and the isobar from `p V = n R T`,
  `η = 1 − (r_c^γ − 1)/(γ r^(γ−1) (r_c − 1))`, the spec `diesel-cycle-efficiency`.
* `tendsto_rpow_sub_one_div`: `(r_c^γ − 1)/(r_c − 1) → γ` as `r_c → 1`.
* `tendsto_diesel_otto`: as `r_c → 1` the efficiency tends to the Otto value `1 − r^(1−γ)`.
* `tendsto_diesel_large_r`: as `r → ∞` (for `γ > 1`) the efficiency tends to 1.

## Assumptions

Ideal gas, constant heat capacities, reversible adiabats and the air-standard idealisation
(heat addition and rejection replace combustion and exhaust).

## Not proved

Anything about real engines.
-/

noncomputable section

namespace Stoodfast.Physics.Thermo

open Real Set Filter Topology

/-- The spec's exact form `1 − (r_c^γ − 1)/(γ r^(γ−1) (r_c − 1))`. -/
def dieselEfficiency (r rc γ : ℝ) : ℝ := 1 - (rc ^ γ - 1) / (γ * r ^ (γ - 1) * (rc - 1))

/-- **Diesel efficiency from the ideal-gas cycle.** -/
theorem diesel_efficiency {Tc Te : ℝ → ℝ} {n R Cv γ V₁ r rc : ℝ} (hn : n ≠ 0) (hCv : Cv ≠ 0)
    (hγ : γ ≠ 0) (hV₁ : 0 < V₁) (hr : 0 < r) (hrc : 1 < rc) (hR : R ≠ 0)
    (hTc : ∀ V, 0 < V → HasDerivAt Tc (-(γ - 1) / V * Tc V) V)
    (hTe : ∀ V, 0 < V → HasDerivAt Te (-(γ - 1) / V * Te V) V)
    (hT₁ : 0 < Tc V₁)
    (hisobar : idealPressure n R (Tc (V₁ / r)) (V₁ / r) =
      idealPressure n R (Te (rc * (V₁ / r))) (rc * (V₁ / r))) :
    1 - n * Cv * (Te V₁ - Tc V₁) / (n * (γ * Cv) * (Te (rc * (V₁ / r)) - Tc (V₁ / r))) =
      dieselEfficiency r rc γ := by
  set V₂ := V₁ / r with hV₂def
  have hV₂ : 0 < V₂ := div_pos hV₁ hr
  have hV₃ : 0 < rc * V₂ := mul_pos (by linarith) hV₂
  -- the two adiabats
  have h12 := adiabat_TV_const hV₁ hTc V₂ hV₂
  have h34 := adiabat_TV_const hV₃ hTe V₁ hV₁
  -- the isobar: T₃ = r_c T₂
  have h23 : Te (rc * V₂) = rc * Tc V₂ := by
    unfold idealPressure at hisobar
    field_simp at hisobar
    rw [mul_comm V₂ rc] at hisobar
    linarith
  -- powers
  have hpV₂ : V₂ ^ (γ - 1) = V₁ ^ (γ - 1) / r ^ (γ - 1) := div_rpow hV₁.le hr.le _
  have hpV₃ : (rc * V₂) ^ (γ - 1) = rc ^ (γ - 1) * (V₁ ^ (γ - 1) / r ^ (γ - 1)) := by
    rw [mul_rpow (by linarith) hV₂.le, hpV₂]
  have hV1p : 0 < V₁ ^ (γ - 1) := rpow_pos_of_pos hV₁ _
  have hrp : 0 < r ^ (γ - 1) := rpow_pos_of_pos hr _
  have hrcp : 0 < rc ^ (γ - 1) := rpow_pos_of_pos (by linarith) _
  have hT₂ : Tc V₂ = Tc V₁ * r ^ (γ - 1) := by
    rw [hpV₂] at h12
    field_simp at h12
    linear_combination h12
  have hT₄ : Te V₁ = Tc V₁ * rc ^ γ := by
    rw [hpV₃, h23, hT₂] at h34
    have hγp : rc ^ γ = rc * rc ^ (γ - 1) := by
      rw [rpow_sub_one (by linarith : rc ≠ 0)]; field_simp
    rw [hγp]
    field_simp at h34
    linear_combination h34
  rw [h23, hT₂, hT₄, dieselEfficiency]
  have hrc1 : rc - 1 ≠ 0 := by linarith
  field_simp

/-- `(r_c^γ − 1)/(r_c − 1) → γ` as `r_c → 1`. -/
theorem tendsto_rpow_sub_one_div (γ : ℝ) :
    Tendsto (fun rc : ℝ => (rc ^ γ - 1) / (rc - 1)) (𝓝[≠] 1) (𝓝 γ) := by
  have hd : HasDerivAt (fun x : ℝ => x ^ γ - 1) γ 1 := by
    have h := (hasDerivAt_rpow_const (x := (1:ℝ)) (p := γ) (Or.inl one_ne_zero)).sub_const 1
    simpa using h
  exact tendsto_slope_of_eq_zero' hd (by simp)
where
  tendsto_slope_of_eq_zero' {f : ℝ → ℝ} {d x : ℝ} (hf : HasDerivAt f d x) (h0 : f x = 0) :
      Tendsto (fun y => f y / (y - x)) (𝓝[≠] x) (𝓝 d) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hf
    refine h.congr' (Eventually.of_forall fun y => ?_)
    rw [slope_def_field, h0, sub_zero]

/-- **Otto limit** `r_c → 1`: `η → 1 − r^(1−γ)`. -/
theorem tendsto_diesel_otto (r γ : ℝ) (hr : 0 < r) (hγ : γ ≠ 0) :
    Tendsto (fun rc => dieselEfficiency r rc γ) (𝓝[≠] 1) (𝓝 (1 - r ^ (1 - γ))) := by
  have hrp : 0 < r ^ (γ - 1) := rpow_pos_of_pos hr _
  have h := ((tendsto_rpow_sub_one_div γ).div_const (γ * r ^ (γ - 1))).const_sub 1
  have hval : γ / (γ * r ^ (γ - 1)) = r ^ (1 - γ) := by
    rw [show 1 - γ = -(γ - 1) by ring, rpow_neg hr.le]
    field_simp
  rw [hval] at h
  refine h.congr' (Eventually.of_forall fun rc => ?_)
  simp only [dieselEfficiency]
  rw [div_div, mul_comm (rc - 1)]

/-- **Large compression ratio** `r → ∞` (for `γ > 1`, `r_c ≠ 1`): `η → 1`. -/
theorem tendsto_diesel_large_r (rc γ : ℝ) (hγ : 1 < γ) :
    Tendsto (fun r => dieselEfficiency r rc γ) atTop (𝓝 1) := by
  have hp : Tendsto (fun r : ℝ => r ^ (γ - 1)) atTop atTop := tendsto_rpow_atTop (by linarith)
  have h0 : Tendsto (fun r : ℝ => (rc ^ γ - 1) / (γ * (rc - 1)) * (r ^ (γ - 1))⁻¹) atTop
      (𝓝 0) := by
    simpa using (hp.inv_tendsto_atTop).const_mul ((rc ^ γ - 1) / (γ * (rc - 1)))
  have h := h0.const_sub 1
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun r => ?_)
  simp only [dieselEfficiency]
  congr 1
  rw [mul_right_comm γ, ← div_div (rc ^ γ - 1) (γ * (rc - 1)), div_eq_mul_inv _ (r ^ (γ - 1))]

end Stoodfast.Physics.Thermo

end

#print axioms Stoodfast.Physics.Thermo.diesel_efficiency
#print axioms Stoodfast.Physics.Thermo.tendsto_diesel_otto
#print axioms Stoodfast.Physics.Thermo.tendsto_diesel_large_r
