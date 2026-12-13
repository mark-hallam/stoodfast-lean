/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Thermodynamics.HeatEngines

/-!
# Fields · thermodynamics · air-standard Otto, Brayton and dual cycles

The three cycles are built from the reversible adiabat of an ideal gas with constant heat
capacities, which the physics layer already solves (`Stoodfast.Physics.Thermo.adiabat_TV_const`,
from the first-order linear equation `dT/dV = −(γ − 1) T/V`). Each efficiency is
`η = 1 − Q_out/Q_in` with the heats of the constant-volume or constant-pressure legs
(Y. A. Çengel and M. A. Boles, *Thermodynamics: An Engineering Approach*, 8th ed.,
McGraw-Hill 2015, chapter 9 — to check).

## Main results

* `otto_efficiency`: spec `otto-cycle-efficiency`, `η = 1 − r^(1−γ)`, for *any* two solutions
  of the adiabatic equation joined by two constant-volume legs.
* `tendsto_otto_large_r`: `η → 1` as `r → ∞` (`γ > 1`), the spec's limit.
* `adiabat_Tp_const`: every solution of `dT/dp = c T/p` on `p > 0` has `T p · p₁^c = T p₁ · p^c`.
* `brayton_efficiency`: spec `brayton-cycle-efficiency`, `η = 1 − r_p^(−(k−1)/k)`, for any two
  solutions of the adiabatic equation in pressure form joined by two constant-pressure legs.
* `tendsto_brayton_large_rp`: `η → 1` as `r_p → ∞` (`k > 1`), the spec's limit.
* `dual_efficiency`: spec `dual-cycle-efficiency`,
  `η = 1 − (r_p r_c^γ − 1)/((r_p − 1 + γ r_p (r_c − 1)) r^(γ−1))`.
* `dual_unit_cutoff`, `dual_unit_pressure_ratio`: the spec's two limits, exactly: `r_c = 1`
  gives the Otto value and `r_p = 1` gives the Diesel value.

## Assumptions

Ideal gas `p V = n R T`; constant heat capacities with `C_p = γ C_V`; reversible adiabats,
entering as the differential equations `dT/dV = −(γ − 1) T/V` and (Brayton)
`dT/dp = ((k − 1)/k) T/p`; the air-standard idealisation (heat addition and rejection replace
combustion and exhaust).

## Not proved

That the pressure form of the adiabatic equation follows from the first law (it is taken as
the model equation for the Brayton cycle); anything about real engines.
-/

noncomputable section

namespace Stoodfast.Fields.Thermodynamics.GasCycles

open Real Filter Topology Stoodfast.Physics.Thermo

/-! ## Otto cycle -/

/-- **Otto efficiency from the ideal-gas cycle** (spec `otto-cycle-efficiency`). `Tc` and `Te`
are the compression and expansion adiabats (any solutions of `dT/dV = −(γ − 1) T/V`), between
the volumes `V₁` and `V₁/r`; heat `n C_V (T₃ − T₂)` enters and `n C_V (T₄ − T₁)` leaves at
constant volume. Then `η = 1 − Q_out/Q_in = 1 − r^(1−γ)`. -/
theorem otto_efficiency {Tc Te : ℝ → ℝ} {n Cv γ V₁ r : ℝ} (hn : n ≠ 0) (hCv : Cv ≠ 0)
    (hV₁ : 0 < V₁) (hr : 0 < r)
    (hTc : ∀ V, 0 < V → HasDerivAt Tc (-(γ - 1) / V * Tc V) V)
    (hTe : ∀ V, 0 < V → HasDerivAt Te (-(γ - 1) / V * Te V) V)
    (hQ : Te (V₁ / r) ≠ Tc (V₁ / r)) :
    1 - n * Cv * (Te V₁ - Tc V₁) / (n * Cv * (Te (V₁ / r) - Tc (V₁ / r))) =
      1 - r ^ (1 - γ) := by
  have hV₂ : 0 < V₁ / r := div_pos hV₁ hr
  have h12 := adiabat_TV_const hV₁ hTc (V₁ / r) hV₂
  have h34 := adiabat_TV_const hV₁ hTe (V₁ / r) hV₂
  have hpV₂ : (V₁ / r) ^ (γ - 1) = V₁ ^ (γ - 1) / r ^ (γ - 1) := div_rpow hV₁.le hr.le _
  have hV1p : 0 < V₁ ^ (γ - 1) := rpow_pos_of_pos hV₁ _
  have hrp : 0 < r ^ (γ - 1) := rpow_pos_of_pos hr _
  have hr' : r ^ (1 - γ) = (r ^ (γ - 1))⁻¹ := by
    rw [← rpow_neg hr.le]; congr 1; ring
  rw [hpV₂] at h12 h34
  have hT₁ : Tc V₁ = Tc (V₁ / r) / r ^ (γ - 1) := by
    field_simp at h12 ⊢
    linear_combination -h12
  have hT₄ : Te V₁ = Te (V₁ / r) / r ^ (γ - 1) := by
    field_simp at h34 ⊢
    linear_combination -h34
  have hQ' : Te (V₁ / r) - Tc (V₁ / r) ≠ 0 := sub_ne_zero.mpr hQ
  rw [hT₁, hT₄, hr']
  field_simp

/-- Spec limit "very high compression ratio": `1 − r^(1−γ) → 1` as `r → ∞` when `γ > 1`. -/
theorem tendsto_otto_large_r {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (fun r : ℝ => 1 - r ^ (1 - γ)) atTop (𝓝 1) := by
  have h : Tendsto (fun r : ℝ => r ^ (-(γ - 1))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  rw [sub_zero] at h2
  refine h2.congr fun r => ?_
  congr 2
  ring

/-! ## Brayton cycle -/

/-- **The adiabat in pressure form.** Every solution of `dT/dp = c T/p` on `p > 0` satisfies
`T p · p₁^c = T p₁ · p^c`; for the ideal-gas adiabat `c = (k − 1)/k`. A corollary of the
uniqueness theorem for first-order linear equations. -/
theorem adiabat_Tp_const {T : ℝ → ℝ} {c p₁ : ℝ} (hp₁ : 0 < p₁)
    (hT : ∀ p, 0 < p → HasDerivAt T (c / p * T p) p) (p : ℝ) (hp : 0 < p) :
    T p * p₁ ^ c = T p₁ * p ^ c := by
  have hG : ∀ x, 0 < x → HasDerivAt (fun x => c * log x) (c / x) x := by
    intro x hx
    convert (hasDerivAt_log hx.ne').const_mul c using 1
    ring
  have h := eq_mul_exp_of_hasDerivAt_Ioi hp₁ hG hT p hp
  rw [h, rpow_def_of_pos hp, rpow_def_of_pos hp₁, mul_assoc, ← exp_add]
  congr 2
  ring

/-- **Brayton efficiency from the ideal-gas cycle** (spec `brayton-cycle-efficiency`). `Tc`
and `Te` are the compression and expansion adiabats in pressure form (any solutions of
`dT/dp = ((k − 1)/k) T/p`), between the pressures `p₁` and `r_p p₁`; heat `n C_p (T₃ − T₂)`
enters and `n C_p (T₄ − T₁)` leaves at constant pressure. Then
`η = 1 − Q_out/Q_in = 1 − r_p^(−(k−1)/k)`. -/
theorem brayton_efficiency {Tc Te : ℝ → ℝ} {n Cp k p₁ rp : ℝ} (hn : n ≠ 0) (hCp : Cp ≠ 0)
    (hp₁ : 0 < p₁) (hrp : 0 < rp)
    (hTc : ∀ p, 0 < p → HasDerivAt Tc ((k - 1) / k / p * Tc p) p)
    (hTe : ∀ p, 0 < p → HasDerivAt Te ((k - 1) / k / p * Te p) p)
    (hQ : Te (rp * p₁) ≠ Tc (rp * p₁)) :
    1 - n * Cp * (Te p₁ - Tc p₁) / (n * Cp * (Te (rp * p₁) - Tc (rp * p₁))) =
      1 - rp ^ (-(k - 1) / k) := by
  have hp₂ : 0 < rp * p₁ := mul_pos hrp hp₁
  have h12 := adiabat_Tp_const hp₁ hTc (rp * p₁) hp₂
  have h34 := adiabat_Tp_const hp₁ hTe (rp * p₁) hp₂
  rw [mul_rpow hrp.le hp₁.le] at h12 h34
  have hpp : 0 < p₁ ^ ((k - 1) / k) := rpow_pos_of_pos hp₁ _
  have hrpp : 0 < rp ^ ((k - 1) / k) := rpow_pos_of_pos hrp _
  have hr' : rp ^ (-(k - 1) / k) = (rp ^ ((k - 1) / k))⁻¹ := by
    rw [← rpow_neg hrp.le]; congr 1; ring
  have hT₁ : Tc p₁ = Tc (rp * p₁) / rp ^ ((k - 1) / k) := by
    field_simp at h12 ⊢
    linear_combination -h12
  have hT₄ : Te p₁ = Te (rp * p₁) / rp ^ ((k - 1) / k) := by
    field_simp at h34 ⊢
    linear_combination -h34
  have hQ' : Te (rp * p₁) - Tc (rp * p₁) ≠ 0 := sub_ne_zero.mpr hQ
  rw [hT₁, hT₄, hr']
  field_simp

/-- Spec limit "high pressure ratio": `1 − r_p^(−(k−1)/k) → 1` as `r_p → ∞` when `k > 1`. -/
theorem tendsto_brayton_large_rp {k : ℝ} (hk : 1 < k) :
    Tendsto (fun rp : ℝ => 1 - rp ^ (-(k - 1) / k)) atTop (𝓝 1) := by
  have hpos : 0 < (k - 1) / k := div_pos (by linarith) (by linarith)
  have h : Tendsto (fun r : ℝ => r ^ (-((k - 1) / k))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hpos
  have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  rw [sub_zero] at h2
  refine h2.congr fun r => ?_
  congr 2
  ring

/-! ## Dual (mixed, Sabathé) cycle -/

/-- The spec's exact form `1 − (r_p r_c^γ − 1)/((r_p − 1 + γ r_p (r_c − 1)) r^(γ−1))`. -/
def dualEfficiency (r rp rc γ : ℝ) : ℝ :=
  1 - (rp * rc ^ γ - 1) / ((rp - 1 + γ * rp * (rc - 1)) * r ^ (γ - 1))

/-- **Dual-cycle efficiency from the ideal-gas cycle** (spec `dual-cycle-efficiency`).
Adiabatic compression `Tc` from `V₁` to `V₂ = V₁/r`; constant-volume heating to `T₃` with
pressure ratio `r_p`; constant-pressure heating from `V₂` to `r_c V₂`; adiabatic expansion `Te`
back to `V₁`; constant-volume heat rejection. With `Q_in = n C_V (T₃ − T₂) + n γ C_V (T₄ − T₃)`
and `Q_out = n C_V (T₅ − T₁)`, the efficiency is the spec's expression. -/
theorem dual_efficiency {Tc Te : ℝ → ℝ} {n R Cv γ V₁ r rp rc T₃ : ℝ} (hn : n ≠ 0)
    (hCv : Cv ≠ 0) (hR : R ≠ 0) (hV₁ : 0 < V₁) (hr : 0 < r) (hrc : 0 < rc)
    (hTc : ∀ V, 0 < V → HasDerivAt Tc (-(γ - 1) / V * Tc V) V)
    (hTe : ∀ V, 0 < V → HasDerivAt Te (-(γ - 1) / V * Te V) V)
    (hT₁ : 0 < Tc V₁)
    (hisochor : idealPressure n R T₃ (V₁ / r) = rp * idealPressure n R (Tc (V₁ / r)) (V₁ / r))
    (hisobar : idealPressure n R T₃ (V₁ / r) =
      idealPressure n R (Te (rc * (V₁ / r))) (rc * (V₁ / r))) :
    1 - n * Cv * (Te V₁ - Tc V₁) /
        (n * Cv * (T₃ - Tc (V₁ / r)) + n * (γ * Cv) * (Te (rc * (V₁ / r)) - T₃)) =
      dualEfficiency r rp rc γ := by
  set V₂ := V₁ / r with hV₂def
  have hV₂ : 0 < V₂ := div_pos hV₁ hr
  have hV₃ : 0 < rc * V₂ := mul_pos hrc hV₂
  have h12 := adiabat_TV_const hV₁ hTc V₂ hV₂
  have h45 := adiabat_TV_const hV₃ hTe V₁ hV₁
  have h23 : T₃ = rp * Tc V₂ := by
    unfold idealPressure at hisochor
    field_simp at hisochor
    linarith
  have h34 : Te (rc * V₂) = rc * T₃ := by
    unfold idealPressure at hisobar
    field_simp at hisobar
    rw [mul_comm V₂ rc] at hisobar
    linarith
  have hpV₂ : V₂ ^ (γ - 1) = V₁ ^ (γ - 1) / r ^ (γ - 1) := div_rpow hV₁.le hr.le _
  have hpV₃ : (rc * V₂) ^ (γ - 1) = rc ^ (γ - 1) * (V₁ ^ (γ - 1) / r ^ (γ - 1)) := by
    rw [mul_rpow hrc.le hV₂.le, hpV₂]
  have hV1p : 0 < V₁ ^ (γ - 1) := rpow_pos_of_pos hV₁ _
  have hrp : 0 < r ^ (γ - 1) := rpow_pos_of_pos hr _
  have hT₂ : Tc V₂ = Tc V₁ * r ^ (γ - 1) := by
    rw [hpV₂] at h12
    field_simp at h12
    linear_combination h12
  have hT₅ : Te V₁ = Tc V₁ * (rp * rc ^ γ) := by
    rw [hpV₃, h34, h23, hT₂] at h45
    have hγp : rc ^ γ = rc * rc ^ (γ - 1) := by
      rw [rpow_sub_one hrc.ne']; field_simp
    rw [hγp]
    field_simp at h45
    linear_combination h45
  rw [h34, h23, hT₂, hT₅, dualEfficiency]
  have hden : n * Cv * (rp * (Tc V₁ * r ^ (γ - 1)) - Tc V₁ * r ^ (γ - 1)) +
      n * (γ * Cv) * (rc * (rp * (Tc V₁ * r ^ (γ - 1))) - rp * (Tc V₁ * r ^ (γ - 1))) =
      n * Cv * Tc V₁ * ((rp - 1 + γ * rp * (rc - 1)) * r ^ (γ - 1)) := by ring
  rw [hden]
  field_simp

/-- Spec limit "unit cutoff, Otto cycle": at `r_c = 1` the dual efficiency is exactly the Otto
value `1 − r^(1−γ)`. -/
theorem dual_unit_cutoff {r rp γ : ℝ} (hr : 0 < r) (hrp : rp ≠ 1) :
    dualEfficiency r rp 1 γ = 1 - r ^ (1 - γ) := by
  have hr' : r ^ (1 - γ) = (r ^ (γ - 1))⁻¹ := by
    rw [← rpow_neg hr.le]; congr 1; ring
  have hrp' : rp - 1 ≠ 0 := sub_ne_zero.mpr hrp
  have h0 : rp - 1 + γ * rp * (1 - 1) = rp - 1 := by ring
  rw [dualEfficiency, hr', one_rpow, h0, mul_one, div_mul_eq_div_div, div_self hrp', one_div]

/-- Spec limit "unit pressure ratio, Diesel cycle": at `r_p = 1` the dual efficiency is exactly
the Diesel efficiency of the physics layer. -/
theorem dual_unit_pressure_ratio (r rc γ : ℝ) :
    dualEfficiency r 1 rc γ = dieselEfficiency r rc γ := by
  rw [dualEfficiency, dieselEfficiency]
  congr 2
  · ring
  · ring

end Stoodfast.Fields.Thermodynamics.GasCycles

#print axioms Stoodfast.Fields.Thermodynamics.GasCycles.otto_efficiency
#print axioms Stoodfast.Fields.Thermodynamics.GasCycles.tendsto_otto_large_r
#print axioms Stoodfast.Fields.Thermodynamics.GasCycles.brayton_efficiency
#print axioms Stoodfast.Fields.Thermodynamics.GasCycles.tendsto_brayton_large_rp
#print axioms Stoodfast.Fields.Thermodynamics.GasCycles.dual_efficiency
#print axioms Stoodfast.Fields.Thermodynamics.GasCycles.dual_unit_cutoff
#print axioms Stoodfast.Fields.Thermodynamics.GasCycles.dual_unit_pressure_ratio
