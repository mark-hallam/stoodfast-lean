/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Chemistry.Equilibrium

/-!
# Chemistry layer · colligative properties: freezing point, boiling point, osmotic pressure,
# Flory–Huggins osmotic pressure

**Model (P. Atkins, J. de Paula and J. Keeler, *Atkins' Physical Chemistry*, 11th ed.,
OUP 2018, Topic 5B, Eq. 5B.9–5B.15 — to check).** The solvent in an ideal solution of mole
fraction `x` has chemical potential `μ*_liq(T) + R T ln x`. A pure solid (or vapour) phase of
the solvent is in equilibrium with the solution when the chemical potentials are equal. The
Gibbs energy of the transition is `Δ_trsG(T) = ΔH − T ΔS` with constant `ΔH`, `ΔS`
(the physics-layer `gibbs` with constant functions), and it vanishes at the pure solvent's
transition temperature.

For osmosis, the solvent across a semipermeable membrane is in equilibrium when
`μ*(p) = μ*(p) + R T ln a_w + V_m Π` (incompressible solvent, Atkins Topic 5B, Eq. 5B.16 —
to check). For a polymer solution the solvent chemical potential follows from the
Flory–Huggins free energy of mixing
`ΔG_mix = R T [n₁ ln φ₁ + n₂ ln φ₂ + χ n₁ φ₂]`, `φ₂ = N n₂/(n₁ + N n₂)`, `φ₁ = 1 − φ₂`
(P. J. Flory, *Principles of Polymer Chemistry*, Cornell University Press 1953, ch. XII —
equation numbers to check).

## Main results

* `freezing_of_equilibrium`: the spec `freezing-point-depression` exact formula
  `T = 1/(1/T_m − R ln x/ΔH)` follows from equal chemical potentials.
* `freezing_dilute`: the depression over `R T_m² (1 − x)/ΔH` tends to 1 as `x → 1`
  (Blagden's law).
* `boiling_of_equilibrium`, `boiling_dilute`: the same for boiling-point elevation
  (`T_b = 1/(1/T + R ln x/H_vap)`, ratio to `−R T² ln x/H_vap` → 1).
* `osmotic_of_equilibrium`, `osmotic_dilute`: `Π = −(R T/V_m) ln a_w` and its
  `a_w → 1` limit `R T (1 − a_w)/V_m` (ratio → 1).
* `floryHuggins_hasDerivAt`, `floryHuggins_of_mixing`: the spec
  `flory-huggins-osmotic-pressure` exact formula as `Π = −(∂ΔG_mix/∂n₁)/V₁`.
* `floryHuggins_dilute`: ratio to `R T φ/(N V₁)` → 1 as `φ → 0`.
* `floryHuggins_virial`: the difference from the third-order virial form is `o(φ³)`.

## Assumptions

Ideal (or Flory–Huggins) solution; constant transition enthalpy; pure solid phase;
incompressible solvent.

## Not proved

Non-ideal activity, solid solutions, temperature-dependent `ΔH`.
-/

noncomputable section

namespace Stoodfast.Chemistry

open Real Set Filter Topology Asymptotics Stoodfast.Physics.Thermo

/-! ## Freezing-point depression (spec `freezing-point-depression`) -/

/-- The spec's exact form `1/(1/T_m − R ln x/ΔH)`. -/
def freezingPoint (R dH Tm x : ℝ) : ℝ := 1 / (1 / Tm - R * log x / dH)

/-- **Freezing point from equal chemical potentials.** If `Δ_fusG(T_m) = 0`,
`μ*_liq(T) − μ_solid(T) = Δ_fusG(T)` and `μ_solid(T) = μ*_liq(T) + R T ln x`, then
`T = 1/(1/T_m − R ln x/ΔH)`. -/
theorem freezing_of_equilibrium {μs μl R T Tm x dH dS : ℝ} (hT : T ≠ 0) (hTm : Tm ≠ 0)
    (hdH : dH ≠ 0) (hmelt : gibbs (fun _ => dH) (fun _ => dS) Tm = 0)
    (hfus : μl - μs = gibbs (fun _ => dH) (fun _ => dS) T) (heq : μs = μl + R * T * log x) :
    T = freezingPoint R dH Tm x := by
  simp only [gibbs] at hmelt hfus
  have hdS : dS = dH / Tm := by field_simp; linarith
  have hinv : 1 / T = 1 / Tm - R * log x / dH := by
    rw [hdS, heq] at hfus
    field_simp
    field_simp at hfus
    linear_combination -hfus
  rw [freezingPoint, ← hinv, one_div_one_div]

/-- **Dilute limit (Blagden / van 't Hoff law):** `(T_m − T)/(R T_m² (1 − x)/ΔH) → 1` as
`x → 1`. -/
theorem freezing_dilute (R dH Tm : ℝ) (hR : R ≠ 0) (hdH : dH ≠ 0) (hTm : Tm ≠ 0) :
    Tendsto (fun x => (Tm - freezingPoint R dH Tm x) / (R * Tm ^ 2 * (1 - x) / dH))
      (𝓝[≠] 1) (𝓝 1) := by
  have hD : Tendsto (fun x => 1 - Tm * R * log x / dH) (𝓝[≠] 1) (𝓝 1) := by
    have h : Tendsto (fun x => 1 - Tm * R * log x / dH) (𝓝 1) (𝓝 (1 - Tm * R * log 1 / dH)) :=
      ((continuousAt_log one_ne_zero).const_mul (Tm * R) |>.div_const dH |>.const_sub 1)
    rw [log_one, mul_zero, zero_div, sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hlim := tendsto_log_div_sub_one.div hD one_ne_zero
  rw [div_one] at hlim
  refine hlim.congr' ?_
  have hpos : ∀ᶠ x in 𝓝[≠] (1:ℝ), 0 < x :=
    (eventually_gt_nhds one_pos).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos, self_mem_nhdsWithin, hD.eventually_ne one_ne_zero] with x hx hx1 hDx
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have hden : 1 / Tm - R * log x / dH ≠ 0 := by
    intro h0; apply hDx
    have : Tm * (1 / Tm - R * log x / dH) = 0 := by rw [h0, mul_zero]
    field_simp at this ⊢
    linarith
  have hD' : dH - Tm * R * log x ≠ 0 := by
    intro h0; apply hDx; field_simp; linarith
  have e1 : 1 - Tm * R * log x / dH = (dH - Tm * R * log x) / dH := by field_simp
  have e2 : freezingPoint R dH Tm x = Tm * dH / (dH - Tm * R * log x) := by
    rw [freezingPoint, show 1 / Tm - R * log x / dH = (dH - Tm * R * log x) / (Tm * dH) by
      field_simp, one_div_div]
  have e3 : Tm - Tm * dH / (dH - Tm * R * log x) =
      -(Tm ^ 2 * R * log x) / (dH - Tm * R * log x) := by
    rw [eq_div_iff hD', sub_mul, div_mul_cancel₀ _ hD']; ring
  simp only [Pi.div_apply]
  rw [e1, e2, e3, div_div_div_eq, div_div_div_eq,
    div_eq_div_iff (mul_ne_zero hx1' hD') (mul_ne_zero hD' (by positivity))]
  ring

/-! ## Boiling-point elevation (spec `boiling-point-elevation`) -/

/-- The spec's exact form `1/(1/T + R ln x/H_vap)` (`T` is the pure solvent's boiling
point). -/
def boilingPoint (R Hvap T x : ℝ) : ℝ := 1 / (1 / T + R * log x / Hvap)

/-- **Boiling point from equal chemical potentials.** If `Δ_vapG(T) = 0` at the pure
solvent's boiling point `T`, `μ_vap(T') − μ*_liq(T') = Δ_vapG(T')` and
`μ_vap(T') = μ*_liq(T') + R T' ln x`, then `T' = 1/(1/T + R ln x/H_vap)`. -/
theorem boiling_of_equilibrium {μv μl R T T' x H S : ℝ} (hT' : T' ≠ 0) (hT : T ≠ 0)
    (hH : H ≠ 0) (hboil : gibbs (fun _ => H) (fun _ => S) T = 0)
    (hvap : μv - μl = gibbs (fun _ => H) (fun _ => S) T') (heq : μv = μl + R * T' * log x) :
    T' = boilingPoint R H T x := by
  simp only [gibbs] at hboil hvap
  have hS : S = H / T := by field_simp; linarith
  have hinv : 1 / T' = 1 / T + R * log x / H := by
    rw [hS, heq] at hvap
    field_simp
    field_simp at hvap
    linear_combination -hvap
  rw [boilingPoint, ← hinv, one_div_one_div]

/-- **Dilute limit:** `(T_b − T)/(−R T² ln x/H_vap) → 1` as `x → 1`. -/
theorem boiling_dilute (R Hvap T : ℝ) (hR : R ≠ 0) (hH : Hvap ≠ 0) (hT : T ≠ 0) :
    Tendsto (fun x => (boilingPoint R Hvap T x - T) / (-R * T ^ 2 * log x / Hvap))
      (𝓝[≠] 1) (𝓝 1) := by
  have hD : Tendsto (fun x => 1 + T * R * log x / Hvap) (𝓝[≠] 1) (𝓝 1) := by
    have h : Tendsto (fun x => 1 + T * R * log x / Hvap) (𝓝 1)
        (𝓝 (1 + T * R * log 1 / Hvap)) :=
      ((continuousAt_log one_ne_zero).const_mul (T * R) |>.div_const Hvap |>.const_add 1)
    rw [log_one, mul_zero, zero_div, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hlim := (tendsto_const_nhds (x := (1:ℝ))).div hD one_ne_zero
  rw [div_one] at hlim
  refine hlim.congr' ?_
  have hpos : ∀ᶠ x in 𝓝[≠] (1:ℝ), 0 < x :=
    (eventually_gt_nhds one_pos).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos, self_mem_nhdsWithin, hD.eventually_ne one_ne_zero] with x hx hx1 hDx
  have hlog : log x ≠ 0 := by
    intro h0
    rcases log_eq_zero.mp h0 with h | h | h
    · linarith
    · exact hx1 h
    · linarith
  have hden : 1 / T + R * log x / Hvap ≠ 0 := by
    intro h0; apply hDx
    have : T * (1 / T + R * log x / Hvap) = 0 := by rw [h0, mul_zero]
    field_simp at this ⊢
    linarith
  have hD' : Hvap + T * R * log x ≠ 0 := by
    intro h0; apply hDx; field_simp; linarith
  have e1 : 1 + T * R * log x / Hvap = (Hvap + T * R * log x) / Hvap := by field_simp
  have e2 : boilingPoint R Hvap T x = T * Hvap / (Hvap + T * R * log x) := by
    rw [boilingPoint, show 1 / T + R * log x / Hvap = (Hvap + T * R * log x) / (T * Hvap) by
      field_simp, one_div_div]
  have e3 : T * Hvap / (Hvap + T * R * log x) - T =
      -(T ^ 2 * R * log x) / (Hvap + T * R * log x) := by
    rw [eq_div_iff hD', sub_mul, div_mul_cancel₀ _ hD']; ring
  simp only [Pi.div_apply]
  have hm : -R * T ^ 2 * log x ≠ 0 := by
    have := pow_ne_zero 2 hT
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hR) this) hlog
  rw [e1, e2, e3, one_div_div, div_div_div_eq,
    div_eq_div_iff hD' (mul_ne_zero hD' hm)]
  ring

/-! ## Osmotic pressure (spec `osmotic-pressure-exact`) -/

/-- The spec's exact form `−(R T/V_m) ln a_w`. -/
def osmoticPressure (R T Vm aw : ℝ) : ℝ := -(R * T / Vm) * log aw

/-- **Osmotic equilibrium** `R T ln a_w + V_m Π = 0` gives `Π = −(R T/V_m) ln a_w`. -/
theorem osmotic_of_equilibrium {R T Vm aw P : ℝ} (hVm : Vm ≠ 0)
    (heq : R * T * log aw + Vm * P = 0) : P = osmoticPressure R T Vm aw := by
  unfold osmoticPressure
  field_simp
  linarith

/-- **Activity close to one:** `Π/(R T (1 − a_w)/V_m) → 1` as `a_w → 1`. -/
theorem osmotic_dilute (R T Vm : ℝ) (hR : R ≠ 0) (hT : T ≠ 0) (hVm : Vm ≠ 0) :
    Tendsto (fun aw => osmoticPressure R T Vm aw / (R * T * (1 - aw) / Vm)) (𝓝[≠] 1)
      (𝓝 1) := by
  refine tendsto_log_div_sub_one.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx1
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  unfold osmoticPressure
  field_simp
  ring

/-! ## Flory–Huggins osmotic pressure (spec `flory-huggins-osmotic-pressure`) -/

/-- The spec's exact form `−(R T/V₁)(ln(1 − φ) + (1 − 1/N) φ + χ φ²)`. -/
def floryHugginsPi (R T V₁ N χ φ : ℝ) : ℝ :=
  -(R * T / V₁) * (log (1 - φ) + (1 - 1 / N) * φ + χ * φ ^ 2)

/-- Flory–Huggins Gibbs energy of mixing of `n₁` mol solvent with `n₂` mol chains of `N`
segments: `R T [n₁ ln φ₁ + n₂ ln φ₂ + χ n₁ φ₂]`. -/
def mixGibbsFH (R T N χ n₂ n₁ : ℝ) : ℝ :=
  R * T * (n₁ * log (n₁ / (n₁ + N * n₂)) + n₂ * log (N * n₂ / (n₁ + N * n₂))
    + χ * n₁ * (N * n₂ / (n₁ + N * n₂)))

/-- **Solvent chemical potential.** `∂ΔG_mix/∂n₁ = R T [ln(1 − φ) + (1 − 1/N) φ + χ φ²]`
with `φ = N n₂/(n₁ + N n₂)`. -/
theorem floryHuggins_hasDerivAt (R T N χ n₂ n₁ : ℝ) (hN : 0 < N) (hn₂ : 0 < n₂)
    (hn₁ : 0 < n₁) :
    HasDerivAt (mixGibbsFH R T N χ n₂)
      (R * T * (log (1 - N * n₂ / (n₁ + N * n₂)) + (1 - 1 / N) * (N * n₂ / (n₁ + N * n₂))
        + χ * (N * n₂ / (n₁ + N * n₂)) ^ 2)) n₁ := by
  have hs : 0 < n₁ + N * n₂ := by positivity
  have hsd : HasDerivAt (fun y => y + N * n₂) 1 n₁ := (hasDerivAt_id' n₁).add_const _
  have hls := hsd.log hs.ne'
  have h := (((((hasDerivAt_id' n₁).mul ((hasDerivAt_log hn₁.ne').sub hls)).add
    ((hls.neg.const_add (log (N * n₂))).const_mul n₂)).add
    ((((hasDerivAt_id' n₁).const_mul (χ * N * n₂)).div hsd hs.ne'))).const_mul (R * T))
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply] at h
  have h1φ : 1 - N * n₂ / (n₁ + N * n₂) = n₁ / (n₁ + N * n₂) := by field_simp; ring
  rw [h1φ, log_div hn₁.ne' hs.ne']
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds hn₁] with y hy
    have hy' : 0 < y := hy
    have hsy : 0 < y + N * n₂ := by positivity
    simp only [mixGibbsFH]
    rw [log_div hy'.ne' hsy.ne', log_div (by positivity) hsy.ne']
    field_simp
    ring
  · field_simp
    ring

/-- **The spec from the free energy of mixing:** `Π = −(∂ΔG_mix/∂n₁)/V₁`. -/
theorem floryHuggins_of_mixing (R T V₁ N χ n₂ n₁ : ℝ) (hN : 0 < N) (hn₂ : 0 < n₂)
    (hn₁ : 0 < n₁) :
    -deriv (mixGibbsFH R T N χ n₂) n₁ / V₁ =
      floryHugginsPi R T V₁ N χ (N * n₂ / (n₁ + N * n₂)) := by
  rw [(floryHuggins_hasDerivAt R T N χ n₂ n₁ hN hn₂ hn₁).deriv, floryHugginsPi]
  ring

/-- `(ln(1 − φ) + φ)/φ → 0` as `φ → 0` (`φ ≠ 0`). -/
theorem tendsto_log_one_sub_add_div :
    Tendsto (fun φ : ℝ => (log (1 - φ) + φ) / φ) (𝓝[≠] 0) (𝓝 0) := by
  have hd : HasDerivAt (fun φ : ℝ => log (1 - φ) + φ) 0 0 := by
    have h := (((hasDerivAt_id' (0:ℝ)).const_sub 1).log (by norm_num)).add (hasDerivAt_id' 0)
    convert h using 1
    norm_num
  have h := tendsto_slope_of_eq_zero hd (by simp)
  simpa using h

/-- **Dilute limit (van 't Hoff law for chains):** `Π/(R T φ/(N V₁)) → 1` as `φ → 0`. -/
theorem floryHuggins_dilute (R T V₁ N χ : ℝ) (hR : R ≠ 0) (hT : T ≠ 0) (hV : V₁ ≠ 0)
    (hN : N ≠ 0) :
    Tendsto (fun φ => floryHugginsPi R T V₁ N χ φ / (R * T * φ / (N * V₁))) (𝓝[≠] 0)
      (𝓝 1) := by
  have hχ : Tendsto (fun φ : ℝ => φ) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim := ((tendsto_log_one_sub_add_div.const_mul (-N)).add_const 1).sub
    (hχ.const_mul (N * χ))
  simp only [mul_zero, zero_add, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with φ hφ
  have hφ' : φ ≠ 0 := hφ
  unfold floryHugginsPi
  field_simp
  ring

/-- **Virial expansion to third order:** `Π − (R T/V₁)(φ/N + (1/2 − χ) φ² + φ³/3) = o(φ³)`. -/
theorem floryHuggins_virial (R T V₁ N χ : ℝ) :
    (fun φ => floryHugginsPi R T V₁ N χ φ -
        R * T / V₁ * (φ / N + (1 / 2 - χ) * φ ^ 2 + φ ^ 3 / 3)) =o[𝓝 0] fun φ => φ ^ 3 := by
  have hO : (fun φ : ℝ => (φ + φ ^ 2 / 2 + φ ^ 3 / 3) + log (1 - φ)) =O[𝓝 0]
      fun φ => φ ^ 4 := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1 / 2)] with φ hφ
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hφ
    have hb := abs_log_sub_add_sum_range_le (by linarith : |φ| < 1) 3
    norm_num [Finset.sum_range_succ] at hb
    have h4 : |φ| ^ 4 / (1 - |φ|) ≤ 2 * |φ| ^ 4 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [pow_nonneg (abs_nonneg φ) 4]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    linarith
  have hlo := (hO.trans_isLittleO (isLittleO_pow_pow (by norm_num : 3 < 4))).const_mul_left
    (-(R * T / V₁))
  refine hlo.congr_left (fun φ => ?_)
  unfold floryHugginsPi
  ring

/-! ## Units -/

open Dim

/-- `R ln x/ΔH` has the unit of `1/T`. -/
theorem dim_colligative : molarEntropy / molarEnergy = Θ⁻¹ := by dim_eq
/-- `R T/V_m` is a pressure. -/
theorem dim_osmotic : molarEntropy * Θ / (volume / N) = pressure := by dim_eq

end Stoodfast.Chemistry

end

#print axioms Stoodfast.Chemistry.freezing_of_equilibrium
#print axioms Stoodfast.Chemistry.freezing_dilute
#print axioms Stoodfast.Chemistry.boiling_of_equilibrium
#print axioms Stoodfast.Chemistry.boiling_dilute
#print axioms Stoodfast.Chemistry.osmotic_of_equilibrium
#print axioms Stoodfast.Chemistry.osmotic_dilute
#print axioms Stoodfast.Chemistry.floryHuggins_hasDerivAt
#print axioms Stoodfast.Chemistry.floryHuggins_of_mixing
#print axioms Stoodfast.Chemistry.floryHuggins_dilute
#print axioms Stoodfast.Chemistry.floryHuggins_virial
#print axioms Stoodfast.Chemistry.dim_osmotic
