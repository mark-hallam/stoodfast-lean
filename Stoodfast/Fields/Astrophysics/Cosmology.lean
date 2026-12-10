/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Astrophysics spec: the age of a flat ΛCDM universe

**What this file says.** In a spatially flat universe with matter (density parameter `Ω_m`)
and a cosmological constant (`Ω_Λ = 1 − Ω_m`), the Friedmann equation gives the expansion
rate `H(a) = H₀ √(Ω_m a⁻³ + 1 − Ω_m)` at scale factor `a = 1/(1 + z)`, and cosmic time obeys
`dt/da = 1/(a H(a))` with `t → 0` as `a → 0`. The solution is

  `t(a) = 2/(3 H₀ √(1 − Ω_m)) · arsinh(√((1 − Ω_m)/Ω_m) a^(3/2))`,

which at `a = 1/(1 + z)` is the spec `flat-lcdm-age-of-universe`.

## Main results

* `lcdm_age_hasDerivAt`: `t'(a) = 1/(a H(a))` for every `a > 0` (solves the model).
* `lcdm_age_zero`: `t(a) → 0` as `a → 0⁺`.
* `lcdm_age_unique`: any function with these two properties equals `t` on `(0, ∞)`.
* `lcdm_age_spec`: `t(1/(1 + z))` is the spec's expression.
* `lcdm_high_z`: the ratio of the spec's expression to `2/(3 H₀ √Ω_m) (1 + z)^(−3/2)` tends
  to 1 as `z → ∞`.
* `lcdm_eds`: the expression tends to `2/(3 H₀) (1 + z)^(−3/2)` as `Ω_m → 1⁻`.

## Assumptions

The Friedmann equation for a flat matter-plus-Λ universe (radiation neglected)
(P. J. E. Peebles, *Principles of Physical Cosmology* (1993), §13, to check; S. Weinberg,
*Cosmology* (2008), eq. (1.5.42), to check).

## Not proved

The Friedmann equation itself (from general relativity).
-/

noncomputable section

namespace Stoodfast.Fields.Astrophysics

open Real Set Filter Topology

/-- Expansion rate of a flat matter-plus-Λ universe, `H(a) = H₀ √(Ω a⁻³ + 1 − Ω)`. -/
def hubbleRate (H0 Om a : ℝ) : ℝ := H0 * √(Om / a ^ 3 + (1 - Om))

/-- Cosmic time at scale factor `a`, with `a^(3/2) = a √a`. -/
def lcdmAge (H0 Om a : ℝ) : ℝ := 2 / (3 * H0 * √(1 - Om)) * arsinh (√((1 - Om) / Om) * (a * √a))

/-- **Solves the model.** `dt/da = 1/(a H(a))` for `a > 0`, `0 < Ω_m < 1`, `H₀ > 0`. -/
theorem lcdm_age_hasDerivAt {H0 Om a : ℝ} (hH : 0 < H0) (h0 : 0 < Om) (h1 : Om < 1) (ha : 0 < a) :
    HasDerivAt (lcdmAge H0 Om) (1 / (a * hubbleRate H0 Om a)) a := by
  set c := √((1 - Om) / Om) with hc
  have hsa : HasDerivAt (fun x => x * √x) (√a + a * (1 / (2 * √a))) a := by
    have := (hasDerivAt_id a).mul (hasDerivAt_sqrt ha.ne')
    refine this.congr_deriv ?_; simp only [id]; ring
  have hin := (hsa.const_mul c)
  have h := ((hasDerivAt_arsinh _).comp a hin).const_mul (2 / (3 * H0 * √(1 - Om)))
  refine h.congr_deriv ?_
  have hsq : 0 < √a := sqrt_pos.2 ha
  have hs1 : 0 < √(1 - Om) := sqrt_pos.2 (by linarith)
  have hsO : 0 < √Om := sqrt_pos.2 h0
  have hca : c = √(1 - Om) / √Om := by rw [hc, sqrt_div' _ h0.le]
  -- 1 + (c a √a)² = (Om + (1 − Om) a³)/Om
  have hsa2 : √a ^ 2 = a := sq_sqrt ha.le
  have hin2 : 1 + (c * (a * √a)) ^ 2 = (Om + (1 - Om) * a ^ 3) / Om := by
    rw [hca, mul_pow, mul_pow, div_pow, sq_sqrt (by linarith), sq_sqrt h0.le, hsa2]
    field_simp
  have hH2 : Om / a ^ 3 + (1 - Om) = (Om + (1 - Om) * a ^ 3) / a ^ 3 := by field_simp
  have hP : 0 < Om + (1 - Om) * a ^ 3 := add_pos h0 (mul_pos (by linarith) (pow_pos ha 3))
  unfold hubbleRate
  rw [hin2, hH2, sqrt_div' _ h0.le, sqrt_div' _ (by positivity : (0:ℝ) ≤ a ^ 3)]
  have ha3 : √(a ^ 3) = a * √a := by
    rw [show a ^ 3 = a ^ 2 * a by ring, sqrt_mul (by positivity), sqrt_sq ha.le]
  rw [ha3, hca]
  have hsP : 0 < √(Om + (1 - Om) * a ^ 3) := sqrt_pos.2 hP
  field_simp
  rw [hsa2]
  ring

/-- `t(a) → 0` as `a → 0⁺`. -/
theorem lcdm_age_zero (H0 Om : ℝ) : Tendsto (lcdmAge H0 Om) (𝓝[>] 0) (𝓝 0) := by
  have : Continuous (lcdmAge H0 Om) := by
    unfold lcdmAge
    exact continuous_const.mul (continuous_arsinh.comp
      (continuous_const.mul (continuous_id.mul continuous_sqrt)))
  have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa [lcdmAge] using h

/-- **Uniqueness.** A cosmic time `t` with `t'(a) = 1/(a H(a))` for all `a > 0` and
`t → 0` as `a → 0⁺` is `lcdmAge`. -/
theorem lcdm_age_unique {H0 Om : ℝ} (hH : 0 < H0) (h0 : 0 < Om) (h1 : Om < 1) {t : ℝ → ℝ}
    (ht : ∀ a, 0 < a → HasDerivAt t (1 / (a * hubbleRate H0 Om a)) a)
    (ht0 : Tendsto t (𝓝[>] 0) (𝓝 0)) (a : ℝ) (ha : 0 < a) : t a = lcdmAge H0 Om a := by
  set d := fun x => t x - lcdmAge H0 Om x with hd
  have hdd : ∀ x ∈ Ioi (0:ℝ), HasDerivAt d 0 x := by
    intro x hx
    have := (ht x hx).sub (lcdm_age_hasDerivAt hH h0 h1 hx)
    rw [sub_self] at this
    exact this
  have hconst : ∀ x ∈ Ioi (0:ℝ), d x = d a := by
    intro x hx
    apply IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi (convex_Ioi 0).isPreconnected
      (fun y hy => (hdd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hdd y hy).deriv) hx ha
  have hlim : Tendsto d (𝓝[>] 0) (𝓝 0) := by
    have := ht0.sub (lcdm_age_zero H0 Om)
    simpa using this
  have hlim' : Tendsto d (𝓝[>] 0) (𝓝 (d a)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hconst x hx).symm
  have := tendsto_nhds_unique hlim' hlim
  simp only [hd] at this
  linarith

/-- The spec's expression `2/(3*H0*sqrt(1-Om))*asinh(sqrt((1-Om)/Om)*(1+z)^(-3/2))`. -/
def lcdmSpec (H0 Om z : ℝ) : ℝ :=
  2 / (3 * H0 * √(1 - Om)) * arsinh (√((1 - Om) / Om) * (1 + z) ^ (-3 / 2 : ℝ))

/-- `(1 + z)^(−3/2) = a √a` with `a = 1/(1 + z)`. -/
theorem rpow_neg_three_halves {z : ℝ} (hz : 0 < 1 + z) :
    (1 + z) ^ (-3 / 2 : ℝ) = 1 / (1 + z) * √(1 / (1 + z)) := by
  rw [sqrt_eq_rpow, one_div, ← rpow_neg_one, ← rpow_mul hz.le, ← rpow_add hz]
  norm_num

/-- **Spec `flat-lcdm-age-of-universe`.** The spec's expression is the age `t(a)` at
`a = 1/(1 + z)`. -/
theorem lcdm_age_spec {H0 Om z : ℝ} (hz : 0 < 1 + z) :
    lcdmSpec H0 Om z = lcdmAge H0 Om (1 / (1 + z)) := by
  unfold lcdmSpec lcdmAge
  rw [rpow_neg_three_halves hz]

/-- `arsinh w / w → 1` as `w → 0`. -/
theorem arsinh_div_self : Tendsto (fun w => arsinh w / w) (𝓝[≠] 0) (𝓝 1) := by
  have hs := hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_arsinh 0)
  simp only [zero_add, arsinh_zero, sub_zero, smul_eq_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, sqrt_one, inv_one] at hs
  apply hs.congr'
  filter_upwards with w
  rw [div_eq_inv_mul]

/-- **Limit "high redshift".** The ratio of the spec's age to `2/(3 H₀ √Ω_m) (1 + z)^(−3/2)`
tends to 1 as `z → ∞`. -/
theorem lcdm_high_z {H0 Om : ℝ} (hH : 0 < H0) (h0 : 0 < Om) (h1 : Om < 1) :
    Tendsto (fun z => lcdmSpec H0 Om z / (2 / (3 * H0 * √Om) * (1 + z) ^ (-3 / 2 : ℝ)))
      atTop (𝓝 1) := by
  set c := √((1 - Om) / Om) with hc
  have hcpos : 0 < c := sqrt_pos.2 (div_pos (by linarith) h0)
  have hw : Tendsto (fun z : ℝ => c * (1 + z) ^ (-3 / 2 : ℝ)) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (tendsto_rpow_neg_atTop (show (0:ℝ) < 3 / 2 by norm_num)).comp
        (tendsto_atTop_add_const_left _ 1 tendsto_id)
      have := this.const_mul c
      rw [mul_zero] at this
      apply this.congr; intro z; simp only [Function.comp, id]; congr 1; norm_num
    · filter_upwards [eventually_gt_atTop (-1)] with z hz
      have : 0 < 1 + z := by linarith
      exact (mul_pos hcpos (rpow_pos_of_pos this _)).ne'
  apply (arsinh_div_self.comp hw).congr'
  filter_upwards [eventually_gt_atTop (-1)] with z hz
  have hz' : 0 < 1 + z := by linarith
  have hr : 0 < (1 + z) ^ (-3 / 2 : ℝ) := rpow_pos_of_pos hz' _
  have hs1 : 0 < √(1 - Om) := sqrt_pos.2 (by linarith)
  have hsO : 0 < √Om := sqrt_pos.2 h0
  have hca : c = √(1 - Om) / √Om := by rw [hc, sqrt_div' _ h0.le]
  simp only [Function.comp, lcdmSpec]
  rw [← hc, hca]
  field_simp

/-- **Limit "no cosmological constant (Einstein–de Sitter)".** As `Ω_m → 1⁻` the spec's
expression tends to `2/(3 H₀) (1 + z)^(−3/2)`. -/
theorem lcdm_eds {H0 z : ℝ} (hH : 0 < H0) (hz : 0 < 1 + z) :
    Tendsto (fun Om => lcdmSpec H0 Om z) (𝓝[<] 1) (𝓝 (2 / (3 * H0) * (1 + z) ^ (-3 / 2 : ℝ))) := by
  set y := (1 + z) ^ (-3 / 2 : ℝ) with hy
  have hypos : 0 < y := rpow_pos_of_pos hz _
  -- u = √(1 − Ω) → 0⁺, and w = u y/√Ω → 0 with w ≠ 0
  have hu : Tendsto (fun Om : ℝ => √(1 - Om)) (𝓝[<] 1) (𝓝 0) := by
    have : Tendsto (fun Om : ℝ => √(1 - Om)) (𝓝 1) (𝓝 (√(1 - 1))) :=
      ((continuous_sqrt.comp (continuous_const.sub continuous_id)).tendsto 1)
    simpa using this.mono_left nhdsWithin_le_nhds
  have hO : Tendsto (fun Om : ℝ => √Om) (𝓝[<] 1) (𝓝 1) := by
    simpa using ((continuous_sqrt.tendsto 1).mono_left nhdsWithin_le_nhds)
  have hw : Tendsto (fun Om : ℝ => √(1 - Om) / √Om * y) (𝓝[<] 1) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (hu.div hO one_ne_zero).mul_const y
      simpa using this
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds
        (show (0:ℝ) < 1 by norm_num))] with Om h1 h0
      have h1' : Om < 1 := h1
      have h0' : 0 < Om := h0
      have : 0 < √(1 - Om) := sqrt_pos.2 (by linarith)
      have : 0 < √Om := sqrt_pos.2 h0'
      change √(1 - Om) / √Om * y ≠ 0
      positivity
  have hlim := ((arsinh_div_self.comp hw).mul ((hO.inv₀ one_ne_zero).const_mul y)).const_mul
    (2 / (3 * H0))
  simp only [inv_one, mul_one, one_mul] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds
    (show (0:ℝ) < 1 by norm_num))] with Om h1 h0
  have h1' : Om < 1 := h1
  have h0' : 0 < Om := h0
  have hs1 : 0 < √(1 - Om) := sqrt_pos.2 (by linarith)
  have hsO : 0 < √Om := sqrt_pos.2 h0'
  simp only [Function.comp, lcdmSpec]
  rw [sqrt_div' _ h0'.le, ← hy]
  field_simp

end Stoodfast.Fields.Astrophysics

end

#print axioms Stoodfast.Fields.Astrophysics.lcdm_age_hasDerivAt
#print axioms Stoodfast.Fields.Astrophysics.lcdm_age_zero
#print axioms Stoodfast.Fields.Astrophysics.lcdm_age_unique
#print axioms Stoodfast.Fields.Astrophysics.lcdm_age_spec
#print axioms Stoodfast.Fields.Astrophysics.lcdm_high_z
#print axioms Stoodfast.Fields.Astrophysics.lcdm_eds
