/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Chemistry.Electrolyte

/-!
# Chemistry layer · the Donnan membrane potential

A charged membrane (fixed negative charge `X`, monovalent equivalents per unit pore volume)
is in equilibrium with a bulk 1:1 salt at concentration `c_s`. Inside the membrane, at
potential `ψ` relative to the bulk:

* each mobile ion follows the **Boltzmann distribution** (`Electrolyte.ionConc`, molar form
  `exp(−z F ψ/(R T))`): `c₊ = c_s e^{−Fψ/(RT)}`, `c₋ = c_s e^{+Fψ/(RT)}`;
* the membrane is **electroneutral**: `c₊ = c₋ + X`.

Then `−2 c_s sinh(Fψ/(RT)) = X`, whose unique solution is the spec's

  `ψ = −(R T/F) · asinh (X / (2 c_s))`.

Source: F. G. Donnan, *Z. Elektrochem.* 17 (1911) 572; T. Teorell, *Prog. Biophys.* 3 (1953)
305; Bard and Faulkner, *Electrochemical Methods*, 2nd ed. (Wiley, 2001), section 2.3
(liquid-junction and membrane potentials) (section to check).

## Main results

* `spec_donnan_iff`: electroneutrality with Boltzmann-distributed ions holds **if and only
  if** `ψ` equals the spec's expression (existence and uniqueness at once).
* `spec_donnan_dilute`: `ψ / (−(RT/F) ln(X/c_s)) → 1` as `c_s → 0⁺` (strong exclusion).
* `spec_donnan_concentrated`: `ψ / (−(RT/F) X/(2c_s)) → 1` as `c_s → ∞` (weak membrane).

## Assumptions

Ideal (activity = concentration) mobile ions, a uniform membrane potential, complete
dissociation of the fixed groups.

## Not proved

Activity corrections, osmotic effects.
-/

noncomputable section

namespace Stoodfast.Chemistry.Donnan

open Real Filter Topology Stoodfast.Chemistry.Electrolyte

/-- Electroneutrality of the membrane with Boltzmann-distributed monovalent ions:
`c₊ = c₋ + X` with `c± = c_s exp(∓ F ψ/(R T))`. -/
def DonnanBalance (R T F c_s X ψ : ℝ) : Prop :=
  ionConc c_s 1 F ψ R T = ionConc c_s (-1) F ψ R T + X

/-- **Donnan potential, derived (existence and uniqueness).** -/
theorem spec_donnan_iff {R T F c_s X ψ : ℝ} (hR : 0 < R) (hT : 0 < T) (hF : 0 < F)
    (hc : 0 < c_s) :
    DonnanBalance R T F c_s X ψ ↔ ψ = -(R * T / F) * arsinh (X / (2 * c_s)) := by
  unfold DonnanBalance ionConc
  set φ := F * ψ / (R * T) with hφ
  have e1 : -(1 * F * ψ) / (R * T) = -φ := by rw [hφ]; ring
  have e2 : -(-1 * F * ψ) / (R * T) = φ := by rw [hφ]; ring
  rw [e1, e2]
  have key : (c_s * exp (-φ) = c_s * exp φ + X) ↔ sinh (-φ) = X / (2 * c_s) := by
    rw [sinh_eq, neg_neg]
    constructor <;> intro h
    · field_simp; linarith
    · field_simp at h; linarith
  rw [key]
  constructor
  · intro h
    have := congrArg arsinh h
    rw [arsinh_sinh] at this
    rw [← this, hφ]; field_simp
  · intro h
    rw [show -φ = arsinh (X / (2 * c_s)) by rw [hφ, h]; field_simp, sinh_arsinh]

/-- `arsinh z / z → 1` as `z → 0⁺`. -/
theorem tendsto_arsinh_div_self : Tendsto (fun z => arsinh z / z) (𝓝[>] 0) (𝓝 1) := by
  have h := (hasDerivAt_arsinh 0).tendsto_slope_zero_right
  simp only [zero_add, arsinh_zero, sub_zero, smul_eq_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, sqrt_one, inv_one] at h
  refine h.congr' ?_
  filter_upwards with z
  ring

/-- `arsinh y / ln (2y) → 1` as `y → ∞`. -/
theorem tendsto_arsinh_div_log : Tendsto (fun y => arsinh y / log (2 * y)) atTop (𝓝 1) := by
  have hg : Tendsto (fun y : ℝ => (1 + sqrt (1 + (y⁻¹) ^ 2)) / 2) atTop (𝓝 1) := by
    have h0 : Tendsto (fun y : ℝ => (1 + sqrt (1 + (y⁻¹) ^ 2)) / 2) atTop
        (𝓝 ((1 + sqrt (1 + 0 ^ 2)) / 2)) := by
      apply Tendsto.div_const
      apply Tendsto.const_add
      apply (continuous_sqrt.tendsto _).comp
      exact (tendsto_inv_atTop_zero.pow 2).const_add 1
    rwa [show ((1:ℝ) + sqrt (1 + 0 ^ 2)) / 2 = 1 by norm_num] at h0
  have hlg : Tendsto (fun y : ℝ => log ((1 + sqrt (1 + (y⁻¹) ^ 2)) / 2)) atTop (𝓝 0) := by
    have := (continuousAt_log one_ne_zero).tendsto.comp hg
    rwa [log_one] at this
  have hl2 : Tendsto (fun y : ℝ => log (2 * y)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.const_mul_atTop two_pos)
  have hm := (hlg.mul (tendsto_inv_atTop_zero.comp hl2)).const_add 1
  simp only [mul_zero, add_zero] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with y hy
  simp only [Function.comp]
  have hy0 : 0 < y := by linarith
  have hlog : 0 < log (2 * y) := log_pos (by linarith)
  have hsplit : arsinh y = log (2 * y) + log ((1 + sqrt (1 + (y⁻¹) ^ 2)) / 2) := by
    rw [← log_mul (by positivity) (by positivity), arsinh]
    congr 1
    have : sqrt (1 + y ^ 2) = y * sqrt (1 + (y⁻¹) ^ 2) := by
      rw [show y = sqrt (y ^ 2) from (sqrt_sq hy0.le).symm]
      rw [← sqrt_mul (sq_nonneg _), sqrt_sq hy0.le]
      congr 1; field_simp; ring
    rw [this]; ring
  change 1 + _ * (log (2 * y))⁻¹ = _
  rw [hsplit]
  generalize log (2 * y) = L at hlog ⊢
  generalize log ((1 + sqrt (1 + (y⁻¹) ^ 2)) / 2) = M
  field_simp

/-- **Dilute solution, strong Donnan exclusion**: `ψ/(−(RT/F) ln(X/c_s)) → 1` as `c_s → 0⁺`. -/
theorem spec_donnan_dilute {R T F X : ℝ} (hR : 0 < R) (hT : 0 < T) (hF : 0 < F) (hX : 0 < X) :
    Tendsto (fun c_s => (-(R * T / F) * arsinh (X / (2 * c_s))) / (-(R * T / F) * log (X / c_s)))
      (𝓝[>] 0) (𝓝 1) := by
  have hy : Tendsto (fun c : ℝ => X / 2 * c⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
  refine (tendsto_arsinh_div_log.comp hy).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hc' : (c:ℝ) ≠ 0 := ne_of_gt hc
  have hk : R * T / F ≠ 0 := by positivity
  simp only [Function.comp]
  rw [mul_div_mul_left _ _ (neg_ne_zero.mpr hk)]
  congr 2
  · field_simp
  · field_simp

/-- **Concentrated solution, weakly charged membrane**:
`ψ/(−(RT/F) X/(2 c_s)) → 1` as `c_s → ∞`. -/
theorem spec_donnan_concentrated {R T F X : ℝ} (hR : 0 < R) (hT : 0 < T) (hF : 0 < F)
    (hX : 0 < X) :
    Tendsto (fun c_s => (-(R * T / F) * arsinh (X / (2 * c_s))) / (-(R * T / F) * X / (2 * c_s)))
      atTop (𝓝 1) := by
  have hz : Tendsto (fun c : ℝ => X / (2 * c)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have := (tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop two_pos)).const_mul X
      simpa [div_eq_mul_inv] using this
    · filter_upwards [eventually_gt_atTop 0] with c hc
      exact div_pos hX (mul_pos two_pos hc)
  refine (tendsto_arsinh_div_self.comp hz).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with c hc
  have hk : R * T / F ≠ 0 := by positivity
  simp only [Function.comp]
  have h2c : 2 * c ≠ 0 := by positivity
  have hX' : X ≠ 0 := hX.ne'
  have harg : X / (2 * c) ≠ 0 := div_ne_zero hX' h2c
  rw [mul_div_assoc (-(R * T / F)) X, mul_div_mul_left _ _ (neg_ne_zero.mpr hk)]

end Stoodfast.Chemistry.Donnan

end

#print axioms Stoodfast.Chemistry.Donnan.spec_donnan_iff
#print axioms Stoodfast.Chemistry.Donnan.spec_donnan_dilute
#print axioms Stoodfast.Chemistry.Donnan.spec_donnan_concentrated
