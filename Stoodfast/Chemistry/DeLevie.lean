/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Chemistry layer · de Levie porous-electrode (transmission-line) impedance: limits

For a cylindrical pore of depth `L` with electrolyte resistance `R` and double-layer
capacitance `c` per unit length, the real part of the transmission-line impedance is

  `Re Z = √(R/(2ωc)) · (sinh 2y − sin 2y)/(cosh 2y − cos 2y)`,   `y = L √(ωRc/2)`.

Source: R. de Levie, *Electrochim. Acta* 8 (1963) 751–780; *Adv. Electrochem. Electrochem.
Eng.* 6 (1967) 329 (to check).

## Main results

Limits of the spec's exact expression:

* `spec_de_levie_low_frequency`: `Re Z → R L/3` as `ω → 0⁺` (whole pore charged uniformly:
  one third of the pore's electrolyte resistance). The proof uses explicit Taylor bounds:
  `(sinh x − sin x)/x³ → 1/3` and `(cosh x − cos x)/x² → 1` as `x → 0⁺`.
* `spec_de_levie_high_frequency`: `Re Z / √(R/(2ωc)) → 1` as `ω → ∞` (semi-infinite pore).

## Assumptions

The spec's expression.

## Not proved

Its derivation from the transmission-line equations (the complex impedance
`√(R/(iωc)) coth(L√(iωRc))` and its real part).
-/

noncomputable section

namespace Stoodfast.Chemistry.DeLevie

open Real Filter Topology

/-- Taylor bound for `sinh`: `|sinh x − (x + x³/6)| ≤ (5/96)|x|⁴` for `|x| ≤ 1`. -/
theorem sinh_taylor {x : ℝ} (hx : |x| ≤ 1) : |sinh x - (x + x ^ 3 / 6)| ≤ 5 / 96 * |x| ^ 4 := by
  have h1 := Real.exp_bound hx (n := 4) (by norm_num)
  have h2 := Real.exp_bound (x := -x) (by rwa [abs_neg]) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_neg] at h1 h2
  norm_num at h1 h2
  have h2' : |exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)| ≤ |x| ^ 4 * (5 / 96) := by
    convert h2 using 3; ring
  rw [sinh_eq]
  have e : (exp x - exp (-x)) / 2 - (x + x ^ 3 / 6) =
      ((exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)) -
        (exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6))) / 2 := by
    ring
  rw [e, abs_div, abs_two]
  have := abs_sub (exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6))
    (exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6))
  linarith

/-- Taylor bound for `cosh`: `|cosh x − (1 + x²/2)| ≤ (5/96)|x|⁴` for `|x| ≤ 1`. -/
theorem cosh_taylor {x : ℝ} (hx : |x| ≤ 1) : |cosh x - (1 + x ^ 2 / 2)| ≤ 5 / 96 * |x| ^ 4 := by
  have h1 := Real.exp_bound hx (n := 4) (by norm_num)
  have h2 := Real.exp_bound (x := -x) (by rwa [abs_neg]) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_neg] at h1 h2
  norm_num at h1 h2
  have h2' : |exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)| ≤ |x| ^ 4 * (5 / 96) := by
    convert h2 using 3; ring
  rw [cosh_eq]
  have e : (exp x + exp (-x)) / 2 - (1 + x ^ 2 / 2) =
      ((exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)) +
        (exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6))) / 2 := by
    ring
  rw [e, abs_div, abs_two]
  have := abs_add_le (exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6))
    (exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6))
  linarith

/-- A squeeze helper: if `|g x − ℓ| ≤ C x` on `(0, 1]` then `g → ℓ` as `x → 0⁺`. -/
theorem tendsto_of_abs_sub_le {g : ℝ → ℝ} {ℓ C : ℝ}
    (h : ∀ x, 0 < x → x ≤ 1 → |g x - ℓ| ≤ C * x) : Tendsto g (𝓝[>] 0) (𝓝 ℓ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hC : Tendsto (fun x : ℝ => C * x) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_const_mul C).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ hC
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with x hx hx1
  exact h x hx hx1.2.le

/-- `(sinh x − sin x)/x³ → 1/3` as `x → 0⁺`. -/
theorem tendsto_sinh_sub_sin :
    Tendsto (fun x => (sinh x - sin x) / x ^ 3) (𝓝[>] 0) (𝓝 (1 / 3)) := by
  apply tendsto_of_abs_sub_le (C := 5 / 96 + 1 / 100)
  intro x hx hx1
  have hax : |x| = x := abs_of_pos hx
  have hx' : |x| ≤ 1 := by rw [hax]; exact hx1
  have h1 := sinh_taylor hx'
  have h2 := Real.sin_bound hx'
  rw [hax] at h1 h2
  have hx3 : 0 < x ^ 3 := by positivity
  have e : (sinh x - sin x) / x ^ 3 - 1 / 3 =
      ((sinh x - (x + x ^ 3 / 6)) - (sin x - (x - x ^ 3 / 6))) / x ^ 3 := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos hx3, div_le_iff₀ hx3]
  have := abs_sub (sinh x - (x + x ^ 3 / 6)) (sin x - (x - x ^ 3 / 6))
  have hx5 : x ^ 5 ≤ x ^ 4 := pow_le_pow_of_le_one hx.le hx1 (by norm_num)
  nlinarith

/-- `(cosh x − cos x)/x² → 1` as `x → 0⁺`. -/
theorem tendsto_cosh_sub_cos : Tendsto (fun x => (cosh x - cos x) / x ^ 2) (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_of_abs_sub_le (C := 5 / 96 + 5 / 96)
  intro x hx hx1
  have hax : |x| = x := abs_of_pos hx
  have hx' : |x| ≤ 1 := by rw [hax]; exact hx1
  have h1 := cosh_taylor hx'
  have h2 := Real.cos_bound hx'
  rw [hax] at h1 h2
  have hx2 : 0 < x ^ 2 := by positivity
  have e : (cosh x - cos x) / x ^ 2 - 1 =
      ((cosh x - (1 + x ^ 2 / 2)) - (cos x - (1 - x ^ 2 / 2))) / x ^ 2 := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos hx2, div_le_iff₀ hx2]
  have := abs_sub (cosh x - (1 + x ^ 2 / 2)) (cos x - (1 - x ^ 2 / 2))
  have hx4 : x ^ 4 ≤ x ^ 3 := pow_le_pow_of_le_one hx.le hx1 (by norm_num)
  nlinarith

/-- `(sinh x − sin x)/((cosh x − cos x) x) → 1/3` as `x → 0⁺`. -/
theorem tendsto_ratio_div_self :
    Tendsto (fun x => (sinh x - sin x) / (cosh x - cos x) / x) (𝓝[>] 0) (𝓝 (1 / 3)) := by
  have h := tendsto_sinh_sub_sin.div tendsto_cosh_sub_cos one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : (0:ℝ) < x := hx
  have hch : 0 < cosh x - cos x := by
    have := one_lt_cosh.mpr hx0.ne'
    linarith [cos_le_one x]
  simp only [Pi.div_apply]
  field_simp

/-- **Low-frequency limit**: `Re Z → R L/3` as `ω → 0⁺`. -/
theorem spec_de_levie_low_frequency {R c L : ℝ} (hR : 0 < R) (hc : 0 < c) (hL : 0 < L) :
    Tendsto (fun omega => sqrt (R / (2 * omega * c)) *
        (sinh (2 * L * sqrt (omega * R * c / 2)) - sin (2 * L * sqrt (omega * R * c / 2))) /
        (cosh (2 * L * sqrt (omega * R * c / 2)) - cos (2 * L * sqrt (omega * R * c / 2))))
      (𝓝[>] 0) (𝓝 (R * L / 3)) := by
  set xf : ℝ → ℝ := fun omega => 2 * L * sqrt (omega * R * c / 2) with hxf
  have hx : Tendsto xf (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hcont : Continuous xf := by rw [hxf]; fun_prop
      have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [hxf] using this
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have : (0:ℝ) < w := hw
      simp only [hxf, Set.mem_Ioi]; positivity
  have h := (tendsto_ratio_div_self.comp hx).const_mul (R * L)
  rw [show R * L * (1 / 3) = R * L / 3 by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw0 : (0:ℝ) < w := hw
  simp only [Function.comp, hxf]
  -- `√(R/(2ωc)) · x = R L`
  have key : sqrt (R / (2 * w * c)) * (2 * L * sqrt (w * R * c / 2)) = R * L := by
    rw [mul_comm, mul_assoc, ← sqrt_mul (by positivity)]
    rw [show w * R * c / 2 * (R / (2 * w * c)) = (R / 2) ^ 2 by field_simp,
      sqrt_sq (by positivity)]
    ring
  have hxpos : 0 < 2 * L * sqrt (w * R * c / 2) := by positivity
  set x := 2 * L * sqrt (w * R * c / 2)
  rw [← key]
  field_simp

/-- `(sinh x − sin x)/(cosh x − cos x) → 1` as `x → ∞`. -/
theorem tendsto_ratio_atTop :
    Tendsto (fun x => (sinh x - sin x) / (cosh x - cos x)) atTop (𝓝 1) := by
  have he : Tendsto (fun x : ℝ => exp (-x)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have he2 : Tendsto (fun x : ℝ => exp (-x) * exp (-x)) atTop (𝓝 0) := by
    simpa using he.mul he
  have hb : ∀ f : ℝ → ℝ, (∀ x, |f x| ≤ 1) →
      Tendsto (fun x => exp (-x) * f x) atTop (𝓝 0) := by
    intro f hf
    apply squeeze_zero_norm _ he
    intro x
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (exp_pos _).le (hf x)
  have hn := (tendsto_const_nhds (x := (1:ℝ))).sub (he2.add ((hb sin abs_sin_le_one).const_mul 2))
  have hd := (tendsto_const_nhds (x := (1:ℝ))).add (he2.sub ((hb cos abs_cos_le_one).const_mul 2))
  simp only [add_zero, mul_zero, sub_zero] at hn hd
  have h := hn.div hd one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hE := exp_pos x
  have hEn : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
  rw [sinh_eq, cosh_eq]
  have hden : 0 < (exp x + exp (-x)) / 2 - cos x := by
    have : x + 1 < exp x := add_one_lt_exp (by linarith)
    have := cos_le_one x
    have := exp_pos (-x)
    linarith
  simp only [Pi.div_apply]
  rw [div_eq_div_iff (by
      have : 0 < 1 + (exp (-x) * exp (-x) - 2 * (exp (-x) * cos x)) := by
        have h1 : 0 < exp (-x) := exp_pos _
        have : exp (-x) < 1 := exp_lt_one_iff.mpr (by linarith)
        nlinarith [cos_le_one x, neg_one_le_cos x]
      exact this.ne') hden.ne']
  have : exp (-x) = (exp x)⁻¹ := by rw [exp_neg]
  rw [this]
  field_simp
  ring

/-- **High-frequency limit**: `Re Z/√(R/(2ωc)) → 1` as `ω → ∞` (semi-infinite pore). -/
theorem spec_de_levie_high_frequency {R c L : ℝ} (hR : 0 < R) (hc : 0 < c) (hL : 0 < L) :
    Tendsto (fun omega => sqrt (R / (2 * omega * c)) *
        (sinh (2 * L * sqrt (omega * R * c / 2)) - sin (2 * L * sqrt (omega * R * c / 2))) /
        (cosh (2 * L * sqrt (omega * R * c / 2)) - cos (2 * L * sqrt (omega * R * c / 2))) /
        sqrt (R / (2 * omega * c))) atTop (𝓝 1) := by
  have hx : Tendsto (fun omega => 2 * L * sqrt (omega * R * c / 2)) atTop atTop := by
    apply Tendsto.const_mul_atTop (by positivity)
    apply tendsto_sqrt_atTop.comp
    have : 0 < R * c / 2 := by positivity
    refine (tendsto_id.const_mul_atTop this).congr' ?_
    filter_upwards with w
    simp only [id]; ring
  refine (tendsto_ratio_atTop.comp hx).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with w hw
  have hs : 0 < sqrt (R / (2 * w * c)) := sqrt_pos.mpr (by positivity)
  simp only [Function.comp]
  field_simp

end Stoodfast.Chemistry.DeLevie

end

#print axioms Stoodfast.Chemistry.DeLevie.sinh_taylor
#print axioms Stoodfast.Chemistry.DeLevie.tendsto_sinh_sub_sin
#print axioms Stoodfast.Chemistry.DeLevie.tendsto_cosh_sub_cos
#print axioms Stoodfast.Chemistry.DeLevie.spec_de_levie_low_frequency
#print axioms Stoodfast.Chemistry.DeLevie.spec_de_levie_high_frequency
