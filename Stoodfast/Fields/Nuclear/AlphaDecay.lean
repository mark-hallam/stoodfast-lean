/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · nuclear · Gamow theory of alpha-decay half-lives

**Formula (cited definition).** In the WKB (Gamow) model the alpha particle (reduced mass `μ`,
energy `Q`) tunnels through the Coulomb barrier of a daughter of charge `Z_d e` from the
nuclear radius `R` to the turning point `b = Z_d e²/(2π ε₀ Q)`; with `x = R/b`,

  `t½ = (ln 2/ν) exp( (2√(2μQ)/ħ) · b · (arccos √x − √(x(1 − x))) )`

(G. Gamow, *Z. Phys.* 51, 204 (1928); R. W. Gurney and E. U. Condon, *Phys. Rev.* 33, 127
(1929); K. S. Krane, *Introductory Nuclear Physics* (1988), §8.4, to check). The WKB integral
`∫_R^b √(b/r − 1) dr = b (arccos √x − √(x(1−x)))` is NOT re-derived here.

## Main results

No `sorry`, no new axioms. Writing `B(x) = arccos √x − √(x(1 − x))`:
* `bracket_thin`: `(π/2 − B(x))/(2√x) → 1` as `x → 0⁺` (the Gamow expansion
  `B ≈ π/2 − 2√x` behind the Geiger–Nuttall law).
* `halfLife_thin`: the ratio of the exact half-life to the spec's thin-nucleus form tends to 1
  as `R → 0⁺`.
* `bracket_top`: `B(x) / ((2/3)(1 − x)^{3/2}) → 1` as `x → 1⁻` (near the barrier top).
* `halfLife_top`: the ratio of the exact half-life to the spec's near-top form tends to 1 as
  `R → b⁻`.

## Not proved

The WKB derivation; preformation factors; real nuclei.
-/

noncomputable section

namespace Stoodfast.Fields.Nuclear.AlphaDecay

open Real Filter Topology Set

/-- The WKB bracket `B(x) = arccos √x − √(x(1 − x))`. -/
def bracket (x : ℝ) : ℝ := arccos (√x) - √(x * (1 - x))

/-- `6(u − sin u)/u³ → 1` as `u → 0⁺`. -/
lemma six_sub_sin_div_cube : Tendsto (fun u => 6 * (u - sin u) / u ^ 3) (𝓝[>] 0) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun u : ℝ => 6 / 100 * u ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun u : ℝ => 6 / 100 * u ^ 2) (𝓝 0) (𝓝 (6 / 100 * 0 ^ 2)) :=
      (show Continuous (fun u : ℝ => 6 / 100 * u ^ 2) by fun_prop).tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with u hu
  have hu0 : 0 < u := hu.1
  have hb := Real.sin_bound (x := u) (by rw [abs_of_pos hu0]; exact hu.2.le)
  rw [abs_of_pos hu0] at hb
  have hu3 : 0 < u ^ 3 := by positivity
  rw [Real.norm_eq_abs, show 6 * (u - sin u) / u ^ 3 - 1 = -6 * (sin u - (u - u ^ 3 / 6)) / u ^ 3
    by field_simp; ring, abs_div, abs_of_pos hu3, div_le_iff₀ hu3, abs_mul]
  norm_num
  have : u ^ 5 = u ^ 2 * u ^ 3 := by ring
  nlinarith

/-- Near the barrier top: `B(x)/((2/3)(1 − x)^{3/2}) → 1` as `x → 1⁻`. -/
theorem bracket_top :
    Tendsto (fun x => bracket x / (2 / 3 * (1 - x) ^ (3 / 2 : ℝ))) (𝓝[<] 1) (𝓝 1) := by
  -- the angle `φ = arccos √x` tends to `0⁺`
  have hφ : Tendsto (fun x => arccos (√x)) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun x => arccos (√x)) (𝓝 1) (𝓝 (arccos (√1))) :=
        (continuous_arccos.comp continuous_sqrt).tendsto 1
      rw [Real.sqrt_one, arccos_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
      exact arccos_pos.2 (by rw [Real.sqrt_lt' one_pos]; nlinarith [hx.2])
  -- in terms of `φ`: `B = φ − sin φ cos φ`, `(1−x)^{3/2} = sin³ φ`
  have hu : Tendsto (fun φ : ℝ => 2 * φ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun φ : ℝ => 2 * φ) (𝓝 0) (𝓝 (2 * 0)) :=
        (show Continuous (fun φ : ℝ => 2 * φ) by fun_prop).tendsto 0
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with φ (h : 0 < φ)
      exact mul_pos two_pos h
  have hsinc : Tendsto (fun φ : ℝ => φ / sin φ) (𝓝[>] 0) (𝓝 1) := by
    have := (Real.tendsto_sin_div_nhdsNE_zero.mono_left
      (nhdsWithin_mono _ (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_gt hx))).inv₀
      (by norm_num)
    rw [inv_one] at this
    refine this.congr (fun φ => ?_)
    simp [inv_div]
  have hh : Tendsto (fun φ => (φ - sin φ * cos φ) / (2 / 3 * sin φ ^ 3)) (𝓝[>] 0) (𝓝 1) := by
    have := (six_sub_sin_div_cube.comp hu).mul (hsinc.pow 3)
    rw [one_pow, mul_one] at this
    refine this.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < π by linarith [pi_pos])] with φ hφ
    have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
    have h0 : 0 < φ := hφ.1
    simp only [Function.comp]
    rw [sin_two_mul]
    field_simp
    ring
  refine (hh.comp hφ).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
  have hx0 : 0 ≤ √x := Real.sqrt_nonneg x
  have hx1 : √x ≤ 1 := by rw [Real.sqrt_le_one]; exact hx.2.le
  have hc : cos (arccos (√x)) = √x := cos_arccos (by linarith) hx1
  have hs : sin (arccos (√x)) = √(1 - x) := by rw [sin_arccos, Real.sq_sqrt hx.1.le]
  simp only [Function.comp, bracket]
  rw [hc, hs, show (1 - x) ^ (3 / 2 : ℝ) = √(1 - x) ^ 3 by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hx.2])]; norm_num,
    Real.sqrt_mul hx.1.le, mul_comm (√x) (√(1 - x))]

/-- Thin nucleus: `(π/2 − B(x))/(2√x) → 1` as `x → 0⁺`. -/
theorem bracket_thin :
    Tendsto (fun x => (π / 2 - bracket x) / (2 * √x)) (𝓝[>] 0) (𝓝 1) := by
  have hs : Tendsto (fun x : ℝ => √x) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun x : ℝ => √x) (𝓝 0) (𝓝 (√0)) := continuous_sqrt.tendsto 0
      rw [Real.sqrt_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (h : 0 < x)
      exact (Real.sqrt_pos.2 h).ne'
  have hasin : Tendsto (fun s : ℝ => arcsin s / s) (𝓝[≠] 0) (𝓝 1) := by
    have h := Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      Real.sqrt_one, div_one] at h
    refine (hasDerivAt_iff_tendsto_slope.1 h).congr (fun s => ?_)
    rw [slope_def_field, arcsin_zero, sub_zero, sub_zero]
  have h1 : Tendsto (fun x : ℝ => √(1 - x)) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun x : ℝ => √(1 - x)) (𝓝 0) (𝓝 (√(1 - 0))) :=
      (continuous_sqrt.comp (continuous_const.sub continuous_id)).tendsto 0
    rw [sub_zero, Real.sqrt_one] at this; exact this.mono_left nhdsWithin_le_nhds
  have := ((hasin.comp hs).add h1).div_const 2
  rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at this
  refine this.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
  have hsx : 0 < √x := Real.sqrt_pos.2 hx.1
  simp only [Function.comp, bracket]
  rw [arccos_eq_pi_div_two_sub_arcsin, Real.sqrt_mul hx.1.le]
  field_simp
  ring

/-! ## The half-life -/

/-- The turning point `b = Z_d e²/(2π ε₀ Q)` enters through `x = 2π ε₀ Q R/(Z_d e²)`. -/
def xParam (eps0 Q R Zd e : ℝ) : ℝ := 2 * π * eps0 * Q * R / (Zd * e ^ 2)

/-- The spec's half-life. -/
def halfLife (nu mu Q hbar Zd e eps0 R : ℝ) : ℝ :=
  log 2 / nu * exp (2 * √(2 * mu * Q) / hbar * Zd * e ^ 2 / (2 * π * eps0 * Q) *
    (arccos (√(2 * π * eps0 * Q * R / (Zd * e ^ 2))) -
      √(2 * π * eps0 * Q * R / (Zd * e ^ 2) * (1 - 2 * π * eps0 * Q * R / (Zd * e ^ 2)))))

/-- The spec's thin-nucleus form. -/
def halfLifeThin (nu mu Q hbar Zd e eps0 R : ℝ) : ℝ :=
  log 2 / nu * exp (2 * √(2 * mu * Q) / hbar * Zd * e ^ 2 / (2 * π * eps0 * Q) *
    (π / 2 - 2 * √(2 * π * eps0 * Q * R / (Zd * e ^ 2))))

/-- The spec's near-top form. -/
def halfLifeTop (nu mu Q hbar Zd e eps0 R : ℝ) : ℝ :=
  log 2 / nu * exp (2 * √(2 * mu * Q) / hbar * Zd * e ^ 2 / (2 * π * eps0 * Q) * (2 / 3) *
    (1 - 2 * π * eps0 * Q * R / (Zd * e ^ 2)) ^ (3 / 2 : ℝ))

/-- The WKB bracket `B(x) = arccos √x − √(x(1 − x))` is continuous on `ℝ`. -/
lemma bracket_continuous : Continuous bracket := by
  unfold bracket
  exact (continuous_arccos.comp continuous_sqrt).sub
    (continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id)))

/-- Thin-nucleus limit (spec `limits[0]`): exact / thin-nucleus half-life `→ 1` as `R → 0`. -/
theorem halfLife_thin {nu : ℝ} (hnu : nu ≠ 0) (mu Q hbar Zd e eps0 : ℝ) :
    Tendsto (fun R => halfLife nu mu Q hbar Zd e eps0 R / halfLifeThin nu mu Q hbar Zd e eps0 R)
      (𝓝 0) (𝓝 1) := by
  have hx : Continuous (fun R => 2 * π * eps0 * Q * R / (Zd * e ^ 2)) := by fun_prop
  have hc : Continuous (fun R => exp ((2 * √(2 * mu * Q) / hbar * Zd * e ^ 2 /
      (2 * π * eps0 * Q)) * (bracket (2 * π * eps0 * Q * R / (Zd * e ^ 2)) -
      (π / 2 - 2 * √(2 * π * eps0 * Q * R / (Zd * e ^ 2)))))) := by
    have := bracket_continuous; fun_prop
  have h := hc.tendsto 0
  simp only [mul_zero, zero_div, bracket, Real.sqrt_zero, arccos_zero, zero_mul, sub_zero,
    mul_zero, sub_self, exp_zero] at h
  refine h.congr (fun R => ?_)
  unfold halfLife halfLifeThin
  have hl : log 2 / nu ≠ 0 := div_ne_zero (log_pos one_lt_two).ne' hnu
  rw [mul_div_mul_left _ _ hl, ← exp_sub]
  congr 1
  ring

/-- Near-top limit (spec `limits[1]`): exact / near-top half-life `→ 1` as `R → b`, where
`b = Z_d e²/(2π ε₀ Q)`. -/
theorem halfLife_top {nu : ℝ} (hnu : nu ≠ 0) (mu Q hbar Zd e eps0 : ℝ)
    (hb : 2 * π * eps0 * Q ≠ 0) (hZ : Zd * e ^ 2 ≠ 0) :
    Tendsto (fun R => halfLife nu mu Q hbar Zd e eps0 R / halfLifeTop nu mu Q hbar Zd e eps0 R)
      (𝓝 (Zd * e ^ 2 / (2 * π * eps0 * Q))) (𝓝 1) := by
  set b := Zd * e ^ 2 / (2 * π * eps0 * Q)
  have hxb : 2 * π * eps0 * Q * b / (Zd * e ^ 2) = 1 := by
    simp only [b]; rw [mul_div_cancel₀ _ hb, div_self hZ]
  have hc : ContinuousAt (fun R => exp ((2 * √(2 * mu * Q) / hbar * Zd * e ^ 2 /
      (2 * π * eps0 * Q)) * (bracket (2 * π * eps0 * Q * R / (Zd * e ^ 2)) -
      2 / 3 * (1 - 2 * π * eps0 * Q * R / (Zd * e ^ 2)) ^ (3 / 2 : ℝ)))) b := by
    have hx : Continuous (fun R => 2 * π * eps0 * Q * R / (Zd * e ^ 2)) := by fun_prop
    have hr : ContinuousAt (fun R => (1 - 2 * π * eps0 * Q * R / (Zd * e ^ 2)) ^ (3 / 2 : ℝ)) b :=
      (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))).comp
        (continuous_const.sub hx).continuousAt
    exact (continuous_exp.continuousAt).comp
      (continuousAt_const.mul ((bracket_continuous.comp hx).continuousAt.sub
        (continuousAt_const.mul hr)))
  have h := hc.tendsto
  simp only [hxb, bracket, Real.sqrt_one, arccos_one, sub_self, mul_zero, Real.sqrt_zero] at h
  rw [show (0:ℝ) - 2 / 3 * 0 ^ (3 / 2 : ℝ) = 0 by rw [Real.zero_rpow (by norm_num)]; ring,
    mul_zero, exp_zero] at h
  refine h.congr (fun R => ?_)
  unfold halfLife halfLifeTop
  have hl : log 2 / nu ≠ 0 := div_ne_zero (log_pos one_lt_two).ne' hnu
  rw [mul_div_mul_left _ _ hl, ← exp_sub]
  congr 1
  ring

end Stoodfast.Fields.Nuclear.AlphaDecay

#print axioms Stoodfast.Fields.Nuclear.AlphaDecay.bracket_thin
#print axioms Stoodfast.Fields.Nuclear.AlphaDecay.bracket_top
#print axioms Stoodfast.Fields.Nuclear.AlphaDecay.halfLife_thin
#print axioms Stoodfast.Fields.Nuclear.AlphaDecay.halfLife_top
