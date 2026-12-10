/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Astrophysics spec: Lagrange's time of flight (Lambert's problem) — the parabolic limit

**What this file says.** The spec `lambert-time-of-flight` is Lagrange's form of the time of
flight between two points at distances `r₁`, `r₂` with chord `c` on an elliptic orbit of
semi-major axis `a`:

  `t = a √(a/μ) [(2α − sin 2α) − (2β − sin 2β)]`,  `sin α = √(s₊/(4a))`, `sin β = √(s₋/(4a))`,

with `s± = r₁ + r₂ ± c` (J.-L. Lagrange (1778); R. H. Battin, *An Introduction to the
Mathematics and Methods of Astrodynamics* (1999), §6.6, to check).

## Main results

* `lambert_parabolic`: as `a → ∞` the time tends to Euler's parabolic time
  `(s₊√s₊ − s₋√s₋)/(6√μ)`.
* `lagrange_term_limit`: `a√a (2α − sin 2α) → x√x/6` as `a → ∞`.
* `sub_sin_div_cube`: `(z − sin z)/z³ → 1/6` as `z → 0⁺`.
* `arcsin_div_self`: `arcsin w/w → 1` as `w → 0⁺`.

## Assumptions

Lagrange's formula.

## Not proved

Its derivation from Kepler's equation.
-/

noncomputable section

namespace Stoodfast.Fields.Astrophysics

open Real Set Filter Topology

/-- `(z − sin z)/z³ → 1/6` as `z → 0⁺`. -/
theorem sub_sin_div_cube : Tendsto (fun z => (z - sin z) / z ^ 3) (𝓝[>] 0) (𝓝 (1 / 6)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min 1 (10 * ε), by positivity, fun z hz hd => ?_⟩
  have hz0 : (0:ℝ) < z := hz
  rw [Real.dist_eq, sub_zero, abs_of_pos hz0] at hd
  have hz1 : z ≤ 1 := le_trans hd.le (min_le_left _ _)
  have hze : z < 10 * ε := lt_of_lt_of_le hd (min_le_right _ _)
  have hb := sin_bound (show |z| ≤ 1 by rw [abs_of_pos hz0]; exact hz1)
  rw [abs_of_pos hz0] at hb
  rw [Real.dist_eq]
  have e : (z - sin z) / z ^ 3 - 1 / 6 = -(sin z - (z - z ^ 3 / 6)) / z ^ 3 := by
    field_simp; ring
  rw [e, abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ) < z ^ 3), div_lt_iff₀ (by positivity)]
  calc |sin z - (z - z ^ 3 / 6)| ≤ z ^ 5 / 100 := hb
    _ = z ^ 2 / 100 * z ^ 3 := by ring
    _ < ε * z ^ 3 := by
        apply mul_lt_mul_of_pos_right _ (by positivity)
        nlinarith

/-- `arcsin w / w → 1` as `w → 0⁺`. -/
theorem arcsin_div_self : Tendsto (fun w => arcsin w / w) (𝓝[>] 0) (𝓝 1) := by
  have hs := hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_arcsin (by norm_num : (0:ℝ) ≠ -1)
    (by norm_num : (0:ℝ) ≠ 1))
  simp only [zero_add, arcsin_zero, sub_zero, smul_eq_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sqrt_one, div_one] at hs
  apply (hs.mono_left (nhdsWithin_mono _ (fun w (hw : w ∈ Ioi (0:ℝ)) =>
    Set.mem_compl_singleton_iff.2 (ne_of_gt (show (0:ℝ) < w from hw))))).congr'
  filter_upwards with w
  rw [div_eq_inv_mul]

/-- The Lagrange term `a √a (2α − sin 2α)` with `sin α = √(x/(4a))`. -/
def lagrangeTerm (x a : ℝ) : ℝ :=
  a * √a * (2 * arcsin (√(x / (4 * a))) - sin (2 * arcsin (√(x / (4 * a)))))

/-- **The parabolic limit of one Lagrange term.** For `x > 0`, `a√a (2α − sin 2α) → x√x/6`
as `a → ∞`. -/
theorem lagrange_term_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun a => lagrangeTerm x a) atTop (𝓝 (x * √x / 6)) := by
  -- w = √(x/(4a)) → 0⁺ and y = arcsin w → 0⁺
  have hw : Tendsto (fun a : ℝ => √(x / (4 * a))) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h0 : Tendsto (fun a : ℝ => x / (4 * a)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
      have := (continuous_sqrt.tendsto 0).comp h0
      rw [sqrt_zero] at this; exact this
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
      exact Set.mem_Ioi.2 (sqrt_pos.2 (by positivity))
  have hy : Tendsto (fun a : ℝ => 2 * arcsin (√(x / (4 * a)))) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((continuous_arcsin.tendsto 0).comp (hw.mono_right nhdsWithin_le_nhds)).const_mul 2
      rw [arcsin_zero, mul_zero] at this; exact this
    · filter_upwards [hw.eventually self_mem_nhdsWithin] with a ha
      exact Set.mem_Ioi.2 (mul_pos two_pos (arcsin_pos.2 ha))
  have h1 := sub_sin_div_cube.comp hy
  have h2 := (arcsin_div_self.comp hw).pow 3
  have := ((h1.mul h2).const_mul (x * √x))
  rw [one_pow, mul_one, show x * √x * (1 / 6) = x * √x / 6 by ring] at this
  apply this.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ), hw.eventually self_mem_nhdsWithin] with a ha hwa
  have hw0 : 0 < √(x / (4 * a)) := hwa
  have hy0 : 0 < arcsin (√(x / (4 * a))) := arcsin_pos.2 hw0
  simp only [Function.comp, lagrangeTerm]
  -- a √a = x √x/(8 w³)
  have hsa : 0 < √a := sqrt_pos.2 ha
  have hww : √(x / (4 * a)) = √x / (2 * √a) := by
    rw [sqrt_div' _ (by positivity), sqrt_mul' _ ha.le,
      show √4 = 2 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
  rw [hww] at hy0 ⊢
  have hsx : 0 < √x := sqrt_pos.2 hx
  have hxx : √x ^ 2 = x := sq_sqrt hx.le
  have haa : √a ^ 2 = a := sq_sqrt ha.le
  generalize arcsin (√x / (2 * √a)) = y at hy0 ⊢
  generalize sin (2 * y) = S
  generalize √x = X at hxx hsx ⊢
  generalize √a = A at haa hsa ⊢
  subst hxx haa
  field_simp

/-- The spec's time of flight, with chord `c = √(r₁² + r₂² − 2 r₁ r₂ cos θ)`. -/
def lambertTOF (r1 r2 θ a μ : ℝ) : ℝ :=
  a * √(a / μ) * (2 * arcsin (√((r1 + r2 + √(r1 * r1 + r2 * r2 - 2 * r1 * r2 * cos θ)) / (4 * a))) -
    sin (2 * arcsin (√((r1 + r2 + √(r1 * r1 + r2 * r2 - 2 * r1 * r2 * cos θ)) / (4 * a)))) -
    2 * arcsin (√((r1 + r2 - √(r1 * r1 + r2 * r2 - 2 * r1 * r2 * cos θ)) / (4 * a))) +
    sin (2 * arcsin (√((r1 + r2 - √(r1 * r1 + r2 * r2 - 2 * r1 * r2 * cos θ)) / (4 * a)))))

/-- **Spec `lambert-time-of-flight`, limit "parabolic".** If `s₋ = r₁ + r₂ − c > 0` and
`μ > 0`, the time of flight tends to Euler's parabolic time
`(s₊√s₊ − s₋√s₋)/(6√μ)` as `a → ∞`. -/
theorem lambert_parabolic {r1 r2 θ μ : ℝ} (hμ : 0 < μ)
    (hm : 0 < r1 + r2 - √(r1 * r1 + r2 * r2 - 2 * r1 * r2 * cos θ)) :
    Tendsto (fun a => lambertTOF r1 r2 θ a μ) atTop
      (𝓝 (((r1 + r2 + √(r1 * r1 + r2 * r2 - 2 * r1 * r2 * cos θ)) *
          √(r1 + r2 + √(r1 * r1 + r2 * r2 - 2 * r1 * r2 * cos θ)) -
        (r1 + r2 - √(r1 * r1 + r2 * r2 - 2 * r1 * r2 * cos θ)) *
          √(r1 + r2 - √(r1 * r1 + r2 * r2 - 2 * r1 * r2 * cos θ))) / (6 * √μ))) := by
  set c := √(r1 * r1 + r2 * r2 - 2 * r1 * r2 * cos θ)
  have hp : 0 < r1 + r2 + c := by
    have := sqrt_nonneg (r1 * r1 + r2 * r2 - 2 * r1 * r2 * cos θ); linarith
  have h := ((lagrange_term_limit hp).sub (lagrange_term_limit hm)).div_const (√μ)
  rw [show ((r1 + r2 + c) * √(r1 + r2 + c) / 6 - (r1 + r2 - c) * √(r1 + r2 - c) / 6) / √μ =
    ((r1 + r2 + c) * √(r1 + r2 + c) - (r1 + r2 - c) * √(r1 + r2 - c)) / (6 * √μ) by
    field_simp] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
  have hsμ : 0 < √μ := sqrt_pos.2 hμ
  unfold lambertTOF lagrangeTerm
  rw [sqrt_div' _ hμ.le]
  generalize arcsin (√((r1 + r2 + c) / (4 * a))) = y1
  generalize arcsin (√((r1 + r2 - c) / (4 * a))) = y2
  field_simp
  ring

end Stoodfast.Fields.Astrophysics

end

#print axioms Stoodfast.Fields.Astrophysics.sub_sin_div_cube
#print axioms Stoodfast.Fields.Astrophysics.lagrange_term_limit
#print axioms Stoodfast.Fields.Astrophysics.lambert_parabolic
