/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Mechanics spec: descent time along the brachistochrone (cycloid)

**What this file says.** The spec `brachistochrone-descent-time` is

  `T = θ* √(Y/(g (1 − cos θ*)))`,  `θ* = root((θ − sin θ)/(1 − cos θ) − X/Y, θ, π)`,

the time to slide from rest along the cycloid `x = a(θ − sin θ)`, `y = a(1 − cos θ)` through
the end point at horizontal distance `X` and drop `Y` (Johann Bernoulli, Acta Eruditorum
(1696–1697); the cycloid's parameter `θ*` fixes `a = Y/(1 − cos θ*)`).

## Main results

* `cycloidRatio_strictMonoOn`: `φ(θ) = (θ − sin θ)/(1 − cos θ)` is strictly increasing on
  `(0, 2π)` (its derivative is `(2 − 2cos θ − θ sin θ)/(1 − cos θ)² > 0`).
* `brach_root_existsUnique`: for every `X/Y > 0` the equation `φ(θ) = X/Y` has exactly one
  root in `(0, 2π)` — so the spec's root is well defined.
* `brach_free_fall`: as `X/Y → 0⁺` the descent time tends to the free-fall time `√(2Y/g)`.

## Assumptions

The spec's formula (the cycloid is the brachistochrone; the descent time along it
is `θ* √(a/g)`).

## Not proved

The variational derivation of the cycloid.
-/

noncomputable section

namespace Stoodfast.Fields.Mechanics

open Real Set Filter Topology

/-- `φ(θ) = (θ − sin θ)/(1 − cos θ)`, the ratio `x/y` along the cycloid. -/
def cycloidRatio (θ : ℝ) : ℝ := (θ - sin θ) / (1 - cos θ)

/-- `1 − cos θ = 2 sin²(θ/2)`. -/
theorem one_sub_cos_eq (θ : ℝ) : 1 - cos θ = 2 * sin (θ / 2) ^ 2 := by
  have h := cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h
  have h2 := sin_sq_add_cos_sq (θ / 2)
  linarith

/-- `sin(θ/2) > 0` for `0 < θ < 2π`. -/
theorem sin_half_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 2 * π) : 0 < sin (θ / 2) :=
  sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- `1 − cos θ > 0` for `0 < θ < 2π`. -/
theorem one_sub_cos_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 2 * π) : 0 < 1 - cos θ := by
  rw [one_sub_cos_eq]; have := sin_half_pos h0 h1; positivity

/-- The derivative numerator `2 − 2 cos θ − θ sin θ` is positive on `(0, 2π)`. -/
theorem brach_num_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 2 * π) : 0 < 2 - 2 * cos θ - θ * sin θ := by
  set u := θ / 2 with hu
  have hθ : θ = 2 * u := by rw [hu]; ring
  have hs : 0 < sin u := sin_half_pos h0 h1
  have hu0 : 0 < u := by linarith
  have hkey : 0 < sin u - u * cos u := by
    rcases le_or_gt (cos u) 0 with hc | hc
    · nlinarith
    · have hu2 : u < π / 2 := by
        by_contra h
        have h := not_lt.1 h
        have : cos u ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
        linarith
      have ht := lt_tan hu0 hu2
      rw [tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
      linarith
  have e : 2 - 2 * cos θ - θ * sin θ = 4 * sin u * (sin u - u * cos u) := by
    rw [hθ, cos_two_mul, sin_two_mul]
    have := sin_sq_add_cos_sq u
    linear_combination (-4) * this
  rw [e]; positivity

/-- On `(0, 2π)`, `φ'(θ) = (2 − 2 cos θ − θ sin θ)/(1 − cos θ)²`. -/
theorem cycloidRatio_hasDerivAt {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 2 * π) :
    HasDerivAt cycloidRatio ((2 - 2 * cos θ - θ * sin θ) / (1 - cos θ) ^ 2) θ := by
  have hd := one_sub_cos_pos h0 h1
  have h := ((hasDerivAt_id θ).sub (hasDerivAt_sin θ)).div
    ((hasDerivAt_const θ (1:ℝ)).sub (hasDerivAt_cos θ)) hd.ne'
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply, id_eq]
  have := sin_sq_add_cos_sq θ
  field_simp
  linear_combination this

/-- `φ(θ) = (θ − sin θ)/(1 − cos θ)` is strictly increasing on `(0, 2π)`. -/
theorem cycloidRatio_strictMonoOn : StrictMonoOn cycloidRatio (Ioo 0 (2 * π)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 (2 * π))
  · intro θ hθ
    exact (cycloidRatio_hasDerivAt hθ.1 hθ.2).continuousAt.continuousWithinAt
  · intro θ hθ
    rw [interior_Ioo] at hθ
    rw [(cycloidRatio_hasDerivAt hθ.1 hθ.2).deriv]
    have := brach_num_pos hθ.1 hθ.2
    have := one_sub_cos_pos hθ.1 hθ.2
    positivity

/-- `φ(θ) ≤ θ` for `0 < θ ≤ 1` (near the cusp φ ≈ θ/3). -/
theorem cycloidRatio_le {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) : cycloidRatio θ ≤ θ := by
  have hb1 := sin_bound (show |θ| ≤ 1 by rw [abs_of_pos h0]; exact h1)
  have hb2 := cos_bound (show |θ| ≤ 1 by rw [abs_of_pos h0]; exact h1)
  rw [abs_of_pos h0] at hb1 hb2
  have hd := one_sub_cos_pos h0 (by linarith [pi_gt_three])
  unfold cycloidRatio
  rw [div_le_iff₀ hd]
  have h3 : θ ^ 3 ≤ θ ^ 2 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
  have h4 : θ ^ 4 ≤ θ ^ 2 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
  have h5 : θ ^ 5 ≤ θ ^ 3 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
  have h4' : θ ^ 4 ≤ θ ^ 3 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
  have a1 := (abs_le.1 hb1).1
  have a2 := (abs_le.1 hb2).2
  nlinarith [mul_le_mul_of_nonneg_left h4' h0.le]

/-- `φ(θ) → ∞` as `θ → 2π⁻`. -/
theorem cycloidRatio_tendsto_top : Tendsto cycloidRatio (𝓝[<] (2 * π)) atTop := by
  -- numerator → 2π > 0, denominator → 0⁺
  have hnum : Tendsto (fun θ => θ - sin θ) (𝓝[<] (2 * π)) (𝓝 (2 * π - sin (2 * π))) :=
    ((continuous_id.sub continuous_sin).tendsto _).mono_left nhdsWithin_le_nhds
  rw [sin_two_pi, sub_zero] at hnum
  have hden : Tendsto (fun θ => 1 - cos θ) (𝓝[<] (2 * π)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (((continuous_const (y := (1:ℝ))).sub continuous_cos).tendsto (2 * π)).mono_left
        (nhdsWithin_le_nhds (s := Iio (2 * π)))
      simp only [Pi.sub_apply, cos_two_pi, sub_self] at this; exact this
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds
        (show (0:ℝ) < 2 * π by positivity))] with θ h1 h2
      exact Set.mem_Ioi.2 (one_sub_cos_pos h2 h1)
  exact hnum.pos_mul_atTop (by positivity) (tendsto_inv_nhdsGT_zero.comp hden) |>.congr
    (fun θ => by simp [cycloidRatio, div_eq_mul_inv])

/-- **Spec `brachistochrone-descent-time`, well-posedness.** For every `ρ = X/Y > 0` the
equation `φ(θ) = ρ` has exactly one root in `(0, 2π)`. -/
theorem brach_root_existsUnique {ρ : ℝ} (hρ : 0 < ρ) :
    ∃! θ, θ ∈ Ioo 0 (2 * π) ∧ cycloidRatio θ - ρ = 0 := by
  have hπ := pi_gt_three
  -- a point below ρ, and a point above ρ
  set θ1 := min (ρ / 2) 1 with h1def
  have hθ1 : 0 < θ1 := lt_min (by positivity) one_pos
  have hθ1' : θ1 ≤ 1 := min_le_right _ _
  have hlo : cycloidRatio θ1 < ρ := by
    have := cycloidRatio_le hθ1 hθ1'
    have : θ1 ≤ ρ / 2 := min_le_left _ _
    linarith
  obtain ⟨θ2, hhi, hθ2I⟩ := ((cycloidRatio_tendsto_top.eventually (eventually_gt_atTop ρ)).and
    (Ioo_mem_nhdsLT (show (1:ℝ) < 2 * π by linarith))).exists
  have hlt : θ1 ≤ θ2 := by linarith [hθ2I.1]
  have hsub : Icc θ1 θ2 ⊆ Ioo 0 (2 * π) := fun θ hθ =>
    ⟨by linarith [hθ.1], by linarith [hθ.2, hθ2I.2]⟩
  have hcont : ContinuousOn cycloidRatio (Icc θ1 θ2) := fun θ hθ =>
    (cycloidRatio_hasDerivAt (hsub hθ).1 (hsub hθ).2).continuousAt.continuousWithinAt
  obtain ⟨θ, hθ, hθv⟩ := intermediate_value_Icc hlt hcont ⟨hlo.le, hhi.le⟩
  refine ⟨θ, ⟨hsub hθ, by rw [hθv]; ring⟩, fun φ ⟨hφ, hφv⟩ => ?_⟩
  exact cycloidRatio_strictMonoOn.injOn hφ (hsub hθ) (by linarith)

/-- The root `θ*(ρ)` (junk value `0` for `ρ ≤ 0`). -/
def brachRoot (ρ : ℝ) : ℝ :=
  if h : 0 < ρ then Classical.choose (brach_root_existsUnique h).exists else 0

/-- For `ρ > 0`, `θ*(ρ)` lies in `(0, 2π)` and satisfies `φ(θ*(ρ)) = ρ`. -/
theorem brachRoot_spec {ρ : ℝ} (hρ : 0 < ρ) :
    brachRoot ρ ∈ Ioo 0 (2 * π) ∧ cycloidRatio (brachRoot ρ) = ρ := by
  unfold brachRoot; rw [dite_eq_left hρ]
  obtain ⟨h1, h2⟩ := Classical.choose_spec (brach_root_existsUnique hρ).exists
  exact ⟨h1, by linarith⟩

/-- `θ*(ρ) → 0` as `ρ → 0⁺`. -/
theorem brachRoot_tendsto : Tendsto brachRoot (𝓝[>] 0) (𝓝[>] 0) := by
  have hπ := pi_gt_three
  apply tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set ε' := min ε 1
    have hε' : 0 < ε' := lt_min hε one_pos
    have hε'I : ε' ∈ Ioo 0 (2 * π) := ⟨hε', by have : ε' ≤ 1 := min_le_right _ _; linarith⟩
    have hφ : 0 < cycloidRatio ε' := by
      unfold cycloidRatio
      apply div_pos _ (one_sub_cos_pos hε'I.1 hε'I.2)
      have := sin_lt hε'; linarith
    refine ⟨cycloidRatio ε', hφ, fun ρ hρ hd => ?_⟩
    have hρ' : (0:ℝ) < ρ := hρ
    rw [Real.dist_eq, sub_zero, abs_of_pos hρ'] at hd
    obtain ⟨hI, hv⟩ := brachRoot_spec hρ'
    rw [Real.dist_eq, sub_zero, abs_of_pos hI.1]
    have : brachRoot ρ < ε' := by
      by_contra h
      have h := not_lt.1 h
      rcases h.lt_or_eq with h | h
      · have := cycloidRatio_strictMonoOn hε'I hI h; linarith
      · rw [← h] at hv; linarith
    exact lt_of_lt_of_le this (min_le_left _ _)
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact (brachRoot_spec hρ).1.1

/-- `θ²/(1 − cos θ) → 2` as `θ → 0⁺`. -/
theorem sq_div_one_sub_cos : Tendsto (fun θ => θ ^ 2 / (1 - cos θ)) (𝓝[>] 0) (𝓝 2) := by
  have hu : Tendsto (fun θ : ℝ => θ / 2) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((continuous_id.div_const (2:ℝ)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact div_ne_zero (ne_of_gt (show (0:ℝ) < θ from hθ)) two_ne_zero
  have h := (((tendsto_sin_div_nhdsNE_zero.comp hu).inv₀ one_ne_zero).pow 2).const_mul 2
  rw [inv_one, one_pow, mul_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds
    (show (0:ℝ) < 2 * π by positivity))] with θ h0 h1
  have h0' : (0:ℝ) < θ := h0
  have hs := sin_half_pos h0' h1
  simp only [Function.comp]
  rw [one_sub_cos_eq]
  field_simp

/-- **Spec `brachistochrone-descent-time`, limit "nearly vertical drop (free fall)".** For
`Y, g > 0`, the descent time `θ* √(Y/(g(1 − cos θ*)))` tends to `√(2Y/g)` as `X → 0⁺`. -/
theorem brach_free_fall {Y g : ℝ} (hY : 0 < Y) (hg : 0 < g) :
    Tendsto (fun X => brachRoot (X / Y) * √(Y / (g * (1 - cos (brachRoot (X / Y))))))
      (𝓝[>] 0) (𝓝 (√(2 * Y / g))) := by
  have hρ : Tendsto (fun X => X / Y) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((continuous_id.div_const Y).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with X hX
      exact Set.mem_Ioi.2 (div_pos hX hY)
  have hθ := brachRoot_tendsto.comp hρ
  have h := ((sq_div_one_sub_cos.comp hθ).const_mul (Y / g)).sqrt
  rw [show Y / g * 2 = 2 * Y / g by ring] at h
  apply h.congr'
  filter_upwards [hθ.eventually self_mem_nhdsWithin, hρ.eventually self_mem_nhdsWithin]
    with X hX hX2
  obtain ⟨hI, -⟩ := brachRoot_spec (show (0:ℝ) < X / Y from hX2)
  simp only [Function.comp]
  generalize brachRoot (X / Y) = θ at hI ⊢
  have hd := one_sub_cos_pos hI.1 hI.2
  rw [show Y / g * (θ ^ 2 / (1 - cos θ)) = θ ^ 2 * (Y / (g * (1 - cos θ))) by
    field_simp, sqrt_mul (sq_nonneg _), sqrt_sq hI.1.le]

end Stoodfast.Fields.Mechanics

end

#print axioms Stoodfast.Fields.Mechanics.cycloidRatio_strictMonoOn
#print axioms Stoodfast.Fields.Mechanics.brach_root_existsUnique
#print axioms Stoodfast.Fields.Mechanics.brach_free_fall
