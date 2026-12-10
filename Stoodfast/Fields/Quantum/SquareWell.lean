/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Quantum spec: bound states of a finite square well — the infinite-well limit

**What this file says.** The spec `finite-square-well-bound-states` gives the `n`-th level of
a well of depth `V₀` and width `L` as `E = V₀ cos² θ`, where `θ ∈ (0, π/2)` solves

  `z₀ cos θ − θ − (n − 1)π/2 = 0`,  `z₀ = L √(2 m_e V₀)/(2ħ)`

(the even and odd matching conditions written as one equation in `θ`; e.g. D. J. Griffiths,
*Introduction to Quantum Mechanics*, 2nd ed., §2.6, to check).

## Main results

* `well_root_existsUnique`: for `z₀ > (n − 1)π/2` the equation has exactly one root in
  `(0, π/2)` (well-posedness; the left side is strictly decreasing).
* `well_deep`: as `V₀ → ∞` the level divided by the infinite-well value
  `n² π² ħ²/(2 m_e L²)` tends to 1.

## Assumptions

The spec's matching equation (from the Schrödinger equation).

## Not proved

Its derivation; the shallow (delta-well) limit.
-/

noncomputable section

namespace Stoodfast.Fields.Quantum

open Real Set Filter Topology

/-- The matching function `z₀ cos θ − θ − c`, `c = (n − 1)π/2`. -/
def wellFn (z0 c θ : ℝ) : ℝ := z0 * cos θ - θ - c

/-- For `z₀ > 0` the matching function `θ ↦ z₀ cos θ − θ − c` is strictly decreasing on
`[0, π/2]`. -/
theorem wellFn_strictAntiOn {z0 c : ℝ} (hz : 0 < z0) :
    StrictAntiOn (wellFn z0 c) (Icc 0 (π / 2)) := by
  intro x hx y hy hxy
  unfold wellFn
  have : cos y < cos x := cos_lt_cos_of_nonneg_of_le_pi hx.1 (by linarith [hy.2, pi_pos]) hxy
  nlinarith

/-- **Spec `finite-square-well-bound-states`, well-posedness.** For `z₀ > c ≥ 0` the equation
`z₀ cos θ − θ − c = 0` has exactly one root in `(0, π/2)`. -/
theorem well_root_existsUnique {z0 c : ℝ} (hc : 0 ≤ c) (hzc : c < z0) :
    ∃! θ, θ ∈ Ioo 0 (π / 2) ∧ wellFn z0 c θ = 0 := by
  have hz : 0 < z0 := by linarith
  have hcont : ContinuousOn (wellFn z0 c) (Icc 0 (π / 2)) := by unfold wellFn; fun_prop
  have h0 : wellFn z0 c 0 = z0 - c := by simp [wellFn]
  have h1 : wellFn z0 c (π / 2) = -(π / 2) - c := by simp [wellFn]
  obtain ⟨θ, hθ, hθv⟩ := intermediate_value_Icc' (by linarith [pi_pos]) hcont
    (show (0:ℝ) ∈ Icc (wellFn z0 c (π / 2)) (wellFn z0 c 0) by
      rw [h0, h1]; constructor <;> linarith [pi_pos])
  have hθI : θ ∈ Ioo 0 (π / 2) := by
    refine ⟨lt_of_le_of_ne hθ.1 ?_, lt_of_le_of_ne hθ.2 ?_⟩
    · rintro rfl; rw [h0] at hθv; linarith
    · rintro rfl; rw [h1] at hθv; linarith [pi_pos]
  refine ⟨θ, ⟨hθI, hθv⟩, fun φ ⟨hφ, hφv⟩ => ?_⟩
  exact (wellFn_strictAntiOn hz).injOn (Ioo_subset_Icc_self hφ) hθ (hφv.trans hθv.symm)

/-- The root `θ(z₀)` (junk value `0` when `z₀ ≤ c`). -/
def wellRoot (c z0 : ℝ) : ℝ :=
  if h : 0 ≤ c ∧ c < z0 then Classical.choose (well_root_existsUnique h.1 h.2).exists else 0

/-- For `0 ≤ c < z₀`, `wellRoot c z₀` lies in `(0, π/2)` and solves `z₀ cos θ − θ − c = 0`. -/
theorem wellRoot_spec {c z0 : ℝ} (hc : 0 ≤ c) (hzc : c < z0) :
    wellRoot c z0 ∈ Ioo 0 (π / 2) ∧ wellFn z0 c (wellRoot c z0) = 0 := by
  unfold wellRoot; rw [dite_eq_left ⟨hc, hzc⟩]
  exact Classical.choose_spec (well_root_existsUnique hc hzc).exists

/-- `θ(z₀) → π/2` as `z₀ → ∞`. -/
theorem wellRoot_tendsto {c : ℝ} (hc : 0 ≤ c) : Tendsto (wellRoot c) atTop (𝓝 (π / 2)) := by
  -- cos θ = (θ + c)/z₀ ∈ (0, (π/2 + c)/z₀]
  have hcos : Tendsto (fun z0 => cos (wellRoot c z0)) atTop (𝓝 0) := by
    have hb : Tendsto (fun z0 : ℝ => (π / 2 + c) / z0) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    · filter_upwards [eventually_gt_atTop c] with z0 hz
      obtain ⟨⟨h0, h1⟩, -⟩ := wellRoot_spec hc hz
      exact (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩).le
    · filter_upwards [eventually_gt_atTop c] with z0 hz
      obtain ⟨⟨h0, h1⟩, hv⟩ := wellRoot_spec hc hz
      unfold wellFn at hv
      have hz0 : 0 < z0 := by linarith
      rw [le_div_iff₀ hz0]
      nlinarith
  have := (continuous_arccos.tendsto 0).comp hcos
  rw [arccos_zero] at this
  apply this.congr'
  filter_upwards [eventually_gt_atTop c] with z0 hz
  obtain ⟨⟨h0, h1⟩, -⟩ := wellRoot_spec hc hz
  exact arccos_cos h0.le (by linarith [pi_pos])

/-- **Spec `finite-square-well-bound-states`, limit "deep well (infinite square well)".**
For `n ≥ 1`, `L, m_e, ħ > 0`, with `z₀ = L √(2 m_e V₀)/(2ħ)` and `θ` the root,
`V₀ cos² θ / (n² π² ħ²/(2 m_e L²)) → 1` as `V₀ → ∞`. -/
theorem well_deep {n L me ħ : ℝ} (hn : 1 ≤ n) (hL : 0 < L) (hm : 0 < me) (hħ : 0 < ħ) :
    Tendsto (fun V0 => V0 * cos (wellRoot ((n - 1) * π / 2) (L * √(2 * me * V0) / (2 * ħ))) ^ 2 /
      (n ^ 2 * π ^ 2 * ħ ^ 2 / (2 * me * L ^ 2))) atTop (𝓝 1) := by
  set c := (n - 1) * π / 2 with hcdef
  have hc : 0 ≤ c := by have := pi_pos; rw [hcdef]; have : 0 ≤ n - 1 := by linarith
                        positivity
  -- z₀ → ∞
  have hz : Tendsto (fun V0 : ℝ => L * √(2 * me * V0) / (2 * ħ)) atTop atTop := by
    have h1 : Tendsto (fun V0 : ℝ => √(2 * me * V0)) atTop atTop :=
      tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
    exact (h1.const_mul_atTop hL).atTop_div_const (by positivity)
  have hθ := (wellRoot_tendsto hc).comp hz
  -- ratio = 4 (θ + c)²/(n² π²) → 4 (π/2 + c)²/(n² π²) = 1
  have hn0 : 0 < n := by linarith
  have h := ((hθ.add_const c).pow 2).const_mul (4 / (n ^ 2 * π ^ 2))
  rw [show 4 / (n ^ 2 * π ^ 2) * (π / 2 + c) ^ 2 = 1 by
    rw [hcdef]; have := pi_pos; field_simp; ring] at h
  apply h.congr'
  filter_upwards [hz.eventually (eventually_gt_atTop c), eventually_gt_atTop 0] with V0 hV hV0
  obtain ⟨-, hv⟩ := wellRoot_spec hc hV
  simp only [Function.comp]
  generalize wellRoot c (L * √(2 * me * V0) / (2 * ħ)) = θ at hv ⊢
  unfold wellFn at hv
  -- cos θ = (θ + c)/z₀ and z₀² = L² 2 m V₀/(4 ħ²)
  have hz0 : 0 < L * √(2 * me * V0) / (2 * ħ) := by
    have := sqrt_pos.2 (show 0 < 2 * me * V0 by positivity); positivity
  have hcosθ : cos θ = (θ + c) / (L * √(2 * me * V0) / (2 * ħ)) := by
    rw [eq_div_iff hz0.ne']; linarith
  have hs2 : √(2 * me * V0) ^ 2 = 2 * me * V0 := sq_sqrt (by positivity)
  rw [hcosθ, div_pow, div_pow, mul_pow, hs2]
  have := pi_pos
  field_simp
  ring

end Stoodfast.Fields.Quantum

end

#print axioms Stoodfast.Fields.Quantum.well_root_existsUnique
#print axioms Stoodfast.Fields.Quantum.well_deep
