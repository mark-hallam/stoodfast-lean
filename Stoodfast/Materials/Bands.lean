/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib
import Stoodfast.Units.Constants

/-!
# Materials · band structure · the first Kronig–Penney gap

**The model.** In the Kronig–Penney model with delta-function barriers (period `a`, barrier
strength `P = m_e V₀ b a/ħ²` held fixed as `b → 0`), a state of energy `E = ħ² x²/(2 m_e a²)`
with Bloch wavevector `k` exists iff

  `cos(k a) = cos x + P sin x / x`

(R. de L. Kronig and W. G. Penney, *Proc. R. Soc. A* 130, 499 (1931); C. Kittel, *Introduction
to Solid State Physics*, 8th ed., ch. 7, problem on the delta-function limit, to check). This
condition is taken as the definition of the band structure; it is NOT derived here from the
Schrödinger equation.

At the zone boundary `k a = π` the first band ends at `x = π` (for every `P`) and the second
band starts at the `x ∈ (π, 2π)` with `P = −x cos(x/2)/sin(x/2)`; the gap is
`E_g = ħ² (x² − π²)/(2 m_e a²)` (the spec's parametric form, parameter `x`).

## Main results

No `sorry`, no new axioms.

* `kp_edge_lower`: `x = π` satisfies the condition at `k a = π` for every `P`.
* `kp_edge_upper`: for `x ∈ (π, 2π)` and the spec's `P(x)`, the condition at `k a = π` holds.
* `barrierStrength_pi`, `barrierStrength_strictMonoOn`, `barrierStrength_continuousOn`,
  `barrierStrength_tendsto`: `P(π) = 0`, `P` is continuous and strictly increasing on
  `[π, 2π)` and `P → +∞` as `x → 2π⁻`.
* `exists_unique_x`: hence for every `P ≥ 0` there is exactly one `x ∈ [π, 2π)`, so the
  parametrisation covers every barrier strength once.
* `bandGap_weak`: the spec's weak-potential limit `E_g / (2 P ħ²/(m_e a²)) → 1` as `x → π⁺`
  (`P → 0⁺`), the nearly-free-electron gap `2|V_G|`.
* `bandGap_strong`: `E_g → 3π²ħ²/(2 m_e a²)` as `x → 2π⁻` (`P → ∞`, isolated wells).
* `dim_bandGap`: `ħ²/(m_e a²)` is an energy.

## Not proved

The Kronig–Penney condition itself (transfer-matrix solution of the
Schrödinger equation with delta barriers); that the gap found is the *first* gap (that no
other solution of `cos x + P sin x/x = −1` lies in `(π, x)`); real crystals.
-/

noncomputable section

namespace Stoodfast.Materials.Bands

open Real Filter Topology Set

/-- Right-hand side of the Kronig–Penney condition `cos x + P sin x / x`. -/
def kpRHS (P x : ℝ) : ℝ := cos x + P * sin x / x

/-- The spec's barrier strength at the upper edge, `P(x) = −x cos(x/2)/sin(x/2)`. -/
def barrierStrength (x : ℝ) : ℝ := -x * cos (x / 2) / sin (x / 2)

/-- The spec's gap `E_g = ħ²(x² − π²)/(2 m_e a²)`. -/
def bandGap (hbar me a x : ℝ) : ℝ := hbar ^ 2 * (x ^ 2 - π ^ 2) / (2 * me * a ^ 2)

/-- Lower edge: `x = π` solves `cos(ka) = −1` for every barrier strength. -/
theorem kp_edge_lower (P : ℝ) : kpRHS P π = cos π := by simp [kpRHS]

/-- For `x ∈ (π, 2π)`, `sin(x/2) > 0`. -/
lemma sin_half_pos {x : ℝ} (hx : x ∈ Ioo π (2 * π)) : 0 < sin (x / 2) :=
  sin_pos_of_pos_of_lt_pi (by linarith [hx.1, pi_pos]) (by linarith [hx.2])

/-- Upper edge: with `P = P(x)`, `cos x + P sin x / x = −1 = cos π`. -/
theorem kp_edge_upper {x : ℝ} (hx : x ∈ Ioo π (2 * π)) :
    kpRHS (barrierStrength x) x = cos π := by
  have hs := sin_half_pos hx
  have hx0 : 0 < x := by linarith [hx.1, pi_pos]
  unfold kpRHS barrierStrength
  have h2 : x = 2 * (x / 2) := by ring
  rw [h2, sin_two_mul, cos_two_mul, ← h2, cos_pi]
  field_simp
  ring

/-- `P(π) = 0`: the upper edge meets the lower edge for a vanishing barrier. -/
theorem barrierStrength_pi : barrierStrength π = 0 := by simp [barrierStrength]

/-- `u ↦ −cos u / sin u` is strictly increasing on `[π/2, π)`. -/
lemma neg_cot_strictMonoOn :
    StrictMonoOn (fun u => -cos u / sin u) (Ico (π / 2) π) := by
  intro u hu v hv huv
  have hsu : 0 < sin u := sin_pos_of_pos_of_lt_pi (by linarith [hu.1, pi_pos]) hu.2
  have hsv : 0 < sin v := sin_pos_of_pos_of_lt_pi (by linarith [hv.1, pi_pos]) hv.2
  simp only
  rw [div_lt_div_iff₀ hsu hsv]
  have : sin (u - v) < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith)
    (by linarith [hu.1, hv.2])
  rw [sin_sub] at this
  linarith

/-- `−cos u / sin u ≥ 0` for `u ∈ [π/2, π)`. -/
lemma neg_cot_nonneg {u : ℝ} (hu : u ∈ Ico (π / 2) π) : 0 ≤ -cos u / sin u := by
  have hs : 0 < sin u := sin_pos_of_pos_of_lt_pi (by linarith [hu.1, pi_pos]) hu.2
  have hc : cos u ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hu.1 (by linarith [hu.2, pi_pos])
  exact div_nonneg (by linarith) hs.le

/-- `P(x)` is strictly increasing on `[π, 2π)`. -/
theorem barrierStrength_strictMonoOn : StrictMonoOn barrierStrength (Ico π (2 * π)) := by
  intro x hx y hy hxy
  have hx' : x / 2 ∈ Ico (π / 2) π := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy' : y / 2 ∈ Ico (π / 2) π := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hf := neg_cot_strictMonoOn hx' hy' (by linarith)
  have h0 := neg_cot_nonneg hx'
  have hx0 : 0 < x := by linarith [hx.1, pi_pos]
  simp only at hf h0
  have e : ∀ z, barrierStrength z = z * (-cos (z / 2) / sin (z / 2)) := fun z => by
    unfold barrierStrength; ring
  rw [e, e]
  calc x * (-cos (x / 2) / sin (x / 2)) ≤ y * (-cos (x / 2) / sin (x / 2)) :=
        mul_le_mul_of_nonneg_right hxy.le h0
    _ < y * (-cos (y / 2) / sin (y / 2)) := mul_lt_mul_of_pos_left hf (by linarith)

/-- `P(x)` is continuous on `[π, 2π)`. -/
theorem barrierStrength_continuousOn : ContinuousOn barrierStrength (Ico π (2 * π)) := by
  unfold barrierStrength
  refine ContinuousOn.div
    (continuous_id.neg.mul (continuous_cos.comp (continuous_id.div_const (2:ℝ)))).continuousOn
    (continuous_sin.comp (continuous_id.div_const (2:ℝ))).continuousOn (fun x hx => ?_)
  exact (sin_pos_of_pos_of_lt_pi (by linarith [hx.1, pi_pos]) (by linarith [hx.2])).ne'

/-- `P(x) → +∞` as `x → 2π⁻` (strong barriers). -/
theorem barrierStrength_tendsto : Tendsto barrierStrength (𝓝[<] (2 * π)) atTop := by
  have hev : ∀ᶠ x in 𝓝[<] (2 * π), x ∈ Ioo π (2 * π) := Ioo_mem_nhdsLT (by linarith [pi_pos])
  have hnum : Tendsto (fun x => -x * cos (x / 2)) (𝓝[<] (2 * π)) (𝓝 (2 * π)) := by
    have : ContinuousAt (fun x => -x * cos (x / 2)) (2 * π) := by fun_prop
    have h := this.tendsto
    rw [show 2 * π / 2 = π by ring, cos_pi] at h
    simpa using h.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun x => sin (x / 2)) (𝓝[<] (2 * π)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt (fun x => sin (x / 2)) (2 * π) := by fun_prop
      have h := this.tendsto
      rw [show 2 * π / 2 = π by ring, sin_pi] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [hev] with x hx using sin_half_pos hx
  have := hnum.pos_mul_atTop (by positivity) (tendsto_inv_nhdsGT_zero.comp hden)
  refine this.congr' (Eventually.of_forall fun x => ?_)
  simp [barrierStrength, div_eq_mul_inv]

/-- **Well-posedness.** For every `P ≥ 0` there is exactly one `x ∈ [π, 2π)` with `P(x) = P`. -/
theorem exists_unique_x {P : ℝ} (hP : 0 ≤ P) :
    ∃! x, x ∈ Ico π (2 * π) ∧ barrierStrength x = P := by
  have hev : ∀ᶠ x in 𝓝[<] (2 * π), x ∈ Ioo π (2 * π) := Ioo_mem_nhdsLT (by linarith [pi_pos])
  obtain ⟨b, hbP, hb⟩ := ((barrierStrength_tendsto.eventually (eventually_ge_atTop P)).and
    hev).exists
  have hsub : Icc π b ⊆ Ico π (2 * π) := fun z hz => ⟨hz.1, lt_of_le_of_lt hz.2 hb.2⟩
  obtain ⟨x, hx, hxP⟩ := intermediate_value_Icc hb.1.le
    (barrierStrength_continuousOn.mono hsub) ⟨by rw [barrierStrength_pi]; exact hP, hbP⟩
  refine ⟨x, ⟨hsub hx, hxP⟩, fun z ⟨hz, hzP⟩ => ?_⟩
  exact barrierStrength_strictMonoOn.injOn hz (hsub hx) (hzP.trans hxP.symm)

/-- `−cos(x/2)/(x − π) → 1/2` as `x → π`. -/
lemma slope_neg_cos_half :
    Tendsto (fun x => -cos (x / 2) / (x - π)) (𝓝[≠] π) (𝓝 (1 / 2)) := by
  have h : HasDerivAt (fun x => -cos (x / 2)) (1 / 2) π := by
    have := (((hasDerivAt_id π).div_const 2).cos).neg
    convert this using 1
    · ext x; simp
    · simp
  refine (hasDerivAt_iff_tendsto_slope.1 h).congr (fun x => ?_)
  rw [slope_def_field]
  simp

/-- **Weak-potential limit** (spec `limits[0]`): as `x → π⁺` (`P → 0⁺`),
`E_g / (2 P ħ²/(m_e a²)) → 1`, the nearly-free-electron gap. -/
theorem bandGap_weak {hbar me a : ℝ} (hh : hbar ≠ 0) (hm : me ≠ 0) (ha : a ≠ 0) :
    Tendsto (fun x => bandGap hbar me a x /
      (2 * (-x * cos (x / 2) / sin (x / 2)) * hbar ^ 2 / (me * a ^ 2))) (𝓝[>] π) (𝓝 1) := by
  have hev : ∀ᶠ x in 𝓝[>] π, x ∈ Ioo π (2 * π) := Ioo_mem_nhdsGT (by linarith [pi_pos])
  have hsl := (slope_neg_cos_half.mono_left (nhdsWithin_mono _
    (show Ioi π ⊆ {π}ᶜ from fun x hx => ne_of_gt hx))).inv₀ (by norm_num)
  have hc : ContinuousAt (fun x => (x + π) * sin (x / 2) / (4 * x)) π := by
    exact ContinuousAt.div ((continuous_id.add continuous_const).mul
      (continuous_sin.comp (continuous_id.div_const (2:ℝ)))).continuousAt
      (continuous_const.mul continuous_id).continuousAt (mul_pos four_pos pi_pos).ne'
  have := (hc.tendsto.mono_left nhdsWithin_le_nhds).mul hsl
  have hv : (π + π) * sin (π / 2) / (4 * π) * (1 / 2)⁻¹ = 1 := by
    rw [sin_pi_div_two]; field_simp; ring
  rw [hv] at this
  refine this.congr' ?_
  filter_upwards [hev] with x hx
  have hs := sin_half_pos hx
  have hx0 : 0 < x := by linarith [hx.1, pi_pos]
  have hxπ : x - π ≠ 0 := sub_ne_zero.2 (ne_of_gt hx.1)
  have hcos : cos (x / 2) < 0 := cos_neg_of_pi_div_two_lt_of_lt (by linarith [hx.1])
    (by linarith [hx.2, pi_pos])
  simp only [bandGap]
  field_simp
  ring

/-- **Strong-barrier limit** (spec `limits[1]`): as `x → 2π⁻` (`P → ∞`),
`E_g → 3π²ħ²/(2 m_e a²)`. -/
theorem bandGap_strong (hbar me a : ℝ) :
    Tendsto (bandGap hbar me a) (𝓝[<] (2 * π)) (𝓝 (3 * π ^ 2 * hbar ^ 2 / (2 * me * a ^ 2))) := by
  have : Continuous (bandGap hbar me a) := by unfold bandGap; fun_prop
  have h : Tendsto (bandGap hbar me a) (𝓝[<] (2 * π)) (𝓝 (bandGap hbar me a (2 * π))) :=
    (this.tendsto (2 * π)).mono_left nhdsWithin_le_nhds
  convert h using 2
  unfold bandGap; ring

open Dim in
/-- `ħ²/(m_e a²)` is an energy (`ħ` has the dimension of the Planck constant). -/
theorem dim_bandGap : SI.dim_h ^ (2 : ℤ) / (M * L ^ (2 : ℤ)) = energy := by dim_eq

end Stoodfast.Materials.Bands

#print axioms Stoodfast.Materials.Bands.kp_edge_lower
#print axioms Stoodfast.Materials.Bands.kp_edge_upper
#print axioms Stoodfast.Materials.Bands.barrierStrength_strictMonoOn
#print axioms Stoodfast.Materials.Bands.barrierStrength_tendsto
#print axioms Stoodfast.Materials.Bands.exists_unique_x
#print axioms Stoodfast.Materials.Bands.bandGap_weak
#print axioms Stoodfast.Materials.Bands.bandGap_strong
#print axioms Stoodfast.Materials.Bands.dim_bandGap
