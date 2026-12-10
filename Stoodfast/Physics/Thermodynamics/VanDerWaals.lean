/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Physics layer · thermodynamics · van der Waals compressibility factor

The van der Waals equation `p = R T/(V − b) − a/V²` (J. D. van der Waals 1873; P. Atkins,
J. de Paula and J. Keeler, *Atkins' Physical Chemistry*, 11th ed., OUP 2018, Topic 1C,
Eq. 1C.5a — to check), written for the compressibility factor `Z = pV/(RT)` with
`A = a p/(RT)²` and `B = b p/(RT)`, is the cubic

  `Z³ − (1 + B) Z² + A Z − A B = 0`.

With `V = Z R T/p`, `R T/(V − b) = p/(Z − B)` and `a/V² = p A/Z²`, so for `Z > B` the
cubic is equivalent to `ψ(Z) = 1/(Z − B) − A/Z² = 1`.

## Main definitions

* `vdwCubic`: the cubic `Z³ − (1 + B) Z² + A Z − A B`.
* `vdwPsi`: `ψ(Z) = 1/(Z − B) − A/Z²`.
* `vdwZ`: the spec `van-der-waals-compressibility` (exact form), the real root of the cubic.

## Main results

* `vdwCubic_eq`: `Z³ − (1 + B) Z² + A Z − A B = Z² (Z − 1 − B) + A (Z − B)`.
* `vdwCubic_eq_zero_iff`: the cubic and the van der Waals equation (in `Z`) agree for
  `Z > B`.
* `vdw_pressure_eq`: the van der Waals pressure at `V = Z R T/p` is `p ψ(Z)`.
* `vdwCubic_neg_of_le`: the cubic has no real root `Z ≤ B`.
* `vdwPsi_strictAntiOn`: above the critical temperature `ψ` is strictly decreasing on
  `(B, ∞)`.
* `vdwRoot_existsUnique`: above the critical temperature (`A/B < 27/8`, i.e.
  `T > 8a/(27 R b)`) the cubic has exactly one real root, and it lies in `(B, 1 + B]`.
* `vdwZ_spec`: if the cubic has a root, `vdwZ` is one, and `B < vdwZ ≤ 1 + B`.
* `vdw_supercritical`: `T > 8a/(27 R b)` gives `8A < 27B`.
* `tendsto_vdwZ_low_p`: `(Z − 1)/p → (b − a/(RT))/(RT)` as `p → 0⁺` (second virial
  coefficient `b − a/(RT)`).
* `tendsto_vdwZ_high_p`: `Z/(1 + bp/(RT)) → 1` as `p → ∞`.

## Assumptions

The van der Waals equation (a model); `a, b, R, T > 0`, `T > T_c`.

## Not proved

The subcritical (three-root) region.
-/

noncomputable section

namespace Stoodfast.Physics.Thermo

open Real Set Filter Topology

/-- The van der Waals cubic in `Z`. -/
def vdwCubic (A B z : ℝ) : ℝ := z ^ 3 - (1 + B) * z ^ 2 + A * z - A * B

/-- `ψ(Z) = 1/(Z − B) − A/Z²` (the van der Waals equation divided by `p`). -/
def vdwPsi (A B z : ℝ) : ℝ := 1 / (z - B) - A / z ^ 2

/-- The cubic regrouped: `Z³ − (1 + B) Z² + A Z − A B = Z² (Z − 1 − B) + A (Z − B)`. -/
theorem vdwCubic_eq (A B z : ℝ) : vdwCubic A B z = z ^ 2 * (z - 1 - B) + A * (z - B) := by
  unfold vdwCubic; ring

/-- **The cubic is the van der Waals equation:** for `Z > B > 0`, cubic `= 0 ↔ ψ(Z) = 1`. -/
theorem vdwCubic_eq_zero_iff {A B z : ℝ} (hB : 0 < B) (hz : B < z) :
    vdwCubic A B z = 0 ↔ vdwPsi A B z = 1 := by
  have h1 : z - B ≠ 0 := by linarith
  have h2 : z ≠ 0 := by linarith
  unfold vdwPsi
  rw [vdwCubic_eq]
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    field_simp at h
    linarith

/-- The van der Waals pressure written with `Z`: `R T/(V − b) − a/V² = p ψ(Z)` at
`V = Z R T/p`, `A = a p/(RT)²`, `B = b p/(RT)`. -/
theorem vdw_pressure_eq (a b p R T z : ℝ) (hb : 0 < b) (hp : 0 < p) (hR : 0 < R) (hT : 0 < T)
    (hz : b * p / (R * T) < z) :
    R * T / (z * R * T / p - b) - a / (z * R * T / p) ^ 2 =
      p * vdwPsi (a * p / (R * T) ^ 2) (b * p / (R * T)) z := by
  have hz0 : 0 < z := lt_trans (by positivity) hz
  have hzb : 0 < z - b * p / (R * T) := by linarith
  have hV : z * R * T / p - b = (R * T / p) * (z - b * p / (R * T)) := by field_simp
  unfold vdwPsi
  rw [hV]
  field_simp

/-- No real root at or below `B`. -/
theorem vdwCubic_neg_of_le {A B z : ℝ} (hA : 0 < A) (hB : 0 < B) (hz : z ≤ B) :
    vdwCubic A B z < 0 := by
  rw [vdwCubic_eq]
  rcases eq_or_ne z 0 with rfl | hz0
  · simp; nlinarith
  · have : 0 < z ^ 2 := by positivity
    nlinarith

/-- Above the critical temperature `ψ` is strictly decreasing on `(B, ∞)`. -/
theorem vdwPsi_strictAntiOn {A B : ℝ} (_hA : 0 < A) (hB : 0 < B) (hc : 8 * A < 27 * B) :
    StrictAntiOn (vdwPsi A B) (Ioi B) := by
  have hd : ∀ z ∈ Ioi B, HasDerivAt (vdwPsi A B) (-1 / (z - B) ^ 2 + 2 * A / z ^ 3) z := by
    intro z hz
    have hz' : B < z := hz
    have h1 : z - B ≠ 0 := by linarith
    have h2 : z ≠ 0 := by linarith
    have hp : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * z ^ 1 * 1) / (z ^ 2) ^ 2) z := by
      convert (hasDerivAt_pow 2 z).inv (pow_ne_zero 2 h2) using 1; simp
    have h := (((hasDerivAt_id' z).sub_const B).inv h1).sub (hp.const_mul A)
    unfold vdwPsi
    have hev : (fun z => 1 / (z - B) - A / z ^ 2) = fun z => (z - B)⁻¹ - A * (z ^ 2)⁻¹ := by
      funext z; ring
    rw [hev]
    convert h using 1
    field_simp
    ring
  apply strictAntiOn_of_deriv_neg (convex_Ioi B)
  · intro z hz
    exact (hd z hz).continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Ioi] at hz
    have hz' : B < z := hz
    rw [(hd z hz).deriv]
    have hzB : 0 < z - B := by linarith
    have hz0 : 0 < z := by linarith
    -- 27 B (z − B)² ≤ 4 z³ since 4z³ − 27Bz² + 54B²z − 27B³ = (z − 3B)²(4z − 3B)
    have key : 27 * B * (z - B) ^ 2 ≤ 4 * z ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (z - 3 * B)) (by linarith : (0:ℝ) ≤ 4 * z - 3 * B)]
    have : 2 * A * (z - B) ^ 2 < z ^ 3 := by nlinarith [pow_pos hzB 2]
    rw [div_add_div _ _ (by positivity) (by positivity), div_neg_iff]
    right
    constructor
    · nlinarith [pow_pos hzB 2, pow_pos hz0 3]
    · positivity

/-- **Exactly one real root** above the critical temperature, in `(B, 1 + B]`. -/
theorem vdwRoot_existsUnique {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hc : 8 * A < 27 * B) :
    ∃! z, vdwCubic A B z = 0 := by
  have hcont : Continuous (vdwCubic A B) := by unfold vdwCubic; fun_prop
  have h0 : vdwCubic A B B < 0 := vdwCubic_neg_of_le hA hB le_rfl
  have h1 : 0 < vdwCubic A B (1 + B) := by rw [vdwCubic_eq]; ring_nf; linarith
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo (by linarith : B ≤ 1 + B) hcont.continuousOn
    ⟨h0, h1⟩
  refine ⟨z, hz0, fun y hy => ?_⟩
  have hyB : B < y := by
    by_contra hle; push Not at hle
    linarith [vdwCubic_neg_of_le hA hB hle]
  exact (vdwPsi_strictAntiOn hA hB hc).injOn hyB hz.1
    (((vdwCubic_eq_zero_iff hB hyB).mp hy).trans ((vdwCubic_eq_zero_iff hB hz.1).mp hz0).symm)

open Classical in
/-- The spec's exact form: the real root of the van der Waals cubic, with
`A = a p/(RT)²`, `B = b p/(RT)`. -/
def vdwZ (a b p R T : ℝ) : ℝ :=
  if h : ∃ z, vdwCubic (a * p / (R * T) ^ 2) (b * p / (R * T)) z = 0 then h.choose else 0

/-- Properties of the root: it solves the cubic and `B < Z ≤ 1 + B`. -/
theorem vdwZ_spec {a b p R T : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hR : 0 < R)
    (hT : 0 < T) :
    (∃ z, vdwCubic (a * p / (R * T) ^ 2) (b * p / (R * T)) z = 0) →
    vdwCubic (a * p / (R * T) ^ 2) (b * p / (R * T)) (vdwZ a b p R T) = 0 ∧
      b * p / (R * T) < vdwZ a b p R T ∧ vdwZ a b p R T ≤ 1 + b * p / (R * T) := by
  intro hex
  set A := a * p / (R * T) ^ 2
  set B := b * p / (R * T)
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hroot : vdwCubic A B (vdwZ a b p R T) = 0 := by
    unfold vdwZ
    split
    · rename_i h'; exact h'.choose_spec
    · contradiction
  refine ⟨hroot, ?_, ?_⟩
  · by_contra hle; push Not at hle
    linarith [vdwCubic_neg_of_le hA hB hle]
  · set z := vdwZ a b p R T
    have hzB : B < z := by
      by_contra hle; push Not at hle
      linarith [vdwCubic_neg_of_le hA hB hle]
    rw [vdwCubic_eq] at hroot
    have : 0 < A * (z - B) := mul_pos hA (by linarith)
    by_contra hgt; push Not at hgt
    have : 0 < z ^ 2 * (z - 1 - B) := mul_pos (by nlinarith) (by linarith)
    linarith

/-- The critical-temperature condition in terms of `a, b, R, T`. -/
theorem vdw_supercritical {a b p R T : ℝ} (hb : 0 < b) (hp : 0 < p) (hR : 0 < R) (hT : 0 < T)
    (hTc : 8 * a / (27 * R * b) < T) :
    8 * (a * p / (R * T) ^ 2) < 27 * (b * p / (R * T)) := by
  rw [div_lt_iff₀ (by positivity)] at hTc
  have hRT : 0 < R * T := by positivity
  rw [show 8 * (a * p / (R * T) ^ 2) = 8 * a * p / (R * T) ^ 2 by ring,
    show 27 * (b * p / (R * T)) = 27 * b * p * (R * T) / (R * T) ^ 2 by field_simp,
    div_lt_div_iff_of_pos_right (by positivity)]
  nlinarith

/-- **Low pressure (second virial coefficient):** `(Z − 1)/p → (b − a/(RT))/(RT)`. -/
theorem tendsto_vdwZ_low_p {a b R T : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) (hT : 0 < T)
    (hTc : 8 * a / (27 * R * b) < T) :
    Tendsto (fun p => (vdwZ a b p R T - 1) / p) (𝓝[>] 0) (𝓝 ((b - a / (R * T)) / (R * T))) := by
  set α := a / (R * T) ^ 2
  set β := b / (R * T)
  have hRT : 0 < R * T := by positivity
  -- for p > 0: Z is the root, B < Z ≤ 1 + B, and (Z − 1)/p = β − α (Z − B)/Z²
  have hroot : ∀ p, 0 < p → vdwCubic (α * p) (β * p) (vdwZ a b p R T) = 0 ∧
      β * p < vdwZ a b p R T ∧ vdwZ a b p R T ≤ 1 + β * p := by
    intro p hp
    have hc := vdw_supercritical hb hp hR hT hTc
    obtain ⟨z, hz, -⟩ := vdwRoot_existsUnique (by positivity) (by positivity) hc
    have := vdwZ_spec ha hb hp hR hT ⟨z, hz⟩
    simp only [α, β, show a * p / (R * T) ^ 2 = a / (R * T) ^ 2 * p by ring,
      show b * p / (R * T) = b / (R * T) * p by ring] at this ⊢
    exact this
  -- lower bound: eventually Z > 1/2, from ψ(1/2) > 1 and ψ decreasing
  have hpsi : Tendsto (fun p => vdwPsi (α * p) (β * p) (1 / 2)) (𝓝[>] 0) (𝓝 2) := by
    have hb0 : Tendsto (fun p : ℝ => 1 / 2 - β * p) (𝓝 0) (𝓝 (1 / 2 - β * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)
    have ha0 : Tendsto (fun p : ℝ => α * p / (1 / 2) ^ 2) (𝓝 0) (𝓝 (α * 0 / (1 / 2) ^ 2)) :=
      (tendsto_const_nhds.mul tendsto_id).div_const _
    have h := (tendsto_const_nhds (x := (1:ℝ))).div hb0 (by norm_num) |>.sub ha0
    have hv : 1 / (1 / 2 - β * 0) - α * 0 / (1 / 2) ^ 2 = (2:ℝ) := by norm_num
    rw [hv] at h
    exact (h.mono_left nhdsWithin_le_nhds).congr fun p => by
      simp only [vdwPsi, Pi.div_apply]
  have hev1 : ∀ᶠ p in 𝓝[>] (0:ℝ), 1 < vdwPsi (α * p) (β * p) (1 / 2) :=
    hpsi.eventually (lt_mem_nhds (by norm_num))
  have hev2 : ∀ᶠ p in 𝓝[>] (0:ℝ), β * p < 1 / 2 := by
    have h0 : Tendsto (fun p : ℝ => β * p) (𝓝 0) (𝓝 (β * 0)) :=
      tendsto_const_nhds.mul tendsto_id
    rw [mul_zero] at h0
    have h := h0.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact h.eventually (gt_mem_nhds (by norm_num))
  have hZlow : ∀ᶠ p in 𝓝[>] (0:ℝ), 1 / 2 < vdwZ a b p R T := by
    filter_upwards [self_mem_nhdsWithin, hev1, hev2] with p (hp : 0 < p) h1 h2
    obtain ⟨hr, hzB, -⟩ := hroot p hp
    have hα : 0 < α * p := by positivity
    have hβ : 0 < β * p := by positivity
    have hc : 8 * (α * p) < 27 * (β * p) := by
      have := vdw_supercritical hb hp hR hT hTc
      simpa [α, β, show a * p / (R * T) ^ 2 = a / (R * T) ^ 2 * p by ring,
        show b * p / (R * T) = b / (R * T) * p by ring] using this
    have hψ := (vdwCubic_eq_zero_iff hβ hzB).mp hr
    by_contra hle; push Not at hle
    rcases hle.lt_or_eq with hlt | heq
    · have h3 : vdwPsi (α * p) (β * p) (1 / 2) < vdwPsi (α * p) (β * p) (vdwZ a b p R T) :=
        vdwPsi_strictAntiOn hα hβ hc (show vdwZ a b p R T ∈ Ioi (β * p) from hzB)
          (show (1 / 2 : ℝ) ∈ Ioi (β * p) from h2) hlt
      linarith
    · rw [heq] at hψ; linarith
  -- (Z − 1)/p = β − α (Z − βp)/Z², and Z → 1
  have hZ1 : Tendsto (fun p => vdwZ a b p R T) (𝓝[>] 0) (𝓝 1) := by
    -- |Z − 1| ≤ βp + αp(1 + βp)·4
    have hup : Tendsto (fun p => 1 + β * p) (𝓝[>] 0) (𝓝 1) := by
      have h0 : Tendsto (fun p : ℝ => 1 + β * p) (𝓝 0) (𝓝 (1 + β * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
      rw [mul_zero, add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hlo : Tendsto (fun p => 1 - 4 * (α * p) * (1 + β * p)) (𝓝[>] 0) (𝓝 1) := by
      have h0 : Tendsto (fun p : ℝ => 1 - 4 * (α * p) * (1 + β * p)) (𝓝 0)
          (𝓝 (1 - 4 * (α * 0) * (1 + β * 0))) :=
        tendsto_const_nhds.sub ((tendsto_const_nhds.mul (tendsto_const_nhds.mul tendsto_id)).mul
          (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)))
      rw [show (1:ℝ) - 4 * (α * 0) * (1 + β * 0) = 1 by ring] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, hZlow] with p (hp : 0 < p) hz
      obtain ⟨hr, hzB, hzu⟩ := hroot p hp
      rw [vdwCubic_eq] at hr
      have hz0 : 0 < vdwZ a b p R T := by linarith
      set z := vdwZ a b p R T
      have hα : 0 < α * p := by positivity
      -- z − 1 − βp = −αp (z − βp)/z² ≥ −4 αp (1 + βp)
      have hz2 : 1 / 4 < z ^ 2 := by nlinarith
      have : z ^ 2 * (z - 1 - β * p) = -(α * p * (z - β * p)) := by linarith
      have hzb : z - β * p ≤ 1 := by linarith
      have h5 : α * p * (z - β * p) ≤ α * p := by nlinarith
      by_cases hd : 0 ≤ z - 1 - β * p
      · nlinarith [mul_pos hα (by positivity : (0:ℝ) < 1 + β * p)]
      · push Not at hd
        have h6 : z ^ 2 * (z - 1 - β * p) < 1 / 4 * (z - 1 - β * p) := by nlinarith
        have h7 : z - 1 - β * p > -(4 * (α * p)) := by linarith
        have h8 : 0 ≤ 4 * (α * p) * (β * p) := by positivity
        nlinarith
    · filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
      exact (hroot p hp).2.2
  have hq : Tendsto (fun p => β - α * ((vdwZ a b p R T - β * p) / vdwZ a b p R T ^ 2))
      (𝓝[>] 0) (𝓝 (β - α * ((1 - β * 0) / 1 ^ 2))) := by
    have hβp : Tendsto (fun p => β * p) (𝓝[>] 0) (𝓝 (β * 0)) :=
      ((continuous_const.mul continuous_id).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    exact tendsto_const_nhds.sub (tendsto_const_nhds.mul ((hZ1.sub hβp).div (hZ1.pow 2)
      (by norm_num)))
  have hval : β - α * ((1 - β * 0) / 1 ^ 2) = (b - a / (R * T)) / (R * T) := by
    simp only [α, β]; field_simp; ring
  rw [hval] at hq
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hZlow] with p (hp : 0 < p) hz
  obtain ⟨hr, -, -⟩ := hroot p hp
  rw [vdwCubic_eq] at hr
  have hz0 : vdwZ a b p R T ≠ 0 := by linarith
  field_simp
  nlinarith

/-- **Very high pressure:** `Z/(1 + bp/(RT)) → 1` as `p → ∞` (molar volume squeezed to `b`). -/
theorem tendsto_vdwZ_high_p {a b R T : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) (hT : 0 < T)
    (hTc : 8 * a / (27 * R * b) < T) :
    Tendsto (fun p => vdwZ a b p R T / (1 + b * p / (R * T))) atTop (𝓝 1) := by
  set α := a / (R * T) ^ 2
  set β := b / (R * T)
  have hα0 : 0 < α := by positivity
  have hβ0 : 0 < β := by positivity
  -- 1 − α/(β² p) ≤ Z/(1 + βp) ≤ 1
  have hlo : Tendsto (fun p => 1 - α / (β ^ 2 * p)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := α)).div_atTop (tendsto_id.const_mul_atTop (by positivity :
      0 < β ^ 2))
    simpa using h.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with p hp
    have hc := vdw_supercritical hb hp hR hT hTc
    obtain ⟨z0, hz0, -⟩ := vdwRoot_existsUnique (by positivity) (by positivity) hc
    obtain ⟨hr, hzB, hzu⟩ := vdwZ_spec ha hb hp hR hT ⟨z0, hz0⟩
    rw [vdwCubic_eq] at hr
    set z := vdwZ a b p R T
    have e1 : a * p / (R * T) ^ 2 = α * p := by simp only [α]; ring
    have e2 : b * p / (R * T) = β * p := by simp only [β]; ring
    rw [e1, e2] at hr
    rw [e2] at hzB hzu ⊢
    have hβp : 0 < β * p := by positivity
    have hz0' : 0 < z := by linarith
    -- z − 1 − βp = −αp (z − βp)/z², with z − βp ≤ 1 and z > βp
    have hden : 0 < 1 + β * p := by linarith
    rw [le_div_iff₀ hden]
    have hzz : β * p * (β * p) < z ^ 2 := by nlinarith
    have hkey : z ^ 2 * (z - 1 - β * p) = -(α * p * (z - β * p)) := by linarith
    have hfrac : α * p * (z - β * p) / z ^ 2 ≤ α / (β ^ 2 * p) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : z - β * p ≤ 1 := by linarith
      have h1 : α * p * (z - β * p) * (β ^ 2 * p) ≤ α * p * (β ^ 2 * p) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [mul_pos hα0 hp]
      nlinarith [mul_pos hα0 hp]
    have hz1 : z - 1 - β * p = -(α * p * (z - β * p) / z ^ 2) := by
      field_simp; linarith
    have : α / (β ^ 2 * p) * (1 + β * p) ≥ α * p * (z - β * p) / z ^ 2 := by
      nlinarith [div_nonneg (by positivity : (0:ℝ) ≤ α) (by positivity : (0:ℝ) ≤ β ^ 2 * p)]
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with p hp
    have hc := vdw_supercritical hb hp hR hT hTc
    obtain ⟨z0, hz0, -⟩ := vdwRoot_existsUnique (by positivity) (by positivity) hc
    obtain ⟨-, -, hzu⟩ := vdwZ_spec ha hb hp hR hT ⟨z0, hz0⟩
    rw [div_le_one (by positivity)]
    exact hzu

end Stoodfast.Physics.Thermo

end

#print axioms Stoodfast.Physics.Thermo.vdwCubic_eq_zero_iff
#print axioms Stoodfast.Physics.Thermo.vdw_pressure_eq
#print axioms Stoodfast.Physics.Thermo.vdwRoot_existsUnique
#print axioms Stoodfast.Physics.Thermo.tendsto_vdwZ_low_p
#print axioms Stoodfast.Physics.Thermo.tendsto_vdwZ_high_p
