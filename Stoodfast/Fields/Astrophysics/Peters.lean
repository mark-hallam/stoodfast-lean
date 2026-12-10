/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Astrophysics spec: Peters' inspiral time of an eccentric binary — the near-circular limit

**What this file says.** The spec `peters-eccentric-inspiral-time` is

  `T = (12/19) c₀⁴/β · ∫₀^{e₀} t^{29/19} (1 + (121/304) t²)^{1181/2299} / (1 − t²)^{3/2} dt`,

with `c₀ = a₀ (1 − e₀²) e₀^{−12/19} (1 + (121/304) e₀²)^{−870/2299}` and
`β = (64/5) G³ m₁ m₂ (m₁ + m₂)/c⁵` (P. C. Peters, Phys. Rev. 136, B1224 (1964), eqs. (5.10)
and (5.14), to check).

## Main results

* `peters_circular`: as `e₀ → 0⁺`, `T/(a₀⁴/(4β)) → 1`, the circular inspiral time.
* `peters_integral_bounds`: the integral lies between `(19/48) e^{48/19}` and `M(e)` times
  it, since the integrand is squeezed between `t^{29/19}` and `M(e₀) t^{29/19}`.
* `petersM_tendsto`: `M(e₀) → 1` as `e₀ → 0⁺`.
* `integral_t_pow`: `∫₀^e t^{29/19} dt = (19/48) e^{48/19}`.

## Assumptions

Peters' orbit-averaged evolution equations (behind the spec's integral).

## Not proved

Those equations; the high-eccentricity limit.
-/

noncomputable section

namespace Stoodfast.Fields.Astrophysics

open Real Set Filter Topology intervalIntegral

/-- Peters' integrand. -/
def petersG (t : ℝ) : ℝ := (1 + 121 / 304 * t ^ 2) ^ (1181 / 2299 : ℝ) / (1 - t ^ 2) ^ (3 / 2 : ℝ)

/-- Upper bound of the integrand's correction on `[0, e]`. -/
def petersM (e : ℝ) : ℝ := (1 + 121 / 304 * e ^ 2) ^ (1181 / 2299 : ℝ) / (1 - e ^ 2) ^ (3 / 2 : ℝ)

/-- For `0 ≤ t ≤ e < 1`, Peters' integrand satisfies `1 ≤ petersG t ≤ petersM e`. -/
theorem petersG_bounds {e t : ℝ} (he : e < 1) (ht0 : 0 ≤ t) (hte : t ≤ e) :
    1 ≤ petersG t ∧ petersG t ≤ petersM e := by
  have ht1 : t ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ ht0 hte 2
  have he1 : e ^ 2 < 1 := by nlinarith
  have hd : 0 < 1 - t ^ 2 := by linarith
  have hde : 0 < 1 - e ^ 2 := by linarith
  have hnum1 : 1 ≤ (1 + 121 / 304 * t ^ 2) ^ (1181 / 2299 : ℝ) :=
    one_le_rpow (by nlinarith [sq_nonneg t]) (by norm_num)
  have hden1 : (1 - t ^ 2) ^ (3 / 2 : ℝ) ≤ 1 :=
    rpow_le_one hd.le (by nlinarith [sq_nonneg t]) (by norm_num)
  have hdenpos : 0 < (1 - t ^ 2) ^ (3 / 2 : ℝ) := rpow_pos_of_pos hd _
  constructor
  · unfold petersG; rw [le_div_iff₀ hdenpos]; linarith
  · unfold petersG petersM
    apply div_le_div₀ (by positivity)
      (rpow_le_rpow (by positivity) (by nlinarith) (by norm_num))
      (rpow_pos_of_pos hde _)
      (rpow_le_rpow hde.le (by linarith) (by norm_num))

/-- The bound `petersM e` tends to `1` as `e → 0⁺`. -/
theorem petersM_tendsto : Tendsto petersM (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousAt petersM 0 := by
    unfold petersM
    apply ContinuousAt.div
    · exact ((by fun_prop : Continuous fun e : ℝ => 1 + 121 / 304 * e ^ 2).continuousAt).rpow_const
        (Or.inl (by norm_num))
    · exact ((by fun_prop : Continuous fun e : ℝ => 1 - e ^ 2).continuousAt).rpow_const
        (Or.inl (by norm_num))
    · norm_num
  have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rwa [show petersM 0 = 1 by unfold petersM; norm_num] at h

-- the statement is kept stable; an unused hypothesis stays in the signature
set_option linter.unusedVariables false in
/-- `∫₀^e t^{29/19} dt = (19/48) e^{48/19}`. -/
theorem integral_t_pow (e : ℝ) (he : 0 ≤ e) :
    ∫ t in (0:ℝ)..e, t ^ (29 / 19 : ℝ) = 19 / 48 * e ^ (48 / 19 : ℝ) := by
  rw [integral_rpow (Or.inl (by norm_num)), zero_rpow (by norm_num)]
  norm_num
  ring

/-- `I(e)/((19/48) e^{48/19}) ∈ [1, M(e)]` for `0 < e < 1`. -/
theorem peters_integral_bounds {e : ℝ} (he0 : 0 < e) (he1 : e < 1) :
    19 / 48 * e ^ (48 / 19 : ℝ) ≤ ∫ t in (0:ℝ)..e, t ^ (29 / 19 : ℝ) * petersG t ∧
    ∫ t in (0:ℝ)..e, t ^ (29 / 19 : ℝ) * petersG t ≤ petersM e * (19 / 48 * e ^ (48 / 19 : ℝ)) := by
  have hcontG : ContinuousOn petersG (Icc 0 e) := by
    intro t ht
    have hd : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    apply ContinuousAt.continuousWithinAt
    unfold petersG
    apply ContinuousAt.div
    · exact ((by fun_prop : Continuous fun t : ℝ => 1 + 121 / 304 * t ^ 2).continuousAt).rpow_const
        (Or.inl (by positivity))
    · exact ((by fun_prop : Continuous fun t : ℝ => 1 - t ^ 2).continuousAt).rpow_const
        (Or.inl hd.ne')
    · exact (rpow_pos_of_pos hd _).ne'
  have hcontP : Continuous fun t : ℝ => t ^ (29 / 19 : ℝ) :=
    continuous_id.rpow_const (fun _ => Or.inr (by norm_num))
  have hint :
      IntervalIntegrable (fun t => t ^ (29 / 19 : ℝ) * petersG t) MeasureTheory.volume 0 e :=
    ((hcontP.continuousOn).mul hcontG).intervalIntegrable_of_Icc he0.le
  have hintP : IntervalIntegrable (fun t : ℝ => t ^ (29 / 19 : ℝ)) MeasureTheory.volume 0 e :=
    hcontP.intervalIntegrable _ _
  constructor
  · rw [← integral_t_pow e he0.le]
    apply integral_mono_on he0.le hintP hint
    intro t ht
    have := (petersG_bounds he1 ht.1 ht.2).1
    have hp : 0 ≤ t ^ (29 / 19 : ℝ) := rpow_nonneg ht.1 _
    nlinarith
  · rw [← integral_t_pow e he0.le, ← integral_const_mul]
    apply integral_mono_on he0.le hint (hintP.const_mul _)
    intro t ht
    have := (petersG_bounds he1 ht.1 ht.2).2
    have hp : 0 ≤ t ^ (29 / 19 : ℝ) := rpow_nonneg ht.1 _
    nlinarith

/-- The spec's inspiral time (with `β` the radiation-reaction constant). -/
def petersT (a0 e β : ℝ) : ℝ :=
  12 / 19 *
    (a0 * (1 - e ^ 2) * e ^ (-12 / 19 : ℝ) * (1 + 121 / 304 * e ^ 2) ^ (-870 / 2299 : ℝ)) ^ 4 /
    β * ∫ t in (0:ℝ)..e, t ^ (29 / 19 : ℝ) * (1 + 121 / 304 * t ^ 2) ^ (1181 / 2299 : ℝ) /
      (1 - t ^ 2) ^ (3 / 2 : ℝ)

/-- **Spec `peters-eccentric-inspiral-time`, limit "near-circular orbit".** For `a₀, β > 0`,
`T/(a₀⁴/(4β)) → 1` as `e₀ → 0⁺`. -/
theorem peters_circular {a0 β : ℝ} (ha : 0 < a0) (hβ : 0 < β) :
    Tendsto (fun e => petersT a0 e β / (a0 ^ 4 / (4 * β))) (𝓝[>] 0) (𝓝 1) := by
  -- prefactor P(e) = (1 − e²)⁴ (1 + k e²)^(−4r) → 1
  have hP : Tendsto
      (fun e : ℝ => (1 - e ^ 2) ^ 4 * (1 + 121 / 304 * e ^ 2) ^ (-(4 * 870) / 2299 : ℝ))
      (𝓝[>] 0) (𝓝 1) := by
    generalize (-(4 * 870) / 2299 : ℝ) = c
    have h1 : Tendsto (fun e : ℝ => (1 - e ^ 2) ^ 4) (𝓝 0) (𝓝 ((1 - 0 ^ 2) ^ 4)) :=
      (by fun_prop : Continuous fun e : ℝ => (1 - e ^ 2) ^ 4).tendsto 0
    have h2 : Tendsto (fun e : ℝ => 1 + 121 / 304 * e ^ 2) (𝓝 0) (𝓝 (1 + 121 / 304 * 0 ^ 2)) :=
      (by fun_prop : Continuous fun e : ℝ => 1 + 121 / 304 * e ^ 2).tendsto 0
    have h3 := h2.rpow_const (p := c) (Or.inl (by norm_num))
    have h := (h1.mul h3).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [show ((1:ℝ) - 0 ^ 2) ^ 4 * (1 + 121 / 304 * 0 ^ 2) ^ c = 1 by
      rw [show (1:ℝ) + 121 / 304 * 0 ^ 2 = 1 by norm_num, one_rpow]; norm_num] at h
    exact h
  -- the ratio I(e)/((19/48) e^{48/19}) → 1
  have hev : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e ∧ e < 1 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with e h1 h2
    exact ⟨h1, h2⟩
  have hI : Tendsto (fun e => (∫ t in (0:ℝ)..e, t ^ (29 / 19 : ℝ) * petersG t) /
      (19 / 48 * e ^ (48 / 19 : ℝ))) (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds petersM_tendsto
    · filter_upwards [hev] with e h
      have hpos : 0 < 19 / 48 * e ^ (48 / 19 : ℝ) := by
        have := rpow_pos_of_pos h.1 (48 / 19 : ℝ); positivity
      rw [le_div_iff₀ hpos, one_mul]; exact (peters_integral_bounds h.1 h.2).1
    · filter_upwards [hev] with e h
      have hpos : 0 < 19 / 48 * e ^ (48 / 19 : ℝ) := by
        have := rpow_pos_of_pos h.1 (48 / 19 : ℝ); positivity
      rw [div_le_iff₀ hpos]; exact (peters_integral_bounds h.1 h.2).2
  have := hP.mul hI
  rw [one_mul] at this
  apply this.congr'
  filter_upwards [hev] with e h
  have he0 := h.1
  have hk : 0 < 1 + 121 / 304 * e ^ 2 := by positivity
  have hE : 0 < e ^ (48 / 19 : ℝ) := rpow_pos_of_pos he0 _
  -- rewrite the prefactor's fourth power
  have h4 :
      (a0 * (1 - e ^ 2) * e ^ (-12 / 19 : ℝ) * (1 + 121 / 304 * e ^ 2) ^ (-870 / 2299 : ℝ)) ^ 4 =
      a0 ^ 4 * ((1 - e ^ 2) ^ 4 * (1 + 121 / 304 * e ^ 2) ^ (-(4 * 870) / 2299 : ℝ)) /
        e ^ (48 / 19 : ℝ) := by
    rw [mul_pow, mul_pow, mul_pow, ← rpow_natCast (e ^ (-12 / 19 : ℝ)), ← rpow_mul he0.le,
      ← rpow_natCast ((1 + 121 / 304 * e ^ 2) ^ (-870 / 2299 : ℝ)), ← rpow_mul hk.le]
    rw [show (-12 / 19 : ℝ) * ((4:ℕ):ℝ) = -(48 / 19) by norm_num, rpow_neg he0.le,
      show (-870 / 2299 : ℝ) * ((4:ℕ):ℝ) = -(4 * 870) / 2299 by norm_num]
    field_simp
  have hint : ∫ t in (0:ℝ)..e, t ^ (29 / 19 : ℝ) * (1 + 121 / 304 * t ^ 2) ^ (1181 / 2299 : ℝ) /
      (1 - t ^ 2) ^ (3 / 2 : ℝ) = ∫ t in (0:ℝ)..e, t ^ (29 / 19 : ℝ) * petersG t := by
    apply integral_congr; intro t _; simp only [petersG]; ring
  unfold petersT
  rw [h4, hint]
  generalize ∫ t in (0:ℝ)..e, t ^ (29 / 19 : ℝ) * petersG t = J
  generalize (1 - e ^ 2) ^ 4 * (1 + 121 / 304 * e ^ 2) ^ (-(4 * 870) / 2299 : ℝ) = Q
  field_simp
  ring

end Stoodfast.Fields.Astrophysics

end

#print axioms Stoodfast.Fields.Astrophysics.peters_integral_bounds
#print axioms Stoodfast.Fields.Astrophysics.peters_circular
