/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Mechanics.EllipticK

/-!
# Astrophysics spec: perihelion precession in the Schwarzschild geometry

**What this file says.** The spec `schwarzschild-perihelion-precession` gives the advance of
the periapsis per orbit as

  `Δφ = 2 ∫₀^π dχ / √(1 − 2GM(3 − e cos χ)/(c² a (1 − e²))) − 2π`.

Writing `ε = 2GM/(c² a (1 − e²))` it is `S(ε) = 2 ∫₀^π dχ/√(1 − ε (3 − e cos χ)) − 2π`.

## Main results

* `precession_circular` (exact limit, `e = 0`): `S = 2π (1/√(1 − 6GM/(c² a)) − 1)`.
* `precession_weak_field` (limit): `S(ε)/(3π ε) → 1` as `ε → 0⁺` (for `0 ≤ e ≤ 1`).
* `precession_weak_field_M`: the spec's `Δφ` divided by Einstein's `6πGM/(c² a (1 − e²))`
  tends to 1 as `M → 0⁺`.

## Assumptions

The spec's integral (the derivation from the Schwarzschild geodesic equation,
given in the spec's notes, is not formalised).

## Not proved

The second-order weak-field term; the geodesic equation.
-/

noncomputable section

namespace Stoodfast.Fields.Astrophysics

open Real Set Filter Topology intervalIntegral Stoodfast.Physics.Mechanics

/-- `S(ε) = 2 ∫₀^π dχ/√(1 − ε (3 − e cos χ)) − 2π`. -/
def precessionS (e ε : ℝ) : ℝ := 2 * (∫ χ in (0:ℝ)..π, 1 / √(1 - ε * (3 - e * cos χ))) - 2 * π

/-- **Spec `schwarzschild-perihelion-precession`, limit "circular orbit" (exact).** -/
theorem precession_circular (G M c a : ℝ) :
    precessionS 0 (2 * G * M / (c ^ 2 * a * (1 - 0 ^ 2))) =
      2 * π * (1 / √(1 - 6 * G * M / (c ^ 2 * a)) - 1) := by
  unfold precessionS
  have hf : ∀ χ : ℝ, 1 / √(1 - 2 * G * M / (c ^ 2 * a * (1 - 0 ^ 2)) * (3 - 0 * cos χ)) =
      1 / √(1 - 6 * G * M / (c ^ 2 * a)) := by
    intro χ; congr 3; ring
  simp_rw [hf]
  rw [integral_const, smul_eq_mul, sub_zero]
  ring

/-- `∫₀^π (3 − e cos χ) dχ = 3π`. -/
theorem integral_three_sub_cos (e : ℝ) : ∫ χ in (0:ℝ)..π, (3 - e * cos χ) = 3 * π := by
  rw [integral_sub, integral_const_mul, integral_cos]
  · simp; ring
  · exact intervalIntegrable_const
  · exact (continuous_const.mul continuous_cos).intervalIntegrable _ _

/-- **Weak-field limit.** For `0 ≤ e ≤ 1`, `S(ε)/(3π ε) → 1` as `ε → 0⁺`. -/
theorem precession_weak_field {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    Tendsto (fun ε => precessionS e ε / (3 * π * ε)) (𝓝[>] 0) (𝓝 1) := by
  have hπ := pi_pos
  -- for 0 < ε ≤ 1/8: 3πε ≤ S ≤ 3πε + 32πε²
  have hu : ∀ ε, 0 < ε → ε ≤ 1 / 8 → ∀ χ, 0 ≤ ε * (3 - e * cos χ) ∧ ε * (3 - e * cos χ) ≤ 1 / 2 ∧
      ε * (3 - e * cos χ) ≤ 4 * ε := by
    intro ε hε hε8 χ
    have hc1 := cos_le_one χ
    have hc2 := neg_one_le_cos χ
    have h1 : 2 ≤ 3 - e * cos χ := by nlinarith
    have h2 : 3 - e * cos χ ≤ 4 := by nlinarith
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hint : ∀ ε, ε < 1 / 4 → IntervalIntegrable (fun χ => 1 / √(1 - ε * (3 - e * cos χ)))
      MeasureTheory.volume 0 π := by
    intro ε hε
    apply Continuous.intervalIntegrable
    apply Continuous.div continuous_const (by fun_prop)
    intro χ
    apply (sqrt_pos.2 _).ne'
    have hc1 := cos_le_one χ
    have hc2 := neg_one_le_cos χ
    have h1 : 2 ≤ 3 - e * cos χ := by nlinarith
    have h2 : 3 - e * cos χ ≤ 4 := by nlinarith
    rcases le_or_gt 0 ε with h | h
    · nlinarith [mul_le_mul_of_nonneg_left h2 h]
    · nlinarith [mul_neg_of_neg_of_pos h (by linarith : (0:ℝ) < 3 - e * cos χ)]
  have hlow : ∀ ε, 0 < ε → ε ≤ 1 / 8 → 3 * π * ε ≤ precessionS e ε := by
    intro ε hε hε8
    have : ∫ χ in (0:ℝ)..π, (1 + ε * (3 - e * cos χ) / 2) ≤
        ∫ χ in (0:ℝ)..π, 1 / √(1 - ε * (3 - e * cos χ)) := by
      apply integral_mono_on hπ.le
      · exact (by fun_prop : Continuous fun χ => 1 + ε * (3 - e * cos χ) / 2).intervalIntegrable _ _
      · exact hint ε (by linarith)
      · intro χ _
        obtain ⟨h0, h1, -⟩ := hu ε hε hε8 χ
        exact (inv_sqrt_bounds h0 h1).1
    rw [integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun χ => ε * (3 - e * cos χ) / 2).intervalIntegrable _ _),
      integral_div, integral_const_mul, integral_three_sub_cos] at this
    simp only [integral_const, sub_zero, smul_eq_mul, mul_one] at this
    unfold precessionS
    linarith [this, show ε * (3 * π) = 3 * π * ε by ring]
  have hhigh : ∀ ε, 0 < ε → ε ≤ 1 / 8 → precessionS e ε ≤ 3 * π * ε + 32 * π * ε ^ 2 := by
    intro ε hε hε8
    have : ∫ χ in (0:ℝ)..π, 1 / √(1 - ε * (3 - e * cos χ)) ≤
        ∫ χ in (0:ℝ)..π, (1 + ε * (3 - e * cos χ) / 2 + 16 * ε ^ 2) := by
      apply integral_mono_on hπ.le
      · exact hint ε (by linarith)
      · exact (by fun_prop : Continuous fun χ =>
          1 + ε * (3 - e * cos χ) / 2 + 16 * ε ^ 2).intervalIntegrable _ _
      · intro χ _
        obtain ⟨h0, h1, h4⟩ := hu ε hε hε8 χ
        have := (inv_sqrt_bounds h0 h1).2
        have : (ε * (3 - e * cos χ)) ^ 2 ≤ 16 * ε ^ 2 := by nlinarith
        linarith
    rw [integral_add
      (((by fun_prop : Continuous fun χ => 1 + ε * (3 - e * cos χ) / 2)).intervalIntegrable _ _)
      intervalIntegrable_const,
      integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun χ => ε * (3 - e * cos χ) / 2).intervalIntegrable _ _),
      integral_div, integral_const_mul, integral_three_sub_cos] at this
    simp only [integral_const, sub_zero, smul_eq_mul, mul_one] at this
    unfold precessionS
    linarith [this, show ε * (3 * π) = 3 * π * ε by ring,
      show π * (16 * ε ^ 2) = 16 * π * ε ^ 2 by ring]
  have hup : Tendsto (fun ε : ℝ => 1 + 32 * ε / 3) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun ε : ℝ => 1 + 32 * ε / 3) (𝓝 0) (𝓝 (1 + 32 * 0 / 3)) :=
      (by fun_prop : Continuous fun ε : ℝ => 1 + 32 * ε / 3).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε ≤ 1 / 8 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1 / 8 by norm_num))] with ε h1 h2
    exact ⟨h1, le_of_lt h2⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · filter_upwards [hev] with ε h
    have := h.1
    rw [le_div_iff₀ (by positivity)]; linarith [hlow ε h.1 h.2]
  · filter_upwards [hev] with ε h
    have := h.1
    rw [div_le_iff₀ (by positivity)]; nlinarith [hhigh ε h.1 h.2]

/-- **Spec `schwarzschild-perihelion-precession`, limit "weak field".** The spec's `Δφ`
divided by Einstein's `6*pi*G*M/(c**2*a*(1 - ecc**2))` tends to 1 as `M → 0⁺`
(`G, c, a > 0`, `0 ≤ ecc < 1`). -/
theorem precession_weak_field_M {G c a e : ℝ} (hG : 0 < G) (hc : 0 < c) (ha : 0 < a)
    (he0 : 0 ≤ e) (he1 : e < 1) :
    Tendsto (fun M => (2 * (∫ χ in (0:ℝ)..π,
        1 / √(1 - 2 * G * M * (3 - e * cos χ) / (c ^ 2 * a * (1 - e ^ 2)))) - 2 * π) /
      (6 * π * G * M / (c ^ 2 * a * (1 - e ^ 2)))) (𝓝[>] 0) (𝓝 1) := by
  have hp : 0 < c ^ 2 * a * (1 - e ^ 2) := by
    have : e ^ 2 < 1 := by nlinarith
    have : 0 < 1 - e ^ 2 := by linarith
    positivity
  have hε : Tendsto (fun M => 2 * G * M / (c ^ 2 * a * (1 - e ^ 2))) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun M => 2 * G * M / (c ^ 2 * a * (1 - e ^ 2))) (𝓝 0)
          (𝓝 (2 * G * 0 / (c ^ 2 * a * (1 - e ^ 2)))) :=
        (by fun_prop : Continuous fun M => 2 * G * M / (c ^ 2 * a * (1 - e ^ 2))).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with M hM
      have hM' : (0:ℝ) < M := hM
      exact div_pos (mul_pos (mul_pos two_pos hG) hM') hp
  apply ((precession_weak_field he0 he1.le).comp hε).congr'
  filter_upwards with M
  simp only [Function.comp, precessionS]
  congr 1
  · congr 2
    apply integral_congr
    intro χ _
    simp only
    congr 3; ring
  · ring

end Stoodfast.Fields.Astrophysics

end

#print axioms Stoodfast.Fields.Astrophysics.precession_circular
#print axioms Stoodfast.Fields.Astrophysics.precession_weak_field
#print axioms Stoodfast.Fields.Astrophysics.precession_weak_field_M
