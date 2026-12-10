/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Mechanics specs: steady precession of a heavy top, and the effective mass of a spring

## Main results

Spec `heavy-top-steady-precession` (solves-model + limits):
* `heavy_top_solves`: the spec's
  `Ω = 2*m*g_n*l/(I3*omega3 + sqrt(I3**2*omega3**2 - 4*I1*m*g_n*l*cos(theta)))` is a root of
  the steady-precession condition `I₁ Ω² cos θ − I₃ ω₃ Ω + m g l = 0`; it is the root that
  stays finite as `cos θ → 0`.
* `heavy_top_horizontal`: at `θ = π/2` it is exactly `m g l/(I₃ ω₃)`.
* `heavy_top_fast`: its ratio to the gyroscope value `m g l/(I₃ ω₃)` tends to 1 as
  `ω₃ → ∞`.

Spec `spring-effective-mass` (limits + well-posedness):
* `spring_root_existsUnique`: for every mass ratio `ρ = m_s/M > 0` the frequency equation
  `x sin x = ρ cos x` has exactly one root in `(0, π/2)`.
* `spring_light`: with `ω = x √(k/m_s)`, `ω/√(k/(M + m_s/3)) → 1` as `m_s → 0`
  (Rayleigh's one-third rule).
* `spring_massless_end`: `ω/((π/2)√(k/m_s)) → 1` as `M → 0` (quarter-wave rod).

## Assumptions

The steady-precession condition of the Lagrange top (from the `θ` equation of
motion with `θ̇ = θ̈ = 0`); the frequency equation of a uniform spring with an end mass
(from the one-dimensional wave equation).

## Not proved

Those two model equations from the underlying dynamics.
-/

noncomputable section

namespace Stoodfast.Fields.Mechanics

open Real Set Filter Topology

/-! ## `heavy-top-steady-precession` -/

/-- The spec's slow precession rate. -/
def topPrecession (m g l I1 I3 ω3 θ : ℝ) : ℝ :=
  2 * m * g * l / (I3 * ω3 + √(I3 ^ 2 * ω3 ^ 2 - 4 * I1 * m * g * l * cos θ))

/-- **Spec `heavy-top-steady-precession`, solves the model.** If the discriminant
`I₃²ω₃² − 4 I₁ m g l cos θ` is non-negative and `I₃ ω₃ > 0`, the spec's `Ω` satisfies the
steady-precession condition `I₁ Ω² cos θ − I₃ ω₃ Ω + m g l = 0` (H. Goldstein, C. Poole and
J. Safko, *Classical Mechanics*, 3rd ed., §5.7, eq. (5.75), to check). -/
theorem heavy_top_solves {m g l I1 I3 ω3 θ : ℝ} (hX : 0 < I3 * ω3)
    (hD : 0 ≤ I3 ^ 2 * ω3 ^ 2 - 4 * I1 * m * g * l * cos θ) :
    I1 * topPrecession m g l I1 I3 ω3 θ ^ 2 * cos θ - I3 * ω3 * topPrecession m g l I1 I3 ω3 θ +
      m * g * l = 0 := by
  have hs := sq_sqrt hD
  have hpos : 0 < I3 * ω3 + √(I3 ^ 2 * ω3 ^ 2 - 4 * I1 * m * g * l * cos θ) := by positivity
  unfold topPrecession
  generalize √(I3 ^ 2 * ω3 ^ 2 - 4 * I1 * m * g * l * cos θ) = S at hs hpos ⊢
  field_simp
  linear_combination (m * g * l) * hs

/-- At `θ = π/2` the condition is linear and the spec gives exactly `m g l/(I₃ ω₃)`. -/
theorem heavy_top_horizontal {m g l I1 I3 ω3 : ℝ} (hX : 0 < I3 * ω3) :
    topPrecession m g l I1 I3 ω3 (π / 2) = m * g * l / (I3 * ω3) := by
  unfold topPrecession
  rw [cos_pi_div_two, mul_zero, sub_zero, show I3 ^ 2 * ω3 ^ 2 = (I3 * ω3) ^ 2 by ring,
    sqrt_sq hX.le]
  field_simp; ring

/-- **Spec `heavy-top-steady-precession`, limit "fast top".** For `I₃ > 0`,
`Ω/(m g l/(I₃ ω₃)) → 1` as `ω₃ → ∞` (`m g l > 0`). -/
theorem heavy_top_fast {m g l I1 I3 θ : ℝ} (hI3 : 0 < I3) (hmgl : 0 < m * g * l) :
    Tendsto (fun ω3 => topPrecession m g l I1 I3 ω3 θ / (m * g * l / (I3 * ω3))) atTop (𝓝 1) := by
  set q := 4 * I1 * m * g * l * cos θ / I3 ^ 2 with hq
  -- ratio = 2/(1 + √(1 − q/ω3²))
  have hu : Tendsto (fun ω3 : ℝ => q / ω3 ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have h : Tendsto (fun ω3 : ℝ => 2 / (1 + √(1 - q / ω3 ^ 2))) atTop (𝓝 (2 / (1 + √(1 - 0)))) := by
    apply Tendsto.div tendsto_const_nhds _ (by norm_num)
    exact tendsto_const_nhds.add ((continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub hu))
  rw [show (2:ℝ) / (1 + √(1 - 0)) = 1 by norm_num] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0, (hu.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))]
    with ω3 hω hsmall
  have hX : 0 < I3 * ω3 := mul_pos hI3 hω
  have e : I3 ^ 2 * ω3 ^ 2 - 4 * I1 * m * g * l * cos θ = (I3 * ω3) ^ 2 * (1 - q / ω3 ^ 2) := by
    rw [hq]; field_simp
  have h1 : 0 ≤ 1 - q / ω3 ^ 2 := by linarith
  unfold topPrecession
  rw [e, sqrt_mul (sq_nonneg _), sqrt_sq hX.le]
  have : 0 < 1 + √(1 - q / ω3 ^ 2) := by positivity
  have hm : m ≠ 0 := by rintro rfl; simp at hmgl
  have hg : g ≠ 0 := by rintro rfl; simp at hmgl
  have hl : l ≠ 0 := by rintro rfl; simp at hmgl
  field_simp

/-! ## `spring-effective-mass` -/

/-- Frequency function `x sin x − ρ cos x` (Rayleigh, *The Theory of Sound*, vol. 1, §156,
to check; the exact equation from the wave equation of the spring). -/
def springFn (ρ x : ℝ) : ℝ := x * sin x - ρ * cos x

/-- For `ρ > 0`, the frequency function `x sin x − ρ cos x` is strictly increasing on
`[0, π/2]`. -/
theorem springFn_strictMonoOn {ρ : ℝ} (hρ : 0 < ρ) : StrictMonoOn (springFn ρ) (Icc 0 (π / 2)) := by
  intro x hx y hy hxy
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  unfold springFn
  have hs : sin x ≤ sin y := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hy1 hxy.le
  have hsx : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [pi_pos])
  have hc : cos y < cos x := cos_lt_cos_of_nonneg_of_le_pi hx0 (by linarith [pi_pos]) hxy
  have : x * sin x ≤ y * sin y := mul_le_mul hxy.le hs hsx hy0
  nlinarith

/-- **Spec `spring-effective-mass`, well-posedness.** For `ρ > 0` the equation
`x*sin(x) - ρ*cos(x) = 0` has exactly one root in `(0, π/2)`. -/
theorem spring_root_existsUnique {ρ : ℝ} (hρ : 0 < ρ) :
    ∃! x, x ∈ Ioo 0 (π / 2) ∧ springFn ρ x = 0 := by
  have hcont : ContinuousOn (springFn ρ) (Icc 0 (π / 2)) := by
    unfold springFn; fun_prop
  have h0 : springFn ρ 0 = -ρ := by simp [springFn]
  have h1 : springFn ρ (π / 2) = π / 2 := by simp [springFn]
  obtain ⟨x, hx, hxv⟩ := intermediate_value_Icc (by linarith [pi_pos]) hcont
    (show (0:ℝ) ∈ Icc (springFn ρ 0) (springFn ρ (π / 2)) by
      rw [h0, h1]; constructor <;> linarith [pi_pos])
  have hxI : x ∈ Ioo 0 (π / 2) := by
    refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
    · rintro rfl; rw [h0] at hxv; linarith
    · rintro rfl; rw [h1] at hxv; linarith [pi_pos]
  refine ⟨x, ⟨hxI, hxv⟩, fun y ⟨hy, hyv⟩ => ?_⟩
  exact (springFn_strictMonoOn hρ).injOn (Ioo_subset_Icc_self hy) hx (hyv.trans hxv.symm)

/-- The root `root(x*sin(x) - (m_s/M)*cos(x), x, …)` as a function of `ρ = m_s/M`. -/
def springRoot (ρ : ℝ) : ℝ :=
  if h : 0 < ρ then Classical.choose (spring_root_existsUnique h).exists else 0

/-- For `ρ > 0`, the root lies in `(0, π/2)` and solves `x sin x − ρ cos x = 0`. -/
theorem springRoot_spec {ρ : ℝ} (hρ : 0 < ρ) :
    springRoot ρ ∈ Ioo 0 (π / 2) ∧ springFn ρ (springRoot ρ) = 0 := by
  unfold springRoot; rw [dite_eq_left hρ]
  exact Classical.choose_spec (spring_root_existsUnique hρ).exists

/-- `1 ≤ ρ/x² ≤ 1/cos x` at the root. -/
theorem springRoot_bounds {ρ : ℝ} (hρ : 0 < ρ) :
    springRoot ρ ^ 2 ≤ ρ ∧ ρ * cos (springRoot ρ) ≤ springRoot ρ ^ 2 := by
  obtain ⟨⟨h0, h1⟩, hv⟩ := springRoot_spec hρ
  set x := springRoot ρ
  unfold springFn at hv
  have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have htan : x < tan x := lt_tan h0 h1
  rw [tan_eq_sin_div_cos, lt_div_iff₀ hc] at htan
  have hsin : sin x ≤ x := sin_le h0.le
  have hsx : 0 < sin x := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  constructor
  · -- x² cos x < x sin x = ρ cos x
    nlinarith [mul_lt_mul_of_pos_left htan h0]
  · -- ρ cos x = x sin x ≤ x², times cos x ≤ 1
    have : ρ * cos x = x * sin x := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hsin h0.le]

/-- `x(ρ)²/ρ → 1` as `ρ → 0⁺`. -/
theorem springRoot_small : Tendsto (fun ρ => springRoot ρ ^ 2 / ρ) (𝓝[>] 0) (𝓝 1) := by
  have hx0 : Tendsto springRoot (𝓝[>] 0) (𝓝 0) := by
    have hsq : Tendsto (fun ρ : ℝ => √ρ) (𝓝[>] 0) (𝓝 0) := by
      have := (continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ; exact (springRoot_spec hρ).1.1.le
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      have := (springRoot_bounds hρ).1
      rw [← sqrt_sq (springRoot_spec hρ).1.1.le]
      exact sqrt_le_sqrt this
  have hcos : Tendsto (fun ρ => cos (springRoot ρ)) (𝓝[>] 0) (𝓝 1) := by
    have := (continuous_cos.tendsto 0).comp hx0
    rw [cos_zero] at this
    exact this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hcos tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have hρ' : (0:ℝ) < ρ := hρ
    rw [le_div_iff₀ hρ']; linarith [(springRoot_bounds hρ').2]
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have hρ' : (0:ℝ) < ρ := hρ
    rw [div_le_one hρ']; exact (springRoot_bounds hρ').1

/-- **Spec `spring-effective-mass`, limit "light spring" (Rayleigh's one-third rule).**
For `k, M > 0`, with `ω = x(m_s/M) √(k/m_s)`, `ω/√(k/(M + m_s/3)) → 1` as `m_s → 0⁺`. -/
theorem spring_light {k M : ℝ} (hk : 0 < k) (hM : 0 < M) :
    Tendsto (fun ms => springRoot (ms / M) * √(k / ms) / √(k / (M + ms / 3))) (𝓝[>] 0)
      (𝓝 1) := by
  have hρ : Tendsto (fun ms : ℝ => ms / M) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((continuous_id.div_const M).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with ms h; exact div_pos h hM
  have h1 := springRoot_small.comp hρ
  have h2 : Tendsto (fun ms : ℝ => 1 + ms / M / 3) (𝓝[>] 0) (𝓝 1) := by
    have := (((continuous_id.div_const M).div_const 3).tendsto 0).const_add 1 |>.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have h := ((h1.mul h2).sqrt)
  rw [one_mul, sqrt_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ms hms
  have hms' : (0:ℝ) < ms := hms
  have hx := (springRoot_spec (div_pos hms' hM)).1.1
  simp only [Function.comp]
  set x := springRoot (ms / M)
  have e1 : x = √(x ^ 2) := (sqrt_sq hx.le).symm
  calc √(x ^ 2 / (ms / M) * (1 + ms / M / 3)) = √(x ^ 2 * (k / ms) / (k / (M + ms / 3))) := by
        congr 1; field_simp
    _ = √(x ^ 2) * √(k / ms) / √(k / (M + ms / 3)) := by
        rw [sqrt_div' _ (by positivity), sqrt_mul (sq_nonneg _)]
    _ = x * √(k / ms) / √(k / (M + ms / 3)) := by rw [← e1]

/-- **Spec `spring-effective-mass`, limit "massless end load" (quarter-wave rod).** For fixed
`m_s > 0`, `x(m_s/M) → π/2` as `M → 0⁺`, so `ω/((π/2)√(k/m_s)) → 1`. -/
theorem spring_massless_end {k ms : ℝ} (hk : 0 < k) (hms : 0 < ms) :
    Tendsto (fun M => springRoot (ms / M) * √(k / ms) / (π / 2 * √(k / ms))) (𝓝[>] 0)
      (𝓝 1) := by
  have hρ : Tendsto (fun M : ℝ => ms / M) (𝓝[>] 0) atTop := by
    have := tendsto_inv_nhdsGT_zero.const_mul_atTop hms
    simpa [div_eq_mul_inv] using this
  -- cos x ≤ (π/2)/ρ → 0, and x = arccos (cos x)
  have hcos : Tendsto (fun ρ => cos (springRoot ρ)) atTop (𝓝 0) := by
    have hb : Tendsto (fun ρ : ℝ => π / 2 / ρ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    · filter_upwards [eventually_gt_atTop 0] with ρ hρ
      obtain ⟨⟨h0, h1⟩, -⟩ := springRoot_spec hρ
      exact (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩).le
    · filter_upwards [eventually_gt_atTop 0] with ρ hρ
      obtain ⟨⟨h0, h1⟩, hv⟩ := springRoot_spec hρ
      unfold springFn at hv
      rw [le_div_iff₀ hρ]
      have hs := sin_le_one (springRoot ρ)
      nlinarith
  have hx : Tendsto springRoot atTop (𝓝 (π / 2)) := by
    have := (continuous_arccos.tendsto 0).comp hcos
    rw [arccos_zero] at this
    apply this.congr'
    filter_upwards [eventually_gt_atTop 0] with ρ hρ
    obtain ⟨⟨h0, h1⟩, -⟩ := springRoot_spec hρ
    exact arccos_cos h0.le (by linarith [pi_pos])
  have h := (hx.comp hρ).div_const (π / 2)
  rw [div_self (by positivity)] at h
  apply h.congr'
  filter_upwards with M
  have : 0 < √(k / ms) := sqrt_pos.2 (div_pos hk hms)
  simp only [Function.comp]
  field_simp

end Stoodfast.Fields.Mechanics

end

#print axioms Stoodfast.Fields.Mechanics.heavy_top_solves
#print axioms Stoodfast.Fields.Mechanics.heavy_top_horizontal
#print axioms Stoodfast.Fields.Mechanics.heavy_top_fast
#print axioms Stoodfast.Fields.Mechanics.spring_root_existsUnique
#print axioms Stoodfast.Fields.Mechanics.spring_light
#print axioms Stoodfast.Fields.Mechanics.spring_massless_end
