/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Astrophysics specs about stars and gas: the n = 1 polytrope, Saha ionisation, the
# Bonnor–Ebert mass

## Main results

Spec `lane-emden-polytrope` (solves-model + limits):
* `laneEmden1_solves`: `θ(ξ) = sin ξ/ξ` solves the Lane–Emden equation of index 1,
  `θ'' + (2/ξ) θ' + θ = 0`; `theta1_centre`: `θ → 1` at the centre.
* `laneEmden1_mass_deriv`: the enclosed mass `M(ξ) = 4π ρ_c a³ (sin ξ − ξ cos ξ)` satisfies
  mass continuity `dM/dξ = 4π a³ ξ² ρ_c θ(ξ)` and `M(0) = 0`.
* `laneEmden_spec_eq`: at `ξ = π q` it is the spec's
  `4*pi*rho_c*(K/(2*pi*G))^(3/2)*(sin(pi*q) - pi*q*cos(pi*q))`.
* `laneEmden_centre`: near the centre the ratio to `(4/3)π ρ_c (q π a)³` tends to 1.
* `laneEmden_surface`: near the surface the difference from
  `4π² ρ_c a³ (1 − π²(1 − q)²/2)` is `o((1 − q)²)`.

Spec `saha-ionization-fraction` (solves-model, unique + limits):
* `saha_unique`: `x = 2/(1 + √(1 + 4n/S))` is the unique solution in `(0, 1)` of Saha's
  balance `x² n/(1 − x) = S`.
* `saha_weak`: `x/√(S/n) → 1` as `n/S → ∞`.
* `saha_full`: `(1 − x)/(n/S) → 1` as `n/S → 0`.

Spec `bonnor-ebert-critical-mass` (identity):
* `bonnorEbert_soundspeed`: the molecular-cloud form with the isothermal sound speed
  `√(k_B T/(μ m_p))` equals the spec's expression.

## Assumptions

Hydrostatic polytrope `P = K ρ²` (so `a² = K/(2πG)`), and the Saha equation as
the model of ionisation balance (`S = g_r (2π m_e k_B T/h²)^(3/2) exp(−χ/(k_B T))`).

## Not proved

The Saha equation itself (from statistical mechanics); the numerical constant
1.182 of the Bonnor–Ebert mass (from the isothermal Lane–Emden equation).
-/

noncomputable section

namespace Stoodfast.Fields.Astrophysics

open Real Set Filter Topology

/-! ## `lane-emden-polytrope` -/

/-- The index-1 Lane–Emden solution `θ(ξ) = sin ξ/ξ` (S. Chandrasekhar, *An Introduction to the
Study of Stellar Structure* (1939), ch. IV, to check). -/
def theta1 (ξ : ℝ) : ℝ := sin ξ / ξ

/-- **Spec `lane-emden-polytrope`, solves the model.** For `ξ > 0`, with
`θ' = (ξ cos ξ − sin ξ)/ξ²` and `θ'' = −θ − (2/ξ) θ'`, the Lane–Emden equation of index 1 holds:
`θ'' + (2/ξ) θ' + θ = 0`, i.e. `(1/ξ²)(ξ² θ')' = −θ`. -/
theorem laneEmden1_solves {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt theta1 ((ξ * cos ξ - sin ξ) / ξ ^ 2) ξ ∧
    HasDerivAt (fun x => (x * cos x - sin x) / x ^ 2)
      (-theta1 ξ - 2 / ξ * ((ξ * cos ξ - sin ξ) / ξ ^ 2)) ξ := by
  have hξ' := hξ.ne'
  constructor
  · have h := (hasDerivAt_sin ξ).div (hasDerivAt_id ξ) hξ'
    refine h.congr_deriv ?_
    simp only [id]; field_simp
  · have h1 : HasDerivAt (fun x => x * cos x - sin x) (cos ξ - ξ * sin ξ - cos ξ) ξ := by
      have := ((hasDerivAt_id ξ).mul (hasDerivAt_cos ξ)).sub (hasDerivAt_sin ξ)
      refine this.congr_deriv ?_
      simp only [id]; ring
    have h := h1.div (hasDerivAt_pow 2 ξ) (pow_ne_zero 2 hξ')
    refine h.congr_deriv ?_
    unfold theta1
    field_simp
    ring

/-- `θ → 1` at the centre. -/
theorem theta1_centre : Tendsto theta1 (𝓝[≠] 0) (𝓝 1) := by
  have := Real.tendsto_sin_div_nhdsNE_zero
  exact this

/-- Enclosed mass `M(ξ) = 4π ρ_c a³ (sin ξ − ξ cos ξ)`. -/
def laneEmdenMass (ρc a ξ : ℝ) : ℝ := 4 * π * ρc * a ^ 3 * (sin ξ - ξ * cos ξ)

-- the statement is kept stable; an unused hypothesis stays in the signature
set_option linter.unusedVariables false in
/-- **Mass continuity.** `dM/dξ = 4π a³ ξ² ρ_c θ(ξ)` (that is `dM/dr = 4π r² ρ` with
`r = a ξ`, `ρ = ρ_c θ`), and `M(0) = 0`. -/
theorem laneEmden1_mass_deriv (ρc a : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (laneEmdenMass ρc a) (4 * π * a ^ 3 * ξ ^ 2 * (ρc * theta1 ξ)) ξ ∧
    laneEmdenMass ρc a 0 = 0 := by
  constructor
  · have h := ((hasDerivAt_sin ξ).sub ((hasDerivAt_id ξ).mul (hasDerivAt_cos ξ))).const_mul
      (4 * π * ρc * a ^ 3)
    refine h.congr_deriv ?_
    unfold theta1; simp only [id]; field_simp; ring
  · simp [laneEmdenMass]

/-- The spec's expression is `M` at `ξ = π q` with `a = √(K/(2πG))`. -/
theorem laneEmden_spec_eq {ρc K G q : ℝ} (hK : 0 ≤ K / (2 * π * G)) :
    4 * π * ρc * (K / (2 * π * G)) ^ (3 / 2 : ℝ) * (sin (π * q) - π * q * cos (π * q)) =
      laneEmdenMass ρc (√(K / (2 * π * G))) (π * q) := by
  unfold laneEmdenMass
  rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hK]
  norm_num

/-- `(sin x − x cos x)/(x³/3) → 1` as `x → 0`. -/
theorem sin_sub_mul_cos_div : Tendsto (fun x => (sin x - x * cos x) / (x ^ 3 / 3)) (𝓝[≠] 0)
    (𝓝 1) := by
  -- |sin x − x cos x − x³/3| ≤ |x|⁵/100 + |x|⁵ (5/96) for |x| ≤ 1
  have hb : ∀ x : ℝ, |x| ≤ 1 → |sin x - x * cos x - x ^ 3 / 3| ≤ |x| ^ 5 := by
    intro x hx
    have h1 := sin_bound hx
    have h2 := cos_bound hx
    have e : sin x - x * cos x - x ^ 3 / 3 =
        (sin x - (x - x ^ 3 / 6)) - x * (cos x - (1 - x ^ 2 / 2)) := by
      ring
    rw [e]
    calc |(sin x - (x - x ^ 3 / 6)) - x * (cos x - (1 - x ^ 2 / 2))|
        ≤ |sin x - (x - x ^ 3 / 6)| + |x| * |cos x - (1 - x ^ 2 / 2)| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ |x| ^ 5 / 100 + |x| * (|x| ^ 4 * (5 / 96)) := by gcongr
      _ ≤ |x| ^ 5 := by nlinarith [pow_nonneg (abs_nonneg x) 5]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min 1 (ε / 3), by positivity, fun x hx hd => ?_⟩
  have hx0 : x ≠ 0 := hx
  rw [Real.dist_eq, sub_zero] at hd
  have hx1 : |x| ≤ 1 := le_trans hd.le (min_le_left _ _)
  have hxe : |x| < ε / 3 := lt_of_lt_of_le hd (min_le_right _ _)
  have hax : 0 < |x| := abs_pos.2 hx0
  rw [Real.dist_eq]
  have e : (sin x - x * cos x) / (x ^ 3 / 3) - 1 = 3 * (sin x - x * cos x - x ^ 3 / 3) / x ^ 3 := by
    field_simp
  rw [e, abs_div, abs_mul, abs_pow, div_lt_iff₀ (by positivity)]
  have := hb x hx1
  calc |(3:ℝ)| * |sin x - x * cos x - x ^ 3 / 3| ≤ 3 * |x| ^ 5 := by
        rw [abs_of_pos (by norm_num : (0:ℝ) < 3)]; linarith
    _ = 3 * |x| ^ 2 * |x| ^ 3 := by ring
    _ < ε * |x| ^ 3 := by
        apply mul_lt_mul_of_pos_right _ (by positivity)
        nlinarith

/-- **Spec `lane-emden-polytrope`, limit "near the centre".** The ratio of the spec's mass to
`(4/3) π ρ_c (q π a)³` tends to 1 as `q → 0` (`a = √(K/(2πG)) > 0`, `ρ_c > 0`). -/
theorem laneEmden_centre {ρc a : ℝ} (hρ : 0 < ρc) (ha : 0 < a) :
    Tendsto (fun q => laneEmdenMass ρc a (π * q) / (4 / 3 * π * ρc * (q * π * a) ^ 3))
      (𝓝[≠] 0) (𝓝 1) := by
  have hq : Tendsto (fun q : ℝ => π * q) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun q : ℝ => π * q) (𝓝 0) (𝓝 (π * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact mul_ne_zero pi_pos.ne' hq
  apply (sin_sub_mul_cos_div.comp hq).congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq' : q ≠ 0 := hq
  have := pi_pos.ne'
  simp only [Function.comp, laneEmdenMass]
  field_simp

/-- **Spec `lane-emden-polytrope`, limit "near the surface".** With `q → 1`,
`(M(π q) − 4π² ρ_c a³ (1 − π²(1 − q)²/2))/(1 − q)² → 0`. -/
theorem laneEmden_surface (ρc a : ℝ) :
    Tendsto (fun q => (laneEmdenMass ρc a (π * q) -
      4 * π ^ 2 * ρc * a ^ 3 * (1 - π ^ 2 * (1 - q) ^ 2 / 2)) / (1 - q) ^ 2) (𝓝[≠] 1) (𝓝 0) := by
  -- with h = π (q − 1): sin(π + h) − (π + h) cos(π + h) − π(1 − h²/2) = O(h³)
  have key : ∀ h : ℝ, |h| ≤ 1 →
      |sin (π + h) - (π + h) * cos (π + h) - π * (1 - h ^ 2 / 2)| ≤ (1 + π) * |h| ^ 3 := by
    intro h hh
    rw [sin_add, cos_add, sin_pi, cos_pi]
    have h1 := sin_bound hh
    have h2 := cos_bound hh
    have e : 0 * cos h + -1 * sin h - (π + h) * (-1 * cos h - 0 * sin h) - π * (1 - h ^ 2 / 2) =
        -(sin h - (h - h ^ 3 / 6)) + h * (cos h - (1 - h ^ 2 / 2)) +
          π * (cos h - (1 - h ^ 2 / 2)) - h ^ 3 / 3 := by ring
    rw [e]
    have ha := abs_nonneg h
    have h4 : |h| ^ 4 ≤ |h| ^ 3 := pow_le_pow_of_le_one ha hh (by norm_num)
    have h5 : |h| ^ 5 ≤ |h| ^ 3 := pow_le_pow_of_le_one ha hh (by norm_num)
    calc |-(sin h - (h - h ^ 3 / 6)) + h * (cos h - (1 - h ^ 2 / 2)) +
          π * (cos h - (1 - h ^ 2 / 2)) - h ^ 3 / 3|
        ≤ |sin h - (h - h ^ 3 / 6)| + |h| * |cos h - (1 - h ^ 2 / 2)| +
          π * |cos h - (1 - h ^ 2 / 2)| + |h| ^ 3 / 3 := by
          have := abs_sub (-(sin h - (h - h ^ 3 / 6)) + h * (cos h - (1 - h ^ 2 / 2)) +
            π * (cos h - (1 - h ^ 2 / 2))) (h ^ 3 / 3)
          have h6 := abs_add_le (-(sin h - (h - h ^ 3 / 6)) + h * (cos h - (1 - h ^ 2 / 2)))
            (π * (cos h - (1 - h ^ 2 / 2)))
          have h7 := abs_add_le (-(sin h - (h - h ^ 3 / 6))) (h * (cos h - (1 - h ^ 2 / 2)))
          rw [abs_neg] at h7
          rw [abs_mul, abs_of_pos pi_pos] at h6
          rw [abs_mul] at h7
          rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 3)] at this
          linarith
      _ ≤ |h| ^ 5 / 100 + |h| * (|h| ^ 4 * (5 / 96)) + π * (|h| ^ 4 * (5 / 96)) + |h| ^ 3 / 3 := by
          gcongr
      _ ≤ (1 + π) * |h| ^ 3 := by
          have := pi_pos
          nlinarith [mul_le_mul_of_nonneg_left h4 this.le, pow_nonneg ha 5, pow_nonneg ha 4,
            mul_le_mul_of_nonneg_left h4 ha]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hπ := pi_pos
  have hC : 0 < 4 * π * |ρc * a ^ 3| * (1 + π) * π ^ 3 + 1 := by positivity
  refine ⟨min (1 / π) (ε / (4 * π * |ρc * a ^ 3| * (1 + π) * π ^ 3 + 1)), by positivity,
    fun q hq hd => ?_⟩
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.2 hq
  rw [Real.dist_eq] at hd
  have hd1 : |q - 1| < 1 / π := lt_of_lt_of_le hd (min_le_left _ _)
  have hd2 : |q - 1| < ε / (4 * π * |ρc * a ^ 3| * (1 + π) * π ^ 3 + 1) :=
    lt_of_lt_of_le hd (min_le_right _ _)
  set h := π * (q - 1) with hhdef
  have hh1 : |h| ≤ 1 := by
    rw [hhdef, abs_mul, abs_of_pos hπ]
    have := mul_lt_mul_of_pos_left hd1 hπ
    rw [mul_one_div_cancel hπ.ne'] at this; linarith
  have hk := key h hh1
  have hpq : π * q = π + h := by rw [hhdef]; ring
  rw [Real.dist_eq, sub_zero]
  have e : (laneEmdenMass ρc a (π * q) - 4 * π ^ 2 * ρc * a ^ 3 * (1 - π ^ 2 * (1 - q) ^ 2 / 2)) /
      (1 - q) ^ 2 = 4 * π * (ρc * a ^ 3) * (sin (π + h) - (π + h) * cos (π + h) -
        π * (1 - h ^ 2 / 2)) / (q - 1) ^ 2 := by
    unfold laneEmdenMass
    rw [hpq, hhdef]
    have : (1 - q) ^ 2 = (q - 1) ^ 2 := by ring
    rw [this]
    field_simp
  rw [e, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 4 * π),
    abs_pow, div_lt_iff₀ (by positivity)]
  have hh3 : |h| ^ 3 = π ^ 3 * |q - 1| ^ 3 := by
    rw [hhdef, abs_mul, abs_of_pos hπ, mul_pow]
  calc 4 * π * |ρc * a ^ 3| * |sin (π + h) - (π + h) * cos (π + h) - π * (1 - h ^ 2 / 2)|
      ≤ 4 * π * |ρc * a ^ 3| * ((1 + π) * (π ^ 3 * |q - 1| ^ 3)) := by
        rw [← hh3]; gcongr
    _ = (4 * π * |ρc * a ^ 3| * (1 + π) * π ^ 3) * |q - 1| * |q - 1| ^ 2 := by ring
    _ < ε * |q - 1| ^ 2 := by
        apply mul_lt_mul_of_pos_right _ (by positivity)
        have h0 : 0 < |q - 1| := abs_pos.2 hq1
        calc (4 * π * |ρc * a ^ 3| * (1 + π) * π ^ 3) * |q - 1|
            ≤ (4 * π * |ρc * a ^ 3| * (1 + π) * π ^ 3 + 1) * |q - 1| := by nlinarith
          _ < ε := by rwa [lt_div_iff₀' hC] at hd2

/-! ## `saha-ionization-fraction` -/

/-- The spec's ionisation fraction in terms of `r = n/S`, where
`S = g_r (2π m_e k_B T/h²)^(3/2) exp(−χ/(k_B T))` (M. N. Saha, Phil. Mag. 40, 472 (1920)). -/
def sahaX (r : ℝ) : ℝ := 2 / (1 + √(1 + 4 * r))

/-- **Spec `saha-ionization-fraction`, solves the model uniquely.** For `n, S > 0`, the spec's
`x = 2/(1 + √(1 + 4n/S))` lies in `(0, 1)` and solves Saha's balance `x² n/(1 − x) = S`
(electrons and ions both `x n`, neutrals `(1 − x) n`), and it is the only solution there. -/
theorem saha_unique {n S : ℝ} (hn : 0 < n) (hS : 0 < S) :
    (0 < sahaX (n / S) ∧ sahaX (n / S) < 1 ∧
      sahaX (n / S) ^ 2 * n / (1 - sahaX (n / S)) = S) ∧
    ∀ x, 0 < x → x < 1 → x ^ 2 * n / (1 - x) = S → x = sahaX (n / S) := by
  set r := n / S with hr
  have hr0 : 0 < r := div_pos hn hS
  have hq : 1 < √(1 + 4 * r) := by
    rw [lt_sqrt (by norm_num)]; linarith
  have hs2 : √(1 + 4 * r) ^ 2 = 1 + 4 * r := sq_sqrt (by linarith)
  have hx0 : 0 < sahaX r := by unfold sahaX; positivity
  have hx1 : sahaX r < 1 := by unfold sahaX; rw [div_lt_one (by positivity)]; linarith
  -- x solves r x² + x − 1 = 0
  have hquad : r * sahaX r ^ 2 + sahaX r - 1 = 0 := by
    unfold sahaX
    have : (1 + √(1 + 4 * r)) ≠ 0 := by positivity
    have hs2' : √(1 + r * 4) ^ 2 = 1 + r * 4 := by rw [mul_comm]; exact hs2
    field_simp
    linear_combination -hs2'
  have hiff : ∀ x, x < 1 → (x ^ 2 * n / (1 - x) = S ↔ r * x ^ 2 + x - 1 = 0) := by
    intro x hx
    have h1 : 1 - x ≠ 0 := by linarith
    rw [hr, div_eq_iff h1]
    constructor
    · intro h; field_simp; linear_combination h
    · intro h; field_simp at h; linear_combination h
  refine ⟨⟨hx0, hx1, (hiff _ hx1).2 hquad⟩, fun x h0 h1 hx => ?_⟩
  have hq2 := (hiff x h1).1 hx
  -- both are positive roots of r y² + y − 1: (x − X)(r (x + X) + 1) = 0
  have : (x - sahaX r) * (r * (x + sahaX r) + 1) = 0 := by linear_combination hq2 - hquad
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · nlinarith

/-- **Limit "weak ionisation (cool, dense)".** `x/√(S/n) = x √r → 1` as `r = n/S → ∞`. -/
theorem saha_weak : Tendsto (fun r => sahaX r / √(1 / r)) atTop (𝓝 1) := by
  -- x/√(1/r) = 2/(√(1/r) + √(1/r + 4))
  have hu : Tendsto (fun r : ℝ => 1 / r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h : Tendsto (fun r : ℝ => 2 / (√(1 / r) + √(1 / r + 4))) atTop
      (𝓝 (2 / (√0 + √(0 + 4)))) := by
    apply Tendsto.div tendsto_const_nhds _ (by norm_num)
    exact ((continuous_sqrt.tendsto 0).comp hu).add
      ((continuous_sqrt.tendsto (0 + 4)).comp (hu.add_const 4))
  rw [show (2:ℝ) / (√0 + √(0 + 4)) = 1 by
    rw [zero_add, show (4:ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]; norm_num] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with r hr
  unfold sahaX
  rw [div_div]
  congr 1
  rw [add_mul, one_mul, ← sqrt_mul (by positivity)]
  congr 2
  field_simp

/-- **Limit "near-full ionisation (hot, dilute)".** `(1 − x)/r → 1` as `r = n/S → 0⁺`. -/
theorem saha_full : Tendsto (fun r => (1 - sahaX r) / r) (𝓝[>] 0) (𝓝 1) := by
  -- (1 − x)/r = 4/(1 + √(1 + 4r))²
  have h : Tendsto (fun r : ℝ => 4 / (1 + √(1 + 4 * r)) ^ 2) (𝓝 0)
      (𝓝 (4 / (1 + √(1 + 4 * 0)) ^ 2)) := by
    apply ContinuousAt.tendsto
    refine ContinuousAt.div (f := fun _ => (4:ℝ)) (g := fun r => (1 + √(1 + 4 * r)) ^ 2)
      continuousAt_const ?_ (by positivity)
    exact (continuousAt_const.add (continuousAt_const.add
      (continuousAt_const.mul continuousAt_id)).sqrt).pow 2
  rw [show (4:ℝ) / (1 + √(1 + 4 * 0)) ^ 2 = 1 by simp; norm_num] at h
  apply (h.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : (0:ℝ) < r := hr
  unfold sahaX
  have hs2 : √(1 + 4 * r) ^ 2 = 1 + 4 * r := sq_sqrt (by linarith)
  have : 0 < 1 + √(1 + 4 * r) := by positivity
  field_simp
  nlinarith [hs2]

/-! ## `bonnor-ebert-critical-mass` -/

/-- **Spec `bonnor-ebert-critical-mass`, identity.** Written with the isothermal sound speed
`c_s = √(k_B T/(μ m_p))`, the spec's `1.182*(k_B*T/(mu*m_p))**2/(G**(3/2)*sqrt(P0))` is
`1.182 c_s⁴/(G^(3/2) √P₀)` (W. B. Bonnor, MNRAS 116, 351 (1956); R. Ebert, Z. Astrophys. 37,
217 (1955)); at `μ = 2.33` this is the spec's molecular-cloud form. -/
theorem bonnorEbert_soundspeed {kB T μ mp G P0 : ℝ} (h : 0 ≤ kB * T / (μ * mp)) :
    1.182 * (kB * T / (μ * mp)) ^ 2 / (G ^ (3 / 2 : ℝ) * √P0) =
      1.182 * (√(kB * T / (μ * mp))) ^ 4 / (G ^ (3 / 2 : ℝ) * √P0) := by
  rw [show (4:ℕ) = 2 * 2 by norm_num, pow_mul, sq_sqrt h]

end Stoodfast.Fields.Astrophysics

end

#print axioms Stoodfast.Fields.Astrophysics.laneEmden1_solves
#print axioms Stoodfast.Fields.Astrophysics.laneEmden1_mass_deriv
#print axioms Stoodfast.Fields.Astrophysics.laneEmden_spec_eq
#print axioms Stoodfast.Fields.Astrophysics.laneEmden_centre
#print axioms Stoodfast.Fields.Astrophysics.laneEmden_surface
#print axioms Stoodfast.Fields.Astrophysics.saha_unique
#print axioms Stoodfast.Fields.Astrophysics.saha_weak
#print axioms Stoodfast.Fields.Astrophysics.saha_full
#print axioms Stoodfast.Fields.Astrophysics.bonnorEbert_soundspeed
