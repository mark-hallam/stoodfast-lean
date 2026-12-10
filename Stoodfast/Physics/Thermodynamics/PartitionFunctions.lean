/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Thermodynamics.SlopeLimits
import Stoodfast.Units.Dimension

/-!
# Physics layer · thermodynamics · single-molecule partition functions and the
# Sackur–Tetrode entropy

* **Rigid rotor.** Levels `E_J = J(J+1) k_B Θ_r` with degeneracy `2J+1`, so
  `q_rot = Σ_{J≥0} (2J+1) e^{−J(J+1)Θ_r/T}` (D. A. McQuarrie, *Statistical Mechanics*,
  Harper & Row 1976, Eq. 6-13 — to check).
* **Particle in a box (one dimension).** Levels `n² k_B Θ`, `n ≥ 1`, so
  `q = Σ_{n≥1} e^{−n²Θ/T}` (McQuarrie, ch. 5 — to check).
* **Sackur–Tetrode** molar entropy of a monatomic perfect gas,
  `S = R (5/2 + ln((k_B T/p) (2π m k_B T/h²)^{3/2}))` with `m = M/N_A`
  (McQuarrie Eq. 5-20 — to check).

## Main definitions

* `rotorPartition`: `q_rot = Σ_{J≥0} (2J+1) e^{−J(J+1)Θ_r/T}`.
* `boxPartition`: `q = Σ_{n≥1} e^{−n²Θ/T}`.
* `sackurTetrode`: the spec's Sackur–Tetrode molar entropy.

## Main results

* `rotorPartition_summable`: the rotor series converges for `Θ_r/T > 0`.
* `boxPartition_summable`: the box series converges for `Θ/T > 0`.
* `tendsto_rotor_low_T`: `(q_rot − 1)/(3 e^{−2Θ_r/T}) → 1` as `T → 0⁺` (ground state plus
  first excited level), by dominated convergence of the series.
* `tendsto_box_low_T`: `q/e^{−Θ/T} → 1` as `T → 0⁺` (ground level only), by dominated
  convergence of the series.
* `rotor_bounds`: the telescoping bound `1 ≤ a(q + S)` and `2 a W ≤ 1`, with
  `S = Σ e^{−aJ(J+1)}` and `W = Σ J e^{−aJ(J+1)}`.
* `tendsto_a_mul_tsum_rotE`: `a S → 0` as `a → 0⁺`.
* `tendsto_rotor_high_T`: `q_rot/(T/Θ_r) → 1` as `T → ∞` (classical rotor).
* `sackurTetrode_boltzmann_form`: the spec's two forms (with the thermal de Broglie
  wavelength `Λ = h/√(2π m k_B T)`) are equal.
* `dim_sackur_tetrode`: the argument of the logarithm is a pure number.

## Assumptions

The level schemes above (definitions).

## Not proved

The rotor's Mulholland expansion beyond leading order, the box's
high-temperature (Poisson-summation) form; the derivation of the
Sackur–Tetrode formula from the canonical ensemble.
-/

noncomputable section

namespace Stoodfast.Physics.Thermo

open Real Set Filter Topology

/-- Rigid-rotor partition function `Σ_{J≥0} (2J+1) e^{−J(J+1)Θ_r/T}` (spec form). -/
def rotorPartition (Θr T : ℝ) : ℝ :=
  ∑' J : ℕ, (2 * (J : ℝ) + 1) * exp (-(J : ℝ) * ((J : ℝ) + 1) * Θr / T)

/-- Particle-in-a-box partition function `Σ_{n≥1} e^{−n²Θ/T}` (spec form, `n = m + 1`). -/
def boxPartition (Θ T : ℝ) : ℝ := ∑' m : ℕ, exp (-((m : ℝ) + 1) ^ 2 * Θ / T)

/-- `Σ_J (2J+1) e^{−aJ}` converges for `a > 0`. -/
theorem summable_two_mul_add_one_exp {a : ℝ} (ha : 0 < a) :
    Summable fun J : ℕ => (2 * (J : ℝ) + 1) * exp (-a * J) := by
  have h1 := (summable_pow_mul_exp_neg_nat_mul 1 ha).mul_left 2
  have h0 := summable_pow_mul_exp_neg_nat_mul 0 ha
  refine (h1.add h0).congr fun J => ?_
  simp only [pow_one, pow_zero, one_mul]
  ring

/-- The rigid-rotor series converges for `Θ_r/T > 0`. -/
theorem rotorPartition_summable {Θr T : ℝ} (h : 0 < Θr / T) :
    Summable fun J : ℕ => (2 * (J : ℝ) + 1) * exp (-(J : ℝ) * ((J : ℝ) + 1) * Θr / T) := by
  refine (summable_two_mul_add_one_exp h).of_nonneg_of_le (fun J => by positivity) fun J => ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  have hJ : (0:ℝ) ≤ J := Nat.cast_nonneg J
  have : -(J : ℝ) * ((J : ℝ) + 1) * Θr / T = -(Θr / T) * J * (J + 1) := by ring
  rw [this]
  nlinarith [mul_nonneg h.le hJ, mul_nonneg (mul_nonneg h.le hJ) hJ]

/-- The particle-in-a-box series converges for `Θ/T > 0`. -/
theorem boxPartition_summable {Θ T : ℝ} (h : 0 < Θ / T) :
    Summable fun m : ℕ => exp (-((m : ℝ) + 1) ^ 2 * Θ / T) := by
  refine (summable_pow_mul_exp_neg_nat_mul 0 h).of_nonneg_of_le (fun _ => by positivity)
    fun m => ?_
  rw [pow_zero, one_mul]
  apply exp_le_exp.mpr
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have : -((m : ℝ) + 1) ^ 2 * Θ / T = -(Θ / T) * ((m + 1) ^ 2) := by ring
  rw [this]
  nlinarith [mul_nonneg h.le hm, mul_nonneg (mul_nonneg h.le hm) hm]

/-- `Θ/T → ∞` as `T → 0⁺`. -/
theorem tendsto_div_nhdsGT_zero {Θ : ℝ} (hΘ : 0 < Θ) :
    Tendsto (fun T => Θ / T) (𝓝[>] 0) atTop := by
  simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hΘ

/-- A dominated-convergence lemma for `Σ c_n e^{−p_n a}` as `a → ∞`, with `p₀ = 0` and
`p_n ≥ n` for `n ≥ 1`: the sum tends to `c₀`. -/
theorem tendsto_tsum_exp_atTop {c : ℕ → ℝ} {p : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n)
    (hp0 : p 0 = 0) (hp : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ p n)
    (hsum : Summable fun n : ℕ => c n * exp (-1 * n)) :
    Tendsto (fun a => ∑' n, c n * exp (-p n * a)) atTop (𝓝 (c 0)) := by
  have hg : ∑' n : ℕ, (if n = 0 then c 0 else 0) = c 0 := by simp
  rw [← hg]
  refine tendsto_tsum_of_dominated_convergence (bound := fun n => c n * exp (-1 * n)) hsum
    (fun n => ?_) ?_
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hp0]
    · simp only [hn.ne', ↓reduceIte]
      have hpn : 0 < p n := lt_of_lt_of_le (by exact_mod_cast hn) (hp n hn)
      have h1 : Tendsto (fun a : ℝ => p n * a) atTop atTop := tendsto_id.const_mul_atTop hpn
      have h2 := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)).const_mul (c n)
      rw [mul_zero] at h2
      refine h2.congr fun a => ?_
      simp only [Function.comp, neg_mul]
  · filter_upwards [eventually_ge_atTop 1] with a ha n
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := hc n; positivity)]
    apply mul_le_mul_of_nonneg_left _ (hc n)
    apply exp_le_exp.mpr
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hp0]
    · have := hp n hn
      have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith

/-- **Rigid rotor at low temperature:** `(q_rot − 1)/(3 e^{−2Θ_r/T}) → 1` as `T → 0⁺`. -/
theorem tendsto_rotor_low_T {Θr : ℝ} (hΘ : 0 < Θr) :
    Tendsto (fun T => (rotorPartition Θr T - 1) / (3 * exp (-2 * Θr / T))) (𝓝[>] 0)
      (𝓝 1) := by
  -- in the variable a = Θ_r/T
  have key : ∀ a, 0 < a → (∑' J : ℕ, (2 * (J : ℝ) + 1) * exp (-(J : ℝ) * ((J : ℝ) + 1) * a) - 1)
      / (3 * exp (-2 * a)) =
      ∑' n : ℕ, ((2 * (n : ℝ) + 3) / 3) * exp (-((n : ℝ) * (n + 3)) * a) := by
    intro a ha
    have hs := rotorPartition_summable (Θr := a) (T := 1) (by simpa using ha)
    simp only [div_one] at hs
    rw [hs.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_add, neg_zero, zero_mul, exp_zero, mul_one,
      add_sub_cancel_left, div_eq_mul_inv]
    rw [← tsum_mul_right]
    congr 1
    funext n
    push_cast
    have he : exp (-((n:ℝ) + 1) * ((n:ℝ) + 1 + 1) * a) * (exp (-2 * a))⁻¹ =
        exp (-((n : ℝ) * (n + 3)) * a) := by
      rw [← exp_neg, ← exp_add]; congr 1; ring
    rw [show (2 * ((n:ℝ) + 1) + 1) * exp (-((n:ℝ) + 1) * ((n:ℝ) + 1 + 1) * a) * (3 * exp (-2 * a))⁻¹
        = (2 * (n:ℝ) + 3) * 3⁻¹ * (exp (-((n:ℝ) + 1) * ((n:ℝ) + 1 + 1) * a) * (exp (-2 * a))⁻¹)
        by rw [mul_inv]; ring, he]
  have hlim : Tendsto (fun a => ∑' n : ℕ, ((2 * (n : ℝ) + 3) / 3) * exp (-((n : ℝ) * (n + 3)) * a))
      atTop (𝓝 ((2 * ((0:ℕ):ℝ) + 3) / 3)) := by
    refine tendsto_tsum_exp_atTop (c := fun n : ℕ => (2 * (n : ℝ) + 3) / 3)
      (p := fun n : ℕ => (n : ℝ) * (n + 3)) (fun n => by positivity) (by simp) (fun n hn => ?_) ?_
    · have : (1:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    · have h := (summable_two_mul_add_one_exp (a := 1) one_pos).mul_left (1 / 3)
      refine (h.add ((summable_pow_mul_exp_neg_nat_mul 0 one_pos).mul_left (2 / 3))).congr
        fun n => ?_
      simp only [pow_zero, one_mul, neg_mul, one_mul]
      ring
  rw [show ((2 * ((0:ℕ):ℝ) + 3) / 3) = 1 by norm_num] at hlim
  refine (hlim.comp (tendsto_div_nhdsGT_zero hΘ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  have e1 : ∀ J : ℕ, -(J : ℝ) * ((J : ℝ) + 1) * Θr / T = -(J : ℝ) * ((J : ℝ) + 1) * (Θr / T) :=
    fun J => by ring
  have e2 : -2 * Θr / T = -2 * (Θr / T) := by ring
  simp only [Function.comp, rotorPartition, e1, e2]
  exact (key (Θr / T) (div_pos hΘ hT)).symm

/-- **Particle in a box at low temperature:** `q/e^{−Θ/T} → 1` as `T → 0⁺`. -/
theorem tendsto_box_low_T {Θ : ℝ} (hΘ : 0 < Θ) :
    Tendsto (fun T => boxPartition Θ T / exp (-Θ / T)) (𝓝[>] 0) (𝓝 1) := by
  have key : ∀ a, 0 < a → (∑' m : ℕ, exp (-((m : ℝ) + 1) ^ 2 * a)) / exp (-a) =
      ∑' n : ℕ, 1 * exp (-((n : ℝ) * (n + 2)) * a) := by
    intro a ha
    rw [div_eq_mul_inv, ← tsum_mul_right]
    congr 1
    funext n
    rw [one_mul, ← exp_neg, ← exp_add]
    congr 1
    ring
  have hlim : Tendsto (fun a => ∑' n : ℕ, 1 * exp (-((n : ℝ) * (n + 2)) * a)) atTop (𝓝 1) := by
    refine tendsto_tsum_exp_atTop (c := fun _ => 1) (p := fun n : ℕ => (n : ℝ) * (n + 2))
      (fun _ => zero_le_one) (by simp) (fun n hn => ?_) ?_
    · have : (1:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    · simpa using summable_pow_mul_exp_neg_nat_mul 0 one_pos
  refine (hlim.comp (tendsto_div_nhdsGT_zero hΘ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  have e1 : ∀ m : ℕ, -((m : ℝ) + 1) ^ 2 * Θ / T = -((m : ℝ) + 1) ^ 2 * (Θ / T) :=
    fun m => by ring
  have e2 : -Θ / T = -(Θ / T) := by ring
  simp only [Function.comp, boxPartition, e1, e2]
  exact (key (Θ / T) (div_pos hΘ hT)).symm

/-! ## Rigid rotor at high temperature (classical limit)

Write `e_J = e^{−a J(J+1)}` with `a = Θ_r/T`. Since `e_{J+1} = e_J e^{−2a(J+1)}` and
`x e^{−x} ≤ 1 − e^{−x} ≤ x` for `x ≥ 0`, the telescoping identity `Σ (e_J − e_{J+1}) = 1`
gives `a (q − S) ≤ 1 ≤ a (q + S)` with `S = Σ e_J`, and `a S → 0` as `a → 0⁺`. -/

/-- `e_J = e^{−a J (J+1)}`. -/
def rotE (a : ℝ) (J : ℕ) : ℝ := exp (-a * ((J : ℝ) * ((J : ℝ) + 1)))

/-- `e_{J+1} = e_J e^{−2a(J+1)}`. -/
theorem rotE_succ (a : ℝ) (J : ℕ) :
    rotE a (J + 1) = rotE a J * exp (-(a * (2 * ((J : ℝ) + 1)))) := by
  simp only [rotE]
  rw [← exp_add]
  congr 1
  push_cast
  ring

/-- `e_J ≤ 1` for `a ≥ 0`. -/
theorem rotE_le_one {a : ℝ} (ha : 0 ≤ a) (J : ℕ) : rotE a J ≤ 1 := by
  unfold rotE
  rw [exp_le_one_iff]
  have : 0 ≤ a * ((J : ℝ) * ((J : ℝ) + 1)) := by positivity
  linarith

/-- `Σ_J J^k e_J` converges for `a > 0` and every `k`. -/
theorem summable_pow_mul_rotE {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Summable fun J : ℕ => (J : ℝ) ^ k * rotE a J := by
  refine (summable_pow_mul_exp_neg_nat_mul k ha).of_nonneg_of_le
    (fun J => by unfold rotE; positivity) fun J => ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  have hJ : (0:ℝ) ≤ J := Nat.cast_nonneg J
  nlinarith [mul_nonneg (mul_nonneg ha.le hJ) hJ]

/-- `1 − e^{−x} ≤ x`. -/
theorem one_sub_exp_neg_le {x : ℝ} : 1 - exp (-x) ≤ x := by
  linarith [add_one_le_exp (-x)]

/-- `x e^{−x} ≤ 1 − e^{−x}`. -/
theorem mul_exp_neg_le_one_sub {x : ℝ} : x * exp (-x) ≤ 1 - exp (-x) := by
  have h := add_one_le_exp x
  have hp := exp_pos (-x)
  have he : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
  nlinarith

/-- The telescoping series `Σ_J (e_J − e_{J+1})` sums to `1` (`a > 0`). -/
theorem hasSum_rotE_diff {a : ℝ} (ha : 0 < a) :
    HasSum (fun J => rotE a J - rotE a (J + 1)) 1 := by
  have hnn : ∀ J, 0 ≤ rotE a J - rotE a (J + 1) := by
    intro J
    rw [rotE_succ]
    have h1 : exp (-(a * (2 * ((J : ℝ) + 1)))) ≤ 1 := by
      rw [exp_le_one_iff]; have : 0 ≤ a * (2 * ((J : ℝ) + 1)) := by positivity
      linarith
    have h2 : 0 < rotE a J := exp_pos _
    nlinarith
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hz : Tendsto (fun n => rotE a n) atTop (𝓝 0) := by
    have := (summable_pow_mul_rotE ha 0).tendsto_atTop_zero
    simpa using this
  have h := hz.const_sub 1
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  rw [Finset.sum_range_sub']
  simp [rotE]

/-- The two-sided bound `|a q − 1| ≤ a S` and `2 a W ≤ 1` (`W = Σ J e_J`). -/
theorem rotor_bounds {a : ℝ} (ha : 0 < a) :
    1 ≤ a * ((∑' J : ℕ, (2 * (J : ℝ) + 1) * rotE a J) + ∑' J : ℕ, rotE a J) ∧
      2 * a * ∑' J : ℕ, (J : ℝ) * rotE a J ≤ 1 := by
  have hS := summable_pow_mul_rotE ha 0
  have hW := summable_pow_mul_rotE ha 1
  simp only [pow_zero, one_mul, pow_one] at hS hW
  have hd := hasSum_rotE_diff ha
  constructor
  · -- 1 = Σ diff ≤ Σ 2a (J+1) e_J
    have hle : ∀ J : ℕ,
        rotE a J - rotE a (J + 1) ≤ 2 * a * ((J : ℝ) * rotE a J) + 2 * a * rotE a J := by
      intro J
      rw [rotE_succ]
      have h := one_sub_exp_neg_le (x := a * (2 * ((J : ℝ) + 1)))
      have h2 : 0 < rotE a J := exp_pos _
      nlinarith
    have hsum2 : Summable fun J : ℕ => 2 * a * ((J : ℝ) * rotE a J) + 2 * a * rotE a J :=
      (hW.mul_left _).add (hS.mul_left _)
    have := hd.summable.tsum_le_tsum hle hsum2
    rw [hd.tsum_eq, Summable.tsum_add (hW.mul_left _) (hS.mul_left _), tsum_mul_left,
      tsum_mul_left] at this
    have hq : ∑' J : ℕ, (2 * (J : ℝ) + 1) * rotE a J =
        2 * ∑' J : ℕ, (J : ℝ) * rotE a J + ∑' J : ℕ, rotE a J := by
      rw [← tsum_mul_left, ← Summable.tsum_add (hW.mul_left _) hS]
      congr 1; funext J; ring
    rw [hq]
    linarith
  · -- Σ 2a (J+1) e_{J+1} ≤ Σ diff = 1, and the left side is 2 a W
    have hle : ∀ J : ℕ,
        2 * a * (((J + 1 : ℕ) : ℝ) * rotE a (J + 1)) ≤ rotE a J - rotE a (J + 1) := by
      intro J
      rw [rotE_succ]
      have h := mul_exp_neg_le_one_sub (x := a * (2 * ((J : ℝ) + 1)))
      have h2 : 0 < rotE a J := exp_pos _
      push_cast
      nlinarith
    have hshift : Summable fun J : ℕ => ((J + 1 : ℕ) : ℝ) * rotE a (J + 1) :=
      (summable_nat_add_iff 1).mpr hW
    have := (hshift.mul_left (2 * a)).tsum_le_tsum hle hd.summable
    rw [hd.tsum_eq, tsum_mul_left] at this
    rw [hW.tsum_eq_zero_add]
    simpa using this

/-- `a Σ_J e_J → 0` as `a → 0⁺`. -/
theorem tendsto_a_mul_tsum_rotE :
    Tendsto (fun a => a * ∑' J : ℕ, rotE a J) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  have hMpos : (0:ℝ) < M := lt_trans (by positivity) hM
  refine ⟨ε / (2 * M), by positivity, fun a (ha : 0 < a) hda => ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos ha] at hda
  rw [dist_zero_right, Real.norm_eq_abs]
  have hS := summable_pow_mul_rotE ha 0
  have hW := summable_pow_mul_rotE ha 1
  simp only [pow_zero, one_mul, pow_one] at hS hW
  have hWb := (rotor_bounds ha).2
  -- e_m ≤ 1_{m<M} + m e_m / M
  have hind : Summable fun m : ℕ => if m < M then (1:ℝ) else 0 :=
    summable_of_ne_finset_zero (s := Finset.range M) fun m hm => by
      simp only [Finset.mem_range] at hm; simp [hm]
  have hle : ∀ m : ℕ, rotE a m ≤ (if m < M then (1:ℝ) else 0) + (m : ℝ) * rotE a m / M := by
    intro m
    have hpos : 0 < rotE a m := exp_pos _
    by_cases hm : m < M
    · simp only [hm, ↓reduceIte]
      have := rotE_le_one ha.le m
      have : 0 ≤ (m : ℝ) * rotE a m / M := by positivity
      linarith
    · simp only [hm, ↓reduceIte, zero_add]
      push Not at hm
      rw [le_div_iff₀ hMpos]
      have : (M : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
  have hsumle := hS.tsum_le_tsum hle (hind.add (hW.div_const _))
  rw [Summable.tsum_add hind (hW.div_const _), tsum_div_const] at hsumle
  have hindsum : ∑' m : ℕ, (if m < M then (1:ℝ) else 0) = M := by
    rw [tsum_eq_sum (s := Finset.range M) (fun m hm => by
      simp only [Finset.mem_range] at hm; simp [hm])]
    rw [Finset.sum_congr rfl (fun m hm => by
      simp only [Finset.mem_range] at hm; simp [hm] : ∀ m ∈ Finset.range M,
        (if m < M then (1:ℝ) else 0) = 1)]
    simp
  rw [hindsum] at hsumle
  have hS0 : 0 ≤ ∑' J : ℕ, rotE a J := tsum_nonneg fun J => (exp_pos _).le
  have h1 : a * ∑' J : ℕ, rotE a J ≤ a * M + a * (∑' J : ℕ, (J : ℝ) * rotE a J) / M := by
    have := mul_le_mul_of_nonneg_left hsumle ha.le
    linarith [show a * ((∑' J : ℕ, (J : ℝ) * rotE a J) / M) =
      a * (∑' J : ℕ, (J : ℝ) * rotE a J) / M by ring]
  have h2 : a * (∑' J : ℕ, (J : ℝ) * rotE a J) / M ≤ 1 / (2 * M) := by
    rw [div_le_div_iff₀ hMpos (by positivity)]
    nlinarith
  have h3 : a * M < ε / 2 := by
    have := (lt_div_iff₀ (by positivity : (0:ℝ) < 2 * M)).mp hda
    linarith
  have h4 : 1 / (2 * M) < ε / 2 := by
    have : 1 / ε < M := hM
    rw [div_lt_iff₀ hε] at this
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [abs_of_nonneg (mul_nonneg ha.le hS0)]
  linarith

/-- **Rigid rotor at high temperature (classical rotor):** `q_rot/(T/Θ_r) → 1` as `T → ∞`. -/
theorem tendsto_rotor_high_T {Θr : ℝ} (hΘ : 0 < Θr) :
    Tendsto (fun T => rotorPartition Θr T / (T / Θr)) atTop (𝓝 1) := by
  -- a q(a) → 1 as a → 0⁺
  have hq : Tendsto (fun a => a * ∑' J : ℕ, (2 * (J : ℝ) + 1) * rotE a J) (𝓝[>] 0) (𝓝 1) := by
    have hS := tendsto_a_mul_tsum_rotE
    have hlo : Tendsto (fun a => 1 - a * ∑' J : ℕ, rotE a J) (𝓝[>] 0) (𝓝 1) := by
      have h := hS.const_sub 1
      rwa [sub_zero] at h
    have hhi : Tendsto (fun a => 1 + a * ∑' J : ℕ, rotE a J) (𝓝[>] 0) (𝓝 1) := by
      have h := hS.const_add 1
      rwa [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
      have := (rotor_bounds ha).1
      linarith
    · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
      have hS' := summable_pow_mul_rotE ha 0
      have hW := summable_pow_mul_rotE ha 1
      simp only [pow_zero, one_mul, pow_one] at hS' hW
      have hb := (rotor_bounds ha).2
      have hq' : ∑' J : ℕ, (2 * (J : ℝ) + 1) * rotE a J =
          2 * ∑' J : ℕ, (J : ℝ) * rotE a J + ∑' J : ℕ, rotE a J := by
        rw [← tsum_mul_left, ← Summable.tsum_add (hW.mul_left _) hS']
        congr 1; funext J; ring
      rw [hq']
      nlinarith
  have ha : Tendsto (fun T => Θr / T) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with T hT
    exact div_pos hΘ hT
  refine (hq.comp ha).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have e : ∀ J : ℕ, -(J : ℝ) * ((J : ℝ) + 1) * Θr / T = -(Θr / T) * ((J : ℝ) * ((J : ℝ) + 1)) :=
    fun J => by ring
  change Θr / T * ∑' J : ℕ, (2 * (J : ℝ) + 1) * rotE (Θr / T) J = rotorPartition Θr T / (T / Θr)
  rw [rotorPartition, div_eq_mul_inv _ (T / Θr), inv_div, mul_comm _ (Θr / T)]
  simp only [rotE, e]

/-! ## Sackur–Tetrode -/

/-- The spec's exact form `R (5/2 + ln((k_B T/p) (2π (M/N_A) k_B T/h²)^{3/2}))`. -/
def sackurTetrode (R kB h NA M T p : ℝ) : ℝ :=
  R * (5 / 2 + log ((kB * T / p) * sqrt (2 * π * (M / NA) * kB * T / h ^ 2) ^ 3))

/-- **Boltzmann form** `R ln(e^{5/2} (k_B T/p)/Λ³)` with `Λ = h/√(2π m k_B T)`. -/
theorem sackurTetrode_boltzmann_form (R kB h NA M T p : ℝ) (hkB : 0 < kB) (hh : 0 < h)
    (hNA : 0 < NA) (hM : 0 < M) (hT : 0 < T) (hp : 0 < p) :
    sackurTetrode R kB h NA M T p =
      R * log (exp (5 / 2) * (kB * T / p) / (h / sqrt (2 * π * (M / NA) * kB * T)) ^ 3) := by
  have hX : 0 < 2 * π * (M / NA) * kB * T := by positivity
  have hs : 0 < sqrt (2 * π * (M / NA) * kB * T) := sqrt_pos.mpr hX
  have hsq : sqrt (2 * π * (M / NA) * kB * T / h ^ 2) = sqrt (2 * π * (M / NA) * kB * T) / h := by
    rw [sqrt_div hX.le, sqrt_sq hh.le]
  have hY : exp (5 / 2) * (kB * T / p) / (h / sqrt (2 * π * (M / NA) * kB * T)) ^ 3 =
      exp (5 / 2) * ((kB * T / p) * (sqrt (2 * π * (M / NA) * kB * T) / h) ^ 3) := by
    field_simp
  rw [sackurTetrode, hsq, hY, log_mul (exp_pos _).ne' (by positivity), log_exp]

/-! ## Units -/

open Dim

/-- `k_B T/p` is a volume and `h²/(m k_B T)` an area, so the logarithm's argument is a
pure number. -/
theorem dim_sackur_tetrode :
    (energy * Θ⁻¹ * Θ / pressure) * ((M * (energy * Θ⁻¹) * Θ / (energy * T) ^ (2 : ℤ)).qpow (3 / 2))
      = 1 := by dim_eq

end Stoodfast.Physics.Thermo

end

#print axioms Stoodfast.Physics.Thermo.rotorPartition_summable
#print axioms Stoodfast.Physics.Thermo.boxPartition_summable
#print axioms Stoodfast.Physics.Thermo.tendsto_rotor_low_T
#print axioms Stoodfast.Physics.Thermo.tendsto_box_low_T
#print axioms Stoodfast.Physics.Thermo.sackurTetrode_boltzmann_form
#print axioms Stoodfast.Physics.Thermo.tendsto_rotor_high_T
