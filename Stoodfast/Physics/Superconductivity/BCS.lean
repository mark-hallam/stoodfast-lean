/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib
import Stoodfast.Units.Constants

/-!
# Physics layer · superconductivity · the weak-coupling BCS gap and critical field

## Assumptions (cited, not derived)

The weak-coupling BCS gap equation in Matsubara form,

  `ln(T_c/T) = 2 Σ_{n≥0} [1/(2n+1) − 1/√((2n+1)² + y)]`,  `y = (Δ/(π k_B T))²`,

is taken as the *definition* of the gap `Δ(T)` (J. Bardeen, L. N. Cooper and J. R. Schrieffer,
*Phys. Rev.* 108, 1175 (1957); M. Tinkham, *Introduction to Superconductivity*, 2nd ed. (1996),
§3.6, to check). It is NOT derived here from the BCS pairing Hamiltonian (no mean-field
theory, no Matsubara summation of the gap equation over the Debye shell, no elimination of
the coupling constant in favour of `T_c`). Likewise the condensation-energy series for the
thermodynamic critical field,
`(H_c/H_c0)² = 4 e^{2γ} t² Σ_{odd m} (√(m² + y) − m)²/√(m² + y)`, `t = T/T_c`, is a cited
definition (same sources; the normalisation `H_c0` is fixed by the zero-temperature limit,
which is proved below).

## Main results

No `sorry`, no new axioms.

* (a) `inv_sub_inv_sqrt`, `sqrt_sub_eq_div`: the spec's cancellation-free rewritings
  `1/m − 1/√(m²+y) = y/(m√(m²+y)(√(m²+y)+m))` and `√(m²+y) − m = y/(√(m²+y)+m)`
  (`m > 0`, `y ≥ 0`, resp. `m ≥ 0`, `m² + y > 0`); `gapTerm_eq_sub` and `gap_equation`: the
  spec's summand is the gap-equation summand, so `T = T_c exp(−2 S(y))` is exactly
  `ln(T_c/T) = 2 Σ [...]`.
* (b) `summable_gapTerm`: `S(y) = Σ_k y/((2k+1)√((2k+1)²+y)(√((2k+1)²+y)+2k+1))` converges
  for `y ≥ 0`.
* (c) `gapSum_zero`, `gapSum_strictMonoOn`, `gapSum_continuousOn`, `gapSum_tendsto_atTop`:
  `S(0) = 0`, `S` is strictly increasing and continuous on `[0, ∞)` and `S → ∞`. Hence
  `T(y) = T_c e^{−2S(y)}` is continuous, strictly decreasing, `T(0) = T_c`, `0 < T ≤ T_c`,
  `T → 0` (`temperature_*`), and `exists_unique_parameter`: for every `T ∈ (0, T_c]` there is
  exactly one `y ≥ 0` solving the gap equation, so `Δ(T) = π k_B T √y` is well defined.
* (d) `gapSum_div_tendsto`: `S(y)/y → Σ_k 1/(2(2k+1)³) = (7/16) ζ(3)` as `y → 0⁺`, with
  `tsum_odd_inv_cube` (`Σ 1/(2k+1)³ = (7/8) ζ(3)`) and `zeta3_eq_riemannZeta`
  (`ζ(3)` here is Mathlib's `riemannZeta 3`). From it, `gap_ginzburgLandau`: the spec's
  near-`T_c` limit `Δ ~ π k_B T_c √(8(1 − T/T_c)/(7ζ(3)))`, as a ratio tending to 1.
* (f) `summable_cfTerm`, `cfSum_pos`, `criticalField_zero`, `criticalField_pos`,
  `criticalField_nearTc`: the critical-field series converges and is positive, `H_c = 0`
  at `T = T_c`, and the spec's near-`T_c` limit
  `H_c ~ H_c0 e^γ √(8/(7ζ(3))) (1 − T/T_c)` holds as a ratio tending to 1.
* `dim_gap`: `π k_B T √y` has the dimension of energy (`y` is dimensionless).
* (e) `gapSum_asymptotic`: `|S(s²) − (γ/2 + (ln s)/2)| ≤ 1/s` for `s > 0`, by a midpoint-rule
  comparison of the Matsubara sum with `∫ dx/√(x²+s²) = ln(x + √(x²+s²))` (`midpoint_sum`) and
  `H_n − ln n → γ`; hence `two_gapSum_sub_log_tendsto` (`2S(y) − ½ ln y → γ`) and
  `gap_zeroTemperature`: the spec's zero-temperature limit `Δ → π e^{−γ} k_B T_c` (as a ratio
  tending to 1 when `y → ∞`, i.e. `T → 0`). Likewise `cfSum_asymptotic`
  (`|Q(s²) − s²/4| ≤ s`) and `criticalField_zeroTemperature`: `H_c/H_c0 → 1`, which confirms
  the spec's normalisation `2 e^γ`.

## Not proved

That `Δ(T)` is monotone in `T`. Any numerical value (the spec's
`1.764` and `1.74` are numerical consequences of the proved limits, not checked here). That
real superconductors are weak-coupling BCS superconductors.
-/

noncomputable section

namespace Stoodfast.Physics.BCS

open Real Filter Topology Set

/-! ## (a) Cancellation-free rewritings -/

/-- `1/m − 1/√(m²+y) = y/(m √(m²+y) (√(m²+y)+m))` (spec notes). -/
theorem inv_sub_inv_sqrt {m y : ℝ} (hm : 0 < m) (hy : 0 ≤ y) :
    1 / m - 1 / √(m ^ 2 + y) = y / (m * √(m ^ 2 + y) * (√(m ^ 2 + y) + m)) := by
  have hs : 0 < √(m ^ 2 + y) := Real.sqrt_pos.2 (by positivity)
  have hs2 : √(m ^ 2 + y) ^ 2 = m ^ 2 + y := Real.sq_sqrt (by positivity)
  rw [div_sub_div _ _ hm.ne' hs.ne', div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (m * √(m ^ 2 + y)) * hs2

/-- `√(m²+y) − m = y/(√(m²+y)+m)` (spec notes). -/
theorem sqrt_sub_eq_div {m y : ℝ} (hm : 0 ≤ m) (hpos : 0 < m ^ 2 + y) :
    √(m ^ 2 + y) - m = y / (√(m ^ 2 + y) + m) := by
  have hs : 0 < √(m ^ 2 + y) := Real.sqrt_pos.2 hpos
  have hs2 : √(m ^ 2 + y) ^ 2 = m ^ 2 + y := Real.sq_sqrt hpos.le
  rw [eq_div_iff (by positivity)]
  linear_combination hs2

/-! ## The odd integers and `ζ(3)` -/

/-- `ζ(3) = Σ_{n ≥ 1} 1/n³` as a real number (the `n = 0` term is `1/0 = 0` in Lean). -/
def zeta3 : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ 3

/-- `Σ_n 1/n³` converges. -/
theorem summable_inv_cube : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 3) :=
  Real.summable_one_div_nat_pow.2 (by norm_num)

/-- `ζ(3)` here is Mathlib's Riemann zeta function at `3`. -/
theorem zeta3_eq_riemannZeta : (zeta3 : ℂ) = riemannZeta 3 := by
  rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, zeta_nat_eq_tsum_of_gt_one (by norm_num),
    zeta3, Complex.ofReal_tsum]
  congr 1
  funext n
  push_cast
  ring

/-- `1 ≤ ζ(3)` (the `n = 1` term alone is `1`). -/
theorem one_le_zeta3 : 1 ≤ zeta3 := by
  have := summable_inv_cube.le_tsum 1 (fun j _ => by positivity)
  simpa [zeta3] using this

/-- `ζ(3) > 0`. -/
theorem zeta3_pos : 0 < zeta3 := lt_of_lt_of_le one_pos one_le_zeta3

/-- `Σ_k 1/(2k+1)³` converges. -/
theorem summable_odd_inv_cube : Summable (fun k : ℕ => 1 / (2 * (k : ℝ) + 1) ^ 3) := by
  have h := summable_inv_cube.comp_injective (i := fun k : ℕ => 2 * k + 1)
    (by intro a b h; simp only at h; omega)
  convert h using 1
  funext k
  simp [Function.comp]

/-- `Σ_{k ≥ 0} 1/(2k+1)³ = (7/8) ζ(3)`. -/
theorem tsum_odd_inv_cube : ∑' k : ℕ, 1 / (2 * (k : ℝ) + 1) ^ 3 = 7 / 8 * zeta3 := by
  set f : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ 3 with hf
  have hev : (fun k : ℕ => f (2 * k)) = fun k : ℕ => 1 / 8 * f k := by
    funext k; simp only [hf]; push_cast; rw [mul_pow]; ring
  have hod : (fun k : ℕ => f (2 * k + 1)) = fun k : ℕ => 1 / (2 * (k : ℝ) + 1) ^ 3 := by
    funext k; simp only [hf]; push_cast; ring
  have he : Summable (fun k : ℕ => f (2 * k)) := by
    rw [hev]; exact summable_inv_cube.mul_left _
  have ho : Summable (fun k : ℕ => f (2 * k + 1)) := by
    rw [hod]; exact summable_odd_inv_cube
  have hsum := tsum_even_add_odd he ho
  rw [hev, hod, tsum_mul_left] at hsum
  have hz : ∑' k : ℕ, f k = zeta3 := rfl
  rw [hz] at hsum
  linarith

/-! ## (b) The gap series -/

/-- The spec's summand, `y/((2k+1)√((2k+1)²+y)(√((2k+1)²+y)+2k+1))`. -/
def gapTerm (y : ℝ) (k : ℕ) : ℝ :=
  y / ((2 * k + 1) * √((2 * k + 1) ^ 2 + y) * (√((2 * k + 1) ^ 2 + y) + 2 * k + 1))

/-- The gap series `S(y) = Σ_k gapTerm y k`. -/
def gapSum (y : ℝ) : ℝ := ∑' k : ℕ, gapTerm y k

/-- The weight `gapTerm y k / y`. -/
def gapWeight (y : ℝ) (k : ℕ) : ℝ :=
  1 / ((2 * k + 1) * √((2 * k + 1) ^ 2 + y) * (√((2 * k + 1) ^ 2 + y) + 2 * k + 1))

/-- Odd numbers are positive: `0 < 2k+1`. -/
lemma odd_pos (k : ℕ) : (0 : ℝ) < 2 * k + 1 := by positivity

/-- `2k+1 ≤ √((2k+1)² + y)` for `y ≥ 0`. -/
lemma odd_le_sqrt (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (2 * (k : ℝ) + 1) ≤ √((2 * k + 1) ^ 2 + y) := by
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- `√((2k+1)² + y) > 0` for `y ≥ 0`. -/
lemma sqrt_odd_pos (k : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 < √((2 * (k : ℝ) + 1) ^ 2 + y) :=
  lt_of_lt_of_le (odd_pos k) (odd_le_sqrt k hy)

/-- The denominator of `gapTerm` is positive for `y ≥ 0`. -/
lemma denom_pos (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    0 < (2 * (k : ℝ) + 1) * √((2 * k + 1) ^ 2 + y) * (√((2 * k + 1) ^ 2 + y) + 2 * k + 1) := by
  have h1 := sqrt_odd_pos k hy
  have h0 := odd_pos k
  exact mul_pos (mul_pos h0 h1) (by linarith)

/-- `gapTerm y k = y · gapWeight y k`. -/
lemma gapTerm_eq_mul (y : ℝ) (k : ℕ) : gapTerm y k = y * gapWeight y k := by
  unfold gapTerm gapWeight; rw [mul_one_div]

/-- `gapWeight y k > 0` for `y ≥ 0`. -/
lemma gapWeight_pos (k : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 < gapWeight y k := by
  have := sqrt_odd_pos k hy
  have := odd_pos k
  unfold gapWeight; positivity

/-- `(1/2) · 1/(2k+1)³ = 1/((2k+1)(2k+1)(2k+1+2k+1))`. -/
lemma half_inv_cube (k : ℕ) : 1 / 2 * (1 / (2 * (k : ℝ) + 1) ^ 3) =
    1 / ((2 * k + 1) * (2 * k + 1) * (2 * k + 1 + 2 * k + 1)) := by
  have := odd_pos k
  field_simp
  ring

/-- `gapWeight y k ≤ 1/(2(2k+1)³)` for `y ≥ 0`. -/
lemma gapWeight_le (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    gapWeight y k ≤ 1 / 2 * (1 / (2 * (k : ℝ) + 1) ^ 3) := by
  have h1 := odd_le_sqrt k hy
  have h0 := odd_pos k
  unfold gapWeight
  rw [half_inv_cube]
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

/-- `gapWeight 0 k = 1/(2(2k+1)³)`. -/
lemma gapWeight_zero (k : ℕ) : gapWeight 0 k = 1 / 2 * (1 / (2 * (k : ℝ) + 1) ^ 3) := by
  unfold gapWeight
  rw [add_zero, Real.sqrt_sq (odd_pos k).le, half_inv_cube]

/-- `gapTerm y k ≥ 0` for `y ≥ 0`. -/
lemma gapTerm_nonneg (k : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ gapTerm y k := by
  rw [gapTerm_eq_mul]; exact mul_nonneg hy (gapWeight_pos k hy).le

/-- The spec's summand is the gap-equation summand `1/(2k+1) − 1/√((2k+1)²+y)`. -/
theorem gapTerm_eq_sub (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    gapTerm y k = 1 / (2 * (k : ℝ) + 1) - 1 / √((2 * k + 1) ^ 2 + y) := by
  rw [inv_sub_inv_sqrt (odd_pos k) hy, gapTerm]
  ring_nf

/-- The dominating series `Σ_k 1/(2(2k+1)³)` converges. -/
lemma summable_weightBound : Summable (fun k : ℕ => 1 / 2 * (1 / (2 * (k : ℝ) + 1) ^ 3)) :=
  summable_odd_inv_cube.mul_left _

/-- (b) The gap series converges for `y ≥ 0`. -/
theorem summable_gapTerm {y : ℝ} (hy : 0 ≤ y) : Summable (gapTerm y) := by
  refine Summable.of_nonneg_of_le (fun k => gapTerm_nonneg k hy) (fun k => ?_)
    (summable_weightBound.mul_left y)
  rw [gapTerm_eq_mul]
  exact mul_le_mul_of_nonneg_left (gapWeight_le k hy) hy

/-- The weight series `W(y) = Σ_k gapWeight y k`, so that `S(y) = y W(y)`. -/
def weightSum (y : ℝ) : ℝ := ∑' k : ℕ, gapWeight y k

/-- `S(y) = y W(y)`. -/
theorem gapSum_eq_mul (y : ℝ) : gapSum y = y * weightSum y := by
  unfold gapSum weightSum
  rw [← tsum_mul_left]
  congr 1; funext k; exact gapTerm_eq_mul y k

/-- `W` is continuous on `[0, ∞)`. -/
theorem weightSum_continuousOn : ContinuousOn weightSum (Ici 0) := by
  refine continuousOn_tsum (u := fun k : ℕ => 1 / 2 * (1 / (2 * (k : ℝ) + 1) ^ 3))
    (fun k => ?_) summable_weightBound (fun k y hy => ?_)
  · unfold gapWeight
    refine ContinuousOn.div continuousOn_const (Continuous.continuousOn ?_)
      (fun y hy => (denom_pos k hy).ne')
    exact ((continuous_const.mul (continuous_const.add continuous_id).sqrt).mul
      (((continuous_const.add continuous_id).sqrt.add continuous_const).add continuous_const))
  · rw [Real.norm_of_nonneg (gapWeight_pos k hy).le]
    exact gapWeight_le k hy

/-- `W(0) = Σ_k 1/(2(2k+1)³) = (7/16) ζ(3)`. -/
theorem weightSum_zero : weightSum 0 = 7 / 16 * zeta3 := by
  unfold weightSum
  simp_rw [gapWeight_zero]
  rw [tsum_mul_left, tsum_odd_inv_cube]
  ring

/-! ## (c) Shape of `S` and of `T(y)` -/

/-- (c) `S(0) = 0`. -/
theorem gapSum_zero : gapSum 0 = 0 := by simp [gapSum_eq_mul]

/-- (c) `S` is continuous on `[0, ∞)`. -/
theorem gapSum_continuousOn : ContinuousOn gapSum (Ici 0) := by
  have : gapSum = fun y => y * weightSum y := funext gapSum_eq_mul
  rw [this]
  exact continuousOn_id.mul weightSum_continuousOn

/-- `S(y) ≥ 0` for `y ≥ 0`. -/
theorem gapSum_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ gapSum y :=
  tsum_nonneg (fun k => gapTerm_nonneg k hy)

/-- (c) `S` is strictly increasing on `[0, ∞)`. -/
theorem gapSum_strictMonoOn : StrictMonoOn gapSum (Ici 0) := by
  intro a ha b hb hab
  simp only [mem_Ici] at ha hb
  refine Summable.tsum_lt_tsum (i := 0) (fun k => ?_) ?_ (summable_gapTerm ha)
    (summable_gapTerm hb)
  · rw [gapTerm_eq_sub k ha, gapTerm_eq_sub k hb]
    have := sqrt_odd_pos k ha
    gcongr
  · rw [gapTerm_eq_sub 0 ha, gapTerm_eq_sub 0 hb]
    have := sqrt_odd_pos 0 ha
    gcongr

/-- `S(y) > 0` for `y > 0`. -/
theorem gapSum_pos {y : ℝ} (hy : 0 < y) : 0 < gapSum y := by
  have := gapSum_strictMonoOn (a := 0) (b := y) (by simp) (by simp [hy.le]) hy
  rwa [gapSum_zero] at this

/-- The partial sums `Σ_{k<N} 1/(2k+1)` tend to `∞`. -/
lemma tendsto_sum_odd_inv :
    Tendsto (fun N => ∑ k ∈ Finset.range N, 1 / (2 * (k : ℝ) + 1)) atTop atTop := by
  refine (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k => by positivity)).1 ?_
  intro hs
  apply Real.not_summable_one_div_natCast
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hs.mul_left 2)
  push_cast
  rw [div_le_iff₀ (by positivity)]
  rw [mul_one_div, mul_comm, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith

/-- `S(y) → ∞` as `y → ∞` (so every temperature below `T_c` is reached). -/
theorem gapSum_tendsto_atTop : Tendsto gapSum atTop atTop := by
  rw [tendsto_atTop]
  intro B
  obtain ⟨N, hN⟩ := (tendsto_atTop.1 tendsto_sum_odd_inv (B + 1)).exists
  have hlim : Tendsto (fun y => ∑ k ∈ Finset.range N, gapTerm y k) atTop
      (𝓝 (∑ k ∈ Finset.range N, 1 / (2 * (k : ℝ) + 1))) := by
    refine tendsto_finsetSum _ (fun k _ => ?_)
    have h0 : Tendsto (fun y : ℝ => 1 / √((2 * (k : ℝ) + 1) ^ 2 + y)) atTop (𝓝 0) := by
      simp_rw [one_div]
      exact tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id))
    have := (tendsto_const_nhds (x := 1 / (2 * (k : ℝ) + 1))).sub h0
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with y hy
    rw [gapTerm_eq_sub k hy]
  filter_upwards [hlim.eventually
      (eventually_ge_nhds (lt_of_lt_of_le (show B < B + 1 by linarith) hN)),
    eventually_ge_atTop 0] with y hy hy0
  have hle := (summable_gapTerm hy0).sum_le_tsum (Finset.range N)
    (fun k _ => gapTerm_nonneg k hy0)
  unfold gapSum
  linarith

/-- The temperature at gap parameter `y`: `T = T_c exp(−2 S(y))` (spec `exact.inputs.T`). -/
def temperature (Tc y : ℝ) : ℝ := Tc * exp (-2 * gapSum y)

/-- `T(0) = T_c`. -/
theorem temperature_zero (Tc : ℝ) : temperature Tc 0 = Tc := by
  simp [temperature, gapSum_zero]

/-- `T(y) > 0` when `T_c > 0`. -/
theorem temperature_pos {Tc : ℝ} (hTc : 0 < Tc) (y : ℝ) : 0 < temperature Tc y := by
  unfold temperature; positivity

/-- `T(y) ≤ T_c` for `y ≥ 0` when `T_c > 0`. -/
theorem temperature_le {Tc y : ℝ} (hTc : 0 < Tc) (hy : 0 ≤ y) : temperature Tc y ≤ Tc := by
  unfold temperature
  have := gapSum_nonneg hy
  calc Tc * exp (-2 * gapSum y) ≤ Tc * 1 := by
        gcongr; rw [exp_le_one_iff]; linarith
    _ = Tc := mul_one _

/-- `T(y)` is strictly decreasing in `y` on `[0, ∞)` when `T_c > 0`. -/
theorem temperature_strictAntiOn {Tc : ℝ} (hTc : 0 < Tc) :
    StrictAntiOn (temperature Tc) (Ici 0) := by
  intro a ha b hb hab
  unfold temperature
  have := gapSum_strictMonoOn ha hb hab
  exact mul_lt_mul_of_pos_left (exp_lt_exp.2 (by linarith)) hTc

/-- `T(y)` is continuous in `y` on `[0, ∞)`. -/
theorem temperature_continuousOn (Tc : ℝ) : ContinuousOn (temperature Tc) (Ici 0) := by
  unfold temperature
  exact continuousOn_const.mul ((continuousOn_const.mul gapSum_continuousOn).rexp)

/-- `T(y) → 0` as `y → ∞`. -/
theorem temperature_tendsto_atTop (Tc : ℝ) : Tendsto (temperature Tc) atTop (𝓝 0) := by
  unfold temperature
  have : Tendsto (fun y => -2 * gapSum y) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (by norm_num)).2 gapSum_tendsto_atTop
  simpa using (Real.tendsto_exp_atBot.comp this).const_mul Tc

/-- **The gap equation** (cited definition): with `T = T_c e^{−2S(y)}`,
`ln(T_c/T) = 2 Σ_{k ≥ 0} [1/(2k+1) − 1/√((2k+1)² + y)]`. -/
theorem gap_equation {Tc y : ℝ} (hTc : 0 < Tc) (hy : 0 ≤ y) :
    log (Tc / temperature Tc y) =
      2 * ∑' k : ℕ, (1 / (2 * (k : ℝ) + 1) - 1 / √((2 * k + 1) ^ 2 + y)) := by
  unfold temperature
  rw [div_mul_cancel_left₀ hTc.ne', ← exp_neg, log_exp]
  have : (fun k : ℕ => 1 / (2 * (k : ℝ) + 1) - 1 / √((2 * k + 1) ^ 2 + y)) = gapTerm y := by
    funext k; rw [gapTerm_eq_sub k hy]
  rw [this, gapSum]; ring

/-- **Well-posedness.** For every `T ∈ (0, T_c]` there is exactly one `y ≥ 0` with
`T_c e^{−2S(y)} = T`, so `Δ(T) = π k_B T √y` is a well-defined function of `T`. -/
theorem exists_unique_parameter {Tc T : ℝ} (hTc : 0 < Tc) (hT : T ∈ Ioc 0 Tc) :
    ∃! y, 0 ≤ y ∧ temperature Tc y = T := by
  obtain ⟨hT0, hT1⟩ := hT
  set L := log (Tc / T) / 2 with hL
  have hL0 : 0 ≤ L := by
    have : 1 ≤ Tc / T := by rw [le_div_iff₀ hT0]; linarith
    have := log_nonneg this
    rw [hL]; linarith
  obtain ⟨b, hbL, hb0⟩ :=
    ((tendsto_atTop.1 gapSum_tendsto_atTop L).and (eventually_ge_atTop 0)).exists
  obtain ⟨y, hy, hyL⟩ := gapSum_continuousOn.surjOn_Icc (a := 0) (b := b) (by simp)
    (by simpa using hb0) (show L ∈ Icc (gapSum 0) (gapSum b) by rw [gapSum_zero]; exact ⟨hL0, hbL⟩)
  have hyT : temperature Tc y = T := by
    unfold temperature
    rw [hyL, hL, show -2 * (log (Tc / T) / 2) = -log (Tc / T) by ring, exp_neg,
      exp_log (by positivity)]
    field_simp
  refine ⟨y, ⟨hy, hyT⟩, fun z ⟨hz, hzT⟩ => ?_⟩
  exact (temperature_strictAntiOn hTc).injOn hz hy (hzT.trans hyT.symm)


/-! ## (d) Near `T_c`: `S(y)/y → (7/16) ζ(3)` and the Ginzburg–Landau limit -/

/-- `W(y) → (7/16) ζ(3)` as `y → 0⁺`. -/
lemma weightSum_tendsto : Tendsto weightSum (𝓝[>] 0) (𝓝 (7 / 16 * zeta3)) := by
  rw [← weightSum_zero]
  exact (weightSum_continuousOn 0 self_mem_Ici).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

/-- `S(y) → 0` as `y → 0⁺`. -/
lemma gapSum_tendsto_zero : Tendsto gapSum (𝓝[>] 0) (𝓝 0) := by
  have := (gapSum_continuousOn 0 self_mem_Ici).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  rwa [gapSum_zero] at this

/-- (d) `S(y)/y → Σ_k 1/(2(2k+1)³) = (7/16) ζ(3)` as `y → 0⁺`. -/
theorem gapSum_div_tendsto : Tendsto (fun y => gapSum y / y) (𝓝[>] 0) (𝓝 (7 / 16 * zeta3)) := by
  refine weightSum_tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  rw [gapSum_eq_mul, mul_div_cancel_left₀ _ hy.ne']

/-- `(1 − e^{−u})/u → 1` as `u → 0`. -/
lemma tendsto_one_sub_exp_neg_div :
    Tendsto (fun u : ℝ => (1 - exp (-u)) / u) (𝓝[≠] 0) (𝓝 1) := by
  have h : HasDerivAt (fun u : ℝ => -exp (-u)) 1 0 := by
    have := ((hasDerivAt_neg (0 : ℝ)).exp).neg
    convert this using 1; simp
  refine (hasDerivAt_iff_tendsto_slope.1 h).congr (fun u => ?_)
  rw [slope_def_field]; simp; ring

/-- `(1 − e^{−2S(y)})/y → (7/8) ζ(3)` as `y → 0⁺`, i.e. `1 − T/T_c ≈ (7/8) ζ(3) y`. -/
theorem one_sub_exp_div_tendsto :
    Tendsto (fun y => (1 - exp (-2 * gapSum y)) / y) (𝓝[>] 0) (𝓝 (7 / 8 * zeta3)) := by
  have hu : Tendsto (fun y => 2 * gapSum y) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using gapSum_tendsto_zero.const_mul 2
    · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      exact (mul_pos two_pos (gapSum_pos hy)).ne'
  have := (tendsto_one_sub_exp_neg_div.comp hu).mul (weightSum_tendsto.const_mul 2)
  rw [show 7 / 8 * zeta3 = 1 * (2 * (7 / 16 * zeta3)) by ring]
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hS := gapSum_pos hy
  have hW : weightSum y = gapSum y / y := by rw [gapSum_eq_mul]; field_simp
  simp only [Function.comp, hW]
  field_simp

/-- The gap target of the spec, `Δ = π k_B T √y`. -/
def gap (kB T y : ℝ) : ℝ := π * kB * T * √y

/-- The parameter is `y = (Δ/(π k_B T))²` (spec notes), for `y ≥ 0`. -/
theorem param_eq {kB T y : ℝ} (hkB : 0 < kB) (hT : 0 < T) (hy : 0 ≤ y) :
    y = (gap kB T y / (π * kB * T)) ^ 2 := by
  unfold gap
  rw [mul_div_cancel_left₀ _ (by positivity), Real.sq_sqrt hy]

/-- `T(y)/T_c = e^{−2S(y)}` when `T_c > 0`. -/
lemma temperature_div {Tc : ℝ} (hTc : 0 < Tc) (y : ℝ) :
    temperature Tc y / Tc = exp (-2 * gapSum y) := by
  unfold temperature; field_simp

/-- `e^{−2S(y)} → 1` as `y → 0⁺`. -/
lemma exp_tendsto_one : Tendsto (fun y => exp (-2 * gapSum y)) (𝓝[>] 0) (𝓝 1) := by
  have := ((gapSum_tendsto_zero.const_mul (-2)).rexp)
  simpa using this

/-- (d) **Ginzburg–Landau limit** (spec `limits[1]`): as `y → 0⁺` (i.e. `T → T_c⁻`),
`Δ / (π k_B T_c √(8(1 − T/T_c)/(7ζ(3)))) → 1`. -/
theorem gap_ginzburgLandau {kB Tc : ℝ} (hkB : 0 < kB) (hTc : 0 < Tc) :
    Tendsto (fun y => gap kB (temperature Tc y) y /
      (π * kB * Tc * √(8 * (1 - temperature Tc y / Tc) / (7 * zeta3)))) (𝓝[>] 0) (𝓝 1) := by
  have hz := zeta3_pos
  have hA : Tendsto (fun y => 8 * ((1 - exp (-2 * gapSum y)) / y) / (7 * zeta3)) (𝓝[>] 0)
      (𝓝 1) := by
    have := (one_sub_exp_div_tendsto.const_mul 8).div_const (7 * zeta3)
    convert this using 2; field_simp
  have hlim := exp_tendsto_one.div (hA.sqrt) (by simp)
  rw [Real.sqrt_one, div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hS := gapSum_pos hy
  have h1 : 0 < 1 - exp (-2 * gapSum y) := by
    have : exp (-2 * gapSum y) < 1 := by
      have := exp_lt_exp.2 (show -2 * gapSum y < 0 by linarith); simpa using this
    linarith
  have hApos : 0 < 8 * ((1 - exp (-2 * gapSum y)) / y) / (7 * zeta3) := by positivity
  rw [temperature_div hTc, gap,
    show 8 * (1 - exp (-2 * gapSum y)) / (7 * zeta3) =
      y * (8 * ((1 - exp (-2 * gapSum y)) / y) / (7 * zeta3)) by field_simp,
    Real.sqrt_mul hy.le]
  have hsy : 0 < √y := Real.sqrt_pos.2 hy
  have hsA := Real.sqrt_pos.2 hApos
  rw [Pi.div_apply]
  generalize √(8 * ((1 - exp (-2 * gapSum y)) / y) / (7 * zeta3)) = sA at *
  have : Tc * exp (-2 * gapSum y) = temperature Tc y := rfl
  rw [← this]
  field_simp

/-! ## (f) The critical-field series -/

/-- The spec's critical-field summand `(y/(√((2k+1)²+y)+2k+1))²/√((2k+1)²+y)`. -/
def cfTerm (y : ℝ) (k : ℕ) : ℝ :=
  (y / (√((2 * k + 1) ^ 2 + y) + 2 * k + 1)) ^ 2 / √((2 * k + 1) ^ 2 + y)

/-- The critical-field series `Q(y) = Σ_k cfTerm y k`. -/
def cfSum (y : ℝ) : ℝ := ∑' k : ℕ, cfTerm y k

/-- The weight `cfTerm y k / y²`. -/
def cfWeight (y : ℝ) (k : ℕ) : ℝ :=
  1 / ((√((2 * k + 1) ^ 2 + y) + 2 * k + 1) ^ 2 * √((2 * k + 1) ^ 2 + y))

/-- `cfTerm y k = y² · cfWeight y k`. -/
lemma cfTerm_eq_mul (y : ℝ) (k : ℕ) : cfTerm y k = y ^ 2 * cfWeight y k := by
  unfold cfTerm cfWeight; rw [div_pow, div_div, ← mul_one_div]

/-- The denominator of `cfWeight` is positive for `y ≥ 0`. -/
lemma cfDenom_pos (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    0 < (√((2 * (k : ℝ) + 1) ^ 2 + y) + 2 * k + 1) ^ 2 * √((2 * k + 1) ^ 2 + y) := by
  have h1 := sqrt_odd_pos k hy
  have h0 := odd_pos k
  exact mul_pos (pow_pos (by linarith) 2) h1

/-- `cfWeight y k > 0` for `y ≥ 0`. -/
lemma cfWeight_pos (k : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 < cfWeight y k :=
  one_div_pos.2 (cfDenom_pos k hy)

/-- `(1/4) · 1/(2k+1)³ = 1/((2k+1+2k+1)² (2k+1))`. -/
lemma quarter_inv_cube (k : ℕ) : 1 / 4 * (1 / (2 * (k : ℝ) + 1) ^ 3) =
    1 / ((2 * k + 1 + 2 * k + 1) ^ 2 * (2 * k + 1)) := by
  have := odd_pos k
  field_simp
  ring

/-- `cfWeight y k ≤ 1/(4(2k+1)³)` for `y ≥ 0`. -/
lemma cfWeight_le (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    cfWeight y k ≤ 1 / 4 * (1 / (2 * (k : ℝ) + 1) ^ 3) := by
  have h1 := odd_le_sqrt k hy
  have h0 := odd_pos k
  unfold cfWeight
  rw [quarter_inv_cube]
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

/-- `cfWeight 0 k = 1/(4(2k+1)³)`. -/
lemma cfWeight_zero (k : ℕ) : cfWeight 0 k = 1 / 4 * (1 / (2 * (k : ℝ) + 1) ^ 3) := by
  unfold cfWeight
  rw [add_zero, Real.sqrt_sq (odd_pos k).le, quarter_inv_cube]

/-- `cfTerm y k ≥ 0` for `y ≥ 0`. -/
lemma cfTerm_nonneg (k : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ cfTerm y k := by
  rw [cfTerm_eq_mul]; exact mul_nonneg (sq_nonneg y) (cfWeight_pos k hy).le

/-- The spec's summand is `(√(m²+y) − m)²/√(m²+y)`, `m = 2k+1` (spec notes). -/
theorem cfTerm_eq_sub (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    cfTerm y k = (√((2 * (k : ℝ) + 1) ^ 2 + y) - (2 * k + 1)) ^ 2 / √((2 * k + 1) ^ 2 + y) := by
  rw [sqrt_sub_eq_div (odd_pos k).le (by have := odd_pos k; positivity), cfTerm]
  ring_nf

/-- The dominating series `Σ_k 1/(4(2k+1)³)` converges. -/
lemma summable_cfBound : Summable (fun k : ℕ => 1 / 4 * (1 / (2 * (k : ℝ) + 1) ^ 3)) :=
  summable_odd_inv_cube.mul_left _

/-- (f) The critical-field series converges for `y ≥ 0`. -/
theorem summable_cfTerm {y : ℝ} (hy : 0 ≤ y) : Summable (cfTerm y) := by
  refine Summable.of_nonneg_of_le (fun k => cfTerm_nonneg k hy) (fun k => ?_)
    (summable_cfBound.mul_left (y ^ 2))
  rw [cfTerm_eq_mul]
  exact mul_le_mul_of_nonneg_left (cfWeight_le k hy) (sq_nonneg y)

/-- `P(y) = Σ_k cfWeight y k`, so that `Q(y) = y² P(y)`. -/
def cfWeightSum (y : ℝ) : ℝ := ∑' k : ℕ, cfWeight y k

/-- `Q(y) = y² P(y)`. -/
theorem cfSum_eq_mul (y : ℝ) : cfSum y = y ^ 2 * cfWeightSum y := by
  unfold cfSum cfWeightSum
  rw [← tsum_mul_left]
  congr 1; funext k; exact cfTerm_eq_mul y k

/-- `P` is continuous on `[0, ∞)`. -/
theorem cfWeightSum_continuousOn : ContinuousOn cfWeightSum (Ici 0) := by
  refine continuousOn_tsum (u := fun k : ℕ => 1 / 4 * (1 / (2 * (k : ℝ) + 1) ^ 3))
    (fun k => ?_) summable_cfBound (fun k y hy => ?_)
  · unfold cfWeight
    refine ContinuousOn.div continuousOn_const (Continuous.continuousOn ?_)
      (fun y hy => (cfDenom_pos k hy).ne')
    exact ((((continuous_const.add continuous_id).sqrt.add continuous_const).add
      continuous_const).pow 2).mul (continuous_const.add continuous_id).sqrt
  · rw [Real.norm_of_nonneg (cfWeight_pos k hy).le]
    exact cfWeight_le k hy

/-- `P(y) > 0` for `y ≥ 0`. -/
theorem cfWeightSum_pos {y : ℝ} (hy : 0 ≤ y) : 0 < cfWeightSum y := by
  have hs : Summable (cfWeight y) := Summable.of_nonneg_of_le (fun k => (cfWeight_pos k hy).le)
    (fun k => cfWeight_le k hy) summable_cfBound
  exact lt_of_lt_of_le (cfWeight_pos 0 hy) (hs.le_tsum 0 (fun j _ => (cfWeight_pos j hy).le))

/-- `P(0) = Σ_k 1/(4(2k+1)³) = (7/32) ζ(3)`. -/
theorem cfWeightSum_zero : cfWeightSum 0 = 7 / 32 * zeta3 := by
  unfold cfWeightSum
  simp_rw [cfWeight_zero]
  rw [tsum_mul_left, tsum_odd_inv_cube]
  ring

/-- (f) Positivity of the critical-field series for `y > 0`. -/
theorem cfSum_pos {y : ℝ} (hy : 0 < y) : 0 < cfSum y := by
  rw [cfSum_eq_mul]; exact mul_pos (by positivity) (cfWeightSum_pos hy.le)

/-- The spec's critical-field target `H_c0 · 2 e^γ (T/T_c) √Q(y)`. -/
def criticalField (Hc0 T Tc y : ℝ) : ℝ :=
  Hc0 * 2 * exp eulerMascheroniConstant * (T / Tc) * √(cfSum y)

/-- At `y = 0` (that is `T = T_c`) the critical field vanishes. -/
theorem criticalField_zero (Hc0 Tc : ℝ) : criticalField Hc0 (temperature Tc 0) Tc 0 = 0 := by
  simp [criticalField, cfSum_eq_mul]

/-- (f) For `y > 0` (that is `T < T_c`) and `H_c0, T_c > 0` the critical field is positive. -/
theorem criticalField_pos {Hc0 Tc y : ℝ} (hH : 0 < Hc0) (hTc : 0 < Tc) (hy : 0 < y) :
    0 < criticalField Hc0 (temperature Tc y) Tc y := by
  have := temperature_pos hTc y
  have := Real.sqrt_pos.2 (cfSum_pos hy)
  unfold criticalField; positivity

/-- The squared form of the notes: `(H_c/H_c0)² = 4 e^{2γ} t² Q(y)`. -/
theorem criticalField_sq {Hc0 T Tc y : ℝ} (hH : Hc0 ≠ 0) (hy : 0 ≤ y) :
    (criticalField Hc0 T Tc y / Hc0) ^ 2 =
      4 * exp (2 * eulerMascheroniConstant) * (T / Tc) ^ 2 * cfSum y := by
  have hQ : 0 ≤ cfSum y := tsum_nonneg (fun k => cfTerm_nonneg k hy)
  unfold criticalField
  rw [show (2 * eulerMascheroniConstant) = eulerMascheroniConstant + eulerMascheroniConstant
    by ring, exp_add]
  field_simp
  rw [Real.sq_sqrt hQ]
  ring

/-- `P(y) → (7/32) ζ(3)` as `y → 0⁺`. -/
lemma cfWeightSum_tendsto : Tendsto cfWeightSum (𝓝[>] 0) (𝓝 (7 / 32 * zeta3)) := by
  rw [← cfWeightSum_zero]
  exact (cfWeightSum_continuousOn 0 self_mem_Ici).mono_left
    (nhdsWithin_mono _ Ioi_subset_Ici_self)

/-- `2 √((7/32) ζ(3)) = √(8/(7ζ(3))) · (7/8) ζ(3)`. -/
lemma sqrt_coeff : 2 * √(7 / 32 * zeta3) = √(8 / (7 * zeta3)) * (7 / 8 * zeta3) := by
  have hz := zeta3_pos
  have h : √(7 / 32 * zeta3) = √(8 / (7 * zeta3)) * √((7 / 16 * zeta3) ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; field_simp; ring
  rw [h, Real.sqrt_sq (by positivity)]
  ring

/-- (f) **Near-`T_c` limit of the critical field** (spec `limits[1]`): as `y → 0⁺`,
`H_c / (H_c0 e^γ √(8/(7ζ(3))) (1 − T/T_c)) → 1`. -/
theorem criticalField_nearTc {Hc0 Tc : ℝ} (hH : 0 < Hc0) (hTc : 0 < Tc) :
    Tendsto (fun y => criticalField Hc0 (temperature Tc y) Tc y /
      (Hc0 * exp eulerMascheroniConstant * √(8 / (7 * zeta3)) *
        (1 - temperature Tc y / Tc))) (𝓝[>] 0) (𝓝 1) := by
  have hz := zeta3_pos
  have hs8 : 0 < √(8 / (7 * zeta3)) := Real.sqrt_pos.2 (by positivity)
  have hlim := ((exp_tendsto_one.const_mul 2).mul (cfWeightSum_tendsto.sqrt)).div
    (one_sub_exp_div_tendsto.const_mul (√(8 / (7 * zeta3)))) (by positivity)
  have hval : 2 * 1 * √(7 / 32 * zeta3) / (√(8 / (7 * zeta3)) * (7 / 8 * zeta3)) = 1 := by
    rw [mul_one, sqrt_coeff, div_self (by positivity)]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hS := gapSum_pos hy
  have h1 : 0 < 1 - exp (-2 * gapSum y) := by
    have : exp (-2 * gapSum y) < 1 := by
      have := exp_lt_exp.2 (show -2 * gapSum y < 0 by linarith); simpa using this
    linarith
  have hP := cfWeightSum_pos hy.le
  rw [temperature_div hTc, criticalField, temperature_div hTc, cfSum_eq_mul,
    Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy.le]
  have := exp_pos eulerMascheroniConstant
  rw [Pi.div_apply]
  have hsP := Real.sqrt_pos.2 hP
  generalize √(8 / (7 * zeta3)) = s8 at *
  generalize √(cfWeightSum y) = sP at *
  have : Tc * exp (-2 * gapSum y) = temperature Tc y := rfl
  field_simp

/-! ## (e) Zero temperature: a midpoint-rule estimate for the Matsubara sums -/

/-- One midpoint step: for `g` antitone on `[0, ∞)` with antiderivative `F`,
`|g(a+1) − (F(a+2) − F(a))/2| ≤ g(a) − g(a+2)`. -/
lemma midpoint_step {g F : ℝ → ℝ} (hg : AntitoneOn g (Ici 0))
    (hF : ∀ x, 0 ≤ x → HasDerivAt F (g x) x) {a : ℝ} (ha : 0 ≤ a) :
    |g (a + 1) - (F (a + 2) - F a) / 2| ≤ g a - g (a + 2) := by
  obtain ⟨c, ⟨hc1, hc2⟩, hc⟩ := exists_hasDerivAt_eq_slope F g (by linarith : a < a + 2)
    (fun x hx => (hF x (by linarith [hx.1])).continuousAt.continuousWithinAt)
    (fun x hx => hF x (by linarith [hx.1]))
  rw [show a + 2 - a = 2 by ring] at hc
  have m : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → g v ≤ g u := fun hu huv =>
    hg (mem_Ici.2 hu) (mem_Ici.2 (le_trans hu huv)) huv
  have h1 := m ha hc1.le
  have h2 := m (by linarith) hc2.le
  have h3 := m ha (by linarith : a ≤ a + 1)
  have h4 := m (by linarith) (by linarith : a + 1 ≤ a + 2)
  rw [abs_le]
  constructor <;> linarith

/-- Summed midpoint estimate: `|Σ_{k<N} g(2k+1) − (F(2N) − F(0))/2| ≤ g(0) − g(2N)`. -/
lemma midpoint_sum {g F : ℝ → ℝ} (hg : AntitoneOn g (Ici 0))
    (hF : ∀ x, 0 ≤ x → HasDerivAt F (g x) x) (N : ℕ) :
    |∑ k ∈ Finset.range N, g (2 * k + 1) - (F (2 * N) - F 0) / 2| ≤ g 0 - g (2 * N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hs := midpoint_step hg hF (a := 2 * n) (by positivity)
    rw [Finset.sum_range_succ]
    push_cast
    have e1 : (2 * (n : ℝ) + 2) = 2 * (n + 1) := by ring
    rw [← e1]
    calc |∑ k ∈ Finset.range n, g (2 * k + 1) + g (2 * n + 1) - (F (2 * n + 2) - F 0) / 2|
        = |(∑ k ∈ Finset.range n, g (2 * k + 1) - (F (2 * n) - F 0) / 2) +
            (g (2 * n + 1) - (F (2 * n + 2) - F (2 * n)) / 2)| := by ring_nf
      _ ≤ |∑ k ∈ Finset.range n, g (2 * k + 1) - (F (2 * n) - F 0) / 2| +
            |g (2 * n + 1) - (F (2 * n + 2) - F (2 * n)) / 2| := abs_add_le _ _
      _ ≤ (g 0 - g (2 * n)) + (g (2 * n) - g (2 * n + 2)) := add_le_add ih hs
      _ = g 0 - g (2 * n + 2) := by ring

/-- `Σ_{k<N} 1/(2k+1) = H_{2N} − H_N/2`. -/
lemma sum_odd_inv_eq_harmonic (N : ℕ) :
    ∑ k ∈ Finset.range N, 1 / (2 * (k : ℝ) + 1) =
      (harmonic (2 * N) : ℝ) - (harmonic N : ℝ) / 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = (2 * n + 1) + 1 by ring, harmonic_succ,
      harmonic_succ, harmonic_succ]
    push_cast
    field_simp
    ring

/-- `H_{2N} − H_N/2 − log(2N)/2 → γ/2`. -/
lemma harmonic_odd_tendsto :
    Tendsto (fun N : ℕ => (harmonic (2 * N) : ℝ) - (harmonic N : ℝ) / 2 - log (4 * N) / 2)
      atTop (𝓝 (eulerMascheroniConstant / 2)) := by
  have h1 := tendsto_harmonic_sub_log
  have h2 : Tendsto (fun N : ℕ => (harmonic (2 * N) : ℝ) - log ((2 * N : ℕ) : ℝ)) atTop
      (𝓝 eulerMascheroniConstant) :=
    h1.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  have := h2.sub (h1.div_const 2)
  rw [show eulerMascheroniConstant / 2 = eulerMascheroniConstant - eulerMascheroniConstant / 2
    by ring]
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  push_cast
  have hl2 : log (2 * (N : ℝ)) = log 2 + log N := log_mul (by norm_num) hN'.ne'
  have hl4 : log (4 * (N : ℝ)) = 2 * log 2 + log N := by
    rw [log_mul (by norm_num) hN'.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [hl2, hl4]
  ring

/-! ### The gap series at large `y` -/

/-- Antiderivative of `1/√(x²+s²)`: `F(x) = log(x + √(x²+s²))`. -/
lemma hasDerivAt_logSqrt {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (fun x => log (x + √(x ^ 2 + s ^ 2))) (1 / √(x ^ 2 + s ^ 2)) x := by
  have hq : 0 < x ^ 2 + s ^ 2 := by positivity
  have hr : 0 < √(x ^ 2 + s ^ 2) := Real.sqrt_pos.2 hq
  have hr2 : √(x ^ 2 + s ^ 2) ^ 2 = x ^ 2 + s ^ 2 := Real.sq_sqrt hq.le
  have habs : |x| < √(x ^ 2 + s ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_pos hs])
  have hpos : 0 < x + √(x ^ 2 + s ^ 2) := by linarith [neg_abs_le x]
  have hd : HasDerivAt (fun x => x ^ 2 + s ^ 2) (2 * x) x := by
    convert (hasDerivAt_pow 2 x).add_const (s ^ 2) using 1; ring
  have := ((hasDerivAt_id' x).add (hd.sqrt hq.ne')).log hpos.ne'
  convert this using 1
  rw [Pi.add_apply]
  rw [eq_div_iff hpos.ne']
  field_simp
  ring

/-- For `s > 0`, `x ↦ 1/√(x² + s²)` is antitone on `[0, ∞)`. -/
lemma antitone_invSqrt {s : ℝ} (hs : 0 < s) :
    AntitoneOn (fun x : ℝ => 1 / √(x ^ 2 + s ^ 2)) (Ici 0) := by
  intro a ha b hb hab
  simp only [mem_Ici] at ha hb
  have : 0 < √(a ^ 2 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  apply one_div_le_one_div_of_le this
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- **Key estimate.** For `s > 0`, `|S(s²) − (γ/2 + (log s)/2)| ≤ 1/s`. -/
theorem gapSum_asymptotic {s : ℝ} (hs : 0 < s) :
    |gapSum (s ^ 2) - (eulerMascheroniConstant / 2 + log s / 2)| ≤ 1 / s := by
  set F := fun x : ℝ => log (x + √(x ^ 2 + s ^ 2)) with hFdef
  set g := fun x : ℝ => 1 / √(x ^ 2 + s ^ 2) with hgdef
  have hy : 0 ≤ s ^ 2 := sq_nonneg s
  have hF0 : F 0 = log s := by
    simp [hFdef, Real.sqrt_sq hs.le]
  have hg0 : g 0 = 1 / s := by simp [hgdef, Real.sqrt_sq hs.le]
  -- partial sums of the gap series
  have hP : Tendsto (fun N => ∑ k ∈ Finset.range N, gapTerm (s ^ 2) k) atTop (𝓝 (gapSum (s ^ 2))) :=
    (summable_gapTerm hy).hasSum.tendsto_sum_nat
  -- `F(2N) − log(4N) → 0`
  have hFN : Tendsto (fun N : ℕ => F (2 * N) / 2 - log (4 * N) / 2) atTop (𝓝 0) := by
    have hup : Tendsto (fun N : ℕ => (log (4 * N + s) - log (4 * N)) / 2) atTop (𝓝 0) := by
      have hl : Tendsto (fun N : ℕ => log (1 + s / (4 * N))) atTop (𝓝 0) := by
        have : Tendsto (fun N : ℕ => 1 + s / (4 * N)) atTop (𝓝 1) := by
          have h4 : Tendsto (fun N : ℕ => (4 : ℝ) * N) atTop atTop :=
            tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
          simpa using (h4.const_div_atTop s).const_add 1
        simpa using this.log (by norm_num)
      have hl2 := hl.div_const 2
      rw [zero_div] at hl2
      refine hl2.congr' ?_
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hN' : (0 : ℝ) < N := by exact_mod_cast hN
        rw [← log_div (by positivity) (by positivity)]
        congr 2; field_simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have : 2 * (2 * (N : ℝ)) ≤ 2 * N + √((2 * N) ^ 2 + s ^ 2) := by
        have := Real.le_sqrt_of_sq_le (show (2 * (N : ℝ)) ^ 2 ≤ (2 * N) ^ 2 + s ^ 2 by
          nlinarith)
        linarith
      have := log_le_log (by positivity) this
      simp only [hFdef]
      rw [show (4 : ℝ) * N = 2 * (2 * N) by ring]
      linarith
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have hsq : √((2 * (N : ℝ)) ^ 2 + s ^ 2) ≤ 2 * N + s := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      have hpos : 0 < 2 * (N : ℝ) + √((2 * N) ^ 2 + s ^ 2) := by positivity
      have := log_le_log hpos (show 2 * (N : ℝ) + √((2 * N) ^ 2 + s ^ 2) ≤ 4 * N + s by linarith)
      simp only [hFdef]
      linarith
  -- `D_N + (log s)/2 → γ/2 + (log s)/2`
  have hD : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, 1 / (2 * (k : ℝ) + 1) -
      (F (2 * N) - F 0) / 2) atTop (𝓝 (eulerMascheroniConstant / 2 + log s / 2)) := by
    have := harmonic_odd_tendsto.sub hFN
    rw [sub_zero] at this
    have := this.add_const (log s / 2)
    refine this.congr' (Eventually.of_forall fun N => ?_)
    dsimp only
    rw [sum_odd_inv_eq_harmonic, hF0]
    ring
  -- the difference of partial sums is the midpoint error
  have hdiff : ∀ N : ℕ, |∑ k ∈ Finset.range N, gapTerm (s ^ 2) k -
      (∑ k ∈ Finset.range N, 1 / (2 * (k : ℝ) + 1) - (F (2 * N) - F 0) / 2)| ≤ 1 / s := by
    intro N
    have hm : |∑ k ∈ Finset.range N, g (2 * k + 1) - (F (2 * N) - F 0) / 2| ≤ g 0 - g (2 * N) :=
      midpoint_sum (antitone_invSqrt hs) (fun x _ => hasDerivAt_logSqrt hs x) N
    have hgN : 0 ≤ g (2 * N) := by simp only [hgdef]; positivity
    have heq : ∑ k ∈ Finset.range N, gapTerm (s ^ 2) k -
        (∑ k ∈ Finset.range N, 1 / (2 * (k : ℝ) + 1) - (F (2 * N) - F 0) / 2) =
        -(∑ k ∈ Finset.range N, g (2 * k + 1) - (F (2 * N) - F 0) / 2) := by
      simp_rw [gapTerm_eq_sub _ hy]
      rw [Finset.sum_sub_distrib]
      simp only [hgdef]
      ring
    rw [heq, abs_neg]
    rw [hg0] at hm
    linarith
  have hlim := ((hP.sub hD).abs)
  exact le_of_tendsto' hlim hdiff

/-- `2 S(y) − (log y)/2 → γ` as `y → ∞`. -/
theorem two_gapSum_sub_log_tendsto :
    Tendsto (fun y => 2 * gapSum y - log y / 2) atTop (𝓝 eulerMascheroniConstant) := by
  have h0 : Tendsto (fun y : ℝ => 2 / √y) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop).const_div_atTop 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [eventually_gt_atTop 0] with y hy
  have hs : 0 < √y := Real.sqrt_pos.2 hy
  have := gapSum_asymptotic hs
  rw [Real.sq_sqrt hy.le] at this
  have hl : log √y = log y / 2 := by
    rw [Real.log_sqrt hy.le]
  rw [hl] at this
  rw [Real.norm_eq_abs]
  have e : 2 * gapSum y - log y / 2 - eulerMascheroniConstant =
      2 * (gapSum y - (eulerMascheroniConstant / 2 + log y / 4)) := by ring
  rw [e, abs_mul, abs_two]
  have e2 : log y / 2 / 2 = log y / 4 := by ring
  rw [e2] at this
  rw [show 2 / √y = 2 * (1 / √y) by ring]
  linarith

/-- (e) **Zero-temperature gap** (spec `limits[0]`): as `y → ∞` (i.e. `T → 0`),
`Δ / (π e^{−γ} k_B T_c) → 1`, that is `Δ(0) = π e^{−γ} k_B T_c ≈ 1.764 k_B T_c`. -/
theorem gap_zeroTemperature {kB Tc : ℝ} (hkB : 0 < kB) (hTc : 0 < Tc) :
    Tendsto (fun y => gap kB (temperature Tc y) y /
      (π * exp (-eulerMascheroniConstant) * kB * Tc)) atTop (𝓝 1) := by
  have h := (two_gapSum_sub_log_tendsto.sub_const eulerMascheroniConstant).neg.rexp
  simp only [sub_self, neg_zero, exp_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  have hsq : √y = exp (log y / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]; ring_nf
  have he : exp (-(2 * gapSum y - log y / 2 - eulerMascheroniConstant)) =
      exp (-2 * gapSum y) * exp (log y / 2) / exp (-eulerMascheroniConstant) := by
    rw [← exp_add, ← exp_sub]; ring_nf
  rw [he]
  unfold gap temperature
  rw [hsq]
  have := pi_pos
  field_simp


/-! ### The critical-field series at large `y` -/

/-- For `s > 0`, `√(x² + s²) − x > 0`. -/
lemma sqrt_sub_self_pos {s : ℝ} (hs : 0 < s) (x : ℝ) : 0 < √(x ^ 2 + s ^ 2) - x := by
  have habs : |x| < √(x ^ 2 + s ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_pos hs])
  linarith [le_abs_self x]

/-- Antiderivative of `(√(x²+s²) − x)²/√(x²+s²)`: `F(x) = −(√(x²+s²) − x)²/2`. -/
lemma hasDerivAt_cfAnti {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (fun x => -(√(x ^ 2 + s ^ 2) - x) ^ 2 / 2)
      ((√(x ^ 2 + s ^ 2) - x) ^ 2 / √(x ^ 2 + s ^ 2)) x := by
  have hq : 0 < x ^ 2 + s ^ 2 := by positivity
  have hr : 0 < √(x ^ 2 + s ^ 2) := Real.sqrt_pos.2 hq
  have hd : HasDerivAt (fun x => x ^ 2 + s ^ 2) (2 * x) x := by
    convert (hasDerivAt_pow 2 x).add_const (s ^ 2) using 1; ring
  have := (((hd.sqrt hq.ne').sub (hasDerivAt_id' x)).pow 2).neg.div_const 2
  convert this using 1
  simp only [Pi.sub_apply, Nat.cast_ofNat]
  field_simp
  ring

/-- For `s > 0`, `x ≥ 0`: `(√(x²+s²) − x)²/√(x²+s²) = (s²)²/((√(x²+s²) + x)² √(x²+s²))`. -/
lemma cfIntegrand_eq {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    (√(x ^ 2 + s ^ 2) - x) ^ 2 / √(x ^ 2 + s ^ 2) =
      (s ^ 2) ^ 2 / ((√(x ^ 2 + s ^ 2) + x) ^ 2 * √(x ^ 2 + s ^ 2)) := by
  rw [sqrt_sub_eq_div hx (by positivity), div_pow, div_div]

/-- For `s > 0`, `x ↦ (√(x²+s²) − x)²/√(x²+s²)` is antitone on `[0, ∞)`. -/
lemma antitone_cfIntegrand {s : ℝ} (hs : 0 < s) :
    AntitoneOn (fun x : ℝ => (√(x ^ 2 + s ^ 2) - x) ^ 2 / √(x ^ 2 + s ^ 2)) (Ici 0) := by
  intro a ha b hb hab
  simp only [mem_Ici] at ha hb
  simp only
  rw [cfIntegrand_eq hs ha, cfIntegrand_eq hs hb]
  have h1 : 0 < √(a ^ 2 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h2 : √(a ^ 2 + s ^ 2) ≤ √(b ^ 2 + s ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  gcongr

/-- **Key estimate.** For `s > 0`, `|Q(s²) − s²/4| ≤ s`. -/
theorem cfSum_asymptotic {s : ℝ} (hs : 0 < s) : |cfSum (s ^ 2) - s ^ 2 / 4| ≤ s := by
  set F := fun x : ℝ => -(√(x ^ 2 + s ^ 2) - x) ^ 2 / 2 with hFdef
  set g := fun x : ℝ => (√(x ^ 2 + s ^ 2) - x) ^ 2 / √(x ^ 2 + s ^ 2) with hgdef
  have hy : 0 ≤ s ^ 2 := sq_nonneg s
  have hF0 : F 0 = -(s ^ 2) / 2 := by simp [hFdef, Real.sqrt_sq hs.le]
  have hg0 : g 0 = s := by
    simp only [hgdef]; rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hs.le, sub_zero]
    field_simp
  have hP : Tendsto (fun N => ∑ k ∈ Finset.range N, cfTerm (s ^ 2) k) atTop (𝓝 (cfSum (s ^ 2))) :=
    (summable_cfTerm hy).hasSum.tendsto_sum_nat
  have hFN : Tendsto (fun N : ℕ => F (2 * N)) atTop (𝓝 0) := by
    have hup : Tendsto (fun N : ℕ => (s ^ 2) ^ 2 / (2 * N) ^ 2) atTop (𝓝 0) := by
      have h4 : Tendsto (fun N : ℕ => ((2 : ℝ) * N) ^ 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
      exact h4.const_div_atTop _
    have hlow := hup.neg
    rw [neg_zero] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
      ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      simp only [hFdef]
      rw [sqrt_sub_eq_div (by positivity) (by positivity), div_pow]
      have hr : 2 * (N : ℝ) ≤ √((2 * N) ^ 2 + s ^ 2) + 2 * N := by
        have := Real.sqrt_nonneg ((2 * (N : ℝ)) ^ 2 + s ^ 2); linarith
      have : (s ^ 2) ^ 2 / (√((2 * (N : ℝ)) ^ 2 + s ^ 2) + 2 * N) ^ 2 ≤ (s ^ 2) ^ 2 / (2 * N) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
      have h0 : 0 ≤ (s ^ 2) ^ 2 / (√((2 * (N : ℝ)) ^ 2 + s ^ 2) + 2 * N) ^ 2 := by positivity
      linarith
    · filter_upwards with N
      simp only [hFdef]
      have := sq_nonneg (√((2 * (N : ℝ)) ^ 2 + s ^ 2) - 2 * N)
      linarith
  have hdiff : ∀ N : ℕ, |∑ k ∈ Finset.range N, cfTerm (s ^ 2) k - (F (2 * N) - F 0) / 2| ≤ s := by
    intro N
    have hm : |∑ k ∈ Finset.range N, g (2 * k + 1) - (F (2 * N) - F 0) / 2| ≤ g 0 - g (2 * N) :=
      midpoint_sum (antitone_cfIntegrand hs) (fun x _ => hasDerivAt_cfAnti hs x) N
    have hgN : 0 ≤ g (2 * N) := by simp only [hgdef]; positivity
    have heq : ∑ k ∈ Finset.range N, cfTerm (s ^ 2) k = ∑ k ∈ Finset.range N, g (2 * k + 1) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [cfTerm_eq_sub _ hy]
    rw [heq]
    rw [hg0] at hm
    linarith
  have hlim := (hP.sub ((hFN.sub_const (F 0)).div_const 2)).abs
  have hv : |cfSum (s ^ 2) - (0 - F 0) / 2| = |cfSum (s ^ 2) - s ^ 2 / 4| := by
    rw [hF0]; ring_nf
  rw [← hv]
  exact le_of_tendsto' hlim hdiff

/-- (e) **Zero-temperature critical field** (spec `limits[0]`): as `y → ∞` (i.e. `T → 0`),
`H_c / H_c0 → 1`, so the normalisation `2 e^γ` of the spec is the right one. -/
theorem criticalField_zeroTemperature {Hc0 Tc : ℝ} (hH : 0 < Hc0) (hTc : 0 < Tc) :
    Tendsto (fun y => criticalField Hc0 (temperature Tc y) Tc y / Hc0) atTop (𝓝 1) := by
  -- `e^{−2S} √y → e^{−γ}`
  have hA : Tendsto (fun y => exp (-2 * gapSum y) * √y) atTop
      (𝓝 (exp (-eulerMascheroniConstant))) := by
    have h := two_gapSum_sub_log_tendsto.neg.rexp
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    have hsq : √y = exp (log y / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]; ring_nf
    rw [hsq, ← exp_add]; ring_nf
  -- `Q(y)/y → 1/4`
  have hB : Tendsto (fun y => cfSum y / y) atTop (𝓝 (1 / 4)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      ((Real.tendsto_sqrt_atTop).inv_tendsto_atTop)
    filter_upwards [eventually_gt_atTop 0] with y hy
    have hs : 0 < √y := Real.sqrt_pos.2 hy
    have := cfSum_asymptotic hs
    rw [Real.sq_sqrt hy.le] at this
    rw [Real.norm_eq_abs, show cfSum y / y - 1 / 4 = (cfSum y - y / 4) / y by field_simp,
      abs_div, abs_of_pos hy, div_le_iff₀ hy]
    calc |cfSum y - y / 4| ≤ √y := this
      _ = (√y)⁻¹ * y := by
        field_simp; nlinarith [Real.sq_sqrt hy.le, Real.mul_self_sqrt hy.le]
  have hlim := ((hA.const_mul (2 * exp eulerMascheroniConstant)).mul hB.sqrt)
  have hval : 2 * exp eulerMascheroniConstant * exp (-eulerMascheroniConstant) * √(1 / 4) = 1 := by
    rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      mul_assoc 2, ← exp_add]
    simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  have hs : 0 < √y := Real.sqrt_pos.2 hy
  rw [criticalField, temperature_div hTc, Real.sqrt_div' _ hy.le]
  field_simp

/-! ## Units -/

open Dim in
/-- `π k_B T √y`: `k_B T` is an energy and `y` is dimensionless, so `Δ` is an energy. -/
theorem dim_gap : SI.dim_k * Θ = energy := by dim_eq

end Stoodfast.Physics.BCS

#print axioms Stoodfast.Physics.BCS.inv_sub_inv_sqrt
#print axioms Stoodfast.Physics.BCS.sqrt_sub_eq_div
#print axioms Stoodfast.Physics.BCS.zeta3_eq_riemannZeta
#print axioms Stoodfast.Physics.BCS.tsum_odd_inv_cube
#print axioms Stoodfast.Physics.BCS.summable_gapTerm
#print axioms Stoodfast.Physics.BCS.gapSum_strictMonoOn
#print axioms Stoodfast.Physics.BCS.gapSum_continuousOn
#print axioms Stoodfast.Physics.BCS.gapSum_tendsto_atTop
#print axioms Stoodfast.Physics.BCS.temperature_strictAntiOn
#print axioms Stoodfast.Physics.BCS.temperature_tendsto_atTop
#print axioms Stoodfast.Physics.BCS.gap_equation
#print axioms Stoodfast.Physics.BCS.exists_unique_parameter
#print axioms Stoodfast.Physics.BCS.gapSum_div_tendsto
#print axioms Stoodfast.Physics.BCS.gap_ginzburgLandau
#print axioms Stoodfast.Physics.BCS.summable_cfTerm
#print axioms Stoodfast.Physics.BCS.cfTerm_eq_sub
#print axioms Stoodfast.Physics.BCS.cfSum_pos
#print axioms Stoodfast.Physics.BCS.criticalField_sq
#print axioms Stoodfast.Physics.BCS.criticalField_nearTc
#print axioms Stoodfast.Physics.BCS.gapSum_asymptotic
#print axioms Stoodfast.Physics.BCS.gap_zeroTemperature
#print axioms Stoodfast.Physics.BCS.cfSum_asymptotic
#print axioms Stoodfast.Physics.BCS.criticalField_zeroTemperature
#print axioms Stoodfast.Physics.BCS.dim_gap
