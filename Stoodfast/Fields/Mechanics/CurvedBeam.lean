/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Mechanics spec: Winkler's curved-beam stress — the straight-beam limit

**What this file says.** The spec `winkler-curved-beam-stress` gives the stress at the inner
fibre of a curved rectangular bar (depth `h`, width `b`, inner radius `r_i`) under moment `M`:

  `σ = M (h/L − r_i) / (b h (r_i + h/2 − h/L) r_i)`,  `L = log(1 + h/r_i)`

(E. Winkler (1858); R. J. Roark and W. C. Young, *Roark's Formulas for Stress and Strain*,
curved beams, to check).

## Main results

* `winkler_straight`: `σ / (6M/(b h²)) → 1` as `r_i → ∞` — Navier's straight-beam value
  `M c/I` at the extreme fibre. The proof expands `log(1 + u)` to third order with Mathlib's
  bound on the remainder of the logarithm series (`logR3_bound`, `logR3_div`).

## Assumptions

The spec's formula (plane sections, hyperbolic stress distribution).

## Not proved

Winkler's derivation of the formula.
-/

noncomputable section

namespace Stoodfast.Fields.Mechanics

open Real Set Filter Topology Finset

/-- Remainder `R(u) = log(1 + u) − (u − u²/2 + u³/3)`. -/
def logR3 (u : ℝ) : ℝ := log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3)

/-- For `0 ≤ u ≤ 1/2`, the remainder satisfies `|R(u)| ≤ 2 u⁴`. -/
theorem logR3_bound {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) : |logR3 u| ≤ 2 * u ^ 4 := by
  have h2 : |(-u)| < 1 := by rw [abs_neg, abs_of_nonneg h0]; linarith
  have hb := abs_log_sub_add_sum_range_le h2 3
  simp only [sum_range_succ, sum_range_zero] at hb
  have e : logR3 u = (0 + (-u) ^ (0 + 1) / (0 + 1) + (-u) ^ (1 + 1) / (1 + 1) +
      (-u) ^ (2 + 1) / (2 + 1)) + log (1 - -u) := by
    unfold logR3; rw [show 1 - -u = 1 + u by ring]; push_cast; ring
  rw [e]
  have hu : |(-u)| = u := by rw [abs_neg, abs_of_nonneg h0]
  calc _ ≤ |(-u)| ^ (3 + 1) / (1 - |(-u)|) := by exact_mod_cast hb
    _ = u ^ 4 / (1 - u) := by rw [hu]
    _ ≤ u ^ 4 / (1 / 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    _ = 2 * u ^ 4 := by ring

/-- `R(u)/u^k → 0` for `k ≤ 3` as `u → 0⁺`. -/
theorem logR3_div {k : ℕ} (hk : k ≤ 3) : Tendsto (fun u => logR3 u / u ^ k) (𝓝[>] 0) (𝓝 0) := by
  have hb : Tendsto (fun u : ℝ => 2 * u) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun u : ℝ => 2 * u) (𝓝 0) (𝓝 (2 * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  apply squeeze_zero_norm' _ hb
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds
    (show (0:ℝ) < 1 / 2 by norm_num))] with u hu hu2
  have hu' : (0:ℝ) < u := hu
  have hu1 : u ≤ 1 := by have : u < 1 / 2 := hu2; linarith
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hu', div_le_iff₀ (by positivity)]
  have hR := logR3_bound hu'.le (le_of_lt hu2)
  have hpow : u ^ 3 ≤ u ^ k := pow_le_pow_of_le_one hu'.le hu1 hk
  calc |logR3 u| ≤ 2 * u ^ 4 := hR
    _ = 2 * u * u ^ 3 := by ring
    _ ≤ 2 * u * u ^ k := by gcongr

/-- `log(1 + u)/u → 1` as `u → 0⁺`. -/
theorem log_one_add_div : Tendsto (fun u => log (1 + u) / u) (𝓝[>] 0) (𝓝 1) := by
  have hs := hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_log (one_ne_zero : (1:ℝ) ≠ 0))
  simp only [inv_one, log_one, sub_zero, smul_eq_mul] at hs
  apply (hs.mono_left (nhdsWithin_mono _ (fun u hu => Set.mem_compl_singleton_iff.2
    (ne_of_gt (show (0:ℝ) < u from hu))))).congr'
  filter_upwards with u
  rw [div_eq_inv_mul]

/-- The spec's stress. -/
def winklerStress (M b h ri : ℝ) : ℝ :=
  M * (h / log (1 + h / ri) - ri) / (b * h * (ri + h / 2 - h / log (1 + h / ri)) * ri)

/-- **Spec `winkler-curved-beam-stress`, limit "straight beam".** For `M, b, h > 0`,
`σ/(6M/(b h²)) → 1` as `r_i → ∞`. -/
theorem winkler_straight {M b h : ℝ} (hM : 0 < M) (hb : 0 < b) (hh : 0 < h) :
    Tendsto (fun ri => winklerStress M b h ri / (6 * M / (b * h ^ 2))) atTop (𝓝 1) := by
  -- in terms of u = h/r_i → 0⁺, the ratio is A(u)/B(u) with A → 1/2 and B → 1/2
  have hu : Tendsto (fun ri : ℝ => h / ri) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with ri hri
    exact div_pos hh hri
  have hL := log_one_add_div
  -- A(u) = (1/2 − u/3 − R/u²)/(L/u)
  have hA : Tendsto (fun u => (1 / 2 - u / 3 - logR3 u / u ^ 2) / (log (1 + u) / u)) (𝓝[>] 0)
      (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun u : ℝ => 1 / 2 - u / 3) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      have : Tendsto (fun u : ℝ => 1 / 2 - u / 3) (𝓝 0) (𝓝 (1 / 2 - 0 / 3)) :=
        (by fun_prop : Continuous fun u : ℝ => 1 / 2 - u / 3).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have := (h1.sub (logR3_div (k := 2) (by norm_num))).div hL one_ne_zero
    rw [sub_zero, div_one] at this
    exact this
  -- N(u) = 1/12 + u/6 + R(1 + u/2)/u³ → 1/12
  have hN : Tendsto (fun u => 1 / 12 + u / 6 + logR3 u * (1 + u / 2) / u ^ 3) (𝓝[>] 0)
      (𝓝 (1 / 12)) := by
    have h1 : Tendsto (fun u : ℝ => 1 / 12 + u / 6) (𝓝[>] 0) (𝓝 (1 / 12)) := by
      have : Tendsto (fun u : ℝ => 1 / 12 + u / 6) (𝓝 0) (𝓝 (1 / 12 + 0 / 6)) :=
        (by fun_prop : Continuous fun u : ℝ => 1 / 12 + u / 6).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun u : ℝ => 1 + u / 2) (𝓝[>] 0) (𝓝 1) := by
      have : Tendsto (fun u : ℝ => 1 + u / 2) (𝓝 0) (𝓝 (1 + 0 / 2)) :=
        (by fun_prop : Continuous fun u : ℝ => 1 + u / 2).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun u => logR3 u * (1 + u / 2) / u ^ 3) (𝓝[>] 0) (𝓝 0) := by
      have := (logR3_div (k := 3) le_rfl).mul h2
      rw [zero_mul] at this
      apply this.congr'
      filter_upwards with u
      ring
    have := h1.add h3
    rwa [add_zero] at this
  have hB : Tendsto (fun u => 6 * (1 / 12 + u / 6 + logR3 u * (1 + u / 2) / u ^ 3) /
      (log (1 + u) / u)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have := (hN.const_mul 6).div hL one_ne_zero
    rw [div_one, show (6:ℝ) * (1 / 12) = 1 / 2 by norm_num] at this
    exact this
  have hratio := (hA.div hB (by norm_num)).comp hu
  rw [div_self (by norm_num)] at hratio
  apply hratio.congr'
  filter_upwards [eventually_gt_atTop 0, hu.eventually (hN.eventually (lt_mem_nhds
    (show (0:ℝ) < 1 / 12 by norm_num)))] with ri hri0 hNpos
  set u := h / ri with hudef
  have hu0 : 0 < u := div_pos hh hri0
  have hLpos : 0 < log (1 + u) := log_pos (by linarith)
  have hri' : ri = h / u := by rw [hudef]; field_simp
  simp only [Function.comp, Pi.div_apply, winklerStress]
  rw [← hudef]
  have hNu : 0 < u ^ 3 * (1 / 12 + u / 6 + logR3 u * (1 + u / 2) / u ^ 3) := by positivity
  rw [hri']
  unfold logR3 at hNu ⊢
  generalize log (1 + u) = L at hLpos hNu ⊢
  have hq : h / u + h / 2 - h / L ≠ 0 := by
    have e : h / u + h / 2 - h / L = h * (u ^ 3 * (1 / 12 + u / 6 +
        (L - (u - u ^ 2 / 2 + u ^ 3 / 3)) * (1 + u / 2) / u ^ 3)) / (u * L) := by
      field_simp; ring
    rw [e]; positivity
  have hu' := hu0.ne'
  have hL' := hLpos.ne'
  have hid : u ^ 3 * (1 / 12 + u / 6 + (L - (u - u ^ 2 / 2 + u ^ 3 / 3)) * (1 + u / 2) / u ^ 3) =
      L * (1 + u / 2) - u := by field_simp; ring
  have hq2 : -(u * 2) + u * L + L * 2 ≠ 0 := by
    have : 0 < -(u * 2) + u * L + L * 2 := by linarith [hid ▸ hNu]
    exact this.ne'
  have hq3 : -(u * 864) + u * L * 432 + L * 864 ≠ 0 := by
    rw [show -(u * 864) + u * L * 432 + L * 864 = 432 * (-(u * 2) + u * L + L * 2) by ring]
    exact mul_ne_zero (by norm_num) hq2
  field_simp
  ring_nf
  rw [show -(u * 864) + u * L * 432 + L * 864 = 432 * (-(u * 2) + u * L + L * 2) by ring, mul_inv]
  ring

end Stoodfast.Fields.Mechanics

end

#print axioms Stoodfast.Fields.Mechanics.logR3_bound
#print axioms Stoodfast.Fields.Mechanics.winkler_straight
