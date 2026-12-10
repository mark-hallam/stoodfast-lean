/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Thermodynamics.SlopeLimits
import Stoodfast.Physics.Thermodynamics.LinearODE

/-!
# Physics layer · thermodynamics · heat exchangers: log-mean temperature difference and
# counter-flow effectiveness

In a two-stream heat exchanger with constant overall coefficient `U` and constant heat-capacity
rates, the local temperature difference between the streams obeys
`dΔT/dA = −k ΔT` along the exchange area (`k = U (1/C_h ∓ 1/C_c)`), so
`ΔT(A) = ΔT₁ e^{−kA}`, and the heat duty is `Q = U ∫₀^A ΔT dA` (F. P. Incropera,
D. P. DeWitt, T. L. Bergman and A. S. Lavine, *Fundamentals of Heat and Mass Transfer*,
6th ed., Wiley 2007, section 11.3, Eq. 11.15 — to check). The mean of `ΔT` over the area is
the log-mean temperature difference `(ΔT₁ − ΔT₂)/ln(ΔT₁/ΔT₂)`.

The counter-flow effectiveness with `NTU = U A/C_min` and `C_r = C_min/C_max` is
`ε = (1 − e^{−NTU(1−C_r)})/(1 − C_r e^{−NTU(1−C_r)})` (Incropera et al., Eq. 11.29a — to check).

## Main definitions

* `lmtd`: the log-mean temperature difference `(ΔT₁ − ΔT₂)/ln(ΔT₁/ΔT₂)`.
* `effectivenessCF`: the counter-flow effectiveness `ε(NTU, C_r)`.

## Main results

* `mean_exp_eq_lmtd`: the mean of `ΔT₁ e^{−kx}` over `[0, A]` is the LMTD of its end
  values (spec `log-mean-temperature-difference`, exact form).
* `exp_profile_unique`: `ΔT₁ e^{−kx}` is the only solution of `dΔT/dx = −k ΔT` with
  `ΔT(0) = ΔT₁` on `x > 0`.
* `tendsto_lmtd_balanced`: `LMTD/((ΔT₁+ΔT₂)/2) → 1` as `ΔT₁ → ΔT₂`.
* `tendsto_lmtd_pinched`: `LMTD/(ΔT₁/ln(ΔT₁/ΔT₂)) → 1` as `ΔT₂ → 0⁺`.
* `tendsto_effectiveness_small`: `ε/NTU → 1` as `NTU → 0` (`C_r ≠ 1`; spec
  `effectiveness-ntu-counterflow`).
* `tendsto_effectiveness_large`: `ε → 1` as `NTU → ∞` (`0 ≤ C_r < 1`; spec
  `effectiveness-ntu-counterflow`).

## Assumptions

Constant `U` and heat-capacity rates; the exponential profile.

## Not proved

The derivation of the effectiveness formula from the counter-flow equations.
-/

noncomputable section

namespace Stoodfast.Physics.Thermo

open Real Set Filter Topology

/-- The log-mean temperature difference `(ΔT₁ − ΔT₂)/ln(ΔT₁/ΔT₂)` (spec form). -/
def lmtd (dT1 dT2 : ℝ) : ℝ := (dT1 - dT2) / log (dT1 / dT2)

/-- The exponential profile is the only solution of `dΔT/dx = −k ΔT` through `ΔT(0)`. -/
theorem exp_profile_unique {f : ℝ → ℝ} {k : ℝ} (hf0 : ContinuousWithinAt f (Ici 0) 0)
    (hf : ∀ x, 0 < x → HasDerivAt f (-k * f x) x) (x : ℝ) (hx : 0 < x) :
    f x = f 0 * exp (-k * x) := by
  -- on (0, ∞), f x = f x₀ exp(−k (x − x₀)); let x₀ → 0⁺
  have hG : ∀ y, 0 < y → HasDerivAt (fun y => -k * y) (-k) y := fun y _ => by
    simpa using (hasDerivAt_id' y).const_mul (-k)
  have key : ∀ y, 0 < y → f x = f y * exp (-k * x - -k * y) := fun y hy =>
    eq_mul_exp_of_hasDerivAt_Ioi hy hG hf x hx
  have hlim : Tendsto (fun y => f y * exp (-k * x - -k * y)) (𝓝[>] 0)
      (𝓝 (f 0 * exp (-k * x - -k * 0))) := by
    refine Tendsto.mul (hf0.mono Ioi_subset_Ici_self) ?_
    exact ((Continuous.tendsto (by fun_prop) 0)).mono_left nhdsWithin_le_nhds
  have hconst : Tendsto (fun y => f y * exp (-k * x - -k * y)) (𝓝[>] 0) (𝓝 (f x)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => key y hy)
  rw [tendsto_nhds_unique hconst hlim]
  simp

/-- **The mean temperature difference is the LMTD.** For `ΔT(x) = ΔT₁ e^{−kx}`, `k ≠ 0`,
`A > 0`: `(1/A) ∫₀^A ΔT = LMTD(ΔT(0), ΔT(A))`. -/
theorem mean_exp_eq_lmtd (dT1 k A : ℝ) (hk : k ≠ 0) (hA : 0 < A) (hdT : 0 < dT1) :
    (1 / A) * ∫ x in (0:ℝ)..A, dT1 * exp (-k * x) = lmtd dT1 (dT1 * exp (-k * A)) := by
  have hint : ∫ x in (0:ℝ)..A, dT1 * exp (-k * x) = dT1 * (1 - exp (-k * A)) / k := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -dT1 / k * exp (-k * x))]
    · simp only [mul_zero, exp_zero]
      field_simp
      ring
    · intro x _
      have h := (((hasDerivAt_id' x).const_mul (-k)).exp).const_mul (-dT1 / k)
      convert h using 1
      field_simp
    · apply Continuous.intervalIntegrable; fun_prop
  have hlog : log (dT1 / (dT1 * exp (-k * A))) = k * A := by
    rw [div_mul_cancel_left₀ hdT.ne', ← exp_neg, log_exp]; ring
  rw [hint, lmtd, hlog]
  field_simp

/-- **Nearly equal end differences:** `LMTD/((ΔT₁ + ΔT₂)/2) → 1` as `ΔT₁ → ΔT₂ > 0`. -/
theorem tendsto_lmtd_balanced (dT2 : ℝ) (h2 : 0 < dT2) :
    Tendsto (fun dT1 => lmtd dT1 dT2 / ((dT1 + dT2) / 2)) (𝓝[≠] dT2) (𝓝 1) := by
  -- u = ΔT₁/ΔT₂ → 1 through values ≠ 1
  have hu : Tendsto (fun dT1 => dT1 / dT2) (𝓝[≠] dT2) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := ((continuous_id.div_const dT2).tendsto dT2).mono_left
        (nhdsWithin_le_nhds (s := {dT2}ᶜ))
      simpa [div_self h2.ne'] using h
    · filter_upwards [self_mem_nhdsWithin] with x hx
      intro h; apply hx
      have := (div_eq_one_iff_eq h2.ne').mp h
      exact this
  have hl := (tendsto_log_div_sub_one_of_tendsto hu).inv₀ one_ne_zero
  have hm : Tendsto (fun dT1 => dT2 / ((dT1 + dT2) / 2)) (𝓝[≠] dT2) (𝓝 1) := by
    have h : Tendsto (fun dT1 => dT2 / ((dT1 + dT2) / 2)) (𝓝 dT2)
        (𝓝 (dT2 / ((dT2 + dT2) / 2))) :=
      tendsto_const_nhds.div (((continuous_id.add continuous_const).div_const 2).tendsto dT2)
        (by positivity)
    rw [show dT2 / ((dT2 + dT2) / 2) = 1 by field_simp; ring] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hprod := hl.mul hm
  rw [inv_one, one_mul] at hprod
  refine hprod.congr' ?_
  have hpos : ∀ᶠ x in 𝓝[≠] dT2, 0 < x :=
    (eventually_gt_nhds h2).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hpos] with x hx hx0
  have hx' : x - dT2 ≠ 0 := sub_ne_zero.mpr hx
  have hsum : x + dT2 ≠ 0 := by linarith
  simp only [lmtd]
  have hu1 : x / dT2 - 1 = (x - dT2) / dT2 := by field_simp
  rw [hu1]
  have hlog : log (x / dT2) ≠ 0 := by
    intro h0
    rcases log_eq_zero.mp h0 with h | h | h
    · exact absurd h (div_pos hx0 h2).ne'
    · exact hx ((div_eq_one_iff_eq h2.ne').mp h)
    · linarith [div_pos hx0 h2]
  field_simp

/-- **Pinched end:** `LMTD/(ΔT₁/ln(ΔT₁/ΔT₂)) → 1` as `ΔT₂ → 0⁺`. -/
theorem tendsto_lmtd_pinched (dT1 : ℝ) (h1 : 0 < dT1) :
    Tendsto (fun dT2 => lmtd dT1 dT2 / (dT1 / log (dT1 / dT2))) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun dT2 => (dT1 - dT2) / dT1) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun dT2 => (dT1 - dT2) / dT1) (𝓝 0) (𝓝 ((dT1 - 0) / dT1)) :=
      ((continuous_const.sub continuous_id).div_const dT1).tendsto 0
    rw [sub_zero, div_self h1.ne'] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  have hlt : ∀ᶠ x in 𝓝[>] (0:ℝ), x < dT1 :=
    (eventually_lt_nhds h1).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hlt] with x (hx : 0 < x) hx1
  have hlog : 0 < log (dT1 / x) := log_pos ((one_lt_div hx).mpr hx1)
  simp only [lmtd]
  field_simp

/-! ## Counter-flow effectiveness (spec `effectiveness-ntu-counterflow`) -/

/-- The spec's exact form. -/
def effectivenessCF (NTU Cr : ℝ) : ℝ :=
  (1 - exp (-NTU * (1 - Cr))) / (1 - Cr * exp (-NTU * (1 - Cr)))

/-- **Zero number of transfer units:** `ε/NTU → 1` as `NTU → 0` (`C_r ≠ 1`). -/
theorem tendsto_effectiveness_small (Cr : ℝ) (hCr : Cr ≠ 1) :
    Tendsto (fun N => effectivenessCF N Cr / N) (𝓝[≠] 0) (𝓝 1) := by
  have h1 : (1 - Cr) ≠ 0 := sub_ne_zero.mpr (Ne.symm hCr)
  have hnum : HasDerivAt (fun N => 1 - exp (-N * (1 - Cr))) (1 - Cr) 0 := by
    have h := (((hasDerivAt_id' (0:ℝ)).neg.mul_const (1 - Cr)).exp).const_sub 1
    convert h using 1
    simp
  have hs := tendsto_slope_of_eq_zero hnum (by simp)
  have hden : Tendsto (fun N => 1 - Cr * exp (-N * (1 - Cr))) (𝓝[≠] 0) (𝓝 (1 - Cr)) := by
    have h : Tendsto (fun N => 1 - Cr * exp (-N * (1 - Cr))) (𝓝 0)
        (𝓝 (1 - Cr * exp (-0 * (1 - Cr)))) := (Continuous.tendsto (by fun_prop) 0)
    simpa using h.mono_left nhdsWithin_le_nhds
  have hq := hs.div hden h1
  rw [div_self h1] at hq
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with N hN
  simp only [Pi.div_apply, effectivenessCF, sub_zero]
  rw [div_div, div_div, mul_comm N]

/-- **Large number of transfer units:** `ε → 1` as `NTU → ∞` (`0 ≤ C_r < 1`). -/
theorem tendsto_effectiveness_large (Cr : ℝ) (hCr : Cr < 1) :
    Tendsto (fun N => effectivenessCF N Cr) atTop (𝓝 1) := by
  have he : Tendsto (fun N : ℝ => exp (-N * (1 - Cr))) atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℝ => -N * (1 - Cr)) atTop atBot := by
      have := tendsto_id.atTop_mul_const (sub_pos.mpr hCr)
      simpa [neg_mul] using this
    exact tendsto_exp_atBot.comp h
  have h := (he.const_sub 1).div (((he.const_mul Cr).const_sub 1)) (by simp)
  simp only [sub_zero, mul_zero, div_one] at h
  refine h.congr fun N => ?_
  simp only [Pi.div_apply, effectivenessCF]

end Stoodfast.Physics.Thermo

end

#print axioms Stoodfast.Physics.Thermo.exp_profile_unique
#print axioms Stoodfast.Physics.Thermo.mean_exp_eq_lmtd
#print axioms Stoodfast.Physics.Thermo.tendsto_lmtd_balanced
#print axioms Stoodfast.Physics.Thermo.tendsto_lmtd_pinched
#print axioms Stoodfast.Physics.Thermo.tendsto_effectiveness_small
#print axioms Stoodfast.Physics.Thermo.tendsto_effectiveness_large
