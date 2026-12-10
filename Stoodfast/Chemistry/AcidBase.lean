/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Kinetics.MassAction

/-!
# Chemistry layer · acid–base equilibria: Ostwald dilution law and the pH of a dilute strong acid

## Ostwald dilution law (weak acid `HA ⇌ H⁺ + A⁻`)
At analytical concentration `c` and degree of dissociation `α`, the mass balances give
`[H⁺] = [A⁻] = c α` and `[HA] = c (1 − α)`. Equilibrium of the forward and reverse elementary
steps (detailed balance, `Physics/Kinetics/Reversible.lean`) with `K_a = k_f / k_r` gives
`K_a = c α² / (1 − α)` (W. Ostwald, *Z. Phys. Chem.* 2 (1888) 36). The spec's

  `α = 2 K_a / (K_a + √(K_a² + 4 K_a c))`

is proved to be the **unique** root in `(0, 1)`.

## pH of a dilute strong acid
A fully dissociated monoprotic acid at formal concentration `c` (relative to `c° = 1 mol/L`):
charge balance `[H⁺] = c + [OH⁻]` and water autoionisation `[H⁺][OH⁻] = K_w` give
`[H⁺] = (c + √(c² + 4K_w))/2` as the **unique** positive solution, so
`pH = −log₁₀ [H⁺] = −ln((c + √(c² + 4K_w))/2)/ln 10`.
Source: D. C. Harris, *Quantitative Chemical Analysis*, 9th ed. (Freeman, 2016), ch. 8
("systematic treatment of equilibrium"; the strong-acid example) (section to check).

## Main results

* `ostwald_from_detailed_balance`: detailed balance gives `K_a = c α² / (1 − α)`.
* `ostwald_root`: the spec's `α` lies in `(0, 1)` and solves the Ostwald law.
* `ostwald_unique`: it is the only root in `(0, 1)` (`spec_ostwald_unique`: the same, spelled
  out with the spec's expression).
* `spec_ostwald_complete_dissociation`: `α → 1` as `c → 0⁺`.
* `spec_ostwald_weak_limit`: `α / √(K_a/c) → 1` as `c → ∞`.
* `strongAcid_unique`: `[H⁺] = (c + √(c² + 4K_w))/2` is the unique positive solution.
* `spec_strong_acid_ph`: the spec's pH formula.
* `spec_strong_acid_concentrated`: `pH → −log₁₀ c` as `K_w → 0⁺`.
* `spec_strong_acid_neutral`: `pH → −log₁₀ K_w / 2` as `c → 0⁺`.

## Assumptions

Ideal-dilute solutions (activities equal to concentrations relative to `c°`), the stated mass
and charge balances, complete dissociation of the strong acid.

## Not proved

Activity corrections (Debye–Hückel), polyprotic acids.
-/

noncomputable section

namespace Stoodfast.Chemistry.AcidBase

open Real Filter Topology Stoodfast.Physics.Kinetics

/-! ## Ostwald dilution law -/

/-- **Ostwald dilution law from detailed balance.** If the forward step `HA → H⁺ + A⁻` (rate
`k_f [HA]`) and the reverse step `H⁺ + A⁻ → HA` (rate `k_r [H⁺][A⁻]`) balance, with
`[H⁺] = [A⁻] = c α`, `[HA] = c (1 − α)`, then `K_a = k_f/k_r = c α² /(1 − α)`. -/
theorem ostwald_from_detailed_balance {kf kr c α : ℝ} (hr : kr ≠ 0) (hc : c ≠ 0) (hα : α ≠ 1)
    (hbal : massActionRate kf [c * (1 - α)] = massActionRate kr [c * α, c * α]) :
    kf / kr = c * α ^ 2 / (1 - α) := by
  simp only [massActionRate_one, massActionRate_two] at hbal
  have h1 : (1 - α) ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  rw [div_eq_div_iff hr h1]
  apply mul_left_cancel₀ hc
  linear_combination hbal

/-- The spec's degree of dissociation `α = 2K/(K + √(K² + 4Kc))`. -/
def ostwaldAlpha (Ka c : ℝ) : ℝ := 2 * Ka / (Ka + sqrt (Ka ^ 2 + 4 * Ka * c))

/-- For `K_a, c > 0`, `K_a < √(K_a² + 4 K_a c)`. -/
theorem ostwald_sqrt_gt {Ka c : ℝ} (hK : 0 < Ka) (hc : 0 < c) :
    Ka < sqrt (Ka ^ 2 + 4 * Ka * c) := by
  rw [lt_sqrt hK.le]; nlinarith

/-- **The spec's α is a root in `(0, 1)`** of `K_a = c α²/(1 − α)`. -/
theorem ostwald_root {Ka c : ℝ} (hK : 0 < Ka) (hc : 0 < c) :
    0 < ostwaldAlpha Ka c ∧ ostwaldAlpha Ka c < 1 ∧
      Ka = c * ostwaldAlpha Ka c ^ 2 / (1 - ostwaldAlpha Ka c) := by
  have hs := ostwald_sqrt_gt hK hc
  have hs2 := sq_sqrt (show 0 ≤ Ka ^ 2 + 4 * Ka * c by positivity)
  have hden : 0 < Ka + sqrt (Ka ^ 2 + 4 * Ka * c) := by linarith
  have hlt : ostwaldAlpha Ka c < 1 := by
    unfold ostwaldAlpha; rw [div_lt_one hden]; linarith
  refine ⟨by unfold ostwaldAlpha; positivity, hlt, ?_⟩
  have h1 : 1 - ostwaldAlpha Ka c ≠ 0 := by linarith
  rw [eq_div_iff h1]
  unfold ostwaldAlpha
  generalize sqrt (Ka ^ 2 + 4 * Ka * c) = S at *
  field_simp
  linear_combination hs2

/-- **Uniqueness.** The spec's α is the only `α ∈ (0, 1)` with `K_a = c α²/(1 − α)`. -/
theorem ostwald_unique {Ka c α : ℝ} (hK : 0 < Ka) (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1)
    (h : Ka = c * α ^ 2 / (1 - α)) : α = ostwaldAlpha Ka c := by
  obtain ⟨h0, h1, hroot⟩ := ostwald_root hK hc
  set β := ostwaldAlpha Ka c
  have e1 : Ka * (1 - α) = c * α ^ 2 := by
    rw [h]; field_simp [show (1 - α) ≠ 0 by linarith]
  have e2 : Ka * (1 - β) = c * β ^ 2 := by
    rw [hroot]; field_simp [show (1 - β) ≠ 0 by linarith]
  have : (α - β) * (c * (α + β) + Ka) = 0 := by linear_combination e2 - e1
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · nlinarith

/-- **The spec's exact expression** is the unique degree of dissociation in `(0, 1)`. -/
theorem spec_ostwald_unique {Ka c α : ℝ} (hK : 0 < Ka) (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1)
    (h : Ka = c * α ^ 2 / (1 - α)) : α = 2 * Ka / (Ka + sqrt (Ka ^ 2 + 4 * Ka * c)) :=
  ostwald_unique hK hc hα0 hα1 h

/-- **Complete dissociation at extreme dilution**: `α → 1` as `c → 0⁺`. -/
theorem spec_ostwald_complete_dissociation {Ka : ℝ} (hK : 0 < Ka) :
    Tendsto (fun c => 2 * Ka / (Ka + sqrt (Ka ^ 2 + 4 * Ka * c))) (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousAt (fun c => 2 * Ka / (Ka + sqrt (Ka ^ 2 + 4 * Ka * c))) 0 := by
    have hD : Continuous (fun c : ℝ => Ka + sqrt (Ka ^ 2 + 4 * Ka * c)) := by fun_prop
    have hne : Ka + sqrt (Ka ^ 2 + 4 * Ka * 0) ≠ 0 := by
      rw [mul_zero, add_zero, sqrt_sq hK.le]; linarith
    exact continuousAt_const.div hD.continuousAt hne
  have hv : (fun c => 2 * Ka / (Ka + sqrt (Ka ^ 2 + 4 * Ka * c))) 0 = 1 := by
    simp only [mul_zero, add_zero, sqrt_sq hK.le]
    field_simp; ring
  rw [← hv]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- **Weak-electrolyte limit**: `α / √(K_a/c) → 1` as `c → ∞`. -/
theorem spec_ostwald_weak_limit {Ka : ℝ} (hK : 0 < Ka) :
    Tendsto (fun c => 2 * Ka / (Ka + sqrt (Ka ^ 2 + 4 * Ka * c)) / sqrt (Ka / c)) atTop
      (𝓝 1) := by
  have hg : Tendsto (fun c : ℝ => 2 * sqrt Ka / (Ka * (sqrt c)⁻¹ + sqrt (Ka ^ 2 * c⁻¹ + 4 * Ka)))
      atTop (𝓝 (2 * sqrt Ka / (Ka * 0 + sqrt (Ka ^ 2 * 0 + 4 * Ka)))) := by
    apply tendsto_const_nhds.div
    · apply Tendsto.add
      · exact (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).const_mul _
      · exact (continuous_sqrt.tendsto _).comp
          ((tendsto_inv_atTop_zero.const_mul _).add_const _)
    · simp only [mul_zero, zero_add]; positivity
  have hv : 2 * sqrt Ka / (Ka * 0 + sqrt (Ka ^ 2 * 0 + 4 * Ka)) = 1 := by
    simp only [mul_zero, zero_add]
    rw [sqrt_mul' _ hK.le, show sqrt 4 = 2 by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    field_simp
  rw [hv] at hg
  refine hg.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with c hc
  have hsc := sqrt_pos.mpr hc
  have hsK := sqrt_pos.mpr hK
  have e1 : sqrt (Ka ^ 2 + 4 * Ka * c) = sqrt c * sqrt (Ka ^ 2 * c⁻¹ + 4 * Ka) := by
    rw [← sqrt_mul hc.le]; congr 1; field_simp
  rw [e1, sqrt_div' _ hc.le]
  field_simp
  rw [sq_sqrt hK.le]

/-! ## pH of a dilute strong acid -/

/-- The hydrogen-ion concentration `(c + √(c² + 4K_w))/2`. -/
def hStrong (c Kw : ℝ) : ℝ := (c + sqrt (c ^ 2 + 4 * Kw)) / 2

/-- The hydrogen-ion concentration `(c + √(c² + 4K_w))/2` is positive when `K_w > 0`. -/
theorem hStrong_pos {c Kw : ℝ} (hKw : 0 < Kw) : 0 < hStrong c Kw := by
  unfold hStrong
  have : |c| < sqrt (c ^ 2 + 4 * Kw) := by
    rw [← sqrt_sq_eq_abs]; exact sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have := neg_abs_le c
  linarith

/-- **Charge balance + water autoionisation have exactly one positive solution**:
if `h > 0`, `oh > 0`, `h = c + oh` and `h · oh = K_w`, then `h = (c + √(c² + 4K_w))/2`. -/
theorem strongAcid_unique {c Kw h oh : ℝ} (hKw : 0 < Kw) (hh : 0 < h) (hoh : 0 < oh)
    (hcharge : h = c + oh) (hwater : h * oh = Kw) : h = hStrong c Kw := by
  have hs2 := sq_sqrt (show 0 ≤ c ^ 2 + 4 * Kw by positivity)
  have hq : h ^ 2 - c * h - Kw = 0 := by rw [← hwater, hcharge]; ring
  set s := sqrt (c ^ 2 + 4 * Kw)
  have hspos : 0 ≤ s := sqrt_nonneg _
  have : (h - (c + s) / 2) * (h - (c - s) / 2) = 0 := by linear_combination hq - hs2 / 4
  rcases mul_eq_zero.mp this with h1 | h1
  · unfold hStrong; linarith
  · -- the other root `(c − s)/2` is not positive
    have : |c| ≤ s := by rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (by linarith)
    have := le_abs_self c
    linarith

/-- The hydrogen-ion concentration solves both balances (with `[OH⁻] = h − c`). -/
theorem strongAcid_solves {c Kw : ℝ} (hKw : 0 < Kw) :
    hStrong c Kw * (hStrong c Kw - c) = Kw ∧ 0 < hStrong c Kw - c := by
  have hs2 := sq_sqrt (show 0 ≤ c ^ 2 + 4 * Kw by positivity)
  have hlt : c < sqrt (c ^ 2 + 4 * Kw) := by
    have : |c| < sqrt (c ^ 2 + 4 * Kw) := by
      rw [← sqrt_sq_eq_abs]; exact sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    linarith [le_abs_self c]
  constructor
  · unfold hStrong; linear_combination hs2 / 4
  · unfold hStrong; linarith

/-- **The spec's pH, derived**: for any positive solution of the charge balance and water
autoionisation, `pH = −log₁₀ [H⁺] = −ln((c + √(c² + 4K_w))/2)/ln 10`. -/
theorem spec_strong_acid_ph {c Kw h oh : ℝ} (hKw : 0 < Kw) (hh : 0 < h) (hoh : 0 < oh)
    (hcharge : h = c + oh) (hwater : h * oh = Kw) :
    -logb 10 h = -log ((c + sqrt (c ^ 2 + 4 * Kw)) / 2) / log 10 := by
  rw [strongAcid_unique hKw hh hoh hcharge hwater, hStrong, logb, neg_div]

/-- **Concentrated acid**: `pH → −log₁₀ c` as `K_w → 0⁺` (for `c > 0`). -/
theorem spec_strong_acid_concentrated {c : ℝ} (hc : 0 < c) :
    Tendsto (fun Kw => -log ((c + sqrt (c ^ 2 + 4 * Kw)) / 2) / log 10) (𝓝[>] 0)
      (𝓝 (-log c / log 10)) := by
  have hcont : ContinuousAt (fun Kw => -log ((c + sqrt (c ^ 2 + 4 * Kw)) / 2) / log 10) 0 := by
    apply ContinuousAt.div_const
    apply ContinuousAt.neg
    apply ContinuousAt.log (by fun_prop)
    simp only [mul_zero, add_zero, sqrt_sq hc.le]; linarith
  have hv : (fun Kw => -log ((c + sqrt (c ^ 2 + 4 * Kw)) / 2) / log 10) 0 = -log c / log 10 := by
    simp only [mul_zero, add_zero, sqrt_sq hc.le]; ring_nf
  rw [← hv]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- **Infinite dilution**: `pH → −log₁₀ K_w / 2` (neutral water) as `c → 0⁺`. -/
theorem spec_strong_acid_neutral {Kw : ℝ} (hKw : 0 < Kw) :
    Tendsto (fun c => -log ((c + sqrt (c ^ 2 + 4 * Kw)) / 2) / log 10) (𝓝[>] 0)
      (𝓝 (-log Kw / (2 * log 10))) := by
  have hcont : ContinuousAt (fun c => -log ((c + sqrt (c ^ 2 + 4 * Kw)) / 2) / log 10) 0 := by
    apply ContinuousAt.div_const
    apply ContinuousAt.neg
    apply ContinuousAt.log (by fun_prop)
    have : 0 < sqrt ((0:ℝ) ^ 2 + 4 * Kw) := sqrt_pos.mpr (by positivity)
    positivity
  have hv : (fun c => -log ((c + sqrt (c ^ 2 + 4 * Kw)) / 2) / log 10) 0 =
      -log Kw / (2 * log 10) := by
    simp only
    rw [show ((0:ℝ) + sqrt (0 ^ 2 + 4 * Kw)) / 2 = sqrt Kw by
      rw [show (0:ℝ) ^ 2 + 4 * Kw = 2 ^ 2 * Kw by ring, sqrt_mul' _ hKw.le,
        sqrt_sq (by norm_num)]; ring]
    rw [log_sqrt hKw.le]
    ring
  rw [← hv]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

end Stoodfast.Chemistry.AcidBase

end

#print axioms Stoodfast.Chemistry.AcidBase.ostwald_from_detailed_balance
#print axioms Stoodfast.Chemistry.AcidBase.ostwald_root
#print axioms Stoodfast.Chemistry.AcidBase.ostwald_unique
#print axioms Stoodfast.Chemistry.AcidBase.spec_ostwald_unique
#print axioms Stoodfast.Chemistry.AcidBase.spec_ostwald_complete_dissociation
#print axioms Stoodfast.Chemistry.AcidBase.spec_ostwald_weak_limit
#print axioms Stoodfast.Chemistry.AcidBase.strongAcid_unique
#print axioms Stoodfast.Chemistry.AcidBase.spec_strong_acid_ph
#print axioms Stoodfast.Chemistry.AcidBase.spec_strong_acid_concentrated
#print axioms Stoodfast.Chemistry.AcidBase.spec_strong_acid_neutral
