/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Chemistry.AcidBase

/-!
# Biochemistry layer · buffers: the Henderson–Hasselbalch equation

A weak acid dissociates in one reversible step `HA ⇌ H⁺ + A⁻` (forward rate constant `k_f`,
reverse `k_r`). At equilibrium the forward and reverse mass-action rates balance
(detailed balance, `Stoodfast/Physics/Kinetics/Reversible.lean`):
`k_f [HA] = k_r [H⁺][A⁻]`, so the acid dissociation constant is
`K_a = k_f / k_r = [H⁺][A⁻]/[HA]`. Taking `−log₁₀` gives the **Henderson–Hasselbalch
equation**

  `pH = pK_a + log₁₀([A⁻]/[HA])`,

and the fraction of the acid in the base form, `[A⁻]/([HA] + [A⁻]) = 1/(1 + 10^{pK_a − pH})`.

## Main results

* `Ka_of_balance`: `k_f/k_r = [H⁺][A⁻]/[HA]` from balanced mass-action rates.
* `henderson_hasselbalch`: the equation above, from the same balance.
* `fraction_base`: `[A⁻]/([HA] + [A⁻]) = 1/(1 + 10^{pK_a − pH})`.
* `half_at_pKa`: `pH = pK_a` exactly when `[A⁻] = [HA]`.
* `hh_weak_acid`: for a weak acid alone at analytical concentration `c` and degree of
  dissociation `α` (reusing the chemistry layer's `ostwald_from_detailed_balance`),
  `pH = pK_a + log₁₀(α/(1 − α))`.

## Assumptions

Ideal-dilute solution: activities equal concentrations relative to the
standard concentration `c° = 1 mol/L` (so all `log₁₀` arguments are dimensionless numbers);
the dissociation step obeys mass action; equilibrium (balanced rates).

## Not proved

Activity corrections (Debye–Hückel); that `[HA]` and `[A⁻]` equal the
amounts of acid and salt added (the usual buffer approximation, which neglects water
autoionisation and acid dissociation shifts).

## References

* L. J. Henderson, *Am. J. Physiol.* 21, 173 (1908); K. A. Hasselbalch, *Biochem. Z.* 78, 112
  (1917).
* D. C. Harris, *Quantitative Chemical Analysis*, 9th ed. (Freeman, 2016), ch. 9 (buffers;
  the Henderson–Hasselbalch equation) (chapter to check).
* J. M. Berg, J. L. Tymoczko, G. J. Gatto and L. Stryer, *Biochemistry*, 8th ed.
  (W. H. Freeman, 2015), section 1.3 (to check).
-/

noncomputable section

namespace Stoodfast.Biochemistry

open Real Stoodfast.Physics.Kinetics

/-- `pH = −log₁₀ [H⁺]` (concentration relative to `c° = 1 mol/L`). -/
def pH (H : ℝ) : ℝ := -logb 10 H

/-- `pK_a = −log₁₀ K_a`. -/
def pKa (Ka : ℝ) : ℝ := -logb 10 Ka

/-- **Acid dissociation constant from detailed balance**: if `k_f [HA] = k_r [H⁺][A⁻]` then
`K_a = k_f / k_r = [H⁺][A⁻]/[HA]`. -/
theorem Ka_of_balance {kf kr H A HA : ℝ} (hr : kr ≠ 0) (hHA : HA ≠ 0)
    (hbal : massActionRate kf [HA] = massActionRate kr [H, A]) :
    kf / kr = H * A / HA := by
  simp only [massActionRate_one, massActionRate_two] at hbal
  rw [div_eq_div_iff hr hHA]
  linear_combination hbal

/-- **Henderson–Hasselbalch equation**, derived from balanced mass-action rates of
`HA ⇌ H⁺ + A⁻`: `pH = pK_a + log₁₀([A⁻]/[HA])` with `K_a = k_f/k_r`. -/
theorem henderson_hasselbalch {kf kr H A HA : ℝ} (hr : kr ≠ 0) (hH : 0 < H) (hA : 0 < A)
    (hHA : 0 < HA) (hbal : massActionRate kf [HA] = massActionRate kr [H, A]) :
    pH H = pKa (kf / kr) + logb 10 (A / HA) := by
  rw [Ka_of_balance hr hHA.ne' hbal, pH, pKa, logb_div (by positivity) hHA.ne',
    logb_div hA.ne' hHA.ne', logb_mul hH.ne' hA.ne']
  ring

/-- **Fraction in the base form**: if `pH = pK_a + log₁₀([A⁻]/[HA])` then
`[A⁻]/([HA] + [A⁻]) = 1/(1 + 10^{pK_a − pH})`. -/
theorem fraction_base {pH' pKa' A HA : ℝ} (hA : 0 < A) (hHA : 0 < HA)
    (hhh : pH' = pKa' + logb 10 (A / HA)) :
    A / (HA + A) = 1 / (1 + (10 : ℝ) ^ (pKa' - pH')) := by
  have h : (10 : ℝ) ^ (pKa' - pH') = HA / A := by
    rw [hhh, show pKa' - (pKa' + logb 10 (A / HA)) = -logb 10 (A / HA) by ring,
      rpow_neg (by norm_num), rpow_logb (by norm_num) (by norm_num) (by positivity), inv_div]
  rw [h]
  field_simp
  ring

/-- `pH = pK_a` exactly when the acid and base forms are equal. -/
theorem half_at_pKa {pKa' A HA : ℝ} (hA : 0 < A) (hHA : 0 < HA) :
    pKa' + logb 10 (A / HA) = pKa' ↔ A = HA := by
  constructor
  · intro h
    have h0 : logb 10 (A / HA) = 0 := by linarith
    rcases (logb_eq_zero.mp h0) with h | h | h | h | h | h
    · norm_num at h
    · norm_num at h
    · norm_num at h
    · exact absurd h (by positivity)
    · field_simp at h; linarith
    · have : 0 < A / HA := by positivity
      linarith
  · intro h; rw [h, div_self hHA.ne', logb_one, add_zero]

/-- **A weak acid alone** (reusing the chemistry layer's Ostwald balance): with
`[H⁺] = [A⁻] = c α` and `[HA] = c (1 − α)`, balanced rates give
`pH = pK_a + log₁₀(α/(1 − α))`. -/
theorem hh_weak_acid {kf kr c α : ℝ} (hr : kr ≠ 0) (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1)
    (hbal : massActionRate kf [c * (1 - α)] = massActionRate kr [c * α, c * α]) :
    pH (c * α) = pKa (kf / kr) + logb 10 (α / (1 - α)) := by
  have h := henderson_hasselbalch hr (by positivity) (by positivity)
    (mul_pos hc (by linarith)) hbal
  rw [h, mul_div_mul_left _ _ hc.ne']

/-- The same weak acid, through `Stoodfast.Chemistry.AcidBase`: the balance gives
`K_a = c α²/(1 − α)` (Ostwald), consistent with `K_a = [H⁺][A⁻]/[HA]`. -/
theorem weak_acid_Ka_consistent {kf kr c α : ℝ} (hr : kr ≠ 0) (hc : 0 < c) (hα1 : α < 1)
    (hbal : massActionRate kf [c * (1 - α)] = massActionRate kr [c * α, c * α]) :
    kf / kr = (c * α) * (c * α) / (c * (1 - α)) := by
  rw [Stoodfast.Chemistry.AcidBase.ostwald_from_detailed_balance hr hc.ne' (by linarith) hbal]
  have : (1 - α) ≠ 0 := by linarith
  field_simp

end Stoodfast.Biochemistry

end

#print axioms Stoodfast.Biochemistry.henderson_hasselbalch
#print axioms Stoodfast.Biochemistry.fraction_base
#print axioms Stoodfast.Biochemistry.half_at_pKa
#print axioms Stoodfast.Biochemistry.hh_weak_acid
#print axioms Stoodfast.Biochemistry.weak_acid_Ka_consistent
