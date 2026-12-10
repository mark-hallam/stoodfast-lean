/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · fluids · Prandtl–Meyer expansion angle

**The formula.** For a perfect gas with `γ > 1`, the Prandtl–Meyer function is

  `ν(M) = √((γ + 1)/(γ − 1)) · arctan √((γ − 1)/(γ + 1) · (M² − 1)) − arctan √(M² − 1)`,

the angle through which a sonic stream must turn in a simple (isentropic) expansion to reach
Mach number `M ≥ 1`.

**The model.** Across a simple centred expansion wave the flow angle and Mach number obey
`dν = √(M² − 1) / (1 + (γ − 1)M²/2) · dM/M`, with `ν(1) = 0`
(J. D. Anderson, *Modern Compressible Flow*, 3rd ed., 2003, §4.14, eqs. 4.35 and 4.44;
H. W. Liepmann and A. Roshko, *Elements of Gasdynamics*, 1957, §4.9; numbers to check). This
differential relation is taken as the definition (its derivation from the isentropic relations
and the geometry of Mach waves is not formalised here).

## Main results

* `pm_hasDerivAt`: the spec expression satisfies the model equation at every `M > 1`.
* `pm_one`: `ν(1) = 0`.
* `pm_continuousOn`: `ν` is continuous on `[1, ∞)`.
* `pm_unique` (solves the model): any function continuous on `[1, ∞)`, vanishing at `M = 1` and
  satisfying the model equation for `M > 1` equals the spec expression on `[1, ∞)`.
* `pm_hypersonic` (limit): `ν(M) → (π/2)(√((γ + 1)/(γ − 1)) − 1)` as `M → ∞`.

## Not proved

The weakly supersonic limit `ν ≈ 2/(3(γ + 1)) (M² − 1)^{3/2}` (needs a
third-order expansion of `arctan`).
-/

noncomputable section

namespace Stoodfast.Fields.Fluids.Supersonic

open Real Set Filter Topology

/-- Spec `prandtl-meyer-expansion-angle`. -/
def prandtlMeyer (M γ : ℝ) : ℝ :=
  sqrt ((γ + 1) / (γ - 1)) * arctan (sqrt ((γ - 1) / (γ + 1) * (M ^ 2 - 1))) -
    arctan (sqrt (M ^ 2 - 1))

/-- The model equation's right-hand side `√(M² − 1)/(M (1 + (γ − 1)M²/2))`. -/
def pmRate (M γ : ℝ) : ℝ := sqrt (M ^ 2 - 1) / (M * (1 + (γ - 1) / 2 * M ^ 2))

/-- For `γ > 1` and `M > 1` the Prandtl–Meyer function satisfies the model equation
`dν/dM = √(M² − 1)/(M (1 + (γ − 1)M²/2))`. -/
theorem pm_hasDerivAt {γ M : ℝ} (hγ : 1 < γ) (hM : 1 < M) :
    HasDerivAt (fun M => prandtlMeyer M γ) (pmRate M γ) M := by
  have hγ1 : 0 < γ - 1 := by linarith
  have hγ2 : 0 < γ + 1 := by linarith
  set c := (γ - 1) / (γ + 1) with hc
  have hc0 : 0 < c := div_pos hγ1 hγ2
  have hM0 : 0 < M := by linarith
  have hu : 0 < M ^ 2 - 1 := by nlinarith
  set S := sqrt (M ^ 2 - 1) with hS
  have hS0 : 0 < S := sqrt_pos.2 hu
  have hS2 : S ^ 2 = M ^ 2 - 1 := sq_sqrt hu.le
  set A := sqrt c with hA
  have hA0 : 0 < A := sqrt_pos.2 hc0
  have hA2 : A ^ 2 = c := sq_sqrt hc0.le
  have hsq : HasDerivAt (fun M : ℝ => M ^ 2 - 1) (2 * M) M := by
    simpa using (hasDerivAt_pow 2 M).sub_const 1
  -- inner square roots
  have hs1 : HasDerivAt (fun M : ℝ => sqrt (M ^ 2 - 1)) (2 * M / (2 * S)) M :=
    hsq.sqrt hu.ne'
  have hq : HasDerivAt (fun M : ℝ => c * (M ^ 2 - 1)) (c * (2 * M)) M := hsq.const_mul c
  have hqpos : 0 < c * (M ^ 2 - 1) := mul_pos hc0 hu
  have hsq2 : sqrt (c * (M ^ 2 - 1)) = A * S := sqrt_mul hc0.le _
  have hs2 : HasDerivAt (fun M : ℝ => sqrt (c * (M ^ 2 - 1))) (c * (2 * M) / (2 * (A * S))) M := by
    have := hq.sqrt hqpos.ne'
    rwa [hsq2] at this
  have ha1 := (hasDerivAt_arctan (sqrt (c * (M ^ 2 - 1)))).comp M hs2
  have ha2 := (hasDerivAt_arctan (sqrt (M ^ 2 - 1))).comp M hs1
  have hroot : sqrt ((γ + 1) / (γ - 1)) = 1 / A := by
    rw [hA, hc, one_div, ← sqrt_inv, inv_div]
  have := (ha1.const_mul (sqrt ((γ + 1) / (γ - 1)))).sub ha2
  refine this.congr_deriv ?_
  rw [hroot, hsq2, ← hS, hS2]
  rw [mul_pow, hA2, hS2]
  unfold pmRate
  rw [← hS]
  have h1 : 1 + c * (M ^ 2 - 1) = (2 + (γ - 1) * M ^ 2) / (γ + 1) := by
    rw [hc]; field_simp; ring
  rw [h1]
  have h2 : (1 : ℝ) + (M ^ 2 - 1) = M ^ 2 := by ring
  rw [h2]
  have h3 : 0 < 2 + (γ - 1) * M ^ 2 := by positivity
  rw [hc]
  field_simp
  rw [hA2, hc]
  field_simp
  linear_combination (-2) * hS2

/-- `ν(1) = 0`: a sonic stream has not turned. -/
theorem pm_one (γ : ℝ) : prandtlMeyer 1 γ = 0 := by simp [prandtlMeyer]

/-- The Prandtl–Meyer function is continuous on `[1, ∞)`. -/
theorem pm_continuousOn (γ : ℝ) : ContinuousOn (fun M => prandtlMeyer M γ) (Ici 1) := by
  apply Continuous.continuousOn
  unfold prandtlMeyer
  fun_prop

/-- **Solves the model (uniqueness).** -/
theorem pm_unique {γ : ℝ} (hγ : 1 < γ) {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 1)) (h1 : f 1 = 0)
    (hd : ∀ M, 1 < M → HasDerivAt f (pmRate M γ) M) : ∀ M, 1 ≤ M → f M = prandtlMeyer M γ := by
  intro M hM
  rcases eq_or_lt_of_le hM with h | h
  · subst h; rw [h1, pm_one]
  · set F := fun M => f M - prandtlMeyer M γ
    have hFc : ContinuousOn F (Icc 1 M) :=
      (hc.sub (pm_continuousOn γ)).mono Icc_subset_Ici_self
    obtain ⟨c, hcI, hc'⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) h hFc
      (fun x hx => by
        have := (hd x hx.1).sub (pm_hasDerivAt hγ hx.1)
        rwa [sub_self] at this)
    have hF1 : F 1 = 0 := by simp [F, h1, pm_one]
    rw [hF1, sub_zero] at hc'
    have : F M = 0 := by
      have := hc'.symm
      rwa [div_eq_zero_iff, or_iff_left (sub_ne_zero.2 h.ne')] at this
    simp only [F] at this
    linarith

/-- **Hypersonic limit.** `ν(M) → (π/2)(√((γ + 1)/(γ − 1)) − 1)` as `M → ∞`. -/
theorem pm_hypersonic {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (fun M => prandtlMeyer M γ) atTop (𝓝 (π / 2 * (sqrt ((γ + 1) / (γ - 1)) - 1))) := by
  have hc0 : 0 < (γ - 1) / (γ + 1) := div_pos (by linarith) (by linarith)
  have hsq : Tendsto (fun M : ℝ => M ^ 2 - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) (tendsto_pow_atTop two_ne_zero) |>.congr
      (fun M => by ring)
  have harc : Tendsto arctan atTop (𝓝 (π / 2)) := tendsto_arctan_atTop.mono_right
    nhdsWithin_le_nhds
  have t1 := harc.comp (tendsto_sqrt_atTop.comp (hsq.const_mul_atTop hc0))
  have t2 := harc.comp (tendsto_sqrt_atTop.comp hsq)
  have := (t1.const_mul (sqrt ((γ + 1) / (γ - 1)))).sub t2
  rw [show π / 2 * (sqrt ((γ + 1) / (γ - 1)) - 1) =
    sqrt ((γ + 1) / (γ - 1)) * (π / 2) - π / 2 by ring]
  refine Tendsto.congr (fun M => ?_) this
  simp only [Function.comp, prandtlMeyer]

end Stoodfast.Fields.Fluids.Supersonic

end

#print axioms Stoodfast.Fields.Fluids.Supersonic.pm_hasDerivAt
#print axioms Stoodfast.Fields.Fluids.Supersonic.pm_unique
#print axioms Stoodfast.Fields.Fluids.Supersonic.pm_hypersonic
