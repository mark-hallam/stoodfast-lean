/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Physics layer · kinetics · forward-in-time uniqueness lemmas

Rate equations are posed for `t ≥ 0` (from the moment of mixing onwards). Many of them, for
example the second-order law `dA/dt = −k A B`, blow up backwards in time, so a solution on all
of `ℝ` need not exist, and uniqueness must be proved on `[0, ∞)` only. This file proves the two
lemmas the kinetics files use for that.

Source: T. H. Grönwall, *Ann. of Math.* 20 (1919) 292–296 (the inequality); any text on
ordinary differential equations, for example P. Hartman, *Ordinary Differential Equations*,
ch. III (to check).

## Main results

* `eq_zero_of_hasDerivAt_mul_Ici`: if `u' = g u` for `t ≥ 0`, with `g` continuous on
  `[0, ∞)` and `u 0 = 0`, then `u = 0` on `[0, ∞)` (Grönwall's inequality; Mathlib's
  `eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right`).
* `eq_of_hasDerivAt_zero_Ici`: a function with zero derivative at every `t ≥ 0` is constant
  on `[0, ∞)` (the mean value theorem).

## Assumptions

Only the lemmas' hypotheses.

## Not proved

Nothing about backward-in-time behaviour.
-/

noncomputable section

namespace Stoodfast.Physics.Kinetics

open Set

/-- **Uniqueness for a linear homogeneous equation, forward in time.** If `u' = g u` at every
`t ≥ 0`, `g` is continuous on `[0, ∞)` and `u 0 = 0`, then `u t = 0` for every `t ≥ 0`. -/
theorem eq_zero_of_hasDerivAt_mul_Ici {u g : ℝ → ℝ}
    (hu : ∀ t, 0 ≤ t → HasDerivAt u (g t * u t) t) (hg : ContinuousOn g (Ici 0))
    (h0 : u 0 = 0) : ∀ t, 0 ≤ t → u t = 0 := by
  intro t ht
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := t)).exists_bound_of_continuousOn
    (hg.mono Icc_subset_Ici_self)
  refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f' := fun s => g s * u s)
    (K := C) (a := 0) (b := t) ?_ ?_ h0 ?_ t ⟨ht, le_rfl⟩
  · intro s hs
    exact (hu s hs.1).continuousAt.continuousWithinAt
  · intro s hs
    exact (hu s hs.1).hasDerivWithinAt
  · intro s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC s (Ico_subset_Icc_self hs)) (norm_nonneg _)

/-- **Zero derivative forward in time means constant.** -/
theorem eq_of_hasDerivAt_zero_Ici {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ t → HasDerivAt f 0 t) :
    ∀ t, 0 ≤ t → f t = f 0 := by
  intro t ht
  have h := eq_zero_of_hasDerivAt_mul_Ici (u := fun s => f s - f 0) (g := fun _ => 0)
    (fun s hs => by simpa using (hf s hs).sub_const (f 0)) continuousOn_const (by simp) t ht
  simpa [sub_eq_zero] using h

end Stoodfast.Physics.Kinetics

end

#print axioms Stoodfast.Physics.Kinetics.eq_zero_of_hasDerivAt_mul_Ici
#print axioms Stoodfast.Physics.Kinetics.eq_of_hasDerivAt_zero_Ici
