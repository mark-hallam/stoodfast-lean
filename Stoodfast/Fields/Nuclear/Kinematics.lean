/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · nuclear · relativistic threshold of an endothermic reaction

**Model.** A projectile of mass `m_a` and kinetic energy `T` hits a target of mass `m_A` at
rest. The invariant `s = (m_a² + m_A²) c⁴ + 2 (T + m_a c²) m_A c²` must at least equal
`(Σ m_f)² c⁴`, with `Σ m_f = m_a + m_A + Δm` (`Δm > 0` the mass deficit, `Q = −Δm c²`)
(standard special-relativistic kinematics: e.g. D. Griffiths, *Introduction to Elementary
Particles*, 2nd ed., ch. 3, to check). The threshold is the `T` with equality.

## Main results

No `sorry`, no new axioms.
* `threshold_invariant`: the spec's `T = c² Δm (2(m_a + m_A) + Δm)/(2 m_A)` solves the
  invariant-mass condition (derived from the invariant).
* `threshold_unique`: it is the only solution of that condition.
* `threshold_nonrel`: `T/(Δm c²(1 + m_a/m_A)) → 1` as `Δm → 0⁺` (classical law
  `T = −Q(1 + m_a/m_A)`).
* `threshold_heavy_target`: `T/(Δm c²) → 1` as `m_A → ∞` (no recoil).
* `threshold_heavy_products`: `T/((m_a + m_A + Δm)² c²/(2 m_A)) → 1` as `Δm → ∞`
  (particle-production regime).

## Not proved

That `s` is Lorentz invariant (taken from special relativity).
-/

noncomputable section

namespace Stoodfast.Fields.Nuclear.Kinematics

open Filter Topology

/-- The spec's threshold kinetic energy `c² Δm (2(m_a + m_A) + Δm)/(2 m_A)`. -/
def threshold (c ma mA dm : ℝ) : ℝ := c ^ 2 * dm * (2 * (ma + mA) + dm) / (2 * mA)

/-- The invariant mass squared (times `c⁴`) of projectile + target at lab kinetic energy `T`. -/
def invariantS (c ma mA T : ℝ) : ℝ := (ma ^ 2 + mA ^ 2) * c ^ 4 + 2 * (T + ma * c ^ 2) * mA * c ^ 2

/-- The spec's threshold `T` makes the invariant `s` equal to `(m_a + m_A + Δm)² c⁴`. -/
theorem threshold_invariant {c ma mA dm : ℝ} (hc : c ≠ 0) (hA : mA ≠ 0) :
    invariantS c ma mA (threshold c ma mA dm) = (ma + mA + dm) ^ 2 * c ^ 4 := by
  unfold invariantS threshold
  field_simp
  ring

/-- Uniqueness: any `T` with `s = (m_a + m_A + Δm)² c⁴` is the spec's threshold. -/
theorem threshold_unique {c ma mA dm T : ℝ} (hc : c ≠ 0) (hA : mA ≠ 0)
    (h : invariantS c ma mA T = (ma + mA + dm) ^ 2 * c ^ 4) : T = threshold c ma mA dm := by
  have h2 := threshold_invariant (ma := ma) (dm := dm) hc hA
  unfold invariantS at h h2
  have hc4 : 2 * mA * c ^ 2 ≠ 0 := by positivity
  have : 2 * mA * c ^ 2 * (T - threshold c ma mA dm) = 0 := by linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hc4
  · linarith

/-- Nonrelativistic limit (spec `limits[0]`). -/
theorem threshold_nonrel {c ma mA : ℝ} (hc : c ≠ 0) (ha : 0 < ma) (hA : 0 < mA) :
    Tendsto (fun dm => threshold c ma mA dm / (dm * c ^ 2 * (1 + ma / mA))) (𝓝[≠] 0) (𝓝 1) := by
  have h : Tendsto (fun dm : ℝ => (2 * (ma + mA) + dm) / (2 * (ma + mA))) (𝓝 0)
      (𝓝 ((2 * (ma + mA) + 0) / (2 * (ma + mA)))) :=
    ((continuous_const.add continuous_id).div_const _).tendsto 0
  rw [add_zero, div_self (by positivity)] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with dm (hd : dm ≠ 0)
  unfold threshold
  field_simp
  ring

/-- Infinitely heavy target (spec `limits[1]`). -/
theorem threshold_heavy_target {c ma dm : ℝ} (hc : c ≠ 0) (hd : dm ≠ 0) :
    Tendsto (fun mA => threshold c ma mA dm / (dm * c ^ 2)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun mA : ℝ => (2 * ma + dm) / (2 * mA)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  have := h1.const_add 1
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with mA hA
  unfold threshold
  field_simp
  ring

/-- Heavy products on a light fixed target (spec `limits[2]`). -/
theorem threshold_heavy_products {c ma mA : ℝ} (hc : c ≠ 0) (ha : 0 ≤ ma) (hA : 0 < mA) :
    Tendsto (fun dm => threshold c ma mA dm / ((ma + mA + dm) ^ 2 * c ^ 2 / (2 * mA))) atTop
      (𝓝 1) := by
  set M := ma + mA
  have h1 : Tendsto (fun dm : ℝ => M / (M + dm)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
  have := (h1.pow 2).const_sub 1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with dm hd
  have hM : 0 < M + dm := by positivity
  unfold threshold
  field_simp
  ring

end Stoodfast.Fields.Nuclear.Kinematics

#print axioms Stoodfast.Fields.Nuclear.Kinematics.threshold_invariant
#print axioms Stoodfast.Fields.Nuclear.Kinematics.threshold_unique
#print axioms Stoodfast.Fields.Nuclear.Kinematics.threshold_nonrel
#print axioms Stoodfast.Fields.Nuclear.Kinematics.threshold_heavy_target
#print axioms Stoodfast.Fields.Nuclear.Kinematics.threshold_heavy_products
