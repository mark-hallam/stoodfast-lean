/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Kinetics.SecondOrder

/-!
# Chemistry layer · second-order kinetics with unequal starting concentrations

The fraction of the limiting reactant `A` converted by time `t` in the elementary step
`A + B → P` with `[A]₀ = A0 < [B]₀ = B0`:

  `X(t) = 1 − (B0 − A0) e^{−(B0 − A0) k t} / (B0 − A0 e^{−(B0 − A0) k t})`.

This file *derives* that expression from the law of mass action: it is `1 − A(t)/A0` for the
unique forward solution of `dA/dt = dB/dt = −k A B` (`Physics/Kinetics/SecondOrder.lean`,
where conservation `A0 − A = B0 − B` is itself derived from the rate equations).

Sources: Atkins' *Physical Chemistry*, 11th ed., Topic 17B (integrated second-order law for
`A + B → P`) (to check); A. V. Harcourt and W. Esson, *Phil. Trans. R. Soc.* 156 (1866) 193.

## Main results

* `spec_second_order_conversion`: every solution of the mass-action model has conversion equal
  to the spec's exact expression (existence: `secondOrder_solves`, in
  `Physics/Kinetics/SecondOrder.lean`).
* `spec_second_order_pseudo_first_order`: as `A0 → 0⁺` (B in large excess) the conversion
  tends to `1 − exp(−k B0 t)`, the pseudo-first-order law.
* `spec_second_order_initial_rate`: as `t → 0⁺`, `X(t) / (k B0 t) → 1` (initial-rate law).

## Assumptions

One elementary bimolecular step obeying mass action; `0 < A0 < B0`, `k > 0`.

## Not proved

Anything about non-elementary mechanisms.
-/

noncomputable section

namespace Stoodfast.Chemistry.SecondOrderKinetics

open Real Filter Topology Stoodfast.Physics.Kinetics

/-- The spec's exact expression (conversion of `A`), written as in the spec. -/
def conversion (k A0 B0 t : ℝ) : ℝ :=
  1 - (B0 - A0) * exp (-(B0 - A0) * k * t) / (B0 - A0 * exp (-(B0 - A0) * k * t))

/-- The spec's conversion is `1 − A(t)/A0` for the closed-form solution `soA`. -/
theorem conversion_eq_soA {k A0 B0 : ℝ} (hA : A0 ≠ 0) (t : ℝ) :
    conversion k A0 B0 t = 1 - soA k A0 B0 t / A0 := by
  have key : ∀ x y : ℝ, A0 * x / y / A0 = x / y := fun x y => by
    rw [mul_div_assoc, mul_div_cancel_left₀ _ hA]
  unfold conversion soA
  rw [mul_assoc A0, key]

/-- **Exact formula, derived.** For any solution of the mass-action model `A + B → P`,
the converted fraction `1 − A(t)/A0` equals the spec's expression. -/
theorem spec_second_order_conversion {k A0 B0 : ℝ} {A B : ℝ → ℝ} (hA0 : 0 < A0)
    (hAB : A0 < B0) (hk : 0 ≤ k) (h : SecondOrderAB k A0 B0 A B) (t : ℝ) (ht : 0 ≤ t) :
    1 - A t / A0 =
      1 - (B0 - A0) * exp (-(B0 - A0) * k * t) / (B0 - A0 * exp (-(B0 - A0) * k * t)) := by
  rw [(secondOrder_unique hA0.le hAB hk h t ht).1]
  exact (conversion_eq_soA hA0.ne' t).symm

/-- **Pseudo-first-order limit.** With `B` in large excess (`A0 → 0⁺`), the conversion
tends to `1 − exp(−k B0 t)`. -/
theorem spec_second_order_pseudo_first_order {k B0 t : ℝ} (hB : 0 < B0) :
    Tendsto (fun A0 => conversion k A0 B0 t) (𝓝[>] 0) (𝓝 (1 - exp (-k * B0 * t))) := by
  have hc : ContinuousAt (fun A0 => conversion k A0 B0 t) 0 := by
    have hN : Continuous (fun A0 : ℝ => (B0 - A0) * exp (-(B0 - A0) * k * t)) := by fun_prop
    have hD : Continuous (fun A0 : ℝ => B0 - A0 * exp (-(B0 - A0) * k * t)) := by fun_prop
    have h := continuousAt_const.sub (hN.continuousAt.div hD.continuousAt (by simp [hB.ne']))
      (x := (0:ℝ)) (f := fun _ : ℝ => (1:ℝ))
    exact h
  have hv : conversion k 0 B0 t = 1 - exp (-k * B0 * t) := by
    unfold conversion
    simp only [sub_zero, zero_mul]
    rw [mul_div_cancel_left₀ _ hB.ne']
    ring_nf
  rw [← hv]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- **Initial-rate limit.** `X(t)/(k B0 t) → 1` as `t → 0⁺`. -/
theorem spec_second_order_initial_rate {k A0 B0 : ℝ} (hk : 0 < k) (hA0 : 0 < A0)
    (hAB : A0 < B0) :
    Tendsto (fun t => conversion k A0 B0 t / (k * B0 * t)) (𝓝[>] 0) (𝓝 1) := by
  have hB : 0 < B0 := by linarith
  have hd0 : soDen k A0 B0 0 ≠ 0 := (soDen_pos hA0.le hAB hk.le le_rfl).ne'
  have hA := soA_hasDerivAt hd0
  have hX : HasDerivAt (fun t => conversion k A0 B0 t) (k * B0) 0 := by
    have h := (hA.div_const A0).const_sub 1
    have hfun : (fun t => conversion k A0 B0 t) = fun t => 1 - soA k A0 B0 t / A0 :=
      funext (conversion_eq_soA hA0.ne')
    rw [hfun]
    convert h using 1
    have hΔ : B0 - A0 ≠ 0 := by linarith
    simp only [massActionRate_two, soA, soB, mul_zero, exp_zero, mul_one]
    field_simp
  have h0 : conversion k A0 B0 0 = 0 := by
    have hΔ : B0 - A0 ≠ 0 := by linarith
    simp [conversion, div_self hΔ]
  have hs := hX.tendsto_slope_zero_right
  simp only [zero_add, h0, sub_zero, smul_eq_mul] at hs
  have hkb : k * B0 ≠ 0 := (mul_pos hk hB).ne'
  have := hs.div_const (k * B0)
  rw [div_self hkb] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := (ne_of_gt ht)
  field_simp

end Stoodfast.Chemistry.SecondOrderKinetics

end

#print axioms Stoodfast.Chemistry.SecondOrderKinetics.spec_second_order_conversion
#print axioms Stoodfast.Chemistry.SecondOrderKinetics.spec_second_order_pseudo_first_order
#print axioms Stoodfast.Chemistry.SecondOrderKinetics.spec_second_order_initial_rate
