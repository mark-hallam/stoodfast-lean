/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Kinetics.ForwardUniqueness

/-!
# Chemistry layer · Deal–Grove thermal oxidation of silicon

**Model.** Oxidant diffuses through the oxide (flux `D_eff (C* − C_i)/x`) and reacts at the
silicon interface (flux `k_s C_i`); in steady state the two fluxes agree and the oxide of
thickness `x` grows as

  `dx/dt = B / (A + 2 x)`,   `x(0) = x_i`,

with `A = 2 D_eff (1/k_s + 1/h)` and `B = 2 D_eff C*/N₁`. The spec's thickness

  `x(t) = A/2 · (√(1 + 4 B (t + τ)/A²) − 1)`,   `τ = (x_i² + A x_i)/B`,

is proved here to be the **unique** solution of this equation for `t ≥ 0`.

Source: B. E. Deal and A. S. Grove, "General relationship for the thermal oxidation of
silicon", *J. Appl. Phys.* 36 (1965) 3770–3778, eqs. (8)–(12) (equation numbers to check);
S. M. Sze and M.-K. Lee, *Semiconductor Devices*, 3rd ed. (Wiley, 2012), ch. 12 (to check).

## Main results

* `dealGrove_front_pos`: along any solution starting from `x_i ≥ 0`, `A + 2x(t) > 0` for all
  `t ≥ 0` (the growth rate never degenerates). Proved, not assumed: at the first time it could
  fail, the mean value theorem would force `A + 2x` to have *grown*.
* `dealGrove_solves`, `spec_deal_grove_unique`: the spec's formula solves the model and is its
  only solution (via the conserved quantity `x² + A x − B t`).
* `spec_deal_grove_parabolic`: `x(t)/√(B (t + τ)) → 1` as `t → ∞` (diffusion-limited law).
* `spec_deal_grove_linear`: with `τ = 0`, `x(t)/((B/A)(t + τ)) → 1` as `t → 0⁺`
  (reaction-limited law).

## Assumptions

The steady-state flux balance above, with constant `A > 0`, `B > 0`.

## Not proved

The flux balance itself, the thin-oxide anomaly (the model is known to fail for dry oxides
thinner than about 25 nm), and the values of `A`, `B`.
-/

noncomputable section

namespace Stoodfast.Chemistry.DealGrove

open Real Set Filter Topology Stoodfast.Physics.Kinetics

/-- **Deal–Grove growth law** `dx/dt = B/(A + 2x)`, `x(0) = x_i`, for `t ≥ 0`. -/
def DealGroveGrowth (A B xi : ℝ) (x : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → HasDerivAt x (B / (A + 2 * x t)) t) ∧ x 0 = xi

/-- The time shift of the initial oxide, `τ = (x_i² + A x_i)/B`. -/
def tau (A B xi : ℝ) : ℝ := (xi ^ 2 + A * xi) / B

/-- The spec's thickness `A/2 (√(1 + 4B(t + τ)/A²) − 1)`. -/
def thickness (A B τ t : ℝ) : ℝ := A / 2 * (sqrt (1 + 4 * B * (t + τ) / A ^ 2) - 1)

/-- The time shift `τ` is nonnegative for `A, B > 0` and `x_i ≥ 0`. -/
theorem tau_nonneg {A B xi : ℝ} (hA : 0 < A) (hB : 0 < B) (hxi : 0 ≤ xi) : 0 ≤ tau A B xi := by
  unfold tau; positivity

/-- Equivalent form `x = √(A²/4 + B (t + τ)) − A/2`. -/
theorem thickness_eq {A B τ t : ℝ} (hA : 0 < A) :
    thickness A B τ t = sqrt (A ^ 2 / 4 + B * (t + τ)) - A / 2 := by
  unfold thickness
  have h2 : A / 2 = sqrt ((A / 2) ^ 2) := (sqrt_sq (by positivity)).symm
  rw [mul_sub, mul_one]
  congr 1
  conv_lhs => rw [h2]
  rw [← sqrt_mul (by positivity)]
  congr 1
  field_simp
  ring

/-- **The growth front never degenerates**: `A + 2 x(t) > 0` for every `t ≥ 0`. -/
theorem dealGrove_front_pos {A B xi : ℝ} {x : ℝ → ℝ} (hA : 0 < A) (hB : 0 < B) (hxi : 0 ≤ xi)
    (h : DealGroveGrowth A B xi x) : ∀ t, 0 ≤ t → 0 < A + 2 * x t := by
  intro t ht
  by_contra hneg
  push Not at hneg
  set v : ℝ → ℝ := fun s => A + 2 * x s with hv
  set Z := Icc 0 t ∩ v ⁻¹' Iic 0 with hZ
  have hcont : ContinuousOn v (Icc 0 t) := fun s hs =>
    (((h.1 s hs.1).continuousAt.const_mul 2).const_add A).continuousWithinAt
  have hZc : IsClosed Z := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hZne : Z.Nonempty := ⟨t, ⟨⟨ht, le_rfl⟩, hneg⟩⟩
  have hZb : BddBelow Z := ⟨0, fun s hs => hs.1.1⟩
  have hs0 : sInf Z ∈ Z := hZc.csInf_mem hZne hZb
  have hbefore : ∀ s, 0 ≤ s → s < sInf Z → 0 < v s := by
    intro s hs hss
    by_contra hc
    push Not at hc
    have hmem : s ∈ Z := ⟨⟨hs, by linarith [hs0.1.2]⟩, hc⟩
    have := csInf_le hZb hmem
    linarith
  have hv0 : 0 < v 0 := by simp only [hv, h.2]; linarith
  have hvs0 : v (sInf Z) ≤ 0 := hs0.2
  have hs0pos : 0 < sInf Z := by
    rcases eq_or_lt_of_le hs0.1.1 with h0 | h0
    · rw [← h0] at hvs0; linarith
    · exact h0
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope v (fun s => 2 * (B / (A + 2 * x s)))
    hs0pos (hcont.mono (Icc_subset_Icc le_rfl hs0.1.2))
    (fun s hs => ((h.1 s hs.1.le).const_mul 2).const_add A)
  have hvc : 0 < A + 2 * x c := hbefore c hc.1.le hc.2
  have hpos : 0 < 2 * (B / (A + 2 * x c)) := by positivity
  rw [hcd, div_pos_iff_of_pos_right (by linarith)] at hpos
  linarith

/-- **Existence.** The spec's thickness solves the Deal–Grove equation from `x_i ≥ 0`. -/
theorem dealGrove_solves {A B xi : ℝ} (hA : 0 < A) (hB : 0 < B) (hxi : 0 ≤ xi) :
    DealGroveGrowth A B xi (thickness A B (tau A B xi)) := by
  have hτ := tau_nonneg hA hB hxi
  constructor
  · intro t ht
    have hy : 0 < 1 + 4 * B * (t + tau A B xi) / A ^ 2 := by positivity
    have hlin : HasDerivAt (fun s => 1 + 4 * B * (s + tau A B xi) / A ^ 2) (4 * B / A ^ 2) t := by
      have := (((hasDerivAt_id' t).add_const (tau A B xi)).const_mul (4 * B)).div_const (A ^ 2)
      convert this.const_add 1 using 1; ring
    have hs := (hlin.sqrt hy.ne').sub_const 1 |>.const_mul (A / 2)
    convert hs using 1
    · rfl
    have hsq := sqrt_pos.mpr hy
    rw [show A + 2 * thickness A B (tau A B xi) t = A * sqrt (1 + 4 * B * (t + tau A B xi) / A ^ 2)
      by unfold thickness; ring]
    field_simp
    norm_num
  · unfold thickness tau
    have hrw : 1 + 4 * B * (0 + (xi ^ 2 + A * xi) / B) / A ^ 2 = ((A + 2 * xi) / A) ^ 2 := by
      field_simp; ring
    rw [hrw, sqrt_sq (by positivity)]
    field_simp
    ring

/-- **Exact formula and uniqueness.** Every solution of the Deal–Grove equation from `x_i ≥ 0`
is `x(t) = A/2 (√(1 + 4B(t + τ)/A²) − 1)` with `τ = (x_i² + A x_i)/B`. -/
theorem spec_deal_grove_unique {A B xi : ℝ} {x : ℝ → ℝ} (hA : 0 < A) (hB : 0 < B)
    (hxi : 0 ≤ xi) (h : DealGroveGrowth A B xi x) (t : ℝ) (ht : 0 ≤ t) :
    x t = A / 2 * (sqrt (1 + 4 * B * (t + tau A B xi) / A ^ 2) - 1) := by
  have hv := dealGrove_front_pos hA hB hxi h
  have hQ : ∀ s, 0 ≤ s → HasDerivAt (fun s => x s ^ 2 + A * x s - B * s) 0 s := by
    intro s hs
    have hd := h.1 s hs
    have := ((hd.pow 2).add (hd.const_mul A)).sub ((hasDerivAt_id' s).const_mul B)
    convert this using 1
    have := (hv s hs).ne'
    field_simp
    ring
  have hc := eq_of_hasDerivAt_zero_Ici hQ t ht
  simp only [h.2, mul_zero, sub_zero] at hc
  have hsq : A ^ 2 / 4 + B * (t + tau A B xi) = (x t + A / 2) ^ 2 := by
    unfold tau
    rw [mul_add, mul_div_cancel₀ _ hB.ne']
    linear_combination (-1:ℝ) * hc
  have hpos : 0 ≤ x t + A / 2 := by linarith [hv t ht]
  have := thickness_eq (B := B) (τ := tau A B xi) (t := t) hA
  unfold thickness at this
  rw [this, hsq, sqrt_sq hpos]
  ring

/-- **Long-time (parabolic, diffusion-limited) law**: `x(t)/√(B(t + τ)) → 1` as `t → ∞`. -/
theorem spec_deal_grove_parabolic {A B τ : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Tendsto (fun t => A / 2 * (sqrt (1 + 4 * B * (t + τ) / A ^ 2) - 1) / sqrt (B * (t + τ)))
      atTop (𝓝 1) := by
  have hw : Tendsto (fun t => B * (t + τ)) atTop atTop :=
    (tendsto_atTop_add_const_right _ τ tendsto_id).const_mul_atTop hB
  have hg : Tendsto (fun w => sqrt (1 + A ^ 2 / 4 * w⁻¹) - A / 2 * (sqrt w)⁻¹) atTop
      (𝓝 (sqrt (1 + A ^ 2 / 4 * 0) - A / 2 * 0)) := by
    apply Tendsto.sub
    · exact (continuous_sqrt.tendsto _).comp
        ((tendsto_inv_atTop_zero.const_mul (A ^ 2 / 4)).const_add 1)
    · exact (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).const_mul _
  simp only [mul_zero, add_zero, sqrt_one, sub_zero] at hg
  refine (hg.comp hw).congr' ?_
  filter_upwards [hw.eventually (eventually_gt_atTop 0)] with t ht
  simp only [Function.comp]
  have h1 := thickness_eq (B := B) (τ := τ) (t := t) hA
  unfold thickness at h1
  rw [h1]
  set w := B * (t + τ)
  have hsw := sqrt_pos.mpr ht
  have : sqrt (1 + A ^ 2 / 4 * w⁻¹) = sqrt (A ^ 2 / 4 + w) / sqrt w := by
    rw [← sqrt_div' _ ht.le]
    congr 1
    field_simp
    ring
  rw [this]
  field_simp

/-- **Short-time (linear, reaction-limited) law**: for a bare surface (`τ = 0`),
`x(t)/((B/A)(t + τ)) → 1` as `t → 0⁺`. -/
theorem spec_deal_grove_linear {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Tendsto (fun t => A / 2 * (sqrt (1 + 4 * B * (t + 0) / A ^ 2) - 1) / (B / A * (t + 0)))
      (𝓝[>] 0) (𝓝 1) := by
  have hτ0 : tau A B 0 = 0 := by simp [tau]
  have hd := (dealGrove_solves hA hB le_rfl).1 0 le_rfl
  have h0 : thickness A B (tau A B 0) 0 = 0 := (dealGrove_solves hA hB le_rfl).2
  rw [h0, hτ0, mul_zero, add_zero] at hd
  rw [hτ0] at h0
  have hs := hd.tendsto_slope_zero_right
  simp only [zero_add, h0, sub_zero, smul_eq_mul] at hs
  have hBA : B / A ≠ 0 := (div_pos hB hA).ne'
  have := hs.div_const (B / A)
  rw [div_self hBA] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ne_of_gt ht
  simp only [thickness, add_zero]
  field_simp

end Stoodfast.Chemistry.DealGrove

end

#print axioms Stoodfast.Chemistry.DealGrove.dealGrove_front_pos
#print axioms Stoodfast.Chemistry.DealGrove.dealGrove_solves
#print axioms Stoodfast.Chemistry.DealGrove.spec_deal_grove_unique
#print axioms Stoodfast.Chemistry.DealGrove.spec_deal_grove_parabolic
#print axioms Stoodfast.Chemistry.DealGrove.spec_deal_grove_linear
