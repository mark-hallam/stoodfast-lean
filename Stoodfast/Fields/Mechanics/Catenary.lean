/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Mechanics spec: sag of a hanging cable (catenary)

**What this file says.** The spec `catenary-cable-sag` gives the mid-span sag of a uniform
cable of length `L + dS` hung between supports `L` apart at equal height:

  `d = L (cosh x − 1)/(2x)`,  `x` the positive root of `log(sinh x/x) = log(1 + dS/L)`

(`x = L/(2a)`, `a` the catenary parameter; J. Bernoulli, C. Huygens and G. W. Leibniz, Acta
Eruditorum (1691)).

## Main results

* `sinhc_strictMonoOn`: `ψ(x) = sinh x/x` is strictly increasing on `(0, ∞)`.
* `sinhc_root_existsUnique`: for every `dS/L > 0` the spec's equation has exactly one positive
  root (well-posedness).
* `catenary_taut`: `d/√(3 L dS/8) → 1` as `dS → 0⁺` (parabolic sag).
* `catenary_slack`: `d/((L + dS)/2) → 1` as `dS → ∞` (two nearly vertical strands).

## Assumptions

The spec's closed form (from the catenary `y = a cosh(x/a)`).

## Not proved

The derivation of the catenary from the cable's equilibrium.
-/

noncomputable section

namespace Stoodfast.Fields.Mechanics

open Real Set Filter Topology

/-- `ψ(x) = sinh x / x`. -/
def sinhc (x : ℝ) : ℝ := sinh x / x

/-- `x cosh x − sinh x > 0` for `x > 0`. -/
theorem mul_cosh_sub_sinh_pos {x : ℝ} (hx : 0 < x) : 0 < x * cosh x - sinh x := by
  have hmono : StrictMonoOn (fun x => x * cosh x - sinh x) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact (by fun_prop : Continuous fun x : ℝ => x * cosh x - sinh x).continuousOn
    · intro y hy
      rw [interior_Ici] at hy
      have h : HasDerivAt (fun x => x * cosh x - sinh x) (1 * cosh y + y * sinh y - cosh y) y :=
        ((hasDerivAt_id' y).mul (hasDerivAt_cosh y)).sub (hasDerivAt_sinh y)
      rw [h.deriv]
      have : 0 < sinh y := sinh_pos_iff.2 hy
      nlinarith [mul_pos (show (0:ℝ) < y from hy) this]
  have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hx.le) hx
  simpa using this

/-- `sinh x ≥ (x + x²/2)/2` for `x ≥ 0`. -/
theorem sinh_ge {x : ℝ} (hx : 0 ≤ x) : (x + x ^ 2 / 2) / 2 ≤ sinh x := by
  rw [sinh_eq]
  have h1 := quadratic_le_exp_of_nonneg hx
  have h2 : exp (-x) ≤ 1 := exp_le_one_iff.2 (by linarith)
  linarith

/-- For `x > 0`, `ψ'(x) = (x cosh x − sinh x)/x²`. -/
theorem sinhc_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt sinhc ((x * cosh x - sinh x) / x ^ 2) x := by
  have h := (hasDerivAt_sinh x).div (hasDerivAt_id x) hx.ne'
  refine h.congr_deriv ?_
  simp only [id]; ring

/-- `ψ(x) = sinh x/x` is strictly increasing on `(0, ∞)`. -/
theorem sinhc_strictMonoOn : StrictMonoOn sinhc (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro x hx; exact (sinhc_hasDerivAt hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(sinhc_hasDerivAt hx).deriv]
    have := mul_cosh_sub_sinh_pos hx
    have : (0:ℝ) < x := hx
    positivity

/-- `ψ(x) → 1` as `x → 0⁺`. -/
theorem sinhc_tendsto_one : Tendsto sinhc (𝓝[>] 0) (𝓝 1) := by
  have hs := hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_sinh 0)
  simp only [zero_add, sinh_zero, sub_zero, smul_eq_mul, cosh_zero] at hs
  apply (hs.mono_left (nhdsWithin_mono _ (fun x (hx : x ∈ Ioi (0:ℝ)) =>
    Set.mem_compl_singleton_iff.2 (ne_of_gt (show (0:ℝ) < x from hx))))).congr'
  filter_upwards with x
  unfold sinhc; rw [div_eq_inv_mul]

/-- `ψ(x) > 1` for `x > 0`. -/
theorem one_lt_sinhc {x : ℝ} (hx : 0 < x) : 1 < sinhc x := by
  unfold sinhc
  rw [one_lt_div hx]
  exact self_lt_sinh_iff.2 hx

/-- **Spec `catenary-cable-sag`, well-posedness.** For every `ρ = dS/L > 0` the equation
`log(sinh(x)/x) − log(1 + ρ) = 0` has exactly one positive root. -/
theorem sinhc_root_existsUnique {ρ : ℝ} (hρ : 0 < ρ) :
    ∃! x, 0 < x ∧ log (sinh x / x) - log (1 + ρ) = 0 := by
  have hlogiff : ∀ x, 0 < x → (log (sinh x / x) - log (1 + ρ) = 0 ↔ sinhc x = 1 + ρ) := by
    intro x hx
    have h1 : 0 < sinhc x := lt_trans one_pos (one_lt_sinhc hx)
    rw [sub_eq_zero]
    exact ⟨fun h => log_injOn_pos (Set.mem_Ioi.2 h1) (Set.mem_Ioi.2 (by linarith)) h,
      fun h => by unfold sinhc at h; rw [h]⟩
  -- a point below and a point above
  obtain ⟨x1, hx1v, hx1⟩ := ((sinhc_tendsto_one.eventually (gt_mem_nhds
    (show (1:ℝ) < 1 + ρ by linarith))).and self_mem_nhdsWithin).exists
  have hx1 : (0:ℝ) < x1 := hx1
  set x2 := x1 + 4 * (1 + ρ)
  have hx2 : 0 < x2 := by positivity
  have hhi : 1 + ρ < sinhc x2 := by
    unfold sinhc
    rw [lt_div_iff₀ hx2]
    have := sinh_ge hx2.le
    nlinarith
  have hcont : ContinuousOn sinhc (Icc x1 x2) := fun x hx =>
    (sinhc_hasDerivAt (lt_of_lt_of_le hx1 hx.1)).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hxv⟩ := intermediate_value_Icc (by linarith : x1 ≤ x2) hcont ⟨hx1v.le, hhi.le⟩
  have hx0 : 0 < x := lt_of_lt_of_le hx1 hx.1
  refine ⟨x, ⟨hx0, (hlogiff x hx0).2 hxv⟩, fun y ⟨hy, hyv⟩ => ?_⟩
  exact sinhc_strictMonoOn hy hx0 |> fun _ =>
    sinhc_strictMonoOn.injOn (Set.mem_Ioi.2 hy) (Set.mem_Ioi.2 hx0)
      (((hlogiff y hy).1 hyv).trans hxv.symm)

/-- The root `x(ρ)`. -/
def catRoot (ρ : ℝ) : ℝ :=
  if h : 0 < ρ then Classical.choose (sinhc_root_existsUnique h).exists else 0

/-- For `ρ > 0`, the root `x(ρ)` is positive and satisfies `ψ(x(ρ)) = 1 + ρ`. -/
theorem catRoot_spec {ρ : ℝ} (hρ : 0 < ρ) : 0 < catRoot ρ ∧ sinhc (catRoot ρ) = 1 + ρ := by
  unfold catRoot; rw [dite_eq_left hρ]
  obtain ⟨h1, h2⟩ := Classical.choose_spec (sinhc_root_existsUnique hρ).exists
  refine ⟨h1, ?_⟩
  have hpos : 0 < sinhc (Classical.choose (sinhc_root_existsUnique hρ).exists) :=
    lt_trans one_pos (one_lt_sinhc h1)
  exact log_injOn_pos (Set.mem_Ioi.2 hpos) (Set.mem_Ioi.2 (by linarith)) (by
    unfold sinhc; linarith)

/-- `x(ρ) → 0⁺` as `ρ → 0⁺`. -/
theorem catRoot_small : Tendsto catRoot (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨sinhc ε - 1, by linarith [one_lt_sinhc hε], fun ρ hρ hd => ?_⟩
    have hρ' : (0:ℝ) < ρ := hρ
    rw [Real.dist_eq, sub_zero, abs_of_pos hρ'] at hd
    obtain ⟨h0, hv⟩ := catRoot_spec hρ'
    rw [Real.dist_eq, sub_zero, abs_of_pos h0]
    by_contra h
    have h := not_lt.1 h
    rcases h.lt_or_eq with h | h
    · have := sinhc_strictMonoOn (Set.mem_Ioi.2 hε) (Set.mem_Ioi.2 h0) h; linarith
    · rw [← h] at hv; linarith
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact (catRoot_spec hρ).1

/-- `x(ρ) → ∞` as `ρ → ∞` (since `ψ(x) ≤ cosh x ≤ e^x`). -/
theorem catRoot_large : Tendsto catRoot atTop atTop := by
  have hlog : Tendsto (fun ρ : ℝ => log (1 + ρ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
  apply tendsto_atTop_mono' _ _ hlog
  filter_upwards [eventually_gt_atTop 0] with ρ hρ
  obtain ⟨h0, hv⟩ := catRoot_spec hρ
  -- 1 + ρ = sinh x/x ≤ cosh x ≤ exp x
  have h1 : sinhc (catRoot ρ) ≤ exp (catRoot ρ) := by
    unfold sinhc
    rw [div_le_iff₀ h0]
    have := mul_cosh_sub_sinh_pos h0
    have : cosh (catRoot ρ) ≤ exp (catRoot ρ) := by
      rw [cosh_eq]; have := exp_le_exp.2 (show -catRoot ρ ≤ catRoot ρ by linarith); linarith
    nlinarith
  rw [hv] at h1
  calc log (1 + ρ) ≤ log (exp (catRoot ρ)) := log_le_log (by linarith) h1
    _ = catRoot ρ := log_exp _

/-- `(cosh x − 1)/x² → 1/2` as `x → 0⁺`. -/
theorem cosh_sub_one_div_sq : Tendsto (fun x => (cosh x - 1) / x ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hs : Tendsto (fun x => sinh x / (2 * x)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have := sinhc_tendsto_one.div_const 2
    apply this.congr'
    filter_upwards with x
    unfold sinhc; ring
  apply HasDerivAt.lhopital_zero_nhdsGT (f' := sinh) (g' := fun x => 2 * x)
    (Eventually.of_forall fun x => by
      have := (hasDerivAt_cosh x).sub_const 1; simpa using this)
    (Eventually.of_forall fun x => by
      have := hasDerivAt_pow 2 x; simpa using this)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero two_ne_zero (ne_of_gt (show (0:ℝ) < x from hx))
  · have := ((continuous_cosh.sub (continuous_const (y := (1:ℝ)))).tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simp only [Pi.sub_apply, cosh_zero, sub_self] at this
    exact this
  · have := ((continuous_pow 2).tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa using this
  · exact hs

/-- `(sinh x − x)/x³ → 1/6` as `x → 0⁺`. -/
theorem sinh_sub_div_cube : Tendsto (fun x => (sinh x - x) / x ^ 3) (𝓝[>] 0) (𝓝 (1 / 6)) := by
  apply HasDerivAt.lhopital_zero_nhdsGT (f' := fun x => cosh x - 1) (g' := fun x => 3 * x ^ 2)
    (Eventually.of_forall fun x => (hasDerivAt_sinh x).sub (hasDerivAt_id x))
    (Eventually.of_forall fun x => by
      have := hasDerivAt_pow 3 x; simpa using this)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have : (0:ℝ) < x := hx
    positivity
  · have := ((continuous_sinh.sub continuous_id).tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa using this
  · have := ((continuous_pow 3).tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa using this
  · have := cosh_sub_one_div_sq.div_const 3
    rw [show (1 / 2 : ℝ) / 3 = 1 / 6 by norm_num] at this
    apply this.congr'
    filter_upwards with x
    ring

/-- The spec's sag. -/
def catSag (L dS : ℝ) : ℝ := L * (cosh (catRoot (dS / L)) - 1) / (2 * catRoot (dS / L))

/-- **Spec `catenary-cable-sag`, limit "taut cable".** For `L > 0`,
`d/√(3 L dS/8) → 1` as `dS → 0⁺`. -/
theorem catenary_taut {L : ℝ} (hL : 0 < L) :
    Tendsto (fun dS => catSag L dS / √(3 * L * dS / 8)) (𝓝[>] 0) (𝓝 1) := by
  have hρ : Tendsto (fun dS => dS / L) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((continuous_id.div_const L).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with d hd
      exact Set.mem_Ioi.2 (div_pos hd hL)
  have hx := catRoot_small.comp hρ
  -- ratio² = 2 ((cosh x − 1)/x²)² / (3 (sinh x − x)/x³) → 2 (1/4)/(1/2) = 1
  have h := ((((cosh_sub_one_div_sq.comp hx).pow 2).const_mul 2).div
    ((sinh_sub_div_cube.comp hx).const_mul 3) (by norm_num)).sqrt
  rw [show √(2 * (1 / 2) ^ 2 / (3 * (1 / 6)) : ℝ) = 1 by norm_num] at h
  apply h.congr'
  filter_upwards [hx.eventually self_mem_nhdsWithin, hρ.eventually self_mem_nhdsWithin]
    with dS hxp hρp
  have hρp' : (0:ℝ) < dS / L := hρp
  have hdS : 0 < dS := by have := mul_pos hρp' hL; rwa [div_mul_cancel₀ _ hL.ne'] at this
  obtain ⟨hx0, hv⟩ := catRoot_spec hρp'
  simp only [Function.comp, Pi.div_apply, catSag]
  generalize catRoot (dS / L) = x at hx0 hv ⊢
  unfold sinhc at hv
  -- dS = L (sinh x/x − 1)
  have hdSe : dS = L * (sinh x / x - 1) := by rw [hv]; field_simp; ring
  have hsx : 0 < sinh x - x := by have := self_lt_sinh_iff.2 hx0; linarith
  have hc : 0 < cosh x - 1 := by
    have := one_lt_cosh.2 hx0.ne'; linarith
  conv_rhs => rw [hdSe]
  have e1 : 3 * L * (L * (sinh x / x - 1)) / 8 = (L * (cosh x - 1) / (2 * x)) ^ 2 /
      (2 * ((cosh x - 1) / x ^ 2) ^ 2 / (3 * ((sinh x - x) / x ^ 3))) := by
    field_simp; ring
  have hd : 0 < L * (cosh x - 1) / (2 * x) := by positivity
  have hQ : 0 < 2 * ((cosh x - 1) / x ^ 2) ^ 2 / (3 * ((sinh x - x) / x ^ 3)) := by positivity
  rw [e1]
  generalize 2 * ((cosh x - 1) / x ^ 2) ^ 2 / (3 * ((sinh x - x) / x ^ 3)) = Q at hQ ⊢
  generalize L * (cosh x - 1) / (2 * x) = D at hd ⊢
  rw [sqrt_div' _ hQ.le, sqrt_sq hd.le]
  have := sqrt_pos.2 hQ
  field_simp

/-- **Spec `catenary-cable-sag`, limit "very slack cable".** For `L > 0`,
`d/((L + dS)/2) → 1` as `dS → ∞`. -/
theorem catenary_slack {L : ℝ} (hL : 0 < L) :
    Tendsto (fun dS => catSag L dS / ((L + dS) / 2)) atTop (𝓝 1) := by
  have hρ : Tendsto (fun dS => dS / L) atTop atTop := tendsto_id.atTop_div_const hL
  have hx := catRoot_large.comp hρ
  -- ratio = (cosh x − 1)/sinh x = tanh(x/2) → 1
  have hq : Tendsto (fun x : ℝ => 1 - 2 / (exp x + 1)) atTop (𝓝 (1 - 0)) := by
    apply tendsto_const_nhds.sub
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_exp_atTop)
  rw [sub_zero] at hq
  apply (hq.comp hx).congr'
  filter_upwards [hρ.eventually (eventually_gt_atTop 0)] with dS hρp
  obtain ⟨hx0, hv⟩ := catRoot_spec hρp
  simp only [Function.comp, catSag]
  generalize catRoot (dS / L) = x at hx0 hv ⊢
  unfold sinhc at hv
  have hLd : L + dS = L * (sinh x / x) := by rw [hv]; field_simp
  rw [hLd]
  have hsh : sinh x ≠ 0 := (sinh_pos_iff.2 hx0).ne'
  have key : (cosh x - 1) / sinh x = 1 - 2 / (exp x + 1) := by
    rw [div_eq_iff hsh, cosh_eq, sinh_eq, exp_neg]
    have he : 0 < exp x := exp_pos x
    field_simp
    ring
  rw [← key]
  have hx' := hx0.ne'
  have hL' := hL.ne'
  field_simp

end Stoodfast.Fields.Mechanics

end

#print axioms Stoodfast.Fields.Mechanics.sinhc_strictMonoOn
#print axioms Stoodfast.Fields.Mechanics.sinhc_root_existsUnique
#print axioms Stoodfast.Fields.Mechanics.catenary_taut
#print axioms Stoodfast.Fields.Mechanics.catenary_slack
