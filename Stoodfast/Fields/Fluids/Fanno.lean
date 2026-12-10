/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Fields.Fluids.Compressible

/-!
# Fields · fluids · Fanno flow: length of duct to choking

**The spec.** `L* = D/(4f) ((1 − M²)/(γ M²) + (γ + 1)/(2γ) ln((γ + 1) M²/(2 + (γ − 1) M²)))`.

**The model.** The Fanno equation for adiabatic constant-area flow with wall friction (Fanning
factor `f`, hydraulic diameter `D`), written for the remaining length to choking
`L*(M) = x* − x(M)`: `dL*/dM = −D/(4f) · 2(1 − M²)/(γ M³ (1 + (γ − 1)M²/2))`
(J. D. Anderson, *Modern Compressible Flow*, 3rd ed., 2003, §3.9, eq. 3.107; A. H. Shapiro,
*The Dynamics and Thermodynamics of Compressible Fluid Flow*, vol. 1, 1953, ch. 6; numbers to
check). The equation is taken as the definition of the model.

## Main results

* `fannoLength_solves`, `fannoLength_one`, `fannoLength_unique` (solves the model): the spec
  is the unique function on `M > 0` with `L*(1) = 0` satisfying the Fanno equation.
* `fannoLength_lowMach`: `L* / (D/(4 f γ M²)) → 1` as `M → 0⁺`.
* `fannoLength_nearSonic`: `L* / (D/(4f) (M² − 1)²/(γ(γ + 1))) → 1` as `M → 1`, by
  L'Hôpital's rule.
* `fannoLength_hypersonic`: `L* → D/(4f)((γ + 1)/(2γ) ln((γ + 1)/(γ − 1)) − 1/γ)` as
  `M → ∞`.

## Not proved

The derivation of the Fanno equation from the conservation laws with wall
friction; constancy of `f`.
-/

noncomputable section

namespace Stoodfast.Fields.Fluids.Compressible

open Real Set Filter Topology

/-! ## 4. Fanno flow: choking length -/

/-- Spec `fanno-flow-choking-length`:
`L* = D/(4f) ((1 − M²)/(γ M²) + (γ + 1)/(2γ) ln((γ + 1) M²/(2 + (γ − 1) M²)))`. -/
def fannoLength (D f M γ : ℝ) : ℝ :=
  D / (4 * f) * ((1 - M ^ 2) / (γ * M ^ 2) +
    (γ + 1) / (2 * γ) * log ((γ + 1) * M ^ 2 / (2 + (γ - 1) * M ^ 2)))

/-- The Fanno equation for the remaining length to choking, `L*(M) = x* − x(M)`:
`dL*/dM = −D/(4f) · 2(1 − M²)/(γ M³ (1 + (γ − 1)M²/2))` at every `M > 0`
(Anderson, *Modern Compressible Flow*, 3rd ed., 2003, §3.9, eq. 3.107; A. H. Shapiro,
*The Dynamics and Thermodynamics of Compressible Fluid Flow*, vol. 1, Ronald, 1953, ch. 6;
numbers to check). -/
def FannoODE (D f γ : ℝ) (L : ℝ → ℝ) : Prop :=
  ∀ M, 0 < M → HasDerivAt L
    (-(D / (4 * f)) * (2 * (1 - M ^ 2) / (γ * M ^ 3 * (1 + (γ - 1) / 2 * M ^ 2)))) M

/-- The spec expression satisfies the Fanno equation. -/
theorem fannoLength_solves (D f : ℝ) {γ : ℝ} (hγ : 1 < γ) :
    FannoODE D f γ (fun M => fannoLength D f M γ) := by
  intro M hM
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := by linarith
  have hden : 0 < 2 + (γ - 1) * M ^ 2 := by positivity
  have hM2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * M) M := by simpa using hasDerivAt_pow 2 M
  have hA : HasDerivAt (fun s : ℝ => (1 - s ^ 2) / (γ * s ^ 2))
      ((-(2 * M) * (γ * M ^ 2) - (1 - M ^ 2) * (γ * (2 * M))) / (γ * M ^ 2) ^ 2) M :=
    (hM2.const_sub 1).div (hM2.const_mul γ) (by positivity)
  have hq : HasDerivAt (fun s : ℝ => (γ + 1) * s ^ 2 / (2 + (γ - 1) * s ^ 2))
      (((γ + 1) * (2 * M) * (2 + (γ - 1) * M ^ 2) - (γ + 1) * M ^ 2 * ((γ - 1) * (2 * M))) /
        (2 + (γ - 1) * M ^ 2) ^ 2) M :=
    (hM2.const_mul (γ + 1)).div ((hM2.const_mul (γ - 1)).const_add 2) hden.ne'
  have hqpos : 0 < (γ + 1) * M ^ 2 / (2 + (γ - 1) * M ^ 2) := by positivity
  have hB := (hq.log hqpos.ne').const_mul ((γ + 1) / (2 * γ))
  have := (hA.add hB).const_mul (D / (4 * f))
  have hMne : M ≠ 0 := hM.ne'
  refine this.congr_deriv ?_
  field_simp
  ring

/-- `L*(1) = 0`: the flow chokes at `M = 1`. -/
theorem fannoLength_one (D f : ℝ) {γ : ℝ} (hγ : 1 < γ) : fannoLength D f 1 γ = 0 := by
  have : (γ + 1) * 1 ^ 2 / (2 + (γ - 1) * 1 ^ 2) = 1 := by
    have : γ + 1 ≠ 0 := by linarith
    field_simp; ring
  unfold fannoLength
  rw [this]
  simp

/-- **Solves the model (uniqueness).** Any `L` satisfying the Fanno equation on `M > 0` with
`L(1) = 0` is the spec expression. -/
theorem fannoLength_unique {D f γ : ℝ} (hγ : 1 < γ) {L : ℝ → ℝ} (hL : FannoODE D f γ L)
    (h1 : L 1 = 0) {M : ℝ} (hM : 0 < M) : L M = fannoLength D f M γ := by
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun s => L s - fannoLength D f s γ) 0 x := by
    intro x hx
    have := (hL x hx).sub (fannoLength_solves D f hγ x hx)
    rwa [sub_self] at this
  have hc := IsOpen.is_const_of_deriv_eq_zero (s := Ioi (0:ℝ)) isOpen_Ioi
    (convex_Ioi (0:ℝ)).isPreconnected
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) hM (Set.mem_Ioi.2 one_pos)
  simp only [h1, fannoLength_one D f hγ, sub_self] at hc
  linarith

/-- **Low-Mach limit.** `L* / (D/(4 f γ M²)) → 1` as `M → 0⁺` (incompressible Darcy–Weisbach
form). -/
theorem fannoLength_lowMach {D f γ : ℝ} (hD : D ≠ 0) (hf : f ≠ 0) (hγ : 1 < γ) :
    Tendsto (fun M => fannoLength D f M γ / (D / (4 * f * γ * M ^ 2))) (𝓝[>] 0) (𝓝 1) := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := by linarith
  -- `M² ln M² → 0`
  have hsq : Tendsto (fun M : ℝ => M ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun M : ℝ => M ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with M hM
      exact pow_pos (show (0:ℝ) < M from hM) 2
  have hxlog : Tendsto (fun x : ℝ => log x * x) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have h1 := hxlog.comp hsq
  -- the other pieces are continuous at 0
  have hdpos : ∀ M : ℝ, 0 < 2 + (γ - 1) * M ^ 2 := fun M => by positivity
  have hqc : Continuous (fun M : ℝ => (γ + 1) / (2 + (γ - 1) * M ^ 2)) :=
    Continuous.div (f := fun _ : ℝ => γ + 1) (g := fun M : ℝ => 2 + (γ - 1) * M ^ 2)
      continuous_const (by fun_prop) (fun M => (hdpos M).ne')
  have hqlog : Continuous (fun M : ℝ => log ((γ + 1) / (2 + (γ - 1) * M ^ 2))) :=
    Continuous.log (f := fun M : ℝ => (γ + 1) / (2 + (γ - 1) * M ^ 2)) hqc
      (fun M => (div_pos (by linarith) (hdpos M)).ne')
  have hcont' : ContinuousAt (fun M : ℝ => M ^ 2 * log ((γ + 1) / (2 + (γ - 1) * M ^ 2))) 0 :=
    ((continuous_pow 2).mul hqlog).continuousAt
  have hcont := hcont'.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hcont
  have hsq0 : Tendsto (fun M : ℝ => M ^ 2) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_iff.1 hsq |>.1
  have htot := ((tendsto_const_nhds (x := (1:ℝ))).sub hsq0).add
    ((h1.add hcont).const_mul ((γ + 1) / 2))
  simp only [sub_zero, add_zero, mul_zero] at htot
  apply htot.congr'
  filter_upwards [self_mem_nhdsWithin] with M hM
  have hM : 0 < M := hM
  have hden : 0 < 2 + (γ - 1) * M ^ 2 := by positivity
  have hl : log ((γ + 1) * M ^ 2 / (2 + (γ - 1) * M ^ 2)) =
      log (M ^ 2) + log ((γ + 1) / (2 + (γ - 1) * M ^ 2)) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1; ring
  simp only [Function.comp, fannoLength]
  rw [hl]
  set L1 := log (M ^ 2)
  set L2 := log ((γ + 1) / (2 + (γ - 1) * M ^ 2))
  have hM2 : M ^ 2 ≠ 0 := by positivity
  rw [eq_div_iff (by positivity)]
  field_simp

/-- **Near-sonic limit.** `L* / (D/(4f) (M² − 1)²/(γ(γ + 1))) → 1` as `M → 1` (`M ≠ 1`), by
L'Hôpital's rule applied to the Fanno equation. -/
theorem fannoLength_nearSonic {D f γ : ℝ} (hD : D ≠ 0) (hf : f ≠ 0) (hγ : 1 < γ) :
    Tendsto (fun M => fannoLength D f M γ / (D / (4 * f) * (M ^ 2 - 1) ^ 2 / (γ * (γ + 1))))
      (𝓝[≠] 1) (𝓝 1) := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := by linarith
  set k := D / (4 * f)
  have hk : k ≠ 0 := div_ne_zero hD (by positivity)
  have hpos : ∀ᶠ M in 𝓝[≠] (1:ℝ), 0 < M ∧ M ≠ 1 := by
    have h1 : ∀ᶠ M in 𝓝[≠] (1:ℝ), 0 < M :=
      (lt_mem_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
    filter_upwards [h1, self_mem_nhdsWithin] with M hM hM1 using ⟨hM, hM1⟩
  have hF : ∀ᶠ M in 𝓝[≠] (1:ℝ), HasDerivAt (fun M => fannoLength D f M γ)
      (-k * (2 * (1 - M ^ 2) / (γ * M ^ 3 * (1 + (γ - 1) / 2 * M ^ 2)))) M := by
    filter_upwards [hpos] with M hM using fannoLength_solves D f hγ M hM.1
  have hG : ∀ M : ℝ, HasDerivAt (fun M => k * (M ^ 2 - 1) ^ 2 / (γ * (γ + 1)))
      (k * (2 * (M ^ 2 - 1) * (2 * M)) / (γ * (γ + 1))) M := by
    intro M
    have h2 : HasDerivAt (fun M : ℝ => M ^ 2 - 1) (2 * M) M := by
      simpa using (hasDerivAt_pow 2 M).sub_const 1
    have := ((h2.pow 2).const_mul k).div_const (γ * (γ + 1))
    refine this.congr_deriv ?_
    push_cast; ring
  have hG' : ∀ᶠ M in 𝓝[≠] (1:ℝ), k * (2 * (M ^ 2 - 1) * (2 * M)) / (γ * (γ + 1)) ≠ 0 := by
    filter_upwards [hpos] with M hM
    have h1 : M ^ 2 - 1 ≠ 0 := by
      intro h
      have : (M - 1) * (M + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h' | h'
      · exact hM.2 (by linarith)
      · linarith [hM.1]
    have : (0:ℝ) < γ * (γ + 1) := by positivity
    exact div_ne_zero (mul_ne_zero hk (mul_ne_zero (mul_ne_zero two_ne_zero h1)
      (mul_ne_zero two_ne_zero hM.1.ne'))) this.ne'
  have hFc : Tendsto (fun M => fannoLength D f M γ) (𝓝[≠] 1) (𝓝 0) := by
    have := (fannoLength_solves D f hγ 1 one_pos).continuousAt.tendsto
    rw [fannoLength_one D f hγ] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hGc : Tendsto (fun M : ℝ => k * (M ^ 2 - 1) ^ 2 / (γ * (γ + 1))) (𝓝[≠] 1) (𝓝 0) := by
    have := (hG 1).continuousAt.tendsto
    simp only [one_pow, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  -- the derivative ratio tends to 1
  have hq : Tendsto (fun M : ℝ => (γ + 1) / (2 * M ^ 4 * (1 + (γ - 1) / 2 * M ^ 2))) (𝓝[≠] 1)
      (𝓝 1) := by
    have hc : ContinuousAt (fun M : ℝ => (γ + 1) / (2 * M ^ 4 * (1 + (γ - 1) / 2 * M ^ 2))) 1 := by
      have hne : (2 * (1:ℝ) ^ 4 * (1 + (γ - 1) / 2 * 1 ^ 2)) ≠ 0 := by
        norm_num; linarith
      exact ContinuousAt.div (f := fun _ => γ + 1)
        (g := fun M : ℝ => 2 * M ^ 4 * (1 + (γ - 1) / 2 * M ^ 2)) continuousAt_const
        (by fun_prop) hne
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {1}ᶜ))
    have hv : (γ + 1) / (2 * (1:ℝ) ^ 4 * (1 + (γ - 1) / 2 * 1 ^ 2)) = 1 := by
      field_simp; ring
    rwa [hv] at h
  have hdiv : Tendsto (fun M => (-k * (2 * (1 - M ^ 2) / (γ * M ^ 3 * (1 + (γ - 1) / 2 * M ^ 2)))) /
      (k * (2 * (M ^ 2 - 1) * (2 * M)) / (γ * (γ + 1)))) (𝓝[≠] 1) (𝓝 1) := by
    apply hq.congr'
    filter_upwards [hpos, hG'] with M hM hg
    have h1 : M ^ 2 - 1 ≠ 0 := by
      intro h; apply hg; rw [h]; ring
    have hM0 := hM.1
    have : 0 < 1 + (γ - 1) / 2 * M ^ 2 := by positivity
    field_simp
    ring
  exact HasDerivAt.lhopital_zero_nhdsNE hF (Filter.Eventually.of_forall hG) hG' hFc hGc hdiv

/-- **Hypersonic limit.** `L* → D/(4f) ((γ + 1)/(2γ) ln((γ + 1)/(γ − 1)) − 1/γ)` as `M → ∞`. -/
theorem fannoLength_hypersonic (D f : ℝ) {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (fun M => fannoLength D f M γ) atTop
      (𝓝 (D / (4 * f) * ((γ + 1) / (2 * γ) * log ((γ + 1) / (γ - 1)) - 1 / γ))) := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := by linarith
  set g : ℝ → ℝ := fun x => D / (4 * f) * ((x - 1) / γ +
    (γ + 1) / (2 * γ) * log ((γ + 1) / (2 * x + (γ - 1))))
  have hx0 : (2:ℝ) * 0 + (γ - 1) ≠ 0 := by rw [mul_zero, zero_add]; exact hγ1.ne'
  have hd : ContinuousAt (fun x : ℝ => (γ + 1) / (2 * x + (γ - 1))) 0 :=
    continuousAt_const.div (by fun_prop : ContinuousAt (fun x : ℝ => 2 * x + (γ - 1)) 0) hx0
  have hd0 : (γ + 1) / (2 * (0:ℝ) + (γ - 1)) ≠ 0 := by
    simp only [mul_zero, zero_add]; exact (div_pos (by linarith) hγ1).ne'
  have hg : ContinuousAt g 0 :=
    continuousAt_const.mul (((by fun_prop : ContinuousAt (fun x : ℝ => (x - 1) / γ) 0)).add
      (continuousAt_const.mul (hd.log hd0)))
  have h := hg.tendsto.comp tendsto_inv_sq_atTop
  have hg0 : g 0 = D / (4 * f) * ((γ + 1) / (2 * γ) * log ((γ + 1) / (γ - 1)) - 1 / γ) := by
    simp only [g, mul_zero, zero_add, zero_sub]; ring
  rw [hg0] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with M hM
  simp only [Function.comp, g, fannoLength]
  have h1 : (γ + 1) / (2 * (M ^ 2)⁻¹ + (γ - 1)) = (γ + 1) * M ^ 2 / (2 + (γ - 1) * M ^ 2) := by
    have : 0 < 2 + (γ - 1) * M ^ 2 := by positivity
    field_simp
  rw [h1]
  congr 2
  field_simp

end Stoodfast.Fields.Fluids.Compressible

end

#print axioms Stoodfast.Fields.Fluids.Compressible.fannoLength_solves
#print axioms Stoodfast.Fields.Fluids.Compressible.fannoLength_unique
#print axioms Stoodfast.Fields.Fluids.Compressible.fannoLength_lowMach
#print axioms Stoodfast.Fields.Fluids.Compressible.fannoLength_nearSonic
#print axioms Stoodfast.Fields.Fluids.Compressible.fannoLength_hypersonic
