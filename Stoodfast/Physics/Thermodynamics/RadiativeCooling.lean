/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Thermodynamics.HeatCapacity

/-!
# Physics layer · thermodynamics · radiative cooling of a lumped body

A body of heat capacity `C` and grey emissivity `ε`, area `A`, at uniform temperature `T`,
exchanging radiation with surroundings at `T_∞`, cools as

  `C dT/dt = −ε σ A (T⁴ − T_∞⁴)`

(lumped-capacitance model; F. P. Incropera et al., *Fundamentals of Heat and Mass Transfer*,
6th ed., Wiley 2007, section 5.3, Eq. 5.15 and 5.18 — to check). Separating variables, the
time to cool from `T_i` to `T` is the spec `radiative-cooling-time`'s expression
`t(T) = C/(4εσA T_∞³) [ln((T_∞+T)/(T−T_∞)) − ln((T_∞+T_i)/(T_i−T_∞))
  + 2 (arctan(T/T_∞) − arctan(T_i/T_∞))]`.

## Main definitions

* `coolingTime`: the spec's cooling time `t(T)` above.

## Main results

* `coolingTime_hasDerivAt`: `dt/dT = −C/(ε σ A (T⁴ − T_∞⁴))` for `T > T_∞ > 0`: the
  separated cooling equation.
* `coolingTime_initial`: `t(T_i) = 0`.
* `coolingTime_of_curve`: for any cooling curve `T(t)` obeying the model on `t > 0`, staying
  above `T_∞` and continuous at `t = 0` with `T(0) = T_i`, the elapsed time is `t(T(t))`.

## Assumptions

The lumped, grey-body model with constant `C`, `ε`, `A`, `T_∞`.

## Not proved

The spec's two limits (cold surroundings, small temperature differences).
-/

noncomputable section

namespace Stoodfast.Physics.Thermo

open Real Set Filter Topology

/-- The spec's exact form of the cooling time. -/
def coolingTime (C A eps sig Tinf T Ti : ℝ) : ℝ :=
  C / (4 * eps * sig * A * Tinf ^ 3) *
    (log ((Tinf + T) / (T - Tinf)) - log ((Tinf + Ti) / (Ti - Tinf))
      + 2 * (arctan (T / Tinf) - arctan (Ti / Tinf)))

/-- No time has elapsed at the initial temperature: `t(T_i) = 0`. -/
theorem coolingTime_initial (C A eps sig Tinf Ti : ℝ) : coolingTime C A eps sig Tinf Ti Ti = 0 := by
  simp [coolingTime]

/-- **The separated cooling equation** `dt/dT = −C/(ε σ A (T⁴ − T_∞⁴))`. -/
theorem coolingTime_hasDerivAt (C A eps sig Tinf Ti T : ℝ) (hε : eps ≠ 0) (hs : sig ≠ 0)
    (hA : A ≠ 0) (hTinf : 0 < Tinf) (hT : Tinf < T) :
    HasDerivAt (fun T => coolingTime C A eps sig Tinf T Ti)
      (-C / (eps * sig * A * (T ^ 4 - Tinf ^ 4))) T := by
  have h1 : T - Tinf ≠ 0 := by linarith
  have h2 : Tinf + T ≠ 0 := by linarith
  have hq : HasDerivAt (fun T => (Tinf + T) / (T - Tinf))
      ((1 * (T - Tinf) - (Tinf + T) * 1) / (T - Tinf) ^ 2) T :=
    ((hasDerivAt_id' T).const_add Tinf).div ((hasDerivAt_id' T).sub_const Tinf) h1
  have hpos : 0 < (Tinf + T) / (T - Tinf) := div_pos (by linarith) (by linarith)
  have hl := hq.log hpos.ne'
  have ha := ((hasDerivAt_id' T).div_const Tinf).arctan
  have h := (((hl.sub_const (log ((Tinf + Ti) / (Ti - Tinf)))).add
    ((ha.sub_const (arctan (Ti / Tinf))).const_mul 2)).const_mul
    (C / (4 * eps * sig * A * Tinf ^ 3)))
  unfold coolingTime
  convert h using 1
  have h4 : T ^ 4 - Tinf ^ 4 ≠ 0 := by
    have : Tinf ^ 4 < T ^ 4 := by
      apply pow_lt_pow_left₀ hT hTinf.le (by norm_num)
    linarith
  have h5 : T ^ 2 + Tinf ^ 2 ≠ 0 := by positivity
  have h6 : 1 + (T / Tinf) ^ 2 ≠ 0 := by positivity
  have hfac : T ^ 4 - Tinf ^ 4 = (T - Tinf) * (Tinf + T) * (T ^ 2 + Tinf ^ 2) := by ring
  rw [hfac]
  field_simp
  ring

/-- **Any cooling curve obeys the spec.** If `C T'(t) = −εσA(T⁴ − T_∞⁴)` for `t > 0`,
`T(t) > T_∞`, and `T` is continuous at `0` from the right with `T(0) = T_i`, then
`t = coolingTime(T(t))` for every `t ≥ 0`. -/
theorem coolingTime_of_curve {Tc : ℝ → ℝ} {C A eps sig Tinf : ℝ} (hC : C ≠ 0) (hε : eps ≠ 0)
    (hs : sig ≠ 0) (hA : A ≠ 0) (hTinf : 0 < Tinf) (habove : ∀ t, 0 ≤ t → Tinf < Tc t)
    (hcont : ContinuousWithinAt Tc (Ici 0) 0)
    (hode : ∀ t, 0 < t → HasDerivAt Tc (-(eps * sig * A * (Tc t ^ 4 - Tinf ^ 4)) / C) t)
    (t : ℝ) (ht : 0 ≤ t) : t = coolingTime C A eps sig Tinf (Tc t) (Tc 0) := by
  set g : ℝ → ℝ := fun t => coolingTime C A eps sig Tinf (Tc t) (Tc 0) with hg
  -- g has derivative 1 on (0, ∞)
  have hd : ∀ s, 0 < s → HasDerivAt g 1 s := by
    intro s hs0
    have hT := habove s hs0.le
    have h := (coolingTime_hasDerivAt C A eps sig Tinf (Tc 0) (Tc s) hε hs hA hTinf hT).comp s
      (hode s hs0)
    have h4 : Tc s ^ 4 - Tinf ^ 4 ≠ 0 := by
      have : Tinf ^ 4 < Tc s ^ 4 := pow_lt_pow_left₀ hT hTinf.le (by norm_num)
      linarith
    have h' : HasDerivAt g (-C / (eps * sig * A * (Tc s ^ 4 - Tinf ^ 4)) *
        (-(eps * sig * A * (Tc s ^ 4 - Tinf ^ 4)) / C)) s := h
    convert h' using 1
    field_simp
  -- so g t − t is constant on (0, ∞)
  have hconst : ∀ s, 0 < s → g t - t = g s - s ∨ t = 0 := by
    intro s hs0
    rcases ht.lt_or_eq with htpos | ht0
    · left
      have := eq_of_hasDerivAt_eq_Ioi (f := fun x => g x - x) (g := fun _ => g s - s)
        (f' := fun _ => 0) hs0
        (fun x hx => by
          have h2 := (hd x hx).sub (hasDerivAt_id' x)
          rw [sub_self] at h2
          exact h2)
        (fun x _ => hasDerivAt_const x _) rfl t htpos
      simpa using this
    · right; exact ht0.symm
  -- and g s − s → g 0 − 0 = 0 as s → 0⁺
  have hcg : ContinuousWithinAt g (Ici 0) 0 := by
    have hT0 := habove 0 le_rfl
    have hcT : ContinuousAt (fun T => coolingTime C A eps sig Tinf T (Tc 0)) (Tc 0) :=
      (coolingTime_hasDerivAt C A eps sig Tinf (Tc 0) (Tc 0) hε hs hA hTinf hT0).continuousAt
    exact hcT.comp_continuousWithinAt hcont
  have hlim : Tendsto (fun s => g s - s) (𝓝[>] 0) (𝓝 (g 0 - 0)) :=
    ((hcg.mono Ioi_subset_Ici_self).sub
      ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds))
  have hg0 : g 0 = 0 := coolingTime_initial C A eps sig Tinf (Tc 0)
  rw [hg0, sub_zero] at hlim
  rcases ht.lt_or_eq with htpos | ht0
  · have hc : Tendsto (fun s => g s - s) (𝓝[>] 0) (𝓝 (g t - t)) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs =>
        ((hconst s hs).resolve_right htpos.ne'))
    have := tendsto_nhds_unique hc hlim
    simp only [hg] at this
    linarith
  · subst ht0
    simp only [hg] at hg0
    rw [hg0]

end Stoodfast.Physics.Thermo

end

#print axioms Stoodfast.Physics.Thermo.coolingTime_hasDerivAt
#print axioms Stoodfast.Physics.Thermo.coolingTime_initial
#print axioms Stoodfast.Physics.Thermo.coolingTime_of_curve
