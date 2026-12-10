/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Continuum.IsentropicFlow

/-!
# Fields · fluids · the area–Mach-number relation of quasi-one-dimensional isentropic flow

**The spec.** The supersonic Mach number in a nozzle at area ratio `AR = A/A* > 1` is
`M = exp(x)` where `x > 0` is the root of

  `F(x) = (γ + 1)/(2(γ − 1)) · ln(2/(γ + 1) · (1 + (γ − 1)/2 · e^{2x})) − x − ln AR`.

## Main results

* `areaRatio_derived` (derivation through the root): for two stations of steady isentropic flow
  of a perfect gas with the same stagnation temperature (energy conservation, root
  `stagnationTemperature`) and the same isentrope (root `Isentrope`), where the second station
  is sonic, mass conservation `ρ u A = ρ* u* A*` gives
  `A/A* = (1/M) (2/(γ + 1) · (1 + (γ − 1)/2 M²))^{(γ+1)/(2(γ−1))}`
  (Anderson, *Modern Compressible Flow*, 3rd ed., 2003, §5.4, eq. 5.20, to check).
* `areaMachLog_eq`: `F(ln M) = ln(A/A*(M)) − ln AR`, so `F(ln M) = 0 ↔ A/A*(M) = AR`.
* `areaMach_existsUnique` (well-posedness): for `γ > 1` and `AR > 1`, `F` has exactly one root
  with `x > 0` (one supersonic Mach number `M > 1`).

## Not proved

The two stated limits (hypersonic exit and near-throat expansions); the
subsonic branch.
-/

noncomputable section

namespace Stoodfast.Fields.Fluids.AreaMach

open Real Set Filter Topology
open Stoodfast.Physics.Continuum

/-- The area ratio `A/A*` as a function of Mach number. -/
def areaRatio (γ M : ℝ) : ℝ :=
  1 / M * (2 / (γ + 1) * (1 + (γ - 1) / 2 * M ^ 2)) ^ ((γ + 1) / (2 * (γ - 1)))

/-- The spec's root function `F(x)` (with `x = ln M`). -/
def areaMachLog (γ AR x : ℝ) : ℝ :=
  (γ + 1) / (2 * (γ - 1)) * log (2 / (γ + 1) * (1 + (γ - 1) / 2 * exp (2 * x))) - x - log AR

/-- `F(ln M) = ln(A/A*(M)) − ln AR`. -/
theorem areaMachLog_eq {γ M AR : ℝ} (hγ : 1 < γ) (hM : 0 < M) :
    areaMachLog γ AR (log M) = log (areaRatio γ M) - log AR := by
  have hγ1 : 0 < γ - 1 := by linarith
  have hX : 0 < 2 / (γ + 1) * (1 + (γ - 1) / 2 * M ^ 2) := by
    have : 0 < γ + 1 := by linarith
    positivity
  have he : exp (2 * log M) = M ^ 2 := by
    rw [show 2 * log M = log (M ^ 2) by rw [log_pow]; norm_num, exp_log (by positivity)]
  unfold areaMachLog areaRatio
  rw [he, log_mul (x := 1 / M)
    (y := (2 / (γ + 1) * (1 + (γ - 1) / 2 * M ^ 2)) ^ ((γ + 1) / (2 * (γ - 1))))
    (by positivity) (by positivity), log_rpow hX, one_div, log_inv]
  ring

/-- **Derived (area–Mach relation).** Two stations with temperatures `T, Tₛ > 0`, speeds `u > 0`,
`uₛ`, equal stagnation temperatures, pressures on one isentrope `P` (densities `P(T)/(R T)`),
the starred station sonic (`uₛ² = γ R Tₛ`) and equal mass flow `ρ u A = ρₛ uₛ Aₛ` have
`A / Aₛ = areaRatio γ M` with `M = u/√(γ R T)`. -/
theorem areaRatio_derived {γ R T Ts u us A As : ℝ} (hγ : 1 < γ) (hR : 0 < R) (hT : 0 < T)
    (hTs : 0 < Ts) (hu : 0 < u) (hus : 0 < us) (hAs : As ≠ 0) {P : ℝ → ℝ} (hP : Isentrope γ P)
    (hP0 : 0 < P T)
    (hT0 : stagnationTemperature γ R T u = stagnationTemperature γ R Ts us)
    (hsonic : us ^ 2 = γ * R * Ts)
    (hmass : P T / (R * T) * u * A = P Ts / (R * Ts) * us * As) :
    A / As = areaRatio γ (u / sqrt (γ * R * T)) := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := by linarith
  have hγ2 : 0 < γ + 1 := by linarith
  set M := u / sqrt (γ * R * T) with hMdef
  have hsq : sqrt (γ * R * T) ^ 2 = γ * R * T := sq_sqrt (by positivity)
  have hsqpos : 0 < sqrt (γ * R * T) := sqrt_pos.2 (by positivity)
  have hM : 0 < M := div_pos hu hsqpos
  have hM2 : machSq γ R T u = M ^ 2 := by
    rw [machSq, hMdef, div_pow, hsq]
  -- temperature ratio from energy conservation: `Ts / T = X / X*`
  set X := 1 + (γ - 1) / 2 * M ^ 2 with hX
  have hXpos : 0 < X := by positivity
  have r1 := stagnationTemperature_ratio hγ hR hT u
  have r2 := stagnationTemperature_ratio hγ hR hTs us
  have hMs : machSq γ R Ts us = 1 := by rw [machSq, hsonic]; field_simp
  rw [hM2] at r1
  rw [hMs] at r2
  have hratio : Ts / T = 2 / (γ + 1) * X := by
    rw [div_eq_iff hT.ne'] at r1
    rw [div_eq_iff hTs.ne'] at r2
    have : Ts * ((γ + 1) / 2) = T * X := by rw [hX]; linarith
    field_simp
    linarith
  set Y := 2 / (γ + 1) * X with hY
  have hYpos : 0 < Y := by positivity
  -- density ratio along the isentrope
  have hPs : P Ts = P T * (Ts / T) ^ (γ / (γ - 1)) := isentrope_eq hP hT hTs
  -- speed ratio
  have hus' : us = sqrt (Ts / T) * sqrt (γ * R * T) := by
    rw [← sqrt_mul (by positivity), show Ts / T * (γ * R * T) = γ * R * Ts by field_simp]
    rw [← hsonic, sqrt_sq hus.le]
  have hu' : u = M * sqrt (γ * R * T) := by rw [hMdef]; field_simp
  rw [hratio] at hPs hus'
  -- `A / As = Y^{1/(γ−1)} √Y / M`
  have key : A / As = Y ^ (1 / (γ - 1)) * sqrt Y / M := by
    rw [div_eq_iff hAs]
    have h1 : Y ^ (γ / (γ - 1)) = Y * Y ^ (1 / (γ - 1)) := by
      rw [← rpow_one_add' hYpos.le]
      · congr 1; field_simp; ring
      · have : 0 < 1 + 1 / (γ - 1) := by positivity
        exact this.ne'
    rw [hPs, h1, hus', hu'] at hmass
    have hTs' : Ts = T * Y := by rw [← hratio]; field_simp
    rw [hTs'] at hmass
    have hPT : P T ≠ 0 := hP0.ne'
    have hsY : 0 < sqrt Y := sqrt_pos.2 hYpos
    have hYr : 0 < Y ^ (1 / (γ - 1)) := rpow_pos_of_pos hYpos _
    field_simp at hmass ⊢
    linear_combination hmass
  rw [key, areaRatio, ← hY]
  rw [sqrt_eq_rpow, ← rpow_add hYpos]
  have : 1 / (γ - 1) + 1 / 2 = (γ + 1) / (2 * (γ - 1)) := by field_simp; ring
  rw [this]
  ring

/-- **Well-posedness.** For `γ > 1` and `AR > 1` the spec's equation `F(x) = 0` has exactly one
root `x > 0`. -/
theorem areaMach_existsUnique {γ AR : ℝ} (hγ : 1 < γ) (hAR : 1 < AR) :
    ∃! x, 0 < x ∧ areaMachLog γ AR x = 0 := by
  have hγ1 : 0 < γ - 1 := by linarith
  have hγ2 : 0 < γ + 1 := by linarith
  set k := (γ + 1) / (2 * (γ - 1)) with hk
  have hk0 : 0 < k := by positivity
  have harg : ∀ x : ℝ, 0 < 2 / (γ + 1) * (1 + (γ - 1) / 2 * exp (2 * x)) := fun x => by positivity
  have hcont : Continuous (areaMachLog γ AR) := by
    unfold areaMachLog
    exact ((continuous_const.mul (Continuous.log (by fun_prop) (fun x => (harg x).ne'))).sub
      continuous_id).sub continuous_const
  -- derivative `(e^{2x} − 1)/(1 + (γ − 1)/2 e^{2x})`
  have hderiv : ∀ x, HasDerivAt (areaMachLog γ AR)
      ((exp (2 * x) - 1) / (1 + (γ - 1) / 2 * exp (2 * x))) x := by
    intro x
    have he : HasDerivAt (fun x : ℝ => exp (2 * x)) (exp (2 * x) * 2) x := by
      simpa using ((hasDerivAt_id' x).const_mul 2).exp
    have hin : HasDerivAt (fun x : ℝ => 2 / (γ + 1) * (1 + (γ - 1) / 2 * exp (2 * x)))
        (2 / (γ + 1) * ((γ - 1) / 2 * (exp (2 * x) * 2))) x :=
      ((he.const_mul ((γ - 1) / 2)).const_add 1).const_mul (2 / (γ + 1))
    have := (((hin.log (harg x).ne').const_mul k).sub (hasDerivAt_id' x)).sub_const (log AR)
    refine this.congr_deriv ?_
    have hden : 0 < 1 + (γ - 1) / 2 * exp (2 * x) := by positivity
    rw [hk]
    field_simp
    ring
  have hmono : StrictMonoOn (areaMachLog γ AR) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn
    intro x hx
    rw [interior_Ici] at hx
    have hx : 0 < x := hx
    rw [(hderiv x).deriv]
    have : 1 < exp (2 * x) := one_lt_exp_iff.2 (by linarith)
    have : 0 < 1 + (γ - 1) / 2 * exp (2 * x) := by positivity
    apply div_pos <;> linarith
  have h0 : areaMachLog γ AR 0 < 0 := by
    unfold areaMachLog
    simp only [mul_zero, exp_zero, mul_one, sub_zero]
    rw [show 2 / (γ + 1) * (1 + (γ - 1) / 2) = 1 by field_simp; ring, log_one, mul_zero,
      zero_sub, neg_lt_zero]
    exact log_pos hAR
  -- a lower bound `F(x) ≥ 2x/(γ − 1) + c`
  set L := log ((γ - 1) / (γ + 1))
  have hlow : ∀ x, 0 ≤ x → 2 * x / (γ - 1) + (k * L - log AR) ≤ areaMachLog γ AR x := by
    intro x hx
    have hle : (γ - 1) / (γ + 1) * exp (2 * x) ≤ 2 / (γ + 1) * (1 + (γ - 1) / 2 * exp (2 * x)) := by
      have : 0 < 2 / (γ + 1) := by positivity
      rw [show 2 / (γ + 1) * (1 + (γ - 1) / 2 * exp (2 * x)) =
        2 / (γ + 1) + (γ - 1) / (γ + 1) * exp (2 * x) by field_simp]
      linarith
    have hl := log_le_log (by positivity) hle
    rw [log_mul (by positivity) (exp_pos _).ne', log_exp] at hl
    unfold areaMachLog
    have := mul_le_mul_of_nonneg_left hl hk0.le
    have e : 2 * x / (γ - 1) = k * (2 * x) - x := by rw [hk]; field_simp; ring
    rw [e]
    linarith
  set x1 := max 0 ((γ - 1) / 2 * (log AR - k * L)) + 1
  have hx1 : 0 < x1 := by positivity
  have hF1 : 0 < areaMachLog γ AR x1 := by
    have := hlow x1 hx1.le
    have h2 : (γ - 1) / 2 * (log AR - k * L) < x1 :=
      lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    have : log AR - k * L < 2 * x1 / (γ - 1) := by
      rw [lt_div_iff₀ hγ1]; nlinarith
    linarith
  obtain ⟨x, hxI, hx⟩ := intermediate_value_Icc hx1.le hcont.continuousOn ⟨h0.le, hF1.le⟩
  have hxpos : 0 < x := by
    rcases eq_or_lt_of_le hxI.1 with h | h
    · subst h; linarith
    · exact h
  refine ⟨x, ⟨hxpos, hx⟩, fun y ⟨hy, hy0⟩ => ?_⟩
  exact hmono.injOn (le_of_lt hy) (le_of_lt hxpos) (hy0.trans hx.symm)

end Stoodfast.Fields.Fluids.AreaMach

end

#print axioms Stoodfast.Fields.Fluids.AreaMach.areaMachLog_eq
#print axioms Stoodfast.Fields.Fluids.AreaMach.areaRatio_derived
#print axioms Stoodfast.Fields.Fluids.AreaMach.areaMach_existsUnique
