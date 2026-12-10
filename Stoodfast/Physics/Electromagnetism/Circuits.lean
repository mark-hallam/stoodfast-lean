/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Dimension

/-!
# Physics layer · electromagnetism · RC and RL transients (lumped circuits)

**The model.** Kirchhoff's voltage law for a source `V` in series with a resistor `R` and a
capacitor `C` (charge `q`) gives `R dq/dt + q/C = V`; with an inductor `L` instead (current
`I`) it gives `L dI/dt + R I = V`. Both are the relaxation equation

  `dy/dt = (y∞ − y) / τ`

with time constant `τ = R C` (respectively `τ = L/R`) and final value `y∞ = C V`
(respectively `V/R`). Sources: D. J. Griffiths, *Introduction to Electrodynamics*, 4th ed.
(Cambridge, 2017), problem on RC circuits in ch. 7 and §7.2.3 (self-inductance; RL circuit
example 7.13, number to check); P. Horowitz and W. Hill, *The Art of Electronics*, 3rd ed.
(Cambridge, 2015), §1.4.2 (RC circuits; section number to check).

## Main definitions

* `Relaxes`: the relaxation equation `y' = (y∞ − y)/τ` holds at every time.

## Main results

* `relaxation_unique` (core lemma): every solution of `y' = (y∞ − y)/τ` on all of `ℝ`
  (τ ≠ 0) is `y(t) = y∞ + (y(0) − y∞) e^{−t/τ}`.
* `relaxation_solves`: that function does solve the relaxation equation (existence).
* `rc_charging`: a capacitor charged from `q(0) = 0` through `R` has
  `q(t) = C V (1 − e^{−t/(RC)})`.
* `rl_rise`: an inductor energised from `I(0) = 0` has `I(t) = (V/R)(1 − e^{−R t/L})`.
* `dim_RC`: the RC time constant has the dimension of time.
* `dim_L_over_R`: the RL time constant `L/R` has the dimension of time.

## Assumptions

Ideal lumped elements, constant `V`, `R, C, L ≠ 0`.

## Not proved

Anything about distributed circuits or radiation.
-/

noncomputable section

namespace Stoodfast.Physics.EM

open Real

/-- The relaxation equation `y' = (y∞ − y)/τ` at every time. -/
def Relaxes (τ yinf : ℝ) (y : ℝ → ℝ) : Prop := ∀ t, HasDerivAt y ((yinf - y t) / τ) t

/-- **Uniqueness of the relaxation solution.** -/
theorem relaxation_unique {τ yinf : ℝ} (hτ : τ ≠ 0) {y : ℝ → ℝ} (hy : Relaxes τ yinf y) (t : ℝ) :
    y t = yinf + (y 0 - yinf) * exp (-t / τ) := by
  have hd : ∀ s, HasDerivAt (fun s => (y s - yinf) * exp (s / τ)) 0 s := by
    intro s
    have h1 := (hy s).sub_const yinf
    have h2 := ((hasDerivAt_id' s).div_const τ).exp
    have := h1.mul h2
    convert this using 1
    field_simp
    ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
    t 0
  simp only [zero_div, exp_zero, mul_one] at hc
  have : y t - yinf = (y 0 - yinf) * exp (-t / τ) := by
    rw [← hc, mul_assoc, ← exp_add]
    have : t / τ + -t / τ = 0 := by ring
    rw [this, exp_zero, mul_one]
  linarith

/-- **Existence.** `y∞ + (y₀ − y∞) e^{−t/τ}` solves the relaxation equation. -/
theorem relaxation_solves {τ : ℝ} (hτ : τ ≠ 0) (yinf y0 : ℝ) :
    Relaxes τ yinf (fun t => yinf + (y0 - yinf) * exp (-t / τ)) := by
  intro t
  have := ((((hasDerivAt_neg t)).div_const τ).exp.const_mul (y0 - yinf)).const_add yinf
  convert this using 1
  field_simp
  ring

/-- **RC charging.** If `R dq/dt + q/C = V` for all `t` and `q(0) = 0`, then
`q(t) = C V (1 − e^{−t/(R C)})`. -/
theorem rc_charging {R C V : ℝ} (hR : R ≠ 0) (hC : C ≠ 0) {q : ℝ → ℝ}
    (hq : ∀ t, HasDerivAt q ((V - q t / C) / R) t) (h0 : q 0 = 0) (t : ℝ) :
    q t = C * V * (1 - exp (-t / (R * C))) := by
  have hrel : Relaxes (R * C) (C * V) q := by
    intro t
    convert hq t using 1
    field_simp
  rw [relaxation_unique (mul_ne_zero hR hC) hrel t, h0]
  ring

/-- **RL current rise.** If `L dI/dt + R I = V` for all `t` and `I(0) = 0`, then
`I(t) = (V/R)(1 − e^{−R t / L})`. -/
theorem rl_rise {R L V : ℝ} (hR : R ≠ 0) (hL : L ≠ 0) {I : ℝ → ℝ}
    (hI : ∀ t, HasDerivAt I ((V - R * I t) / L) t) (h0 : I 0 = 0) (t : ℝ) :
    I t = V / R * (1 - exp (-(R * t) / L)) := by
  have hrel : Relaxes (L / R) (V / R) I := by
    intro t
    convert hI t using 1
    field_simp
  rw [relaxation_unique (div_ne_zero hL hR) hrel t, h0]
  have : -t / (L / R) = -(R * t) / L := by field_simp
  rw [this]
  ring

open Stoodfast.Dim in
/-- `R C` is a time: ohm times farad is second. -/
theorem dim_RC : (voltage / I) * (charge / voltage) = T := by dim_eq

open Stoodfast.Dim in
/-- `L / R` is a time: henry over ohm is second. -/
theorem dim_L_over_R : (voltage * T / I) / (voltage / I) = T := by dim_eq

end Stoodfast.Physics.EM

end

#print axioms Stoodfast.Physics.EM.relaxation_unique
#print axioms Stoodfast.Physics.EM.relaxation_solves
#print axioms Stoodfast.Physics.EM.rc_charging
#print axioms Stoodfast.Physics.EM.rl_rise
