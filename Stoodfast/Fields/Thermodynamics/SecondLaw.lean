/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Mathlib

/-!
# Fields · thermodynamics · two-reservoir devices: Carnot limits and lost work

A device exchanges heat `Q_h` with a reservoir at absolute temperature `T_h` and `Q_c` with a
reservoir at `T_c`, in steady or cyclic operation. The first law gives the work `W = Q_h − Q_c`.
The entropy generated is `S_gen = Q_c/T_c − Q_h/T_h`; the second law says `S_gen ≥ 0`, with
equality for a reversible device (H. B. Callen, *Thermodynamics and an Introduction to
Thermostatistics*, 2nd ed., Wiley 1985, chapter 4 — to check).

## Main results

* `carnot_efficiency`: reversible engine, `W/Q_h = 1 − T_c/T_h` (spec `carnot-efficiency`).
* `efficiency_le_carnot`: any engine with `S_gen ≥ 0` has `W/Q_h ≤ 1 − T_c/T_h`.
* `carnot_cop`: reversible refrigerator, `Q_c/W = T_c/(T_h − T_c)`
  (spec `carnot-refrigeration-cop`).
* `cop_le_carnot`: any refrigerator with `S_gen ≥ 0` has `Q_c/W ≤ T_c/(T_h − T_c)`.
* `gouy_stodola`: the work lost against the reversible device is `T₀ S_gen`
  (spec `gouy-stodola-irreversibility`), for an engine rejecting heat to the ambient at `T₀`.

## Assumptions

Two reservoirs at fixed temperatures; steady or cyclic operation, so the device's own energy
and entropy do not change; the first law and the entropy balance in the forms above. The
second law enters only as the hypothesis `S_gen ≥ 0` (or `= 0`).

## Not proved

The second law itself; the Gouy–Stodola theorem for general control volumes with many heat
and mass streams (only the two-reservoir engine is treated).
-/

namespace Stoodfast.Fields.Thermodynamics.SecondLaw

/-- **Carnot efficiency** (spec `carnot-efficiency`). A reversible engine (zero entropy
generation, `Q_h/T_h = Q_c/T_c`) converts the fraction `1 − T_c/T_h` of the heat it takes in
into work `Q_h − Q_c`. -/
theorem carnot_efficiency {Qh Qc Th Tc : ℝ} (hQh : Qh ≠ 0) (hTh : Th ≠ 0) (hTc : Tc ≠ 0)
    (hrev : Qh / Th = Qc / Tc) : (Qh - Qc) / Qh = 1 - Tc / Th := by
  have hQc : Qc = Qh * Tc / Th := by
    field_simp at hrev ⊢
    linear_combination -hrev
  rw [hQc]
  field_simp

/-- **Carnot's theorem.** With non-negative entropy generation `Q_c/T_c − Q_h/T_h ≥ 0`, no
engine between the two reservoirs beats the Carnot efficiency. -/
theorem efficiency_le_carnot {Qh Qc Th Tc : ℝ} (hQh : 0 < Qh) (hTh : 0 < Th) (hTc : 0 < Tc)
    (hsecond : Qh / Th ≤ Qc / Tc) : (Qh - Qc) / Qh ≤ 1 - Tc / Th := by
  rw [div_le_div_iff₀ hTh hTc] at hsecond
  rw [sub_div, div_self hQh.ne']
  have : Tc / Th ≤ Qc / Qh := by
    rw [div_le_div_iff₀ hTh hQh]
    linarith
  linarith

/-- **Carnot refrigerator** (spec `carnot-refrigeration-cop`). A reversible refrigerator
(`Q_h/T_h = Q_c/T_c`) lifts heat `Q_c` from the cold reservoir for work `Q_h − Q_c`, with
coefficient of performance `T_c/(T_h − T_c)`. -/
theorem carnot_cop {Qh Qc Th Tc : ℝ} (hQc : Qc ≠ 0) (hTh : Th ≠ 0) (hTc : Tc ≠ 0)
    (hlift : Th ≠ Tc) (hrev : Qh / Th = Qc / Tc) : Qc / (Qh - Qc) = Tc / (Th - Tc) := by
  have hQh : Qh = Qc * Th / Tc := by
    field_simp at hrev ⊢
    linear_combination hrev
  have h1 : Th - Tc ≠ 0 := sub_ne_zero.mpr hlift
  have h2 : Qc * Th / Tc - Qc = Qc * (Th - Tc) / Tc := by
    field_simp
  rw [hQh, h2]
  field_simp

/-- **No refrigerator beats the Carnot coefficient of performance.** With non-negative
entropy generation `Q_h/T_h − Q_c/T_c ≥ 0` and `T_h > T_c`, `Q_c/W ≤ T_c/(T_h − T_c)`. -/
theorem cop_le_carnot {Qh Qc Th Tc : ℝ} (hQc : 0 < Qc) (hTc : 0 < Tc) (hlift : Tc < Th)
    (hsecond : Qc / Tc ≤ Qh / Th) : Qc / (Qh - Qc) ≤ Tc / (Th - Tc) := by
  have hTh : 0 < Th := hTc.trans hlift
  rw [div_le_div_iff₀ hTc hTh] at hsecond
  have hW : 0 < Qh - Qc := by
    have : Qc * Tc < Qh * Tc := by nlinarith
    have := lt_of_mul_lt_mul_right this hTc.le
    linarith
  rw [div_le_div_iff₀ hW (by linarith)]
  nlinarith

/-- **Gouy–Stodola** (spec `gouy-stodola-irreversibility`). An engine takes `Q_h` at `T_h`
and rejects `Q₀` to the ambient at `T₀`, generating entropy `S_gen = Q₀/T₀ − Q_h/T_h`. Its work
`Q_h − Q₀` falls short of the reversible work `Q_h (1 − T₀/T_h)` by exactly `T₀ S_gen`. -/
theorem gouy_stodola {Qh Q0 Th T0 Sgen : ℝ} (hTh : Th ≠ 0) (hT0 : T0 ≠ 0)
    (hS : Sgen = Q0 / T0 - Qh / Th) : Qh * (1 - T0 / Th) - (Qh - Q0) = T0 * Sgen := by
  rw [hS]
  field_simp
  ring

end Stoodfast.Fields.Thermodynamics.SecondLaw

#print axioms Stoodfast.Fields.Thermodynamics.SecondLaw.carnot_efficiency
#print axioms Stoodfast.Fields.Thermodynamics.SecondLaw.efficiency_le_carnot
#print axioms Stoodfast.Fields.Thermodynamics.SecondLaw.carnot_cop
#print axioms Stoodfast.Fields.Thermodynamics.SecondLaw.cop_le_carnot
#print axioms Stoodfast.Fields.Thermodynamics.SecondLaw.gouy_stodola
