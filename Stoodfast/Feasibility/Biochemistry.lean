/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Kinetics.MassAction

/-!
# Biochemistry, through the chemistry layer: the Michaelis–Menten rate law

**What the formula says.** An enzyme `E` turns a substrate `S` into a product `P` at rate

  `v = V_max · [S] / (K_M + [S])`,  with `V_max = k₂ · E₀` and `K_M = (k₋₁ + k₂) / k₁`.

**Why this file exists.** It tests the layered design: the formula is *not* stated on its
own. It is derived from the chemistry layer's law of mass action
(`Stoodfast.Physics.Kinetics.massActionRate`) applied to the mechanism

  `E + S ⇌ ES → E + P`   (rate constants `k₁` forward, `k₋₁` back, `k₂` catalytic).

## References

* L. Michaelis and M. L. Menten, *Biochem. Z.* 49, 333 (1913) — the rate law.
* G. E. Briggs and J. B. S. Haldane, *Biochem. J.* 19, 338 (1925) — the steady-state
  derivation used here, with `K_M = (k₋₁ + k₂)/k₁`.
* J. M. Berg, J. L. Tymoczko, G. J. Gatto and L. Stryer, *Biochemistry*, 8th ed.
  (W. H. Freeman, 2015), Section 8.4 (the Michaelis–Menten model).

## Main results

* `enzyme_conserved`: total enzyme `[E] + [ES]` never changes. This is *derived* from the
  mass-action equations, not assumed.
* `substrate_conserved`: `[S] + [ES] + [P]` never changes (no matter is lost).
* `complex_steady_state`: at any instant when the complex is steady (`d[ES]/dt = 0`),
  `[ES] = E₀ [S] / (K_M + [S])`.
* `michaelis_menten`: at such an instant the product forms at exactly
  `V_max [S] / (K_M + [S])`.
* `half_max_at_Km`: the rate is half of `V_max` when `[S] = K_M`.
* `rate_lt_Vmax`: the rate never reaches `V_max`.
* `dim_Km`, `dim_Vmax`: units of `K_M` (a concentration) and `V_max` (a reaction rate).

## Honest limit

The steady state is an approximation (good when enzyme is scarce compared
with substrate). Lean proves the rate law holds *exactly at instants where `d[ES]/dt = 0`*.
It does not prove how close the true rate stays to the law in between; that needs
singular-perturbation analysis, which is not done here.
-/

noncomputable section

namespace Stoodfast.Feasibility.Biochemistry

open Stoodfast.Physics.Kinetics

/-- The enzyme mechanism `E + S ⇌ ES → E + P` under the law of mass action
(Briggs & Haldane 1925; Berg et al., *Biochemistry*, §8.4). `E S C P` are the
concentrations of free enzyme, substrate, complex `ES` and product over time. Each step's
rate comes from the chemistry layer's `massActionRate`. -/
structure Mechanism (k₁ km₁ k₂ : ℝ) (E S C P : ℝ → ℝ) : Prop where
  /-- Free enzyme is used by binding and released by unbinding and by catalysis. -/
  dE : ∀ t, HasDerivAt E
    (-(massActionRate k₁ [E t, S t]) + massActionRate km₁ [C t] + massActionRate k₂ [C t]) t
  /-- Substrate is used by binding and released by unbinding. -/
  dS : ∀ t, HasDerivAt S (-(massActionRate k₁ [E t, S t]) + massActionRate km₁ [C t]) t
  /-- The complex `ES` forms by binding and is lost by unbinding and by catalysis. -/
  dC : ∀ t, HasDerivAt C
    (massActionRate k₁ [E t, S t] - massActionRate km₁ [C t] - massActionRate k₂ [C t]) t
  /-- Product forms by the catalytic step. -/
  dP : ∀ t, HasDerivAt P (massActionRate k₂ [C t]) t

/-- Michaelis constant `K_M = (k₋₁ + k₂) / k₁` (Briggs & Haldane 1925). -/
def Km (k₁ km₁ k₂ : ℝ) : ℝ := (km₁ + k₂) / k₁

/-- Maximum rate `V_max = k₂ · E₀`. -/
def Vmax (k₂ E₀ : ℝ) : ℝ := k₂ * E₀

variable {k₁ km₁ k₂ : ℝ} {E S C P : ℝ → ℝ}

/-- **Enzyme is conserved**: `[E] + [ES]` is constant in time. -/
theorem enzyme_conserved (h : Mechanism k₁ km₁ k₂ E S C P) (t : ℝ) :
    E t + C t = E 0 + C 0 := by
  have hd : ∀ s, HasDerivAt (fun s => E s + C s) 0 s := by
    intro s
    have := (h.dE s).add (h.dC s)
    convert this using 1
    ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- **Matter is conserved**: `[S] + [ES] + [P]` is constant in time. -/
theorem substrate_conserved (h : Mechanism k₁ km₁ k₂ E S C P) (t : ℝ) :
    S t + C t + P t = S 0 + C 0 + P 0 := by
  have hd : ∀ s, HasDerivAt (fun s => S s + C s + P s) 0 s := by
    intro s
    have := ((h.dS s).add (h.dC s)).add (h.dP s)
    convert this using 1
    ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- **Steady-state complex concentration.** If `d[ES]/dt = 0` at time `t`, then
`[ES] = E₀ [S] / (K_M + [S])`, where `E₀` is the total enzyme. -/
theorem complex_steady_state (h : Mechanism k₁ km₁ k₂ E S C P) (t : ℝ) (hk₁ : k₁ ≠ 0)
    (hden : Km k₁ km₁ k₂ + S t ≠ 0) (hss : deriv C t = 0) :
    C t = (E 0 + C 0) * S t / (Km k₁ km₁ k₂ + S t) := by
  have h1 := (h.dC t).deriv
  rw [hss] at h1
  simp only [massActionRate_two, massActionRate_one] at h1
  have hE : E t = E 0 + C 0 - C t := by linarith [enzyme_conserved h t]
  rw [hE] at h1
  rw [eq_div_iff hden]
  simp only [Km]
  field_simp
  linarith

/-- **Michaelis–Menten rate law**, derived from mass action. At any instant when the
complex is steady, the product forms at rate `V_max [S] / (K_M + [S])`. -/
theorem michaelis_menten (h : Mechanism k₁ km₁ k₂ E S C P) (t : ℝ) (hk₁ : k₁ ≠ 0)
    (hden : Km k₁ km₁ k₂ + S t ≠ 0) (hss : deriv C t = 0) :
    deriv P t = Vmax k₂ (E 0 + C 0) * S t / (Km k₁ km₁ k₂ + S t) := by
  rw [(h.dP t).deriv, massActionRate_one, complex_steady_state h t hk₁ hden hss, Vmax]
  ring

/-- The rate law as a function of substrate concentration `s`. -/
def rate (Vm K s : ℝ) : ℝ := Vm * s / (K + s)

/-- At `[S] = K_M` the rate is exactly half of `V_max`. -/
theorem half_max_at_Km (Vm K : ℝ) (hK : K ≠ 0) : rate Vm K K = Vm / 2 := by
  simp only [rate]; field_simp; ring

/-- The rate never reaches `V_max` (for positive `V_max`, `K_M` and non-negative `[S]`). -/
theorem rate_lt_Vmax (Vm K s : ℝ) (hV : 0 < Vm) (hK : 0 < K) (hs : 0 ≤ s) :
    rate Vm K s < Vm := by
  simp only [rate]
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-! ## Units -/

open Dim

/-- `K_M = (k₋₁ + k₂)/k₁` is a concentration: (1/time) over (1/(concentration · time)). -/
theorem dim_Km : T⁻¹ / (concentration⁻¹ * T⁻¹) = concentration := by dim_eq

/-- `V_max = k₂ E₀` is a reaction rate: concentration per time. -/
theorem dim_Vmax : T⁻¹ * concentration = dimRate := by dim_eq

end Stoodfast.Feasibility.Biochemistry

end

#print axioms Stoodfast.Feasibility.Biochemistry.enzyme_conserved
#print axioms Stoodfast.Feasibility.Biochemistry.michaelis_menten
#print axioms Stoodfast.Feasibility.Biochemistry.rate_lt_Vmax
