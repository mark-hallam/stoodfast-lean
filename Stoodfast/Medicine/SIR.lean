/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Kinetics.MassAction

/-!
# Medicine layer · the SIR epidemic model (Kermack–McKendrick)

**The model.** A closed population is split into susceptible `S`, infectious `I` and removed
`R`. New infections arise from encounters of susceptibles with infectious people at the
mass-action rate `β S I` (the physics layer's `massActionRate β [S, I]`, the same law that
governs a bimolecular reaction), and infectious people are removed at the first-order rate
`γ I`:

  `S' = −β S I`,  `I' = β S I − γ I`,  `R' = γ I`.

With population size `N = S + I + R` the basic reproduction number is `R₀ = β N/γ`.

## Honest status

An idealised model: homogeneous mixing, constant rates, no births or
deaths, permanent immunity, an infinite-population (deterministic) limit. Lean proves the
model's internal consequences, not that any real epidemic follows it.

## Main results

* `sir_total`: `S + I + R` is constant (derived from the equations).
* `sir_S_pos`, `sir_I_pos`: positive initial `S` and `I` stay positive for all time (each
  is its initial value times an exponential of an integral; fundamental theorem of calculus).
* `sir_S_antitone`: susceptibles never increase (for `β ≥ 0`).
* `sir_conserved`: `S + I − (γ/β) ln S` is constant along every solution with `S > 0`.
* `sir_threshold`: the epidemic initially grows, `I'(0) > 0`, if and only if
  `R₀ · S(0)/N > 1`.
* `sir_peak_iff`: `I` is stationary exactly when `S = γ/β = N/R₀`.

## Assumptions

The model equations; `β > 0`, `γ > 0` where stated.

## Not proved

The final-size relation and the limits `t → ∞` (the existence of
`S(∞)`); stochastic or spatial effects; existence of a global solution (solutions are assumed
given).

## References

* W. O. Kermack and A. G. McKendrick, *Proc. R. Soc. Lond. A* 115, 700 (1927).
* J. D. Murray, *Mathematical Biology I: An Introduction*, 3rd ed. (Springer, 2002), section
  10.2 (the simple epidemic model; threshold; the conserved quantity
  `S + I − (γ/β) ln S`) (section to check).
-/

noncomputable section

namespace Stoodfast.Medicine

open Real Set Stoodfast.Physics.Kinetics

/-- The Kermack–McKendrick SIR model with mass-action incidence (Kermack & McKendrick 1927;
Murray §10.2). -/
structure SIRModel (β γ : ℝ) (S I R : ℝ → ℝ) : Prop where
  /-- Susceptibles: `S' = −β S I`. -/
  dS : ∀ t, HasDerivAt S (-(massActionRate β [S t, I t])) t
  /-- Infectious: `I' = β S I − γ I`. -/
  dI : ∀ t, HasDerivAt I (massActionRate β [S t, I t] - massActionRate γ [I t]) t
  /-- Removed: `R' = γ I`. -/
  dR : ∀ t, HasDerivAt R (massActionRate γ [I t]) t

/-- Basic reproduction number `R₀ = β N / γ`. -/
def R0 (β γ N : ℝ) : ℝ := β * N / γ

variable {β γ : ℝ} {S I R : ℝ → ℝ}

/-- **Total population is conserved**: `S + I + R` is constant. -/
theorem sir_total (h : SIRModel β γ S I R) (t : ℝ) : S t + I t + R t = S 0 + I 0 + R 0 := by
  have hd : ∀ s, HasDerivAt (fun s => S s + I s + R s) 0 s := fun s => by
    convert ((h.dS s).add (h.dI s)).add (h.dR s) using 1; ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- A function with `f' = g f` (with `g` continuous) is its initial value times
`exp(∫₀ᵗ g)`: so it never changes sign. -/
theorem eq_mul_exp_integral {f g : ℝ → ℝ} (hg : Continuous g)
    (hf : ∀ t, HasDerivAt f (g t * f t) t) (t : ℝ) :
    f t = f 0 * exp (∫ s in (0:ℝ)..t, g s) := by
  have hG : ∀ t, HasDerivAt (fun t => ∫ s in (0:ℝ)..t, g s) (g t) t := fun t =>
    (hg.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hd : ∀ s, HasDerivAt (fun s => f s * exp (-∫ x in (0:ℝ)..s, g x)) 0 s := by
    intro s
    refine ((hf s).mul (hG s).neg.exp).congr_deriv ?_
    ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simp only [intervalIntegral.integral_same, neg_zero, exp_zero, mul_one] at hc
  rw [← hc, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

/-- **Susceptibles stay positive.** -/
theorem sir_S_pos (h : SIRModel β γ S I R) (hS0 : 0 < S 0) (t : ℝ) : 0 < S t := by
  have hIc : Continuous I := continuous_iff_continuousAt.mpr fun s => (h.dI s).continuousAt
  have := eq_mul_exp_integral (g := fun s => -(β * I s)) (by fun_prop)
    (fun s => (h.dS s).congr_deriv (by simp only [massActionRate_two]; ring)) t
  rw [this]; positivity

/-- **Infectives stay positive.** -/
theorem sir_I_pos (h : SIRModel β γ S I R) (hI0 : 0 < I 0) (t : ℝ) : 0 < I t := by
  have hSc : Continuous S := continuous_iff_continuousAt.mpr fun s => (h.dS s).continuousAt
  have := eq_mul_exp_integral (g := fun s => β * S s - γ) (by fun_prop)
    (fun s => (h.dI s).congr_deriv (by simp only [massActionRate_two, massActionRate_one]; ring)) t
  rw [this]; positivity

/-- **Susceptibles never increase** (for `β ≥ 0` and positive initial `S`, `I`). -/
theorem sir_S_antitone (h : SIRModel β γ S I R) (hβ : 0 ≤ β) (hS0 : 0 < S 0) (hI0 : 0 < I 0) :
    Antitone S := by
  apply antitone_of_deriv_nonpos (fun s => (h.dS s).differentiableAt)
  intro s
  rw [(h.dS s).deriv, massActionRate_two, neg_nonpos]
  have := sir_S_pos h hS0 s; have := sir_I_pos h hI0 s
  positivity

/-- **The Kermack–McKendrick conserved quantity**: `S + I − (γ/β) ln S` is constant along
every solution with `S > 0` throughout (for `β ≠ 0`). -/
theorem sir_conserved (h : SIRModel β γ S I R) (hβ : β ≠ 0) (hS : ∀ t, 0 < S t) (t : ℝ) :
    S t + I t - γ / β * log (S t) = S 0 + I 0 - γ / β * log (S 0) := by
  have hd : ∀ s, HasDerivAt (fun s => S s + I s - γ / β * log (S s)) 0 s := by
    intro s
    have hl := (h.dS s).log (hS s).ne'
    refine (((h.dS s).add (h.dI s)).sub (hl.const_mul (γ / β))).congr_deriv ?_
    simp only [massActionRate_two, massActionRate_one]
    have := (hS s).ne'
    field_simp
    ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- **Threshold theorem.** With `N = S(0) + I(0) + R(0) > 0`, `I(0) > 0` and `γ > 0`, the
number of infectives initially grows if and only if `R₀ · S(0)/N > 1`. -/
theorem sir_threshold (h : SIRModel β γ S I R) (hγ : 0 < γ) (hI0 : 0 < I 0)
    (hN : 0 < S 0 + I 0 + R 0) :
    0 < deriv I 0 ↔ 1 < R0 β γ (S 0 + I 0 + R 0) * S 0 / (S 0 + I 0 + R 0) := by
  rw [(h.dI 0).deriv, massActionRate_two, massActionRate_one, R0]
  have e : β * (S 0 + I 0 + R 0) / γ * S 0 / (S 0 + I 0 + R 0) = β * S 0 / γ := by
    field_simp
  rw [e, one_lt_div hγ]
  constructor
  · intro h'; nlinarith
  · intro h'; nlinarith

/-- **Peak of the epidemic**: `I` is stationary exactly when `S = γ/β`, i.e. when the
susceptible fraction has fallen to `1/R₀`. -/
theorem sir_peak_iff (h : SIRModel β γ S I R) (hβ : β ≠ 0) (t : ℝ) (hI : I t ≠ 0) :
    deriv I t = 0 ↔ S t = γ / β := by
  rw [(h.dI t).deriv, massActionRate_two, massActionRate_one, eq_div_iff hβ]
  constructor
  · intro h'
    have : (β * S t - γ) * I t = 0 := by linear_combination h'
    rcases mul_eq_zero.mp this with h'' | h''
    · linarith
    · exact absurd h'' hI
  · intro h'; linear_combination I t * h'

/-- `γ/β = N/R₀`. -/
theorem gamma_div_beta (hβ : β ≠ 0) (hγ : γ ≠ 0) {N : ℝ} (hN : N ≠ 0) :
    γ / β = N / R0 β γ N := by
  unfold R0; field_simp

/-! ## Units -/

open Dim

/-- With `S, I` counted as numbers of people (dimensionless), `β` has dimension 1/time and
`R₀ = β N / γ` is dimensionless. -/
theorem dim_R0 : T⁻¹ * 1 / T⁻¹ = 1 := by dim_eq

end Stoodfast.Medicine

end

#print axioms Stoodfast.Medicine.sir_total
#print axioms Stoodfast.Medicine.sir_S_pos
#print axioms Stoodfast.Medicine.sir_I_pos
#print axioms Stoodfast.Medicine.sir_S_antitone
#print axioms Stoodfast.Medicine.sir_conserved
#print axioms Stoodfast.Medicine.sir_threshold
#print axioms Stoodfast.Medicine.sir_peak_iff
