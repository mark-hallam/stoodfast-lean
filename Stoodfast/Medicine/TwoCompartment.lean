/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Kinetics.MassAction

/-!
# Medicine layer · two-compartment pharmacokinetics after an intravenous bolus

**The model.** The body is idealised as a central compartment (plasma and well-perfused
tissue, volume `V₁`) exchanging drug with a peripheral compartment by first-order transfer,
with first-order elimination from the central compartment. With `x₁`, `x₂` the drug amounts
and rate constants `k₁₂` (central → peripheral), `k₂₁` (back) and `k₁₀` (elimination), each
transfer is a first-order step in the sense of the physics layer's law of mass action
(`massActionRate k [x]`):

  `x₁' = −(k₁₀ + k₁₂) x₁ + k₂₁ x₂`,  `x₂' = k₁₂ x₁ − k₂₁ x₂`,  `x₁(0) = D`, `x₂(0) = 0`.

**The bi-exponential solution.** With the hybrid rate constants
`α, β = (s ± √(s² − 4 k₁₀ k₂₁))/2`, `s = k₁₀ + k₁₂ + k₂₁` (so `α + β = s`, `α β = k₁₀ k₂₁`),

  `x₁(t) = D [(α − k₂₁) e^{−α t} + (k₂₁ − β) e^{−β t}] / (α − β)`,
  `x₂(t) = D k₁₂ (e^{−β t} − e^{−α t}) / (α − β)`,

so the plasma concentration is `C = x₁/V₁ = A e^{−α t} + B e^{−β t}` with
`A = D (α − k₂₁)/(V₁ (α − β))`, `B = D (k₂₁ − β)/(V₁ (α − β))`, and `AUC = D / CL` with
clearance `CL = k₁₀ V₁`.

## Honest status

This is an idealised, fitted model: real bodies are not two well-mixed
tanks, and the rate constants and `V₁` are fitted to data. Lean proves that the model is
consistent and that the textbook formulas follow from it exactly, not that patients obey it.

## Main results

* `alpha_add_beta`, `alpha_mul_beta`, `beta_pos`, `beta_lt_alpha`: the hybrid constants.
* `twoComp_solves`: the stated pair solves the model.
* `twoComp_unique`: it is the only solution: the combinations `(k₂₁ − λ) x₁ + k₂₁ x₂`
  (`λ = α, β`) each obey first-order decay, so the physics layer's `firstOrder_unique` pins
  them down.
* `conc_biexp`: `C = A e^{−α t} + B e^{−β t}`.
* `auc_twoComp`: `∫₀^∞ C dt = D/CL`.
* `mass_balance_twoComp`: `∫₀^∞ k₁₀ x₁ dt = D` (all the dose is eventually eliminated).
* Units: `dim_hybrid`, `dim_auc`.

## Assumptions

Linear first-order transfer and elimination; positive rate constants;
instantaneous mixing within each compartment; an instantaneous bolus.

## Not proved

That a real drug's disposition is two-compartmental; parameter
estimation from data.

## References

* M. Gibaldi and D. Perrier, *Pharmacokinetics*, 2nd ed. (Marcel Dekker, 1982), ch. 2
  (multicompartment models: the two-compartment model after intravenous injection; hybrid
  constants α, β) (equation numbers to check).
* M. Rowland and T. N. Tozer, *Clinical Pharmacokinetics and Pharmacodynamics*, 4th ed.
  (Lippincott Williams & Wilkins, 2011), ch. 19 (distribution kinetics) (chapter to check).
-/

noncomputable section

namespace Stoodfast.Medicine

open Real MeasureTheory Set Stoodfast.Physics.Kinetics

/-- The two-compartment intravenous-bolus model (Gibaldi & Perrier, ch. 2). `x₁`, `x₂` are the
drug amounts in the central and peripheral compartments. -/
def TwoCompartment (k₁₀ k₁₂ k₂₁ D : ℝ) (x₁ x₂ : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt x₁ (-(massActionRate k₁₀ [x₁ t]) - massActionRate k₁₂ [x₁ t] +
    massActionRate k₂₁ [x₂ t]) t) ∧
  (∀ t, HasDerivAt x₂ (massActionRate k₁₂ [x₁ t] - massActionRate k₂₁ [x₂ t]) t) ∧
  x₁ 0 = D ∧ x₂ 0 = 0

/-- Discriminant `s² − 4 k₁₀ k₂₁`, `s = k₁₀ + k₁₂ + k₂₁`. -/
def disc (k₁₀ k₁₂ k₂₁ : ℝ) : ℝ := (k₁₀ + k₁₂ + k₂₁) ^ 2 - 4 * (k₁₀ * k₂₁)

/-- Fast hybrid rate constant `α = (s + √(s² − 4 k₁₀ k₂₁))/2`. -/
def alpha (k₁₀ k₁₂ k₂₁ : ℝ) : ℝ := ((k₁₀ + k₁₂ + k₂₁) + sqrt (disc k₁₀ k₁₂ k₂₁)) / 2

/-- Slow hybrid rate constant `β = (s − √(s² − 4 k₁₀ k₂₁))/2`. -/
def beta (k₁₀ k₁₂ k₂₁ : ℝ) : ℝ := ((k₁₀ + k₁₂ + k₂₁) - sqrt (disc k₁₀ k₁₂ k₂₁)) / 2

section hybrid
variable {k₁₀ k₁₂ k₂₁ : ℝ}

/-- The discriminant is positive for positive rate constants. -/
theorem disc_pos (h₁₀ : 0 < k₁₀) (h₁₂ : 0 < k₁₂) (h₂₁ : 0 < k₂₁) : 0 < disc k₁₀ k₁₂ k₂₁ := by
  unfold disc; nlinarith [sq_nonneg (k₁₀ - k₂₁), mul_pos h₁₂ h₁₀, mul_pos h₁₂ h₂₁]

/-- `α + β = k₁₀ + k₁₂ + k₂₁`. -/
theorem alpha_add_beta (k₁₀ k₁₂ k₂₁ : ℝ) :
    alpha k₁₀ k₁₂ k₂₁ + beta k₁₀ k₁₂ k₂₁ = k₁₀ + k₁₂ + k₂₁ := by
  unfold alpha beta; ring

/-- `α β = k₁₀ k₂₁` for positive rate constants. -/
theorem alpha_mul_beta (h₁₀ : 0 < k₁₀) (h₁₂ : 0 < k₁₂) (h₂₁ : 0 < k₂₁) :
    alpha k₁₀ k₁₂ k₂₁ * beta k₁₀ k₁₂ k₂₁ = k₁₀ * k₂₁ := by
  have h := sq_sqrt (disc_pos h₁₀ h₁₂ h₂₁).le
  unfold alpha beta
  unfold disc at h ⊢
  linear_combination (-1 / 4 : ℝ) * h

/-- `β < α` for positive rate constants. -/
theorem beta_lt_alpha (h₁₀ : 0 < k₁₀) (h₁₂ : 0 < k₁₂) (h₂₁ : 0 < k₂₁) :
    beta k₁₀ k₁₂ k₂₁ < alpha k₁₀ k₁₂ k₂₁ := by
  have := sqrt_pos.mpr (disc_pos h₁₀ h₁₂ h₂₁)
  unfold alpha beta; linarith

/-- `β > 0` for positive rate constants. -/
theorem beta_pos (h₁₀ : 0 < k₁₀) (h₁₂ : 0 < k₁₂) (h₂₁ : 0 < k₂₁) : 0 < beta k₁₀ k₁₂ k₂₁ := by
  have hd := disc_pos h₁₀ h₁₂ h₂₁
  have hs : sqrt (disc k₁₀ k₁₂ k₂₁) < k₁₀ + k₁₂ + k₂₁ := by
    rw [sqrt_lt' (by positivity)]
    unfold disc; nlinarith [mul_pos h₁₀ h₂₁]
  unfold beta; linarith

/-- `α > 0` for positive rate constants. -/
theorem alpha_pos (h₁₀ : 0 < k₁₀) (h₁₂ : 0 < k₁₂) (h₂₁ : 0 < k₂₁) : 0 < alpha k₁₀ k₁₂ k₂₁ :=
  (beta_pos h₁₀ h₁₂ h₂₁).trans (beta_lt_alpha h₁₀ h₁₂ h₂₁)

end hybrid

/-- A sum of two decaying exponentials, `a e^{−α t} + b e^{−β t}`. -/
def biexp (a b α β t : ℝ) : ℝ := a * exp (-α * t) + b * exp (-β * t)

/-- The derivative of `a e^{−α t} + b e^{−β t}` is `−α a e^{−α t} − β b e^{−β t}`. -/
theorem biexp_hasDerivAt (a b α β t : ℝ) :
    HasDerivAt (biexp a b α β) (-α * (a * exp (-α * t)) + -β * (b * exp (-β * t))) t := by
  have h1 := ((hasDerivAt_id' t).const_mul (-α)).exp.const_mul a
  have h2 := ((hasDerivAt_id' t).const_mul (-β)).exp.const_mul b
  exact (h1.add h2).congr_deriv (by ring)

/-- The central amount, `x₁(t) = D [(α − k₂₁) e^{−α t} + (k₂₁ − β) e^{−β t}]/(α − β)`. -/
def x₁sol (k₁₀ k₁₂ k₂₁ D : ℝ) : ℝ → ℝ :=
  let α := alpha k₁₀ k₁₂ k₂₁; let β := beta k₁₀ k₁₂ k₂₁
  biexp (D * (α - k₂₁) / (α - β)) (D * (k₂₁ - β) / (α - β)) α β

/-- The peripheral amount, `x₂(t) = D k₁₂ (e^{−β t} − e^{−α t})/(α − β)`. -/
def x₂sol (k₁₀ k₁₂ k₂₁ D : ℝ) : ℝ → ℝ :=
  let α := alpha k₁₀ k₁₂ k₂₁; let β := beta k₁₀ k₁₂ k₂₁
  biexp (-(D * k₁₂) / (α - β)) (D * k₁₂ / (α - β)) α β

variable {k₁₀ k₁₂ k₂₁ D : ℝ}

/-- **Existence.** The bi-exponential pair solves the two-compartment model. -/
theorem twoComp_solves (h₁₀ : 0 < k₁₀) (h₁₂ : 0 < k₁₂) (h₂₁ : 0 < k₂₁) :
    TwoCompartment k₁₀ k₁₂ k₂₁ D (x₁sol k₁₀ k₁₂ k₂₁ D) (x₂sol k₁₀ k₁₂ k₂₁ D) := by
  have hs := alpha_add_beta k₁₀ k₁₂ k₂₁
  have hp := alpha_mul_beta h₁₀ h₁₂ h₂₁
  have hne : alpha k₁₀ k₁₂ k₂₁ - beta k₁₀ k₁₂ k₂₁ ≠ 0 :=
    (sub_pos.mpr (beta_lt_alpha h₁₀ h₁₂ h₂₁)).ne'
  simp only [TwoCompartment, x₁sol, x₂sol]
  generalize alpha k₁₀ k₁₂ k₂₁ = α at *
  generalize beta k₁₀ k₁₂ k₂₁ = β at *
  refine ⟨fun t => ?_, fun t => ?_, ?_, ?_⟩
  · refine (biexp_hasDerivAt _ _ α β t).congr_deriv ?_
    simp only [massActionRate_one, biexp]
    generalize exp (-α * t) = Ea; generalize exp (-β * t) = Eb
    field_simp
    linear_combination (-D * Ea * α + D * Eb * β) * hs + (D * Ea - D * Eb) * hp
  · refine (biexp_hasDerivAt _ _ α β t).congr_deriv ?_
    simp only [massActionRate_one, biexp]
    generalize exp (-α * t) = Ea; generalize exp (-β * t) = Eb
    field_simp
    linear_combination (0:ℝ) * hs
  · simp only [biexp, mul_zero, exp_zero, mul_one]; field_simp; ring
  · simp only [biexp, mul_zero, exp_zero, mul_one]; field_simp; ring

/-- **Uniqueness.** Every solution of the two-compartment model is the bi-exponential pair. -/
theorem twoComp_unique (h₁₀ : 0 < k₁₀) (h₁₂ : 0 < k₁₂) (h₂₁ : 0 < k₂₁) {x₁ x₂ : ℝ → ℝ}
    (h : TwoCompartment k₁₀ k₁₂ k₂₁ D x₁ x₂) (t : ℝ) :
    x₁ t = x₁sol k₁₀ k₁₂ k₂₁ D t ∧ x₂ t = x₂sol k₁₀ k₁₂ k₂₁ D t := by
  have hs := alpha_add_beta k₁₀ k₁₂ k₂₁
  have hp := alpha_mul_beta h₁₀ h₁₂ h₂₁
  have hne : alpha k₁₀ k₁₂ k₂₁ - beta k₁₀ k₁₂ k₂₁ ≠ 0 :=
    (sub_pos.mpr (beta_lt_alpha h₁₀ h₁₂ h₂₁)).ne'
  obtain ⟨h1, h2, h10, h20⟩ := h
  simp only [x₁sol, x₂sol, biexp]
  generalize alpha k₁₀ k₁₂ k₂₁ = α at *
  generalize beta k₁₀ k₁₂ k₂₁ = β at *
  -- for `λ ∈ {α, β}`, `u = (k₂₁ − λ) x₁ + k₂₁ x₂` obeys first-order decay at rate `λ`
  have hdec : ∀ l, l ^ 2 - (k₁₀ + k₁₂ + k₂₁) * l + k₁₀ * k₂₁ = 0 →
      ∀ s, x₁ s * (k₂₁ - l) + k₂₁ * x₂ s = (k₂₁ - l) * D * exp (-l * s) := by
    intro l hl s
    have hd : FirstOrderDecay l ((k₂₁ - l) * D) (fun s => x₁ s * (k₂₁ - l) + k₂₁ * x₂ s) := by
      refine ⟨fun s => ?_, by simp [h10, h20]; ring⟩
      refine (((h1 s).mul_const (k₂₁ - l)).add ((h2 s).const_mul k₂₁)).congr_deriv ?_
      simp only [massActionRate_one]
      linear_combination (-(x₁ s)) * hl
    exact firstOrder_unique _ _ _ hd s
  have hqa : α ^ 2 - (k₁₀ + k₁₂ + k₂₁) * α + k₁₀ * k₂₁ = 0 := by
    linear_combination α * hs - hp
  have hqb : β ^ 2 - (k₁₀ + k₁₂ + k₂₁) * β + k₁₀ * k₂₁ = 0 := by
    linear_combination β * hs - hp
  have ua := hdec α hqa t
  have ub := hdec β hqb t
  generalize exp (-α * t) = Ea at ua ub ⊢
  generalize exp (-β * t) = Eb at ua ub ⊢
  have hx₁ : x₁ t = D * (α - k₂₁) / (α - β) * Ea + D * (k₂₁ - β) / (α - β) * Eb := by
    field_simp
    linear_combination ub - ua
  refine ⟨hx₁, ?_⟩
  have hk : k₂₁ ≠ 0 := h₂₁.ne'
  have hx₂ : x₂ t = ((k₂₁ - α) * D * Ea - x₁ t * (k₂₁ - α)) / k₂₁ := by
    field_simp; linarith
  rw [hx₂, hx₁]
  field_simp
  linear_combination (D * Ea - D * Eb) * hp - (D * Ea - D * Eb) * k₂₁ * hs

/-! ## Concentration, AUC and mass balance -/

/-- Plasma concentration `C(t) = x₁(t)/V₁`. -/
def conc2 (k₁₀ k₁₂ k₂₁ D V₁ t : ℝ) : ℝ := x₁sol k₁₀ k₁₂ k₂₁ D t / V₁

/-- **Bi-exponential concentration** `C = A e^{−α t} + B e^{−β t}` with
`A = D(α − k₂₁)/(α − β)/V₁`, `B = D(k₂₁ − β)/(α − β)/V₁`. -/
theorem conc_biexp (k₁₀ k₁₂ k₂₁ D V₁ t : ℝ) :
    let α := alpha k₁₀ k₁₂ k₂₁; let β := beta k₁₀ k₁₂ k₂₁
    conc2 k₁₀ k₁₂ k₂₁ D V₁ t = D * (α - k₂₁) / (α - β) / V₁ * exp (-α * t) +
      D * (k₂₁ - β) / (α - β) / V₁ * exp (-β * t) := by
  intro α β
  simp only [conc2, x₁sol, biexp, α, β]
  ring

/-- `∫₀^∞ x₁ dt = D / k₁₀`. -/
theorem integral_x₁ (h₁₀ : 0 < k₁₀) (h₁₂ : 0 < k₁₂) (h₂₁ : 0 < k₂₁) :
    ∫ t in Ioi (0:ℝ), x₁sol k₁₀ k₁₂ k₂₁ D t = D / k₁₀ := by
  have ha := alpha_pos h₁₀ h₁₂ h₂₁
  have hb := beta_pos h₁₀ h₁₂ h₂₁
  have hs := alpha_add_beta k₁₀ k₁₂ k₂₁
  have hp := alpha_mul_beta h₁₀ h₁₂ h₂₁
  have hne : alpha k₁₀ k₁₂ k₂₁ - beta k₁₀ k₁₂ k₂₁ ≠ 0 :=
    (sub_pos.mpr (beta_lt_alpha h₁₀ h₁₂ h₂₁)).ne'
  simp only [x₁sol, biexp]
  generalize alpha k₁₀ k₁₂ k₂₁ = α at *
  generalize beta k₁₀ k₁₂ k₂₁ = β at *
  have i1 : Integrable (fun t => D * (α - k₂₁) / (α - β) * exp (-α * t))
      (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  have i2 : Integrable (fun t => D * (k₂₁ - β) / (α - β) * exp (-β * t))
      (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_exp_mul_Ioi (by linarith) 0, integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, exp_zero]
  have hk : k₁₀ ≠ 0 := h₁₀.ne'
  field_simp
  linear_combination (-(D * (α - β))) * hp

/-- **AUC = Dose / CL** for the two-compartment model, with `CL = k₁₀ V₁`. -/
theorem auc_twoComp (h₁₀ : 0 < k₁₀) (h₁₂ : 0 < k₁₂) (h₂₁ : 0 < k₂₁) (V₁ : ℝ) :
    ∫ t in Ioi (0:ℝ), conc2 k₁₀ k₁₂ k₂₁ D V₁ t = D / (k₁₀ * V₁) := by
  simp only [conc2]
  rw [integral_div, integral_x₁ h₁₀ h₁₂ h₂₁, div_div]

/-- **Mass balance**: the total amount eliminated over all time equals the dose. -/
theorem mass_balance_twoComp (h₁₀ : 0 < k₁₀) (h₁₂ : 0 < k₁₂) (h₂₁ : 0 < k₂₁) :
    ∫ t in Ioi (0:ℝ), k₁₀ * x₁sol k₁₀ k₁₂ k₂₁ D t = D := by
  rw [integral_const_mul, integral_x₁ h₁₀ h₁₂ h₂₁]
  field_simp

/-! ## Units -/

open Dim

/-- The hybrid constants are rates: `√(s² − 4 k₁₀ k₂₁)` has the dimension of `s`, 1/time. -/
theorem dim_hybrid : (T⁻¹ ^ (2 : ℤ)).qpow (1 / 2) = T⁻¹ := by dim_eq

/-- `D/(k₁₀ V₁)` has the dimension of an AUC: (mass/volume) × time. -/
theorem dim_auc : M / (T⁻¹ * volume) = M * volume⁻¹ * T := by dim_eq

end Stoodfast.Medicine

end

#print axioms Stoodfast.Medicine.twoComp_solves
#print axioms Stoodfast.Medicine.twoComp_unique
#print axioms Stoodfast.Medicine.conc_biexp
#print axioms Stoodfast.Medicine.auc_twoComp
#print axioms Stoodfast.Medicine.mass_balance_twoComp
