/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Chemistry.Electrolyte

/-!
# Biochemistry layer · membrane potentials: Nernst and Goldman–Hodgkin–Katz

**Nernst membrane potential.** An ion of charge number `z` that crosses a membrane freely is,
at equilibrium, Boltzmann-distributed in the electrostatic potential (the chemistry layer's
`Stoodfast.Chemistry.Electrolyte.ionConc`): with `V = ψ_in − ψ_out`,
`c_in = c_out · exp(−z e V/(k_B T))`. Hence

  `V = (R T/(z F)) ln(c_out / c_in)`,   `R = N_A k_B`, `F = N_A e`.

**Goldman–Hodgkin–Katz (GHK).** Inside a membrane of thickness `ℓ` (inside face at `x = 0`,
outside face at `x = ℓ`), an ion obeys the Nernst–Planck flux law
`J = −D (dc/dx + (z F/(R T)) c dψ/dx)` with a *constant field* `dψ/dx = −V/ℓ`, and boundary
concentrations `c(0) = β c_in`, `c(ℓ) = β c_out` (partition coefficient `β`). In the steady
state `J` is the same at every `x`. Solving this linear equation forces

  `J = P u (c_in − c_out e^{−u}) / (1 − e^{−u})`,  `u = z F V/(R T)`,  `P = D β/ℓ`

(the GHK flux equation); the current is `I = z F J`
`= P z² (F² V/(R T)) (c_in − c_out e^{−u})/(1 − e^{−u})` (GHK current equation). For
`K⁺`, `Na⁺` and `Cl⁻`, zero total current gives the **GHK voltage equation**

  `V = (R T/F) ln((P_K [K]ₒ + P_Na [Na]ₒ + P_Cl [Cl]ᵢ)/(P_K [K]ᵢ + P_Na [Na]ᵢ + P_Cl [Cl]ₒ))`.

## Main results

* `membrane_nernst`: the Nernst potential from the Boltzmann distribution (chemistry layer),
  with `R = N_A k_B`, `F = N_A e` (as in `thermal_voltage_molar`).
* `nernst_of_electrochemical`: the same law from equal electrochemical potentials.
* `ghk_flux`: *derived*: any steady constant-field Nernst–Planck profile with the stated
  boundary values has flux equal to the GHK flux (integrating factor and the mean value
  theorem).
* `ghkProfile_solves`: such a profile exists (so the hypothesis is consistent).
* `ghk_current_eq`: the current form.
* `ghk_nernst`: a single permeant ion with zero current sits at its Nernst potential.
* `ghk_voltage`: the three-ion zero-current voltage equation.
* Units: `dim_RT_over_F`, `dim_u`, `dim_permeability`.

## Assumptions

The Nernst–Planck flux law; a constant field across the membrane; ions
move independently; fixed partition coefficients at the faces; steady state; `V ≠ 0` (at
`V = 0` the GHK formulas have a removable singularity not treated here).

## Not proved

That real channels obey independence or the constant field; the
`V → 0` limit of the current; electrogenic pumps (which the GHK voltage equation ignores).

## References

* B. Hille, *Ion Channels of Excitable Membranes*, 3rd ed. (Sinauer, 2001), ch. 14
  (selective permeability: independence; the GHK current and voltage equations) (chapter and
  equation numbers to check).
* D. E. Goldman, *J. Gen. Physiol.* 27, 37 (1943); A. L. Hodgkin and B. Katz, *J. Physiol.*
  108, 37 (1949).
* W. Nernst, *Z. Phys. Chem.* 4, 129 (1889).
-/

noncomputable section

namespace Stoodfast.Biochemistry

open Real Set Stoodfast.Chemistry.Electrolyte

/-! ## Nernst potential -/

/-- **Nernst membrane potential from the Boltzmann distribution.** If the ion inside is
Boltzmann-distributed relative to the outside, `c_in = c_out e^{−z e V/(k_B T)}`, then
`V = (R T/(z F)) ln(c_out/c_in)` with `R = N_A k_B`, `F = N_A e`. -/
theorem membrane_nernst {cout cin z e V kB T NA : ℝ} (hNA : NA ≠ 0) (hz : z ≠ 0) (he : e ≠ 0)
    (hkB : kB ≠ 0) (hT : T ≠ 0) (hcout : 0 < cout) (hB : cin = ionConc cout z e V kB T) :
    V = (NA * kB) * T / (z * (NA * e)) * log (cout / cin) := by
  have hcin : cout / cin = exp (z * e * V / (kB * T)) := by
    rw [hB, ionConc, neg_div, exp_neg]
    field_simp
  rw [hcin, log_exp]
  field_simp

/-- **Nernst potential from equal electrochemical potentials**: if
`μ° + R T ln c_in + z F ψ_in = μ° + R T ln c_out + z F ψ_out`, then
`ψ_in − ψ_out = (R T/(z F)) ln(c_out/c_in)`. -/
theorem nernst_of_electrochemical {μ₀ R T z F cin cout ψin ψout : ℝ} (hz : z ≠ 0)
    (hF : F ≠ 0) (hcin : 0 < cin) (hcout : 0 < cout)
    (heq : μ₀ + R * T * log cin + z * F * ψin = μ₀ + R * T * log cout + z * F * ψout) :
    ψin - ψout = R * T / (z * F) * log (cout / cin) := by
  rw [log_div hcout.ne' hcin.ne']
  field_simp
  linear_combination heq

/-! ## Goldman–Hodgkin–Katz -/

/-- The reduced voltage `u = z F V/(R T)`. -/
def ghkU (z F R T V : ℝ) : ℝ := z * F * V / (R * T)

/-- **Steady constant-field Nernst–Planck profile** across `[0, ℓ]` (Goldman 1943; Hille,
ch. 14): `J = −D (c' + (z F/(R T)) c ψ')` with `ψ' = −V/ℓ` and the same `J` at every depth,
written solved for `c'`. -/
def NernstPlanckConstField (D z F R T V ℓ J : ℝ) (c : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc 0 ℓ, HasDerivAt c (-(J / D) - z * F / (R * T) * c x * (-V / ℓ)) x

/-- The GHK flux `J = P u (c_in − c_out e^{−u})/(1 − e^{−u})`. -/
def ghkFlux (P u cin cout : ℝ) : ℝ := P * u * (cin - cout * exp (-u)) / (1 - exp (-u))

/-- The GHK current `I = P z² (F² V/(R T)) (c_in − c_out e^{−u})/(1 − e^{−u})`,
`u = z F V/(R T)` (Hille, ch. 14). -/
def ghkCurrent (P z F R T V cin cout : ℝ) : ℝ :=
  P * z ^ 2 * (F ^ 2 * V / (R * T)) * (cin - cout * exp (-ghkU z F R T V)) /
    (1 - exp (-ghkU z F R T V))

/-- For `u ≠ 0`, the GHK denominator `1 − e^{−u}` is nonzero. -/
theorem one_sub_exp_neg_ne_zero {u : ℝ} (hu : u ≠ 0) : 1 - exp (-u) ≠ 0 := by
  intro h
  have : exp (-u) = 1 := by linarith
  rw [exp_eq_one_iff] at this
  exact hu (by linarith)

/-- The constant-field Nernst–Planck equation in reduced form: `c' = −J/D + (u/ℓ) c`. -/
theorem nernstPlanck_reduced (D z F R T V ℓ J c : ℝ) :
    -(J / D) - z * F / (R * T) * c * (-V / ℓ) = -(J / D) + ghkU z F R T V / ℓ * c := by
  simp only [ghkU]; ring

/-- **GHK flux equation, derived.** A steady constant-field Nernst–Planck profile with
`c(0) = β c_in` and `c(ℓ) = β c_out` carries the flux `J = (D β/ℓ) u (c_in − c_out e^{−u})/
(1 − e^{−u})`. -/
theorem ghk_flux {D z F R T V ℓ J β cin cout : ℝ} {c : ℝ → ℝ} (hD : D ≠ 0) (hℓ : 0 < ℓ)
    (hu : ghkU z F R T V ≠ 0)
    (hNP : NernstPlanckConstField D z F R T V ℓ J c) (h0 : c 0 = β * cin)
    (hℓc : c ℓ = β * cout) :
    J = ghkFlux (D * β / ℓ) (ghkU z F R T V) cin cout := by
  have hNP' : ∀ x ∈ Icc 0 ℓ, HasDerivAt c (-(J / D) + ghkU z F R T V / ℓ * c x) x :=
    fun x hx => (hNP x hx).congr_deriv (nernstPlanck_reduced D z F R T V ℓ J (c x))
  generalize ghkU z F R T V = u at hu hNP' ⊢
  -- `h(x) = (c(x) − J ℓ/(D u)) e^{−u x/ℓ}` has zero derivative on `[0, ℓ]`.
  set K := J * ℓ / (D * u) with hK
  let h : ℝ → ℝ := fun x => (c x - K) * exp (-(u / ℓ) * x)
  have hd : ∀ x ∈ Icc 0 ℓ, HasDerivAt h 0 x := by
    intro x hx
    have h1 := ((hNP' x hx).sub_const K).mul (((hasDerivAt_id' x).const_mul (-(u / ℓ))).exp)
    refine h1.congr_deriv ?_
    rw [hK]
    field_simp
    ring
  have hcont : ContinuousOn h (Icc 0 ℓ) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  obtain ⟨ξ, -, hslope⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) hℓ hcont
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  have heq : h ℓ = h 0 := by
    have : (h ℓ - h 0) / (ℓ - 0) = 0 := hslope.symm
    rw [div_eq_zero_iff] at this
    rcases this with h' | h'
    · linarith
    · exact absurd h' (by linarith)
  simp only [h, hℓc, h0, mul_zero, exp_zero, mul_one] at heq
  have hE : exp (-(u / ℓ) * ℓ) = exp (-u) := by congr 1; field_simp
  rw [hE, hK] at heq
  have h1 := one_sub_exp_neg_ne_zero hu
  have key : J * ℓ * (1 - exp (-u)) = D * β * u * (cin - cout * exp (-u)) := by
    field_simp at heq
    linear_combination heq
  unfold ghkFlux
  field_simp
  linear_combination key

/-- The explicit steady profile `c(x) = K + (β c_in − K) e^{u x/ℓ}`, `K = J ℓ/(D u)`. -/
def ghkProfile (D β ℓ u J cin : ℝ) (x : ℝ) : ℝ :=
  J * ℓ / (D * u) + (β * cin - J * ℓ / (D * u)) * exp (u / ℓ * x)

/-- The explicit profile solves the reduced constant-field equation
`c' = −J/D + (u/ℓ) c` at every point (for `D, ℓ, u ≠ 0`). -/
theorem ghkProfile_hasDerivAt {D β ℓ u J cin : ℝ} (hD : D ≠ 0) (hℓ : ℓ ≠ 0) (hu : u ≠ 0)
    (x : ℝ) : HasDerivAt (ghkProfile D β ℓ u J cin)
      (-(J / D) + u / ℓ * ghkProfile D β ℓ u J cin x) x := by
  have h := (((hasDerivAt_id' x).const_mul (u / ℓ)).exp.const_mul
    (β * cin - J * ℓ / (D * u))).const_add (J * ℓ / (D * u))
  refine h.congr_deriv ?_
  simp only [ghkProfile]
  field_simp
  ring

/-- With `J` the GHK flux, the explicit profile takes the outside boundary value
`c(ℓ) = β c_out`. -/
theorem ghkProfile_end {D β ℓ u cin cout : ℝ} (hD : D ≠ 0) (hℓ : ℓ ≠ 0) (hu : u ≠ 0) :
    ghkProfile D β ℓ u (ghkFlux (D * β / ℓ) u cin cout) cin ℓ = β * cout := by
  have h1 := one_sub_exp_neg_ne_zero hu
  have hinv : exp u * exp (-u) = 1 := by rw [← exp_add]; simp
  have hK : ghkFlux (D * β / ℓ) u cin cout * ℓ / (D * u) =
      β * (cin - cout * exp (-u)) / (1 - exp (-u)) := by
    unfold ghkFlux; field_simp
  have hE : exp (u / ℓ * ℓ) = exp u := by congr 1; field_simp
  simp only [ghkProfile, hK, hE]
  field_simp
  linear_combination (β * cout - β * cin) * hinv

/-- **The GHK hypothesis is consistent**: with `J` the GHK flux, the explicit profile solves
the constant-field Nernst–Planck equation and meets both boundary values. -/
theorem ghkProfile_solves {D z F R T V ℓ β cin cout : ℝ} (hD : D ≠ 0) (hℓ : 0 < ℓ)
    (hu : ghkU z F R T V ≠ 0) :
    NernstPlanckConstField D z F R T V ℓ (ghkFlux (D * β / ℓ) (ghkU z F R T V) cin cout)
        (ghkProfile D β ℓ (ghkU z F R T V) (ghkFlux (D * β / ℓ) (ghkU z F R T V) cin cout) cin) ∧
      ghkProfile D β ℓ (ghkU z F R T V) (ghkFlux (D * β / ℓ) (ghkU z F R T V) cin cout) cin 0
        = β * cin ∧
      ghkProfile D β ℓ (ghkU z F R T V) (ghkFlux (D * β / ℓ) (ghkU z F R T V) cin cout) cin ℓ
        = β * cout := by
  refine ⟨fun x _ => ?_, by simp [ghkProfile], ghkProfile_end hD hℓ.ne' hu⟩
  exact (ghkProfile_hasDerivAt hD hℓ.ne' hu x).congr_deriv
    (nernstPlanck_reduced D z F R T V ℓ _ _).symm

/-- **GHK current equation**: `I = z F J` with the GHK flux and `P = D β/ℓ`. -/
theorem ghk_current_eq (P z F R T V cin cout : ℝ) :
    z * F * ghkFlux P (ghkU z F R T V) cin cout = ghkCurrent P z F R T V cin cout := by
  simp only [ghkFlux, ghkCurrent, ghkU]
  field_simp

/-- **One permeant ion with zero current sits at its Nernst potential**:
`V = (R T/(z F)) ln(c_out/c_in)`. -/
theorem ghk_nernst {P z F R T V cin cout : ℝ} (hP : P ≠ 0) (hz : z ≠ 0) (hF : F ≠ 0)
    (hR : R ≠ 0) (hT : T ≠ 0) (hV : V ≠ 0) (hcin : 0 < cin)
    (hI : ghkCurrent P z F R T V cin cout = 0) :
    V = R * T / (z * F) * log (cout / cin) := by
  have hu : ghkU z F R T V ≠ 0 := by simp only [ghkU]; positivity
  have h1 := one_sub_exp_neg_ne_zero hu
  simp only [ghkCurrent, div_eq_zero_iff, h1, or_false, mul_eq_zero, hP, hz, hF, hV, hR, hT,
    pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, false_or, div_eq_zero_iff,
    or_self] at hI
  have hE : exp (ghkU z F R T V) = cout / cin := by
    rw [exp_neg] at hI
    field_simp at hI ⊢
    linarith
  have := congrArg log hE
  rw [log_exp] at this
  simp only [ghkU] at this
  rw [← this]
  field_simp

/-- **GHK voltage equation** for `K⁺`, `Na⁺` (`z = +1`) and `Cl⁻` (`z = −1`): zero total GHK
current gives `V = (R T/F) ln((P_K Kₒ + P_Na Naₒ + P_Cl Clᵢ)/(P_K Kᵢ + P_Na Naᵢ + P_Cl Clₒ))`.
-/
theorem ghk_voltage {PK PNa PCl F R T V Ki Ko Nai Nao Cli Clo : ℝ} (hF : F ≠ 0) (hR : R ≠ 0)
    (hT : T ≠ 0) (hV : V ≠ 0)
    (hden : 0 < PK * Ki + PNa * Nai + PCl * Clo)
    (hI : ghkCurrent PK 1 F R T V Ki Ko + ghkCurrent PNa 1 F R T V Nai Nao +
      ghkCurrent PCl (-1) F R T V Cli Clo = 0) :
    V = R * T / F *
      log ((PK * Ko + PNa * Nao + PCl * Cli) / (PK * Ki + PNa * Nai + PCl * Clo)) := by
  set u := F * V / (R * T) with hu_def
  have hu : u ≠ 0 := by simp only [hu_def]; positivity
  have hU1 : ghkU 1 F R T V = u := by simp [ghkU, hu_def]
  have hUm : ghkU (-1) F R T V = -u := by simp only [ghkU, hu_def]; ring
  have h1 := one_sub_exp_neg_ne_zero hu
  have h2 : 1 - exp u ≠ 0 := by
    have := one_sub_exp_neg_ne_zero (neg_ne_zero.mpr hu); rwa [neg_neg] at this
  have hinv : exp u * exp (-u) = 1 := by rw [← exp_add]; simp
  have hQ : F ^ 2 * V / (R * T) ≠ 0 := by positivity
  simp only [ghkCurrent, hU1, hUm, neg_neg] at hI
  -- clear the common factor and denominators
  have key : (PK * Ki + PNa * Nai + PCl * Clo) * exp u = PK * Ko + PNa * Nao + PCl * Cli := by
    have e1 : (1 : ℝ) - exp u = -(exp u) * (1 - exp (-u)) := by linear_combination -hinv
    rw [e1] at hI
    have hEu : exp u ≠ 0 := (exp_pos u).ne'
    field_simp at hI
    rw [mul_zero] at hI
    have hI' := (mul_eq_zero.mp hI).resolve_left (by positivity)
    linear_combination hI' + (PK * Ko + PNa * Nao) * hinv
  have hEu : exp u = (PK * Ko + PNa * Nao + PCl * Cli) / (PK * Ki + PNa * Nai + PCl * Clo) := by
    rw [eq_div_iff hden.ne', mul_comm]; exact key
  rw [← hEu, log_exp, hu_def]
  field_simp

/-! ## Units -/

open Dim

/-- `R T/F` is a voltage. -/
theorem dim_RT_over_F : molarEntropy * Θ / (charge * N⁻¹) = voltage := by dim_eq

/-- `u = z F V/(R T)` is dimensionless. -/
theorem dim_u : (charge * N⁻¹) * voltage / (molarEntropy * Θ) = 1 := by dim_eq

/-- `P = D β/ℓ` is a velocity, so `P · c` is a molar flux (mol m⁻² s⁻¹). -/
theorem dim_permeability : diffusivity / L = velocity := by dim_eq

end Stoodfast.Biochemistry

end

#print axioms Stoodfast.Biochemistry.membrane_nernst
#print axioms Stoodfast.Biochemistry.nernst_of_electrochemical
#print axioms Stoodfast.Biochemistry.ghk_flux
#print axioms Stoodfast.Biochemistry.ghkProfile_solves
#print axioms Stoodfast.Biochemistry.ghk_current_eq
#print axioms Stoodfast.Biochemistry.ghk_nernst
#print axioms Stoodfast.Biochemistry.ghk_voltage
