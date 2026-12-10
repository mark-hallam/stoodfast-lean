/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.StatMech.FermiDirac

/-!
# Thermodynamics and electron transport: the (generalised) Einstein relation

**What the formula says.** For electrons in a semiconductor at temperature `T`, the
diffusion coefficient `D` and the mobility `μ` are tied together. In a non-degenerate
(dilute) semiconductor `D / μ = k_B T / e` (Einstein, 1905). In a degenerate one, with a
parabolic band, the Stoodfast spec `einstein-relation` states

  `D / μ = (k_B T / e) · 2 F_{1/2}(η) / F_{-1/2}(η)`,  with `n = N_c (2/√π) F_{1/2}(η)`,

where `F_j(η) = ∫₀^∞ x^j / (1 + exp(x − η)) dx` is the complete Fermi–Dirac integral in the
*unnormalised* convention used by Nullius (`nullius/exactlang.py`).

An independent AI reviewer marked this spec "wrong", arguing the factor 2 should not be
there. This file settles the question by proof: with the unnormalised convention,
`dF_{1/2}/dη = (1/2) F_{-1/2}` (theorem `fermi_hasDerivAt`), so the factor 2 is **correct**.
(The reviewer's form, without the 2, is right only for the *normalised* integrals
`F_j / Γ(j+1)`.)

## Definitions (with sources)

* Drift–diffusion electron current density `J = e μ n E + e D dn/dx`, `E = −dφ/dx`
  (S. M. Sze and K. K. Ng, *Physics of Semiconductor Devices*, 3rd ed., Wiley 2007,
  Section 1.5.4, current-density equations).
* In thermal equilibrium the electron density is `n = N_c · 𝓕(η)` where the reduced Fermi
  level is `η = (E_F − E_C)/(k_B T)` and the band edge follows the electrostatic potential,
  `E_C(x) = E_C0 − e φ(x)`, so `η(x) = η₀ + e φ(x)/(k_B T)` (Sze & Ng, Sections 1.4.1–1.4.2).
  `𝓕 = exp` is the Boltzmann (non-degenerate) case; `𝓕 = (2/√π) F_{1/2}` the parabolic-band
  Fermi–Dirac case (Sze & Ng, Eq. 1.4.x for `n = N_C (2/√π) F_{1/2}(η)`; equation number to
  check).
* Thermal equilibrium means zero net current, `J = 0`.

## Main results

* `einstein_general`: for *any* differentiable statistics `𝓕`, zero current at a point
  where the field is non-zero forces `D/μ = (k_B T/e) · 𝓕(η)/𝓕'(η)`.
* `einstein_boltzmann`: the classical Einstein relation `D/μ = k_B T/e`.
* `Physics.FermiDirac.fermi_hasDerivAt` (physics layer, used here):
  `d F_j/dη = j · F_{j−1}` for every `j > 0` (differentiation under the integral sign plus
  integration by parts on `(0, ∞)`; both from Mathlib).
* `einstein_fermi_dirac`: the spec's degenerate formula, factor 2 included.
* `dim_D_over_mu`: `k_B T / e` has the dimension of `D / μ` (a voltage).
* `dim_eta`: the reduced Fermi level `e φ / (k_B T)` is dimensionless.

## Limits

The drift–diffusion law and the equilibrium density are *models* (definitions
here). Lean proves the relation follows from them exactly; it does not prove that a real
semiconductor obeys them.
-/

noncomputable section

namespace Stoodfast.Feasibility.Thermo

open Real MeasureTheory Set Filter Topology Stoodfast.Physics.FermiDirac

/-! ## 1. The general Einstein relation -/

/-- Drift–diffusion electron current density (Sze & Ng, §1.5.4):
`J = e μ n E + e D (dn/dx)` with field `E = −dφ/dx`. Arguments: charge `e`, mobility `μ`,
diffusion coefficient `D`, density `n`, potential gradient `dφ`, density gradient `dn`. -/
def current (e μ D n dφ dn : ℝ) : ℝ := e * μ * n * (-dφ) + e * D * dn

/-- **Generalised Einstein relation.** Let the equilibrium density be
`n(y) = N_c · 𝓕(η₀ + e φ(y)/(k T))`. If the current vanishes at `x` and the field there
is non-zero, then `D / μ = (k T / e) · 𝓕(η) / 𝓕'(η)`. -/
theorem einstein_general (e μ D kT Nc η₀ x dφ F' : ℝ) (φ 𝓕 : ℝ → ℝ)
    (he : e ≠ 0) (hμ : μ ≠ 0) (hkT : kT ≠ 0) (hNc : Nc ≠ 0) (hdφ : dφ ≠ 0) (hF' : F' ≠ 0)
    (hφ : HasDerivAt φ dφ x)
    (h𝓕 : HasDerivAt 𝓕 F' (η₀ + e * φ x / kT))
    (dn : ℝ) (hn : HasDerivAt (fun y => Nc * 𝓕 (η₀ + e * φ y / kT)) dn x)
    (hJ : current e μ D (Nc * 𝓕 (η₀ + e * φ x / kT)) dφ dn = 0) :
    D / μ = kT / e * (𝓕 (η₀ + e * φ x / kT) / F') := by
  -- chain rule: dn/dx = N_c 𝓕'(η) e φ'(x)/(kT)
  have hη : HasDerivAt (fun y => η₀ + e * φ y / kT) (e * dφ / kT) x :=
    ((hφ.const_mul e).div_const kT).const_add η₀
  have hchain : HasDerivAt (fun y => Nc * 𝓕 (η₀ + e * φ y / kT)) (Nc * (F' * (e * dφ / kT))) x :=
    (h𝓕.comp x hη).const_mul Nc
  have hdn : dn = Nc * (F' * (e * dφ / kT)) := hn.unique hchain
  subst hdn
  simp only [current] at hJ
  set Fv := 𝓕 (η₀ + e * φ x / kT) with hFv
  clear_value Fv
  field_simp
  field_simp at hJ
  have h2 : e * dφ * Nc * (D * e * F' - μ * kT * Fv) = 0 := by
    linear_combination hJ
  have h3 : D * e * F' - μ * kT * Fv = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exfalso; simp_all
    · exact h
  linear_combination h3

/-- **Classical Einstein relation** (Einstein, *Ann. Phys.* 17, 549 (1905)): with Boltzmann
statistics `𝓕 = exp`, `D / μ = k T / e`. -/
theorem einstein_boltzmann (e μ D kT Nc η₀ x dφ : ℝ) (φ : ℝ → ℝ)
    (he : e ≠ 0) (hμ : μ ≠ 0) (hkT : kT ≠ 0) (hNc : Nc ≠ 0) (hdφ : dφ ≠ 0)
    (hφ : HasDerivAt φ dφ x)
    (dn : ℝ) (hn : HasDerivAt (fun y => Nc * exp (η₀ + e * φ y / kT)) dn x)
    (hJ : current e μ D (Nc * exp (η₀ + e * φ x / kT)) dφ dn = 0) :
    D / μ = kT / e := by
  have := einstein_general e μ D kT Nc η₀ x dφ (exp (η₀ + e * φ x / kT)) φ exp he hμ hkT hNc
    hdφ (exp_pos _).ne' hφ (hasDerivAt_exp _) dn hn hJ
  rw [this, div_self (exp_pos _).ne', mul_one]

/-- **The spec's degenerate Einstein relation, factor 2 included.** With the parabolic-band
density `n = N_c (2/√π) F_{1/2}(η)`, zero current gives
`D / μ = (k T / e) · 2 F_{1/2}(η) / F_{−1/2}(η)`. -/
theorem einstein_fermi_dirac (e μ D kT Nc η₀ x dφ : ℝ) (φ : ℝ → ℝ)
    (he : e ≠ 0) (hμ : μ ≠ 0) (hkT : kT ≠ 0) (hNc : Nc ≠ 0) (hdφ : dφ ≠ 0)
    (hφ : HasDerivAt φ dφ x)
    (dn : ℝ)
    (hn : HasDerivAt (fun y => Nc * (2 / √π * fermi (1 / 2) (η₀ + e * φ y / kT))) dn x)
    (hJ : current e μ D (Nc * (2 / √π * fermi (1 / 2) (η₀ + e * φ x / kT))) dφ dn = 0) :
    D / μ = kT / e * (2 * fermi (1 / 2) (η₀ + e * φ x / kT) /
      fermi (-1 / 2) (η₀ + e * φ x / kT)) := by
  set η := η₀ + e * φ x / kT
  have hF : fermi (-1 / 2) η ≠ 0 := fermi_ne_zero _ _ (by norm_num)
  have hd : HasDerivAt (fun t => 2 / √π * fermi (1 / 2) t)
      (2 / √π * (1/2 * fermi (-1 / 2) η)) η := by
    have := (fermi_hasDerivAt (1/2) η (by norm_num)).const_mul (2 / √π)
    norm_num at this ⊢
    exact this
  have hpi : (2:ℝ) / √π ≠ 0 := by positivity
  have := einstein_general e μ D kT Nc η₀ x dφ (2 / √π * (1/2 * fermi (-1 / 2) η)) φ
    (fun t => 2 / √π * fermi (1 / 2) t) he hμ hkT hNc hdφ
    (mul_ne_zero hpi (mul_ne_zero (by norm_num) hF)) hφ hd dn hn hJ
  rw [this]
  generalize fermi (1 / 2) η = A at *
  generalize fermi (-1 / 2) η = B at *
  field_simp

/-! ## Units -/

open Dim

/-- `k_B T / e` (J K⁻¹ · K / C) has the dimension of `D / μ` (m² s⁻¹ / (m² V⁻¹ s⁻¹) = V). -/
theorem dim_D_over_mu : SI.dim_k * Θ / charge = diffusivity / mobility := by dim_eq
/-- The reduced Fermi level `e φ / (k_B T)` is dimensionless. -/
theorem dim_eta : charge * voltage / (SI.dim_k * Θ) = 1 := by dim_eq

end Stoodfast.Feasibility.Thermo

end

#print axioms Stoodfast.Feasibility.Thermo.einstein_general
#print axioms Stoodfast.Feasibility.Thermo.einstein_boltzmann
#print axioms Stoodfast.Feasibility.Thermo.einstein_fermi_dirac
#print axioms Stoodfast.Feasibility.Thermo.dim_D_over_mu
