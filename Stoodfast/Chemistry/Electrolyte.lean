/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Constants

/-!
# Chemistry layer · ions in a potential: Boltzmann distribution, charge density, Debye length

**Boltzmann distribution of ions.** In thermal equilibrium, an ion of charge number `z` in a
region at electrostatic potential `ψ` (relative to the bulk) has concentration

  `c = c∞ · exp (−z e ψ / (k_B T))`

(Boltzmann factor of the electrostatic energy `z e ψ`; equivalently `exp(−z F ψ/(R T))` per mole,
since `F = N_A e` and `R = N_A k_B`: `thermal_voltage_molar`).

**Charge density.** For ions `i` with charge numbers `zᵢ` and bulk concentrations `cᵢ`
(mol m⁻³), `ρ(ψ) = Σ zᵢ e N_A cᵢ exp(−zᵢ e ψ/(k_B T))`. With bulk electroneutrality
`Σ zᵢ cᵢ = 0`, `ρ(0) = 0` and `ρ'(0) = −2 N_A e² I/(k_B T)`, with ionic strength
`I = ½ Σ cᵢ zᵢ²` (`chargeDensity_hasDerivAt_zero`): this is the **linearisation** that turns
the Poisson–Boltzmann equation `ε₀ ε_r ψ'' = −ρ(ψ)` into `ψ'' = ψ / λ_D²` with

  `λ_D = √(ε₀ ε_r k_B T / (2 N_A e² I))`.

Sources: P. Debye and E. Hückel, *Phys. Z.* 24 (1923) 185–206; J. N. Israelachvili,
*Intermolecular and Surface Forces*, 3rd ed. (Academic Press, 2011), ch. 14 (Debye length,
Bjerrum length) (chapter to check); R. J. Hunter, *Foundations of Colloid Science*, 2nd ed.
(OUP, 2001), ch. 7 (to check).

## Main results

* `chargeDensity_zero`, `chargeDensity_hasDerivAt_zero`: the linearisation, derived from the
  Boltzmann distribution and electroneutrality for any finite set of ions.
* `debye_exp_solves`: `ψ(x) = ψ₀ e^{−x/λ_D}` solves the linearised Poisson–Boltzmann equation
  `ψ'' = −ρ'(0) ψ/(ε₀ ε_r)` exactly when `λ_D` is the spec's Debye length.
* `spec_debye_bjerrum_form`: `λ_D = 1/√(8π l_B N_A I)` with the Bjerrum length
  `l_B = e²/(4π ε₀ ε_r k_B T)`.
* `dim_debye_length`: `λ_D` is a length.

## Assumptions

Point ions, mean-field (Poisson–Boltzmann) electrostatics, a uniform dielectric constant.

## Not proved

The validity of mean-field theory (it fails for multivalent ions and concentrated
electrolytes).
-/

noncomputable section

namespace Stoodfast.Chemistry.Electrolyte

open Real Finset

/-- **Boltzmann distribution** of an ion of charge number `z` at potential `ψ`. -/
def ionConc (cinf z e ψ kB T : ℝ) : ℝ := cinf * exp (-(z * e * ψ) / (kB * T))

/-- The molar and molecular forms of the Boltzmann exponent agree: with `F = N_A e` and
`R = N_A k_B`, `F/(R T) = e/(k_B T)`. -/
theorem thermal_voltage_molar {NA e kB T : ℝ} (hNA : NA ≠ 0) :
    (NA * e) / ((NA * kB) * T) = e / (kB * T) := by
  rw [mul_assoc NA kB T, mul_div_mul_left _ _ hNA]

/-- Charge density (C m⁻³) of a finite set of ions in Boltzmann equilibrium. -/
def chargeDensity {n : ℕ} (z c : Fin n → ℝ) (e NA kB T ψ : ℝ) : ℝ :=
  ∑ i, z i * e * NA * ionConc (c i) (z i) e ψ kB T

/-- Ionic strength `I = ½ Σ cᵢ zᵢ²`. -/
def ionicStrength {n : ℕ} (z c : Fin n → ℝ) : ℝ := (1 / 2) * ∑ i, c i * z i ^ 2

/-- Bulk electroneutrality makes the charge density vanish at `ψ = 0`. -/
theorem chargeDensity_zero {n : ℕ} (z c : Fin n → ℝ) (e NA kB T : ℝ)
    (hneutral : ∑ i, z i * c i = 0) : chargeDensity z c e NA kB T 0 = 0 := by
  unfold chargeDensity ionConc
  simp only [mul_zero, neg_zero, zero_div, exp_zero, mul_one]
  have : ∑ i, z i * e * NA * c i = e * NA * ∑ i, z i * c i := by
    rw [mul_sum]; congr 1; funext i; ring
  rw [this, hneutral, mul_zero]

/-- **The linearisation.** `dρ/dψ` at `ψ = 0` is `−2 N_A e² I/(k_B T)`. -/
theorem chargeDensity_hasDerivAt_zero {n : ℕ} (z c : Fin n → ℝ) (e NA kB T : ℝ) :
    HasDerivAt (fun ψ => chargeDensity z c e NA kB T ψ)
      (-(2 * NA * e ^ 2 * ionicStrength z c / (kB * T))) 0 := by
  unfold chargeDensity
  have h : ∀ i ∈ (univ : Finset (Fin n)), HasDerivAt
      (fun ψ => z i * e * NA * ionConc (c i) (z i) e ψ kB T)
      (z i * e * NA * (c i * (exp (-(z i * e * 0) / (kB * T)) * (-(z i * e) / (kB * T))))) 0 := by
    intro i _
    set a := -(z i * e) / (kB * T)
    have := (((hasDerivAt_id' (0:ℝ)).const_mul a).exp.const_mul (c i)).const_mul (z i * e * NA)
    convert this using 1
    · funext ψ; unfold ionConc; congr 3; simp only [a]; ring
    · simp only [a, mul_zero, mul_one]; ring_nf
  have hs := HasDerivAt.fun_sum h
  convert hs using 1
  simp only [mul_zero, neg_zero, zero_div, exp_zero, one_mul, ionicStrength, mul_sum, neg_div]
  rw [sum_div, ← sum_neg_distrib]
  congr 1; funext i
  ring

/-- **Debye length** `λ_D = √(ε₀ ε_r k_B T / (2 N_A e² I))` (the spec's exact expression). -/
def debyeLength (eps0 eps_r k_B T N_A e I : ℝ) : ℝ :=
  sqrt (eps0 * eps_r * k_B * T / (2 * N_A * e ^ 2 * I))

/-- The square of the Debye length: `λ_D² = ε₀ ε_r k_B T / (2 N_A e² I)`. -/
theorem debyeLength_sq {eps0 eps_r k_B T N_A e I : ℝ} (h0 : 0 < eps0) (hr : 0 < eps_r)
    (hk : 0 < k_B) (hT : 0 < T) (hN : 0 < N_A) (he : 0 < e) (hI : 0 < I) :
    debyeLength eps0 eps_r k_B T N_A e I ^ 2 = eps0 * eps_r * k_B * T / (2 * N_A * e ^ 2 * I) :=
  sq_sqrt (by positivity)

/-- **The exponential screening profile solves linearised Poisson–Boltzmann.** With
`ρ'(0) = −2 N_A e² I/(k_B T)` (`chargeDensity_hasDerivAt_zero`), `ψ(x) = ψ₀ e^{−x/λ_D}` has
`ψ' = −ψ/λ_D` and `ψ'' = ψ/λ_D² = −ρ'(0) ψ/(ε₀ ε_r)`. -/
theorem debye_exp_solves {eps0 eps_r k_B T N_A e I ψ₀ : ℝ} (h0 : 0 < eps0) (hr : 0 < eps_r)
    (hk : 0 < k_B) (hT : 0 < T) (hN : 0 < N_A) (he : 0 < e) (hI : 0 < I) (x : ℝ) :
    let lD := debyeLength eps0 eps_r k_B T N_A e I
    HasDerivAt (fun x => ψ₀ * exp (-x / lD)) (-(ψ₀ * exp (-x / lD)) / lD) x ∧
    HasDerivAt (fun x => -(ψ₀ * exp (-x / lD)) / lD)
      (-(-(2 * N_A * e ^ 2 * I / (k_B * T))) * (ψ₀ * exp (-x / lD)) / (eps0 * eps_r)) x := by
  intro lD
  have hl : 0 < lD := sqrt_pos.mpr (by positivity)
  have hl2 := debyeLength_sq h0 hr hk hT hN he hI
  have h1 : HasDerivAt (fun x => ψ₀ * exp (-x / lD)) (-(ψ₀ * exp (-x / lD)) / lD) x := by
    have := (((hasDerivAt_neg x).div_const lD).exp).const_mul ψ₀
    convert this using 1; field_simp
  refine ⟨h1, ?_⟩
  have := (h1.neg).div_const lD
  convert this using 1
  have hl2' : lD ^ 2 = eps0 * eps_r * k_B * T / (2 * N_A * e ^ 2 * I) := hl2
  field_simp
  rw [hl2']
  field_simp

/-- **Bjerrum-length form** of the Debye length: `λ_D = 1/√(8π l_B N_A I)` with
`l_B = e²/(4π ε₀ ε_r k_B T)`. (Both of the spec's stated limits are this identity.) -/
theorem spec_debye_bjerrum_form {eps0 eps_r k_B T N_A e I : ℝ} (h0 : 0 < eps0) (hr : 0 < eps_r)
    (hk : 0 < k_B) (hT : 0 < T) (hN : 0 < N_A) (he : 0 < e) (hI : 0 < I) :
    sqrt (eps0 * eps_r * k_B * T / (2 * N_A * e ^ 2 * I)) =
      1 / sqrt (8 * π * (e ^ 2 / (4 * π * eps0 * eps_r * k_B * T)) * N_A * I) := by
  rw [one_div, ← sqrt_inv]
  congr 1
  field_simp
  ring

/-! ## Units -/

open Dim

/-- `ε₀ ε_r k_B T/(N_A e² I)` is a squared length: (F m⁻¹)(J K⁻¹)(K) / (mol⁻¹ C² mol m⁻³). -/
theorem dim_debye_length :
    (charge * charge * energy⁻¹ * L⁻¹) * (energy * Θ⁻¹) * Θ /
        (N⁻¹ * charge * charge * concentration)
      = L ^ (2 : ℤ) := by dim_eq

end Stoodfast.Chemistry.Electrolyte

end

#print axioms Stoodfast.Chemistry.Electrolyte.chargeDensity_zero
#print axioms Stoodfast.Chemistry.Electrolyte.chargeDensity_hasDerivAt_zero
#print axioms Stoodfast.Chemistry.Electrolyte.debye_exp_solves
#print axioms Stoodfast.Chemistry.Electrolyte.spec_debye_bjerrum_form
#print axioms Stoodfast.Chemistry.Electrolyte.dim_debye_length
