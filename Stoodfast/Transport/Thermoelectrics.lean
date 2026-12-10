/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Transport.Boltzmann

/-!
# Transport layer · the thermoelectric formulas of the Stoodfast library

Each theorem here states the `exact` expression of a Stoodfast spec and proves it from the
transport layer (`Stoodfast.Transport.Boltzmann`), which in turn rests on the physics layer's
Fermi–Dirac integrals. Chain of dependence:

  Fermi–Dirac statistics → `F_j` integrals → Boltzmann kinetic integrals → these formulas.

Specs linked (Nullius ledger library, `thermoelectrics/`):
* `lorenz-seebeck` (acoustic-phonon scattering, `s = 1`),
* `lorenz-polar` (polar-optical scattering, `s = 2`),
* `lorenz-impurity` (ionised-impurity scattering, `s = 3`),
* `pisarenko` (Seebeck coefficient against carrier density),
* `hall-factor`,
* `seebeck-mass`,
* `weighted-mobility`.

## Main results

For each spec, the two sides of its parametric definition (the input as
a function of the reduced chemical potential `η`, and the target as a function of `η`) are
exactly the Boltzmann-transport quantities. For `pisarenko`, the carrier density is also
proved strictly increasing in `η`, so `η` is determined by `n`.

* `spec_lorenz_seebeck_input`, `spec_lorenz_seebeck_target`: spec `lorenz-seebeck` (`s = 1`).
* `spec_lorenz_polar_input`, `spec_lorenz_polar_target`: spec `lorenz-polar` (`s = 2`).
* `spec_lorenz_impurity_input`, `spec_lorenz_impurity_target`: spec `lorenz-impurity`
  (`s = 3`).
* `fermi_strictMono`, `carrierDensity_strictMono`: `F_j` (`j > 0`) and the carrier density
  are strictly increasing in `η`.
* `spec_pisarenko_input`, `spec_pisarenko_target`: spec `pisarenko`.
* `spec_hall_factor_target`: spec `hall-factor`.
* `density_mass_eq`, `spec_seebeck_mass_target`: spec `seebeck-mass`.
* `spec_weighted_mobility_target`: spec `weighted-mobility`.
* `dim_seebeck`, `dim_lorenz`: units of the Seebeck coefficient and the Lorenz number.

## Not proved

(1) That the Seebeck coefficient is strictly monotone in `η`, which
the "from the Seebeck coefficient" specs need for `η` to be determined by `S`. (2) The
specs' limits are in `ThermoelectricLimits.lean` where reached. (3) The transport model
itself (see `Boltzmann.lean`).
-/

noncomputable section

namespace Stoodfast.Transport.Thermoelectrics

open Real Stoodfast.Physics.FermiDirac Stoodfast.Transport

/-! ## Seebeck coefficient and Lorenz number for the three scattering mechanisms -/

/-- Seebeck coefficient `S = (k_B/e) · K_1/K_0` for transport exponent `s`. -/
def seebeck (kB e s η : ℝ) : ℝ := kB / e * seebeckReduced s η

/-- Lorenz number `L = (k_B/e)² · (K_2/K_0 − (K_1/K_0)²)` for transport exponent `s`. -/
def lorenz (kB e s η : ℝ) : ℝ := (kB / e) ^ 2 * lorenzReduced s η

/-- Spec `lorenz-seebeck`, input: `S = k_B/e · (2 F_1(η)/(1·F_0(η)) − η)`. -/
theorem spec_lorenz_seebeck_input (kB e η : ℝ) :
    seebeck kB e 1 η = kB / e * (2 * fermi 1 η / (1 * fermi 0 η) - η) := by
  rw [seebeck, seebeck_eq 1 η one_pos]; norm_num

/-- Spec `lorenz-seebeck`, target:
`L = (k_B/e)² · (3 F_0 F_2 − 4 F_1²)/(1·F_0²)` (acoustic-phonon scattering). -/
theorem spec_lorenz_seebeck_target (kB e η : ℝ) :
    lorenz kB e 1 η =
      (kB / e) ^ 2 * (3 * fermi 0 η * fermi 2 η - 4 * fermi 1 η ^ 2) / (1 * fermi 0 η ^ 2) := by
  rw [lorenz, lorenz_eq 1 η one_pos]; norm_num; ring

/-- Spec `lorenz-polar`, input: `S = k_B/e · (3 F_2/(2 F_1) − η)`. -/
theorem spec_lorenz_polar_input (kB e η : ℝ) :
    seebeck kB e 2 η = kB / e * (3 * fermi 2 η / (2 * fermi 1 η) - η) := by
  rw [seebeck, seebeck_eq 2 η two_pos]; norm_num

/-- Spec `lorenz-polar`, target: `L = (k_B/e)² · (8 F_1 F_3 − 9 F_2²)/(4 F_1²)`. -/
theorem spec_lorenz_polar_target (kB e η : ℝ) :
    lorenz kB e 2 η =
      (kB / e) ^ 2 * (8 * fermi 1 η * fermi 3 η - 9 * fermi 2 η ^ 2) / (4 * fermi 1 η ^ 2) := by
  have hF : fermi 1 η ≠ 0 := fermi_ne_zero _ _ (by norm_num)
  rw [lorenz, lorenz_eq 2 η two_pos]; norm_num; field_simp; ring

/-- Spec `lorenz-impurity`, input: `S = k_B/e · (4 F_3/(3 F_2) − η)`. -/
theorem spec_lorenz_impurity_input (kB e η : ℝ) :
    seebeck kB e 3 η = kB / e * (4 * fermi 3 η / (3 * fermi 2 η) - η) := by
  rw [seebeck, seebeck_eq 3 η (by norm_num)]; norm_num

/-- Spec `lorenz-impurity`, target: `L = (k_B/e)² · (15 F_2 F_4 − 16 F_3²)/(9 F_2²)`. -/
theorem spec_lorenz_impurity_target (kB e η : ℝ) :
    lorenz kB e 3 η =
      (kB / e) ^ 2 * (15 * fermi 2 η * fermi 4 η - 16 * fermi 3 η ^ 2) / (9 * fermi 2 η ^ 2) := by
  have hF : fermi 2 η ≠ 0 := fermi_ne_zero _ _ (by norm_num)
  rw [lorenz, lorenz_eq 3 η (by norm_num)]; norm_num; field_simp; ring

/-! ## Carrier density, Pisarenko relation -/

/-- Electron density of a parabolic band: `n = N_c · (2/√π) · F_{1/2}(η)`, with `N_c` the
effective density of states (S. M. Sze and K. K. Ng, *Physics of Semiconductor Devices*,
3rd ed., 2007, §1.4.1; equation number to check). -/
def carrierDensity (Nc η : ℝ) : ℝ := Nc * 2 / √π * fermi (1 / 2) η

/-- `F_j` is strictly increasing in `η` for `j > 0`. -/
theorem fermi_strictMono (j : ℝ) (hj : 0 < j) : StrictMono (fermi j) := by
  apply strictMono_of_deriv_pos
  intro η
  rw [(fermi_hasDerivAt j η hj).deriv]
  exact mul_pos hj (fermi_pos _ _ (by linarith))

/-- The carrier density is strictly increasing in `η`, so `η` is determined by `n`
(this makes the Pisarenko and Einstein-relation parametrisations well defined). -/
theorem carrierDensity_strictMono (Nc : ℝ) (hNc : 0 < Nc) :
    StrictMono (carrierDensity Nc) := by
  intro a b hab
  have h := fermi_strictMono (1 / 2) (by norm_num) hab
  have hc : 0 < Nc * 2 / √π := by positivity
  exact mul_lt_mul_of_pos_left h hc

/-- Spec `pisarenko`, input: `n = N_c · 2/√π · F_{1/2}(η)` (definition unfolded). -/
theorem spec_pisarenko_input (Nc η : ℝ) :
    carrierDensity Nc η = Nc * 2 / √π * fermi (1 / 2) η := rfl

/-- Spec `pisarenko`, target: `S = k_B/e · (2 F_1/F_0 − η)` (acoustic-phonon scattering). -/
theorem spec_pisarenko_target (kB e η : ℝ) :
    seebeck kB e 1 η = kB / e * (2 * fermi 1 η / fermi 0 η - η) := by
  rw [seebeck, seebeck_eq 1 η one_pos]; norm_num

/-! ## Hall factor -/

/-- Spec `hall-factor`, target: `r_H = 3 F_{1/2} F_{−1/2} / (4 F_0²)`. -/
theorem spec_hall_factor_target (η : ℝ) :
    hallFactor (-1 / 2) η = 3 * fermi (1 / 2) η * fermi (-1 / 2) η / (4 * fermi 0 η ^ 2) :=
  hallFactor_eq η

/-! ## Seebeck effective mass -/

/-- Electron density of a parabolic band of mass `m` written with Planck's constant:
`n = 4π (2 m k_B T / h²)^{3/2} F_{1/2}(η)`. This is `carrierDensity` with
`N_c = 2 (2π m k_B T/h²)^{3/2}` (Sze & Ng, §1.4.1), see `density_mass_eq`. -/
def densityOfMass (h kB T m η : ℝ) : ℝ :=
  4 * π * (2 * m * kB * T / h ^ 2) ^ (3 / 2 : ℝ) * fermi (1 / 2) η

/-- The two ways of writing the density agree. -/
theorem density_mass_eq (h kB T m η : ℝ) (hh : 0 < h) (hkB : 0 < kB) (hT : 0 < T) (hm : 0 < m) :
    carrierDensity (2 * (2 * π * m * kB * T / h ^ 2) ^ (3 / 2 : ℝ)) η =
      densityOfMass h kB T m η := by
  simp only [carrierDensity, densityOfMass]
  have hA : 0 ≤ 2 * m * kB * T / h ^ 2 := by positivity
  rw [show 2 * π * m * kB * T / h ^ 2 = π * (2 * m * kB * T / h ^ 2) by ring,
    mul_rpow pi_pos.le hA]
  have hpi : π ^ (3 / 2 : ℝ) = π * √π := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add pi_pos, rpow_one, sqrt_eq_rpow]
  rw [hpi]
  have : √π ≠ 0 := by positivity
  field_simp
  ring

/-- Spec `seebeck-mass`, target. If the Hall carrier density is `n_H = n / r_H` with the
parabolic-band density `n` of mass `m` and the acoustic-scattering Hall factor `r_H`, then
`m = h²/(2 k_B T) · (n_H/(4π))^{2/3} · (3 F_{−1/2}/(4 F_0²))^{2/3}`.
(Definition of the Seebeck effective mass: G. J. Snyder, A. Pereyra and R. Gurunathan,
*Adv. Funct. Mater.* 32, 2112772 (2022); citation details to check.) -/
theorem spec_seebeck_mass_target (h kB T m η nH : ℝ) (hh : 0 < h) (hkB : 0 < kB) (hT : 0 < T)
    (hm : 0 < m) (hnH : nH = densityOfMass h kB T m η / hallFactor (-1 / 2) η) :
    m = h ^ 2 / (2 * kB * T) * (nH / (4 * π)) ^ (2 / 3 : ℝ) *
      (3 * fermi (-1 / 2) η / (4 * fermi 0 η ^ 2)) ^ (2 / 3 : ℝ) := by
  have hF0 : 0 < fermi 0 η := fermi_pos _ _ (by norm_num)
  have hFm : 0 < fermi (-1 / 2) η := fermi_pos _ _ (by norm_num)
  have hFp : 0 < fermi (1 / 2) η := fermi_pos _ _ (by norm_num)
  set A := 2 * m * kB * T / h ^ 2 with hA
  have hApos : 0 < A := by positivity
  have hn : nH / (4 * π) * (3 * fermi (-1 / 2) η / (4 * fermi 0 η ^ 2)) = A ^ (3 / 2 : ℝ) := by
    have hFm' : fermi (-(1 / 2)) η ≠ 0 := fermi_ne_zero _ _ (by norm_num)
    rw [hnH, hallFactor_eq, densityOfMass, hA]
    field_simp
  have hnHpos : 0 ≤ nH / (4 * π) := by
    rw [hnH, hallFactor_eq, densityOfMass]; positivity
  rw [mul_assoc, ← mul_rpow hnHpos (by positivity), hn, ← rpow_mul hApos.le]
  norm_num
  rw [hA]; field_simp

/-! ## Weighted mobility -/

/-- Conductivity in terms of the weighted mobility `μ_w` (acoustic-phonon scattering):
`σ = [8π e (2 m_e k_B T)^{3/2} / (3 h³)] · μ_w · F_0(η)`. This relation *defines* `μ_w`
(G. J. Snyder et al., *Adv. Mater.* 32, 2001537 (2020), Eqs. (1)–(3); to check). -/
def conductivityOfWeightedMobility (h e me kB T μw η : ℝ) : ℝ :=
  8 * π * e * (2 * me * kB * T) ^ (3 / 2 : ℝ) / (3 * h ^ 3) * μw * fermi 0 η

/-- Spec `weighted-mobility`, target: inverting the defining relation gives
`μ_w = 3 h³ σ / (8π e (2 m_e k_B T)^{3/2}) / F_0(η)`. -/
theorem spec_weighted_mobility_target (h e me kB T μw η σ : ℝ) (hh : 0 < h) (he : 0 < e)
    (hme : 0 < me) (hkB : 0 < kB) (hT : 0 < T)
    (hσ : σ = conductivityOfWeightedMobility h e me kB T μw η) :
    μw = 3 * h ^ 3 * σ / (8 * π * e * (2 * me * kB * T) ^ (3 / 2 : ℝ)) / fermi 0 η := by
  have hF0 : 0 < fermi 0 η := fermi_pos _ _ (by norm_num)
  have hB : 0 < (2 * me * kB * T) ^ (3 / 2 : ℝ) := by positivity
  rw [hσ, conductivityOfWeightedMobility]
  field_simp

/-! ## Units -/

open Dim

/-- `k_B / e` has the dimension of a Seebeck coefficient (volt per kelvin). -/
theorem dim_seebeck : SI.dim_k / charge = voltage / Θ := by dim_eq

/-- `(k_B/e)²` has the dimension of a Lorenz number, `κ/(σT)` = W Ω K⁻². -/
theorem dim_lorenz :
    (SI.dim_k / charge) ^ (2 : ℤ) = (power / (L * Θ)) / ((I / (voltage * L)) * Θ) := by dim_eq

end Stoodfast.Transport.Thermoelectrics

end

#print axioms Stoodfast.Transport.Thermoelectrics.spec_lorenz_seebeck_target
#print axioms Stoodfast.Transport.Thermoelectrics.spec_lorenz_polar_target
#print axioms Stoodfast.Transport.Thermoelectrics.spec_lorenz_impurity_target
#print axioms Stoodfast.Transport.Thermoelectrics.carrierDensity_strictMono
#print axioms Stoodfast.Transport.Thermoelectrics.spec_seebeck_mass_target
#print axioms Stoodfast.Transport.Thermoelectrics.spec_weighted_mobility_target
