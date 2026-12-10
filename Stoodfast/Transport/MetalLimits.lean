/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Transport.Thermoelectrics
import Stoodfast.Physics.StatMech.Sommerfeld

/-!
# Transport layer · metal (Sommerfeld) limits of the thermoelectric formulas

Chain of dependence:

  Fermi–Dirac integrals → Sommerfeld term (`Stoodfast.Physics.FermiDirac`, `Sommerfeld.lean`)
  → Boltzmann kinetic integrals (`Boltzmann.lean`) → spec formulas (`Thermoelectrics.lean`)
  → their degenerate limits (this file).

## Main results

* `spec_lorenz_seebeck_metal_limit`, `spec_lorenz_polar_metal_limit`,
  `spec_lorenz_impurity_metal_limit`: for acoustic-phonon (`s = 1`), polar-optical (`s = 2`)
  and ionised-impurity (`s = 3`) scattering, the single-parabolic-band Lorenz number tends to
  the Sommerfeld value `π²/3 (k_B/e)²` as the reduced chemical potential `η → +∞`.
* `spec_seebeck_acoustic_metal_limit`: the Mott form `η · S → π²/3 · k_B/e`.
* `thermalConductivity_eq_lorenz_mul`: in the Boltzmann relaxation-time model the
  electronic thermal conductivity is exactly `κ_e = L σ T` (the definition of the Lorenz
  number, derived here from `σ = e² K_0` and `κ_e = (1/T)(K_2 − K_1²/K_0)`).
* `spec_wiedemann_franz_metal_limit`, `spec_wiedemann_franz_ratio_tendsto`: the
  Wiedemann–Franz law `κ = π²/3 (k_B/e)² σ T` (G. Wiedemann and R. Franz,
  *Ann. Phys.* 165, 497 (1853); Lorenz value from Sommerfeld 1928) holds as the degenerate
  limit: `κ_e/(σT) → π²/3 (k_B/e)²` and `κ_e / (π²/3 (k_B/e)² σ T) → 1` as `η → +∞`, for each
  of the three scattering exponents.
* `dim_wiedemann_franz`: `(k_B/e)² σ T` has the dimension of a thermal conductivity.

## Assumptions

The Boltzmann transport equation in the relaxation-time approximation,
a single parabolic band, a power-law scattering time and elastic scattering
(Ashcroft and Mermin, *Solid State Physics* (1976), Ch. 13; equation numbers to check). These
enter as the definitions of `Boltzmann.lean` and of `conductivity`, `thermalConductivity`.

## Not proved

The Wiedemann–Franz law is NOT proved as an exact identity: at finite
`η` the Lorenz number differs from `π²/3 (k_B/e)²` (it tends to `2, 3, 4 (k_B/e)²` in the
non-degenerate limit, see `FermiDiracLimits.lean`). Inelastic scattering, which breaks the
law in real metals at intermediate temperatures, is outside the model. (The free-electron heat
capacity limit is in `Stoodfast/Materials/FreeElectronHeatCapacity.lean`.)
-/

noncomputable section

namespace Stoodfast.Transport.MetalLimits

open Real Filter Topology Stoodfast.Physics.FermiDirac Stoodfast.Transport
  Stoodfast.Transport.Thermoelectrics

/-! ## Lorenz numbers: metal limit -/

/-- Spec `lorenz-seebeck`, metal (Sommerfeld) limit: `L → π²/3 (k_B/e)²` as `η → +∞`
(acoustic-phonon scattering). -/
theorem spec_lorenz_seebeck_metal_limit (kB e : ℝ) :
    Tendsto (fun η => lorenz kB e 1 η) atTop (𝓝 (π ^ 2 / 3 * (kB / e) ^ 2)) := by
  have h := lorenz_acoustic_tendsto_atTop.const_mul ((kB / e) ^ 2)
  rw [mul_comm] at h
  refine h.congr (fun η => ?_)
  rw [spec_lorenz_seebeck_target]; ring

/-- Spec `lorenz-polar`, metal (Sommerfeld) limit: `L → π²/3 (k_B/e)²` as `η → +∞`. -/
theorem spec_lorenz_polar_metal_limit (kB e : ℝ) :
    Tendsto (fun η => lorenz kB e 2 η) atTop (𝓝 (π ^ 2 / 3 * (kB / e) ^ 2)) := by
  have h := lorenz_r1_tendsto_atTop.const_mul ((kB / e) ^ 2)
  rw [mul_comm] at h
  refine h.congr (fun η => ?_)
  rw [spec_lorenz_polar_target]; ring

/-- Spec `lorenz-impurity`, metal (Sommerfeld) limit: `L → π²/3 (k_B/e)²` as `η → +∞`. -/
theorem spec_lorenz_impurity_metal_limit (kB e : ℝ) :
    Tendsto (fun η => lorenz kB e 3 η) atTop (𝓝 (π ^ 2 / 3 * (kB / e) ^ 2)) := by
  have h := lorenz_r2_tendsto_atTop.const_mul ((kB / e) ^ 2)
  rw [mul_comm] at h
  refine h.congr (fun η => ?_)
  rw [spec_lorenz_impurity_target]; ring

/-- The metal limit of the Lorenz number for each of the three scattering exponents. -/
theorem lorenz_metal_limit (kB e s : ℝ) (hs : s = 1 ∨ s = 2 ∨ s = 3) :
    Tendsto (fun η => lorenz kB e s η) atTop (𝓝 (π ^ 2 / 3 * (kB / e) ^ 2)) := by
  rcases hs with rfl | rfl | rfl
  · exact spec_lorenz_seebeck_metal_limit kB e
  · exact spec_lorenz_polar_metal_limit kB e
  · exact spec_lorenz_impurity_metal_limit kB e

/-- Mott form of the degenerate Seebeck coefficient (acoustic-phonon scattering):
`η · S → π²/3 · k_B/e` as `η → +∞`, so `S ≈ (π²/3)(k_B/e)(k_B T/μ)` in a metal. -/
theorem spec_seebeck_acoustic_metal_limit (kB e : ℝ) :
    Tendsto (fun η => η * seebeck kB e 1 η) atTop (𝓝 (π ^ 2 / 3 * (kB / e))) := by
  have h := seebeck_acoustic_mul_tendsto_atTop.const_mul (kB / e)
  rw [mul_comm] at h
  refine h.congr (fun η => ?_)
  rw [spec_pisarenko_target]; ring

/-! ## Wiedemann–Franz law -/

/-- Electrical conductivity in the relaxation-time model, `σ = e² K_0`, with the kinetic
integral in reduced energy and `A > 0` the constant prefactor of the transport distribution
`Σ(E) = A' E^s` (absorbing `(k_B T)^s`): `σ = e² A K_0(s, η)` (Ashcroft & Mermin Ch. 13). -/
def conductivity (e A s η : ℝ) : ℝ := e ^ 2 * A * K 0 s η

/-- Electronic thermal conductivity in the relaxation-time model,
`κ_e = (1/T)(K_2 − K_1²/K_0)`, with `K_n = (k_B T)^n A K_n^{reduced}`:
`κ_e = k_B² T A (K_2 − K_1²/K_0)` in reduced energy (Ashcroft & Mermin Ch. 13). -/
def thermalConductivity (kB T A s η : ℝ) : ℝ :=
  kB ^ 2 * T * A * (K 2 s η - K 1 s η ^ 2 / K 0 s η)

/-- `κ_e = L σ T` exactly, with `L = (k_B/e)² (K_2/K_0 − (K_1/K_0)²)`. -/
theorem thermalConductivity_eq_lorenz_mul (kB e T A s η : ℝ) (he : e ≠ 0) (hs : 0 < s) :
    thermalConductivity kB T A s η = lorenz kB e s η * conductivity e A s η * T := by
  have hK : K 0 s η ≠ 0 := by
    rw [K0_eq s η hs]; exact mul_ne_zero hs.ne' (fermi_ne_zero _ _ (by linarith))
  simp only [thermalConductivity, lorenz, lorenzReduced, conductivity]
  field_simp

/-- Spec `wiedemann-franz`, as the degenerate limit: `κ_e / (σ T) → π²/3 (k_B/e)²` as
`η → +∞`, for acoustic, polar-optical and ionised-impurity scattering. -/
theorem spec_wiedemann_franz_metal_limit (kB e T A s : ℝ) (he : e ≠ 0) (hT : 0 < T)
    (hA : 0 < A) (hs : s = 1 ∨ s = 2 ∨ s = 3) :
    Tendsto (fun η => thermalConductivity kB T A s η / (conductivity e A s η * T)) atTop
      (𝓝 (π ^ 2 / 3 * (kB / e) ^ 2)) := by
  have hs0 : 0 < s := by rcases hs with rfl | rfl | rfl <;> norm_num
  refine (lorenz_metal_limit kB e s hs).congr (fun η => ?_)
  have hσ : conductivity e A s η ≠ 0 := by
    simp only [conductivity]
    rw [K0_eq s η hs0]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ he) hA.ne')
      (mul_ne_zero hs0.ne' (fermi_ne_zero _ _ (by linarith)))
  rw [thermalConductivity_eq_lorenz_mul kB e T A s η he hs0]
  field_simp

/-- Spec `wiedemann-franz` in its exact form `κ = π²/3 (k_B/e)² σ T`, reached as a limit:
`κ_e / (π²/3 (k_B/e)² σ T) → 1` as `η → +∞` (`k_B ≠ 0`). -/
theorem spec_wiedemann_franz_ratio_tendsto (kB e T A s : ℝ) (hkB : kB ≠ 0) (he : e ≠ 0)
    (hT : 0 < T) (hA : 0 < A) (hs : s = 1 ∨ s = 2 ∨ s = 3) :
    Tendsto (fun η => thermalConductivity kB T A s η /
      (π ^ 2 / 3 * (kB / e) ^ 2 * conductivity e A s η * T)) atTop (𝓝 1) := by
  have hc : π ^ 2 / 3 * (kB / e) ^ 2 ≠ 0 := by positivity
  have h := (spec_wiedemann_franz_metal_limit kB e T A s he hT hA hs).div_const
    (π ^ 2 / 3 * (kB / e) ^ 2)
  rw [div_self hc] at h
  refine h.congr (fun η => ?_)
  rw [div_div, mul_comm (conductivity e A s η * T), ← mul_assoc]

/-! ## Units -/

open Stoodfast.Dim in
/-- `(k_B/e)² σ T` has the dimension of a thermal conductivity, W m⁻¹ K⁻¹. -/
theorem dim_wiedemann_franz :
    (SI.dim_k / charge) ^ (2 : ℤ) * (I / (voltage * L)) * Θ = power / (L * Θ) := by dim_eq

end Stoodfast.Transport.MetalLimits

end

#print axioms Stoodfast.Transport.MetalLimits.spec_lorenz_seebeck_metal_limit
#print axioms Stoodfast.Transport.MetalLimits.spec_lorenz_polar_metal_limit
#print axioms Stoodfast.Transport.MetalLimits.spec_lorenz_impurity_metal_limit
#print axioms Stoodfast.Transport.MetalLimits.spec_seebeck_acoustic_metal_limit
#print axioms Stoodfast.Transport.MetalLimits.thermalConductivity_eq_lorenz_mul
#print axioms Stoodfast.Transport.MetalLimits.spec_wiedemann_franz_metal_limit
#print axioms Stoodfast.Transport.MetalLimits.spec_wiedemann_franz_ratio_tendsto
#print axioms Stoodfast.Transport.MetalLimits.dim_wiedemann_franz
