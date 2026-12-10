/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.StatMech.FermiDirac

/-!
# Transport layer · electron transport from the Boltzmann equation

**Where this sits.** This file is built on the physics layer's Fermi–Dirac integrals
(`Stoodfast.Physics.FermiDirac`). Nothing here is assumed about the integrals: every
formula is reduced to the `F_j` by theorems proved below.

**The physics taken as definitions.** In the relaxation-time approximation of the Boltzmann
transport equation, the electrical conductivity `σ`, Seebeck coefficient `S` and electronic
thermal conductivity `κ_e` of a single band are moments of the *transport distribution*
`Σ(E)` against the energy derivative of the Fermi–Dirac function:

  `K_n = ∫ Σ(E) (E − μ)^n (−∂f/∂E) dE`,
  `σ = e² K_0`,  `S = (1/(eT)) K_1/K_0`,  `κ_e = (1/T)(K_2 − K_1²/K_0)`,

so the Lorenz number is `L = κ_e/(σT) = (k_B/e)² · [K_2/K_0 − (K_1/K_0)²]` in reduced
energy `x = E/(k_B T)`.

For a parabolic band with relaxation time `τ ∝ E^r`, `Σ(E) ∝ E^{r + 3/2}`. Writing
`s = r + 3/2` (M. Lundstrom, *Fundamentals of Carrier Transport*, 2nd ed., CUP 2000, Ch. 3–4):
* acoustic-phonon (deformation-potential) scattering: `r = −1/2`, `s = 1`;
* polar-optical-phonon scattering (high-temperature form): `r = +1/2`, `s = 2`;
* ionised-impurity scattering (Brooks–Herring / Conwell–Weisskopf power law): `r = 3/2`, `s = 3`.

## Main results

* `K0_eq`, `K1_eq`, `K2_eq`: the three kinetic integrals in terms of `F_j`.
* `seebeck_eq`: `S = (k_B/e) · [(s+1) F_s / (s F_{s−1}) − η]`.
* `lorenz_eq`: `L = (k_B/e)² · [s(s+2) F_{s−1} F_{s+1} − (s+1)² F_s²] / (s F_{s−1})²`.
* `hallFactor_eq`: the Hall factor `r_H = ⟨τ²⟩⟨1⟩/⟨τ⟩²` for acoustic scattering is
  `3 F_{1/2} F_{−1/2} / (4 F_0²)`.

## Limits

The Boltzmann equation, the relaxation-time approximation, the parabolic band
and the power-law scattering time are models, stated as definitions. Lean proves the
reduction to Fermi–Dirac integrals is exact; it does not prove a real material obeys them.

## References

N. W. Ashcroft and N. D. Mermin, *Solid State Physics* (1976), Ch. 13,
Eqs. (13.21)–(13.25) (equation numbers to check); G. D. Mahan and J. O. Sofo,
*Proc. Natl. Acad. Sci.* 93, 7436 (1996) (transport distribution).
-/

noncomputable section

namespace Stoodfast.Transport

open Real MeasureTheory Set Stoodfast.Physics.FermiDirac

/-- `−∂f/∂x` for the Fermi–Dirac function `f = occ η x`: equal to `f (1 − f)`. -/
def negDf (η x : ℝ) : ℝ := occ η x * (1 - occ η x)

/-- The elementary moment `M_a(η) = ∫₀^∞ x^a (−∂f/∂x) dx`. -/
def moment (a η : ℝ) : ℝ := ∫ x in Ioi (0:ℝ), x ^ a * negDf η x

/-- `M_a = a · F_{a−1}` for `a > 0` (physics layer: integration by parts). -/
theorem moment_eq (a η : ℝ) (ha : 0 < a) : moment a η = a * fermi (a - 1) η :=
  moment_occ_deriv a η ha

/-- Kinetic integral `K_n` (in reduced energy, with the constant prefactor of `Σ` dropped):
`K_n(s, η) = ∫₀^∞ x^s (x − η)^n (−∂f/∂x) dx` (Ashcroft & Mermin, Ch. 13). -/
def K (n : ℕ) (s η : ℝ) : ℝ := ∫ x in Ioi (0:ℝ), x ^ s * (x - η) ^ n * negDf η x

private lemma mint (a η : ℝ) (ha : -1 < a) :
    IntegrableOn (fun x : ℝ => x ^ a * negDf η x) (Ioi 0) := moment_integrableOn a η ha

/-- `K_0 = M_s`: the zeroth kinetic integral is an elementary moment. -/
theorem K0_moment (s η : ℝ) : K 0 s η = moment s η := by
  simp [K, moment]

/-- `K_1 = M_{s+1} − η M_s` (for `s > −1`). -/
theorem K1_moment (s η : ℝ) (hs : -1 < s) : K 1 s η = moment (s + 1) η - η * moment s η := by
  simp only [K, moment, pow_one]
  rw [← integral_const_mul,
    ← integral_sub (mint (s + 1) η (by linarith)) ((mint s η hs).const_mul η)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : (0:ℝ) < x := hx
  simp only [rpow_add_one hx0.ne']
  ring

/-- `K_2 = M_{s+2} − 2η M_{s+1} + η² M_s` (for `s > −1`). -/
theorem K2_moment (s η : ℝ) (hs : -1 < s) :
    K 2 s η = moment (s + 2) η - 2 * η * moment (s + 1) η + η ^ 2 * moment s η := by
  simp only [K, moment]
  have i1 := mint (s + 2) η (by linarith)
  have i2 := (mint (s + 1) η (by linarith)).const_mul (2 * η)
  have i3 := (mint s η hs).const_mul (η ^ 2)
  have h1 : ∫ x in Ioi (0:ℝ), (x ^ (s + 2) * negDf η x - 2 * η * (x ^ (s + 1) * negDf η x)
      + η ^ 2 * (x ^ s * negDf η x)) =
      (∫ x in Ioi (0:ℝ), x ^ (s + 2) * negDf η x)
        - 2 * η * (∫ x in Ioi (0:ℝ), x ^ (s + 1) * negDf η x)
        + η ^ 2 * ∫ x in Ioi (0:ℝ), x ^ s * negDf η x := by
    have e1 := integral_add (i1.sub i2) i3
    simp only [Pi.sub_apply] at e1
    rw [e1, integral_sub i1 i2, integral_const_mul, integral_const_mul]
  rw [← h1]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : (0:ℝ) < x := hx
  have h2 : x ^ (s + 2) = x ^ s * x ^ 2 := by
    rw [show s + 2 = s + (2:ℕ) by norm_num, rpow_add_natCast hx0.ne']
  simp only [rpow_add_one hx0.ne', h2]
  ring

/-- `K_0 = s F_{s−1}`. -/
theorem K0_eq (s η : ℝ) (hs : 0 < s) : K 0 s η = s * fermi (s - 1) η := by
  rw [K0_moment, moment_eq s η hs]

/-- `K_1 = (s+1) F_s − η s F_{s−1}`. -/
theorem K1_eq (s η : ℝ) (hs : 0 < s) :
    K 1 s η = (s + 1) * fermi s η - η * (s * fermi (s - 1) η) := by
  rw [K1_moment s η (by linarith), moment_eq (s + 1) η (by linarith), moment_eq s η hs]
  simp

/-- `K_2 = (s+2) F_{s+1} − 2η (s+1) F_s + η² s F_{s−1}`. -/
theorem K2_eq (s η : ℝ) (hs : 0 < s) :
    K 2 s η = (s + 2) * fermi (s + 1) η - 2 * η * ((s + 1) * fermi s η)
      + η ^ 2 * (s * fermi (s - 1) η) := by
  rw [K2_moment s η (by linarith), moment_eq (s + 2) η (by linarith),
    moment_eq (s + 1) η (by linarith), moment_eq s η hs]
  simp only [add_sub_cancel_right]
  rw [show s + 2 - 1 = s + 1 by ring]

/-- Reduced Seebeck coefficient `S / (k_B/e) = K_1 / K_0` (Ashcroft & Mermin, Ch. 13;
magnitude, i.e. sign convention of the carrier charge dropped). -/
def seebeckReduced (s η : ℝ) : ℝ := K 1 s η / K 0 s η

/-- Reduced Lorenz number `L / (k_B/e)² = K_2/K_0 − (K_1/K_0)²`. -/
def lorenzReduced (s η : ℝ) : ℝ := K 2 s η / K 0 s η - (K 1 s η / K 0 s η) ^ 2

/-- **Seebeck coefficient in Fermi–Dirac integrals:**
`S/(k_B/e) = (s+1) F_s / (s F_{s−1}) − η`. -/
theorem seebeck_eq (s η : ℝ) (hs : 0 < s) :
    seebeckReduced s η = (s + 1) * fermi s η / (s * fermi (s - 1) η) - η := by
  have hF : fermi (s - 1) η ≠ 0 := fermi_ne_zero _ _ (by linarith)
  rw [seebeckReduced, K1_eq s η hs, K0_eq s η hs]
  field_simp

/-- **Lorenz number in Fermi–Dirac integrals:**
`L/(k_B/e)² = [s(s+2) F_{s−1} F_{s+1} − (s+1)² F_s²] / (s F_{s−1})²`. -/
theorem lorenz_eq (s η : ℝ) (hs : 0 < s) :
    lorenzReduced s η =
      (s * (s + 2) * fermi (s - 1) η * fermi (s + 1) η - (s + 1) ^ 2 * fermi s η ^ 2) /
        (s * fermi (s - 1) η) ^ 2 := by
  have hF : fermi (s - 1) η ≠ 0 := fermi_ne_zero _ _ (by linarith)
  rw [lorenzReduced, K2_eq s η hs, K1_eq s η hs, K0_eq s η hs]
  field_simp
  ring

/-- Energy average used for the Hall factor: `⟨τ^m⟩ ∝ ∫ x^{3/2} x^{m r} (−∂f/∂x) dx` for
`τ ∝ x^r` (Lundstrom, *Fundamentals of Carrier Transport*, Ch. 4, Hall factor
`r_H = ⟨τ²⟩/⟨τ⟩²` with the averages normalised by `⟨1⟩`). -/
def tauAverage (m : ℕ) (r η : ℝ) : ℝ := moment (3 / 2 + m * r) η

/-- Hall factor `r_H = ⟨τ²⟩⟨1⟩ / ⟨τ⟩²`. -/
def hallFactor (r η : ℝ) : ℝ := tauAverage 2 r η * tauAverage 0 r η / tauAverage 1 r η ^ 2

/-- **Hall factor for acoustic-phonon scattering** (`r = −1/2`):
`r_H = 3 F_{1/2} F_{−1/2} / (4 F_0²)`. -/
theorem hallFactor_eq (η : ℝ) :
    hallFactor (-1 / 2) η = 3 * fermi (1 / 2) η * fermi (-1 / 2) η / (4 * fermi 0 η ^ 2) := by
  have hF : fermi 0 η ≠ 0 := fermi_ne_zero _ _ (by norm_num)
  simp only [hallFactor, tauAverage]
  rw [show (3:ℝ) / 2 + ((2:ℕ):ℝ) * (-1 / 2) = 1 / 2 by norm_num,
    show (3:ℝ) / 2 + ((0:ℕ):ℝ) * (-1 / 2) = 3 / 2 by norm_num,
    show (3:ℝ) / 2 + ((1:ℕ):ℝ) * (-1 / 2) = 1 by norm_num,
    moment_eq _ η (by norm_num), moment_eq _ η (by norm_num), moment_eq _ η (by norm_num)]
  rw [show (1:ℝ) / 2 - 1 = -1 / 2 by norm_num, show (3:ℝ) / 2 - 1 = 1 / 2 by norm_num,
    show (1:ℝ) - 1 = 0 by norm_num]
  field_simp
  ring

end Stoodfast.Transport

end

#print axioms Stoodfast.Transport.seebeck_eq
#print axioms Stoodfast.Transport.lorenz_eq
#print axioms Stoodfast.Transport.hallFactor_eq
