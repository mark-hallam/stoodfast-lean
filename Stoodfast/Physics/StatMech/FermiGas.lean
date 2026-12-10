/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.StatMech.FermiDirac

/-!
# Physics layer · statistical mechanics · the ideal Fermi gas with a parabolic band

Electrons with density of states `g(E) = C √E` per unit volume (a parabolic band) fill
states with the Fermi–Dirac occupation `1/(1 + exp(E/(kT) − η))`, `η = μ/(kT)`. Their number
and energy per unit volume are

  `n = ∫₀^∞ g(E) f(E) dE = C (kT)^{3/2} F_{1/2}(η)`,
  `u = ∫₀^∞ E g(E) f(E) dE = C (kT)^{5/2} F_{3/2}(η)`,

with the unnormalised Fermi–Dirac integrals `F_j` of `FermiDirac.lean`.

## Main results

No `sorry`, no new axioms.

* `integral_rpow_mul_occ_div`: `∫₀^∞ E^j f(E) dE = (kT)^{j+1} F_j(η)` (substitution
  `E = kT x`), for every real `j` and `kT > 0`.
* `density_eq`, `energyDensity_eq`: the two formulas above.
* `dosPrefactor_mul`: for free electrons (spin 2, mass `m`), with
  `C = (2m/ħ²)^{3/2}/(2π²)`, `C (kT)^{3/2} = 2 · N_c/√π` where
  `N_c = 2 (m kT/(2πħ²))^{3/2}` is the effective density of states, so that
  `n = N_c (2/√π) F_{1/2}(η)`.

## Assumptions

As definitions: the parabolic density of states `g(E) = C √E` (`E ≥ 0`); the
Fermi–Dirac occupation; for `dosPrefactor`, the free-electron value of `C` (cited).

## Not proved

The counting of plane-wave states that gives `g(E)`.

## References

N. W. Ashcroft and N. D. Mermin, *Solid State Physics* (1976), ch. 2 (Eqs. (2.61),
(2.65) for the density of states and the Sommerfeld integrals — numbers to check);
S. M. Sze, *Physics of Semiconductor Devices*, 2nd ed. (1981), ch. 1 (effective density of
states `N_c = 2(2π m kT/h²)^{3/2}`).
-/

noncomputable section

namespace Stoodfast.Physics.StatMech.FermiGas

open Real MeasureTheory Set Stoodfast.Physics.FermiDirac

/-- **Scaling**: `∫₀^∞ E^j / (1 + exp(E/τ − η)) dE = τ^{j+1} F_j(η)` for `τ > 0`. -/
theorem integral_rpow_mul_occ_div (j η : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∫ E in Ioi (0 : ℝ), E ^ j * occ η (E / τ) = τ ^ (j + 1) * fermi j η := by
  have h := integral_comp_mul_left_Ioi (fun E => E ^ j * occ η (E / τ)) 0 hτ
  rw [mul_zero] at h
  have hc : ∫ x in Ioi (0 : ℝ), (τ * x) ^ j * occ η (τ * x / τ) = τ ^ j * fermi j η := by
    rw [fermi, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    rw [mul_rpow hτ.le hx0, mul_div_cancel_left₀ _ hτ.ne']; ring
  rw [hc, smul_eq_mul] at h
  rw [rpow_add_one hτ.ne']
  field_simp at h ⊢
  linarith

/-- Number of electrons per unit volume, `n = ∫₀^∞ C √E f(E) dE`,
`f(E) = 1/(1 + e^{E/(kT) − η})`. -/
def density (C k T η : ℝ) : ℝ := ∫ E in Ioi (0 : ℝ), C * E ^ (1 / 2 : ℝ) * occ η (E / (k * T))

/-- Energy per unit volume, `u = ∫₀^∞ E · C √E f(E) dE`. -/
def energyDensity (C k T η : ℝ) : ℝ :=
  ∫ E in Ioi (0 : ℝ), E * (C * E ^ (1 / 2 : ℝ) * occ η (E / (k * T)))

/-- Electron density of a parabolic band: `n = C (kT)^{3/2} F_{1/2}(η)` for `k, T > 0`. -/
theorem density_eq (C η : ℝ) {k T : ℝ} (hk : 0 < k) (hT : 0 < T) :
    density C k T η = C * (k * T) ^ (3 / 2 : ℝ) * fermi (1 / 2) η := by
  rw [density]
  have : ∀ E, C * E ^ (1 / 2 : ℝ) * occ η (E / (k * T)) =
      C * (E ^ (1 / 2 : ℝ) * occ η (E / (k * T))) :=
    fun E => by ring
  simp only [this]
  rw [integral_const_mul, integral_rpow_mul_occ_div _ _ (by positivity)]
  norm_num; ring

/-- Energy density of a parabolic band: `u = C (kT)^{5/2} F_{3/2}(η)` for `k, T > 0`. -/
theorem energyDensity_eq (C η : ℝ) {k T : ℝ} (hk : 0 < k) (hT : 0 < T) :
    energyDensity C k T η = C * (k * T) ^ (5 / 2 : ℝ) * fermi (3 / 2) η := by
  rw [energyDensity]
  have : ∫ E in Ioi (0 : ℝ), E * (C * E ^ (1 / 2 : ℝ) * occ η (E / (k * T))) =
      ∫ E in Ioi (0 : ℝ), C * (E ^ (3 / 2 : ℝ) * occ η (E / (k * T))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun E hE => ?_
    have hE0 : (0 : ℝ) < E := hE
    have : E ^ (3 / 2 : ℝ) = E * E ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hE0, rpow_one]
    rw [this]; ring
  rw [this, integral_const_mul, integral_rpow_mul_occ_div _ _ (by positivity)]
  norm_num; ring

/-- Free-electron density-of-states prefactor (spin 2): `g(E) = (2m/ħ²)^{3/2} √E/(2π²)`. -/
def dosPrefactor (m hbar : ℝ) : ℝ := (2 * m / hbar ^ 2) ^ (3 / 2 : ℝ) / (2 * π ^ 2)

/-- `x^{3/2} = x √x` for `x ≥ 0`. -/
lemma rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * sqrt x := by
  rcases hx.eq_or_lt with h | h
  · subst h; simp
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add h, rpow_one, sqrt_eq_rpow]

/-- `C (kT)^{3/2} = 2 · (2 (m kT/(2πħ²))^{3/2}/√π)`: the free-electron prefactor in terms of
the effective density of states `N_c = 2 (m kT/(2πħ²))^{3/2}`. -/
theorem dosPrefactor_mul {m hbar k T : ℝ} (hm : 0 < m) (hh : 0 < hbar) (hk : 0 < k)
    (hT : 0 < T) :
    dosPrefactor m hbar * (k * T) ^ (3 / 2 : ℝ) =
      2 * (2 * (m * k * T / (2 * π * hbar ^ 2)) ^ (3 / 2 : ℝ) / sqrt π) := by
  set a := m * k * T / (2 * π * hbar ^ 2) with ha
  have ha0 : 0 < a := by positivity
  rw [dosPrefactor, div_mul_eq_mul_div, ← mul_rpow (by positivity) (by positivity)]
  have h1 : 2 * m / hbar ^ 2 * (k * T) = 4 * π * a := by rw [ha]; field_simp; ring
  rw [h1, mul_rpow (by positivity) ha0.le, rpow_three_halves (by positivity : (0 : ℝ) ≤ 4 * π),
    rpow_three_halves ha0.le]
  have hs : sqrt (4 * π) = 2 * sqrt π := by
    rw [sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [hs]
  have hpi : sqrt π ^ 2 = π := sq_sqrt pi_pos.le
  have hsp : 0 < sqrt π := sqrt_pos.2 pi_pos
  field_simp
  rw [hpi]; ring

end Stoodfast.Physics.StatMech.FermiGas

end

#print axioms Stoodfast.Physics.StatMech.FermiGas.integral_rpow_mul_occ_div
#print axioms Stoodfast.Physics.StatMech.FermiGas.density_eq
#print axioms Stoodfast.Physics.StatMech.FermiGas.energyDensity_eq
#print axioms Stoodfast.Physics.StatMech.FermiGas.dosPrefactor_mul
