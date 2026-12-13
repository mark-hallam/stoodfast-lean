/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.StatMech.Oscillator
import Stoodfast.Physics.StatMech.Paramagnet

/-!
# Fields · quantum · hydrogen 1s probability, helium variational energy, oscillator spread

* Probability of finding the hydrogen 1s electron within radius `r`:
  `P = 1 − e^{−2r/a₀}(1 + 2r/a₀ + 2(r/a₀)²)` (spec `hydrogen-ground-state-radial-probability`).
* Helium-like variational ground-state energy `−E_h (Z − 5/16)²` with
  `E_h = m e⁴/(4 ε₀² h²)` (spec `helium-variational-ground-state-energy`).
* Thermal position variance of a quantum oscillator
  `⟨x²⟩ = ħ/(2mω) / tanh(ħω/(2 k_B T))` (spec `oscillator-thermal-position-variance`).

## Main results

No `sorry`, no new axioms.
* `cumulative1s_hasDerivAt`, `cumulative1s_eq_integral`: `P(x) = ∫₀ˣ 4s² e^{−2s} ds`, the
  integral of the 1s radial density (in units of `a₀`); `hydrogenProb_hasDerivAt`: in SI
  form `dP/dr = (4r²/a₀³) e^{−2r/a₀}`; `hydrogenProb_tendsto_one`: `P → 1` as `r → ∞`
  (normalisation, spec `limits[1]`).
* `heliumTrial_ge`, `heliumEnergy_eq_trial_min`: the trial energy
  `E_h (ζ² − 2Zζ + 5ζ/8)` is smallest at `ζ = Z − 5/16`, where it equals the spec's formula;
  `heliumEnergy_sub_unsold`: the formula differs from first-order perturbation theory
  `−E_h (Z² − 5Z/8)` by the constant `−(25/256) E_h`; `heliumEnergy_large_Z`:
  energy/(−E_h Z²) → 1 as `Z → ∞`.
* `positionVariance_eq_meanEnergy`: the spec's variance is the canonical mean energy of the
  oscillator (proved in `Stoodfast.Physics.StatMech.Oscillator`) divided by `mω²`;
  `positionVariance_low_temperature`: `⟨x²⟩ → ħ/(2mω)` as `T → 0⁺`;
  `positionVariance_high_temperature`: `⟨x²⟩/(k_B T/(mω²)) → 1` as `T → ∞`.

## Assumptions

Hydrogen: the 1s radial density `4r² e^{−2r/a₀}/a₀³` (Schrödinger ground state, taken as
given). Helium: the expectation value of the two-electron Hamiltonian in a product of two
1s orbitals of effective charge `ζ` is `E_h (ζ² − 2Zζ + 5ζ/8)` (a definition here).
Oscillator: equally spaced levels `(n + 1/2)ħω` in the canonical ensemble and the virial
relation `⟨x²⟩ = ⟨E⟩/(mω²)`.

## Not proved

The hydrogen wave function; the small-radius limit `(4/3)(r/a₀)³`; the two-electron
integrals behind the helium trial energy; the virial theorem.
-/

noncomputable section

namespace Stoodfast.Fields.Quantum.AtomsOscillator

open Real Filter Topology Set

/-! ## Hydrogen 1s cumulative probability -/

/-- Cumulative 1s probability in units of the Bohr radius: `1 − e^{−2x}(1 + 2x + 2x²)`. -/
def cumulative1s (x : ℝ) : ℝ := 1 - exp (-2 * x) * (1 + 2 * x + 2 * x ^ 2)

/-- Probability that the 1s electron is within radius `r`; `a0` is the Bohr radius
`4π ε₀ ħ²/(m e²)`. -/
def hydrogenProb (a0 r : ℝ) : ℝ := cumulative1s (r / a0)

/-- The spec's expression. -/
theorem hydrogenProb_eq (a0 r : ℝ) :
    hydrogenProb a0 r = 1 - exp (-2 * r / a0) * (1 + 2 * r / a0 + 2 * (r / a0) ^ 2) := by
  simp only [hydrogenProb, cumulative1s]
  rw [show -2 * (r / a0) = -2 * r / a0 by ring, show 2 * (r / a0) = 2 * r / a0 by ring]

/-- **The radial density.** `P'(x) = 4x² e^{−2x}`. -/
theorem cumulative1s_hasDerivAt (x : ℝ) :
    HasDerivAt cumulative1s (4 * x ^ 2 * exp (-2 * x)) x := by
  have he : HasDerivAt (fun x : ℝ => exp (-2 * x)) (exp (-2 * x) * (-2 * 1)) x :=
    ((hasDerivAt_id' x).const_mul (-2)).exp
  have hp : HasDerivAt (fun x : ℝ => 1 + 2 * x + 2 * x ^ 2)
      (2 * 1 + 2 * ((2 : ℕ) * x ^ (2 - 1))) x :=
    (((hasDerivAt_id' x).const_mul 2).const_add 1).add ((hasDerivAt_pow 2 x).const_mul 2)
  have h := (he.mul hp).const_sub 1
  unfold cumulative1s
  convert h using 1
  norm_num
  ring

/-- `P(0) = 0`. -/
theorem cumulative1s_zero : cumulative1s 0 = 0 := by
  simp [cumulative1s]

/-- **The formula is the integral of the radial density**: `P(x) = ∫₀ˣ 4s² e^{−2s} ds`. -/
theorem cumulative1s_eq_integral (x : ℝ) :
    cumulative1s x = ∫ s in (0 : ℝ)..x, 4 * s ^ 2 * exp (-2 * s) := by
  have hcont : Continuous (fun s : ℝ => 4 * s ^ 2 * exp (-2 * s)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => cumulative1s_hasDerivAt s)
    (hcont.intervalIntegrable _ _), cumulative1s_zero, sub_zero]

/-- In SI form: `dP/dr = (4r²/a₀³) e^{−2r/a₀}`. -/
theorem hydrogenProb_hasDerivAt {a0 : ℝ} (ha : a0 ≠ 0) (r : ℝ) :
    HasDerivAt (fun r => hydrogenProb a0 r) (4 * r ^ 2 / a0 ^ 3 * exp (-2 * r / a0)) r := by
  have h := (cumulative1s_hasDerivAt (r / a0)).comp r ((hasDerivAt_id' r).div_const a0)
  simp only [hydrogenProb]
  convert h using 1
  · rfl
  · rw [show -2 * (r / a0) = -2 * r / a0 by ring]
    field_simp

/-- Normalisation in reduced units: `P(x) → 1` as `x → ∞`. -/
theorem cumulative1s_tendsto_one : Tendsto cumulative1s atTop (𝓝 1) := by
  have h2x : Tendsto (fun x : ℝ => 2 * x) atTop atTop := tendsto_id.const_mul_atTop two_pos
  have hn : ∀ n : ℕ, Tendsto (fun x : ℝ => (2 * x) ^ n * exp (-(2 * x))) atTop (𝓝 0) :=
    fun n => (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp h2x
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (((hn 0).add (hn 1)).add ((hn 2).div_const 2))
  simp only [add_zero, zero_div, sub_zero] at h
  refine h.congr (fun x => ?_)
  simp only [cumulative1s]
  rw [show -(2 * x) = -2 * x by ring]
  ring

/-- Large radius (spec `limits[1]`): `P → 1` as `r → ∞`. -/
theorem hydrogenProb_tendsto_one {a0 : ℝ} (ha : 0 < a0) :
    Tendsto (fun r => hydrogenProb a0 r) atTop (𝓝 1) :=
  cumulative1s_tendsto_one.comp (tendsto_id.atTop_div_const ha)

/-! ## Helium variational energy -/

/-- Trial energy of a helium-like ion in a product of two 1s orbitals of effective charge `ζ`:
`E_h (ζ² − 2Zζ + 5ζ/8)`, with `E_h` the Hartree energy. -/
def heliumTrial (Eh Z ζ : ℝ) : ℝ := Eh * (ζ ^ 2 - 2 * Z * ζ + 5 / 8 * ζ)

/-- The spec's formula `−m e⁴/(4 ε₀² h²) · (Z − 5/16)²`. -/
def heliumEnergy (m e eps0 h Z : ℝ) : ℝ := -m * e ^ 4 / (4 * eps0 ^ 2 * h ^ 2) * (Z - 5 / 16) ^ 2

/-- **Variational minimum.** For `E_h ≥ 0`, every effective charge gives a trial energy at
least that of `ζ = Z − 5/16`. -/
theorem heliumTrial_ge {Eh : ℝ} (hEh : 0 ≤ Eh) (Z ζ : ℝ) :
    heliumTrial Eh Z (Z - 5 / 16) ≤ heliumTrial Eh Z ζ := by
  have e : heliumTrial Eh Z ζ - heliumTrial Eh Z (Z - 5 / 16) = Eh * (ζ - (Z - 5 / 16)) ^ 2 := by
    unfold heliumTrial
    ring
  have : 0 ≤ Eh * (ζ - (Z - 5 / 16)) ^ 2 := by positivity
  linarith

/-- **The spec's formula is the minimum of the trial energy**, with
`E_h = m e⁴/(4 ε₀² h²)`. -/
theorem heliumEnergy_eq_trial_min (m e eps0 h Z : ℝ) :
    heliumEnergy m e eps0 h Z =
      heliumTrial (m * e ^ 4 / (4 * eps0 ^ 2 * h ^ 2)) Z (Z - 5 / 16) := by
  unfold heliumEnergy heliumTrial
  ring

/-- The variational energy lies below first-order perturbation theory (spec `limits[1]`,
Unsöld) by the `Z`-independent amount `(25/256) E_h`. -/
theorem heliumEnergy_sub_unsold (m e eps0 h Z : ℝ) :
    heliumEnergy m e eps0 h Z - -m * e ^ 4 / (4 * eps0 ^ 2 * h ^ 2) * (Z ^ 2 - 5 * Z / 8) =
      -(25 / 256) * (m * e ^ 4 / (4 * eps0 ^ 2 * h ^ 2)) := by
  unfold heliumEnergy
  ring

/-- Large nuclear charge (spec `limits[0]`): energy/(−E_h Z²) → 1 as `Z → ∞`. -/
theorem heliumEnergy_large_Z {m e eps0 h : ℝ} (hE : m * e ^ 4 / (4 * eps0 ^ 2 * h ^ 2) ≠ 0) :
    Tendsto (fun Z => heliumEnergy m e eps0 h Z /
      (-m * e ^ 4 / (4 * eps0 ^ 2 * h ^ 2) * Z ^ 2)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun Z : ℝ => 5 / 16 / Z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hl := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).pow 2
  rw [sub_zero, one_pow] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Z hZ
  have hE' : -m * e ^ 4 / (4 * eps0 ^ 2 * h ^ 2) ≠ 0 := by
    rw [neg_mul, neg_div]
    exact neg_ne_zero.mpr hE
  unfold heliumEnergy
  rw [mul_div_mul_left _ _ hE']
  field_simp

/-! ## Thermal position variance of an oscillator -/

/-- Thermal position variance `ħ/(2mω) / tanh(ħω/(2 k_B T))`. -/
def positionVariance (hbar m ω kB T : ℝ) : ℝ :=
  hbar / (2 * m * ω) / tanh (hbar * ω / (2 * kB * T))

/-- `1/2 + 1/(eˣ − 1) = 1/(2 tanh(x/2))` for `x > 0`. -/
lemma half_add_planckOcc {x : ℝ} (hx : 0 < x) :
    1 / 2 + Stoodfast.Physics.StatMech.Oscillator.planckOcc x = 1 / (2 * tanh (x / 2)) := by
  have ha : 1 < exp (x / 2) := by linarith [Real.add_one_lt_exp (show x / 2 ≠ 0 by positivity)]
  have hx2 : exp x = exp (x / 2) ^ 2 := by
    rw [sq, ← exp_add]
    congr 1
    ring
  rw [Stoodfast.Physics.StatMech.Oscillator.planckOcc, tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq,
    exp_neg, hx2]
  have h0 : exp (x / 2) ≠ 0 := (exp_pos _).ne'
  have h1 : exp (x / 2) ^ 2 - 1 ≠ 0 := by nlinarith
  have h2 : exp (x / 2) ^ 2 + 1 ≠ 0 := by positivity
  have h3 : exp (x / 2) - (exp (x / 2))⁻¹ ≠ 0 := by
    have : (exp (x / 2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
    linarith
  field_simp
  ring

/-- **The variance from the canonical mean energy.** With levels `(n + 1/2)ħω` at inverse
temperature `1/(k_B T)`, the mean energy divided by `mω²` (the virial relation
`⟨x²⟩ = ⟨E⟩/(mω²)`) is the spec's formula. -/
theorem positionVariance_eq_meanEnergy {hbar m ω kB T : ℝ} (hh : 0 < hbar) (hω : 0 < ω)
    (hkB : 0 < kB) (hT : 0 < T) :
    Stoodfast.Physics.StatMech.meanEnergy
      (Stoodfast.Physics.StatMech.Oscillator.level (hbar * ω)) (1 / (kB * T)) / (m * ω ^ 2) =
      positionVariance hbar m ω kB T := by
  have hβ : 0 < 1 / (kB * T) := by positivity
  have hε : 0 < hbar * ω := by positivity
  rw [Stoodfast.Physics.StatMech.Oscillator.meanEnergy_eq hβ hε,
    half_add_planckOcc (mul_pos hβ hε), positionVariance,
    show 1 / (kB * T) * (hbar * ω) / 2 = hbar * ω / (2 * kB * T) by ring]
  field_simp

/-- Low temperature (spec `limits[1]`): `⟨x²⟩ → ħ/(2mω)`, the zero-point spread, as
`T → 0⁺`. -/
theorem positionVariance_low_temperature {hbar ω kB : ℝ} (hh : 0 < hbar) (hω : 0 < ω)
    (hkB : 0 < kB) (m : ℝ) :
    Tendsto (fun T => positionVariance hbar m ω kB T) (𝓝[>] 0) (𝓝 (hbar / (2 * m * ω))) := by
  have hu : Tendsto (fun T : ℝ => hbar * ω / (2 * kB * T)) (𝓝[>] 0) atTop := by
    refine (tendsto_inv_nhdsGT_zero.const_mul_atTop
      (show 0 < hbar * ω / (2 * kB) by positivity)).congr (fun T => ?_)
    ring
  have hl := (Stoodfast.Physics.StatMech.Paramagnet.coth_tendsto_atTop.comp hu).const_mul
    (hbar / (2 * m * ω))
  rw [mul_one] at hl
  refine hl.congr (fun T => ?_)
  simp only [Function.comp_apply, positionVariance]
  rw [tanh_eq_sinh_div_cosh, div_div_eq_mul_div]
  ring

/-- High temperature (spec `limits[0]`): `⟨x²⟩/(k_B T/(mω²)) → 1` as `T → ∞` (classical
equipartition). -/
theorem positionVariance_high_temperature {hbar m ω kB : ℝ} (hh : 0 < hbar) (hm : 0 < m)
    (hω : 0 < ω) (hkB : 0 < kB) :
    Tendsto (fun T => positionVariance hbar m ω kB T / (kB * T / (m * ω ^ 2))) atTop
      (𝓝 1) := by
  have hs : Tendsto (fun u : ℝ => sinh u / u) (𝓝[≠] 0) (𝓝 1) := by
    have h := (Real.hasDerivAt_sinh 0).tendsto_slope_zero
    simp only [zero_add, sinh_zero, sub_zero, smul_eq_mul, cosh_zero] at h
    refine h.congr (fun u => ?_)
    rw [div_eq_inv_mul]
  have hc : Tendsto cosh (𝓝[≠] 0) (𝓝 1) := by
    have := continuous_cosh.tendsto 0
    rw [cosh_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hl := hc.div hs one_ne_zero
  rw [div_one] at hl
  have hu0 : Tendsto (fun T : ℝ => hbar * ω / (2 * kB * T)) atTop (𝓝 0) := by
    refine (tendsto_const_nhds (x := hbar * ω / (2 * kB))).div_atTop tendsto_id |>.congr
      (fun T => ?_)
    simp only [id]
    ring
  have hu : Tendsto (fun T : ℝ => hbar * ω / (2 * kB * T)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu0, by
      filter_upwards [eventually_gt_atTop 0] with T hT
      have : 0 < hbar * ω / (2 * kB * T) := by positivity
      exact this.ne'⟩
  refine (hl.comp hu).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hpos : 0 < hbar * ω / (2 * kB * T) := by positivity
  have hsinh : sinh (hbar * ω / (2 * kB * T)) ≠ 0 := (sinh_pos_iff.2 hpos).ne'
  have hcosh : cosh (hbar * ω / (2 * kB * T)) ≠ 0 := (cosh_pos _).ne'
  simp only [Function.comp_apply, Pi.div_apply, positionVariance]
  rw [tanh_eq_sinh_div_cosh]
  field_simp

end Stoodfast.Fields.Quantum.AtomsOscillator

#print axioms Stoodfast.Fields.Quantum.AtomsOscillator.cumulative1s_eq_integral
#print axioms Stoodfast.Fields.Quantum.AtomsOscillator.hydrogenProb_hasDerivAt
#print axioms Stoodfast.Fields.Quantum.AtomsOscillator.hydrogenProb_tendsto_one
#print axioms Stoodfast.Fields.Quantum.AtomsOscillator.heliumTrial_ge
#print axioms Stoodfast.Fields.Quantum.AtomsOscillator.heliumEnergy_eq_trial_min
#print axioms Stoodfast.Fields.Quantum.AtomsOscillator.heliumEnergy_large_Z
#print axioms Stoodfast.Fields.Quantum.AtomsOscillator.positionVariance_eq_meanEnergy
#print axioms Stoodfast.Fields.Quantum.AtomsOscillator.positionVariance_low_temperature
#print axioms Stoodfast.Fields.Quantum.AtomsOscillator.positionVariance_high_temperature
