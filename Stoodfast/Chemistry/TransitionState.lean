/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Chemistry.Equilibrium

/-!
# Chemistry layer · transition-state theory: the Eyring equation

**Definitions.** Transition-state theory writes the rate constant as the universal frequency
`k_B T/h` times the equilibrium constant `K‡` for forming the activated complex, with
`K‡ = exp(−Δ‡G/(R T))` and `Δ‡G = Δ‡H − T Δ‡S` (H. Eyring, *J. Chem. Phys.* 3, 107 (1935);
P. Atkins, J. de Paula and J. Keeler, *Atkins' Physical Chemistry*, 11th ed., OUP 2018,
Topic 18C, Eq. 18C.10 and 18C.12 — to check; the transmission coefficient is taken as 1).
`K‡` is the chemistry-layer `equilibriumConstant` with constant `Δ‡H`, `Δ‡S`. The Arrhenius
activation energy is defined by `E_a = R T² d ln k/dT` (Atkins Topic 17D, Eq. 17D.3 — to
check).

## Main definitions

* `eyringRate`: the spec `eyring-transition-state-rate`, exact form.

## Main results

* `eyringRate_eq_tst`: `eyringRate` is `(k_B T/h) K‡`.
* `log_eyringRate_hasDerivAt`, `eyring_activation_energy`: `E_a = Δ‡H + R T`.
* `eyring_no_barrier`: `Δ‡H = Δ‡S = 0` gives `k_B T/h`.
* `tendsto_eyring_high_T`: `k/((k_B T/h) e^{Δ‡S/R}) → 1` as `T → ∞`.

## Assumptions

Transition-state theory with unit transmission coefficient; temperature-independent `Δ‡H`,
`Δ‡S`.

## Not proved

Transition-state theory itself (quasi-equilibrium, no recrossing).
-/

noncomputable section

namespace Stoodfast.Chemistry

open Real Set Filter Topology Stoodfast.Physics.Thermo

/-- The Eyring rate constant `k = (k_B T/h) exp(−(Δ‡H − T Δ‡S)/(R T))` (spec form). -/
def eyringRate (kB h R T dH dS : ℝ) : ℝ := kB * T / h * exp (-(dH - T * dS) / (R * T))

/-- **Transition-state form:** `k = (k_B T/h) K‡` with `K‡` the equilibrium constant of the
activated complex (constant `Δ‡H`, `Δ‡S`). -/
theorem eyringRate_eq_tst (kB h R T dH dS : ℝ) :
    eyringRate kB h R T dH dS =
      kB * T / h * equilibriumConstant R (fun _ => dH) (fun _ => dS) T := by
  simp [eyringRate, equilibriumConstant, lnK, gibbs]

/-- `d ln k/dT = (Δ‡H + R T)/(R T²)`. -/
theorem log_eyringRate_hasDerivAt (kB h R T dH dS : ℝ) (hkB : 0 < kB) (hh : 0 < h)
    (hR : R ≠ 0) (hT : 0 < T) :
    HasDerivAt (fun T => log (eyringRate kB h R T dH dS)) ((dH + R * T) / (R * T ^ 2)) T := by
  have hf : HasDerivAt (fun T => log (kB / h) + log T + (-dH / R * T⁻¹ + dS / R))
      (0 + T⁻¹ + (-dH / R * (-(T ^ 2)⁻¹) + 0)) T :=
    ((hasDerivAt_const T _).add (hasDerivAt_log hT.ne')).add
      (((hasDerivAt_inv hT.ne').const_mul (-dH / R)).add (hasDerivAt_const T _))
  have hval : (0 + T⁻¹ + (-dH / R * (-(T ^ 2)⁻¹) + 0)) = (dH + R * T) / (R * T ^ 2) := by
    field_simp
    ring
  rw [hval] at hf
  refine hf.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hT] with x hx
  have hx' : 0 < x := hx
  rw [eyringRate, log_mul (by positivity) (exp_pos _).ne', log_exp,
    show kB * x / h = kB / h * x by ring, log_mul (by positivity) hx'.ne']
  field_simp
  ring

/-- **Arrhenius activation energy of the Eyring rate:** `E_a = R T² d ln k/dT = Δ‡H + R T`. -/
theorem eyring_activation_energy (kB h R T dH dS : ℝ) (hkB : 0 < kB) (hh : 0 < h)
    (hR : R ≠ 0) (hT : 0 < T) :
    R * T ^ 2 * deriv (fun T => log (eyringRate kB h R T dH dS)) T = dH + R * T := by
  rw [(log_eyringRate_hasDerivAt kB h R T dH dS hkB hh hR hT).deriv]
  field_simp

/-- **No barrier:** `Δ‡H = Δ‡S = 0` gives the universal frequency `k_B T/h`. -/
theorem eyring_no_barrier (kB h R T : ℝ) : eyringRate kB h R T 0 0 = kB * T / h := by
  simp [eyringRate]

/-- **Very high temperature:** the enthalpy factor goes to 1,
`k / ((k_B T/h) e^{Δ‡S/R}) → 1` as `T → ∞`. -/
theorem tendsto_eyring_high_T (kB h R dH dS : ℝ) (hkB : 0 < kB) (hh : 0 < h) (hR : R ≠ 0) :
    Tendsto (fun T => eyringRate kB h R T dH dS / (kB * T / h * exp (dS / R))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun T : ℝ => -dH / R * T⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (-dH / R)
  have h1 := (continuous_exp.tendsto 0).comp h0
  rw [exp_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  simp only [Function.comp, eyringRate]
  have hsplit : -(dH - T * dS) / (R * T) = -dH / R * T⁻¹ + dS / R := by
    field_simp
    ring
  rw [hsplit, exp_add]
  field_simp

/-! ## Units -/

open Dim

/-- `k_B T/h` is a frequency. -/
theorem dim_kT_over_h : energy * Θ⁻¹ * Θ / (energy * T) = frequency := by dim_eq

end Stoodfast.Chemistry

end

#print axioms Stoodfast.Chemistry.eyringRate_eq_tst
#print axioms Stoodfast.Chemistry.log_eyringRate_hasDerivAt
#print axioms Stoodfast.Chemistry.eyring_activation_energy
#print axioms Stoodfast.Chemistry.eyring_no_barrier
#print axioms Stoodfast.Chemistry.tendsto_eyring_high_T
#print axioms Stoodfast.Chemistry.dim_kT_over_h
