/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Homogeneity

/-!
# The canonical ensemble

A system that can be in any one of countably many states `i`, with energies `E i`, held at
temperature `T` by a heat bath, is found in state `i` with the Boltzmann probability

  `p_i = exp(−β E_i) / Z`,  `Z(β) = Σ_i exp(−β E_i)`,  `β = 1/(kT)`.

`Z` is the *partition function*. Everything else in equilibrium statistical mechanics is
read off from it. This file is the root that the oscillator, the spin paramagnet and the
materials formulas built on them import.

## Main results

No `sorry`, no new axioms.

* `boltzmannProb_nonneg`, `tsum_boltzmannProb`: the Boltzmann weights are non-negative and,
  when the series for `Z` converges, sum to 1; `boltzmannProb_div`: the ratio of two
  probabilities is the Boltzmann factor `exp(−β (E_i − E_j))`.
* `hasDerivAt_partitionFunction`: `dZ/dβ = −Σ E_i exp(−β E_i)` (term-by-term
  differentiation, justified), for energies bounded below whose series converges at some
  smaller `β₀ < β`.
* `meanEnergy_eq_neg_deriv_log`: the mean energy, *defined* as the Boltzmann-weighted
  average `U = Σ E_i p_i`, equals `−d(ln Z)/dβ`, under the same hypotheses;
  `meanEnergy_eq_neg_deriv_log_fintype`: with no hypotheses at all for a finite system.
* `hasDerivAt_meanEnergy_fintype`: for a finite system `dU/dβ = −(⟨E²⟩ − ⟨E⟩²)`;
  `hasDerivAt_comp_beta`: the chain rule `d/dT U(1/(kT)) = −U′(β)/(kT²)`;
  `heatCapacity_eq_variance`: so the heat capacity `C = dU/dT` equals
  `(⟨E²⟩ − ⟨E⟩²)/(kT²)`, and `heatCapacity_nonneg`: it is never negative.
* `entropy_eq_gibbs`: with the Helmholtz free energy *defined* as `F = −kT ln Z` and the
  entropy *defined* as `S = (U − F)/T`, a finite system has the Gibbs entropy
  `S = −k Σ p_i ln p_i`; `hasDerivAt_helmholtz`: `dF/dT = −S` (so the two definitions agree
  with thermodynamics).

## Assumptions

As definitions, never axioms: the canonical distribution itself
(`p_i ∝ exp(−β E_i)`); `β = 1/(kT)`; `F = −kT ln Z`; `S = (U − F)/T`; that the energy levels
do not depend on temperature (fixed volume and fields).

## Not proved

That a system in contact with a heat bath is described by the
canonical distribution (this needs the microcanonical postulate for system plus bath, which
is outside this file); the fluctuation formula and the Gibbs entropy for systems with
infinitely many levels (the finite case is proved; the infinite case needs further
summability hypotheses).

## References

Sources (definitions used):
* F. Reif, *Fundamentals of Statistical and Thermal Physics* (McGraw-Hill, 1965), ch. 6
  (canonical distribution, partition function, `Ē = −∂ ln Z/∂β`, energy dispersion,
  `F = −kT ln Z`, `S = k(ln Z + βĒ)`) — section and equation numbers to check.
* C. Kittel and H. Kroemer, *Thermal Physics*, 2nd ed. (Freeman, 1980), ch. 3 (Boltzmann
  factor, partition function, Helmholtz free energy) — section numbers to check.
* J. W. Gibbs, *Elementary Principles in Statistical Mechanics* (1902) — the canonical
  distribution and the entropy `−k Σ p ln p`.
-/

noncomputable section

namespace Stoodfast.Physics.StatMech

open Real Filter Topology Set

variable {ι : Type*}

/-! ## Definitions -/

/-- Canonical partition function `Z(β) = Σ_i exp(−β E_i)` of a system with energy levels
`E : ι → ℝ` (each state counted once, so a degenerate level appears once per state).
Reif ch. 6; Kittel & Kroemer ch. 3. -/
def partitionFunction (E : ι → ℝ) (β : ℝ) : ℝ := ∑' i, exp (-β * E i)

/-- Boltzmann probability of state `i`: `p_i = exp(−β E_i)/Z` (Reif ch. 6, the canonical
distribution). -/
def boltzmannProb (E : ι → ℝ) (β : ℝ) (i : ι) : ℝ := exp (-β * E i) / partitionFunction E β

/-- Canonical average `⟨A⟩ = Σ_i A_i p_i` of an observable that takes the value `A i` in
state `i`. -/
def mean (A E : ι → ℝ) (β : ℝ) : ℝ := ∑' i, A i * boltzmannProb E β i

/-- Mean energy `U = ⟨E⟩ = Σ_i E_i p_i`. -/
def meanEnergy (E : ι → ℝ) (β : ℝ) : ℝ := mean E E β

/-- Energy variance `⟨E²⟩ − ⟨E⟩²`. -/
def energyVariance (E : ι → ℝ) (β : ℝ) : ℝ := mean (fun i => E i ^ 2) E β - meanEnergy E β ^ 2

/-- Heat capacity at fixed levels, `C = dU/dT` with `β = 1/(kT)`. -/
def heatCapacity (E : ι → ℝ) (k T : ℝ) : ℝ := deriv (fun t => meanEnergy E (1 / (k * t))) T

/-- Helmholtz free energy `F = −kT ln Z` (Reif ch. 6; Kittel & Kroemer ch. 3). -/
def helmholtz (E : ι → ℝ) (k T : ℝ) : ℝ := -(k * T) * log (partitionFunction E (1 / (k * T)))

/-- Entropy `S = (U − F)/T` (from `F = U − TS`). -/
def entropy (E : ι → ℝ) (k T : ℝ) : ℝ := (meanEnergy E (1 / (k * T)) - helmholtz E k T) / T

/-! ## Probabilities -/

/-- The partition function is non-negative (always). -/
theorem partitionFunction_nonneg (E : ι → ℝ) (β : ℝ) : 0 ≤ partitionFunction E β :=
  tsum_nonneg fun _ => (exp_pos _).le

/-- `Z > 0` when the system has at least one state and the series converges. -/
theorem partitionFunction_pos [Nonempty ι] {E : ι → ℝ} {β : ℝ}
    (hs : Summable fun i => exp (-β * E i)) : 0 < partitionFunction E β := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact hs.tsum_pos (fun _ => (exp_pos _).le) i (exp_pos _)

/-- For a finite system `Z` is a finite sum. -/
theorem partitionFunction_eq_sum [Fintype ι] (E : ι → ℝ) (β : ℝ) :
    partitionFunction E β = ∑ i, exp (-β * E i) := tsum_fintype _

-- The statement is kept stable: other files and docs depend on this signature.
set_option linter.unusedFintypeInType false in
/-- `Z > 0` for a finite system with at least one state. -/
theorem partitionFunction_pos_fintype [Fintype ι] [Nonempty ι] (E : ι → ℝ) (β : ℝ) :
    0 < partitionFunction E β := partitionFunction_pos (Summable.of_finite)

/-- Boltzmann probabilities are non-negative (always). -/
theorem boltzmannProb_nonneg (E : ι → ℝ) (β : ℝ) (i : ι) : 0 ≤ boltzmannProb E β i :=
  div_nonneg (exp_pos _).le (partitionFunction_nonneg E β)

/-- Each Boltzmann probability is positive when the system has at least one state and the
series for `Z` converges. -/
theorem boltzmannProb_pos [Nonempty ι] {E : ι → ℝ} {β : ℝ}
    (hs : Summable fun i => exp (-β * E i)) (i : ι) : 0 < boltzmannProb E β i :=
  div_pos (exp_pos _) (partitionFunction_pos hs)

/-- Boltzmann probabilities sum to 1 whenever the series for `Z` converges. -/
theorem tsum_boltzmannProb [Nonempty ι] {E : ι → ℝ} {β : ℝ}
    (hs : Summable fun i => exp (-β * E i)) : ∑' i, boltzmannProb E β i = 1 := by
  simp only [boltzmannProb]
  rw [tsum_div_const]
  exact div_self (partitionFunction_pos hs).ne'

/-- The Boltzmann probabilities are summable whenever the series for `Z` converges. -/
theorem summable_boltzmannProb {E : ι → ℝ} {β : ℝ}
    (hs : Summable fun i => exp (-β * E i)) : Summable (boltzmannProb E β) :=
  hs.div_const _

/-- Each probability is at most 1. -/
theorem boltzmannProb_le_one [Nonempty ι] {E : ι → ℝ} {β : ℝ}
    (hs : Summable fun i => exp (-β * E i)) (i : ι) : boltzmannProb E β i ≤ 1 := by
  rw [← tsum_boltzmannProb hs]
  exact (summable_boltzmannProb hs).le_tsum i fun j _ => boltzmannProb_nonneg E β j

/-- The **Boltzmann factor**: `p_i / p_j = exp(−β (E_i − E_j))`. -/
theorem boltzmannProb_div [Nonempty ι] {E : ι → ℝ} {β : ℝ}
    (hs : Summable fun i => exp (-β * E i)) (i j : ι) :
    boltzmannProb E β i / boltzmannProb E β j = exp (-β * (E i - E j)) := by
  have hZ := (partitionFunction_pos hs).ne'
  simp only [boltzmannProb]
  rw [div_div_div_cancel_right₀ hZ, ← exp_sub]
  congr 1; ring

/-- The mean energy as one quotient: `U = (Σ E_i exp(−β E_i)) / Z`. -/
theorem meanEnergy_eq_div (E : ι → ℝ) (β : ℝ) :
    meanEnergy E β = (∑' i, E i * exp (-β * E i)) / partitionFunction E β := by
  simp only [meanEnergy, mean, boltzmannProb, ← mul_div_assoc]
  rw [tsum_div_const]

/-- A canonical average as one quotient: `⟨A⟩ = (Σ A_i exp(−β E_i)) / Z`. -/
theorem mean_eq_div (A E : ι → ℝ) (β : ℝ) :
    mean A E β = (∑' i, A i * exp (-β * E i)) / partitionFunction E β := by
  simp only [mean, boltzmannProb, ← mul_div_assoc]
  rw [tsum_div_const]

/-! ## `U = −d(ln Z)/dβ` -/

/-- Comparison of Boltzmann weights at two inverse temperatures, for energies bounded
below by `−m`. -/
lemma exp_neg_mul_le {e m β₀ b B : ℝ} (he : -m ≤ e) (hm : 0 ≤ m) (h0 : β₀ ≤ b) (hB : b ≤ B) :
    exp (-b * e) ≤ exp ((B - β₀) * m) * exp (-β₀ * e) := by
  rw [← exp_add]
  apply exp_le_exp.2
  nlinarith [mul_nonneg (sub_nonneg.2 h0) (by linarith : 0 ≤ e + m),
    mul_nonneg (sub_nonneg.2 hB) hm]

/-- `|e| exp(−b e) ≤ C exp(−β₀ e)` uniformly for `b ∈ [β₀ + δ, B]`, energies `e ≥ −m`. -/
lemma abs_mul_exp_neg_mul_le {e m β₀ δ b B : ℝ} (he : -m ≤ e) (hm : 0 ≤ m) (hδ : 0 < δ)
    (h0 : β₀ + δ ≤ b) (hB : b ≤ B) :
    |e| * exp (-b * e) ≤ (1 / δ + m * exp ((B - β₀) * m)) * exp (-β₀ * e) := by
  have hpos : 0 < exp (-β₀ * e) := exp_pos _
  have hsplit : exp (-b * e) = exp (-(b - β₀) * e) * exp (-β₀ * e) := by
    rw [← exp_add]; congr 1; ring
  rw [hsplit, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hpos.le
  have hterm : 0 ≤ m * exp ((B - β₀) * m) := mul_nonneg hm (exp_pos _).le
  rcases le_total 0 e with h | h
  · rw [abs_of_nonneg h]
    have h1 : exp (-(b - β₀) * e) ≤ exp (-(δ * e)) := exp_le_exp.2 (by nlinarith)
    have h2 : δ * e * exp (-(δ * e)) ≤ 1 := by
      have := add_one_le_exp (δ * e)
      rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]; linarith
    have h3 : e * exp (-(δ * e)) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ]; nlinarith
    have h4 : e * exp (-(b - β₀) * e) ≤ e * exp (-(δ * e)) := mul_le_mul_of_nonneg_left h1 h
    linarith
  · rw [abs_of_nonpos h]
    have h1 : exp (-(b - β₀) * e) ≤ exp ((B - β₀) * m) := exp_le_exp.2 (by nlinarith)
    have h2 : -e * exp (-(b - β₀) * e) ≤ m * exp ((B - β₀) * m) :=
      mul_le_mul (by linarith) h1 (exp_pos _).le hm
    have : 0 < 1 / δ := by positivity
    linarith

/-- If the energies are bounded below and `Σ exp(−β₀ E_i)` converges, then so does
`Σ exp(−β E_i)` for every `β ≥ β₀`. -/
theorem summable_exp_of_le {E : ι → ℝ} {m β₀ β : ℝ} (hE : ∀ i, -m ≤ E i) (hβ : β₀ ≤ β)
    (hs : Summable fun i => exp (-β₀ * E i)) : Summable fun i => exp (-β * E i) := by
  refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (fun i => ?_)
    (hs.mul_left (exp ((β - β₀) * max m 0)))
  exact exp_neg_mul_le ((neg_le_neg (le_max_left m 0)).trans (hE i)) (le_max_right m 0) hβ le_rfl

/-- Under the same hypotheses with `β₀ < β`, the energy-weighted series converges. -/
theorem summable_energy_mul_exp {E : ι → ℝ} {m β₀ β : ℝ} (hE : ∀ i, -m ≤ E i) (hβ : β₀ < β)
    (hs : Summable fun i => exp (-β₀ * E i)) : Summable fun i => E i * exp (-β * E i) := by
  refine Summable.of_norm_bounded
    (hs.mul_left (1 / (β - β₀) + max m 0 * exp ((β - β₀) * max m 0))) (fun i => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact abs_mul_exp_neg_mul_le ((neg_le_neg (le_max_left m 0)).trans (hE i)) (le_max_right m 0)
    (sub_pos.2 hβ) (by linarith) le_rfl

/-- **Term-by-term differentiation of the partition function**:
`dZ/dβ = −Σ E_i exp(−β E_i)`, for energies bounded below (`E_i ≥ −m`) whose Boltzmann
series converges at some `β₀ < β`. -/
theorem hasDerivAt_partitionFunction {E : ι → ℝ} {m β₀ β : ℝ} (hE : ∀ i, -m ≤ E i)
    (hβ : β₀ < β) (hs : Summable fun i => exp (-β₀ * E i)) :
    HasDerivAt (partitionFunction E) (-∑' i, E i * exp (-β * E i)) β := by
  set m' := max m 0 with hm'
  have hE' : ∀ i, -m' ≤ E i := fun i => (neg_le_neg (le_max_left m 0)).trans (hE i)
  have hm0 : 0 ≤ m' := le_max_right m 0
  set δ := (β - β₀) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  set C := 1 / δ + m' * exp ((β + 1 - β₀) * m') with hC
  have key := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (F := ℝ)
    (g := fun i b => exp (-b * E i)) (g' := fun i b => exp (-b * E i) * (-1 * E i))
    (u := fun i => C * exp (-β₀ * E i)) (t := Ioo (β₀ + δ) (β + 1)) (y₀ := β) (y := β)
    (hs.mul_left C) isOpen_Ioo isPreconnected_Ioo
    (fun i b _ => ((hasDerivAt_neg b).mul_const (E i)).exp)
    (fun i b hb => by
      have := abs_mul_exp_neg_mul_le (hE' i) hm0 hδ hb.1.le hb.2.le
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _), neg_one_mul,
        abs_neg, mul_comm]
      exact this)
    ⟨by rw [hδdef]; linarith, by linarith⟩ (summable_exp_of_le hE hβ.le hs)
    ⟨by rw [hδdef]; linarith, by linarith⟩
  have hrw : (fun i => exp (-β * E i) * (-1 * E i)) = fun i => -(E i * exp (-β * E i)) := by
    funext i; ring
  rw [hrw, tsum_neg] at key
  exact key

/-- **Mean energy from the partition function**: the Boltzmann-weighted average energy
equals `−d(ln Z)/dβ` (Reif ch. 6), for a non-empty system with energies bounded below
whose Boltzmann series converges at some `β₀ < β`. -/
theorem meanEnergy_eq_neg_deriv_log [Nonempty ι] {E : ι → ℝ} {m β₀ β : ℝ}
    (hE : ∀ i, -m ≤ E i) (hβ : β₀ < β) (hs : Summable fun i => exp (-β₀ * E i)) :
    meanEnergy E β = -deriv (fun b => log (partitionFunction E b)) β := by
  have hZ := partitionFunction_pos (summable_exp_of_le hE hβ.le hs)
  have h := (hasDerivAt_partitionFunction hE hβ hs).log hZ.ne'
  rw [h.deriv, meanEnergy_eq_div]
  ring

/-- Every finite family of energies is bounded below. -/
lemma exists_lower_bound [Fintype ι] (E : ι → ℝ) : ∀ i, -(∑ j, |E j|) ≤ E i := fun i => by
  have h1 : |E i| ≤ ∑ j, |E j| :=
    Finset.single_le_sum (f := fun j => |E j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  linarith [neg_abs_le (E i)]

-- The statement is kept stable: other files and docs depend on this signature.
set_option linter.unusedFintypeInType false in
/-- **Mean energy from the partition function, finite system** (no hypotheses):
`U = −d(ln Z)/dβ`. -/
theorem meanEnergy_eq_neg_deriv_log_fintype [Fintype ι] [Nonempty ι] (E : ι → ℝ) (β : ℝ) :
    meanEnergy E β = -deriv (fun b => log (partitionFunction E b)) β :=
  meanEnergy_eq_neg_deriv_log (exists_lower_bound E) (sub_one_lt β) Summable.of_finite

/-! ## Heat capacity and energy fluctuations (finite systems) -/

-- The statement is kept stable: other files and docs depend on this signature.
set_option linter.unusedFintypeInType false in
/-- For a finite system, `dU/dβ = −(⟨E²⟩ − ⟨E⟩²)` (Reif ch. 6, energy dispersion). -/
theorem hasDerivAt_meanEnergy_fintype [Fintype ι] [Nonempty ι] (E : ι → ℝ) (β : ℝ) :
    HasDerivAt (meanEnergy E) (-energyVariance E β) β := by
  have hZ := (partitionFunction_pos_fintype E β).ne'
  have hfun : meanEnergy E = fun b => (∑ i, E i * exp (-b * E i)) / ∑ i, exp (-b * E i) := by
    funext b; rw [meanEnergy_eq_div, partitionFunction_eq_sum, tsum_fintype]
  have hnum : HasDerivAt (fun b => ∑ i, E i * exp (-b * E i))
      (∑ i, E i * (exp (-β * E i) * (-1 * E i))) β :=
    HasDerivAt.fun_sum fun i _ => (((hasDerivAt_neg β).mul_const (E i)).exp).const_mul (E i)
  have hden : HasDerivAt (fun b => ∑ i, exp (-b * E i))
      (∑ i, exp (-β * E i) * (-1 * E i)) β :=
    HasDerivAt.fun_sum fun i _ => ((hasDerivAt_neg β).mul_const (E i)).exp
  rw [partitionFunction_eq_sum] at hZ
  have h := hnum.div hden hZ
  rw [hfun]
  refine h.congr_deriv ?_
  simp only [energyVariance, mean_eq_div, meanEnergy_eq_div, partitionFunction_eq_sum,
    tsum_fintype]
  have e1 : ∑ i, E i * (exp (-β * E i) * (-1 * E i)) = -∑ i, E i ^ 2 * exp (-β * E i) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, exp (-β * E i) * (-1 * E i) = -∑ i, E i * exp (-β * E i) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2]
  generalize ∑ i, E i ^ 2 * exp (-β * E i) = A
  generalize ∑ i, E i * exp (-β * E i) = B
  generalize hZ' : ∑ i, exp (-β * E i) = Z at hZ
  field_simp
  ring

-- The statement is kept stable: other files and docs depend on this signature.
set_option linter.unusedFintypeInType false in
/-- The variance is a mean square deviation, so it is non-negative (finite system). -/
theorem energyVariance_nonneg [Fintype ι] [Nonempty ι] (E : ι → ℝ) (β : ℝ) :
    0 ≤ energyVariance E β := by
  have hs : Summable fun i => exp (-β * E i) := Summable.of_finite
  have hp := tsum_boltzmannProb hs
  rw [tsum_fintype] at hp
  have key : energyVariance E β = ∑ i, (E i - meanEnergy E β) ^ 2 * boltzmannProb E β i := by
    have hU : meanEnergy E β = ∑ i, E i * boltzmannProb E β i := by
      simp only [meanEnergy, mean, tsum_fintype]
    have h2 : mean (fun i => E i ^ 2) E β = ∑ i, E i ^ 2 * boltzmannProb E β i := by
      simp only [mean, tsum_fintype]
    have expand : ∀ i, (E i - meanEnergy E β) ^ 2 * boltzmannProb E β i =
        E i ^ 2 * boltzmannProb E β i - 2 * meanEnergy E β * (E i * boltzmannProb E β i)
          + meanEnergy E β ^ 2 * boltzmannProb E β i := fun i => by ring
    simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp,
      ← hU, ← h2, energyVariance]
    ring
  rw [key]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (boltzmannProb_nonneg E β i)

/-- **Chain rule for `β = 1/(kT)`**: if `U` has derivative `U'` in `β`, then
`d/dT U(1/(kT)) = −U'/(kT²)`. -/
theorem hasDerivAt_comp_beta {U : ℝ → ℝ} {U' k T : ℝ} (hk : k ≠ 0) (hT : T ≠ 0)
    (hU : HasDerivAt U U' (1 / (k * T))) :
    HasDerivAt (fun t => U (1 / (k * t))) (-U' / (k * T ^ 2)) T := by
  have hb : HasDerivAt (fun t : ℝ => 1 / (k * t)) (-(1 / (k * T ^ 2))) T := by
    have h := ((hasDerivAt_id' T).const_mul k).inv (mul_ne_zero hk hT)
    simp only [one_div]
    refine h.congr_deriv ?_
    field_simp
  have := hU.comp T hb
  refine this.congr_deriv ?_
  ring

-- The statement is kept stable: other files and docs depend on this signature.
set_option linter.unusedFintypeInType false in
/-- **Heat capacity = energy fluctuations** (finite system):
`C = dU/dT = (⟨E²⟩ − ⟨E⟩²)/(kT²)` at `β = 1/(kT)`. -/
theorem heatCapacity_eq_variance [Fintype ι] [Nonempty ι] (E : ι → ℝ) {k T : ℝ} (hk : k ≠ 0)
    (hT : T ≠ 0) : heatCapacity E k T = energyVariance E (1 / (k * T)) / (k * T ^ 2) := by
  have := hasDerivAt_comp_beta hk hT (hasDerivAt_meanEnergy_fintype E (1 / (k * T)))
  rw [heatCapacity, this.deriv, neg_neg]

-- The statement is kept stable: other files and docs depend on this signature.
set_option linter.unusedFintypeInType false in
/-- The heat capacity of a finite system is non-negative. -/
theorem heatCapacity_nonneg [Fintype ι] [Nonempty ι] (E : ι → ℝ) {k T : ℝ} (hk : 0 < k)
    (hT : T ≠ 0) : 0 ≤ heatCapacity E k T := by
  rw [heatCapacity_eq_variance E hk.ne' hT]
  exact div_nonneg (energyVariance_nonneg E _) (by positivity)

/-! ## Free energy and entropy -/

/-- `S = U/T + k ln Z` (unfolding the definitions; Reif ch. 6). -/
theorem entropy_eq (E : ι → ℝ) {k T : ℝ} (hT : T ≠ 0) :
    entropy E k T =
      meanEnergy E (1 / (k * T)) / T + k * log (partitionFunction E (1 / (k * T))) := by
  simp only [entropy, helmholtz]
  field_simp
  ring

/-- **Gibbs entropy** of a finite system: `S = (U − F)/T = −k Σ p_i ln p_i`. -/
theorem entropy_eq_gibbs [Fintype ι] [Nonempty ι] (E : ι → ℝ) {k T : ℝ} (hk : k ≠ 0)
    (hT : T ≠ 0) :
    entropy E k T =
      -k * ∑ i, boltzmannProb E (1 / (k * T)) i * log (boltzmannProb E (1 / (k * T)) i) := by
  set β := 1 / (k * T) with hβ
  have hs : Summable fun i => exp (-β * E i) := Summable.of_finite
  have hZ := partitionFunction_pos hs
  have hp := tsum_boltzmannProb hs
  rw [tsum_fintype] at hp
  have hU : meanEnergy E β = ∑ i, E i * boltzmannProb E β i := by
    simp only [meanEnergy, mean, tsum_fintype]
  have hlog : ∀ i, boltzmannProb E β i * log (boltzmannProb E β i) =
      -β * (E i * boltzmannProb E β i) - log (partitionFunction E β) * boltzmannProb E β i := by
    intro i
    rw [boltzmannProb, log_div (exp_pos _).ne' hZ.ne', log_exp]
    ring
  rw [entropy_eq E hT]
  simp only [hlog, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, ← hU]
  rw [hβ]
  field_simp
  ring

/-- **`S = −dF/dT`**: the Helmholtz free energy `F = −kT ln Z` has temperature derivative
`−S`, where `S = (U − F)/T` and `U` is the Boltzmann-weighted mean energy. Hypotheses as in
`hasDerivAt_partitionFunction`. -/
theorem hasDerivAt_helmholtz [Nonempty ι] {E : ι → ℝ} {m β₀ k T : ℝ} (hk : k ≠ 0) (hT : T ≠ 0)
    (hE : ∀ i, -m ≤ E i) (hβ : β₀ < 1 / (k * T)) (hs : Summable fun i => exp (-β₀ * E i)) :
    HasDerivAt (helmholtz E k) (-entropy E k T) T := by
  have hZ := partitionFunction_pos (summable_exp_of_le hE hβ.le hs)
  have hlogZ := hasDerivAt_comp_beta hk hT ((hasDerivAt_partitionFunction hE hβ hs).log hZ.ne')
  have h := (((hasDerivAt_id' T).const_mul k).neg).mul hlogZ
  refine h.congr_deriv ?_
  rw [entropy_eq E hT, meanEnergy_eq_div]
  simp only [Pi.neg_apply]
  field_simp
  ring

-- The statement is kept stable: other files and docs depend on this signature.
set_option linter.unusedFintypeInType false in
/-- `S = −dF/dT` for a finite system (no summability hypotheses). -/
theorem hasDerivAt_helmholtz_fintype [Fintype ι] [Nonempty ι] (E : ι → ℝ) {k T : ℝ}
    (hk : k ≠ 0) (hT : T ≠ 0) : HasDerivAt (helmholtz E k) (-entropy E k T) T :=
  hasDerivAt_helmholtz hk hT (exists_lower_bound E) (sub_one_lt _) Summable.of_finite

/-! ## Units -/

open Dim in
/-- `β E = E/(kT)` is dimensionless: J / ((J K⁻¹) K). -/
theorem dim_betaE : energy / (SI.dim_k * Θ) = (1 : Dim) := div_kT_eq_one_iff.2 rfl

open Dim in
/-- `F = −kT ln Z` is an energy: (J K⁻¹) K. -/
theorem dim_helmholtz : SI.dim_k * Θ = energy := by dim_eq

open Dim in
/-- `S = (U − F)/T` and `C = dU/dT` are entropies: J K⁻¹. -/
theorem dim_entropy : energy / Θ = Dim.entropy := by dim_eq

end Stoodfast.Physics.StatMech

end

#print axioms Stoodfast.Physics.StatMech.tsum_boltzmannProb
#print axioms Stoodfast.Physics.StatMech.hasDerivAt_partitionFunction
#print axioms Stoodfast.Physics.StatMech.meanEnergy_eq_neg_deriv_log
#print axioms Stoodfast.Physics.StatMech.meanEnergy_eq_neg_deriv_log_fintype
#print axioms Stoodfast.Physics.StatMech.heatCapacity_eq_variance
#print axioms Stoodfast.Physics.StatMech.entropy_eq_gibbs
#print axioms Stoodfast.Physics.StatMech.hasDerivAt_helmholtz
