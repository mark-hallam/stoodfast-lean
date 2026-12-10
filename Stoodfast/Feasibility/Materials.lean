/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Homogeneity

/-!
# Heat capacity of an Einstein solid (feasibility formalisation)

**What the formula says.** A crystal is modelled as `3N` independent quantum harmonic
oscillators that all share one angular frequency `ω`. For one mole (`N = N_A`) the heat
capacity at constant volume is

  `C_V = 3 R x² eˣ / (eˣ − 1)²`,  with `x = Θ_E / T` and `Θ_E = ħω / k`,

where `R = N_A k` is the molar gas constant.

## Main results

No `sorry`, no new axioms.

* `partitionFunction_eq`: the canonical partition function of one oscillator,
  `Z = Σₙ exp(−β Eₙ)`, sums (geometric series) to `e^{−βħω/2} / (1 − e^{−βħω})`.
* `meanEnergy_eq`: the mean energy, *defined* as `U = −∂ ln Z / ∂β`, equals
  `ħω (1/2 + 1/(e^{βħω} − 1))` (Planck's oscillator energy plus the zero-point energy).
  The derivative route was used (not the Boltzmann-weighted average).
* `hasDerivAt_molarEnergy`, `heatCapacity_eq`: the temperature derivative of the
  molar energy `3 N_A U(β = 1/(kT))` is `3 R x² eˣ/(eˣ − 1)²` with `R = N_A k`, `x = Θ_E/T`.
* `dulong_petit`: `C_V → 3R` as `T → ∞`.
* `dim_x`, `dim_hbarω_over_kT`, `dim_cv`, `cvQ_val`: `Θ_E/T` and `ħω/(kT)` are
  dimensionless, and the formula has the dimension of a molar heat capacity
  (J K⁻¹ mol⁻¹, `Dim.molarEntropy`).

## Assumptions

As definitions or hypotheses, never axioms: the energy levels
`Eₙ = (n + 1/2) ħω`; the canonical ensemble `Z = Σ exp(−βEₙ)` with `β = 1/(kT)`;
`U = −∂ ln Z/∂β`; the Einstein model (3N_A independent identical oscillators per mole);
`C_V = ∂U/∂T` at fixed volume (ω does not depend on T); positivity `ħω > 0`, `k > 0`, `T > 0`.

## Not proved

That a real crystal behaves like this model (it does not at low
temperature: the Debye T³ law replaces Einstein's exponential freeze-out); the
low-temperature asymptotic form in the spec; the numerical table value at `Θ_E/T = 1`;
any link between the canonical ensemble and thermodynamic `C_V` beyond taking the
definitions above.

## References

Sources for the definitions used:

* A. Einstein, "Die Plancksche Theorie der Strahlung und die Theorie der spezifischen
  Wärme", Ann. Phys. (Leipzig) 22, 180–190 (1907) — the model: 3N oscillators of one
  frequency with Planck's mean energy.
* C. Kittel, *Introduction to Solid State Physics*, 8th ed. (Wiley, 2005), ch. 5
  (Phonons II: thermal properties), Einstein model — to check exact section.
* F. Reif, *Fundamentals of Statistical and Thermal Physics* (McGraw-Hill, 1965),
  ch. 6–7 (canonical distribution, `Ē = −∂ ln Z/∂β`; harmonic oscillator and Einstein
  solid) — to check exact section numbers.
* P. L. Dulong and A. T. Petit, Ann. Chim. Phys. 10, 395 (1819) — the 3R limit.
-/

noncomputable section

namespace Stoodfast.Feasibility.Materials

open Real Filter Topology Set

/-! ## Definitions -/

/-- Energy levels of the quantum harmonic oscillator, `Eₙ = (n + 1/2) ħω`
(standard quantum mechanics; used by Einstein 1907 in Planck's form). -/
def oscLevel (hbar ω : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1 / 2) * (hbar * ω)

/-- Canonical partition function of one oscillator, `Z(β) = Σₙ exp(−β Eₙ)`
(Reif, canonical distribution). -/
def partitionFunction (hbar ω β : ℝ) : ℝ := ∑' n : ℕ, exp (-β * oscLevel hbar ω n)

/-- Mean energy of one oscillator in the canonical ensemble, `U = −∂ ln Z / ∂β`
(Reif, canonical distribution). -/
def meanEnergy (hbar ω β : ℝ) : ℝ := -deriv (fun b => log (partitionFunction hbar ω b)) β

/-- Molar internal energy of an Einstein solid: `3 N_A` independent oscillators of the
same frequency, at temperature `T`, i.e. `β = 1/(kT)` (Einstein 1907). -/
def molarEnergy (NA k hbar ω : ℝ) (T : ℝ) : ℝ := 3 * NA * meanEnergy hbar ω (1 / (k * T))

/-- Molar heat capacity at constant volume, `C_V = ∂U/∂T` (ω held fixed). -/
def heatCapacity (NA k hbar ω : ℝ) (T : ℝ) : ℝ := deriv (molarEnergy NA k hbar ω) T

/-- Einstein temperature `Θ_E = ħω / k`. -/
def einsteinTemp (k hbar ω : ℝ) : ℝ := hbar * ω / k

/-- The spec's closed form: `3 R x² eˣ/(eˣ − 1)²` with `x = Θ_E/T`. -/
def einsteinCv (R ΘE T : ℝ) : ℝ :=
  3 * R * (ΘE / T) ^ 2 * exp (ΘE / T) / (exp (ΘE / T) - 1) ^ 2

/-! ## (a) The partition function is a geometric series -/

/-- **(a)** For `β > 0` and `ħω > 0` the series `Σₙ exp(−β Eₙ)` converges, with sum
`e^{−βħω/2} / (1 − e^{−βħω})`. -/
theorem hasSum_partitionFunction {hbar ω β : ℝ} (hβ : 0 < β) (hε : 0 < hbar * ω) :
    HasSum (fun n : ℕ => exp (-β * oscLevel hbar ω n))
      (exp (-β * (hbar * ω) / 2) / (1 - exp (-β * (hbar * ω)))) := by
  have hr : exp (-β * (hbar * ω)) < 1 := by
    rw [exp_lt_one_iff]; nlinarith
  have hs := (hasSum_geometric_of_lt_one (exp_pos _).le hr).mul_left (exp (-β * (hbar * ω) / 2))
  rw [div_eq_mul_inv]
  convert hs using 1
  funext n
  rw [← exp_nat_mul, ← exp_add, oscLevel]
  congr 1; ring

/-- **(a)** `Z = e^{−βħω/2} / (1 − e^{−βħω})` for `β > 0`, `ħω > 0`. -/
theorem partitionFunction_eq {hbar ω β : ℝ} (hβ : 0 < β) (hε : 0 < hbar * ω) :
    partitionFunction hbar ω β = exp (-β * (hbar * ω) / 2) / (1 - exp (-β * (hbar * ω))) :=
  (hasSum_partitionFunction hβ hε).tsum_eq

/-! ## (b) Mean energy from `−∂ ln Z/∂β` -/

/-- **(b)** The mean energy `−∂ ln Z/∂β` is `ħω (1/2 + 1/(e^{βħω} − 1))`. -/
theorem meanEnergy_eq {hbar ω β : ℝ} (hβ : 0 < β) (hε : 0 < hbar * ω) :
    meanEnergy hbar ω β = hbar * ω * (1 / 2 + 1 / (exp (β * (hbar * ω)) - 1)) := by
  set ε := hbar * ω with hεdef
  -- closed form of `ln Z` near `β`
  let F : ℝ → ℝ := fun b => -b * ε / 2 - log (1 - exp (-b * ε))
  have hlt : ∀ b, 0 < b → exp (-b * ε) < 1 := fun b hb => by
    rw [exp_lt_one_iff]; nlinarith
  have heq : (fun b => log (partitionFunction hbar ω b)) =ᶠ[𝓝 β] F := by
    filter_upwards [Ioi_mem_nhds hβ] with b hb
    have h1 := hlt b hb
    rw [partitionFunction_eq hb hε, log_div (exp_pos _).ne' (by linarith), log_exp]
  have hne : 1 - exp (-β * ε) ≠ 0 := by linarith [hlt β hβ]
  have hexp : HasDerivAt (fun b => exp (-b * ε)) (exp (-β * ε) * (-1 * ε)) β :=
    ((hasDerivAt_neg β).mul_const ε).exp
  have hF : HasDerivAt F (-1 * ε / 2 - (0 - exp (-β * ε) * (-1 * ε)) / (1 - exp (-β * ε))) β :=
    (((hasDerivAt_neg β).mul_const ε).div_const 2).sub (((hasDerivAt_const β 1).sub hexp).log hne)
  rw [meanEnergy, heq.deriv_eq, hF.deriv]
  have hpos : 1 < exp (β * ε) := one_lt_exp_iff.2 (by positivity)
  have hne2 : exp (β * ε) - 1 ≠ 0 := by linarith
  simp only [neg_mul, exp_neg] at hne ⊢
  have hE : exp (β * ε) ≠ 0 := (exp_pos _).ne'
  field_simp
  ring

/-! ## (c) Heat capacity of one mole: `C_V = 3R x² eˣ/(eˣ−1)²` -/

/-- **(c)** The molar energy of the Einstein solid has temperature derivative
`3 (N_A k) x² eˣ/(eˣ − 1)²` with `x = Θ_E / T`, `Θ_E = ħω/k`. -/
theorem hasDerivAt_molarEnergy {NA k hbar ω T : ℝ} (hk : 0 < k) (hT : 0 < T)
    (hε : 0 < hbar * ω) :
    HasDerivAt (molarEnergy NA k hbar ω) (einsteinCv (NA * k) (einsteinTemp k hbar ω) T) T := by
  set ΘE := einsteinTemp k hbar ω with hΘdef
  have hΘ : 0 < ΘE := div_pos hε hk
  -- closed form of the molar energy for positive temperature
  let G : ℝ → ℝ := fun t => 3 * NA * (hbar * ω * (1 / 2 + 1 / (exp (ΘE / t) - 1)))
  have heq : molarEnergy NA k hbar ω =ᶠ[𝓝 T] G := by
    filter_upwards [Ioi_mem_nhds hT] with t ht
    have ht' : (0 : ℝ) < t := ht
    have hβ : 0 < 1 / (k * t) := by positivity
    have harg : 1 / (k * t) * (hbar * ω) = ΘE / t := by
      rw [hΘdef, einsteinTemp]; field_simp
    simp only [molarEnergy, G, meanEnergy_eq hβ hε, harg]
  have hx : HasDerivAt (fun t => ΘE / t) ((0 * T - ΘE * 1) / T ^ 2) T :=
    (hasDerivAt_const T ΘE).div (hasDerivAt_id' T) hT.ne'
  have hpos : 1 < exp (ΘE / T) := one_lt_exp_iff.2 (by positivity)
  have hne : exp (ΘE / T) - 1 ≠ 0 := by linarith
  have hG := ((((hasDerivAt_const T (1 : ℝ)).div (hx.exp.sub_const 1) hne).const_add
    (1 / 2 : ℝ)).const_mul (hbar * ω)).const_mul (3 * NA)
  apply hG.congr_of_eventuallyEq heq |>.congr_deriv
  simp only [einsteinCv]
  have hkΘ : hbar * ω = k * ΘE := by rw [hΘdef, einsteinTemp]; field_simp
  rw [hkΘ]
  generalize exp (ΘE / T) = E at hne ⊢
  field_simp
  ring

/-- **(c)** `C_V(T) = 3R x² eˣ/(eˣ − 1)²` with `R = N_A k`, `x = Θ_E/T`. -/
theorem heatCapacity_eq {NA k hbar ω T : ℝ} (hk : 0 < k) (hT : 0 < T) (hε : 0 < hbar * ω) :
    heatCapacity NA k hbar ω T = einsteinCv (NA * k) (einsteinTemp k hbar ω) T :=
  (hasDerivAt_molarEnergy hk hT hε).deriv

/-- With the exact SI constants, `N_A k` is the exact molar gas constant `R`. -/
theorem NA_mul_k_eq_R : ((SI.Exact.NA : ℝ) * (SI.Exact.k : ℝ)) = (SI.Exact.R : ℝ) := by
  simp [SI.Exact.R]

/-- **(c), SI form.** For one mole with the exact SI values of `N_A` and `k`,
`C_V = 3R x² eˣ/(eˣ − 1)²` with the exact `R`. -/
theorem heatCapacity_eq_SI {hbar ω T : ℝ} (hT : 0 < T) (hε : 0 < hbar * ω) :
    heatCapacity SI.Exact.NA SI.Exact.k hbar ω T =
      einsteinCv SI.Exact.R (einsteinTemp SI.Exact.k hbar ω) T := by
  rw [heatCapacity_eq (by norm_num [SI.Exact.k]) hT hε, NA_mul_k_eq_R]

/-! ## (d) Dulong–Petit limit -/

/-- `x² eˣ/(eˣ−1)² → 1` as `x → 0`, `x ≠ 0`. -/
theorem tendsto_einsteinKernel :
    Tendsto (fun x : ℝ => x ^ 2 * exp x / (exp x - 1) ^ 2) (𝓝[≠] 0) (𝓝 1) := by
  have hslope : Tendsto (fun t : ℝ => (exp t - 1) / t) (𝓝[≠] 0) (𝓝 1) := by
    have := (hasDerivAt_exp 0).tendsto_slope_zero
    simp only [zero_add, exp_zero, smul_eq_mul] at this
    refine this.congr (fun t => ?_)
    rw [div_eq_inv_mul]
  have hexp : Tendsto exp (𝓝[≠] 0) (𝓝 1) := by
    simpa using (continuous_exp.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := hexp.div (hslope.pow 2) (by norm_num)
  simp only [one_pow, div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x ≠ 0 := hx
  have hE : exp x - 1 ≠ 0 := by
    intro h0; apply hx'; have := exp_eq_one_iff x |>.1 (by linarith); exact this
  simp only [Pi.div_apply]
  field_simp

/-- **(d) Dulong–Petit.** For any `Θ_E > 0`, the Einstein heat capacity tends to `3R` as
`T → ∞`. -/
theorem dulong_petit (R : ℝ) {ΘE : ℝ} (hΘ : 0 < ΘE) :
    Tendsto (fun T => einsteinCv R ΘE T) atTop (𝓝 (3 * R)) := by
  have hx : Tendsto (fun T : ℝ => ΘE / T) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with T hT
    exact (div_pos hΘ hT).ne'
  have := (tendsto_einsteinKernel.comp hx).const_mul (3 * R)
  rw [mul_one] at this
  refine this.congr (fun T => ?_)
  simp only [Function.comp, einsteinCv]
  ring

/-- **(d)** Dulong–Petit for the derived heat capacity itself:
`heatCapacity → 3 N_A k` as `T → ∞`. -/
theorem heatCapacity_tendsto {NA k hbar ω : ℝ} (hk : 0 < k) (hε : 0 < hbar * ω) :
    Tendsto (heatCapacity NA k hbar ω) atTop (𝓝 (3 * (NA * k))) := by
  refine (dulong_petit (NA * k) (div_pos hε hk : 0 < einsteinTemp k hbar ω)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  exact (heatCapacity_eq hk hT hε).symm

/-! ## (e) Units -/

open Dim in
/-- `Θ_E / T` is dimensionless (temperature over temperature). -/
theorem dim_x : Θ / Θ = (1 : Dim) := div_self_eq_one Θ

open Dim in
/-- `ħω/(kT)` is dimensionless: (J s)(s⁻¹) / ((J K⁻¹) K). (`ħ` has the dimension of `h`.) -/
theorem dim_hbarω_over_kT : (SI.dim_h * frequency) / (SI.dim_k * Θ) = (1 : Dim) :=
  div_kT_eq_one_iff.2 (by dim_eq)

open Dim in
/-- `R x² eˣ/(eˣ − 1)²` with `x` dimensionless has the dimension of `R`:
J K⁻¹ mol⁻¹ (molar heat capacity). -/
theorem dim_cv : molarEntropy * ((1 : Dim) * 1) * 1 / ((1 : Dim) * 1) = molarEntropy := by
  dim_eq

/-- The Einstein formula written with dimension-carrying quantities. It only type-checks
because `Θ_E/T` is dimensionless (`dim_x`) and the result is a molar heat capacity
(`dim_cv`). -/
def cvQ (R : Quantity Dim.molarEntropy) (ΘE T : Quantity Dim.Θ) : Quantity Dim.molarEntropy :=
  let x : Quantity 1 := Quantity.cast dim_x (ΘE / T)
  let one : Quantity 1 := ⟨1⟩
  (3 : ℝ) • Quantity.cast dim_cv ((R * (x * x)) * Quantity.exp x /
    ((Quantity.exp x - one) * (Quantity.exp x - one)))

/-- The dimension-carrying form has the same value as the real-number formula. -/
theorem cvQ_val (R : Quantity Dim.molarEntropy) (ΘE T : Quantity Dim.Θ) :
    (cvQ R ΘE T).val = einsteinCv R.val ΘE.val T.val := by
  simp only [cvQ, einsteinCv, Quantity.val_cast, Quantity.val_div, Quantity.val_mul,
    Quantity.exp, Quantity.val_sub, Quantity.val_smul]
  ring

end Stoodfast.Feasibility.Materials

end

#print axioms Stoodfast.Feasibility.Materials.partitionFunction_eq
#print axioms Stoodfast.Feasibility.Materials.meanEnergy_eq
#print axioms Stoodfast.Feasibility.Materials.heatCapacity_eq
#print axioms Stoodfast.Feasibility.Materials.heatCapacity_eq_SI
#print axioms Stoodfast.Feasibility.Materials.dulong_petit
#print axioms Stoodfast.Feasibility.Materials.heatCapacity_tendsto
#print axioms Stoodfast.Feasibility.Materials.cvQ_val
