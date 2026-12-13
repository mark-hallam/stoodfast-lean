/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.StatMech.FermiDiracLimits
import Stoodfast.Physics.StatMech.Oscillator
import Stoodfast.Physics.StatMech.Paramagnet

/-!
# Fields · materials · carrier statistics, magnetisation and two-carrier transport

Six formulas tied to the statistical-mechanics layer (`Stoodfast.Physics.StatMech`).

* Chemical potential of a two-dimensional electron gas
  `μ = k_B T log(exp(πħ²n/(m k_B T)) − 1)` (spec
  `two-dimensional-fermi-gas-chemical-potential`), derived from the closed form
  `F₀(η) = log(1 + e^η)` of the order-zero Fermi–Dirac integral.
* Electron density of a parabolic band
  `n = 2(2π m k_B T/h²)^(3/2) (2/√π) F_{1/2}(E_F/(k_B T))` (spec
  `semiconductor-fermi-dirac-carrier-density`), with both of its limits from the general
  Fermi–Dirac limits.
* Two-carrier Hall coefficient at any field (spec `two-carrier-hall-coefficient`).
* Vina band-gap shift `E_B − a_B(1 + 2/(exp(Θ/T) − 1))` (spec `vina-band-gap-temperature`).
* Langevin magnetisation `n μ (coth x − 1/x)`, `x = μB/(k_B T)` (spec
  `langevin-paramagnetic-magnetization`).
* Magnetisation of the Ising chain (spec `ising-chain-magnetization`).

## Main results

No `sorry`, no new axioms.
* `mu2D_of_density`: if `n = (m/(πħ²)) k_B T F₀(μ/(k_B T))` then `μ` is the spec's formula;
  `mu2D_tendsto_fermi`: `μ → πħ²n/m` as `T → 0⁺`.
* `carrierDensity_nondegenerate`: `n/(N_c e^{E_F/(k_B T)}) → 1` as `E_F → −∞`;
  `carrierDensity_degenerate`: `n/((8π/3)(2 m E_F)^(3/2)/h³) → 1` as `T → 0⁺` at fixed
  `E_F > 0`.
* `hall_zero_field`, `hall_tendsto_atTop`: the low-field value and the high-field
  saturation `1/(e(p − n))`.
* `vina_low_temperature`: `E → E_B − a_B` as `T → 0⁺`; `vina_high_temperature`: the shift
  `E_B − E` divided by `2 a_B T/Θ` tends to 1 as `T → ∞`.
* `langevin_saturation`: `M → n μ` as `B → ∞`.
* `isingChain_zero_coupling`: at `J = 0` the magnetisation is `tanh(h/(k_B T))`;
  `isingChain_weak_field`: `M/h → exp(2J/(k_B T))/(k_B T)` as `h → 0`.

## Assumptions

Two-dimensional gas: one parabolic band with constant density of states `m/(πħ²)` per area
(spin included), so that `n = (m/(πħ²)) k_B T F₀(η)`; this is the hypothesis of
`mu2D_of_density`. The parabolic-band density, the two-carrier Hall coefficient, the Vina
law, the Langevin function and the Ising-chain magnetisation are taken as definitions.

## Not proved

The non-degenerate limit of the two-dimensional chemical potential; the first correction
beyond leading order at high temperature in the Vina law (the spec's `E_B − 2 a_B T/Θ` is
proved only as the leading term of the shift); the Curie (low-field) limit of the Langevin
function; the transfer-matrix solution of the Ising chain; the drift-diffusion derivation of
the two-carrier Hall coefficient.
-/

noncomputable section

namespace Stoodfast.Fields.Materials.CarrierStatistics

open Real Filter Topology Set Stoodfast.Physics.FermiDirac

/-! ## Two-dimensional electron gas -/

/-- Chemical potential of a two-dimensional electron gas,
`k_B T log(exp(πħ²n/(m k_B T)) − 1)`; `m` is the effective mass. -/
def mu2D (kB hbar m n T : ℝ) : ℝ := kB * T * log (exp (π * hbar ^ 2 * n / (m * kB * T)) - 1)

/-- **The chemical potential from the density.** With the constant two-dimensional density
of states `m/(πħ²)`, the density is `n = (m/(πħ²)) k_B T F₀(μ/(k_B T))`; then `μ` is given
by the spec's formula. Uses `F₀(η) = log(1 + e^η)`. -/
theorem mu2D_of_density {kB hbar m n T μ : ℝ} (hkB : 0 < kB) (hT : 0 < T) (hm : 0 < m)
    (hh : 0 < hbar)
    (hdens : n = m / (π * hbar ^ 2) * (kB * T) * fermi 0 (μ / (kB * T))) :
    μ = mu2D kB hbar m n T := by
  rw [fermi_zero] at hdens
  have hx : π * hbar ^ 2 * n / (m * kB * T) = log (1 + exp (μ / (kB * T))) := by
    rw [hdens]
    have := pi_pos
    field_simp
  rw [mu2D, hx, exp_log (by positivity), add_sub_cancel_left, log_exp]
  field_simp

/-- `θ log(exp(E/θ) − 1) → E` as `θ → 0⁺`, for `E > 0`. -/
lemma mul_log_exp_sub_one_tendsto {E : ℝ} (hE : 0 < E) :
    Tendsto (fun θ : ℝ => θ * log (exp (E / θ) - 1)) (𝓝[>] 0) (𝓝 E) := by
  have h1 : Tendsto (fun θ : ℝ => E * θ⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop hE
  have h2 : Tendsto (fun θ : ℝ => exp (-(E * θ⁻¹))) (𝓝[>] 0) (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp h1
  have h3 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h2).log (by norm_num)
  have h4 : Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h5 := (h4.mul h3).const_add E
  simp only [sub_zero, log_one, mul_zero, add_zero] at h5
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ' : (0 : ℝ) < θ := hθ
  have hpos : 0 < 1 - exp (-(E * θ⁻¹)) := by
    have hx : 0 < E * θ⁻¹ := by positivity
    have hlt := Real.exp_lt_exp.2 (show -(E * θ⁻¹) < 0 by linarith)
    rw [exp_zero] at hlt
    linarith
  have hsplit : exp (E / θ) - 1 = exp (E / θ) * (1 - exp (-(E * θ⁻¹))) := by
    rw [mul_sub, mul_one, ← exp_add, div_eq_mul_inv, add_neg_cancel, exp_zero]
  have hθE : θ * (E / θ) = E := by field_simp
  rw [hsplit, log_mul (exp_pos _).ne' hpos.ne', log_exp, mul_add, hθE]

/-- Degenerate limit (spec `limits[0]`): `μ → πħ²n/m`, the Fermi energy, as `T → 0⁺`. -/
theorem mu2D_tendsto_fermi {kB hbar m n : ℝ} (hkB : 0 < kB) (hm : 0 < m) (hh : 0 < hbar)
    (hn : 0 < n) :
    Tendsto (fun T => mu2D kB hbar m n T) (𝓝[>] 0) (𝓝 (π * hbar ^ 2 * n / m)) := by
  have hE : 0 < π * hbar ^ 2 * n / m := by positivity
  have hθ : Tendsto (fun T : ℝ => kB * T) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun T : ℝ => kB * T) (𝓝 0) (𝓝 (kB * 0)) :=
        tendsto_id.const_mul kB
      rw [mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with T hT
      exact mul_pos hkB hT
  refine ((mul_log_exp_sub_one_tendsto hE).comp hθ).congr (fun T => ?_)
  simp only [Function.comp_apply, mu2D]
  rw [show π * hbar ^ 2 * n / m / (kB * T) = π * hbar ^ 2 * n / (m * kB * T) by ring]

/-! ## Parabolic-band carrier density -/

/-- Effective density of states of a parabolic band, `N_c = 2(2π m k_B T/h²)^(3/2)`. -/
def effDensity (m kB h T : ℝ) : ℝ := 2 * (2 * π * m * kB * T / h ^ 2) ^ (3 / 2 : ℝ)

/-- Electron density `N_c (2/√π) F_{1/2}(E_F/(k_B T))`; `EF` is the Fermi level measured from
the band edge. -/
def carrierDensity (m kB h T EF : ℝ) : ℝ :=
  effDensity m kB h T * (2 / √π) * fermi (1 / 2) (EF / (kB * T))

/-- `N_c > 0` for positive mass, temperature and constants. -/
lemma effDensity_pos {m kB h T : ℝ} (hm : 0 < m) (hkB : 0 < kB) (hh : 0 < h) (hT : 0 < T) :
    0 < effDensity m kB h T := by
  unfold effDensity
  positivity

/-- Non-degenerate limit (spec `limits[0]`): `n/(N_c exp(E_F/(k_B T))) → 1` as the Fermi
level goes deep into the gap, `E_F → −∞`. -/
theorem carrierDensity_nondegenerate {m kB h T : ℝ} (hm : 0 < m) (hkB : 0 < kB) (hh : 0 < h)
    (hT : 0 < T) :
    Tendsto (fun EF => carrierDensity m kB h T EF /
      (effDensity m kB h T * exp (EF / (kB * T)))) atBot (𝓝 1) := by
  have hη : Tendsto (fun EF : ℝ => EF / (kB * T)) atBot atBot :=
    tendsto_id.atBot_div_const (mul_pos hkB hT)
  have h := ((fermi_div_exp_tendsto_atBot (1 / 2) (by norm_num)).comp hη).const_mul (2 / √π)
  have hπ : (0 : ℝ) < √π := sqrt_pos.2 pi_pos
  have e : 2 / √π * Real.Gamma (1 / 2 + 1) = 1 := by
    rw [gamma_half_add_one]
    field_simp
  rw [e] at h
  refine h.congr (fun EF => ?_)
  have hN := (effDensity_pos hm hkB hh hT).ne'
  simp only [Function.comp_apply, carrierDensity]
  field_simp

/-- The degenerate density in two forms: `N_c (2/√π) η^(3/2)` with `η = E_F/(k_B T)` is
`3/2` times `(8π/3)(2 m E_F)^(3/2)/h³`. -/
lemma degenerate_identity {m kB h T EF : ℝ} (hm : 0 < m) (hkB : 0 < kB) (hh : 0 < h)
    (hT : 0 < T) (hEF : 0 < EF) :
    effDensity m kB h T * (2 / √π) * (EF / (kB * T)) ^ (3 / 2 : ℝ) =
      3 / 2 * (8 * π / 3 * (2 * m * EF) ^ (3 / 2 : ℝ) / h ^ 3) := by
  have hπ : π ^ (3 / 2 : ℝ) = π * √π := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add pi_pos, rpow_one, sqrt_eq_rpow]
  have hh3 : (h ^ 2) ^ (3 / 2 : ℝ) = h ^ 3 := by
    rw [← rpow_natCast h 2, ← rpow_mul hh.le, ← rpow_natCast h 3]
    congr 1
    norm_num
  have hab : 2 * π * m * kB * T / h ^ 2 * (EF / (kB * T)) = π * (2 * m * EF) / h ^ 2 := by
    field_simp
  have hπs : (0 : ℝ) < √π := sqrt_pos.2 pi_pos
  have hpi := pi_pos
  calc effDensity m kB h T * (2 / √π) * (EF / (kB * T)) ^ (3 / 2 : ℝ)
      = 4 / √π * ((2 * π * m * kB * T / h ^ 2) ^ (3 / 2 : ℝ) *
          (EF / (kB * T)) ^ (3 / 2 : ℝ)) := by
        unfold effDensity
        ring
    _ = 4 / √π * (π * (2 * m * EF) / h ^ 2) ^ (3 / 2 : ℝ) := by
        rw [← mul_rpow (by positivity) (by positivity), hab]
    _ = 4 / √π * (π * √π * (2 * m * EF) ^ (3 / 2 : ℝ) / h ^ 3) := by
        rw [div_rpow (by positivity) (by positivity), mul_rpow pi_pos.le (by positivity),
          hπ, hh3]
    _ = 3 / 2 * (8 * π / 3 * (2 * m * EF) ^ (3 / 2 : ℝ) / h ^ 3) := by
        field_simp
        ring

/-- Fully degenerate limit (spec `limits[1]`): at fixed `E_F > 0`,
`n/((8π/3)(2 m E_F)^(3/2)/h³) → 1` as `T → 0⁺` (the free-electron Fermi sphere). -/
theorem carrierDensity_degenerate {m kB h EF : ℝ} (hm : 0 < m) (hkB : 0 < kB) (hh : 0 < h)
    (hEF : 0 < EF) :
    Tendsto (fun T => carrierDensity m kB h T EF /
      (8 * π / 3 * (2 * m * EF) ^ (3 / 2 : ℝ) / h ^ 3)) (𝓝[>] 0) (𝓝 1) := by
  have hη : Tendsto (fun T : ℝ => EF / (kB * T)) (𝓝[>] 0) atTop := by
    refine (tendsto_inv_nhdsGT_zero.const_mul_atTop (div_pos hEF hkB)).congr (fun T => ?_)
    ring
  have hl := ((fermi_div_rpow_tendsto_atTop (1 / 2) (by norm_num)).comp hη).const_mul (3 / 2)
  have e : (3 / 2 : ℝ) * (1 / (1 / 2 + 1)) = 1 := by norm_num
  rw [e] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT' : (0 : ℝ) < T := hT
  have hid := degenerate_identity hm hkB hh hT' hEF
  have hdeg : 8 * π / 3 * (2 * m * EF) ^ (3 / 2 : ℝ) / h ^ 3 =
      2 / 3 * (effDensity m kB h T * (2 / √π) * (EF / (kB * T)) ^ (3 / 2 : ℝ)) := by
    rw [hid]
    ring
  have hN := (effDensity_pos hm hkB hh hT').ne'
  have hπ : (0 : ℝ) < √π := sqrt_pos.2 pi_pos
  have hηp : (EF / (kB * T)) ^ (3 / 2 : ℝ) ≠ 0 := (rpow_pos_of_pos (by positivity) _).ne'
  simp only [Function.comp_apply, carrierDensity]
  rw [hdeg, show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num]
  field_simp

/-! ## Two-carrier Hall coefficient -/

/-- Two-carrier Hall coefficient at magnetic field `B`: electrons (density `n`, mobility
`μe`) and holes (density `p`, mobility `μh`). -/
def hallTwoCarrier (e n p μe μh B : ℝ) : ℝ :=
  ((p * μh ^ 2 - n * μe ^ 2) + (p - n) * μe ^ 2 * μh ^ 2 * B ^ 2) /
    (e * ((n * μe + p * μh) ^ 2 + (p - n) ^ 2 * μe ^ 2 * μh ^ 2 * B ^ 2))

/-- Low field (spec `limits[0]`): at `B = 0`,
`R_H = (p μ_h² − n μ_e²)/(e (n μ_e + p μ_h)²)`. -/
theorem hall_zero_field (e n p μe μh : ℝ) :
    hallTwoCarrier e n p μe μh 0 = (p * μh ^ 2 - n * μe ^ 2) / (e * (n * μe + p * μh) ^ 2) := by
  simp [hallTwoCarrier]

/-- High field (spec `limits[1]`): `R_H → 1/(e(p − n))` as `B → ∞`; the Hall coefficient
saturates at the net carrier density. -/
theorem hall_tendsto_atTop {e n p μe μh : ℝ} (he : e ≠ 0) (hpn : p ≠ n) (hμe : μe ≠ 0)
    (hμh : μh ≠ 0) :
    Tendsto (hallTwoCarrier e n p μe μh) atTop (𝓝 (1 / (e * (p - n)))) := by
  have hD : p - n ≠ 0 := sub_ne_zero.mpr hpn
  have h0 : ∀ c : ℝ, Tendsto (fun B : ℝ => c / B ^ 2) atTop (𝓝 0) :=
    fun c => tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have hden : e * (0 + (p - n) ^ 2 * μe ^ 2 * μh ^ 2) ≠ 0 := by
    rw [zero_add]
    exact mul_ne_zero he (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hD) (pow_ne_zero 2 hμe))
      (pow_ne_zero 2 hμh))
  have h := ((h0 (p * μh ^ 2 - n * μe ^ 2)).add_const ((p - n) * μe ^ 2 * μh ^ 2)).div
    (((h0 ((n * μe + p * μh) ^ 2)).add_const ((p - n) ^ 2 * μe ^ 2 * μh ^ 2)).const_mul e) hden
  have e1 : (0 + (p - n) * μe ^ 2 * μh ^ 2) / (e * (0 + (p - n) ^ 2 * μe ^ 2 * μh ^ 2)) =
      1 / (e * (p - n)) := by
    field_simp
    ring
  rw [e1] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with B hB
  simp only [Pi.div_apply, hallTwoCarrier]
  field_simp

/-! ## Vina band-gap law -/

/-- Vina band gap `E_B − a_B (1 + 2/(exp(Θ/T) − 1))`. -/
def vina (EB aB Θ T : ℝ) : ℝ := EB - aB * (1 + 2 / (exp (Θ / T) - 1))

/-- Low temperature (spec `limits[0]`): `E → E_B − a_B` as `T → 0⁺`. -/
theorem vina_low_temperature {Θ : ℝ} (hΘ : 0 < Θ) (EB aB : ℝ) :
    Tendsto (fun T => vina EB aB Θ T) (𝓝[>] 0) (𝓝 (EB - aB)) := by
  have h1 : Tendsto (fun T : ℝ => Θ / T) (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.const_mul_atTop hΘ).congr (fun T => (div_eq_mul_inv Θ T).symm)
  have h2 : Tendsto (fun T : ℝ => exp (Θ / T) - 1) (𝓝[>] 0) atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right _ (-1 : ℝ) (tendsto_exp_atTop.comp h1)
  have h3 : Tendsto (fun T : ℝ => 2 / (exp (Θ / T) - 1)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop h2
  have h4 := ((h3.const_add 1).const_mul aB).const_sub EB
  simp only [add_zero, mul_one] at h4
  exact h4

/-- High temperature (spec `limits[1]`, leading order): the shift `E_B − E` divided by
`2 a_B T/Θ` tends to 1 as `T → ∞`. -/
theorem vina_high_temperature {Θ aB : ℝ} (hΘ : 0 < Θ) (haB : aB ≠ 0) (EB : ℝ) :
    Tendsto (fun T => (EB - vina EB aB Θ T) / (2 * aB * T / Θ)) atTop (𝓝 1) := by
  have hx0 : Tendsto (fun T : ℝ => Θ / T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hx : Tendsto (fun T : ℝ => Θ / T) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx0, by
      filter_upwards [eventually_gt_atTop 0] with T hT
      exact (div_pos hΘ hT).ne'⟩
  have h := (hx0.div_const 2).add
    (Stoodfast.Physics.StatMech.Oscillator.mul_planckOcc_tendsto_zero.comp hx)
  simp only [zero_div, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hpos := (Stoodfast.Physics.StatMech.Oscillator.exp_sub_one_pos (div_pos hΘ hT)).ne'
  simp only [Function.comp_apply, vina, Stoodfast.Physics.StatMech.Oscillator.planckOcc]
  field_simp
  ring

/-! ## Langevin paramagnet -/

/-- Langevin magnetisation `n μ (1/tanh x − 1/x)` with `x = μB/(k_B T)`. -/
def langevin (n μ kB T B : ℝ) : ℝ := n * μ * (1 / tanh (μ * B / (kB * T)) - kB * T / (μ * B))

/-- High field (spec `limits[1]`): `M → n μ` as `B → ∞` (saturation). -/
theorem langevin_saturation {μ kB T : ℝ} (hc : 0 < μ / (kB * T)) (n : ℝ) :
    Tendsto (fun B => langevin n μ kB T B) atTop (𝓝 (n * μ)) := by
  have hu : Tendsto (fun B : ℝ => μ * B / (kB * T)) atTop atTop := by
    refine (tendsto_id.const_mul_atTop hc).congr (fun B => ?_)
    simp only [id]
    ring
  have h1 := Stoodfast.Physics.StatMech.Paramagnet.coth_tendsto_atTop.comp hu
  have h2 : Tendsto (fun B : ℝ => kB * T / (μ * B)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hu).congr (fun B => by simp)
  have h := (h1.sub h2).const_mul (n * μ)
  simp only [sub_zero, mul_one] at h
  refine h.congr (fun B => ?_)
  simp only [Function.comp_apply, langevin]
  rw [tanh_eq_sinh_div_cosh, one_div_div]

/-! ## Ising chain -/

/-- Magnetisation per spin of the Ising chain in a field,
`sinh(h/(k_B T))/√(sinh²(h/(k_B T)) + exp(−4J/(k_B T)))`. -/
def isingChain (hf J kB T : ℝ) : ℝ :=
  sinh (hf / (kB * T)) / √(sinh (hf / (kB * T)) ^ 2 + exp (-4 * J / (kB * T)))

/-- Vanishing coupling (spec `limits[1]`): at `J = 0` the chain is a free spin-1/2
paramagnet, `M = tanh(h/(k_B T))`. -/
theorem isingChain_zero_coupling (hf kB T : ℝ) :
    isingChain hf 0 kB T = tanh (hf / (kB * T)) := by
  simp only [isingChain, mul_zero, zero_div, exp_zero]
  rw [← cosh_sq, sqrt_sq (cosh_pos _).le, tanh_eq_sinh_div_cosh]

/-- Weak field (spec `limits[0]`): `M/h → exp(2J/(k_B T))/(k_B T)` as `h → 0`; this is the
zero-field susceptibility `β e^{2βJ}`. -/
theorem isingChain_weak_field (J kB T : ℝ) :
    Tendsto (fun hf => isingChain hf J kB T / hf) (𝓝[≠] 0)
      (𝓝 (exp (2 * J / (kB * T)) / (kB * T))) := by
  have hd : HasDerivAt (fun hf : ℝ => sinh (hf / (kB * T))) (1 / (kB * T)) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).div_const (kB * T)).sinh
  have hslope := hd.tendsto_slope_zero
  simp only [zero_add, zero_div, sinh_zero, sub_zero, smul_eq_mul] at hslope
  have hcont : Continuous (fun hf : ℝ =>
      √(sinh (hf / (kB * T)) ^ 2 + exp (-4 * J / (kB * T)))) := by fun_prop
  have hsqrt : Tendsto (fun hf : ℝ => √(sinh (hf / (kB * T)) ^ 2 + exp (-4 * J / (kB * T))))
      (𝓝[≠] 0) (𝓝 (√((0 : ℝ) ^ 2 + exp (-4 * J / (kB * T))))) := by
    have := hcont.tendsto 0
    simp only [zero_div, sinh_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hc : exp (-4 * J / (kB * T)) = exp (-(2 * J / (kB * T))) ^ 2 := by
    rw [sq, ← exp_add]
    congr 1
    ring
  have hlim : 1 / (kB * T) / √((0 : ℝ) ^ 2 + exp (-4 * J / (kB * T))) =
      exp (2 * J / (kB * T)) / (kB * T) := by
    rw [zero_pow two_ne_zero, zero_add, hc, sqrt_sq (exp_pos _).le, exp_neg]
    field_simp
  have hne : √((0 : ℝ) ^ 2 + exp (-4 * J / (kB * T))) ≠ 0 := by positivity
  have h := hslope.div hsqrt hne
  rw [hlim] at h
  refine h.congr (fun hf => ?_)
  simp only [Pi.div_apply, isingChain]
  ring

end Stoodfast.Fields.Materials.CarrierStatistics

#print axioms Stoodfast.Fields.Materials.CarrierStatistics.mu2D_of_density
#print axioms Stoodfast.Fields.Materials.CarrierStatistics.mu2D_tendsto_fermi
#print axioms Stoodfast.Fields.Materials.CarrierStatistics.carrierDensity_nondegenerate
#print axioms Stoodfast.Fields.Materials.CarrierStatistics.carrierDensity_degenerate
#print axioms Stoodfast.Fields.Materials.CarrierStatistics.hall_tendsto_atTop
#print axioms Stoodfast.Fields.Materials.CarrierStatistics.vina_low_temperature
#print axioms Stoodfast.Fields.Materials.CarrierStatistics.vina_high_temperature
#print axioms Stoodfast.Fields.Materials.CarrierStatistics.langevin_saturation
#print axioms Stoodfast.Fields.Materials.CarrierStatistics.isingChain_zero_coupling
#print axioms Stoodfast.Fields.Materials.CarrierStatistics.isingChain_weak_field
