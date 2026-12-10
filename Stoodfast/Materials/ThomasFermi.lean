/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.StatMech.FermiGas
import Stoodfast.Physics.StatMech.FermiDiracLimits

/-!
# Materials · Thomas–Fermi (and Debye–Hückel) screening length of an electron gas

A small electrostatic potential `φ` shifts the local chemical potential by `−eφ`; linearising
Poisson's equation gives screening with length

  `λ = sqrt(ε_r ε₀ / (e² ∂n/∂μ))`.

For a parabolic band (`FermiGas.lean`, free-electron prefactor, effective mass `m*`),
`n(μ) = N_c (2/√π) F_{1/2}(μ/(kT))` with `N_c = 2 (m* kT/(2πħ²))^{3/2}`, so
`∂n/∂μ = N_c F_{−1/2}(η)/(√π kT)` and

  `λ = sqrt(ε_r ε₀ kT / (e² (2 (m* kT/(2πħ²))^{3/2}/√π) F_{−1/2}(η)))`.

## Main results

No `sorry`, no new axioms.

* `hasDerivAt_carrierDensity`: `∂n/∂μ` at `μ = kTη`, from `fermi_hasDerivAt`
  (`F_{1/2}' = F_{−1/2}/2`) and the density integral of `FermiGas.lean`.
* `screeningLength_eq`: the `materials/thomas-fermi-screening-length` spec expression, derived.
* `nondegenerate_limit`: `λ ÷ λ_DH → 1` as `η → −∞`, with the spec's Debye–Hückel form
  `λ_DH = sqrt(ε_r ε₀ kT/(e² 2 (m* kT/(2πħ²))^{3/2} e^η))` (uses `F_{−1/2}/e^η → Γ(1/2) = √π`).
* `degenerate_limit`: `λ ÷ λ_TF → 1` as `η → +∞`, with the spec's Thomas–Fermi form
  `λ_TF = sqrt(ε_r ε₀ π² ħ³/(e² m* sqrt(2 m* kT η)))` (uses `F_{−1/2}/η^{1/2} → 2`).

## Assumptions

As definitions: linear screening `λ⁻² = (e²/(ε_r ε₀)) ∂n/∂μ` (Thomas–Fermi /
Debye–Hückel linearisation); the parabolic band with spin degeneracy 2 and one valley.

## Not proved

The linearised Poisson equation itself; that real semiconductors or metals
follow the model.

## References

L. H. Thomas, *Proc. Camb. Phil. Soc.* 23, 542 (1927); E. Fermi, *Rend. Accad.
Lincei* 6, 602 (1927); P. Debye and E. Hückel, *Phys. Z.* 24, 185 (1923); N. W. Ashcroft and
N. D. Mermin, *Solid State Physics* (1976), ch. 17 (Eq. (17.50), number to check).
-/

noncomputable section

namespace Stoodfast.Materials.ThomasFermi

open Real Filter Topology Set Stoodfast.Physics.FermiDirac Stoodfast.Physics.StatMech.FermiGas

/-- Carrier density as a function of the chemical potential `μ` (band edge at `0`). -/
def carrierDensity (m hbar k T μ : ℝ) : ℝ := density (dosPrefactor m hbar) k T (μ / (k * T))

/-- Linear screening length `λ = sqrt(ε_r ε₀/(e² ∂n/∂μ))` at `μ = kTη`. -/
def screeningLength (eps_r eps0 e m hbar k T η : ℝ) : ℝ :=
  sqrt (eps_r * eps0 / (e ^ 2 * deriv (carrierDensity m hbar k T) (k * T * η)))

/-- The spec's exact expression. -/
def specExact (eps_r eps0 e m hbar k T η : ℝ) : ℝ :=
  sqrt (eps_r * eps0 * k * T /
    (e ^ 2 * (2 * (m * k * T / (2 * π * hbar ^ 2)) ^ (3 / 2 : ℝ) / sqrt π) * fermi (-1 / 2) η))

/-- `∂n/∂μ` at `μ = kTη`: the carrier density has derivative
`N (kT)^{3/2} · (1/2) F_{−1/2}(η) · 1/(kT)` there, `N` the density-of-states prefactor. -/
theorem hasDerivAt_carrierDensity {m hbar k T : ℝ} (hk : 0 < k) (hT : 0 < T) (η : ℝ) :
    HasDerivAt (carrierDensity m hbar k T)
      (dosPrefactor m hbar * (k * T) ^ (3 / 2 : ℝ) * (1 / 2 * fermi (1 / 2 - 1) η * (1 / (k * T))))
      (k * T * η) := by
  have hkT : k * T ≠ 0 := by positivity
  have hfun : carrierDensity m hbar k T =
      fun μ => dosPrefactor m hbar * (k * T) ^ (3 / 2 : ℝ) * fermi (1 / 2) (μ / (k * T)) := by
    funext μ; rw [carrierDensity, density_eq _ _ hk hT]
  rw [hfun]
  have hin : HasDerivAt (fun μ => μ / (k * T)) (1 / (k * T)) (k * T * η) := by
    simpa using (hasDerivAt_id' (k * T * η)).div_const (k * T)
  have h := (fermi_hasDerivAt (1 / 2) η (by norm_num)).comp_of_eq (k * T * η) hin
    (by show η = k * T * η / (k * T); field_simp)
  exact h.const_mul _

/-- **Screening length, derived** (`materials/thomas-fermi-screening-length`, exact). -/
theorem screeningLength_eq {eps_r eps0 e m hbar k T : ℝ} (hm : 0 < m) (hh : 0 < hbar)
    (hk : 0 < k) (hT : 0 < T) (η : ℝ) :
    screeningLength eps_r eps0 e m hbar k T η = specExact eps_r eps0 e m hbar k T η := by
  rw [screeningLength, specExact, (hasDerivAt_carrierDensity hk hT η).deriv,
    dosPrefactor_mul hm hh hk hT]
  congr 1
  have hkT : k * T ≠ 0 := by positivity
  norm_num
  field_simp

/-- The spec's non-degenerate (Debye–Hückel) form. -/
def specDH (eps_r eps0 e m hbar k T η : ℝ) : ℝ :=
  sqrt (eps_r * eps0 * k * T /
    (e ^ 2 * 2 * (m * k * T / (2 * π * hbar ^ 2)) ^ (3 / 2 : ℝ) * exp η))

/-- The spec's degenerate (Thomas–Fermi) form. -/
def specTF (eps_r eps0 e m hbar k T η : ℝ) : ℝ :=
  sqrt (eps_r * eps0 * π ^ 2 * hbar ^ 3 / (e ^ 2 * m * sqrt (2 * m * k * T * η)))

/-- `√x / √y = √(x/y)` for `x ≥ 0`. -/
lemma sqrt_div_sqrt_eq {x y : ℝ} (hx : 0 ≤ x) : sqrt x / sqrt y = sqrt (x / y) :=
  (sqrt_div hx y).symm

/-- **Non-degenerate (Debye–Hückel) limit**: `λ ÷ λ_DH → 1` as `η → −∞`. -/
theorem nondegenerate_limit {eps_r eps0 e m hbar k T : ℝ} (hε : 0 < eps_r * eps0) (he : e ≠ 0)
    (hm : 0 < m) (hh : 0 < hbar) (hk : 0 < k) (hT : 0 < T) :
    Tendsto (fun η => specExact eps_r eps0 e m hbar k T η / specDH eps_r eps0 e m hbar k T η)
      atBot (𝓝 1) := by
  set a := m * k * T / (2 * π * hbar ^ 2) with ha
  have ha0 : 0 < a := by positivity
  have hsp : 0 < sqrt π := sqrt_pos.2 pi_pos
  have hF := fermi_div_exp_tendsto_atBot (-1 / 2) (by norm_num)
  rw [gamma_neg_half_add_one] at hF
  have hq := (tendsto_const_nhds (x := sqrt π)).div hF hsp.ne'
  rw [div_self hsp.ne'] at hq
  have h := (continuous_sqrt.tendsto 1).comp hq
  rw [sqrt_one] at h
  refine h.congr fun η => ?_
  have hFp : 0 < fermi (-1 / 2) η := fermi_pos _ _ (by norm_num)
  simp only [Function.comp, specExact, specDH]
  rw [sqrt_div_sqrt_eq (by positivity)]
  congr 1
  have hA : 0 < a ^ (3 / 2 : ℝ) := by positivity
  have hE := exp_pos η
  have hFp' : fermi (-(1 / 2)) η ≠ 0 := fermi_ne_zero _ _ (by norm_num)
  simp only [Pi.div_apply]
  have hε' := hε.ne'
  have hε1 := left_ne_zero_of_mul hε'
  have hε2 := right_ne_zero_of_mul hε'
  field_simp

/-- **Degenerate (Thomas–Fermi) limit**: `λ ÷ λ_TF → 1` as `η → +∞`. -/
theorem degenerate_limit {eps_r eps0 e m hbar k T : ℝ} (hε : 0 < eps_r * eps0) (he : e ≠ 0)
    (hm : 0 < m) (hh : 0 < hbar) (hk : 0 < k) (hT : 0 < T) :
    Tendsto (fun η => specExact eps_r eps0 e m hbar k T η / specTF eps_r eps0 e m hbar k T η)
      atTop (𝓝 1) := by
  have hF := fermi_div_rpow_tendsto_atTop (-1 / 2) (by norm_num)
  have hv : (1 : ℝ) / (-1 / 2 + 1) = 2 := by norm_num
  rw [hv] at hF
  have hq := (tendsto_const_nhds (x := (2 : ℝ))).div hF (by norm_num)
  rw [div_self (by norm_num : (2 : ℝ) ≠ 0)] at hq
  have h := (continuous_sqrt.tendsto 1).comp hq
  rw [sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with η hη
  have hFp : 0 < fermi (-1 / 2) η := fermi_pos _ _ (by norm_num)
  simp only [Function.comp, specExact, specTF]
  rw [sqrt_div_sqrt_eq (by positivity)]
  congr 1
  -- algebra: the ratio of the two arguments is `2 √η / F_{−1/2}(η)`
  set X := sqrt (m * k * T) with hX
  have hX0 : 0 < X := sqrt_pos.2 (by positivity)
  have hX2 : X ^ 2 = m * k * T := sq_sqrt (by positivity)
  have hs2 : 0 < sqrt 2 := sqrt_pos.2 (by norm_num)
  have hs22 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hsp : 0 < sqrt π := sqrt_pos.2 pi_pos
  have hsp2 : sqrt π ^ 2 = π := sq_sqrt pi_pos.le
  have hη2 : η ^ (-1 / 2 + 1 : ℝ) = sqrt η := by rw [sqrt_eq_rpow]; norm_num
  simp only [Pi.div_apply]
  rw [hη2]
  have hFp' : fermi (-(1 / 2)) η ≠ 0 := fermi_ne_zero _ _ (by norm_num)
  have hsη : 0 < sqrt η := sqrt_pos.2 hη
  have h1 : sqrt (2 * m * k * T * η) = sqrt 2 * X * sqrt η := by
    rw [hX, ← sqrt_mul (by norm_num), ← sqrt_mul (by positivity)]; ring_nf
  have ha : (m * k * T / (2 * π * hbar ^ 2)) ^ (3 / 2 : ℝ) =
      X ^ 2 / (2 * π * hbar ^ 2) * (X / (sqrt 2 * sqrt π * hbar)) := by
    rw [rpow_three_halves (by positivity), sqrt_div (by positivity), ← hX, hX2]
    congr 2
    rw [sqrt_mul (by positivity), sqrt_mul (by norm_num), sqrt_sq hh.le]
  rw [h1, ha]
  have hε' := hε.ne'
  have hε1 := left_ne_zero_of_mul hε'
  have hε2 := right_ne_zero_of_mul hε'
  field_simp
  simp only [hs22, hsp2, hX2]
  ring

open Dim in
/-- `ε₀ kT/(e² n)` is an area (so `λ` is a length): F m⁻¹ · J / (C² m⁻³) = m². -/
theorem dim_lambda_sq :
    (I ^ (2 : ℤ) * T ^ (4 : ℤ) * M⁻¹ * L ^ (-3 : ℤ)) * energy / (charge ^ (2 : ℤ) * L ^ (-3 : ℤ)) =
      L ^ (2 : ℤ) := by
  dim_eq

end Stoodfast.Materials.ThomasFermi

end

#print axioms Stoodfast.Materials.ThomasFermi.screeningLength_eq
#print axioms Stoodfast.Materials.ThomasFermi.nondegenerate_limit
#print axioms Stoodfast.Materials.ThomasFermi.degenerate_limit
