/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Fields.Chemistry.Asymptotics

/-!
# Fields · chemistry · design integrals in closed form and the ionic diffusion-limited rate

Two reactor and column design integrals that the library defines as integrals are evaluated
in closed form, and the Debye–Smoluchowski rate constant is factored into the neutral
Smoluchowski rate times the Coulomb factor, with its neutral limit.

## Main results

* `pfrSpaceTime_eq`: `(∫₀^X (1 + εx)/(1 − x) dx)/k = ((1 + ε) ln(1/(1 − X)) − εX)/k`;
  `pfrSpaceTime_const_density`: at `ε = 0` it is `ln(1/(1 − X))/k`.
* `transferUnits_eq`: `∫₁^r du/(1 + s(u − 1)) = ln(1 + s(r − 1))/s` with `s = 1 − 1/A`;
  `transferUnits_unit_factor`: at `A = 1` it is `r − 1`.
* `debyeSmoluchowski_eq`: `k_D = 4π N_A D a · w/(e^w − 1)` with `w` the Coulomb energy at
  contact over `k_B T`; `debyeSmoluchowski_neutral`: `k_D → 4π N_A D a` as `ε_r → ∞`.

## Assumptions

The design integrals themselves (isothermal, isobaric ideal plug flow with first-order
kinetics; linear equilibrium and operating lines) and the Debye–Smoluchowski expression are
taken as the definitions. `0 ≤ X < 1`; `r ≥ 1` with the integrand's denominator positive.

## Not proved

The derivation of the design integrals from balances; the Debye–Smoluchowski expression from
the Smoluchowski equation with a Coulomb potential; its strong-attraction and
strong-repulsion limits.
-/

noncomputable section

namespace Stoodfast.Fields.Chemistry.Reactors

open Real Filter Topology intervalIntegral Stoodfast.Fields.Chemistry.Asymptotics

/-! ## Plug-flow reactor with volume change -/

/-- Space time of a first-order plug-flow reactor with expansion factor `ε` (the spec's
exact form), `τ = (∫₀^X (1 + εx)/(1 − x) dx)/k`. -/
def pfrSpaceTime (X eps k : ℝ) : ℝ := (∫ x in (0 : ℝ)..X, (1 + eps * x) / (1 - x)) / k

/-- **The design integral in closed form.**
`∫₀^X (1 + εx)/(1 − x) dx = −(1 + ε) ln(1 − X) − εX` for `0 ≤ X < 1`. -/
theorem integral_pfr {X : ℝ} (eps : ℝ) (hX0 : 0 ≤ X) (hX1 : X < 1) :
    ∫ x in (0 : ℝ)..X, (1 + eps * x) / (1 - x) = -(1 + eps) * log (1 - X) - eps * X := by
  have hmem : ∀ x ∈ Set.uIcc 0 X, 1 - x ≠ 0 := by
    intro x hx
    rw [Set.uIcc_of_le hX0] at hx
    have := hx.2
    intro h
    linarith
  have hderiv : ∀ x ∈ Set.uIcc 0 X,
      HasDerivAt (fun y : ℝ => -(1 + eps) * log (1 - y) - eps * y)
        ((1 + eps * x) / (1 - x)) x := by
    intro x hx
    have hne := hmem x hx
    have h := ((((hasDerivAt_id' x).const_sub 1).log hne).const_mul (-(1 + eps))).sub
      ((hasDerivAt_id' x).const_mul eps)
    refine h.congr_deriv ?_
    field_simp
    ring
  have hint : IntervalIntegrable (fun x : ℝ => (1 + eps * x) / (1 - x)) MeasureTheory.volume
      0 X := by
    have hnum : ContinuousOn (fun x : ℝ => 1 + eps * x) (Set.uIcc 0 X) := by fun_prop
    have hden : ContinuousOn (fun x : ℝ => 1 - x) (Set.uIcc 0 X) := by fun_prop
    exact (hnum.div hden hmem).intervalIntegrable
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- **Closed form of the space time**: `τ = ((1 + ε) ln(1/(1 − X)) − εX)/k`. -/
theorem pfrSpaceTime_eq {X : ℝ} (eps k : ℝ) (hX0 : 0 ≤ X) (hX1 : X < 1) :
    pfrSpaceTime X eps k = ((1 + eps) * log (1 / (1 - X)) - eps * X) / k := by
  unfold pfrSpaceTime
  rw [integral_pfr eps hX0 hX1, one_div, Real.log_inv]
  ring

/-- **Constant density** (spec `limits[0]`, exact at `ε = 0`): `τ = ln(1/(1 − X))/k`. -/
theorem pfrSpaceTime_const_density {X : ℝ} (k : ℝ) (hX0 : 0 ≤ X) (hX1 : X < 1) :
    pfrSpaceTime X 0 k = log (1 / (1 - X)) / k := by
  rw [pfrSpaceTime_eq 0 k hX0 hX1]
  ring

/-! ## Number of transfer units -/

/-- Number of overall gas-phase transfer units (the spec's exact form),
`N_OG = ∫₁^r du/(1 + (1 − 1/A)(u − 1))`. -/
def transferUnits (r A : ℝ) : ℝ := ∫ u in (1 : ℝ)..r, 1 / (1 + (1 - 1 / A) * (u - 1))

/-- `∫₁^r du/(1 + s(u − 1)) = ln(1 + s(r − 1))/s` for `s ≠ 0`, `r ≥ 1` and a positive
denominator at the upper end. -/
theorem integral_transfer {r s : ℝ} (hs : s ≠ 0) (hr : 1 ≤ r) (hpos : 0 < 1 + s * (r - 1)) :
    ∫ u in (1 : ℝ)..r, 1 / (1 + s * (u - 1)) = log (1 + s * (r - 1)) / s := by
  have hmem : ∀ u ∈ Set.uIcc 1 r, 0 < 1 + s * (u - 1) := by
    intro u hu
    rw [Set.uIcc_of_le hr] at hu
    obtain ⟨h1, h2⟩ := hu
    rcases le_or_gt 0 s with h | h
    · have : 0 ≤ s * (u - 1) := mul_nonneg h (by linarith)
      linarith
    · have : s * (r - 1) ≤ s * (u - 1) := mul_le_mul_of_nonpos_left (by linarith) h.le
      linarith
  have hderiv : ∀ u ∈ Set.uIcc 1 r,
      HasDerivAt (fun y : ℝ => log (1 + s * (y - 1)) / s) (1 / (1 + s * (u - 1))) u := by
    intro u hu
    have hne := (hmem u hu).ne'
    have h := (((((hasDerivAt_id' u).sub_const 1).const_mul s).const_add 1).log hne).div_const s
    refine h.congr_deriv ?_
    field_simp
  have hint : IntervalIntegrable (fun u : ℝ => 1 / (1 + s * (u - 1))) MeasureTheory.volume
      1 r := by
    have hnum : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Set.uIcc 1 r) := continuousOn_const
    have hden : ContinuousOn (fun u : ℝ => 1 + s * (u - 1)) (Set.uIcc 1 r) := by fun_prop
    exact (hnum.div hden (fun u hu => (hmem u hu).ne')).intervalIntegrable
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- **Closed form of the number of transfer units** for `A ≠ 1`:
`N_OG = ln(1 + (1 − 1/A)(r − 1))/(1 − 1/A)`. -/
theorem transferUnits_eq {r A : ℝ} (hA : 1 - 1 / A ≠ 0) (hr : 1 ≤ r)
    (hpos : 0 < 1 + (1 - 1 / A) * (r - 1)) :
    transferUnits r A = log (1 + (1 - 1 / A) * (r - 1)) / (1 - 1 / A) :=
  integral_transfer hA hr hpos

/-- **Unit absorption factor** (spec `limits[1]`, exact at `A = 1`): `N_OG = r − 1`. -/
theorem transferUnits_unit_factor (r : ℝ) : transferUnits r 1 = r - 1 := by
  unfold transferUnits
  simp

/-! ## Debye–Smoluchowski rate constant -/

/-- Debye–Smoluchowski diffusion-limited rate constant (the spec's exact form), with the
physical constants as arguments. -/
def debyeSmoluchowski (NA e eps0 kB D a zA zB epsr T : ℝ) : ℝ :=
  NA * D * zA * zB * e ^ 2 / (eps0 * epsr * kB * T) /
    (exp (zA * zB * e ^ 2 / (4 * π * eps0 * epsr * kB * T * a)) - 1)

/-- Coulomb energy of the ion pair at contact over `k_B T`,
`w = z_A z_B e²/(4π ε₀ ε_r k_B T a)`. -/
def coulombRatio (e eps0 kB a zA zB epsr T : ℝ) : ℝ :=
  zA * zB * e ^ 2 / (4 * π * eps0 * epsr * kB * T * a)

/-- **Smoluchowski rate times the Coulomb factor.** `k_D = 4π N_A D a · w/(e^w − 1)`. -/
theorem debyeSmoluchowski_eq {e eps0 kB a epsr T : ℝ} (NA D zA zB : ℝ) (heps0 : 0 < eps0)
    (hkB : 0 < kB) (ha : 0 < a) (hepsr : 0 < epsr) (hT : 0 < T) :
    debyeSmoluchowski NA e eps0 kB D a zA zB epsr T =
      4 * π * NA * D * a * (coulombRatio e eps0 kB a zA zB epsr T /
        (exp (coulombRatio e eps0 kB a zA zB epsr T) - 1)) := by
  unfold debyeSmoluchowski coulombRatio
  have h : NA * D * zA * zB * e ^ 2 / (eps0 * epsr * kB * T) =
      4 * π * NA * D * a * (zA * zB * e ^ 2 / (4 * π * eps0 * epsr * kB * T * a)) := by
    field_simp
  rw [h, mul_div_assoc]

/-- **Weak Coulomb interaction** (spec `limits[0]`): `k_D → 4π N_A D a`, the neutral
Smoluchowski rate, as the relative permittivity `ε_r → ∞`. -/
theorem debyeSmoluchowski_neutral {e eps0 kB a zA zB T : ℝ} (NA D : ℝ) (he : 0 < e)
    (heps0 : 0 < eps0) (hkB : 0 < kB) (ha : 0 < a) (hT : 0 < T) (hz : zA * zB ≠ 0) :
    Tendsto (fun epsr => debyeSmoluchowski NA e eps0 kB D a zA zB epsr T) atTop
      (𝓝 (4 * π * NA * D * a)) := by
  have hc : zA * zB * e ^ 2 / (4 * π * eps0 * kB * T * a) ≠ 0 := by
    have : (0 : ℝ) < 4 * π * eps0 * kB * T * a := by positivity
    exact div_ne_zero (mul_ne_zero hz (by positivity)) this.ne'
  have hw : Tendsto (fun epsr : ℝ => zA * zB * e ^ 2 / (4 * π * eps0 * kB * T * a) / epsr)
      atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact div_ne_zero hc hx.ne'
  have h := ((tendsto_div_exp_sub_one.comp hw).const_mul (4 * π * NA * D * a))
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with epsr hepsr
  rw [debyeSmoluchowski_eq NA D zA zB heps0 hkB ha hepsr hT]
  have hcr : coulombRatio e eps0 kB a zA zB epsr T =
      zA * zB * e ^ 2 / (4 * π * eps0 * kB * T * a) / epsr := by
    unfold coulombRatio
    field_simp
  rw [hcr]
  rfl

end Stoodfast.Fields.Chemistry.Reactors

#print axioms Stoodfast.Fields.Chemistry.Reactors.pfrSpaceTime_eq
#print axioms Stoodfast.Fields.Chemistry.Reactors.transferUnits_eq
#print axioms Stoodfast.Fields.Chemistry.Reactors.transferUnits_unit_factor
#print axioms Stoodfast.Fields.Chemistry.Reactors.debyeSmoluchowski_eq
#print axioms Stoodfast.Fields.Chemistry.Reactors.debyeSmoluchowski_neutral
