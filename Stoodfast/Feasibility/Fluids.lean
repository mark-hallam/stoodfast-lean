/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Constants

/-!
# Laminar flow through a concentric annulus (annular Poiseuille flow)

**What the formula says.** A Newtonian liquid of viscosity `μ` is pushed along the ring-shaped
gap between a rod of radius `Ri` and a pipe of radius `Ro` (with `0 < Ri < Ro`) by a constant
pressure drop per unit length `G = -dp/dz`. In steady, fully developed laminar flow the volume
flow rate is

  `Q = π G / (8 μ) · (Ro⁴ − Ri⁴ − (Ro² − Ri²)² / ln(Ro / Ri))`.

## The model

Definitions, not axioms. For steady, fully developed, axial flow `u = u(r)` of
an incompressible Newtonian fluid the axial Navier–Stokes (Stokes) equation reduces to

  `(1/r) d/dr (r du/dr) = −G/μ`,

with no-slip conditions `u(Ri) = u(Ro) = 0`, and the flow rate is `Q = ∫_{Ri}^{Ro} 2π r u(r) dr`.

## References

R. B. Bird, W. E. Stewart, E. N. Lightfoot, *Transport Phenomena*, 2nd ed. (Wiley,
2002), §2.4 (flow through an annulus) and §3.6 (use of the equations of change);
H. Lamb, *Hydrodynamics*, 6th ed. (Cambridge, 1932), article on flow through pipes
(article number to be traced).

## Main results

* `profile_solves_ode`: the velocity profile
  `u(r) = G/(4μ) · [Ro² − r² + (Ro² − Ri²) · ln(r/Ro) / ln(Ro/Ri)]`
  satisfies `(1/r) d/dr (r du/dr) = −G/μ` at every `r > 0` (stated with Mathlib's `deriv`).
* `profile_noSlip`: it vanishes on both walls.
* `profile_solves_firstOrder`: the same fact in derivative-pair form on `[Ri, Ro]`.
* `solution_unique`: any two solutions of the ODE on `[Ri, Ro]` (each with a derivative `u'`
  such that `r u'` is differentiable) that agree on both walls agree everywhere on `[Ri, Ro]`.
  So the profile above is *the* no-slip solution.
* `flowRate_profile`: `∫_{Ri}^{Ro} 2π r u(r) dr` equals the closed form above.
* `annulus_flowRate_eq` (main theorem): any no-slip solution of the ODE gives exactly that
  flow rate.
* `narrowGap_limit`: as `Ri → Ro⁻` the exact flow rate divided by the slot (parallel-plate)
  approximation `G π (Ro + Ri)(Ro − Ri)³ / (12 μ)` tends to 1.
* `dim_flowRate`, `radius_ratio_dimensionless`, `dim_profile`: units; the right-hand side
  has dimension volume / time, the radius ratio inside `ln` is dimensionless and the
  profile has dimension of velocity.

## Assumptions

Real-number model; `0 < Ri < Ro`. The reduction of the Navier–Stokes equations
to the ODE (steady, fully developed, axisymmetric, no swirl, constant `G`, Newtonian) is the
modelling step and is taken as the *definition* of the problem; it is not derived here.
`μ ≠ 0` is needed only where we divide by it.

## Not proved

The derivation of the ODE from the full Navier–Stokes equations; the
numerical known value from Shah & London; stability / onset of turbulence. Uniqueness is among
solutions given as a derivative pair (`u` with derivative `u'`, and `r u'` differentiable) on
the closed interval `[Ri, Ro]` (two-sided derivatives at the walls).
-/

noncomputable section

namespace Stoodfast.Feasibility.Fluids

open Real Set Filter Topology intervalIntegral

/-! ## Definitions -/

/-- The axial momentum equation for steady, fully developed, axisymmetric Newtonian flow in a
duct of circular cross-sections, `(1/r) d/dr (r du/dr) = −G/μ`, at radius `r`.
(Bird, Stewart & Lightfoot, *Transport Phenomena*, 2nd ed., 2002, §2.4 and §3.6, the
`z`-component of the equation of motion in cylindrical coordinates; Lamb, *Hydrodynamics*,
6th ed., 1932, article on flow through pipes.) Here `G = −dp/dz > 0` drives flow in the
`+z` direction. -/
def AxialMomentumAt (G μ : ℝ) (u : ℝ → ℝ) (r : ℝ) : Prop :=
  (1 / r) * deriv (fun s => s * deriv u s) r = -(G / μ)

/-- The same equation in first-order (derivative-pair) form on `[a, b]`: `u` has derivative
`u'`, and `r u'(r)` has derivative `−(G/μ) r`. For `r > 0` this is equivalent to
`(1/r) d/dr (r du/dr) = −G/μ` (multiply through by `r`). (Bird, Stewart & Lightfoot, §2.4.) -/
def SolvesAxialMomentum (G μ : ℝ) (u u' : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ r ∈ Icc a b, HasDerivAt u (u' r) r ∧ HasDerivAt (fun s => s * u' s) (-(G / μ) * r) r

/-- No-slip boundary conditions on the inner and outer cylinder walls
(Bird, Stewart & Lightfoot, §2.4, boundary conditions for the annulus). -/
def NoSlip (u : ℝ → ℝ) (Ri Ro : ℝ) : Prop := u Ri = 0 ∧ u Ro = 0

/-- Volume flow rate through the annulus `Ri ≤ r ≤ Ro`: `Q = ∫_{Ri}^{Ro} 2π r u(r) dr`
(Bird, Stewart & Lightfoot, §2.4, integration of the velocity over the cross-section). -/
def flowRate (u : ℝ → ℝ) (Ri Ro : ℝ) : ℝ := ∫ r in Ri..Ro, 2 * π * r * u r

/-- The textbook velocity profile in the annulus (Bird, Stewart & Lightfoot, §2.4):
`u(r) = G/(4μ) · [Ro² − r² + (Ro² − Ri²) · ln(r/Ro) / ln(Ro/Ri)]`. -/
def profile (G μ Ri Ro : ℝ) (r : ℝ) : ℝ :=
  G / (4 * μ) * (Ro ^ 2 - r ^ 2 + (Ro ^ 2 - Ri ^ 2) * log (r / Ro) / log (Ro / Ri))

/-- The closed-form flow rate `Q = π G/(8 μ) (Ro⁴ − Ri⁴ − (Ro² − Ri²)² / ln(Ro/Ri))`
(Bird, Stewart & Lightfoot, §2.4, written in terms of `Ri` and `Ro` rather than `κ = Ri/Ro`). -/
def annulusFlowRate (G μ Ri Ro : ℝ) : ℝ :=
  π * G / (8 * μ) * (Ro ^ 4 - Ri ^ 4 - (Ro ^ 2 - Ri ^ 2) ^ 2 / log (Ro / Ri))

/-! ## The profile solves the ODE and the boundary conditions -/

/-- Derivative of the profile at any `r ≠ 0`. -/
theorem profile_hasDerivAt (G μ Ri : ℝ) {Ro r : ℝ} (hr : r ≠ 0) (hRo : Ro ≠ 0) :
    HasDerivAt (profile G μ Ri Ro)
      (G / (4 * μ) * (-(2 * r) + (Ro ^ 2 - Ri ^ 2) * (1 / r) / log (Ro / Ri))) r := by
  have h1 : HasDerivAt (fun s => log (s / Ro)) (1 / r) r := by
    have := ((hasDerivAt_id' r).div_const Ro).log (by simp [hr, hRo])
    convert this using 1
    field_simp
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have := (((h2.const_sub (Ro ^ 2)).add
    ((h1.const_mul (Ro ^ 2 - Ri ^ 2)).div_const (log (Ro / Ri)))).const_mul (G / (4 * μ)))
  convert this using 1
  funext s
  simp only [profile, Pi.add_apply]

/-- The profile satisfies the axial momentum equation `(1/r) d/dr (r du/dr) = −G/μ`
at every `r > 0`. -/
theorem profile_solves_ode (G : ℝ) {μ Ri Ro r : ℝ} (hμ : μ ≠ 0) (hRo : Ro ≠ 0) (hr : 0 < r) :
    AxialMomentumAt G μ (profile G μ Ri Ro) r := by
  set c := (Ro ^ 2 - Ri ^ 2) / log (Ro / Ri)
  have hev : (fun s => s * deriv (profile G μ Ri Ro) s) =ᶠ[𝓝 r]
      fun s => G / (4 * μ) * (-2 * s ^ 2 + c) := by
    filter_upwards [lt_mem_nhds hr] with s hs
    rw [(profile_hasDerivAt G μ Ri hs.ne' hRo).deriv]
    simp only [c]
    field_simp
  have hd : HasDerivAt (fun s => G / (4 * μ) * (-2 * s ^ 2 + c)) (G / (4 * μ) * (-2 * (2 * r)))
      r := by
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    exact ((h2.const_mul (-2)).add_const c).const_mul (G / (4 * μ))
  unfold AxialMomentumAt
  rw [hev.deriv_eq, hd.deriv]
  field_simp
  ring

/-- The profile satisfies no slip on both walls (needs `Ri, Ro > 0`, `Ri ≠ Ro`). -/
theorem profile_noSlip (G μ : ℝ) {Ri Ro : ℝ} (hRi : 0 < Ri) (hlt : Ri < Ro) :
    NoSlip (profile G μ Ri Ro) Ri Ro := by
  have hRo : 0 < Ro := hRi.trans hlt
  have hℓ : log Ro - log Ri ≠ 0 := sub_ne_zero.2 (log_lt_log hRi hlt).ne'
  constructor
  · unfold profile
    rw [log_div hRi.ne' hRo.ne', log_div hRo.ne' hRi.ne']
    field_simp
    ring
  · unfold profile
    simp [div_self hRo.ne']

/-- The profile solves the first-order form of the equation on `[Ri, Ro]`. -/
theorem profile_solves_firstOrder (G : ℝ) {μ Ri Ro : ℝ} (hμ : μ ≠ 0) (hRi : 0 < Ri)
    (hRo : 0 < Ro) :
    SolvesAxialMomentum G μ (profile G μ Ri Ro)
      (fun r => G / (4 * μ) * (-(2 * r) + (Ro ^ 2 - Ri ^ 2) * (1 / r) / log (Ro / Ri))) Ri Ro := by
  intro r hr
  have hr0 : 0 < r := hRi.trans_le hr.1
  refine ⟨profile_hasDerivAt G μ Ri hr0.ne' hRo.ne', ?_⟩
  set c := (Ro ^ 2 - Ri ^ 2) / log (Ro / Ri)
  have hev : (fun s => G / (4 * μ) * (-2 * s ^ 2 + c)) =ᶠ[𝓝 r]
      fun s => s * (G / (4 * μ) * (-(2 * s) + (Ro ^ 2 - Ri ^ 2) * (1 / s) / log (Ro / Ri))) := by
    filter_upwards [lt_mem_nhds hr0] with s hs
    simp only [c]
    field_simp
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hd := (((h2.const_mul (-2)).add_const c).const_mul (G / (4 * μ))).congr_of_eventuallyEq
    hev.symm
  convert hd using 1
  field_simp
  ring

/-! ## Uniqueness -/

/-- **Uniqueness.** Two solutions of the axial momentum equation on `[Ri, Ro]` (with
`0 < Ri < Ro`) that take the same values on both walls coincide on `[Ri, Ro]`.
Proof: `w = u − v` has `(r w')' = 0`, so `r w' = C`; then `w − C ln r` is constant, and the two
boundary values force `C = 0` and `w = 0`. -/
theorem solution_unique {G μ Ri Ro : ℝ} (hRi : 0 < Ri) (hlt : Ri < Ro) {u u' v v' : ℝ → ℝ}
    (hu : SolvesAxialMomentum G μ u u' Ri Ro) (hv : SolvesAxialMomentum G μ v v' Ri Ro)
    (h1 : u Ri = v Ri) (h2 : u Ro = v Ro) : ∀ r ∈ Icc Ri Ro, u r = v r := by
  -- Step 1: `r (u' − v')` is constant on `[Ri, Ro]`.
  have hf : ∀ r ∈ Icc Ri Ro,
      HasDerivAt (fun s => s * u' s - s * v' s) 0 r := by
    intro r hr
    have := (hu r hr).2.sub (hv r hr).2
    rw [sub_self] at this
    exact this
  have hC := constant_of_has_deriv_right_zero
    (fun r hr => (hf r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hf r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
  set C := Ri * u' Ri - Ri * v' Ri
  -- Step 2: `u − v − C ln r` is constant on `[Ri, Ro]`.
  have hg : ∀ r ∈ Icc Ri Ro, HasDerivAt (fun s => u s - v s - C * log s) 0 r := by
    intro r hr
    have hr0 : 0 < r := hRi.trans_le hr.1
    have := ((hu r hr).1.sub (hv r hr).1).sub ((hasDerivAt_log hr0.ne').const_mul C)
    convert this using 1
    have hCr := hC r hr
    rw [← hCr]
    field_simp
    ring
  have hK := constant_of_has_deriv_right_zero
    (fun r hr => (hg r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hg r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
  -- Step 3: the boundary values force `C = 0`.
  have hRoI : Ro ∈ Icc Ri Ro := ⟨hlt.le, le_rfl⟩
  have hb := hK Ro hRoI
  simp only [h1, h2, sub_self, zero_sub] at hb
  have hlog : log Ri < log Ro := log_lt_log hRi hlt
  have hC0 : C = 0 := by
    have : C * (log Ro - log Ri) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h (sub_ne_zero.2 hlog.ne')
  intro r hr
  have := hK r hr
  simp only [h1, hC0, zero_mul, sub_zero, sub_self] at this
  linarith

/-! ## The flow rate -/

/-- **Flow-rate integral.** For `0 < Ri < Ro`, `∫_{Ri}^{Ro} 2π r u(r) dr` of the profile equals
`π G/(8 μ) (Ro⁴ − Ri⁴ − (Ro² − Ri²)² / ln(Ro/Ri))`. -/
theorem flowRate_profile (G : ℝ) {μ Ri Ro : ℝ} (hμ : μ ≠ 0) (hRi : 0 < Ri) (hlt : Ri < Ro) :
    flowRate (profile G μ Ri Ro) Ri Ro = annulusFlowRate G μ Ri Ro := by
  have hRo : 0 < Ro := hRi.trans hlt
  set ℓ := log (Ro / Ri) with hℓdef
  set k := G / (4 * μ)
  set c := (Ro ^ 2 - Ri ^ 2) / ℓ
  -- explicit antiderivative
  set F : ℝ → ℝ := fun r =>
    2 * π * k * (Ro ^ 2 * r ^ 2 / 2 - r ^ 4 / 4 + c * (r ^ 2 / 2 * log (r / Ro) - r ^ 2 / 4))
  have hpos : ∀ x ∈ uIcc Ri Ro, 0 < x := by
    intro x hx
    rw [uIcc_of_le hlt.le] at hx
    exact hRi.trans_le hx.1
  have hderiv : ∀ x ∈ uIcc Ri Ro, HasDerivAt F (2 * π * x * profile G μ Ri Ro x) x := by
    intro x hx
    have hx0 := (hpos x hx).ne'
    have hlog : HasDerivAt (fun s => log (s / Ro)) (1 / x) x := by
      have := ((hasDerivAt_id' x).div_const Ro).log (by simp [hx0, hRo.ne'])
      convert this using 1
      field_simp
    have hp : ∀ n : ℕ, HasDerivAt (fun s : ℝ => s ^ n) (n * x ^ (n - 1)) x :=
      fun n => hasDerivAt_pow n x
    have := ((((hp 2).const_mul (Ro ^ 2)).div_const 2).sub ((hp 4).div_const 4)).add
      (((((hp 2).div_const 2).mul hlog).sub ((hp 2).div_const 4)).const_mul c)
    have := this.const_mul (2 * π * k)
    convert this using 1
    simp only [profile, c, k]
    push_cast
    field_simp
    ring
  have hint : IntervalIntegrable (fun x => 2 * π * x * profile G μ Ri Ro x) MeasureTheory.volume
      Ri Ro := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    have hx0 := (hpos x hx).ne'
    exact ((continuousAt_const.mul continuousAt_id).mul
      (profile_hasDerivAt G μ Ri hx0 hRo.ne').continuousAt).continuousWithinAt
  unfold flowRate
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  have hℓ : ℓ = log Ro - log Ri := by rw [hℓdef, log_div hRo.ne' hRi.ne']
  have hℓ0 : ℓ ≠ 0 := by rw [hℓ]; exact sub_ne_zero.2 (log_lt_log hRi hlt).ne'
  simp only [F, annulusFlowRate, c, k, div_self hRo.ne', log_one]
  rw [log_div hRi.ne' hRo.ne', ← hℓdef]
  have : log Ri - log Ro = -ℓ := by rw [hℓ]; ring
  rw [this]
  field_simp
  ring

/-- **Main theorem (annular Poiseuille flow).** For `0 < Ri < Ro` and `μ ≠ 0`, every velocity
field `u` that solves the axial momentum equation on `[Ri, Ro]` with no slip on both walls
carries the volume flow rate `Q = π G/(8 μ) (Ro⁴ − Ri⁴ − (Ro² − Ri²)² / ln(Ro/Ri))`. -/
theorem annulus_flowRate_eq {G μ Ri Ro : ℝ} (hμ : μ ≠ 0) (hRi : 0 < Ri) (hlt : Ri < Ro)
    {u u' : ℝ → ℝ} (hu : SolvesAxialMomentum G μ u u' Ri Ro) (hns : NoSlip u Ri Ro) :
    flowRate u Ri Ro = annulusFlowRate G μ Ri Ro := by
  have hRo : 0 < Ro := hRi.trans hlt
  have hp := profile_solves_firstOrder G hμ hRi hRo
  have hbc := profile_noSlip G μ hRi hlt
  have heq := solution_unique hRi hlt hu hp (hns.1.trans hbc.1.symm) (hns.2.trans hbc.2.symm)
  rw [← flowRate_profile G hμ hRi hlt]
  unfold flowRate
  apply integral_congr
  intro r hr
  rw [uIcc_of_le hlt.le] at hr
  simp only [heq r hr]

/-! ## The narrow-gap limit -/

/-- The narrow-gap (slot) approximation: plane Poiseuille flow between parallel plates
`Ro − Ri` apart, wrapped around the mean circumference `π (Ro + Ri)`:
`Q_slot = G π (Ro + Ri)(Ro − Ri)³ / (12 μ)` (Bird, Stewart & Lightfoot, 2002, §2.4,
thin-annulus remark). -/
def slotFlowRate (G μ Ri Ro : ℝ) : ℝ := G * π * (Ro + Ri) * (Ro - Ri) ^ 3 / (12 * μ)

/-- The third-order remainder of `−ln(1 − ε)`, divided by `ε³`, tends to `0` as `ε → 0⁺`. -/
theorem log_remainder_tendsto :
    Tendsto (fun ε : ℝ => (-log (1 - ε) - (ε + ε ^ 2 / 2 + ε ^ 3 / 3)) / ε ^ 3) (𝓝[>] 0)
      (𝓝 0) := by
  have hb : Tendsto (fun ε : ℝ => ε / (1 - ε)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => ε / (1 - ε)) (𝓝 0) (𝓝 (0 / (1 - 0))) :=
      tendsto_id.div (tendsto_const_nhds.sub tendsto_id) (by norm_num)
    simpa using this.mono_left nhdsWithin_le_nhds
  apply squeeze_zero_norm' _ hb
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  filter_upwards [self_mem_nhdsWithin, h1] with ε (hε : 0 < ε) hε1
  have habs : |ε| < 1 := by rw [abs_of_pos hε]; exact hε1
  have key := abs_log_sub_add_sum_range_le habs 3
  have hsum : (∑ i ∈ Finset.range 3, ε ^ (i + 1) / ((i : ℝ) + 1)) = ε + ε ^ 2 / 2 + ε ^ 3 / 3 := by
    simp [Finset.sum_range_succ]; norm_num
  rw [hsum, abs_of_pos hε] at key
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hε 3), div_le_iff₀ (pow_pos hε 3)]
  have : |-log (1 - ε) - (ε + ε ^ 2 / 2 + ε ^ 3 / 3)| =
      |ε + ε ^ 2 / 2 + ε ^ 3 / 3 + log (1 - ε)| := by
    rw [← abs_neg]; ring_nf
  rw [this]
  calc _ ≤ ε ^ (3 + 1) / (1 - ε) := key
    _ = ε / (1 - ε) * ε ^ 3 := by ring

/-- The narrow-gap limit in the dimensionless gap `ε = 1 − Ri/Ro`:
`(3/2) · [(1 + κ²) − (1 − κ²)/ln(1/κ)] / ε² → 1` as `ε → 0⁺`, with `κ = 1 − ε`. -/
theorem narrowGap_aux :
    Tendsto (fun ε : ℝ => 3 / 2 * ((1 + (1 - ε) ^ 2) - (1 - (1 - ε) ^ 2) / (-log (1 - ε))) / ε ^ 2)
      (𝓝[>] 0) (𝓝 1) := by
  set ρ : ℝ → ℝ := fun ε => (-log (1 - ε) - (ε + ε ^ 2 / 2 + ε ^ 3 / 3)) / ε ^ 3 with hρdef
  have hρ : Tendsto ρ (𝓝[>] 0) (𝓝 0) := log_remainder_tendsto
  have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun ε => 3 / 2 * (2 / 3 - ε / 6 + ε ^ 2 / 3 + (2 - 2 * ε + ε ^ 2) * ρ ε))
      (𝓝[>] 0) (𝓝 (3 / 2 * (2 / 3 - 0 / 6 + 0 ^ 2 / 3 + (2 - 2 * 0 + 0 ^ 2) * 0))) :=
    tendsto_const_nhds.mul ((((tendsto_const_nhds.sub (hε.div_const 6)).add
      ((hε.pow 2).div_const 3))).add (((tendsto_const_nhds.sub (hε.const_mul 2)).add
      (hε.pow 2)).mul hρ))
  have hden : Tendsto (fun ε => 1 + ε / 2 + ε ^ 2 / 3 + ε ^ 2 * ρ ε)
      (𝓝[>] 0) (𝓝 (1 + 0 / 2 + 0 ^ 2 / 3 + 0 ^ 2 * 0)) :=
    ((tendsto_const_nhds.add (hε.div_const 2)).add ((hε.pow 2).div_const 3)).add
      ((hε.pow 2).mul hρ)
  have hlim := hnum.div hden (by norm_num)
  norm_num at hlim
  apply hlim.congr'
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  filter_upwards [self_mem_nhdsWithin, h1] with ε (hε0 : 0 < ε) hε1
  have hlog : log (1 - ε) < 0 := log_neg (by linarith) (by linarith)
  set L := -log (1 - ε) with hL
  have hL0 : L ≠ 0 := by rw [hL]; linarith
  have hd : 1 + ε / 2 + ε ^ 2 / 3 + ε ^ 2 * ρ ε = L / ε := by
    simp only [hρdef, ← hL]
    field_simp
    ring
  simp only [Pi.div_apply]
  rw [hd]
  simp only [hρdef, ← hL]
  field_simp
  ring

/-- **Narrow-gap limit.** For fixed `Ro > 0`, `G ≠ 0`, `μ ≠ 0`, as the inner radius approaches
the outer one (`Ri → Ro⁻`), the exact annular flow rate divided by the slot approximation
`G π (Ro + Ri)(Ro − Ri)³/(12 μ)` tends to `1`. -/
theorem narrowGap_limit {G μ Ro : ℝ} (hG : G ≠ 0) (hμ : μ ≠ 0) (hRo : 0 < Ro) :
    Tendsto (fun Ri => annulusFlowRate G μ Ri Ro / slotFlowRate G μ Ri Ro) (𝓝[<] Ro) (𝓝 1) := by
  have hmap : Tendsto (fun Ri => 1 - Ri / Ro) (𝓝[<] Ro) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · have : Tendsto (fun Ri => 1 - Ri / Ro) (𝓝 Ro) (𝓝 (1 - Ro / Ro)) :=
        tendsto_const_nhds.sub (tendsto_id.div_const Ro)
      rw [div_self hRo.ne', sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with Ri (hRi : Ri < Ro)
      change 0 < 1 - Ri / Ro
      rw [sub_pos, div_lt_one hRo]; exact hRi
  apply (narrowGap_aux.comp hmap).congr'
  have hpos : ∀ᶠ Ri in 𝓝[<] Ro, 0 < Ri := nhdsWithin_le_nhds (lt_mem_nhds hRo)
  filter_upwards [self_mem_nhdsWithin, hpos] with Ri (hlt : Ri < Ro) hRi
  simp only [Function.comp, annulusFlowRate, slotFlowRate]
  have h1 : 1 - (1 - Ri / Ro) = Ri / Ro := by ring
  have h2 : Ro / Ri = (Ri / Ro)⁻¹ := by rw [inv_div]
  rw [h1, h2, log_inv]
  have hx : 0 < Ri / Ro := div_pos hRi hRo
  have hx1 : Ri / Ro < 1 := (div_lt_one hRo).2 hlt
  have hlog : log (Ri / Ro) ≠ 0 := (log_neg hx hx1).ne
  rw [log_div hRi.ne' hRo.ne'] at hlog ⊢
  set ℓ := log Ri - log Ro
  have hd : Ro - Ri ≠ 0 := sub_ne_zero.2 hlt.ne'
  have hs : Ro + Ri ≠ 0 := by positivity
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp
  ring

/-! ## Units -/

open Stoodfast.Dim

/-- Dimension of the driving pressure gradient `G = −dp/dz`: pressure per length, kg m⁻² s⁻². -/
abbrev dimG : Dim := pressure / L

/-- The right-hand side `π G/(8 μ) · Ro⁴` (π and 8 are pure numbers) has dimension
volume / time, m³ s⁻¹. -/
theorem dim_flowRate : dimG / viscosity * L ^ (4 : ℤ) = volume / T := by dim_eq

/-- The correction term `(Ro² − Ri²)² / ln(Ro/Ri)` has the same dimension as `Ro⁴`
(the logarithm is of a pure number). -/
theorem dim_correction : (L ^ (2 : ℤ)) ^ (2 : ℤ) = L ^ (4 : ℤ) := by dim_eq

/-- The radius ratio `Ro / Ri` inside the logarithm is dimensionless. -/
theorem radius_ratio_dimensionless : Dimensionless (L / L) := by
  unfold Dimensionless; dim_eq

/-- The velocity profile `G/(4μ) · Ro²` has dimension of velocity, m s⁻¹. -/
theorem dim_profile : dimG / viscosity * L ^ (2 : ℤ) = velocity := by dim_eq

/-- The two sides of the ODE agree in dimension: `(1/r) d/dr (r du/dr)` has dimension
`L⁻¹ · L⁻¹ · L · velocity · L⁻¹`, the same as `G/μ`. -/
theorem dim_ode : L⁻¹ * (L * (velocity / L)) / L = dimG / viscosity := by dim_eq

end Stoodfast.Feasibility.Fluids

end

#print axioms Stoodfast.Feasibility.Fluids.annulus_flowRate_eq
#print axioms Stoodfast.Feasibility.Fluids.flowRate_profile
#print axioms Stoodfast.Feasibility.Fluids.profile_solves_ode
#print axioms Stoodfast.Feasibility.Fluids.solution_unique
#print axioms Stoodfast.Feasibility.Fluids.narrowGap_limit
#print axioms Stoodfast.Feasibility.Fluids.dim_flowRate
