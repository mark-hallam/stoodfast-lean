/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Dimension

/-!
# Physics layer · continuum mechanics · steady, fully developed, unidirectional viscous flow

**The model.** For an incompressible Newtonian fluid of viscosity `μ` flowing steadily in one
direction `x` (velocity `u` depending only on the cross-stream coordinate), the Navier–Stokes
equations reduce to a balance between the constant driving pressure gradient `G = −dp/dx` and
viscous stress:

* plane geometry (velocity `u(y)` between parallel walls): `μ u''(y) = −G`;
* axisymmetric geometry (velocity `u(r)` in a circular pipe or annulus):
  `(μ / r) d/dr (r du/dr) = −G`.

This reduction is the modelling step; it is taken as the *definition* of the problem here, not
derived from the full Navier–Stokes equations. Sources: G. K. Batchelor, *An Introduction to
Fluid Dynamics* (Cambridge, 1967), §4.2 (steady unidirectional flow; Poiseuille flow);
R. B. Bird, W. E. Stewart, E. N. Lightfoot, *Transport Phenomena*, 2nd ed. (Wiley, 2002),
ch. 2 (§2.2 flow of a falling film, §2.3 flow through a circular tube).

Each equation is written in first-order *derivative-pair* form, so that boundary regularity is
explicit: `u` has derivative `u'` and `u'` (respectively `r u'`) has the stated derivative at
every point of the closed interval.

## Main results

* `plane_unique`: two solutions of `μ u'' = −G` on `[a, b]` with the same wall values agree.
* `planePoiseuille_solves`, `planePoiseuille_noSlip`: `u(y) = G/(2μ) · y (h − y)` solves the
  plane equation with `u(0) = u(h) = 0`.
* `planePoiseuille_flowRate_eq` (main plane theorem): every no-slip solution on `[0, h]`
  carries the flow rate per unit width `∫₀ʰ u dy = G h³ / (12 μ)`.
* `axial_unique_pipe`: in a full pipe `[0, R]` any two solutions of the axisymmetric equation
  that are regular on the axis (differentiable there) and agree on the wall agree everywhere.
  (On the axis `r u' = 0`, which forces the integration constant of `(r u')' = −G r/μ` to
  vanish.)
* `hagenPoiseuille_solves`, `hagenPoiseuille_noSlip`: `u(r) = G/(4μ) (R² − r²)` is such a
  solution.
* `hagenPoiseuille_flowRate_eq` (main pipe theorem): every regular no-slip solution carries
  `Q = ∫₀ᴿ 2π r u dr = π G R⁴ / (8 μ)`.
* `meanVelocity_eq`: `Q / (π R²) = G R² / (8 μ)`.
* `dim_planeFlowRate`, `dim_pipeFlowRate`: units.

## Assumptions

The reduced momentum equations (definitions), no slip at walls, constant `G` and `μ ≠ 0`;
`h > 0`, `R > 0` where needed.

## Not proved

The reduction from Navier–Stokes itself; stability or the onset of turbulence; anything about
non-Newtonian fluids.
-/

noncomputable section

namespace Stoodfast.Physics.Continuum

open Real Set Filter Topology intervalIntegral

/-! ## Plane flow -/

/-- The reduced plane momentum equation `μ u'' = −G` on `[a, b]`, in derivative-pair form:
`u` has derivative `u'` and `u'` has derivative `−G/μ` (Batchelor 1967, §4.2;
Bird, Stewart & Lightfoot 2002, ch. 2). -/
def SolvesPlane (G μ : ℝ) (u u' : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ y ∈ Icc a b, HasDerivAt u (u' y) y ∧ HasDerivAt u' (-(G / μ)) y

/-- **Uniqueness (plane).** Two solutions of `μ u'' = −G` on `[a, b]`, `a < b`, with the same
values at both walls coincide on `[a, b]`. -/
theorem plane_unique {G μ a b : ℝ} (hab : a < b) {u u' v v' : ℝ → ℝ}
    (hu : SolvesPlane G μ u u' a b) (hv : SolvesPlane G μ v v' a b)
    (ha : u a = v a) (hb : u b = v b) : ∀ y ∈ Icc a b, u y = v y := by
  have hf : ∀ y ∈ Icc a b, HasDerivAt (fun s => u' s - v' s) 0 y := by
    intro y hy
    have := (hu y hy).2.sub (hv y hy).2
    rwa [sub_self] at this
  have hC := constant_of_has_deriv_right_zero
    (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hf y (Ico_subset_Icc_self hy)).hasDerivWithinAt)
  set C := u' a - v' a
  have hg : ∀ y ∈ Icc a b, HasDerivAt (fun s => u s - v s - C * s) 0 y := by
    intro y hy
    have := ((hu y hy).1.sub (hv y hy).1).sub ((hasDerivAt_id' y).const_mul C)
    convert this using 1
    have := hC y hy
    rw [this]; ring
  have hK := constant_of_has_deriv_right_zero
    (fun y hy => (hg y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hg y (Ico_subset_Icc_self hy)).hasDerivWithinAt)
  have hbI : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have h1 := hK b hbI
  simp only [ha, hb, sub_self, zero_sub] at h1
  have hC0 : C = 0 := by
    have : C * (b - a) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h (sub_ne_zero.2 hab.ne')
  intro y hy
  have := hK y hy
  simp only [ha, hC0, zero_mul, sub_zero, sub_self] at this
  linarith

/-- Plane Poiseuille profile between fixed walls at `y = 0` and `y = h`:
`u(y) = G/(2μ) · y (h − y)` (Batchelor 1967, §4.2; Bird, Stewart & Lightfoot 2002, ch. 2,
problem on flow between parallel plates). -/
def planePoiseuille (G μ h : ℝ) (y : ℝ) : ℝ := G / (2 * μ) * (y * (h - y))

/-- Its derivative `G/(2μ) (h − 2y)`. -/
def planePoiseuille' (G μ h : ℝ) (y : ℝ) : ℝ := G / (2 * μ) * (h - 2 * y)

/-- The plane Poiseuille profile solves `μ u'' = −G` on any interval `[a, b]` (for `μ ≠ 0`). -/
theorem planePoiseuille_solves (G : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (h a b : ℝ) :
    SolvesPlane G μ (planePoiseuille G μ h) (planePoiseuille' G μ h) a b := by
  intro y _
  constructor
  · have := (((hasDerivAt_id' y).mul ((hasDerivAt_id' y).const_sub h))).const_mul (G / (2 * μ))
    convert this using 1
    · funext x; simp [planePoiseuille]
    · simp only [planePoiseuille']; ring
  · have := (((hasDerivAt_id' y).const_mul 2).const_sub h).const_mul (G / (2 * μ))
    change HasDerivAt (fun y => G / (2 * μ) * (h - 2 * y)) _ y
    convert this using 1
    field_simp

/-- The plane Poiseuille profile vanishes at both walls: `u(0) = u(h) = 0`. -/
theorem planePoiseuille_noSlip (G μ h : ℝ) :
    planePoiseuille G μ h 0 = 0 ∧ planePoiseuille G μ h h = 0 := by
  simp [planePoiseuille]

/-- Flow rate per unit width of a plane flow on `[0, h]`: `q = ∫₀ʰ u(y) dy`. -/
def planeFlowRate (u : ℝ → ℝ) (h : ℝ) : ℝ := ∫ y in (0:ℝ)..h, u y

/-- The plane Poiseuille profile carries `∫₀ʰ u dy = G h³/(12 μ)`. -/
theorem planeFlowRate_poiseuille (G : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (h : ℝ) :
    planeFlowRate (planePoiseuille G μ h) h = G * h ^ 3 / (12 * μ) := by
  unfold planeFlowRate planePoiseuille
  have : (fun y : ℝ => G / (2 * μ) * (y * (h - y))) =
      fun y => G / (2 * μ) * (h * y ^ 1) - G / (2 * μ) * y ^ 2 := by
    funext y; ring
  rw [this, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_pow]
  · field_simp; ring
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

/-- **Main theorem (plane Poiseuille flow).** For `h > 0` and `μ ≠ 0`, every solution of the
plane momentum equation `μ u'' = −G` on `[0, h]` with no slip at both walls carries the flow
rate per unit width `q = G h³ / (12 μ)`. -/
theorem planePoiseuille_flowRate_eq {G μ h : ℝ} (hμ : μ ≠ 0) (hh : 0 < h) {u u' : ℝ → ℝ}
    (hu : SolvesPlane G μ u u' 0 h) (h0 : u 0 = 0) (hh0 : u h = 0) :
    planeFlowRate u h = G * h ^ 3 / (12 * μ) := by
  have heq := plane_unique hh hu (planePoiseuille_solves G hμ h 0 h)
    (h0.trans (planePoiseuille_noSlip G μ h).1.symm)
    (hh0.trans (planePoiseuille_noSlip G μ h).2.symm)
  rw [← planeFlowRate_poiseuille G hμ h]
  unfold planeFlowRate
  apply integral_congr
  intro y hy
  rw [uIcc_of_le hh.le] at hy
  exact heq y hy

/-- **Uniqueness of the profile (plane).** Every no-slip solution on `[0, h]` is the plane
Poiseuille profile. -/
theorem planePoiseuille_unique {G μ h : ℝ} (hμ : μ ≠ 0) (hh : 0 < h) {u u' : ℝ → ℝ}
    (hu : SolvesPlane G μ u u' 0 h) (h0 : u 0 = 0) (hh0 : u h = 0) :
    ∀ y ∈ Icc 0 h, u y = planePoiseuille G μ h y :=
  plane_unique hh hu (planePoiseuille_solves G hμ h 0 h)
    (h0.trans (planePoiseuille_noSlip G μ h).1.symm)
    (hh0.trans (planePoiseuille_noSlip G μ h).2.symm)

/-! ## Axisymmetric flow -/

/-- The reduced axisymmetric momentum equation `(μ/r) d/dr (r du/dr) = −G` on `[a, b]`, in
derivative-pair form: `u` has derivative `u'` and `r u'(r)` has derivative `−(G/μ) r`
(Batchelor 1967, §4.2; Bird, Stewart & Lightfoot 2002, §2.3). For `r > 0` this is the stated
equation multiplied by `r/μ`; at `r = 0` it encodes regularity on the axis. -/
def SolvesAxial (G μ : ℝ) (u u' : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ r ∈ Icc a b, HasDerivAt u (u' r) r ∧ HasDerivAt (fun s => s * u' s) (-(G / μ) * r) r

/-- **Uniqueness in a full pipe.** Two solutions of the axisymmetric equation on `[0, R]`
(so both are differentiable on the axis) with the same wall value coincide on `[0, R]`.
Proof: `w = u − v` has `(r w')' = 0`, so `r w' = C`; evaluating at `r = 0` gives `C = 0`, so
`w' = 0` for `r > 0`; `w` is continuous on `[0, R]`, hence constant, and vanishes at the wall. -/
theorem axial_unique_pipe {G μ R : ℝ} (hR : 0 < R) {u u' v v' : ℝ → ℝ}
    (hu : SolvesAxial G μ u u' 0 R) (hv : SolvesAxial G μ v v' 0 R) (hw : u R = v R) :
    ∀ r ∈ Icc 0 R, u r = v r := by
  have hf : ∀ r ∈ Icc 0 R, HasDerivAt (fun s => s * u' s - s * v' s) 0 r := by
    intro r hr
    have := (hu r hr).2.sub (hv r hr).2
    rwa [sub_self] at this
  have hC := constant_of_has_deriv_right_zero
    (fun r hr => (hf r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hf r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
  -- `r (u' − v') = 0` on `[0, R]`, so `u' = v'` for `r > 0`.
  have hd : ∀ r ∈ Icc 0 R, 0 < r → u' r = v' r := by
    intro r hr hr0
    have := hC r hr
    simp only [zero_mul, sub_zero] at this
    have : r * (u' r - v' r) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hr0.ne'
    · linarith
  -- `w = u − v` is continuous on `[0, R]`.
  have hcont : ContinuousOn (fun s => u s - v s) (Icc 0 R) :=
    fun r hr => ((hu r hr).1.continuousAt.sub (hv r hr).1.continuousAt).continuousWithinAt
  -- On `[s, R]` with `s > 0`, `w` has zero derivative, hence is constant.
  have hconst : ∀ s ∈ Ioc 0 R, u s - v s = u R - v R := by
    intro s hs
    have hIcc : Icc s R ⊆ Icc 0 R := Icc_subset_Icc hs.1.le le_rfl
    have := constant_of_has_deriv_right_zero (a := s) (b := R)
      (f := fun t => u t - v t)
      (fun t ht => hcont.mono hIcc t ht)
      (fun t ht => by
        have ht' : t ∈ Icc 0 R := hIcc (Ico_subset_Icc_self ht)
        have h1 := ((hu t ht').1.sub (hv t ht').1)
        rw [hd t ht' (hs.1.trans_le ht.1), sub_self] at h1
        exact h1.hasDerivWithinAt)
    exact (this R ⟨hs.2, le_rfl⟩).symm
  -- At the axis, continuity carries the constant value.
  have hw0 : u 0 - v 0 = u R - v R := by
    have hc0 : ContinuousAt (fun s => u s - v s) 0 :=
      ((hu 0 ⟨le_rfl, hR.le⟩).1.continuousAt.sub (hv 0 ⟨le_rfl, hR.le⟩).1.continuousAt)
    have hev : (fun s => u s - v s) =ᶠ[𝓝[>] 0] fun _ => u R - v R := by
      filter_upwards [Ioo_mem_nhdsGT hR] with s hs using hconst s ⟨hs.1, hs.2.le⟩
    have h1 : Tendsto (fun s => u s - v s) (𝓝[>] 0) (𝓝 (u 0 - v 0)) :=
      hc0.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s => u s - v s) (𝓝[>] 0) (𝓝 (u R - v R)) :=
      tendsto_const_nhds.congr' hev.symm
    exact tendsto_nhds_unique h1 h2
  intro r hr
  have hRR : u R - v R = 0 := by rw [hw]; ring
  rcases eq_or_lt_of_le hr.1 with h0 | hpos
  · subst h0; linarith
  · have := hconst r ⟨hpos, hr.2⟩; linarith

/-- The Hagen–Poiseuille profile `u(r) = G/(4μ) (R² − r²)` (Batchelor 1967, §4.2;
Bird, Stewart & Lightfoot 2002, §2.3, eq. 2.3-18, equation number to check). -/
def hagenPoiseuille (G μ R : ℝ) (r : ℝ) : ℝ := G / (4 * μ) * (R ^ 2 - r ^ 2)

/-- Its derivative `−G r / (2μ)`. -/
def hagenPoiseuille' (G μ : ℝ) (r : ℝ) : ℝ := -(G / (2 * μ) * r)

/-- The Hagen–Poiseuille profile solves the axisymmetric equation on any interval `[a, b]`
(for `μ ≠ 0`). -/
theorem hagenPoiseuille_solves (G : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (R a b : ℝ) :
    SolvesAxial G μ (hagenPoiseuille G μ R) (hagenPoiseuille' G μ) a b := by
  intro r _
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  constructor
  · have := (h2.const_sub (R ^ 2)).const_mul (G / (4 * μ))
    change HasDerivAt (fun y => G / (4 * μ) * (R ^ 2 - y ^ 2)) _ r
    convert this using 1
    simp only [hagenPoiseuille']; field_simp; ring
  · have := h2.const_mul (-(G / (2 * μ)))
    change HasDerivAt (fun s => s * -(G / (2 * μ) * s)) _ r
    convert this using 1
    · funext s; ring
    · field_simp

/-- The Hagen–Poiseuille profile vanishes at the wall: `u(R) = 0`. -/
theorem hagenPoiseuille_noSlip (G μ R : ℝ) : hagenPoiseuille G μ R R = 0 := by
  simp [hagenPoiseuille]

/-- Volume flow rate through a pipe of radius `R`: `Q = ∫₀ᴿ 2π r u(r) dr`. -/
def pipeFlowRate (u : ℝ → ℝ) (R : ℝ) : ℝ := ∫ r in (0:ℝ)..R, 2 * π * r * u r

/-- The Hagen–Poiseuille profile carries `Q = ∫₀ᴿ 2π r u dr = π G R⁴/(8 μ)`. -/
theorem pipeFlowRate_hagenPoiseuille (G : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (R : ℝ) :
    pipeFlowRate (hagenPoiseuille G μ R) R = π * G * R ^ 4 / (8 * μ) := by
  unfold pipeFlowRate hagenPoiseuille
  have : (fun r : ℝ => 2 * π * r * (G / (4 * μ) * (R ^ 2 - r ^ 2))) =
      fun r => (2 * π * (G / (4 * μ)) * R ^ 2) * r ^ 1 - (2 * π * (G / (4 * μ))) * r ^ 3 := by
    funext r; ring
  rw [this, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  · field_simp; ring
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

/-- **Main theorem (Hagen–Poiseuille).** For `R > 0` and `μ ≠ 0`, every solution of the
axisymmetric momentum equation on the full pipe `[0, R]` (regular on the axis) with no slip at
the wall is the Hagen–Poiseuille profile and carries `Q = π G R⁴ / (8 μ)`. -/
theorem hagenPoiseuille_flowRate_eq {G μ R : ℝ} (hμ : μ ≠ 0) (hR : 0 < R) {u u' : ℝ → ℝ}
    (hu : SolvesAxial G μ u u' 0 R) (hwall : u R = 0) :
    (∀ r ∈ Icc 0 R, u r = hagenPoiseuille G μ R r) ∧
      pipeFlowRate u R = π * G * R ^ 4 / (8 * μ) := by
  have heq := axial_unique_pipe hR hu (hagenPoiseuille_solves G hμ R 0 R)
    (hwall.trans (hagenPoiseuille_noSlip G μ R).symm)
  refine ⟨heq, ?_⟩
  rw [← pipeFlowRate_hagenPoiseuille G hμ R]
  unfold pipeFlowRate
  apply integral_congr
  intro r hr
  rw [uIcc_of_le hR.le] at hr
  simp only [heq r hr]

/-- **Mean velocity.** `Q / (π R²) = G R² / (8 μ)` for Hagen–Poiseuille flow. -/
theorem meanVelocity_eq {G μ R : ℝ} (hμ : μ ≠ 0) (hR : 0 < R) :
    pipeFlowRate (hagenPoiseuille G μ R) R / (π * R ^ 2) = G * R ^ 2 / (8 * μ) := by
  rw [pipeFlowRate_hagenPoiseuille G hμ R]
  field_simp

/-! ## Units -/

open Stoodfast.Dim in
/-- `G h³/μ` is a flow rate per unit width (m² s⁻¹), with `G` a pressure per length. -/
theorem dim_planeFlowRate :
    (pressure / L) * L ^ (3 : ℤ) / viscosity = L ^ (2 : ℤ) * T⁻¹ := by dim_eq

open Stoodfast.Dim in
/-- `G R⁴/μ` is a volume flow rate (m³ s⁻¹). -/
theorem dim_pipeFlowRate :
    (pressure / L) * L ^ (4 : ℤ) / viscosity = L ^ (3 : ℤ) * T⁻¹ := by dim_eq

end Stoodfast.Physics.Continuum

end

#print axioms Stoodfast.Physics.Continuum.plane_unique
#print axioms Stoodfast.Physics.Continuum.planePoiseuille_flowRate_eq
#print axioms Stoodfast.Physics.Continuum.axial_unique_pipe
#print axioms Stoodfast.Physics.Continuum.hagenPoiseuille_flowRate_eq
#print axioms Stoodfast.Physics.Continuum.meanVelocity_eq
