/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Mechanics.Gravity

/-!
# Mechanics specs about orbits and gravity: Kepler's third law, gravity with altitude,
# Kepler's equation

Each theorem states a Nullius spec's `exact` expression (or one of its `limits`) and proves
it from the physics layer (`Stoodfast/Physics/Mechanics/`).

## Main results

Spec `kepler`:
* `kepler_spec`: for two bodies attracting by Newtonian gravity and moving on circles about
  their centre of mass, the period is `2*pi*sqrt(a^3/(G*(M + m)))` (`TwoBody.lean`).
* `kepler_orbit_exists`: such a circular orbit exists, so the hypothesis is not empty.
* `kepler_spec_light_body`: the period tends to `2*pi*sqrt(a^3/(G*M))` as `m → 0`.

Spec `gravity-with-altitude`:
* `gravity_with_altitude_spec`: `g0*(R_p/(R_p + h))**2` is `G M/(R_p + h)²`.
* `gravity_low_altitude_spec`, `gravity_far_field_spec`: both limits.

Spec `kepler-equation-orbit-position`:
* `kepler_eq_existsUnique`: for `0 ≤ ecc < 1`, `x − ecc sin x = M` has exactly one real root.
* `keplerAnomaly_circular_limit`: the root `keplerAnomaly` tends to `M` as `ecc → 0`
  (circular-orbit limit).
* `keplerAnomaly_small_ecc`: `(E − (M + ecc sin M))/ecc → 0` (first-order limit).

## Assumptions

Newton's laws and inverse-square gravity; circular orbits for Kepler's third
law (for ellipses `a` is the semi-major axis — not proved here).

## Not proved

Elliptic orbits; the derivation of Kepler's equation from the orbit
(it is taken as the definition of the eccentric anomaly).
-/

noncomputable section

namespace Stoodfast.Fields.Mechanics

open Real Set Filter Topology Stoodfast.Physics.Mechanics

/-! ## `kepler` -/

/-- **Spec `kepler`, derived (circular orbits).** Two bodies `M`, `m` attracting by Newtonian
gravity on circles of radii `r₁`, `r₂` with angular speed `ω` have period `2π/|ω|` equal to
`2*pi*sqrt(a^3/(G*(M + m)))`, `a = r₁ + r₂`. -/
theorem kepler_spec {G M m r1 r2 ω : ℝ} (hG : 0 < G) (hM : 0 < M) (hm : 0 < m)
    (h1 : 0 < r1) (h2 : 0 < r2)
    (h : TwoBodyLaw M m (G * M * m)
      (fun t => r1 * cos (ω * t)) (fun t => r1 * sin (ω * t))
      (fun t => -r2 * cos (ω * t)) (fun t => -r2 * sin (ω * t))
      (fun t => -(r1 * ω) * sin (ω * t)) (fun t => r1 * ω * cos (ω * t))
      (fun t => -(-r2 * ω) * sin (ω * t)) (fun t => -r2 * ω * cos (ω * t))
      (fun t => -(r1 * ω * ω) * cos (ω * t)) (fun t => -(r1 * ω) * ω * sin (ω * t))
      (fun t => -(-r2 * ω * ω) * cos (ω * t)) (fun t => -(-r2 * ω) * ω * sin (ω * t))) :
    let a := r1 + r2
    2 * π / |ω| = 2 * π * √(a ^ 3 / (G * (M + m))) :=
  kepler_third_law_circular hG hM hm h1 h2 h

/-- **Spec `kepler`, existence.** The circular orbit with `ω² = G (M + m)/a³` and the centre
of mass at the origin does satisfy Newton's law, so the hypothesis of `kepler_spec` is
not empty. -/
theorem kepler_orbit_exists {G M m a : ℝ} (hG : 0 < G) (hM : 0 < M) (hm : 0 < m)
    (ha : 0 < a) :
    let r1 := m * a / (M + m)
    let r2 := M * a / (M + m)
    let ω := √(G * (M + m) / a ^ 3)
    TwoBodyLaw M m (G * M * m)
      (fun t => r1 * cos (ω * t)) (fun t => r1 * sin (ω * t))
      (fun t => -r2 * cos (ω * t)) (fun t => -r2 * sin (ω * t))
      (fun t => -(r1 * ω) * sin (ω * t)) (fun t => r1 * ω * cos (ω * t))
      (fun t => -(-r2 * ω) * sin (ω * t)) (fun t => -r2 * ω * cos (ω * t))
      (fun t => -(r1 * ω * ω) * cos (ω * t)) (fun t => -(r1 * ω) * ω * sin (ω * t))
      (fun t => -(-r2 * ω * ω) * cos (ω * t)) (fun t => -(-r2 * ω) * ω * sin (ω * t)) := by
  intro r1 r2 ω
  have hs : 0 < M + m := by linarith
  have hr : r1 + r2 = a := by simp only [r1, r2]; field_simp; ring
  refine (circular_twoBody_iff_kepler hM hm (by positivity) (by positivity) (by positivity)).2
    ⟨by simp only [r1, r2]; ring, ?_⟩
  rw [hr]
  simp only [ω]
  rw [sq_sqrt (by positivity)]
  unfold reducedMass
  field_simp

/-- **Spec `kepler`, limit "light orbiting body".** -/
theorem kepler_spec_light_body {G M a : ℝ} (hG : 0 < G) (hM : 0 < M) :
    Tendsto (fun m => 2 * π * √(a ^ 3 / (G * (M + m)))) (𝓝[>] 0)
      (𝓝 (2 * π * √(a ^ 3 / (G * M)))) :=
  kepler_light_body_limit (a := a) hG hM

/-! ## `gravity-with-altitude` -/

/-- **Spec `gravity-with-altitude`, derived.** With `g0 = G M/R_p²` (surface gravity),
Newton's `G M/(R_p + h)²` equals `g0*(R_p/(R_p + h))**2`. -/
theorem gravity_with_altitude_spec {G M R_p h g0 : ℝ} (hR : 0 < R_p) (hh : 0 ≤ h)
    (hg0 : g0 = G * M / R_p ^ 2) :
    G * M / (R_p + h) ^ 2 = g0 * (R_p / (R_p + h)) ^ 2 := by
  rw [hg0]; exact gravity_with_altitude (G := G) (M := M) hR hh

/-- **Spec `gravity-with-altitude`, limit "low altitude"**: `g0*(1 - 2*h/R_p)` is the
first-order approximation, `(g − g0 (1 − 2h/R_p))/h → 0` as `h → 0`. -/
theorem gravity_low_altitude_spec {g0 R_p : ℝ} (hR : 0 < R_p) :
    Tendsto (fun h => (g0 * (R_p / (R_p + h)) ^ 2 - g0 * (1 - 2 * h / R_p)) / h) (𝓝[≠] 0)
      (𝓝 0) :=
  gravity_low_altitude hR

/-- **Spec `gravity-with-altitude`, limit "far field"**: `g / (g0*R_p**2/h**2) → 1`. -/
theorem gravity_far_field_spec {g0 R_p : ℝ} (hg : 0 < g0) (hR : 0 < R_p) :
    Tendsto (fun h => g0 * (R_p / (R_p + h)) ^ 2 / (g0 * R_p ^ 2 / h ^ 2)) atTop (𝓝 1) :=
  gravity_far_field hg hR

/-! ## `kepler-equation-orbit-position` -/

/-- Kepler's function `x − e sin x` (J. Kepler, *Astronomia nova* (1609), ch. 60; the mean
anomaly `M` equals `E − e sin E`). -/
def keplerFn (e x : ℝ) : ℝ := x - e * sin x

/-- For `0 ≤ e < 1`, Kepler's function `x ↦ x − e sin x` is strictly increasing. -/
theorem keplerFn_strictMono {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) : StrictMono (keplerFn e) := by
  intro x y hxy
  unfold keplerFn
  have h := abs_sin_sub_sin_le y x
  have h' : sin y - sin x ≤ y - x := by
    have := le_abs_self (sin y - sin x); rw [abs_of_pos (by linarith : 0 < y - x)] at h; linarith
  nlinarith

/-- Kepler's function `x ↦ x − e sin x` is continuous. -/
theorem keplerFn_continuous (e : ℝ) : Continuous (keplerFn e) := by
  unfold keplerFn; fun_prop

/-- For `e ≥ 0`, Kepler's function `x ↦ x − e sin x` takes every real value. -/
theorem keplerFn_surjective {e : ℝ} (he0 : 0 ≤ e) : Function.Surjective (keplerFn e) := by
  apply (keplerFn_continuous e).surjective
  · apply tendsto_atTop_mono (fun x => show x - e ≤ keplerFn e x by
      unfold keplerFn; nlinarith [sin_le_one x])
    exact tendsto_atTop_add_const_right _ _ tendsto_id
  · apply tendsto_atBot_mono (fun x => show keplerFn e x ≤ x + e by
      unfold keplerFn; nlinarith [neg_one_le_sin x])
    exact tendsto_atBot_add_const_right _ _ tendsto_id

/-- **Spec `kepler-equation-orbit-position`, well-posedness.** For `0 ≤ ecc < 1` and every
mean anomaly `M`, the equation `x - ecc*sin(x) - M = 0` has exactly one real root. -/
theorem kepler_eq_existsUnique {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (M : ℝ) :
    ∃! x, x - e * sin x - M = 0 := by
  obtain ⟨x, hx⟩ := keplerFn_surjective he0 M
  refine ⟨x, by unfold keplerFn at hx; linarith, fun y hy => ?_⟩
  apply (keplerFn_strictMono he0 he1).injective
  unfold keplerFn at hx ⊢; linarith

/-- The eccentric anomaly `E = root(x - ecc*sin(x) - M, x, M)` (for `ecc < 0` a junk value). -/
def keplerAnomaly (e M : ℝ) : ℝ :=
  if h : 0 ≤ e then Classical.choose (keplerFn_surjective h M) else M

/-- For `e ≥ 0`, the eccentric anomaly solves Kepler's equation `E − e sin E − M = 0`. -/
theorem keplerAnomaly_spec {e : ℝ} (he0 : 0 ≤ e) (M : ℝ) :
    keplerAnomaly e M - e * sin (keplerAnomaly e M) - M = 0 := by
  unfold keplerAnomaly
  rw [dite_eq_left he0]
  have := Classical.choose_spec (keplerFn_surjective he0 M)
  unfold keplerFn at this
  exact sub_eq_zero.mpr this

/-- `|E − M| ≤ ecc`. -/
theorem keplerAnomaly_sub_le {e : ℝ} (he0 : 0 ≤ e) (M : ℝ) : |keplerAnomaly e M - M| ≤ e := by
  have h := keplerAnomaly_spec he0 M
  have : keplerAnomaly e M - M = e * sin (keplerAnomaly e M) := by linarith
  rw [this, abs_mul, abs_of_nonneg he0]
  exact mul_le_of_le_one_right he0 (abs_sin_le_one _)

/-- **Spec `kepler-equation-orbit-position`, limit "circular orbit"**: `E → M` as
`ecc → 0⁺`. -/
theorem keplerAnomaly_circular_limit (M : ℝ) :
    Tendsto (fun e => keplerAnomaly e M) (𝓝[≥] 0) (𝓝 M) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨ε, hε, fun e he hd => ?_⟩
  rw [Real.dist_eq]
  have he0 : (0:ℝ) ≤ e := he
  rw [Real.dist_eq, sub_zero, abs_of_nonneg he0] at hd
  exact lt_of_le_of_lt (keplerAnomaly_sub_le he0 M) hd

/-- **Spec `kepler-equation-orbit-position`, limit "small eccentricity"**: `M + ecc*sin(M)` is
the first-order approximation, `(E − (M + ecc sin M))/ecc → 0` as `ecc → 0⁺`. -/
theorem keplerAnomaly_small_ecc (M : ℝ) :
    Tendsto (fun e => (keplerAnomaly e M - (M + e * sin M)) / e) (𝓝[>] 0) (𝓝 0) := by
  have hE : Tendsto (fun e => keplerAnomaly e M) (𝓝[>] 0) (𝓝 M) :=
    (keplerAnomaly_circular_limit M).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have : Tendsto (fun e => sin (keplerAnomaly e M) - sin M) (𝓝[>] 0) (𝓝 (sin M - sin M)) :=
    ((continuous_sin.tendsto M).comp hE).sub tendsto_const_nhds
  rw [sub_self] at this
  apply this.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have he' : (0:ℝ) < e := he
  have h := keplerAnomaly_spec he'.le M
  field_simp
  linarith

end Stoodfast.Fields.Mechanics

end

#print axioms Stoodfast.Fields.Mechanics.kepler_spec
#print axioms Stoodfast.Fields.Mechanics.kepler_orbit_exists
#print axioms Stoodfast.Fields.Mechanics.kepler_spec_light_body
#print axioms Stoodfast.Fields.Mechanics.gravity_with_altitude_spec
#print axioms Stoodfast.Fields.Mechanics.gravity_low_altitude_spec
#print axioms Stoodfast.Fields.Mechanics.gravity_far_field_spec
#print axioms Stoodfast.Fields.Mechanics.kepler_eq_existsUnique
#print axioms Stoodfast.Fields.Mechanics.keplerAnomaly_circular_limit
#print axioms Stoodfast.Fields.Mechanics.keplerAnomaly_small_ecc
