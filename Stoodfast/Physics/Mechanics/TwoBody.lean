/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Mechanics.Newton

/-!
# Two bodies under an inverse-square attraction: circular orbits, Kepler's third law

**What this file says.** Two point masses `m₁`, `m₂` attract each other with a force of
magnitude `K / d²` along the line joining them (`d` their distance). For gravity
`K = G m₁ m₂` (Newton); for a nucleus of charge `Z e` and an electron
`K = Z e² / (4π ε₀)` (Coulomb). We look for motions in which both bodies go round circles
in a plane with the same angular speed `ω`, on opposite sides of the origin:

  body 1: `(r₁ cos ωt, r₁ sin ωt)`,  body 2: `(−r₂ cos ωt, −r₂ sin ωt)`.

## Main definitions

The model (definitions, not axioms):
* `TwoBodyLaw`: each of the four coordinates obeys
Newton's second law (`NewtonSecondLaw`, from `Newton.lean`) with the inverse-square force
`∓ K (x₁ − x₂)/d³`, `∓ K (y₁ − y₂)/d³` (Newton, *Principia*, Book I, Prop. 57–60 for two
bodies; Landau & Lifshitz, *Mechanics*, 3rd ed., §13 (reduced mass) and §15 (Kepler
problem); Goldstein, Poole & Safko, *Classical Mechanics*, 3rd ed., §3.1 and §3.7, to check).
* `reducedMass`: `μ = m₁ m₂/(m₁ + m₂)`.
* `keplerPeriod`: `T = 2π √(a³/(G (M + m)))`.

## Main results

* `circular_twoBody_iff`: the circular motion obeys the two-body law iff the two radial
  balances `m₁ r₁ ω² = K/a²`, `m₂ r₂ ω² = K/a²` hold (`a = r₁ + r₂`).
* `balances_iff`: the radial balances hold iff the centre of mass is at rest at the origin
  (`m₁ r₁ = m₂ r₂`) and `ω² = K/(μ a³)` with the reduced mass `μ = m₁ m₂/(m₁ + m₂)`.
* `circular_twoBody_iff_kepler`: both directions together: for positive masses, `K > 0` and
  `r₁, r₂ > 0`, the circular motion obeys Newton's law iff `m₁ r₁ = m₂ r₂` and
  `ω² = K/(μ a³)`.
* `kepler_third_law_circular`: for gravity, the period `2π/|ω|` equals
  `2π √(a³/(G (M + m)))`.
* `kepler_light_body_limit`: that period tends to `2π √(a³/(G M))` as `m → 0⁺`.
* `circular_energy`: with the radial balances the energy is `−K/(2a)`.
* `circular_angular_momentum`: with the centre of mass at the origin the angular momentum is
  `μ a² ω`.
* `bohr_energy`: with Bohr's quantisation `μ a² ω = n h/(2π)`, the energy `−K/(2a)` equals
  `−2π² μ K²/(n² h²)`.
* `dim_kepler_period`: `√(a³/(G M))` is a time.
* `dim_newton_gravity`: `G m₁ m₂ / d²` is a force.

## Assumptions

Point masses; the force law is the inverse-square law; positive masses, `K > 0`,
`r₁, r₂ > 0`.

## Not proved

Elliptic orbits (for them the spec's `a` is the semi-major axis; here only
circles, where `a` is the separation); that these are the only orbits; stability.
-/

noncomputable section

namespace Stoodfast.Physics.Mechanics

open Real Set Filter Topology

/-- Distance between two points of the plane. -/
def sep (x1 y1 x2 y2 : ℝ) : ℝ := √((x1 - x2) ^ 2 + (y1 - y2) ^ 2)

/-- **Newton's law for two bodies under an inverse-square attraction** `K/d²`, coordinate by
coordinate: body 1 is pulled towards body 2 and body 2 towards body 1 (third law). -/
def TwoBodyLaw (m1 m2 K : ℝ) (x1 y1 x2 y2 vx1 vy1 vx2 vy2 ax1 ay1 ax2 ay2 : ℝ → ℝ) : Prop :=
  NewtonSecondLaw m1 (fun t _ _ => -(K * (x1 t - x2 t)) / sep (x1 t) (y1 t) (x2 t) (y2 t) ^ 3)
      x1 vx1 ax1 univ ∧
  NewtonSecondLaw m1 (fun t _ _ => -(K * (y1 t - y2 t)) / sep (x1 t) (y1 t) (x2 t) (y2 t) ^ 3)
      y1 vy1 ay1 univ ∧
  NewtonSecondLaw m2 (fun t _ _ => K * (x1 t - x2 t) / sep (x1 t) (y1 t) (x2 t) (y2 t) ^ 3)
      x2 vx2 ax2 univ ∧
  NewtonSecondLaw m2 (fun t _ _ => K * (y1 t - y2 t) / sep (x1 t) (y1 t) (x2 t) (y2 t) ^ 3)
      y2 vy2 ay2 univ

/-- Reduced mass `μ = m₁ m₂/(m₁ + m₂)` (Landau & Lifshitz, *Mechanics*, §13, eq. (13.4)). -/
def reducedMass (m1 m2 : ℝ) : ℝ := m1 * m2 / (m1 + m2)

/-- Derivative of `r cos(ω t)`. -/
theorem hasDerivAt_rcos (r ω t : ℝ) :
    HasDerivAt (fun s => r * cos (ω * s)) (-(r * ω) * sin (ω * t)) t := by
  have h := hasDerivAt_cos_sin ω r 0 t
  simp only [zero_mul, add_zero] at h
  exact h

/-- Derivative of `r sin(ω t)`. -/
theorem hasDerivAt_rsin (r ω t : ℝ) :
    HasDerivAt (fun s => r * sin (ω * s)) (r * ω * cos (ω * t)) t := by
  have h := hasDerivAt_cos_sin ω 0 r t
  simp only [zero_mul, zero_add, neg_zero] at h
  exact h

/-- On the circular motion, the two bodies are always the distance `r₁ + r₂` apart. -/
theorem sep_circular (r1 r2 ω t : ℝ) (h1 : 0 ≤ r1) (h2 : 0 ≤ r2) :
    sep (r1 * cos (ω * t)) (r1 * sin (ω * t)) (-r2 * cos (ω * t)) (-r2 * sin (ω * t)) =
      r1 + r2 := by
  unfold sep
  have : (r1 * cos (ω * t) - -r2 * cos (ω * t)) ^ 2 + (r1 * sin (ω * t) - -r2 * sin (ω * t)) ^ 2
      = (r1 + r2) ^ 2 := by
    have := sin_sq_add_cos_sq (ω * t)
    linear_combination (r1 + r2) ^ 2 * this
  rw [this, sqrt_sq (by linarith)]

/-- The circular two-body motion with radii `r₁, r₂` and angular speed `ω` satisfies the
two-body law iff the two radial balances `m₁ r₁ ω² = K/a²`, `m₂ r₂ ω² = K/a²` hold
(`a = r₁ + r₂ > 0`). -/
theorem circular_twoBody_iff {m1 m2 K r1 r2 ω : ℝ} (h1 : 0 ≤ r1) (h2 : 0 ≤ r2)
    (ha : 0 < r1 + r2) :
    TwoBodyLaw m1 m2 K
      (fun t => r1 * cos (ω * t)) (fun t => r1 * sin (ω * t))
      (fun t => -r2 * cos (ω * t)) (fun t => -r2 * sin (ω * t))
      (fun t => -(r1 * ω) * sin (ω * t)) (fun t => r1 * ω * cos (ω * t))
      (fun t => -(-r2 * ω) * sin (ω * t)) (fun t => -r2 * ω * cos (ω * t))
      (fun t => -(r1 * ω * ω) * cos (ω * t)) (fun t => -(r1 * ω) * ω * sin (ω * t))
      (fun t => -(-r2 * ω * ω) * cos (ω * t)) (fun t => -(-r2 * ω) * ω * sin (ω * t)) ↔
    (m1 * r1 * ω ^ 2 = K / (r1 + r2) ^ 2 ∧ m2 * r2 * ω ^ 2 = K / (r1 + r2) ^ 2) := by
  have ha' : (r1 + r2) ≠ 0 := ha.ne'
  constructor
  · rintro ⟨hx1, -, hx2, -⟩
    obtain ⟨-, -, e1⟩ := hx1 0 (mem_univ _)
    obtain ⟨-, -, e2⟩ := hx2 0 (mem_univ _)
    simp only [] at e1 e2
    rw [sep_circular r1 r2 ω 0 h1 h2] at e1 e2
    simp only [mul_zero, cos_zero, mul_one] at e1 e2
    constructor
    · field_simp at e1
      rw [eq_div_iff (pow_ne_zero 2 ha')]; apply mul_right_cancel₀ ha'; linear_combination -e1
    · field_simp at e2
      rw [eq_div_iff (pow_ne_zero 2 ha')]; apply mul_right_cancel₀ ha'; linear_combination e2
  · rintro ⟨b1, b2⟩
    have hK1 : K = m1 * r1 * ω ^ 2 * (r1 + r2) ^ 2 := by
      rw [b1]; field_simp
    have hK2 : K = m2 * r2 * ω ^ 2 * (r1 + r2) ^ 2 := by
      rw [b2]; field_simp
    refine ⟨fun t _ => ⟨hasDerivAt_rcos r1 ω t, ?_, ?_⟩,
      fun t _ => ⟨hasDerivAt_rsin r1 ω t, ?_, ?_⟩,
      fun t _ => ⟨hasDerivAt_rcos (-r2) ω t, ?_, ?_⟩,
      fun t _ => ⟨hasDerivAt_rsin (-r2) ω t, ?_, ?_⟩⟩
    · have h := hasDerivAt_cos_sin ω 0 (-(r1 * ω)) t
      simp only [zero_mul, zero_add, neg_zero] at h
      convert h using 1
      ring
    · show _ = _
      simp only [sep_circular r1 r2 ω t h1 h2]
      rw [hK1]; field_simp; ring
    · have h := hasDerivAt_cos_sin ω (r1 * ω) 0 t
      simp only [zero_mul, add_zero] at h
      convert h using 1
      ring
    · show _ = _
      simp only [sep_circular r1 r2 ω t h1 h2]
      rw [hK1]; field_simp; ring
    · have h := hasDerivAt_cos_sin ω 0 (-(-r2 * ω)) t
      simp only [zero_mul, zero_add, neg_zero] at h
      convert h using 1
      ring
    · show _ = _
      simp only [sep_circular r1 r2 ω t h1 h2]
      rw [hK2]; field_simp; ring
    · have h := hasDerivAt_cos_sin ω (-r2 * ω) 0 t
      simp only [zero_mul, add_zero] at h
      convert h using 1
      ring
    · show _ = _
      simp only [sep_circular r1 r2 ω t h1 h2]
      rw [hK2]; field_simp; ring

/-! ## Consequences of the radial balances -/

/-- The two radial balances hold iff the centre of mass is at the origin (`m₁ r₁ = m₂ r₂`)
and `ω² = K/(μ a³)` with the reduced mass `μ` and the separation `a = r₁ + r₂`. -/
theorem balances_iff {m1 m2 K r1 r2 ω : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hK : 0 < K)
    (h1 : 0 < r1) (h2 : 0 < r2) :
    (m1 * r1 * ω ^ 2 = K / (r1 + r2) ^ 2 ∧ m2 * r2 * ω ^ 2 = K / (r1 + r2) ^ 2) ↔
      (m1 * r1 = m2 * r2 ∧ ω ^ 2 = K / (reducedMass m1 m2 * (r1 + r2) ^ 3)) := by
  have ha : 0 < r1 + r2 := by linarith
  unfold reducedMass
  constructor
  · rintro ⟨b1, b2⟩
    have hKa : 0 < K / (r1 + r2) ^ 2 := by positivity
    have hω : ω ^ 2 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at b1; linarith
    have hc : m1 * r1 = m2 * r2 := mul_right_cancel₀ hω (by rw [b1, b2])
    refine ⟨hc, ?_⟩
    have hr1 : r1 * (m1 + m2) = m2 * (r1 + r2) := by linear_combination hc
    have b1' : m1 * r1 * ω ^ 2 * (r1 + r2) ^ 2 = K := by rw [b1]; field_simp
    have key : ω ^ 2 * (m1 * m2 * (r1 + r2) ^ 3) = K * (m1 + m2) := by
      linear_combination (m1 + m2) * b1' - m1 * ω ^ 2 * (r1 + r2) ^ 2 * hr1
    rw [eq_div_iff (by positivity)]
    field_simp
    linear_combination key
  · rintro ⟨hc, hω⟩
    have hr1 : r1 = m2 * (r1 + r2) / (m1 + m2) := by
      field_simp; linear_combination hc
    have hr2 : r2 = m1 * (r1 + r2) / (m1 + m2) := by
      field_simp; linear_combination -hc
    constructor
    · rw [hω]; nth_rewrite 1 [hr1]; field_simp
    · rw [hω]; nth_rewrite 1 [hr2]; field_simp

/-- **Circular two-body orbits, both directions.** For positive masses, `K > 0` and positive
radii, the circular motion obeys Newton's law with the inverse-square attraction iff the
centre of mass is at the origin and `ω² = K/(μ a³)`. -/
theorem circular_twoBody_iff_kepler {m1 m2 K r1 r2 ω : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2)
    (hK : 0 < K) (h1 : 0 < r1) (h2 : 0 < r2) :
    TwoBodyLaw m1 m2 K
      (fun t => r1 * cos (ω * t)) (fun t => r1 * sin (ω * t))
      (fun t => -r2 * cos (ω * t)) (fun t => -r2 * sin (ω * t))
      (fun t => -(r1 * ω) * sin (ω * t)) (fun t => r1 * ω * cos (ω * t))
      (fun t => -(-r2 * ω) * sin (ω * t)) (fun t => -r2 * ω * cos (ω * t))
      (fun t => -(r1 * ω * ω) * cos (ω * t)) (fun t => -(r1 * ω) * ω * sin (ω * t))
      (fun t => -(-r2 * ω * ω) * cos (ω * t)) (fun t => -(-r2 * ω) * ω * sin (ω * t)) ↔
    (m1 * r1 = m2 * r2 ∧ ω ^ 2 = K / (reducedMass m1 m2 * (r1 + r2) ^ 3)) :=
  (circular_twoBody_iff h1.le h2.le (by linarith)).trans (balances_iff hm1 hm2 hK h1 h2)

/-- Kepler's period `T = 2π √(a³/(G (M + m)))` (Kepler, *Harmonices Mundi* (1619), third law;
Newton's form with the sum of the masses: *Principia*, Book I, Prop. 59; Landau & Lifshitz,
*Mechanics*, §15, eq. (15.11) for the semi-major axis `a`, to check). -/
def keplerPeriod (G M m a : ℝ) : ℝ := 2 * π * √(a ^ 3 / (G * (M + m)))

/-- **Kepler's third law for circular orbits, derived.** If two bodies of masses `M`, `m`
attracting by Newtonian gravity (`K = G M m`) move on the circles above with angular speed
`ω`, then their period `2π/|ω|` is `2π √(a³/(G (M + m)))` with `a = r₁ + r₂`. -/
theorem kepler_third_law_circular {G M m r1 r2 ω : ℝ} (hG : 0 < G) (hM : 0 < M) (hm : 0 < m)
    (h1 : 0 < r1) (h2 : 0 < r2)
    (h : TwoBodyLaw M m (G * M * m)
      (fun t => r1 * cos (ω * t)) (fun t => r1 * sin (ω * t))
      (fun t => -r2 * cos (ω * t)) (fun t => -r2 * sin (ω * t))
      (fun t => -(r1 * ω) * sin (ω * t)) (fun t => r1 * ω * cos (ω * t))
      (fun t => -(-r2 * ω) * sin (ω * t)) (fun t => -r2 * ω * cos (ω * t))
      (fun t => -(r1 * ω * ω) * cos (ω * t)) (fun t => -(r1 * ω) * ω * sin (ω * t))
      (fun t => -(-r2 * ω * ω) * cos (ω * t)) (fun t => -(-r2 * ω) * ω * sin (ω * t))) :
    2 * π / |ω| = keplerPeriod G M m (r1 + r2) := by
  obtain ⟨-, hω⟩ := (circular_twoBody_iff_kepler hM hm (by positivity) h1 h2).1 h
  have ha : 0 < r1 + r2 := by linarith
  have hω' : ω ^ 2 = G * (M + m) / (r1 + r2) ^ 3 := by
    rw [hω]; unfold reducedMass; field_simp
  have habs : |ω| = √(G * (M + m) / (r1 + r2) ^ 3) := by
    rw [← hω', sqrt_sq_eq_abs]
  unfold keplerPeriod
  rw [habs, div_eq_mul_inv, ← sqrt_inv, inv_div]

/-- **Light orbiting body.** As `m → 0⁺` the period tends to `2π √(a³/(G M))`. -/
theorem kepler_light_body_limit {G M a : ℝ} (hG : 0 < G) (hM : 0 < M) :
    Tendsto (fun m => keplerPeriod G M m a) (𝓝[>] 0) (𝓝 (2 * π * √(a ^ 3 / (G * M)))) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds
  have hc : ContinuousAt (fun m => keplerPeriod G M m a) 0 := by
    unfold keplerPeriod
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.sqrt
    apply ContinuousAt.div continuousAt_const
      (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
    change G * (M + 0) ≠ 0; rw [add_zero]; positivity
  simpa [keplerPeriod] using hc.tendsto

/-- **Energy of a circular two-body orbit.** With the radial balances, the kinetic energy
`m₁ (r₁ω)²/2 + m₂ (r₂ω)²/2` plus the potential energy `−K/a` equals `−K/(2a)`
(the virial relation; Landau & Lifshitz, *Mechanics*, §10, to check). -/
theorem circular_energy {m1 m2 K r1 r2 ω : ℝ} (ha : 0 < r1 + r2)
    (b1 : m1 * r1 * ω ^ 2 = K / (r1 + r2) ^ 2) (b2 : m2 * r2 * ω ^ 2 = K / (r1 + r2) ^ 2) :
    m1 * (r1 * ω) ^ 2 / 2 + m2 * (r2 * ω) ^ 2 / 2 - K / (r1 + r2) = -(K / (2 * (r1 + r2))) := by
  have e : m1 * (r1 * ω) ^ 2 + m2 * (r2 * ω) ^ 2 = K / (r1 + r2) := by
    have : m1 * (r1 * ω) ^ 2 + m2 * (r2 * ω) ^ 2 = (r1 + r2) * (K / (r1 + r2) ^ 2) := by
      linear_combination r1 * b1 + r2 * b2
    rw [this]; field_simp
  have : m1 * (r1 * ω) ^ 2 / 2 + m2 * (r2 * ω) ^ 2 / 2 = K / (r1 + r2) / 2 := by
    linear_combination e / 2
  rw [this]; field_simp; ring

/-- **Angular momentum of a circular two-body orbit.** With the centre of mass at the origin,
`m₁ r₁² ω + m₂ r₂² ω = μ a² ω` (reduced mass `μ`, separation `a`). -/
theorem circular_angular_momentum {m1 m2 r1 r2 ω : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2)
    (hc : m1 * r1 = m2 * r2) :
    m1 * r1 ^ 2 * ω + m2 * r2 ^ 2 * ω = reducedMass m1 m2 * (r1 + r2) ^ 2 * ω := by
  have hs : (m1 + m2) ≠ 0 := by positivity
  have hr1 : r1 = m2 * (r1 + r2) / (m1 + m2) := by field_simp; linear_combination hc
  have hr2 : r2 = m1 * (r1 + r2) / (m1 + m2) := by field_simp; linear_combination -hc
  unfold reducedMass
  set a := r1 + r2
  rw [hr1, hr2]; field_simp; ring

/-- **Bohr's quantisation applied to a circular inverse-square orbit.** If the angular
momentum `μ a² ω` equals `n h/(2π)` (Bohr's postulate, N. Bohr, Phil. Mag. 26, 1 (1913)),
`ω > 0`, and `ω² = K/(μ a³)`, then the energy `−K/(2a)` equals `−2π² μ K²/(n² h²)`. -/
theorem bohr_energy {μ K a ω h n : ℝ} (hμ : 0 < μ) (hK : 0 < K) (ha : 0 < a) (hh : 0 < h)
    (hn : 0 < n) (hω : ω ^ 2 = K / (μ * a ^ 3))
    (hL : μ * a ^ 2 * ω = n * h / (2 * π)) :
    -(K / (2 * a)) = -(2 * π ^ 2 * μ * K ^ 2 / (n ^ 2 * h ^ 2)) := by
  have hπ := pi_pos
  have hL' : μ * a ^ 2 * ω * (2 * π) = n * h := by rw [hL]; field_simp
  have hω' : ω = n * h / (2 * π * μ * a ^ 2) := by
    rw [eq_div_iff (by positivity)]; linear_combination hL'
  rw [hω'] at hω
  field_simp at hω
  -- hω : n² h² a³ μ ... = K (2π μ a²)² ... ; solve for a
  have ha' : a = n ^ 2 * h ^ 2 / (4 * π ^ 2 * μ * K) := by
    field_simp
    nlinarith [hω, pow_pos ha 3, pow_pos ha 4]
  rw [ha']; field_simp; ring

/-! ## Units -/

open Stoodfast.Dim in
/-- Dimension of the gravitational constant `G`, m³ kg⁻¹ s⁻². -/
abbrev dimG : Dim := L ^ (3 : ℤ) * M⁻¹ * T ^ (-2 : ℤ)

open Stoodfast.Dim in
/-- `√(a³/(G M))` is a time, so Kepler's period is dimensionally consistent. -/
theorem dim_kepler_period : (L ^ (3 : ℤ) / (dimG * M)).qpow (1 / 2) = T := by dim_eq

open Stoodfast.Dim in
/-- `G m₁ m₂ / d²` is a force. -/
theorem dim_newton_gravity : dimG * M * M / L ^ (2 : ℤ) = force := by dim_eq

end Stoodfast.Physics.Mechanics

#print axioms Stoodfast.Physics.Mechanics.circular_twoBody_iff_kepler
#print axioms Stoodfast.Physics.Mechanics.kepler_third_law_circular
#print axioms Stoodfast.Physics.Mechanics.kepler_light_body_limit
#print axioms Stoodfast.Physics.Mechanics.circular_energy
#print axioms Stoodfast.Physics.Mechanics.circular_angular_momentum
#print axioms Stoodfast.Physics.Mechanics.bohr_energy
#print axioms Stoodfast.Physics.Mechanics.dim_kepler_period
