/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Constants

/-!
# Newton's second law on a line, and the simple harmonic oscillator

**What this file says.** A point mass `m` moving along a line under a force `F` obeys
Newton's second law `m · a = F`, where `a` is the acceleration (the rate of change of the
velocity `v`, which is the rate of change of the position `x`). For a spring (Hooke's law,
`F = −k x`) the motion is the simple harmonic oscillator

  `x(t) = x0 cos(ω t) + (v0/ω) sin(ω t)`,  `ω = √(k/m)`,

which repeats after the period `T = 2π √(m/k)` and conserves the energy
`E = m v²/2 + k x²/2`.

## Main definitions

The model (definitions, not axioms):
* `NewtonSecondLaw`: `m ẍ = F(t, x, ẋ)` as a predicate on a position, velocity and
  acceleration function (L. D. Landau and E. M. Lifshitz, *Mechanics*, 3rd ed., §5 (the
  equations of motion `m dv/dt = −∂U/∂r`); H. Goldstein, C. Poole, J. Safko, *Classical
  Mechanics*, 3rd ed., §1.1 (equation number to check)).
* `hookeForce`: `F = −k x` (Landau & Lifshitz, *Mechanics*, §21, free oscillations in one
  dimension).

## Main results

* `sho_solves`: the formula above obeys Newton's second law with Hooke's force for all time
  and has `x(0) = x0`, `v(0) = v0`.
* `sho_energy_conserved`: every solution of the oscillator equation keeps
  `m v²/2 + k x²/2` constant.
* `sho_unique`: any solution with the same initial position and velocity equals the formula
  for all time (proof by energy: the difference of two solutions has zero energy).
* `sho_periodic`: the formula repeats after `2π √(m/k)`.
* `sho_period_minimal`: a motion that is not identically at rest has no shorter positive
  period.
* `dim_newton`: mass × acceleration is a force.
* `dim_hooke`: Hooke's force `k x` is a force.
* `dim_sho_period`: `√(m/k)` is a time.
* `dim_sho_energy`: both terms of the energy, `m v²` and `k x²`, are energies.

## Assumptions

Real-number model; `m > 0`, `k > 0`; the motion is defined for all time.

## Not proved

Newton's law itself (it is the definition of the model); motion in more than
one dimension (see `TwoBody.lean` for planar circular orbits); damping or driving (see
`DrivenOscillator.lean`).
-/

noncomputable section

namespace Stoodfast.Physics.Mechanics

open Real Set Filter Topology

/-! ## Definitions -/

/-- **Newton's second law** for a point mass `m` on a line: on the set of times `S`, `v` is
the derivative of the position `x`, `a` is the derivative of `v`, and
`m · a(t) = F(t, x(t), v(t))`.
(Landau & Lifshitz, *Mechanics*, 3rd ed., §5; Goldstein, Poole & Safko, *Classical
Mechanics*, 3rd ed., §1.1, `F = dp/dt` with constant mass; equation number to check.) -/
def NewtonSecondLaw (m : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (x v a : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, HasDerivAt x (v t) t ∧ HasDerivAt v (a t) t ∧ m * a t = F t (x t) (v t)

/-- Hooke's law for a spring of stiffness `k`: restoring force `F = −k x`, independent of time
and velocity. (Landau & Lifshitz, *Mechanics*, §21, eq. (21.2) `F = −kx`; number to check.) -/
def hookeForce (k : ℝ) : ℝ → ℝ → ℝ → ℝ := fun _ x _ => -(k * x)

/-- Natural angular frequency of the oscillator, `ω = √(k/m)`
(Landau & Lifshitz, *Mechanics*, §21, eq. (21.6); number to check). -/
def shoOmega (m k : ℝ) : ℝ := √(k / m)

/-- Position of the simple harmonic oscillator started at `x0` with velocity `v0`:
`x(t) = x0 cos(ω t) + (v0/ω) sin(ω t)` (Landau & Lifshitz, *Mechanics*, §21, eq. (21.7) in
the form `c₁ cos ωt + c₂ sin ωt`; number to check). -/
def shoPosition (m k x0 v0 : ℝ) (t : ℝ) : ℝ :=
  x0 * cos (shoOmega m k * t) + v0 / shoOmega m k * sin (shoOmega m k * t)

/-- Velocity of the oscillator, the time derivative of `shoPosition`. -/
def shoVelocity (m k x0 v0 : ℝ) (t : ℝ) : ℝ :=
  -(x0 * shoOmega m k) * sin (shoOmega m k * t) + v0 * cos (shoOmega m k * t)

/-- Acceleration of the oscillator, `a = −ω² x`. -/
def shoAcceleration (m k x0 v0 : ℝ) (t : ℝ) : ℝ :=
  -(shoOmega m k ^ 2) * shoPosition m k x0 v0 t

/-- Mechanical energy of the oscillator, kinetic plus elastic: `E = m v²/2 + k x²/2`
(Landau & Lifshitz, *Mechanics*, §21, eq. (21.9); number to check). -/
def shoEnergy (m k x v : ℝ) : ℝ := m * v ^ 2 / 2 + k * x ^ 2 / 2

/-- Period of the oscillator, `T = 2π √(m/k)` (Landau & Lifshitz, *Mechanics*, §21;
Goldstein, Poole & Safko, 3rd ed., §6 on small oscillations, to check). -/
def shoPeriod (m k : ℝ) : ℝ := 2 * π * √(m / k)

/-! ## Basic facts -/

/-- The angular frequency `ω = √(k/m)` is positive for `m, k > 0`. -/
theorem shoOmega_pos {m k : ℝ} (hm : 0 < m) (hk : 0 < k) : 0 < shoOmega m k :=
  sqrt_pos.2 (div_pos hk hm)

/-- `ω² = k/m` for `m, k > 0`. -/
theorem shoOmega_sq {m k : ℝ} (hm : 0 < m) (hk : 0 < k) : shoOmega m k ^ 2 = k / m :=
  sq_sqrt (div_pos hk hm).le

/-- `ω · T = 2π`: the period is one full turn of the phase. -/
theorem shoOmega_mul_period {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    shoOmega m k * shoPeriod m k = 2 * π := by
  have h : √(k / m) * √(m / k) = 1 := by
    rw [← sqrt_mul (div_pos hk hm).le]
    have : k / m * (m / k) = 1 := by field_simp
    rw [this, sqrt_one]
  unfold shoOmega shoPeriod
  calc √(k / m) * (2 * π * √(m / k)) = 2 * π * (√(k / m) * √(m / k)) := by ring
    _ = 2 * π := by rw [h, mul_one]

/-- Derivative of `A cos(ω t) + B sin(ω t)`. -/
theorem hasDerivAt_cos_sin (ω A B t : ℝ) :
    HasDerivAt (fun s => A * cos (ω * s) + B * sin (ω * s))
      (-(A * ω) * sin (ω * t) + B * ω * cos (ω * t)) t := by
  have hlin : HasDerivAt (fun s => ω * s) ω t := by
    simpa using (hasDerivAt_id' t).const_mul ω
  have h1 := ((hasDerivAt_cos (ω * t)).comp t hlin).const_mul A
  have h2 := ((hasDerivAt_sin (ω * t)).comp t hlin).const_mul B
  have h := (h1.add h2).congr_deriv (show A * (-sin (ω * t) * ω) + B * (cos (ω * t) * ω) =
    -(A * ω) * sin (ω * t) + B * ω * cos (ω * t) by ring)
  exact h

/-- The derivative of the oscillator position formula is the velocity formula (`ω ≠ 0`). -/
theorem shoPosition_hasDerivAt (m k x0 v0 t : ℝ) (hω : shoOmega m k ≠ 0) :
    HasDerivAt (shoPosition m k x0 v0) (shoVelocity m k x0 v0 t) t := by
  have h := hasDerivAt_cos_sin (shoOmega m k) x0 (v0 / shoOmega m k) t
  have e : shoVelocity m k x0 v0 t = -(x0 * shoOmega m k) * sin (shoOmega m k * t) +
      v0 / shoOmega m k * shoOmega m k * cos (shoOmega m k * t) := by
    unfold shoVelocity; field_simp
  rw [e]; exact h

/-- The derivative of the oscillator velocity formula is the acceleration formula. -/
theorem shoVelocity_hasDerivAt (m k x0 v0 t : ℝ) :
    HasDerivAt (shoVelocity m k x0 v0) (shoAcceleration m k x0 v0 t) t := by
  have h := hasDerivAt_cos_sin (shoOmega m k) v0 (-(x0 * shoOmega m k)) t
  have e : shoAcceleration m k x0 v0 t = -(v0 * shoOmega m k) * sin (shoOmega m k * t) +
      -(x0 * shoOmega m k) * shoOmega m k * cos (shoOmega m k * t) := by
    unfold shoAcceleration shoPosition
    by_cases hω : shoOmega m k = 0
    · simp [hω]
    · field_simp; ring
  have hf : shoVelocity m k x0 v0 = fun s => v0 * cos (shoOmega m k * s) +
      -(x0 * shoOmega m k) * sin (shoOmega m k * s) := by
    funext s; unfold shoVelocity; ring
  rw [e, hf]; exact h

/-! ## Existence -/

/-- **Existence.** For `m, k > 0` the formula `x0 cos ωt + (v0/ω) sin ωt` with `ω = √(k/m)`
obeys Newton's second law with Hooke's force `−k x` at every time, and starts at position
`x0` with velocity `v0`. -/
theorem sho_solves {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (x0 v0 : ℝ) :
    NewtonSecondLaw m (hookeForce k) (shoPosition m k x0 v0) (shoVelocity m k x0 v0)
        (shoAcceleration m k x0 v0) univ ∧
      shoPosition m k x0 v0 0 = x0 ∧ shoVelocity m k x0 v0 0 = v0 := by
  have hω := (shoOmega_pos hm hk).ne'
  refine ⟨fun t _ => ⟨shoPosition_hasDerivAt m k x0 v0 t hω,
    shoVelocity_hasDerivAt m k x0 v0 t, ?_⟩, by simp [shoPosition], by simp [shoVelocity]⟩
  unfold shoAcceleration hookeForce
  rw [shoOmega_sq hm hk]
  field_simp

/-! ## Energy conservation -/

/-- **Energy conservation.** Along any motion obeying Newton's second law with Hooke's force
for all time, the energy `m v²/2 + k x²/2` never changes. -/
theorem sho_energy_conserved {m k : ℝ} {x v a : ℝ → ℝ}
    (h : NewtonSecondLaw m (hookeForce k) x v a univ) (s t : ℝ) :
    shoEnergy m k (x s) (v s) = shoEnergy m k (x t) (v t) := by
  have hd : ∀ u, HasDerivAt (fun u => shoEnergy m k (x u) (v u)) 0 u := by
    intro u
    obtain ⟨hx, hv, hF⟩ := h u (mem_univ u)
    simp only [hookeForce] at hF
    have hd := (((hv.pow 2).const_mul m).div_const 2).add (((hx.pow 2).const_mul k).div_const 2)
    refine hd.congr_deriv ?_
    norm_num
    linear_combination v u * hF
  exact is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) s t

/-! ## Uniqueness -/

/-- The difference of two solutions is again a solution (the equation is linear). -/
theorem sho_sub {m k : ℝ} {x v a y w b : ℝ → ℝ}
    (hx : NewtonSecondLaw m (hookeForce k) x v a univ)
    (hy : NewtonSecondLaw m (hookeForce k) y w b univ) :
    NewtonSecondLaw m (hookeForce k) (fun t => x t - y t) (fun t => v t - w t)
      (fun t => a t - b t) univ := by
  intro t ht
  obtain ⟨h1, h2, h3⟩ := hx t ht
  obtain ⟨g1, g2, g3⟩ := hy t ht
  refine ⟨h1.sub g1, h2.sub g2, ?_⟩
  simp only [hookeForce] at h3 g3 ⊢
  linear_combination h3 - g3

/-- **Uniqueness.** For `m, k > 0`, a motion obeying Newton's second law with Hooke's force
for all time, started at `x0` with velocity `v0`, is exactly the harmonic formula: position
and velocity agree at every time. -/
theorem sho_unique {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {x v a : ℝ → ℝ} {x0 v0 : ℝ}
    (h : NewtonSecondLaw m (hookeForce k) x v a univ) (hx0 : x 0 = x0) (hv0 : v 0 = v0) (t : ℝ) :
    x t = shoPosition m k x0 v0 t ∧ v t = shoVelocity m k x0 v0 t := by
  obtain ⟨hs, hs0, hs1⟩ := sho_solves hm hk x0 v0
  have hE := sho_energy_conserved (sho_sub h hs) t 0
  simp only [shoEnergy, hx0, hv0, hs0, hs1, sub_self] at hE
  have h1 : 0 ≤ m * (v t - shoVelocity m k x0 v0 t) ^ 2 / 2 := by positivity
  have h2 : 0 ≤ k * (x t - shoPosition m k x0 v0 t) ^ 2 / 2 := by positivity
  have e1 : m * (v t - shoVelocity m k x0 v0 t) ^ 2 / 2 = 0 := by nlinarith
  have e2 : k * (x t - shoPosition m k x0 v0 t) ^ 2 / 2 = 0 := by nlinarith
  have e1' : (v t - shoVelocity m k x0 v0 t) ^ 2 = 0 := by
    rcases mul_eq_zero.1 (div_eq_zero_iff.1 e1 |>.resolve_right (by norm_num)) with h | h
    · exact absurd h hm.ne'
    · exact h
  have e2' : (x t - shoPosition m k x0 v0 t) ^ 2 = 0 := by
    rcases mul_eq_zero.1 (div_eq_zero_iff.1 e2 |>.resolve_right (by norm_num)) with h | h
    · exact absurd h hk.ne'
    · exact h
  exact ⟨sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 e2'),
    sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 e1')⟩

/-! ## The period -/

/-- **Periodicity.** The harmonic motion repeats after `T = 2π √(m/k)`. -/
theorem sho_periodic {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (x0 v0 : ℝ) :
    Function.Periodic (shoPosition m k x0 v0) (shoPeriod m k) := by
  intro t
  unfold shoPosition
  rw [mul_add, shoOmega_mul_period hm hk, cos_add_two_pi, sin_add_two_pi]

/-- **The period is the shortest one.** If the motion is not identically at rest
(`x0 ≠ 0` or `v0 ≠ 0`) and both position and velocity repeat after a time `T > 0`, then
`T ≥ 2π √(m/k)`. -/
theorem sho_period_minimal {m k : ℝ} (hm : 0 < m) (hk : 0 < k) {x0 v0 T : ℝ}
    (hne : x0 ≠ 0 ∨ v0 ≠ 0) (hT : 0 < T)
    (hx : shoPosition m k x0 v0 T = shoPosition m k x0 v0 0)
    (hv : shoVelocity m k x0 v0 T = shoVelocity m k x0 v0 0) : shoPeriod m k ≤ T := by
  have hω := shoOmega_pos hm hk
  set ω := shoOmega m k with hωdef
  simp only [shoPosition, shoVelocity, mul_zero, cos_zero, sin_zero, mul_one, add_zero,
    zero_add] at hx hv
  rw [← hωdef] at hx hv
  -- combine the two equations to get `cos(ωT) = 1`
  have hpos : 0 < x0 ^ 2 * ω ^ 2 + v0 ^ 2 := by
    rcases hne with h | h
    · have : 0 < x0 ^ 2 * ω ^ 2 := by positivity
      nlinarith [sq_nonneg v0]
    · have : 0 < v0 ^ 2 := by positivity
      nlinarith [mul_nonneg (sq_nonneg x0) (sq_nonneg ω)]
  have hx' : x0 * ω * cos (ω * T) + v0 * sin (ω * T) = x0 * ω := by
    have e : v0 / ω * ω = v0 := div_mul_cancel₀ v0 hω.ne'
    linear_combination ω * hx - sin (ω * T) * e
  have hc : (x0 ^ 2 * ω ^ 2 + v0 ^ 2) * (cos (ω * T) - 1) = 0 := by
    linear_combination (x0 * ω) * hx' + v0 * hv
  have hcos : cos (ω * T) = 1 := by
    rcases mul_eq_zero.1 hc with h | h
    · exact absurd h hpos.ne'
    · linarith
  obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 hcos
  have hωT : 0 < ω * T := mul_pos hω hT
  have hn1 : (1 : ℤ) ≤ n := by
    by_contra hlt
    have : (n : ℝ) ≤ 0 := by
      exact_mod_cast (not_le.1 hlt |> Int.lt_add_one_iff.1 |> fun h => by omega : n ≤ 0)
    nlinarith [pi_pos]
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h2 : 2 * π ≤ ω * T := by nlinarith [pi_pos]
  rw [← shoOmega_mul_period hm hk, ← hωdef] at h2
  exact le_of_mul_le_mul_left h2 hω

/-! ## Units -/

open Stoodfast.Dim

/-- Dimension of a spring stiffness, N m⁻¹ = kg s⁻². -/
abbrev stiffness : Dim := force / L

/-- Newton's second law is dimensionally consistent: mass × acceleration is a force. -/
theorem dim_newton : M * acceleration = force := by dim_eq

/-- Hooke's force `k x` is a force. -/
theorem dim_hooke : stiffness * L = force := by dim_eq

/-- `√(m/k)` is a time, so `2π √(m/k)` is a period. -/
theorem dim_sho_period : (M / stiffness).qpow (1 / 2) = T := by dim_eq

/-- Both terms of the energy, `m v²` and `k x²`, are energies. -/
theorem dim_sho_energy :
    M * velocity ^ (2 : ℤ) = energy ∧ stiffness * L ^ (2 : ℤ) = energy := by
  constructor <;> dim_eq

end Stoodfast.Physics.Mechanics

end

#print axioms Stoodfast.Physics.Mechanics.sho_solves
#print axioms Stoodfast.Physics.Mechanics.sho_energy_conserved
#print axioms Stoodfast.Physics.Mechanics.sho_unique
#print axioms Stoodfast.Physics.Mechanics.sho_periodic
#print axioms Stoodfast.Physics.Mechanics.sho_period_minimal
#print axioms Stoodfast.Physics.Mechanics.dim_sho_period
