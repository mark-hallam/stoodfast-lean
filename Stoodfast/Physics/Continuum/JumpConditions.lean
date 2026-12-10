/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Dimension

/-!
# Physics layer · continuum mechanics · one-dimensional conservation laws between two stations

**The model.** For steady one-dimensional flow of a calorically perfect gas through a control
volume between station 1 and station 2 (no area change), conservation of mass, momentum and
energy read

* mass: `ρ₁ u₁ = ρ₂ u₂ = m`, i.e. `u = m v` with specific volume `v = 1/ρ`;
* momentum (no wall friction): `p₁ + m² v₁ = p₂ + m² v₂`;
* energy (adiabatic): `h₁ + u₁²/2 = h₂ + u₂²/2` with `h = γ/(γ − 1) · p v`.

These are the Rankine–Hugoniot conditions when stations 1 and 2 straddle a normal shock; mass and
momentum alone (heat added, so no energy balance) describe Rayleigh flow. The speed of sound is
`a² = γ p v` and `M² = u²/a²`. Sources: J. D. Anderson, *Modern Compressible Flow*, 3rd ed.
(McGraw-Hill, 2003), §3.2 (integral forms; eqs. 3.1–3.3), §3.6 (normal shock relations;
eq. 3.57) and §3.8 (Rayleigh flow; equation numbers to check); H. W. Liepmann and A. Roshko,
*Elements of Gasdynamics* (Wiley, 1957), §2.7–2.8 (to check); L. D. Landau and
E. M. Lifshitz, *Fluid Mechanics*, 2nd ed. (1987), §85 and §89.

## Main results

* `normalShock_pressureRatio` (main theorem): if the three conservation laws hold and the
  state actually changes (`v₂ ≠ v₁`), then `p₂/p₁ = 1 + 2γ/(γ + 1) · (M₁² − 1)` with
  `M₁² = u₁²/(γ p₁ v₁)`.
* `rayleigh_pressure`: mass and momentum alone give `p₁ (1 + γ M₁²) = p₂ (1 + γ M₂²)`.
* `rayleigh_temperatureRatio`: with `p v = R T` they give
  `T₁/T₂ = M₁² (1 + γ M₂²)² / (M₂² (1 + γ M₁²)²)`.

## Assumptions

The conservation laws (definitions); perfect gas; `γ > 1`; positive pressures and volumes.

## Not proved

The entropy condition selecting compression shocks (`M₁ ≥ 1`); viscous shock structure.
-/

noncomputable section

namespace Stoodfast.Physics.Continuum

open Real

/-- The three Rankine–Hugoniot conservation laws between states `(p₁, v₁, u₁)` and
`(p₂, v₂, u₂)` with mass flux `m` (Anderson, *Modern Compressible Flow*, §3.2 and §3.6). -/
structure RankineHugoniot (γ m p₁ v₁ u₁ p₂ v₂ u₂ : ℝ) : Prop where
  /-- Mass flux at station 1: `u₁ = m v₁`. -/
  mass₁ : u₁ = m * v₁
  /-- Mass flux at station 2: `u₂ = m v₂`. -/
  mass₂ : u₂ = m * v₂
  /-- Momentum balance: `p₁ + m² v₁ = p₂ + m² v₂`. -/
  momentum : p₁ + m ^ 2 * v₁ = p₂ + m ^ 2 * v₂
  /-- Energy balance: `γ/(γ − 1) p₁ v₁ + u₁²/2 = γ/(γ − 1) p₂ v₂ + u₂²/2`. -/
  energy : γ / (γ - 1) * p₁ * v₁ + u₁ ^ 2 / 2 = γ / (γ - 1) * p₂ * v₂ + u₂ ^ 2 / 2

/-- **Main theorem (normal shock pressure ratio).** Across a discontinuity satisfying the
Rankine–Hugoniot conditions with `v₂ ≠ v₁`, `p₂ / p₁ = 1 + 2γ/(γ + 1) (M₁² − 1)`, where
`M₁² = u₁² / (γ p₁ v₁)`. -/
theorem normalShock_pressureRatio {γ m p₁ v₁ u₁ p₂ v₂ u₂ : ℝ} (hγ : 1 < γ) (hp : 0 < p₁)
    (h : RankineHugoniot γ m p₁ v₁ u₁ p₂ v₂ u₂) (hne : v₂ ≠ v₁) :
    p₂ / p₁ = 1 + 2 * γ / (γ + 1) * (u₁ ^ 2 / (γ * p₁ * v₁) - 1) := by
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hγ0 : γ ≠ 0 := by linarith
  have hγ2 : γ + 1 ≠ 0 := by linarith
  obtain ⟨h1, h2, hM, hE⟩ := h
  subst h1 h2
  have hE' : 2 * γ * (p₂ * v₂ - p₁ * v₁) + (γ - 1) * m ^ 2 * (v₂ ^ 2 - v₁ ^ 2) = 0 := by
    field_simp at hE
    linear_combination (-1) * hE
  have key : (v₁ - v₂) * (2 * (m ^ 2 * v₁ - γ * p₁) - (γ + 1) * (p₂ - p₁)) = 0 := by
    linear_combination hE' + (2 * γ * v₂ + (γ + 1) * (v₁ - v₂)) * hM
  have hδ : v₁ - v₂ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hk : 2 * (m ^ 2 * v₁ - γ * p₁) - (γ + 1) * (p₂ - p₁) = 0 :=
    (mul_eq_zero.1 key).resolve_left hδ
  have hp2 : p₂ = p₁ + 2 * (m ^ 2 * v₁ - γ * p₁) / (γ + 1) := by
    field_simp; linarith [hk]
  rw [div_eq_iff hp.ne', hp2]
  field_simp

/-- Mass and momentum conservation without the energy balance (Rayleigh flow: frictionless
constant-area flow with heat addition; Anderson, §3.8). -/
structure RayleighLine (m p₁ v₁ u₁ p₂ v₂ u₂ : ℝ) : Prop where
  /-- Mass flux at station 1: `u₁ = m v₁`. -/
  mass₁ : u₁ = m * v₁
  /-- Mass flux at station 2: `u₂ = m v₂`. -/
  mass₂ : u₂ = m * v₂
  /-- Momentum balance: `p₁ + m² v₁ = p₂ + m² v₂`. -/
  momentum : p₁ + m ^ 2 * v₁ = p₂ + m ^ 2 * v₂

/-- **Rayleigh line, pressure.** `p₁ (1 + γ M₁²) = p₂ (1 + γ M₂²)` with `M² = u²/(γ p v)`. -/
theorem rayleigh_pressure {γ m p₁ v₁ u₁ p₂ v₂ u₂ : ℝ} (hγ : 0 < γ) (hp₁ : 0 < p₁)
    (hp₂ : 0 < p₂) (h : RayleighLine m p₁ v₁ u₁ p₂ v₂ u₂) :
    p₁ * (1 + γ * (u₁ ^ 2 / (γ * p₁ * v₁))) = p₂ * (1 + γ * (u₂ ^ 2 / (γ * p₂ * v₂))) := by
  obtain ⟨h1, h2, hM⟩ := h
  subst h1 h2
  field_simp
  linear_combination hM

/-- **Rayleigh line, temperature ratio.** For a perfect gas `p v = R T`, mass and momentum
conservation give `T₁/T₂ = M₁² (1 + γ M₂²)² / (M₂² (1 + γ M₁²)²)`, where
`M_i² = u_i²/(γ R T_i)`. -/
theorem rayleigh_temperatureRatio {γ R m p₁ T₁ u₁ p₂ T₂ u₂ : ℝ} (hγ : 0 < γ) (hR : 0 < R)
    (hp₁ : 0 < p₁) (hT₁ : 0 < T₁) (hp₂ : 0 < p₂) (hT₂ : 0 < T₂) (hu₂ : u₂ ≠ 0)
    (h : RayleighLine m p₁ (R * T₁ / p₁) u₁ p₂ (R * T₂ / p₂) u₂) :
    T₁ / T₂ = (u₁ ^ 2 / (γ * R * T₁)) * (1 + γ * (u₂ ^ 2 / (γ * R * T₂))) ^ 2 /
      ((u₂ ^ 2 / (γ * R * T₂)) * (1 + γ * (u₁ ^ 2 / (γ * R * T₁))) ^ 2) := by
  have hP := rayleigh_pressure hγ hp₁ hp₂ h
  obtain ⟨h1, h2, _⟩ := h
  have hm : m ≠ 0 := by rintro rfl; rw [zero_mul] at h2; exact hu₂ h2
  -- `γ M² = m² v / p`, so `1 + γ M² = (p + m² v)/p`.
  have e1 : 1 + γ * (u₁ ^ 2 / (γ * R * T₁)) = 1 + γ * (u₁ ^ 2 / (γ * p₁ * (R * T₁ / p₁))) := by
    field_simp
  have e2 : 1 + γ * (u₂ ^ 2 / (γ * R * T₂)) = 1 + γ * (u₂ ^ 2 / (γ * p₂ * (R * T₂ / p₂))) := by
    field_simp
  rw [e1, e2]
  have hP1 : 1 + γ * (u₁ ^ 2 / (γ * p₁ * (R * T₁ / p₁))) =
      p₂ * (1 + γ * (u₂ ^ 2 / (γ * p₂ * (R * T₂ / p₂)))) / p₁ := by
    rw [← hP]; field_simp
  rw [hP1]
  subst h1 h2
  have hx : 0 < 1 + γ * ((m * (R * T₂ / p₂)) ^ 2 / (γ * p₂ * (R * T₂ / p₂))) := by positivity
  field_simp

end Stoodfast.Physics.Continuum

end

#print axioms Stoodfast.Physics.Continuum.normalShock_pressureRatio
#print axioms Stoodfast.Physics.Continuum.rayleigh_pressure
#print axioms Stoodfast.Physics.Continuum.rayleigh_temperatureRatio
