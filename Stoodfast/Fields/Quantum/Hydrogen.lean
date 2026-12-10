/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Mechanics.TwoBody

/-!
# The hydrogen-like energy levels with the reduced mass (Bohr model)

**What this file says.** An electron (mass `m`) and a nucleus (mass `M`, charge `Z e`)
attract by Coulomb's law, `K/d²` with `K = Z e²/(4π ε₀)`. In the two-body circular motion of
`TwoBody.lean` (both bodies circling their centre of mass), impose Bohr's condition that the
angular momentum is `n h/(2π)`. Then the energy is

  `E_n = −(m M/(m + M)) Z² e⁴ / (8 ε₀² h² n²)`,

the spec `hydrogen`, with the reduced mass `μ = m M/(m + M)`.

## Main results

* `hydrogen_bohr`: the formula above, derived from Newton's laws for both bodies, the Coulomb
  force and Bohr's quantisation (N. Bohr, Phil. Mag. 26, 1 (1913); the reduced-mass
  correction: Landau & Lifshitz, *Quantum Mechanics*, §36, to check).
* `hydrogen_infinite_nuclear_mass`: as `M → ∞` the levels tend to
  `−m Z² e⁴/(8 ε₀² h² n²)` (spec limit "infinite nuclear mass").

## Assumptions

The Bohr model: circular orbits and the quantisation postulate `L = n h/(2π)`.

## Not proved

The Schrödinger-equation derivation of the same levels (the Coulomb problem
in quantum mechanics, with its separation of variables and Laguerre polynomials) is out of
reach here; that the Bohr model agrees with it is a known fact we do not prove.
-/

noncomputable section

namespace Stoodfast.Fields.Quantum

open Real Set Filter Topology Stoodfast.Physics.Mechanics

/-- The spec's levels, `-(m*M/(m + M))*Z^2*e^4/(8*eps0^2*h^2*n^2)`. -/
def hydrogenLevel (m M Z e ε0 h n : ℝ) : ℝ :=
  -(m * M / (m + M)) * Z ^ 2 * e ^ 4 / (8 * ε0 ^ 2 * h ^ 2 * n ^ 2)

-- The hypothesis `hω` is unused by the proof but kept: the statement is kept stable.
set_option linter.unusedVariables false in
/-- **Spec `hydrogen`, derived in the Bohr model.** Let the electron (`m`) and nucleus (`M`)
move on circles of radii `r₁`, `r₂` with angular speed `ω > 0` under the Coulomb attraction
`K = Z e²/(4π ε₀)` (both obey Newton's law, `TwoBodyLaw`), and let the total angular momentum
`m r₁² ω + M r₂² ω` equal `n h/(2π)`. Then the energy (kinetic plus `−K/a`) is the spec's
`E_n`. -/
theorem hydrogen_bohr {m M Z e ε0 h n r1 r2 ω : ℝ} (hm : 0 < m) (hM : 0 < M) (hZ : 0 < Z)
    (he : 0 < e) (hε : 0 < ε0) (hh : 0 < h) (hn : 0 < n) (h1 : 0 < r1) (h2 : 0 < r2)
    (hω : 0 < ω)
    (hlaw : TwoBodyLaw m M (Z * e ^ 2 / (4 * π * ε0))
      (fun t => r1 * cos (ω * t)) (fun t => r1 * sin (ω * t))
      (fun t => -r2 * cos (ω * t)) (fun t => -r2 * sin (ω * t))
      (fun t => -(r1 * ω) * sin (ω * t)) (fun t => r1 * ω * cos (ω * t))
      (fun t => -(-r2 * ω) * sin (ω * t)) (fun t => -r2 * ω * cos (ω * t))
      (fun t => -(r1 * ω * ω) * cos (ω * t)) (fun t => -(r1 * ω) * ω * sin (ω * t))
      (fun t => -(-r2 * ω * ω) * cos (ω * t)) (fun t => -(-r2 * ω) * ω * sin (ω * t)))
    (hBohr : m * r1 ^ 2 * ω + M * r2 ^ 2 * ω = n * h / (2 * π)) :
    m * (r1 * ω) ^ 2 / 2 + M * (r2 * ω) ^ 2 / 2 - Z * e ^ 2 / (4 * π * ε0) / (r1 + r2) =
      hydrogenLevel m M Z e ε0 h n := by
  have hπ := pi_pos
  have hK : 0 < Z * e ^ 2 / (4 * π * ε0) := by positivity
  have ha : 0 < r1 + r2 := by linarith
  obtain ⟨b1, b2⟩ := (circular_twoBody_iff h1.le h2.le ha).1 hlaw
  obtain ⟨hc, hω2⟩ := (balances_iff hm hM hK h1 h2).1 ⟨b1, b2⟩
  have hL := circular_angular_momentum (ω := ω) hm hM hc
  rw [hL] at hBohr
  have hμ : 0 < reducedMass m M := by unfold reducedMass; positivity
  rw [circular_energy ha b1 b2, bohr_energy hμ hK ha hh hn hω2 hBohr]
  unfold hydrogenLevel reducedMass
  field_simp
  ring

/-- **Spec `hydrogen`, limit "infinite nuclear mass".** As `M → ∞`,
`E_n → −m Z² e⁴/(8 ε₀² h² n²)`. -/
theorem hydrogen_infinite_nuclear_mass (m Z e ε0 h n : ℝ) :
    Tendsto (fun M => hydrogenLevel m M Z e ε0 h n) atTop
      (𝓝 (-m * Z ^ 2 * e ^ 4 / (8 * ε0 ^ 2 * h ^ 2 * n ^ 2))) := by
  -- m M/(m + M) = m/(m/M + 1) → m
  have hμ : Tendsto (fun M : ℝ => m * M / (m + M)) atTop (𝓝 m) := by
    have : Tendsto (fun M : ℝ => m / (m * M⁻¹ + 1)) atTop (𝓝 (m / (m * 0 + 1))) :=
      tendsto_const_nhds.div ((tendsto_inv_atTop_zero.const_mul m).add_const 1) (by simp)
    simp only [mul_zero, zero_add, div_one] at this
    apply this.congr'
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-m)] with M hM hM'
    have : m + M ≠ 0 := by linarith
    field_simp
  have := ((hμ.neg.mul_const (Z ^ 2)).mul_const (e ^ 4)).div_const (8 * ε0 ^ 2 * h ^ 2 * n ^ 2)
  exact this

/-! ## Units -/

open Stoodfast.Dim in
/-- `μ e⁴/(ε₀² h²)` is an energy (ε₀ in C² J⁻¹ m⁻¹ = A² s⁴ kg⁻¹ m⁻³). -/
theorem dim_hydrogen_level :
    M * charge ^ (4 : ℤ) / ((charge ^ (2 : ℤ) / (energy * L)) ^ (2 : ℤ) *
      (energy * T) ^ (2 : ℤ)) = energy := by dim_eq

end Stoodfast.Fields.Quantum

end

#print axioms Stoodfast.Fields.Quantum.hydrogen_bohr
#print axioms Stoodfast.Fields.Quantum.hydrogen_infinite_nuclear_mass
#print axioms Stoodfast.Fields.Quantum.dim_hydrogen_level
