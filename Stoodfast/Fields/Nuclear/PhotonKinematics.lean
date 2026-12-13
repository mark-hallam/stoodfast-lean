/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Fields.Nuclear.Kinematics

/-!
# Fields · nuclear · photon kinematics and the Coulomb turning point

Four closed forms that follow from conservation of energy and momentum alone.

Specs covered: `compton-edge-energy`, `gamma-emission-recoil-energy`,
`pair-production-threshold-nucleus`, `rutherford-closest-approach`.

## Main results

* `compton_edge_backscatter`: the electron's kinetic energy at 180° scattering, from the
  Compton formula, is the spec's `2E²/(m c² + 2E)`.
* `compton_le_edge`: no scattering angle gives the electron more.
* `comptonEdge_high_energy`: `E − T_max → m c²/2` as `E → ∞` (the backscatter peak).
* `comptonEdge_le_thomson`: `T_max ≤ 2E²/(m c²)`.
* `gamma_recoil`: energy and momentum conservation for a nucleus at rest emitting one photon
  give the recoil kinetic energy `E²/(2(M c² + E))`.
* `gammaRecoil_le`: `E_R ≤ E²/(2 M c²)`, the low-energy form as an upper bound.
* `pair_threshold_eq`, `pair_threshold_invariant`: the spec's threshold is the general
  reaction threshold of `Kinematics.lean` with a massless projectile and `Δm = 2 m_e`; at
  that photon energy the invariant mass is exactly `(M + 2 m_e) c²`.
* `pairThreshold_heavy`: `→ 2 m_e c²` as `M → ∞`.
* `closestApproach_turning_point`: the spec's distance satisfies the turning-point equation
  `E_k = E_k b²/r² + q/r` (energy and angular-momentum conservation).
* `closestApproach_unique`: it is the only positive solution.
* `closestApproach_head_on`: `b = 0` gives `q/E_k`.
* `closestApproach_spec`: the form with `q = Z₁Z₂e²/(4π ε₀)` is the spec's literal expression.

## Assumptions

The Compton formula `E' = E/(1 + (E/m c²)(1 − cos θ))` for a free electron at rest (taken as
the definition of the scattered energy); a free nucleus at rest before emission; a fixed
point-charge scattering centre and a non-relativistic projectile for the closest approach.

## Not proved

The Compton formula itself; the Klein–Nishina cross-section; the first-order (Thomson) and
grazing-passage expansions as limits.
-/

noncomputable section

namespace Stoodfast.Fields.Nuclear.PhotonKinematics

open Real Filter Topology

/-! ## The Compton edge -/

/-- Compton formula: energy of a photon of energy `E` after scattering through `θ` on a free
electron (mass `m`) at rest, `E/(1 + (E/(m c²))(1 − cos θ))`. -/
def comptonScattered (E m c θ : ℝ) : ℝ := E / (1 + E / (m * c ^ 2) * (1 - cos θ))

/-- The spec's Compton edge `2E²/(m c² + 2E)`. -/
def comptonEdge (E m c : ℝ) : ℝ := 2 * E ^ 2 / (m * c ^ 2 + 2 * E)

/-- **Derived.** At 180° the electron's kinetic energy `E − E'` is the spec's Compton edge. -/
theorem compton_edge_backscatter {E m c : ℝ} (hE : 0 ≤ E) (hm : 0 < m) (hc : c ≠ 0) :
    E - comptonScattered E m c π = comptonEdge E m c := by
  have hw : 0 < m * c ^ 2 := by positivity
  have h2 : m * c ^ 2 + 2 * E ≠ 0 := by positivity
  simp only [comptonScattered, comptonEdge, cos_pi]
  have h3 : 1 + E / (m * c ^ 2) * (1 - -1) = (m * c ^ 2 + 2 * E) / (m * c ^ 2) := by
    field_simp
    ring
  rw [h3, div_div_eq_mul_div, eq_div_iff h2, sub_mul, div_mul_cancel₀ _ h2]
  ring

/-- **The edge is the maximum.** At every angle the electron's kinetic energy is at most the
Compton edge. -/
theorem compton_le_edge {E m c : ℝ} (hE : 0 ≤ E) (hm : 0 < m) (hc : c ≠ 0) (θ : ℝ) :
    E - comptonScattered E m c θ ≤ comptonEdge E m c := by
  have hw : 0 < m * c ^ 2 := by positivity
  rw [← compton_edge_backscatter hE hm hc]
  simp only [comptonScattered, cos_pi]
  have hcos : 1 - cos θ ≤ 1 - -1 := by linarith [neg_one_le_cos θ]
  have hcos0 : 0 ≤ 1 - cos θ := by linarith [cos_le_one θ]
  have hr : 0 ≤ E / (m * c ^ 2) := by positivity
  have hden : 0 < 1 + E / (m * c ^ 2) * (1 - cos θ) := by positivity
  have hle : 1 + E / (m * c ^ 2) * (1 - cos θ) ≤ 1 + E / (m * c ^ 2) * (1 - -1) := by
    have := mul_le_mul_of_nonneg_left hcos hr
    linarith
  have := div_le_div_of_nonneg_left hE hden hle
  linarith

/-- **High photon energy** (spec `limits[1]`): the backscattered photon keeps
`E − T_max → m c²/2`. -/
theorem comptonEdge_high_energy {m c : ℝ} (hm : 0 < m) (hc : c ≠ 0) :
    Tendsto (fun E => E - comptonEdge E m c) atTop (𝓝 (m * c ^ 2 / 2)) := by
  have hw : 0 < m * c ^ 2 := by positivity
  have h0 : Tendsto (fun E : ℝ => m * c ^ 2 / E) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := (tendsto_const_nhds (x := m * c ^ 2)).div
    (h0.add (tendsto_const_nhds (x := (2 : ℝ)))) (by norm_num)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with E hE
  have h2 : m * c ^ 2 + 2 * E ≠ 0 := by positivity
  simp only [Pi.div_apply, comptonEdge]
  have e1 : m * c ^ 2 / E + 2 = (m * c ^ 2 + 2 * E) / E := by
    field_simp
  rw [e1, div_div_eq_mul_div, eq_sub_iff_add_eq, ← add_div, div_eq_iff h2]
  ring

/-- **Low photon energy** (spec `limits[0]`) as a bound: `T_max ≤ 2E²/(m c²)`. -/
theorem comptonEdge_le_thomson {E m c : ℝ} (hE : 0 ≤ E) (hm : 0 < m) (hc : c ≠ 0) :
    comptonEdge E m c ≤ 2 * E ^ 2 / (m * c ^ 2) := by
  have hw : 0 < m * c ^ 2 := by positivity
  exact div_le_div_of_nonneg_left (by positivity) hw (by linarith)

/-! ## Recoil of a nucleus emitting a gamma photon -/

/-- The spec's recoil kinetic energy `E²/(2(M c² + E))` for a level of energy `E`. -/
def gammaRecoil (E M c : ℝ) : ℝ := E ^ 2 / (2 * (M * c ^ 2 + E))

/-- **Derived from conservation.** A nucleus at rest with excitation `E` (total energy
`M c² + E`) emits a photon of energy `k`. Momentum conservation gives the nucleus momentum
`k/c`, so its final energy is `√((M c²)² + k²)`; energy conservation is the hypothesis `h`.
Then the recoil kinetic energy `√((M c²)² + k²) − M c²` is the spec's expression. -/
theorem gamma_recoil {E M c k : ℝ} (hE : 0 ≤ E) (hM : 0 < M) (hc : c ≠ 0)
    (h : M * c ^ 2 + E = k + √((M * c ^ 2) ^ 2 + k ^ 2)) :
    √((M * c ^ 2) ^ 2 + k ^ 2) - M * c ^ 2 = gammaRecoil E M c := by
  have hw : 0 < M * c ^ 2 := by positivity
  have hs : √((M * c ^ 2) ^ 2 + k ^ 2) = M * c ^ 2 + E - k := by linarith
  have hsq : (M * c ^ 2) ^ 2 + k ^ 2 = (M * c ^ 2 + E - k) ^ 2 := by
    rw [← hs]
    exact (Real.sq_sqrt (by positivity)).symm
  have hden : 2 * (M * c ^ 2 + E) ≠ 0 := by positivity
  rw [hs, gammaRecoil, eq_div_iff hden]
  linear_combination (-1 : ℝ) * hsq

/-- **Low level energy** (spec `limits[0]`) as a bound: `E_R ≤ E²/(2 M c²)`. -/
theorem gammaRecoil_le {E M c : ℝ} (hE : 0 ≤ E) (hM : 0 < M) (hc : c ≠ 0) :
    gammaRecoil E M c ≤ E ^ 2 / (2 * (M * c ^ 2)) := by
  have hw : 0 < M * c ^ 2 := by positivity
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-! ## Pair-production threshold with target recoil -/

/-- The spec's threshold photon energy `2 m_e c² (1 + m_e/M)`. -/
def pairThreshold (me M c : ℝ) : ℝ := 2 * me * c ^ 2 * (1 + me / M)

/-- **Derived.** The spec's expression is the general two-body reaction threshold with a
massless projectile and created rest mass `2 m_e`. -/
theorem pair_threshold_eq {M : ℝ} (me c : ℝ) (hM : M ≠ 0) :
    pairThreshold me M c = Kinematics.threshold c 0 M (2 * me) := by
  simp only [pairThreshold, Kinematics.threshold]
  field_simp
  ring

/-- At the spec's photon energy the invariant mass squared of photon plus target is exactly
`(M + 2 m_e)² c⁴`: the pair and the target are produced at rest in the centre-of-mass frame. -/
theorem pair_threshold_invariant {M c : ℝ} (me : ℝ) (hM : M ≠ 0) (hc : c ≠ 0) :
    Kinematics.invariantS c 0 M (pairThreshold me M c) = (M + 2 * me) ^ 2 * c ^ 4 := by
  rw [pair_threshold_eq me c hM, Kinematics.threshold_invariant hc hM, zero_add]

/-- **Heavy target** (spec `limits[0]`): the threshold tends to `2 m_e c²`. -/
theorem pairThreshold_heavy (me c : ℝ) :
    Tendsto (fun M => pairThreshold me M c) atTop (𝓝 (2 * me * c ^ 2)) := by
  have h0 : Tendsto (fun M : ℝ => me / M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have := ((tendsto_const_nhds (x := (1 : ℝ))).add h0).const_mul (2 * me * c ^ 2)
  rw [add_zero, mul_one] at this
  exact this

/-! ## Distance of closest approach on a Coulomb hyperbola -/

/-- Distance of closest approach for Coulomb strength `q = Z₁Z₂e²/(4π ε₀)`, kinetic energy
`E_k` at infinity and impact parameter `b`: `q/(2E_k) (1 + √(1 + (2E_k b/q)²))`. -/
def closestApproach (q Ek b : ℝ) : ℝ := q / (2 * Ek) * (1 + √(1 + (2 * Ek * b / q) ^ 2))

/-- The definition with `q = Z₁Z₂e²/(4π ε₀)` is the spec's literal expression. -/
theorem closestApproach_spec {Z1 Z2 e eps0 Ek : ℝ} (b : ℝ)
    (heps : eps0 ≠ 0) (hEk : Ek ≠ 0) :
    closestApproach (Z1 * Z2 * e ^ 2 / (4 * π * eps0)) Ek b =
      Z1 * Z2 * e ^ 2 / (8 * π * eps0 * Ek) *
        (1 + √(1 + (8 * π * eps0 * Ek * b / (Z1 * Z2 * e ^ 2)) ^ 2)) := by
  have hpi : π ≠ 0 := pi_ne_zero
  have h1 : Z1 * Z2 * e ^ 2 / (4 * π * eps0) / (2 * Ek) =
      Z1 * Z2 * e ^ 2 / (8 * π * eps0 * Ek) := by
    field_simp
    ring
  have h2 : 2 * Ek * b / (Z1 * Z2 * e ^ 2 / (4 * π * eps0)) =
      8 * π * eps0 * Ek * b / (Z1 * Z2 * e ^ 2) := by
    field_simp
    ring
  rw [closestApproach, h1, h2]

/-- The closest-approach distance is positive. -/
theorem closestApproach_pos {q Ek : ℝ} (b : ℝ) (hq : 0 < q) (hEk : 0 < Ek) :
    0 < closestApproach q Ek b := by
  unfold closestApproach
  positivity

/-- **Turning-point equation.** At the spec's distance the radial velocity vanishes: energy
conservation with angular momentum `L² = 2 m E_k b²` reads `E_k = E_k b²/r² + q/r`. -/
theorem closestApproach_turning_point {q Ek : ℝ} (b : ℝ) (hq : 0 < q) (hEk : 0 < Ek) :
    Ek = Ek * b ^ 2 / closestApproach q Ek b ^ 2 + q / closestApproach q Ek b := by
  have hr := closestApproach_pos b hq hEk
  set r := closestApproach q Ek b with hrdef
  set s := √(1 + (2 * Ek * b / q) ^ 2) with hsdef
  have hs2 : s ^ 2 = 1 + (2 * Ek * b / q) ^ 2 := Real.sq_sqrt (by positivity)
  have hrs : r = q / (2 * Ek) * (1 + s) := rfl
  have hquad : Ek * r ^ 2 = Ek * b ^ 2 + q * r := by
    have h4 : (2 * Ek * b / q) ^ 2 = 4 * Ek ^ 2 * b ^ 2 / q ^ 2 := by
      field_simp
      ring
    rw [h4] at hs2
    have hs3 : q ^ 2 * s ^ 2 = q ^ 2 + 4 * Ek ^ 2 * b ^ 2 := by
      rw [hs2]
      field_simp
    rw [hrs]
    field_simp
    linear_combination hs3
  rw [div_add_div _ _ (by positivity) hr.ne', eq_div_iff (by positivity)]
  linear_combination r * hquad

/-- **Uniqueness.** A positive distance satisfying the turning-point equation is the spec's. -/
theorem closestApproach_unique {q Ek r : ℝ} (b : ℝ) (hq : 0 < q) (hEk : 0 < Ek) (hr : 0 < r)
    (h : Ek = Ek * b ^ 2 / r ^ 2 + q / r) : r = closestApproach q Ek b := by
  have hr' := closestApproach_pos b hq hEk
  have h' := closestApproach_turning_point b hq hEk
  set r' := closestApproach q Ek b
  have e1 : Ek * r ^ 2 = Ek * b ^ 2 + q * r := by
    rw [div_add_div _ _ (by positivity) hr.ne', eq_div_iff (by positivity)] at h
    have : r * (Ek * r ^ 2 - (Ek * b ^ 2 + q * r)) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hr.ne'
    · linarith
  have e2 : Ek * r' ^ 2 = Ek * b ^ 2 + q * r' := by
    rw [div_add_div _ _ (by positivity) hr'.ne', eq_div_iff (by positivity)] at h'
    have : r' * (Ek * r' ^ 2 - (Ek * b ^ 2 + q * r')) = 0 := by linear_combination h'
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hr'.ne'
    · linarith
  have hprod : (r - r') * (Ek * r * r' + Ek * b ^ 2) = 0 := by
    linear_combination r' * e1 - r * e2
  have hpos : 0 < Ek * r * r' + Ek * b ^ 2 := by positivity
  rcases mul_eq_zero.1 hprod with h0 | h0
  · linarith
  · exact absurd h0 hpos.ne'

/-- **Head-on collision** (spec `limits[0]`): at `b = 0` the distance is exactly `q/E_k`. -/
theorem closestApproach_head_on {q Ek : ℝ} (hEk : Ek ≠ 0) :
    closestApproach q Ek 0 = q / Ek := by
  simp only [closestApproach, mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, sqrt_one]
  field_simp
  ring

end Stoodfast.Fields.Nuclear.PhotonKinematics

end

#print axioms Stoodfast.Fields.Nuclear.PhotonKinematics.compton_edge_backscatter
#print axioms Stoodfast.Fields.Nuclear.PhotonKinematics.compton_le_edge
#print axioms Stoodfast.Fields.Nuclear.PhotonKinematics.comptonEdge_high_energy
#print axioms Stoodfast.Fields.Nuclear.PhotonKinematics.gamma_recoil
#print axioms Stoodfast.Fields.Nuclear.PhotonKinematics.pair_threshold_invariant
#print axioms Stoodfast.Fields.Nuclear.PhotonKinematics.pairThreshold_heavy
#print axioms Stoodfast.Fields.Nuclear.PhotonKinematics.closestApproach_turning_point
#print axioms Stoodfast.Fields.Nuclear.PhotonKinematics.closestApproach_unique
