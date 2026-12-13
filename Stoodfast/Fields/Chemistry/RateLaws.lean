/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.Kinetics.Reversible
import Stoodfast.Fields.Chemistry.Asymptotics

/-!
# Fields · chemistry · rate laws and polymerisation formulas derived from their mechanisms

Closed-form rate laws, each derived from the stated mechanism (steady state, adsorption
equilibrium, mass-action kinetics or counting), with the limits the library records.

## Main results

* `lindemann_steady_state`: the Lindemann mechanism with the energised molecule in steady
  state gives the fall-off rate constant `k₀ M k∞/(k₀ M + k∞)` with `k₀ = k₁`,
  `k∞ = k₁k₂/k₋₁`; `lindemann_high_pressure`, `lindemann_low_pressure`: its two limits.
* `langmuirHinshelwood_of_site_balance`: competitive Langmuir adsorption equilibrium and the
  site balance give `r = k K_A K_B P_A P_B/(1 + K_A P_A + K_B P_B)²`;
  `langmuirHinshelwood_strong_adsorption`: the self-inhibition limit.
* `reversible_closed_form`: every solution of the mass-action system `A ⇌ B` starting from
  pure `A` is `A(t) = A₀ (k_r + k_f e^{−(k_f + k_r)t})/(k_f + k_r)`;
  `reversible_long_time`, `reversibleA_irreversible`: its limits.
* `carothers_of_counting`: counting end groups gives `X_n = (1 + r)/(1 + r − 2rp)`;
  `carothers_balanced`, `carothers_complete`, `carothers_zero`: the stated special cases.
* `gelPoint_condition`, `gelPoint_unique`: `p_c = 1/√(r (f_A − 1)(f_B − 1))` is the one
  positive conversion at which the branching product `r p² (f_A − 1)(f_B − 1)` equals 1.
* `sphere_mass_hasDerivAt`, `dissolutionTime_of_linear_radius`, `dissolutionTime_complete`:
  the Hixson–Crowell time follows from the Noyes–Whitney rate on a shrinking sphere.
* `mayoLewis_of_rates`: the terminal-model consumption rates give the Mayo–Lewis composition;
  `mayoLewis_ideal`, `mayoLewis_alternating`: the stated special cases.

## Assumptions

Lindemann: steady state of the energised molecule. Langmuir–Hinshelwood: identical sites,
adsorption at equilibrium, surface reaction rate `k θ_A θ_B`. Carothers: linear chains (two
end groups per molecule), A groups in the minority. Flory–Stockmayer: the mean-field gel
condition (equal reactivity, no loops). Hixson–Crowell: sink conditions, constant layer
thickness, isotropic shrinking sphere. Mayo–Lewis: terminal model, long chains.

## Not proved

The steady-state approximation itself; the derivation of the gel condition from branching
theory; the terminal-model rate expressions; limits in two variables at once.
-/

noncomputable section

namespace Stoodfast.Fields.Chemistry.RateLaws

open Real Filter Topology Stoodfast.Physics.Kinetics Stoodfast.Fields.Chemistry.Asymptotics

/-! ## Lindemann–Hinshelwood fall-off -/

/-- Lindemann–Hinshelwood rate constant, `k_uni = k₀ M k∞/(k₀ M + k∞)`. -/
def lindemann (k0 M kinf : ℝ) : ℝ := k0 * M * kinf / (k0 * M + kinf)

/-- In mechanism constants (`k₀ = k₁`, `k∞ = k₁k₂/k₋₁`): `k_uni = k₁k₂M/(k₋₁M + k₂)`. -/
lemma lindemann_mechanism {k1 km1 k2 M : ℝ} (h1 : 0 < k1) (hm1 : 0 < km1) (h2 : 0 < k2)
    (hM : 0 < M) : lindemann k1 M (k1 * k2 / km1) = k1 * k2 * M / (km1 * M + k2) := by
  unfold lindemann
  have : k1 * M + k1 * k2 / km1 = k1 * (km1 * M + k2) / km1 := by
    field_simp
  rw [this]
  field_simp

/-- **Derivation from the Lindemann mechanism.** For `A + M ⇌ A* + M` (rate constants `k₁`,
`k₋₁`) and `A* → P` (`k₂`), if the energised molecule is in steady state,
`k₁ [A][M] = (k₋₁ [M] + k₂)[A*]`, then the product formation rate `k₂ [A*]` equals
`k_uni [A]` with the spec's `k_uni` at `k₀ = k₁`, `k∞ = k₁k₂/k₋₁`. -/
theorem lindemann_steady_state {k1 km1 k2 M A Astar : ℝ} (h1 : 0 < k1) (hm1 : 0 < km1)
    (h2 : 0 < k2) (hM : 0 < M) (hss : k1 * A * M = (km1 * M + k2) * Astar) :
    k2 * Astar = lindemann k1 M (k1 * k2 / km1) * A := by
  have hne : km1 * M + k2 ≠ 0 := by positivity
  have hA : Astar = k1 * A * M / (km1 * M + k2) := by
    rw [eq_div_iff hne]
    linear_combination (-1 : ℝ) * hss
  rw [hA, lindemann_mechanism h1 hm1 h2 hM]
  ring

/-- **High-pressure limit** (spec `limits[1]`): `k_uni → k∞` as `[M] → ∞`. -/
theorem lindemann_high_pressure {k0 : ℝ} (h0 : 0 < k0) (kinf : ℝ) :
    Tendsto (fun M => lindemann k0 M kinf) atTop (𝓝 kinf) := by
  have h := (tendsto_mul_div_mul_add_atTop h0 kinf).const_mul kinf
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards with M
  unfold lindemann
  ring

/-- **Low-pressure limit** (spec `limits[0]`): `k_uni/(k₀ [M]) → 1` as `[M] → 0⁺`. -/
theorem lindemann_low_pressure {k0 kinf : ℝ} (h0 : 0 < k0) (hinf : 0 < kinf) :
    Tendsto (fun M => lindemann k0 M kinf / (k0 * M)) (𝓝[>] 0) (𝓝 1) := by
  have hcont : ContinuousAt (fun M : ℝ => k0 * M + kinf) 0 := by fun_prop
  have hne : k0 * 0 + kinf ≠ 0 := by simp [hinf.ne']
  have hc : ContinuousAt (fun M : ℝ => kinf / (k0 * M + kinf)) 0 :=
    continuousAt_const.div hcont hne
  have ht : Tendsto (fun M : ℝ => kinf / (k0 * M + kinf)) (𝓝 0) (𝓝 1) := by
    have := hc.tendsto
    simpa [hinf.ne'] using this
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with M hM
  have hM' : 0 < M := hM
  unfold lindemann
  rw [div_div, eq_comm, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-! ## Langmuir–Hinshelwood -/

/-- Langmuir–Hinshelwood rate per site, `r = k K_A K_B P_A P_B/(1 + K_A P_A + K_B P_B)²`. -/
def langmuirHinshelwood (k KA KB PA PB : ℝ) : ℝ :=
  k * KA * KB * PA * PB / (1 + KA * PA + KB * PB) ^ 2

/-- **Derivation from adsorption equilibrium.** If the coverages obey the site balance
`θ_A + θ_B + θ_v = 1` and the Langmuir equilibria `θ_A = K_A P_A θ_v`, `θ_B = K_B P_B θ_v`,
then the surface rate `k θ_A θ_B` is the spec's expression. -/
theorem langmuirHinshelwood_of_site_balance {k KA KB PA PB θA θB θv : ℝ}
    (hD : 1 + KA * PA + KB * PB ≠ 0) (hsum : θA + θB + θv = 1)
    (hA : θA = KA * PA * θv) (hB : θB = KB * PB * θv) :
    k * θA * θB = langmuirHinshelwood k KA KB PA PB := by
  have hv : θv = 1 / (1 + KA * PA + KB * PB) := by
    rw [eq_div_iff hD]
    rw [hA, hB] at hsum
    linear_combination hsum
  rw [hA, hB, hv]
  unfold langmuirHinshelwood
  generalize 1 + KA * PA + KB * PB = D
  ring

/-- **Strong adsorption of A** (spec `limits[1]`): the rate over `k K_B P_B/(K_A P_A)` tends
to 1 as `P_A → ∞` (self-inhibition: the rate falls as `1/P_A`). -/
theorem langmuirHinshelwood_strong_adsorption {k KA KB PB : ℝ} (hk : 0 < k) (hA : 0 < KA)
    (hB : 0 < KB) (hPB : 0 < PB) :
    Tendsto (fun PA => langmuirHinshelwood k KA KB PA PB / (k * KB * PB / (KA * PA)))
      atTop (𝓝 1) := by
  have h := (tendsto_mul_div_mul_add_atTop hA (1 + KB * PB)).pow 2
  rw [one_pow] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with PA hPA
  unfold langmuirHinshelwood
  have h1 : KA * PA + (1 + KB * PB) = 1 + KA * PA + KB * PB := by ring
  rw [h1]
  field_simp

/-! ## Reversible first-order relaxation -/

/-- The spec's closed form, `A(t) = A₀ (k_r + k_f e^{−(k_f + k_r)t})/(k_f + k_r)`. -/
def reversibleA (A0 kf kr t : ℝ) : ℝ := A0 * (kr + kf * exp (-(kf + kr) * t)) / (kf + kr)

/-- **Unique solution of the mass-action system.** Any pair `A`, `B` obeying
`A' = −k_f A + k_r B`, `B' = k_f A − k_r B` from pure `A` (`A(0) = A₀`, `B(0) = 0`) has
`A(t)` equal to the spec's closed form. -/
theorem reversible_closed_form {kf kr A0 : ℝ} {A B : ℝ → ℝ} (hk : kf + kr ≠ 0)
    (h : ReversibleFirstOrder kf kr A0 0 A B) (t : ℝ) : A t = reversibleA A0 kf kr t := by
  rw [(reversible_unique hk h t).1]
  unfold revA eqA reversibleA
  field_simp
  ring

/-- **Long time** (spec `limits[0]`): `A(t) → A₀ k_r/(k_f + k_r)`. -/
theorem reversible_long_time {kf kr A0 : ℝ} {A B : ℝ → ℝ} (hk : 0 < kf + kr)
    (h : ReversibleFirstOrder kf kr A0 0 A B) :
    Tendsto A atTop (𝓝 (A0 * kr / (kf + kr))) := by
  have := reversible_tendsto_A hk h
  unfold eqA at this
  convert this using 2
  ring

/-- **No reverse reaction** (spec `limits[1]`, exact at `k_r = 0`): `A(t) = A₀ e^{−k_f t}`. -/
theorem reversibleA_irreversible {kf : ℝ} (A0 t : ℝ) (hk : kf ≠ 0) :
    reversibleA A0 kf 0 t = A0 * exp (-kf * t) := by
  unfold reversibleA
  rw [add_zero, zero_add]
  field_simp

/-! ## Carothers equation with stoichiometric imbalance -/

/-- Number-average degree of polymerisation, `X_n = (1 + r)/(1 + r − 2 r p)`. -/
def carothers (p r : ℝ) : ℝ := (1 + r) / (1 + r - 2 * r * p)

/-- **Derivation by counting.** With `N_A = r N_B` functional groups, there are
`(N_A + N_B)/2` monomer units. After a fraction `p` of the A groups has reacted,
`N_A (1 − p)` A ends and `N_B − p N_A` B ends remain, and each linear molecule has two ends.
Units per molecule is then the spec's expression. -/
theorem carothers_of_counting {NA NB p r : ℝ} (hNB : 0 < NB) (hr : NA = r * NB) :
    ((NA + NB) / 2) / ((NA * (1 - p) + (NB - p * NA)) / 2) = carothers p r := by
  have h1 : NA * (1 - p) + (NB - p * NA) = NB * (1 + r - 2 * r * p) := by
    rw [hr]
    ring
  have h2 : NA + NB = NB * (1 + r) := by
    rw [hr]
    ring
  rw [h1, h2]
  unfold carothers
  field_simp

/-- **Balanced stoichiometry** (spec `limits[0]`, exact at `r = 1`): `X_n = 1/(1 − p)`. -/
theorem carothers_balanced {p : ℝ} (hp : p ≠ 1) : carothers p 1 = 1 / (1 - p) := by
  unfold carothers
  have h1 : (1 : ℝ) - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  have h2 : (1 : ℝ) + 1 - 2 * 1 * p = 2 * (1 - p) := by ring
  rw [h2]
  field_simp
  norm_num

/-- **Complete conversion** (spec `limits[1]`, exact at `p = 1`): `X_n = (1 + r)/(1 − r)`. -/
theorem carothers_complete (r : ℝ) : carothers 1 r = (1 + r) / (1 - r) := by
  unfold carothers
  congr 1
  ring

/-- **No reaction** (spec `limits[2]`, exact at `p = 0`): `X_n = 1`. -/
theorem carothers_zero {r : ℝ} (hr : 1 + r ≠ 0) : carothers 0 r = 1 := by
  unfold carothers
  rw [mul_zero, sub_zero, div_self hr]

/-! ## Flory–Stockmayer gel point -/

/-- Critical conversion of the A groups, `p_c = 1/√(r (f_A − 1)(f_B − 1))`. -/
def gelPoint (fA fB r : ℝ) : ℝ := 1 / √(r * (fA - 1) * (fB - 1))

/-- **Gel condition.** At `p = p_c` the branching product `r p² (f_A − 1)(f_B − 1)` is 1. -/
theorem gelPoint_condition {fA fB r : ℝ} (hA : 1 < fA) (hB : 1 < fB) (hr : 0 < r) :
    r * gelPoint fA fB r ^ 2 * (fA - 1) * (fB - 1) = 1 := by
  have hX : 0 < r * (fA - 1) * (fB - 1) :=
    mul_pos (mul_pos hr (by linarith)) (by linarith)
  unfold gelPoint
  rw [div_pow, Real.sq_sqrt hX.le]
  field_simp

/-- **Uniqueness.** A positive conversion at which the branching product equals 1 is `p_c`. -/
theorem gelPoint_unique {fA fB r p : ℝ} (hA : 1 < fA) (hB : 1 < fB) (hr : 0 < r) (hp : 0 < p)
    (h : r * p ^ 2 * (fA - 1) * (fB - 1) = 1) : p = gelPoint fA fB r := by
  have hX : 0 < r * (fA - 1) * (fB - 1) :=
    mul_pos (mul_pos hr (by linarith)) (by linarith)
  have hp2 : p ^ 2 = (1 / √(r * (fA - 1) * (fB - 1))) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hX.le, one_pow, eq_div_iff hX.ne']
    linear_combination h
  unfold gelPoint
  rw [← Real.sqrt_sq hp.le, hp2, Real.sqrt_sq (by positivity)]

/-! ## Hixson–Crowell cube-root law -/

/-- Time to dissolve the mass fraction `f`, `t = h ρ r₀/(D C_s) · (1 − (1 − f)^{1/3})`. -/
def dissolutionTime (h ρ r0 D Cs f : ℝ) : ℝ :=
  h * ρ * r0 / (D * Cs) * (1 - (1 - f) ^ (1 / 3 : ℝ))

/-- **Noyes–Whitney on a shrinking sphere.** With the radius falling linearly,
`r(t) = r₀ − D C_s t/(h ρ)`, the mass `M = (4/3) π ρ r³` obeys
`dM/dt = −(D/h) · (4 π r²) · C_s`: diffusion through a layer of thickness `h` from the
surface area `4 π r²` under sink conditions. -/
theorem sphere_mass_hasDerivAt {h ρ : ℝ} (r0 D Cs t : ℝ) (hh : h ≠ 0) (hρ : ρ ≠ 0) :
    HasDerivAt (fun s => 4 / 3 * π * ρ * (r0 - D * Cs / (h * ρ) * s) ^ 3)
      (-(D / h) * (4 * π * (r0 - D * Cs / (h * ρ) * t) ^ 2) * Cs) t := by
  have h0 : HasDerivAt (fun s : ℝ => r0 - D * Cs / (h * ρ) * s) (-(D * Cs / (h * ρ))) t := by
    simpa using ((hasDerivAt_id' t).const_mul (D * Cs / (h * ρ))).const_sub r0
  have h1 := (h0.pow 3).const_mul (4 / 3 * π * ρ)
  refine h1.congr_deriv ?_
  norm_num
  field_simp

/-- **The cube-root law.** With that linear radius and `f = 1 − (r/r₀)³` the dissolved mass
fraction, the spec's expression returns the elapsed time `t`, as long as the particle still
exists (`0 ≤ r(t)`). -/
theorem dissolutionTime_of_linear_radius {h ρ r0 D Cs t : ℝ} (hh : 0 < h) (hρ : 0 < ρ)
    (hr0 : 0 < r0) (hD : 0 < D) (hCs : 0 < Cs) (hr : 0 ≤ r0 - D * Cs / (h * ρ) * t) :
    dissolutionTime h ρ r0 D Cs (1 - ((r0 - D * Cs / (h * ρ) * t) / r0) ^ 3) = t := by
  unfold dissolutionTime
  have h3 : (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ := by norm_num
  have hq : 0 ≤ (r0 - D * Cs / (h * ρ) * t) / r0 := div_nonneg hr hr0.le
  rw [sub_sub_cancel, h3, Real.pow_rpow_inv_natCast hq (by norm_num)]
  field_simp
  ring

/-- **Complete dissolution** (spec `limits[1]`, exact at `f = 1`): `t = h ρ r₀/(D C_s)`. -/
theorem dissolutionTime_complete (h ρ r0 D Cs : ℝ) :
    dissolutionTime h ρ r0 D Cs 1 = h * ρ * r0 / (D * Cs) := by
  unfold dissolutionTime
  rw [sub_self, Real.zero_rpow (by norm_num), sub_zero, mul_one]

/-! ## Mayo–Lewis copolymer composition -/

/-- Instantaneous copolymer composition,
`F₁ = (r₁ f₁² + f₁ (1 − f₁))/(r₁ f₁² + 2 f₁ (1 − f₁) + r₂ (1 − f₁)²)`. -/
def mayoLewis (f1 r1 r2 : ℝ) : ℝ :=
  (r1 * f1 ^ 2 + f1 * (1 - f1)) / (r1 * f1 ^ 2 + 2 * f1 * (1 - f1) + r2 * (1 - f1) ^ 2)

/-- **Derivation from the terminal-model rates.** If monomers 1 and 2 at concentrations
`M₁`, `M₂` are consumed at rates proportional to `M₁ (r₁ M₁ + M₂)` and `M₂ (M₁ + r₂ M₂)`,
the fraction of monomer 1 entering the copolymer is the spec's expression at the feed
fraction `f₁ = M₁/(M₁ + M₂)`. -/
theorem mayoLewis_of_rates {M1 M2 r1 r2 : ℝ} (h1 : 0 < M1) (h2 : 0 < M2) (hr1 : 0 ≤ r1)
    (hr2 : 0 ≤ r2) :
    M1 * (r1 * M1 + M2) / (M1 * (r1 * M1 + M2) + M2 * (M1 + r2 * M2)) =
      mayoLewis (M1 / (M1 + M2)) r1 r2 := by
  unfold mayoLewis
  have hs : 0 < M1 + M2 := by linarith
  have hd : 0 < M1 * (r1 * M1 + M2) + M2 * (M1 + r2 * M2) := by positivity
  have e1 : 1 - M1 / (M1 + M2) = M2 / (M1 + M2) := by
    field_simp
    ring
  rw [e1]
  have num : r1 * (M1 / (M1 + M2)) ^ 2 + M1 / (M1 + M2) * (M2 / (M1 + M2)) =
      M1 * (r1 * M1 + M2) / (M1 + M2) ^ 2 := by
    field_simp
  have den : r1 * (M1 / (M1 + M2)) ^ 2 + 2 * (M1 / (M1 + M2)) * (M2 / (M1 + M2)) +
      r2 * (M2 / (M1 + M2)) ^ 2 =
      (M1 * (r1 * M1 + M2) + M2 * (M1 + r2 * M2)) / (M1 + M2) ^ 2 := by
    field_simp
    ring
  rw [num, den]
  field_simp

/-- **Ideal copolymerisation** (spec `limits[0]`, exact at `r₁ = r₂ = 1`): `F₁ = f₁`. -/
theorem mayoLewis_ideal (f1 : ℝ) : mayoLewis f1 1 1 = f1 := by
  unfold mayoLewis
  have h : (1 : ℝ) * f1 ^ 2 + 2 * f1 * (1 - f1) + 1 * (1 - f1) ^ 2 = 1 := by ring
  rw [h]
  ring

/-- **Strictly alternating** (spec `limits[1]`, exact at `r₁ = r₂ = 0`): `F₁ = 1/2`. -/
theorem mayoLewis_alternating {f1 : ℝ} (h0 : f1 ≠ 0) (h1 : f1 ≠ 1) :
    mayoLewis f1 0 0 = 1 / 2 := by
  unfold mayoLewis
  have h : f1 * (1 - f1) ≠ 0 := mul_ne_zero h0 (sub_ne_zero.mpr (Ne.symm h1))
  rw [zero_mul, zero_mul, zero_add, zero_add, add_zero, mul_assoc, div_eq_iff (by positivity)]
  ring

end Stoodfast.Fields.Chemistry.RateLaws

#print axioms Stoodfast.Fields.Chemistry.RateLaws.lindemann_steady_state
#print axioms Stoodfast.Fields.Chemistry.RateLaws.lindemann_high_pressure
#print axioms Stoodfast.Fields.Chemistry.RateLaws.lindemann_low_pressure
#print axioms Stoodfast.Fields.Chemistry.RateLaws.langmuirHinshelwood_of_site_balance
#print axioms Stoodfast.Fields.Chemistry.RateLaws.langmuirHinshelwood_strong_adsorption
#print axioms Stoodfast.Fields.Chemistry.RateLaws.reversible_closed_form
#print axioms Stoodfast.Fields.Chemistry.RateLaws.reversible_long_time
#print axioms Stoodfast.Fields.Chemistry.RateLaws.carothers_of_counting
#print axioms Stoodfast.Fields.Chemistry.RateLaws.gelPoint_unique
#print axioms Stoodfast.Fields.Chemistry.RateLaws.sphere_mass_hasDerivAt
#print axioms Stoodfast.Fields.Chemistry.RateLaws.dissolutionTime_of_linear_radius
#print axioms Stoodfast.Fields.Chemistry.RateLaws.mayoLewis_of_rates
