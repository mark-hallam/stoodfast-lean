/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Physics.StatMech.Canonical

/-!
# Physics layer · statistical mechanics · the spin-J paramagnet (Brillouin function)

An ion of total angular momentum `J` in a magnetic field `B` has the `2J + 1` Zeeman levels
`E_m = −g μ_B B m`, `m = −J, −J+1, ..., J`. Writing `N = 2J` (a natural number), the levels
are `m_k = k − N/2`, `k = 0, ..., N`. This file puts them in the canonical ensemble of
`Canonical.lean` and derives the Brillouin magnetization.

## Main results

No `sorry`, no new axioms.

* `partitionSum_eq`: `Σ_m e^{y m} = sinh((N+1)y/2) / sinh(y/2)` for `y ≠ 0`
  (geometric series), where `y = g μ_B B/(kT)`.
* `meanM_eq`: the mean of `m` is `((N+1)/2) coth((N+1)y/2) − (1/2) coth(y/2)` for `y ≠ 0`,
  i.e. `J · B_J(J y)` with the Brillouin function `B_J` (`meanM_eq_brillouin`).
* `meanMoment_eq`: the canonical mean moment along the field (`mean` of `g μ_B m` with the
  Boltzmann weights of `Canonical.lean`) is `g μ_B ⟨m⟩(y)` at `y = β g μ_B B`.
* `magnetization_eq`: with `μ_B = eħ/(2m_e)` and `n` ions per volume, the magnetization
  `n ⟨μ⟩` equals the `materials/brillouin-magnetization` spec expression exactly.
* `magnetization_half`: for `J = 1/2` (`N = 1`), `M = n g μ_B/2 · tanh(g e ħ B/(4 m_e kT))`,
  for every `B` (no `B ≠ 0` hypothesis).
* `meanM_div_tendsto_zero`: `⟨m⟩/y → J(J+1)/3` as `y → 0` (the slope at zero field is the
  variance `Σ m²/(2J+1) = J(J+1)/3`); hence `curie_B` (`M ÷ Curie form → 1` as `B → 0`)
  and `curie_T` (the same as `T → ∞`).
* `meanM_tendsto_atTop`: `⟨m⟩ → J` as `y → ∞`; hence `saturation_B` (`M → n g μ_B J` as
  `B → ∞`) and `saturation_T` (as `T → 0⁺`).

## Assumptions

As definitions, never axioms: the Zeeman ladder `E_m = −g μ_B B m` with
`m = −J..J` in integer steps (quantum mechanics of angular momentum); independent ions
(no exchange interaction), so `M = n ⟨μ⟩`; the canonical ensemble with `β = 1/(kT)`.

## Not proved

The quantum mechanics behind the Zeeman ladder and the Landé
factor; that a real salt is an ideal paramagnet (it is not near its ordering temperature).

## References

* L. Brillouin, *J. Phys. Radium* 8, 74 (1927) — the Brillouin function.
* C. Kittel, *Introduction to Solid State Physics*, 8th ed. (2005), ch. 11 (Langevin and
  Brillouin paramagnetism; Curie law) — equation numbers to check.
* F. Reif, *Fundamentals of Statistical and Thermal Physics* (1965), §7.8 (paramagnetism,
  Brillouin function) — section number to check.
* P. Curie, *Ann. Chim. Phys.* 5, 289 (1895) — the `1/T` law.
-/

noncomputable section

namespace Stoodfast.Physics.StatMech.Paramagnet

open Real Filter Topology Set Finset Stoodfast.Physics.StatMech

/-! ## Definitions -/

/-- The magnetic quantum number of state `k`: `m_k = k − N/2` (so `m = −J..J`, `N = 2J`). -/
def mval (N : ℕ) (k : Fin (N + 1)) : ℝ := (k : ℝ) - N / 2

/-- Zeeman energies `E_m = −g μ_B B m`. -/
def zeeman (N : ℕ) (g μB B : ℝ) (k : Fin (N + 1)) : ℝ := -(g * μB * B) * mval N k

/-- Canonical mean magnetic moment along the field, `⟨μ⟩ = ⟨g μ_B m⟩` (Boltzmann weights of
`Canonical.lean` at inverse temperature `β`). -/
def meanMoment (N : ℕ) (g μB B β : ℝ) : ℝ :=
  mean (fun k => g * μB * mval N k) (zeeman N g μB B) β

/-- `Σ_m e^{y m}` (the partition function as a function of `y = β g μ_B B`). -/
def partitionSum (N : ℕ) (y : ℝ) : ℝ := ∑ k : Fin (N + 1), exp (y * mval N k)

/-- `Σ_m m e^{y m}`. -/
def momentSum (N : ℕ) (y : ℝ) : ℝ := ∑ k : Fin (N + 1), mval N k * exp (y * mval N k)

/-- Mean of `m`: `⟨m⟩(y) = Σ m e^{ym} / Σ e^{ym}`. -/
def meanM (N : ℕ) (y : ℝ) : ℝ := momentSum N y / partitionSum N y

/-- The Brillouin function `B_J(x) = (2J+1)/(2J) coth((2J+1)x/(2J)) − 1/(2J) coth(x/(2J))`. -/
def brillouin (J x : ℝ) : ℝ :=
  (2 * J + 1) / (2 * J) * cosh ((2 * J + 1) * x / (2 * J)) / sinh ((2 * J + 1) * x / (2 * J)) -
    1 / (2 * J) * cosh (x / (2 * J)) / sinh (x / (2 * J))

/-! ## Link to the canonical ensemble -/

/-- `Σ_m e^{y m} > 0`. -/
theorem partitionSum_pos (N : ℕ) (y : ℝ) : 0 < partitionSum N y :=
  Finset.sum_pos (fun _ _ => exp_pos _) univ_nonempty

/-- The canonical mean moment is `g μ_B ⟨m⟩(y)` at `y = β g μ_B B`. -/
theorem meanMoment_eq (N : ℕ) (g μB B β : ℝ) :
    meanMoment N g μB B β = g * μB * meanM N (β * (g * μB * B)) := by
  rw [meanMoment, mean_eq_div, partitionFunction_eq_sum, tsum_fintype, meanM, momentSum,
    partitionSum, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [zeeman]; ring_nf
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [zeeman]; ring_nf

/-! ## Closed form -/

/-- Geometric series: `Σ_m e^{y m} = sinh((N+1)y/2) / sinh(y/2)` for `y ≠ 0`. -/
theorem partitionSum_eq (N : ℕ) {y : ℝ} (hy : y ≠ 0) :
    partitionSum N y = sinh ((N + 1) * y / 2) / sinh (y / 2) := by
  have hterm : ∀ k : ℕ, exp (y * ((k : ℝ) - N / 2)) = exp (-(y * N / 2)) * exp y ^ k := by
    intro k; rw [← exp_nat_mul, ← exp_add]; congr 1; ring
  rw [partitionSum]
  simp only [mval]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => exp (y * ((k : ℝ) - N / 2))) (N + 1)]
  simp only [hterm, ← Finset.mul_sum]
  have hey : exp y ≠ 1 := fun h => hy ((exp_eq_one_iff y).1 h)
  rw [geom_sum_eq hey]
  set u := exp (y / 2) with hu
  have hu0 : 0 < u := exp_pos _
  have e1 : exp y = u ^ 2 := by rw [hu, ← exp_nat_mul]; congr 1; push_cast; ring
  have e2 : exp (-(y * N / 2)) = (u ^ N)⁻¹ := by
    rw [hu, ← exp_nat_mul, ← exp_neg]; congr 1; ring
  have e3 : exp ((N + 1) * y / 2) = u ^ (N + 1) := by
    rw [hu, ← exp_nat_mul]; congr 1; push_cast; ring
  have e4 : exp (-((N + 1) * y / 2)) = (u ^ (N + 1))⁻¹ := by rw [exp_neg, e3]
  have e5 : exp (-(y / 2)) = u⁻¹ := by rw [exp_neg]
  rw [sinh_eq, sinh_eq, e1, e2, e3, e4, e5, ← hu]
  have hu1 : u ^ 2 - 1 ≠ 0 := by rw [← e1]; exact sub_ne_zero.2 hey
  have hu2 : u ^ 2 - 1 = (u - 1) * (u + 1) := by ring
  have hu3 : u - 1 ≠ 0 := by intro h; apply hu1; rw [hu2, h, zero_mul]
  field_simp
  ring

/-- `d/dy Σ_m e^{y m} = Σ_m m e^{y m}` (`momentSum`). -/
lemma hasDerivAt_partitionSum (N : ℕ) (y : ℝ) :
    HasDerivAt (partitionSum N) (momentSum N y) y := by
  unfold partitionSum momentSum
  refine HasDerivAt.fun_sum fun k _ => ?_
  have := ((hasDerivAt_id' y).mul_const (mval N k)).exp
  convert this using 1; ring

/-- `⟨m⟩ = ((N+1)/2) coth((N+1)y/2) − (1/2) coth(y/2)` for `y ≠ 0`. -/
theorem meanM_eq (N : ℕ) {y : ℝ} (hy : y ≠ 0) :
    meanM N y = (N + 1) / 2 * cosh ((N + 1) * y / 2) / sinh ((N + 1) * y / 2) -
      1 / 2 * cosh (y / 2) / sinh (y / 2) := by
  set a : ℝ := (N + 1) / 2 with ha
  have ha0 : 0 < a := by positivity
  have hsa : sinh (a * y) ≠ 0 := sinh_ne_zero.2 (mul_ne_zero ha0.ne' hy)
  have hs2 : sinh (y / 2) ≠ 0 := sinh_ne_zero.2 (div_ne_zero hy two_ne_zero)
  have harg : ∀ t : ℝ, (N + 1) * t / 2 = a * t := fun t => by rw [ha]; ring
  -- the closed form `C(t) = sinh(a t)/sinh(t/2)` and its derivative
  let C : ℝ → ℝ := fun t => sinh (a * t) / sinh (t / 2)
  have hC : HasDerivAt C ((cosh (a * y) * a * sinh (y / 2) -
      sinh (a * y) * (cosh (y / 2) * (1 / 2))) / sinh (y / 2) ^ 2) y := by
    have h1 : HasDerivAt (fun t => sinh (a * t)) (cosh (a * y) * a) y := by
      have := ((hasDerivAt_id' y).const_mul a).sinh
      convert this using 1; ring
    have h2 : HasDerivAt (fun t => sinh (t / 2)) (cosh (y / 2) * (1 / 2)) y := by
      have := ((hasDerivAt_id' y).div_const 2).sinh
      convert this using 1
    exact h1.div h2 hs2
  have heq : partitionSum N =ᶠ[𝓝 y] C := by
    filter_upwards [isOpen_ne.mem_nhds hy] with t ht
    rw [partitionSum_eq N ht, harg]
  have hS := hasDerivAt_partitionSum N y
  have hd : momentSum N y = (cosh (a * y) * a * sinh (y / 2) -
      sinh (a * y) * (cosh (y / 2) * (1 / 2))) / sinh (y / 2) ^ 2 :=
    hS.unique (hC.congr_of_eventuallyEq heq)
  rw [meanM, hd, partitionSum_eq N hy]
  simp only [harg]
  field_simp

/-- In terms of the Brillouin function: `⟨m⟩ = J · B_J(J y)` with `J = N/2 > 0`. -/
theorem meanM_eq_brillouin {N : ℕ} {J : ℝ} (hJ : 2 * J = N) (hN : 1 ≤ N) {y : ℝ}
    (hy : y ≠ 0) : meanM N y = J * brillouin J (J * y) := by
  have hJ0 : J ≠ 0 := by
    intro h; rw [h, mul_zero] at hJ; have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [meanM_eq N hy, brillouin, ← hJ]
  have h1 : (2 * J + 1) * (J * y) / (2 * J) = (2 * J + 1) * y / 2 := by field_simp
  have h2 : J * y / (2 * J) = y / 2 := by field_simp
  rw [h1, h2]
  field_simp

/-! ## The spec: Brillouin magnetization -/

/-- **Brillouin magnetization** (`materials/brillouin-magnetization`, exact): with
`μ_B = eħ/(2m_e)`, `n` ions per volume and `2J = N ≥ 1`, the canonical magnetization
`M = n ⟨μ⟩` is the spec's expression. -/
theorem magnetization_eq {N : ℕ} {J : ℝ} (hJ : 2 * J = N) (hN : 1 ≤ N)
    {n g e hbar m_e k_B T B : ℝ} (hk : 0 < k_B) (hT : 0 < T) (hme : m_e ≠ 0)
    (hy : g * (e * hbar / (2 * m_e)) * B ≠ 0) :
    n * meanMoment N g (e * hbar / (2 * m_e)) B (1 / (k_B * T)) =
      n * g * (e * hbar / (2 * m_e)) * J *
        ((2 * J + 1) / (2 * J) * cosh ((2 * J + 1) * g * e * hbar * B / (4 * m_e * k_B * T)) /
            sinh ((2 * J + 1) * g * e * hbar * B / (4 * m_e * k_B * T)) -
          1 / (2 * J) * cosh (g * e * hbar * B / (4 * m_e * k_B * T)) /
            sinh (g * e * hbar * B / (4 * m_e * k_B * T))) := by
  have hJ0 : J ≠ 0 := by
    intro h; rw [h, mul_zero] at hJ; have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  set y := 1 / (k_B * T) * (g * (e * hbar / (2 * m_e)) * B) with hydef
  have hy0 : y ≠ 0 := mul_ne_zero (by positivity) hy
  rw [meanMoment_eq, meanM_eq N hy0, ← hJ]
  have h1 : (2 * J + 1) * y / 2 = (2 * J + 1) * g * e * hbar * B / (4 * m_e * k_B * T) := by
    rw [hydef]; field_simp; ring
  have h2 : y / 2 = g * e * hbar * B / (4 * m_e * k_B * T) := by
    rw [hydef]; field_simp; ring
  rw [h1, h2]
  field_simp

/-- **Spin ½** (`N = 1`): `M = n g μ_B/2 · tanh(g e ħ B/(4 m_e k T))`, for every field. -/
theorem magnetization_half {n g e hbar m_e k_B T B : ℝ} (hk : 0 < k_B) (hT : 0 < T)
    (hme : m_e ≠ 0) :
    n * meanMoment 1 g (e * hbar / (2 * m_e)) B (1 / (k_B * T)) =
      n * g * (e * hbar / (2 * m_e)) / 2 * tanh (g * e * hbar * B / (4 * m_e * k_B * T)) := by
  rw [meanMoment_eq, meanM, momentSum, partitionSum, Fin.sum_univ_two, Fin.sum_univ_two, tanh_eq]
  simp only [mval, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
  set z := g * e * hbar * B / (4 * m_e * k_B * T) with hz
  have h1 : 1 / (k_B * T) * (g * (e * hbar / (2 * m_e)) * B) * (0 - 1 / 2) = -z := by
    rw [hz]; field_simp; ring
  have h2 : 1 / (k_B * T) * (g * (e * hbar / (2 * m_e)) * B) * (1 - 1 / 2) = z := by
    rw [hz]; field_simp; ring
  rw [h1, h2]
  have := exp_pos z; have := exp_pos (-z)
  field_simp
  ring

/-- The spec's general expression at `J = 1/2` agrees with the two-level `tanh` form
(identity `2 coth 2z − coth z = tanh z`, for `z ≠ 0`). -/
theorem spec_half_eq_tanh {z : ℝ} (hz : z ≠ 0) :
    (1 / 2 : ℝ) * ((2 * (1 / 2) + 1) / (2 * (1 / 2)) * cosh ((2 * (1 / 2) + 1) * z) /
        sinh ((2 * (1 / 2) + 1) * z) - 1 / (2 * (1 / 2)) * cosh z / sinh z) =
      tanh z / 2 := by
  norm_num
  rw [tanh_eq_sinh_div_cosh, cosh_two_mul, sinh_two_mul]
  have hs : sinh z ≠ 0 := sinh_ne_zero.2 hz
  have hc : cosh z ≠ 0 := (cosh_pos z).ne'
  field_simp
  ring

/-! ## Weak field: Curie's law -/

/-- `Σ_{k<n} k = n (n − 1)/2`. -/
lemma sum_range_cast (n : ℕ) : ∑ k ∈ range n, (k : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- `Σ_{k<n} k² = n (n − 1)(2n − 1)/6`. -/
lemma sum_range_cast_sq (n : ℕ) : ∑ k ∈ range n, (k : ℝ) ^ 2 = n * (n - 1) * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- The magnetic quantum numbers `m = −J..J` sum to `0`. -/
lemma sum_mval (N : ℕ) : ∑ k : Fin (N + 1), mval N k = 0 := by
  simp only [mval]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (k : ℝ) - N / 2) (N + 1), sum_sub_distrib,
    sum_range_cast, sum_const, card_range, nsmul_eq_mul]
  push_cast; ring

/-- `Σ_m m² = (N + 1) · N (N + 2)/12`, i.e. `(2J + 1) J (J + 1)/3`. -/
lemma sum_mval_sq (N : ℕ) :
    ∑ k : Fin (N + 1), mval N k ^ 2 = (N + 1) * (N * (N + 2) / 12) := by
  simp only [mval]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ((k : ℝ) - N / 2) ^ 2) (N + 1)]
  have : ∀ k : ℕ, ((k : ℝ) - N / 2) ^ 2 = (k : ℝ) ^ 2 - N * k + N ^ 2 / 4 := fun k => by ring
  simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_range_cast,
    sum_range_cast_sq, sum_const, card_range, nsmul_eq_mul]
  push_cast; ring

/-- At zero field `⟨m⟩` has slope `Σ m²/(2J+1) = J(J+1)/3` (`J = N/2`); so `⟨m⟩/y → J(J+1)/3`. -/
theorem meanM_div_tendsto_zero (N : ℕ) :
    Tendsto (fun y => meanM N y / y) (𝓝[≠] 0) (𝓝 (N * (N + 2) / 12)) := by
  have hS := hasDerivAt_partitionSum N 0
  have hM : HasDerivAt (momentSum N) (∑ k : Fin (N + 1), mval N k ^ 2) 0 := by
    have : HasDerivAt (momentSum N) (∑ k : Fin (N + 1), mval N k * (exp (0 * mval N k) *
        (1 * mval N k))) 0 := by
      unfold momentSum
      exact HasDerivAt.fun_sum fun k _ =>
        (((hasDerivAt_id' (0 : ℝ)).mul_const (mval N k)).exp).const_mul (mval N k)
    convert this using 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp; ring
  have hS0 : partitionSum N 0 = N + 1 := by simp [partitionSum]
  have hM0 : momentSum N 0 = 0 := by simp [momentSum, sum_mval]
  have hD := hM.div hS (by rw [hS0]; positivity)
  rw [hS0, hM0, sum_mval_sq] at hD
  have hlim := hD.tendsto_slope_zero
  have hm0 : meanM N 0 = 0 := by rw [meanM, hM0, zero_div]
  have hval : (((N : ℝ) + 1) * (N * (N + 2) / 12) * (N + 1) - 0 * 0) / (N + 1) ^ 2 =
      ((N : ℝ) * (N + 2) / 12) := by field_simp; ring
  rw [hval] at hlim
  refine hlim.congr fun t => ?_
  simp only [zero_add, smul_eq_mul, Pi.div_apply]
  rw [hM0, zero_div, sub_zero, meanM]; ring

/-- **Curie's law, weak field**: at fixed `T`, `M ÷ (n g² μ_B² J(J+1) B/(3kT)) → 1` as `B → 0`,
with `μ_B = eħ/(2m_e)` and `2J = N`. -/
theorem curie_B {N : ℕ} {J : ℝ} (hJ : 2 * J = N) (hN : 1 ≤ N)
    {n g e hbar m_e k_B T : ℝ} (hn : n ≠ 0) (hk : 0 < k_B) (hT : 0 < T)
    (hμ : g * (e * hbar / (2 * m_e)) ≠ 0) :
    Tendsto (fun B => n * meanMoment N g (e * hbar / (2 * m_e)) B (1 / (k_B * T)) /
      (n * g ^ 2 * (e * hbar / (2 * m_e)) ^ 2 * J * (J + 1) * B / (3 * k_B * T)))
      (𝓝[≠] 0) (𝓝 1) := by
  set μ := g * (e * hbar / (2 * m_e)) with hμdef
  set c := 1 / (k_B * T) * μ with hc
  have hc0 : c ≠ 0 := mul_ne_zero (by positivity) hμ
  have hJ0 : 0 < J * (J + 1) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hy : Tendsto (fun B : ℝ => c * B) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun B : ℝ => c * B) (𝓝 0) (𝓝 (c * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with B hB using mul_ne_zero hc0 hB
  have hlim := ((meanM_div_tendsto_zero N).comp hy).div_const (J * (J + 1) / 3)
  have hv : (N : ℝ) * (N + 2) / 12 / (J * (J + 1) / 3) = 1 := by
    rw [← hJ, div_eq_one_iff_eq (div_pos hJ0 (by norm_num)).ne']; ring
  rw [hv] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with B hB
  have hB : B ≠ 0 := hB
  simp only [Function.comp]
  rw [meanMoment_eq]
  rw [hc]
  have : g ^ 2 * (e * hbar / (2 * m_e)) ^ 2 = μ * μ := by rw [hμdef]; ring
  have hkT : k_B * T ≠ 0 := by positivity
  rw [show n * g ^ 2 * (e * hbar / (2 * m_e)) ^ 2 * J * (J + 1) * B / (3 * k_B * T) =
    n * (μ * μ) * J * (J + 1) * B / (3 * k_B * T) by rw [← this]; ring]
  rw [← hμdef]
  field_simp

/-- **Curie's law, high temperature**: at fixed `B ≠ 0`, the same ratio `→ 1` as `T → ∞`. -/
theorem curie_T {N : ℕ} {J : ℝ} (hJ : 2 * J = N) (hN : 1 ≤ N)
    {n g e hbar m_e k_B B : ℝ} (hn : n ≠ 0) (hk : 0 < k_B) (hB : B ≠ 0)
    (hμ : g * (e * hbar / (2 * m_e)) ≠ 0) :
    Tendsto (fun T => n * meanMoment N g (e * hbar / (2 * m_e)) B (1 / (k_B * T)) /
      (n * g ^ 2 * (e * hbar / (2 * m_e)) ^ 2 * J * (J + 1) * B / (3 * k_B * T)))
      atTop (𝓝 1) := by
  set μ := g * (e * hbar / (2 * m_e)) with hμdef
  set c := μ * B / k_B with hc
  have hc0 : c ≠ 0 := div_ne_zero (mul_ne_zero hμ hB) hk.ne'
  have hJ0 : 0 < J * (J + 1) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hy : Tendsto (fun T : ℝ => c / T) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with T hT using div_ne_zero hc0 hT.ne'
  have hlim := ((meanM_div_tendsto_zero N).comp hy).div_const (J * (J + 1) / 3)
  have hv : (N : ℝ) * (N + 2) / 12 / (J * (J + 1) / 3) = 1 := by
    rw [← hJ, div_eq_one_iff_eq (div_pos hJ0 (by norm_num)).ne']; ring
  rw [hv] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  simp only [Function.comp]
  rw [meanMoment_eq]
  have harg : 1 / (k_B * T) * (μ * B) = c / T := by rw [hc]; field_simp
  rw [harg]
  have : g ^ 2 * (e * hbar / (2 * m_e)) ^ 2 = μ * μ := by rw [hμdef]; ring
  rw [show n * g ^ 2 * (e * hbar / (2 * m_e)) ^ 2 * J * (J + 1) * B / (3 * k_B * T) =
    n * (μ * μ) * J * (J + 1) * B / (3 * k_B * T) by rw [← this]; ring]
  rw [← hμdef, hc]
  have hT0 : T ≠ 0 := hT.ne'
  have hk0 : k_B ≠ 0 := hk.ne'
  field_simp

/-! ## Strong field: saturation -/

/-- `coth u → 1` as `u → ∞`. -/
lemma coth_tendsto_atTop : Tendsto (fun u => cosh u / sinh u) atTop (𝓝 1) := by
  have h1 : Tendsto (fun u : ℝ => (1 + exp (-u) ^ 2) / (1 - exp (-u) ^ 2)) atTop
      (𝓝 ((1 + 0 ^ 2) / (1 - 0 ^ 2))) :=
    ((tendsto_const_nhds.add (tendsto_exp_neg_atTop_nhds_zero.pow 2)).div
      (tendsto_const_nhds.sub (tendsto_exp_neg_atTop_nhds_zero.pow 2)) (by norm_num))
  norm_num at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [cosh_eq, sinh_eq, exp_neg]
  have he : 1 < exp u := one_lt_exp_iff.2 hu
  have : exp u ^ 2 - 1 ≠ 0 := by nlinarith
  have hne : 1 - (exp u)⁻¹ ^ 2 ≠ 0 := by
    rw [inv_pow]; intro h
    have : (exp u ^ 2)⁻¹ = 1 := by linarith
    have : exp u ^ 2 = 1 := by simpa using this
    nlinarith
  field_simp

/-- `⟨m⟩ → J = N/2` as `y → ∞`. -/
theorem meanM_tendsto_atTop (N : ℕ) : Tendsto (meanM N) atTop (𝓝 ((N : ℝ) / 2)) := by
  set a : ℝ := (N + 1) / 2 with ha
  have ha0 : 0 < a := by positivity
  have h1 := (coth_tendsto_atTop.comp (tendsto_id.const_mul_atTop ha0)).const_mul a
  have h2 := (coth_tendsto_atTop.comp
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))).const_mul (1 / 2 : ℝ)
  have h := h1.sub h2
  have hv : a * 1 - 1 / 2 * 1 = (N : ℝ) / 2 := by rw [ha]; ring
  rw [hv] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  simp only [Function.comp, id]
  rw [meanM_eq N hy.ne']
  have : (N + 1) * y / 2 = a * y := by rw [ha]; ring
  rw [this]; ring

/-- **Saturation, strong field**: at fixed `T`, `M → n g μ_B J` as `B → ∞` (`g μ_B > 0`). -/
theorem saturation_B {N : ℕ} {J : ℝ} (hJ : 2 * J = N) {n g e hbar m_e k_B T : ℝ} (hk : 0 < k_B)
    (hT : 0 < T) (hμ : 0 < g * (e * hbar / (2 * m_e))) :
    Tendsto (fun B => n * meanMoment N g (e * hbar / (2 * m_e)) B (1 / (k_B * T))) atTop
      (𝓝 (n * g * (e * hbar / (2 * m_e)) * J)) := by
  have hc : 0 < 1 / (k_B * T) * g * (e * hbar / (2 * m_e)) := by
    rw [mul_assoc]; positivity
  have h := ((meanM_tendsto_atTop N).comp (tendsto_id.const_mul_atTop hc)).const_mul
    (n * (g * (e * hbar / (2 * m_e))))
  have hv : n * (g * (e * hbar / (2 * m_e))) * ((N : ℝ) / 2) =
      n * g * (e * hbar / (2 * m_e)) * J := by
    rw [← hJ]; ring
  rw [hv] at h
  refine h.congr fun B => ?_
  simp only [Function.comp, id]
  rw [meanMoment_eq]; ring_nf

/-- **Saturation, low temperature**: at fixed `B` with `g μ_B B > 0`, `M → n g μ_B J` as
`T → 0⁺`. -/
theorem saturation_T {N : ℕ} {J : ℝ} (hJ : 2 * J = N) {n g e hbar m_e k_B B : ℝ} (hk : 0 < k_B)
    (hμ : 0 < g * (e * hbar / (2 * m_e)) * B) :
    Tendsto (fun T => n * meanMoment N g (e * hbar / (2 * m_e)) B (1 / (k_B * T))) (𝓝[>] 0)
      (𝓝 (n * g * (e * hbar / (2 * m_e)) * J)) := by
  have hc : 0 < g * (e * hbar / (2 * m_e)) * B / k_B := div_pos hμ hk
  have hy : Tendsto (fun T : ℝ => g * (e * hbar / (2 * m_e)) * B / k_B * T⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop hc
  have h := ((meanM_tendsto_atTop N).comp hy).const_mul (n * (g * (e * hbar / (2 * m_e))))
  have hv : n * (g * (e * hbar / (2 * m_e))) * ((N : ℝ) / 2) =
      n * g * (e * hbar / (2 * m_e)) * J := by
    rw [← hJ]; ring
  rw [hv] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have hT0 : (T : ℝ) ≠ 0 := ne_of_gt hT
  simp only [Function.comp]
  rw [meanMoment_eq]
  have : 1 / (k_B * T) * (g * (e * hbar / (2 * m_e)) * B) =
      g * (e * hbar / (2 * m_e)) * B / k_B * T⁻¹ := by field_simp
  rw [this]; ring

/-! ## Units -/

open Dim in
/-- `μ_B = eħ/(2m_e)` has the dimension of a magnetic moment, A m² (= J T⁻¹). -/
theorem dim_muB : charge * SI.dim_h / M = I * L ^ (2 : ℤ) := by dim_eq

open Dim in
/-- `g μ_B B/(k_B T)` is dimensionless, with `B` in tesla = kg s⁻² A⁻¹. -/
theorem dim_y : (I * L ^ (2 : ℤ)) * (M * T ^ (-2 : ℤ) * I⁻¹) / (SI.dim_k * Θ) = (1 : Dim) := by
  dim_eq

open Dim in
/-- `n μ_B` (ions per m³ times A m²) is a magnetization, A m⁻¹. -/
theorem dim_M : L ^ (-3 : ℤ) * (I * L ^ (2 : ℤ)) = I * L⁻¹ := by dim_eq

end Stoodfast.Physics.StatMech.Paramagnet

end

#print axioms Stoodfast.Physics.StatMech.Paramagnet.partitionSum_eq
#print axioms Stoodfast.Physics.StatMech.Paramagnet.meanM_eq_brillouin
#print axioms Stoodfast.Physics.StatMech.Paramagnet.magnetization_eq
#print axioms Stoodfast.Physics.StatMech.Paramagnet.magnetization_half
#print axioms Stoodfast.Physics.StatMech.Paramagnet.curie_B
#print axioms Stoodfast.Physics.StatMech.Paramagnet.curie_T
#print axioms Stoodfast.Physics.StatMech.Paramagnet.saturation_B
#print axioms Stoodfast.Physics.StatMech.Paramagnet.saturation_T
