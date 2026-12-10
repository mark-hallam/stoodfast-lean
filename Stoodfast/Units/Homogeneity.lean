/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Constants

/-!
# Units layer · dimensional homogeneity

Two general facts that the formula files kept re-checking one case at a time.

**1. Arguments of `exp` and `log` are pure numbers.** A Boltzmann factor `exp (−E/(k_B T))`,
an Arrhenius factor `exp (−Eₐ/(R T))` or a ratio `x/x₀` inside a logarithm is only meaningful
when the argument is dimensionless. The lemmas here say exactly when that happens:
`d / (k_B T)` is dimensionless **if and only if** `d` is an energy, `d / (R T)` if and only
if `d` is a molar energy, and `a / b` if and only if `a = b`. A formula file then states the
physical reason ("`ħω` is an energy") rather than redoing the exponent arithmetic.

**2. Monomials and the Buckingham π theorem.** A product of rational powers
`d₁^{a₁} ⋯ dₙ^{aₙ}` of dimensions has exponent vector `∑ aᵢ · exp(dᵢ)`: the map from the
powers `a` to the dimension is ℚ-linear (`exponentMap`). So the dimensionless monomials
(the "π groups") are exactly its kernel, and by rank–nullity there are
`n − rank` independent ones (`buckingham_pi`). Since there are only seven base quantities,
any eight or more quantities admit a nontrivial dimensionless group (`exists_pi_group`).

Sources: E. Buckingham, "On physically similar systems; illustrations of the use of
dimensional equations", *Physical Review* 4 (1914) 345–376; G. I. Barenblatt, *Scaling,
Self-similarity, and Intermediate Asymptotics* (Cambridge University Press, 1996),
Chapter 1 (the π theorem as a statement of linear algebra); BIPM, *SI Brochure*,
9th ed. (2019), Section 2.3.3.

## Main results

* `Dim.div_eq_one_iff`, `Dim.div_self_eq_one`: a ratio of two quantities is a pure number
  exactly when they have the same dimension.
* `Dim.div_kT_eq_one_iff`: `d / (k_B T)` is a pure number iff `d` is an energy.
* `Dim.div_RT_eq_one_iff`: `d / (R T)` is a pure number iff `d` is a molar energy.
* `Dim.exp_monomial`: the exponents of a monomial are the linear combination of exponents.
* `Dim.monomial_dimensionless_iff`: a monomial is dimensionless iff its powers lie in the
  kernel of `exponentMap`.
* `Dim.buckingham_pi`: the dimensionless monomials form a ℚ-vector space of dimension
  `n − rank`.
* `Dim.exists_pi_group`: eight or more quantities always admit a nontrivial dimensionless
  monomial.
-/

noncomputable section

namespace Stoodfast.Dim

open SI

/-- The seven SI base quantities form a finite type (used for the rank bound below). -/
instance : Fintype Base where
  elems := {.length, .mass, .time, .current, .temperature, .amount, .luminousIntensity}
  complete x := by cases x <;> simp

/-! ## Pure-number arguments -/

/-- A ratio `a / b` of dimensions is dimensionless exactly when `a = b`. -/
theorem div_eq_one_iff {a b : Dim} : a / b = 1 ↔ a = b := div_eq_one

/-- The ratio of two quantities of the same dimension is a pure number. -/
theorem div_self_eq_one (a : Dim) : a / a = 1 := div_self' a

/-- **Boltzmann factors.** `d / (k_B T)` is dimensionless if and only if `d` is an energy. -/
theorem div_kT_eq_one_iff {d : Dim} : d / (dim_k * Θ) = 1 ↔ d = energy := by
  rw [div_eq_one_iff]
  constructor <;> intro h <;> rw [h] <;> dim_eq

/-- **Arrhenius and van 't Hoff factors.** `d / (R T)` is dimensionless if and only if `d` is
a molar energy. -/
theorem div_RT_eq_one_iff {d : Dim} : d / (molarEntropy * Θ) = 1 ↔ d = molarEnergy := by
  rw [div_eq_one_iff]
  constructor <;> intro h <;> rw [h] <;> dim_eq

/-! ## Monomials and the Buckingham π theorem -/

variable {ι : Type*} [Fintype ι]

/-- The monomial `∏ᵢ dᵢ^{aᵢ}` with rational powers `a`. -/
def monomial (d : ι → Dim) (a : ι → ℚ) : Dim := ∏ i, (d i).qpow (a i)

/-- Exponent of a single base quantity in a finite product of dimensions. -/
theorem exp_prod {κ : Type*} (s : Finset κ) (f : κ → Dim) (b : Base) :
    (∏ i ∈ s, f i).exp b = ∑ i ∈ s, (f i).exp b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, exp_mul, ih]

/-- The exponents of a monomial are the corresponding linear combination of exponents. -/
@[simp] theorem exp_monomial (d : ι → Dim) (a : ι → ℚ) (b : Base) :
    (monomial d a).exp b = ∑ i, a i * (d i).exp b := by
  simp [monomial, exp_prod]

/-- Powers add when monomials multiply. -/
theorem monomial_add (d : ι → Dim) (a a' : ι → ℚ) :
    monomial d (a + a') = monomial d a * monomial d a' := by
  ext b; simp [Finset.sum_add_distrib, add_mul]

/-- The monomial with all powers zero is dimensionless. -/
theorem monomial_zero (d : ι → Dim) : monomial d 0 = 1 := by
  ext b; simp

/-- Raising a monomial to a rational power scales every power. -/
theorem monomial_smul (d : ι → Dim) (q : ℚ) (a : ι → ℚ) :
    monomial d (q • a) = (monomial d a).qpow q := by
  ext b
  simp only [exp_monomial, Pi.smul_apply, smul_eq_mul, exp_qpow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The ℚ-linear map sending the powers `a` to the exponent vector of `∏ᵢ dᵢ^{aᵢ}`. -/
def exponentMap (d : ι → Dim) : (ι → ℚ) →ₗ[ℚ] (Base → ℚ) where
  toFun a b := ∑ i, a i * (d i).exp b
  map_add' a a' := by ext b; simp [Finset.sum_add_distrib, add_mul]
  map_smul' q a := by
    ext b
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- `exponentMap d a` is the exponent vector of the monomial `∏ dᵢ^{aᵢ}`. -/
@[simp] theorem exponentMap_apply (d : ι → Dim) (a : ι → ℚ) (b : Base) :
    exponentMap d a b = (monomial d a).exp b := by
  simp [exponentMap]

/-- A monomial has dimension `e` exactly when its exponent vector is that of `e`. -/
theorem monomial_eq_iff (d : ι → Dim) (a : ι → ℚ) (e : Dim) :
    monomial d a = e ↔ exponentMap d a = fun b => e.exp b := by
  constructor
  · rintro rfl; ext b; simp
  · intro h; ext b; rw [← exponentMap_apply, h]

/-- **π groups.** The monomial `∏ dᵢ^{aᵢ}` is dimensionless exactly when the powers `a` lie in
the kernel of `exponentMap d`. -/
theorem monomial_dimensionless_iff (d : ι → Dim) (a : ι → ℚ) :
    Dimensionless (monomial d a) ↔ a ∈ LinearMap.ker (exponentMap d) := by
  rw [Dimensionless, monomial_eq_iff, LinearMap.mem_ker]
  constructor <;> intro h <;> ext b <;> simpa using congrFun h b

/-- The rank of the dimensional matrix is at most seven, the number of SI base quantities. -/
theorem finrank_range_exponentMap_le (d : ι → Dim) :
    Module.finrank ℚ (LinearMap.range (exponentMap d)) ≤ 7 := by
  have h := Submodule.finrank_le (LinearMap.range (exponentMap d))
  have h7 : Module.finrank ℚ (Base → ℚ) = 7 := by
    rw [Module.finrank_fintype_fun_eq_card]; rfl
  omega

/-- **The Buckingham π theorem** (linear-algebra form; Buckingham 1914, Barenblatt 1996,
Section 1.2). The powers giving dimensionless monomials form a ℚ-vector space whose dimension
is the number of quantities minus the rank of their dimensional matrix. -/
theorem buckingham_pi (d : ι → Dim) :
    Module.finrank ℚ (LinearMap.ker (exponentMap d)) =
      Fintype.card ι - Module.finrank ℚ (LinearMap.range (exponentMap d)) := by
  have h := LinearMap.finrank_range_add_finrank_ker (exponentMap d)
  rw [Module.finrank_fintype_fun_eq_card] at h
  omega

/-- **Eight quantities always make a π group.** If there are more quantities than the seven
base quantities, some nontrivial monomial of them is dimensionless. -/
theorem exists_pi_group (d : ι → Dim) (h : 7 < Fintype.card ι) :
    ∃ a : ι → ℚ, a ≠ 0 ∧ Dimensionless (monomial d a) := by
  have hpos : 0 < Module.finrank ℚ (LinearMap.ker (exponentMap d)) := by
    rw [buckingham_pi]
    have := finrank_range_exponentMap_le d
    omega
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp hpos)
  exact ⟨a, ha0, (monomial_dimensionless_iff d a).2 ha⟩

end Stoodfast.Dim

end

#print axioms Stoodfast.Dim.div_kT_eq_one_iff
#print axioms Stoodfast.Dim.buckingham_pi
#print axioms Stoodfast.Dim.exists_pi_group
