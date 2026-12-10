/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Dimension
import Stoodfast.Bridge.NulliusKernel

/-!
# Bridge: the Nullius kernel and the Stoodfast units library agree

Nullius checks every candidate law with a small dimension checker (`NulliusKernel`,
copied verbatim in `Stoodfast/Bridge/NulliusKernel.lean`). It stores exponents as raw
`num / den` pairs and compares them with Boolean tests.

This file proves that checker gives **exactly the same verdicts** as the Stoodfast units
library (`Stoodfast.Dim`, a proved commutative group over the seven SI base quantities):

* `Q.beq_iff`, `Dim.beq_iff` — the kernel's equality tests mean true equality of exponents.
* `Dim.toDim_mul`, `Dim.toDim_pow` — the kernel's multiplication and power are the group
  operations of `Stoodfast.Dim`.
* `Ex.dim_eq_dimS` — for every expression, the kernel's dimension is the Stoodfast dimension.
* `homogeneous_iff` (the main theorem) — the kernel accepts `lhs = rhs` exactly when both sides
  have the same Stoodfast dimension.

So Nullius can switch to the Stoodfast library without changing any past verdict.

## Main definitions

* `Q.toRat`, `Dim.toDim`: the rational number and the Stoodfast dimension a kernel exponent
  and a kernel dimension stand for.
* `dimS`: the dimension of a kernel expression, computed in `Stoodfast.Dim`.

## Main results

* `Q.beq_iff`, `Dim.beq_iff`: the kernel's equality tests mean true equality of exponents.
* `Dim.toDim_mul`, `Dim.toDim_pow`: the kernel's multiplication and power are the group
  operations of `Stoodfast.Dim`.
* `dim_ok`: every dimension the kernel computes is well formed.
* `Ex.dim_eq_dimS`: for every expression, the kernel's dimension is the Stoodfast dimension.
* `homogeneous_iff` (the main theorem): the kernel accepts `lhs = rhs` exactly when both sides
  have the same Stoodfast dimension.
-/

noncomputable section

namespace Stoodfast.Bridge

namespace Q

/-- The rational number a kernel exponent stands for. -/
def toRat (a : NulliusKernel.Q) : ℚ := (a.num : ℚ) / (a.den : ℚ)

/-- A kernel exponent is well formed exactly when its denominator is nonzero. -/
lemma ok_iff (a : NulliusKernel.Q) : a.ok = true ↔ a.den ≠ 0 := by
  simp [NulliusKernel.Q.ok]

/-- The kernel's exponent test is true equality of the rational numbers. -/
theorem beq_iff (a b : NulliusKernel.Q) (ha : a.ok = true) (hb : b.ok = true) :
    a.beq b = true ↔ toRat a = toRat b := by
  rw [ok_iff] at ha hb
  have ha' : (a.den : ℚ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b.den : ℚ) ≠ 0 := by exact_mod_cast hb
  simp only [NulliusKernel.Q.beq, beq_iff_eq, toRat, div_eq_div_iff ha' hb']
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

/-- The kernel's sum of two well-formed exponents is well formed. -/
theorem add_ok (a b : NulliusKernel.Q) (ha : a.ok = true) (hb : b.ok = true) :
    (a.add b).ok = true := by
  rw [ok_iff] at *; simp [NulliusKernel.Q.add, ha, hb]

/-- The kernel's product of two well-formed exponents is well formed. -/
theorem mul_ok (a b : NulliusKernel.Q) (ha : a.ok = true) (hb : b.ok = true) :
    (a.mul b).ok = true := by
  rw [ok_iff] at *; simp [NulliusKernel.Q.mul, ha, hb]

/-- For well-formed exponents, the kernel's addition is addition of rational numbers. -/
theorem toRat_add (a b : NulliusKernel.Q) (ha : a.ok = true) (hb : b.ok = true) :
    toRat (a.add b) = toRat a + toRat b := by
  rw [ok_iff] at ha hb
  have ha' : (a.den : ℚ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b.den : ℚ) ≠ 0 := by exact_mod_cast hb
  simp only [toRat, NulliusKernel.Q.add, Int.ofNat_eq_natCast]
  push_cast
  field_simp

/-- The kernel's multiplication of exponents is multiplication of rational numbers. -/
theorem toRat_mul (a b : NulliusKernel.Q) : toRat (a.mul b) = toRat a * toRat b := by
  simp only [toRat, NulliusKernel.Q.mul]
  push_cast
  rw [div_mul_div_comm]

end Q

namespace Dim

open NulliusKernel (Dim)

/-- The Stoodfast dimension a kernel dimension stands for. The kernel's field order is
(kg, m, s, A, K, mol, cd). -/
def toDim (d : NulliusKernel.Dim) : Stoodfast.Dim :=
  Stoodfast.Dim.ofExp fun
    | .length => Q.toRat d.m
    | .mass => Q.toRat d.kg
    | .time => Q.toRat d.s
    | .current => Q.toRat d.A
    | .temperature => Q.toRat d.K
    | .amount => Q.toRat d.mol
    | .luminousIntensity => Q.toRat d.cd

/-- A kernel dimension is well formed exactly when all seven of its exponents are. -/
theorem ok_iff (d : NulliusKernel.Dim) : d.ok = true ↔
    d.kg.ok = true ∧ d.m.ok = true ∧ d.s.ok = true ∧ d.A.ok = true ∧ d.K.ok = true ∧
      d.mol.ok = true ∧ d.cd.ok = true := by
  simp [NulliusKernel.Dim.ok, Bool.and_eq_true, and_assoc]

/-- The kernel's dimension test is true equality in `Stoodfast.Dim`. -/
theorem beq_iff (a b : NulliusKernel.Dim) (ha : a.ok = true) (hb : b.ok = true) :
    a.beq b = true ↔ toDim a = toDim b := by
  rw [ok_iff] at ha hb
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hb
  simp only [NulliusKernel.Dim.beq, Bool.and_eq_true, Q.beq_iff _ _ a1 b1, Q.beq_iff _ _ a2 b2,
    Q.beq_iff _ _ a3 b3, Q.beq_iff _ _ a4 b4, Q.beq_iff _ _ a5 b5, Q.beq_iff _ _ a6 b6,
    Q.beq_iff _ _ a7 b7]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    ext x; cases x <;> simp [toDim, *]
  · intro h
    have e : ∀ x, (toDim a).exp x = (toDim b).exp x := fun x => by rw [h]
    exact ⟨⟨⟨⟨⟨⟨e .mass, e .length⟩, e .time⟩, e .current⟩, e .temperature⟩, e .amount⟩,
      e .luminousIntensity⟩

/-- The kernel's dimensionless dimension is well formed. -/
theorem one_ok : NulliusKernel.Dim.one.ok = true := by decide

/-- The kernel's dimensionless dimension stands for `1` in `Stoodfast.Dim`. -/
theorem toDim_one : toDim NulliusKernel.Dim.one = 1 := by
  ext x; cases x <;> simp [toDim, NulliusKernel.Dim.one, Q.toRat]

/-- The kernel's product of two well-formed dimensions is well formed. -/
theorem mul_ok (a b : NulliusKernel.Dim) (ha : a.ok = true) (hb : b.ok = true) :
    (a.mul b).ok = true := by
  rw [ok_iff] at *
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hb
  exact ⟨Q.add_ok _ _ a1 b1, Q.add_ok _ _ a2 b2, Q.add_ok _ _ a3 b3, Q.add_ok _ _ a4 b4,
    Q.add_ok _ _ a5 b5, Q.add_ok _ _ a6 b6, Q.add_ok _ _ a7 b7⟩

/-- A well-formed kernel dimension raised to a well-formed exponent is well formed. -/
theorem pow_ok (a : NulliusKernel.Dim) (k : NulliusKernel.Q) (ha : a.ok = true)
    (hk : k.ok = true) : (a.pow k).ok = true := by
  rw [ok_iff] at *
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ha
  exact ⟨Q.mul_ok _ _ a1 hk, Q.mul_ok _ _ a2 hk, Q.mul_ok _ _ a3 hk, Q.mul_ok _ _ a4 hk,
    Q.mul_ok _ _ a5 hk, Q.mul_ok _ _ a6 hk, Q.mul_ok _ _ a7 hk⟩

/-- The kernel's product of dimensions is the group product in `Stoodfast.Dim`. -/
theorem toDim_mul (a b : NulliusKernel.Dim) (ha : a.ok = true) (hb : b.ok = true) :
    toDim (a.mul b) = toDim a * toDim b := by
  rw [ok_iff] at ha hb
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hb
  ext x; cases x <;> simp [toDim, NulliusKernel.Dim.mul, Q.toRat_add, *]

/-- The kernel's rational power is `Stoodfast.Dim.qpow`. -/
theorem toDim_pow (a : NulliusKernel.Dim) (k : NulliusKernel.Q) :
    toDim (a.pow k) = (toDim a).qpow (Q.toRat k) := by
  ext x; cases x <;> simp [toDim, NulliusKernel.Dim.pow, Q.toRat_mul, mul_comm]

end Dim

open NulliusKernel (Ex)

open Classical in
/-- The dimension of a kernel expression, computed with the Stoodfast units library
(the same rules as `NulliusKernel.Ex.dim`, but on the proved group `Stoodfast.Dim`). -/
def dimS : Ex → Option Stoodfast.Dim
  | .q _ d => if d.ok = true then some (Dim.toDim d) else none
  | .num => some 1
  | .add a b =>
    match dimS a, dimS b with
    | some x, some y => if x = y then some x else none
    | _, _ => none
  | .mul a b =>
    match dimS a, dimS b with
    | some x, some y => some (x * y)
    | _, _ => none
  | .pow a k =>
    match dimS a with
    | some x => if k.ok = true then some (x.qpow (Q.toRat k)) else none
    | none => none
  | .powe a b =>
    match dimS a, dimS b with
    | some x, some y => if x = 1 ∧ y = 1 then some 1 else none
    | _, _ => none
  | .fn _ a =>
    match dimS a with
    | some x => if x = 1 then some 1 else none
    | none => none

/-- Every dimension the kernel computes is well formed (no zero denominators). -/
theorem dim_ok : ∀ (e : Ex) (d : NulliusKernel.Dim), e.dim = some d → d.ok = true := by
  intro e
  induction e with
  | q n d => intro d' h; simp only [Ex.dim] at h; split_ifs at h with h1; cases h; exact h1
  | num => intro d h; simp only [Ex.dim] at h; cases h; exact Dim.one_ok
  | add a b iha ihb =>
    intro d h; simp only [Ex.dim] at h
    rcases ha : a.dim with _ | x <;> rcases hb : b.dim with _ | y <;>
      simp only [ha, hb, reduceCtorEq] at h
    split_ifs at h; cases h; exact iha _ ha
  | mul a b iha ihb =>
    intro d h; simp only [Ex.dim] at h
    rcases ha : a.dim with _ | x <;> rcases hb : b.dim with _ | y <;>
      simp only [ha, hb, reduceCtorEq, Option.some.injEq] at h
    subst h; exact Dim.mul_ok _ _ (iha x ha) (ihb y hb)
  | pow a k iha =>
    intro d h; simp only [Ex.dim] at h
    rcases ha : a.dim with _ | x <;> simp only [ha, reduceCtorEq] at h
    split_ifs at h with hk; cases h; exact Dim.pow_ok _ _ (iha x ha) hk
  | powe a b iha ihb =>
    intro d h; simp only [Ex.dim] at h
    rcases ha : a.dim with _ | x <;> rcases hb : b.dim with _ | y <;>
      simp only [ha, hb, reduceCtorEq] at h
    split_ifs at h; cases h; exact Dim.one_ok
  | fn s a iha =>
    intro d h; simp only [Ex.dim] at h
    rcases ha : a.dim with _ | x <;> simp only [ha, reduceCtorEq] at h
    split_ifs at h; cases h; exact Dim.one_ok

/-- **The kernel computes the Stoodfast dimension.** For every expression, the kernel's
answer, read as a `Stoodfast.Dim`, is exactly `dimS`. -/
theorem Ex.dim_eq_dimS : ∀ e : Ex, (e.dim).map Dim.toDim = dimS e := by
  classical
  intro e
  induction e with
  | q n d => by_cases h : d.ok = true <;> simp [Ex.dim, dimS, h]
  | num => simp [Ex.dim, dimS, Dim.toDim_one]
  | add a b iha ihb =>
    simp only [Ex.dim, dimS, ← iha, ← ihb]
    rcases ha : a.dim with _ | x <;> rcases hb : b.dim with _ | y <;> simp
    simp only [Dim.beq_iff x y (dim_ok a x ha) (dim_ok b y hb)]
  | mul a b iha ihb =>
    simp only [Ex.dim, dimS, ← iha, ← ihb]
    rcases ha : a.dim with _ | x <;> rcases hb : b.dim with _ | y <;>
      simp only [Option.map_none, Option.map_some, Option.some.injEq]
    exact Dim.toDim_mul x y (dim_ok a x ha) (dim_ok b y hb)
  | pow a k iha =>
    simp only [Ex.dim, dimS, ← iha]
    rcases ha : a.dim with _ | x <;> simp
    split_ifs <;> simp [Dim.toDim_pow]
  | powe a b iha ihb =>
    simp only [Ex.dim, dimS, ← iha, ← ihb]
    rcases ha : a.dim with _ | x <;> rcases hb : b.dim with _ | y <;>
      simp only [Bool.and_eq_true, Option.map_none, Option.map_ite, Option.map_some]
    rw [← Dim.toDim_one]
    simp only [Dim.beq_iff x _ (dim_ok a x ha) Dim.one_ok,
      Dim.beq_iff y _ (dim_ok b y hb) Dim.one_ok]
  | fn s a iha =>
    simp only [Ex.dim, dimS, ← iha]
    rcases ha : a.dim with _ | x <;> simp only [Option.map_none, Option.map_ite, Option.map_some]
    rw [← Dim.toDim_one]
    simp only [Dim.beq_iff x _ (dim_ok a x ha) Dim.one_ok]

/-- **Main bridge theorem.** The Nullius kernel accepts `lhs = rhs` as dimensionally
homogeneous exactly when both sides have one and the same dimension in the Stoodfast units
library. -/
theorem homogeneous_iff (lhs rhs : Ex) :
    NulliusKernel.homogeneous lhs rhs = true ↔ ∃ d, dimS lhs = some d ∧ dimS rhs = some d := by
  classical
  rw [← Ex.dim_eq_dimS, ← Ex.dim_eq_dimS]
  unfold NulliusKernel.homogeneous
  rcases ha : lhs.dim with _ | x <;> rcases hb : rhs.dim with _ | y <;>
    simp only [Bool.false_eq_true, Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq, and_self, false_and, and_false, exists_const, exists_eq_left']
  exact (Dim.beq_iff x y (dim_ok lhs x ha) (dim_ok rhs y hb)).trans eq_comm

end Stoodfast.Bridge

end

#print axioms Stoodfast.Bridge.homogeneous_iff
#print axioms Stoodfast.Bridge.Ex.dim_eq_dimS
