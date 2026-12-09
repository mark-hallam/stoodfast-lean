/-
Copyright (c) 2026 Stoodfast contributors. Released under the Apache 2.0 licence.

# Physical dimensions

A *physical dimension* (length, mass, time, ...) is recorded as a list of seven exponents,
one for each base quantity of the International System of Units (SI):

  length (m), mass (kg), time (s), electric current (A),
  thermodynamic temperature (K), amount of substance (mol), luminous intensity (cd).

For example, a force has dimension mass¹ · length¹ · time⁻², so its exponent list is
`(1, 1, -2, 0, 0, 0, 0)` in the order (L, M, T, I, Θ, N, J).

Exponents are rational numbers, not just integers, so laws such as Kepler's
`T ∝ a^(3/2)` are handled exactly.

Source for the base quantities and their symbols:
  BIPM, *The International System of Units (SI Brochure)*, 9th edition (2019, updated 2022),
  Section 2.3.3, Table 2 ("Base quantities and dimensions used in the SI").

Multiplying two quantities *adds* their exponent lists; dividing subtracts; raising to a
power `q` multiplies every exponent by `q`. So the set of dimensions under multiplication is
exactly the additive group `ℚ⁷` written multiplicatively. We build it that way, so the group
laws are inherited from Mathlib rather than re-proved by hand, and we then state them as
named theorems anyway (`Dim.mul_assoc`, `Dim.mul_inv_cancel`, ...) so a reader can see them.
-/
import Mathlib

namespace Stoodfast

/-- The seven SI base quantities (SI Brochure, 9th ed., Table 2). -/
inductive Base where
  | length            -- L, metre
  | mass              -- M, kilogram
  | time              -- T, second
  | current           -- I, ampere
  | temperature       -- Θ, kelvin
  | amount            -- N, mole
  | luminousIntensity -- J, candela
  deriving DecidableEq, Repr

/-- A physical dimension: a rational exponent for each SI base quantity, combined
multiplicatively. `Dim` is a commutative group under multiplication. -/
abbrev Dim : Type := Multiplicative (Base → ℚ)

namespace Dim

/-- The exponent of base quantity `b` in dimension `d`. -/
def exp (d : Dim) (b : Base) : ℚ := Multiplicative.toAdd d b

/-- Build a dimension from its exponent function. -/
def ofExp (f : Base → ℚ) : Dim := Multiplicative.ofAdd f

@[simp] theorem exp_ofExp (f : Base → ℚ) (b : Base) : (ofExp f).exp b = f b := rfl

/-- Two dimensions are equal exactly when all seven exponents agree. -/
@[ext] theorem ext {a b : Dim} (h : ∀ x, a.exp x = b.exp x) : a = b := by
  apply Multiplicative.toAdd.injective
  funext x
  exact h x

@[simp] theorem exp_one (b : Base) : (1 : Dim).exp b = 0 := rfl
@[simp] theorem exp_mul (a c : Dim) (b : Base) : (a * c).exp b = a.exp b + c.exp b := rfl
@[simp] theorem exp_inv (a : Dim) (b : Base) : (a⁻¹).exp b = -a.exp b := rfl
@[simp] theorem exp_div (a c : Dim) (b : Base) : (a / c).exp b = a.exp b - c.exp b := rfl
@[simp] theorem exp_zpow (a : Dim) (n : ℤ) (b : Base) : (a ^ n).exp b = n * a.exp b := by
  simp [exp, toAdd_zpow, zsmul_eq_mul]
@[simp] theorem exp_npow (a : Dim) (n : ℕ) (b : Base) : (a ^ n).exp b = n * a.exp b := by
  simp [exp, toAdd_pow, nsmul_eq_mul]

/-- Rational power of a dimension: every exponent is multiplied by `q`.
(Needed for square roots, `a^(3/2)`, and so on.) -/
def qpow (a : Dim) (q : ℚ) : Dim := Multiplicative.ofAdd (q • Multiplicative.toAdd a)

@[simp] theorem exp_qpow (a : Dim) (q : ℚ) (b : Base) : (a.qpow q).exp b = q * a.exp b := by
  simp [qpow, exp]

/-- The base dimension of a single base quantity (exponent 1 there, 0 elsewhere). -/
def base (b : Base) : Dim := ofExp (Pi.single b 1)

/-- Dimension of length, L. -/ abbrev L : Dim := base .length
/-- Dimension of mass, M. -/ abbrev M : Dim := base .mass
/-- Dimension of time, T. -/ abbrev T : Dim := base .time
/-- Dimension of electric current, I. -/ abbrev I : Dim := base .current
/-- Dimension of thermodynamic temperature, Θ. -/ abbrev Θ : Dim := base .temperature
/-- Dimension of amount of substance, N. -/ abbrev N : Dim := base .amount
/-- Dimension of luminous intensity, J. -/ abbrev J : Dim := base .luminousIntensity

@[simp] theorem exp_base (b c : Base) : (base b).exp c = if c = b then 1 else 0 := by
  simp [base, Pi.single_apply]

/-- A quantity is *dimensionless* when every exponent is zero. -/
def Dimensionless (d : Dim) : Prop := d = 1

/-! ## The group laws, stated by name

`Dim` is the free ℚ-vector space on the seven base quantities, written multiplicatively.
These are instances of Mathlib's general theorems; they are restated so a reader (or an
agent) can see that dimension algebra really is a commutative group. -/

theorem mul_assoc (a b c : Dim) : a * b * c = a * (b * c) := _root_.mul_assoc a b c
theorem one_mul (a : Dim) : 1 * a = a := _root_.one_mul a
theorem mul_one (a : Dim) : a * 1 = a := _root_.mul_one a
theorem mul_comm (a b : Dim) : a * b = b * a := _root_.mul_comm a b
theorem inv_mul_cancel (a : Dim) : a⁻¹ * a = 1 := _root_.inv_mul_cancel a
theorem mul_inv_cancel (a : Dim) : a * a⁻¹ = 1 := _root_.mul_inv_cancel a

/-- The dimensions form a commutative group (this is a Mathlib instance, exhibited here). -/
instance commGroup : CommGroup Dim := inferInstance

/-- Rational powers behave as exponent laws require. -/
theorem qpow_add (a : Dim) (p q : ℚ) : a.qpow (p + q) = a.qpow p * a.qpow q := by
  ext b; simp [add_mul]
theorem qpow_mul (a : Dim) (p q : ℚ) : (a.qpow p).qpow q = a.qpow (q * p) := by
  ext b; simp [_root_.mul_assoc]
theorem mul_qpow (a c : Dim) (q : ℚ) : (a * c).qpow q = a.qpow q * c.qpow q := by
  ext b; simp [mul_add]
theorem qpow_one (a : Dim) : a.qpow 1 = a := by ext b; simp
theorem qpow_zero (a : Dim) : a.qpow 0 = 1 := by ext b; simp
theorem qpow_neg_one (a : Dim) : a.qpow (-1) = a⁻¹ := by ext b; simp
theorem qpow_intCast (a : Dim) (n : ℤ) : a.qpow n = a ^ n := by ext b; simp

/-- The seven base dimensions are independent: the exponents of a dimension built from them
recover the powers used. (So `L^a M^b ... = L^a' M^b' ...` forces `a = a'`, ...) -/
theorem base_independent (b c : Base) : (base b).exp c = (base c).exp b := by
  simp only [exp_base]
  by_cases h : c = b
  · subst h; rfl
  · have h' : ¬ b = c := fun e => h e.symm
    simp [h, h']

/-- Every dimension is a product of rational powers of the seven base dimensions. -/
theorem eq_prod_base (d : Dim) :
    d = L.qpow (d.exp .length) * M.qpow (d.exp .mass) * T.qpow (d.exp .time) *
        I.qpow (d.exp .current) * Θ.qpow (d.exp .temperature) * N.qpow (d.exp .amount) *
        J.qpow (d.exp .luminousIntensity) := by
  ext b; cases b <;> simp

/-! ## Named derived dimensions (SI Brochure, 9th ed., Table 4) -/

/-- Velocity, m s⁻¹. -/ abbrev velocity : Dim := L * T⁻¹
/-- Acceleration, m s⁻². -/ abbrev acceleration : Dim := L * T ^ (-2 : ℤ)
/-- Force (newton), kg m s⁻². -/ abbrev force : Dim := M * L * T ^ (-2 : ℤ)
/-- Energy (joule), kg m² s⁻². -/ abbrev energy : Dim := M * L ^ (2 : ℤ) * T ^ (-2 : ℤ)
/-- Power (watt), kg m² s⁻³. -/ abbrev power : Dim := energy * T⁻¹
/-- Pressure (pascal), kg m⁻¹ s⁻². -/ abbrev pressure : Dim := force * L ^ (-2 : ℤ)
/-- Electric charge (coulomb), A s. -/ abbrev charge : Dim := I * T
/-- Electric potential (volt), kg m² s⁻³ A⁻¹. -/ abbrev voltage : Dim := power * I⁻¹
/-- Frequency (hertz), s⁻¹. -/ abbrev frequency : Dim := T⁻¹
/-- Volume, m³. -/ abbrev volume : Dim := L ^ (3 : ℤ)
/-- Amount concentration, mol m⁻³. -/ abbrev concentration : Dim := N * L ^ (-3 : ℤ)
/-- Dynamic viscosity (pascal second), kg m⁻¹ s⁻¹. -/ abbrev viscosity : Dim := pressure * T
/-- Entropy / heat capacity, J K⁻¹. -/ abbrev entropy : Dim := energy * Θ⁻¹
/-- Molar energy, J mol⁻¹. -/ abbrev molarEnergy : Dim := energy * N⁻¹
/-- Molar entropy / molar heat capacity, J K⁻¹ mol⁻¹. -/
abbrev molarEntropy : Dim := energy * Θ⁻¹ * N⁻¹
/-- Diffusion coefficient, m² s⁻¹. -/ abbrev diffusivity : Dim := L ^ (2 : ℤ) * T⁻¹
/-- Electrical mobility, m² V⁻¹ s⁻¹. -/
abbrev mobility : Dim := L ^ (2 : ℤ) * voltage⁻¹ * T⁻¹

/-- A tactic-friendly check: two dimensions are equal iff they agree on every base quantity.
Use `by dim_eq` to prove a dimensional identity. -/
macro "dim_eq" : tactic =>
  `(tactic| (ext b; cases b <;> simp <;> norm_num))

/-- Worked check: volt = joule / coulomb. -/
example : voltage = energy / charge := by dim_eq

/-- Worked check: the pascal is a joule per cubic metre. -/
example : pressure = energy / volume := by dim_eq

end Dim
end Stoodfast
