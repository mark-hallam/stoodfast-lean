/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Dimension

/-!
# Quantities that carry their dimension

A `Quantity d` is a real number together with the physical dimension `d`, recorded in the
*type*. The number is the value in coherent SI units (metre, kilogram, second, ...).

Because the dimension is in the type, Lean refuses to add a length to a time: `add` only
exists for two quantities of the same dimension. Multiplying a `Quantity a` by a
`Quantity b` gives a `Quantity (a * b)`, exactly as dimensional analysis says.
Functions such as `exp` and `log` only accept dimensionless quantities.

Source for "value times unit" and coherent SI units:
  BIPM, *SI Brochure*, 9th ed. (2019), Sections 2.1 (value of a quantity = number × unit)
  and 2.3.4 (coherent derived units).

## Main definitions

* `Quantity d`: a real value in coherent SI units tagged with the dimension `d`.
* `Quantity.mul`, `Quantity.div`: products and quotients, multiplying or dividing dimensions.
* `Quantity.cast`: relabel the dimension along a proved equality of dimensions.
* `Quantity.exp`, `Quantity.log`: defined only on dimensionless quantities.

## Main results

* `Quantity.val_add`, `Quantity.val_mul`, `Quantity.val_div`, ...: values compute as expected.
* Same-dimension quantities form an additive commutative group and a real vector space
  (instances `AddCommGroup (Quantity a)` and `Module ℝ (Quantity a)`).
* `Quantity.mul_assoc'`, `Quantity.mul_comm'`: multiplication of quantities is associative
  and commutative on values.
-/

noncomputable section

namespace Stoodfast

/-- A physical quantity of dimension `d`: its value in coherent SI units. -/
@[ext] structure Quantity (d : Dim) where
  /-- The value in coherent SI units. -/
  val : ℝ

namespace Quantity

variable {a b c : Dim}

instance : Zero (Quantity a) := ⟨⟨0⟩⟩
/-- Same-dimension quantities can be added. -/
instance : Add (Quantity a) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (Quantity a) := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub (Quantity a) := ⟨fun x y => ⟨x.val - y.val⟩⟩
/-- Scaling by a pure number keeps the dimension. -/
instance : SMul ℝ (Quantity a) := ⟨fun r x => ⟨r * x.val⟩⟩

/-- The value of the zero quantity is `0`. -/
@[simp] theorem val_zero : (0 : Quantity a).val = 0 := rfl
/-- The value of a sum is the sum of the values. -/
@[simp] theorem val_add (x y : Quantity a) : (x + y).val = x.val + y.val := rfl
/-- The value of `-x` is minus the value of `x`. -/
@[simp] theorem val_neg (x : Quantity a) : (-x).val = -x.val := rfl
/-- The value of a difference is the difference of the values. -/
@[simp] theorem val_sub (x y : Quantity a) : (x - y).val = x.val - y.val := rfl
/-- The value of `r • x` is `r` times the value of `x`. -/
@[simp] theorem val_smul (r : ℝ) (x : Quantity a) : (r • x).val = r * x.val := rfl

/-- Product of quantities: values multiply, dimensions multiply (exponents add). -/
def mul (x : Quantity a) (y : Quantity b) : Quantity (a * b) := ⟨x.val * y.val⟩
/-- Quotient of quantities: values divide, dimensions divide (exponents subtract). -/
def div (x : Quantity a) (y : Quantity b) : Quantity (a / b) := ⟨x.val / y.val⟩

instance : HMul (Quantity a) (Quantity b) (Quantity (a * b)) := ⟨mul⟩
instance : HDiv (Quantity a) (Quantity b) (Quantity (a / b)) := ⟨div⟩

/-- The value of a product of quantities is the product of the values. -/
@[simp] theorem val_mul (x : Quantity a) (y : Quantity b) : (x * y).val = x.val * y.val := rfl
/-- The value of a quotient of quantities is the quotient of the values. -/
@[simp] theorem val_div (x : Quantity a) (y : Quantity b) : (x / y).val = x.val / y.val := rfl

/-- Re-label the dimension along a proved equality of dimensions (the value is unchanged).
This is how `J = N·m` style rewrites are carried out. -/
def cast (_h : a = b) (x : Quantity a) : Quantity b := ⟨x.val⟩

/-- Relabelling the dimension with `cast` leaves the value unchanged. -/
@[simp] theorem val_cast (h : a = b) (x : Quantity a) : (cast h x).val = x.val := rfl

/-- Same-dimension quantities form an additive commutative group and a real vector space. -/
instance : AddCommGroup (Quantity a) where
  add_assoc x y z := by ext; simp [add_assoc]
  zero_add x := by ext; simp
  add_zero x := by ext; simp
  add_comm x y := by ext; simp [add_comm]
  neg_add_cancel x := by ext; simp
  sub_eq_add_neg x y := by ext; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℝ (Quantity a) where
  one_smul x := by ext; simp
  mul_smul r s x := by ext; simp [mul_assoc]
  smul_zero r := by ext; simp
  smul_add r x y := by ext; simp [mul_add]
  add_smul r s x := by ext; simp [add_mul]
  zero_smul x := by ext; simp

/-- A dimensionless quantity is just a real number. -/
def toReal (x : Quantity 1) : ℝ := x.val

/-- `exp` is only defined on dimensionless quantities (its argument must be a pure number). -/
noncomputable def exp (x : Quantity 1) : Quantity 1 := ⟨Real.exp x.val⟩
/-- `log` is only defined on dimensionless quantities. -/
noncomputable def log (x : Quantity 1) : Quantity 1 := ⟨Real.log x.val⟩

/-- Multiplication of quantities is associative up to the dimension relabelling. -/
theorem mul_assoc' (x : Quantity a) (y : Quantity b) (z : Quantity c) :
    ((x * y) * z).val = (x * (y * z)).val := by simp [mul_assoc]

/-- Multiplication of quantities is commutative up to relabelling. -/
theorem mul_comm' (x : Quantity a) (y : Quantity b) : (x * y).val = (y * x).val := by
  simp [mul_comm]

end Quantity
end Stoodfast

end
