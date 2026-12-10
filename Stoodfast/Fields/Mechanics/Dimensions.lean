/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Constants

/-!
# Dimensional consistency of mechanics specs not otherwise linked

For these specs only the units are checked here (kind `units-only`): their defining roots
(zeros of `cos x cosh x + 1`, of the Bessel function `J₀`, of a Mathieu continued fraction)
or special functions (Lambert `W`) are not available in this library, so neither the formula
nor its limits are proved.

## Main results

Each spec's prefactor has the dimension of its result:
* `dim_cantilever_frequency` (spec `cantilever-beam-natural-frequency`): `(1/L²) √(E I/m_l)`
  is a frequency.
* `dim_hanging_chain` (spec `hanging-chain-normal-modes`): `√(g/L)` is a frequency.
* `dim_kapitza_parameter` (spec `kapitza-pendulum-stability`): `g/(L ω²)` is dimensionless,
  so `L/2 · root(…)` is a length.
* `dim_linear_drag` (spec `linear-drag-projectile-range`): `v₀ cos θ/k` is a length and
  `k v₀/g` is dimensionless.

## Not proved

The formulas themselves or any of their limits.
-/

namespace Stoodfast.Fields.Mechanics

open Stoodfast Stoodfast.Dim

/-- `cantilever-beam-natural-frequency`: `(1/L²) √(E I/m_l)` has dimension s⁻¹. -/
theorem dim_cantilever_frequency :
    (L ^ (2 : ℤ))⁻¹ * (pressure * L ^ (4 : ℤ) / (M / L)).qpow (1 / 2) = frequency := by dim_eq

/-- `hanging-chain-normal-modes`: `√(g/L)` has dimension s⁻¹. -/
theorem dim_hanging_chain : (acceleration / L).qpow (1 / 2) = frequency := by dim_eq

/-- `kapitza-pendulum-stability`: `g/(L ω²)` is dimensionless. -/
theorem dim_kapitza_parameter : acceleration / (L * frequency ^ (2 : ℤ)) = 1 := by dim_eq

/-- `linear-drag-projectile-range`: `v₀/k` is a length; `k v₀/g` is dimensionless. -/
theorem dim_linear_drag : velocity / frequency = L ∧ frequency * velocity / acceleration = 1 := by
  constructor <;> dim_eq

end Stoodfast.Fields.Mechanics

#print axioms Stoodfast.Fields.Mechanics.dim_cantilever_frequency
#print axioms Stoodfast.Fields.Mechanics.dim_hanging_chain
#print axioms Stoodfast.Fields.Mechanics.dim_kapitza_parameter
#print axioms Stoodfast.Fields.Mechanics.dim_linear_drag
