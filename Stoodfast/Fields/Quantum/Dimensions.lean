/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Constants

/-!
# Dimensional consistency of the Fowler–Nordheim (Murphy–Good) emission spec

Only the units are checked (kind `units-only`) for `fowler-nordheim-murphy-good-emission`;
its elliptic-integral barrier functions and the `y → 1` limit are not proved here.

## Main results

* `dim_fn_prefactor`: `e³ F²/(h φ)` is a current density (A m⁻²).
* `dim_fn_exponent`: `√m_e φ^(3/2)/(h e F)` is dimensionless.
* `dim_fn_nordheim`: the Nordheim parameter `√(e³ F/(4π ε₀))/φ` is dimensionless.

## Not proved

The emission formula or any of its limits.
-/

namespace Stoodfast.Fields.Quantum

open Stoodfast Stoodfast.Dim

/-- Dimension of the vacuum permittivity, C² J⁻¹ m⁻¹. -/
abbrev dimEps0 : Dim := charge ^ (2 : ℤ) / (energy * L)

/-- `e³ F²/(h φ)` is a current density. -/
theorem dim_fn_prefactor :
    charge ^ (3 : ℤ) * (voltage / L) ^ (2 : ℤ) / (SI.dim_h * energy) = I / L ^ (2 : ℤ) := by dim_eq

/-- `√m_e φ^(3/2)/(h e F)` is dimensionless. -/
theorem dim_fn_exponent :
    M.qpow (1 / 2) * energy.qpow (3 / 2) / (SI.dim_h * charge * (voltage / L)) = 1 := by dim_eq

/-- The Nordheim parameter is dimensionless. -/
theorem dim_fn_nordheim :
    (charge ^ (3 : ℤ) * (voltage / L) / dimEps0).qpow (1 / 2) / energy = 1 := by dim_eq

end Stoodfast.Fields.Quantum

#print axioms Stoodfast.Fields.Quantum.dim_fn_prefactor
#print axioms Stoodfast.Fields.Quantum.dim_fn_exponent
#print axioms Stoodfast.Fields.Quantum.dim_fn_nordheim
