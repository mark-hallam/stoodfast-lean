/-
Copyright (c) 2026 Stoodfast contributors. Released under the Apache 2.0 licence.

# Dimensional consistency of astrophysics specs not otherwise linked

Only the units are checked here (kind `units-only`): the modified Bessel functions `I`, `K`
and the Lambert `W` function these specs use are not available in this library, so neither
the formulas nor their limits are proved.

**What is proved.**
* `exponential-disk-rotation-curve`: `√(G Σ₀ R_d)` is a speed (the Bessel bracket and
  `R/(2R_d)` are dimensionless);
* `parker-solar-wind`: `√(k_B T/m_p)` is a speed (`W` of a dimensionless argument).

**Not proved.** The formulas themselves or any of their limits.
-/
import Stoodfast.Physics.Mechanics.TwoBody

namespace Stoodfast.Fields.Astrophysics

open Stoodfast Stoodfast.Dim Stoodfast.Physics.Mechanics

/-- `exponential-disk-rotation-curve`: `√(G Σ₀ R_d)` is a speed. -/
theorem dim_exponential_disk : (dimG * (M / L ^ (2 : ℤ)) * L).qpow (1 / 2) = velocity := by dim_eq

/-- `parker-solar-wind`: `√(k_B T/m_p)` is a speed. -/
theorem dim_parker : (SI.dim_k * Θ / M).qpow (1 / 2) = velocity := by dim_eq

end Stoodfast.Fields.Astrophysics

#print axioms Stoodfast.Fields.Astrophysics.dim_exponential_disk
#print axioms Stoodfast.Fields.Astrophysics.dim_parker
