/-
Copyright (c) 2026 Stoodfast contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stoodfast contributors
-/
import Stoodfast.Units.Constants

/-!
# Fields · electromagnetism · TM₀₁₀ resonance of a cylindrical cavity (units only)

**The spec.** A pill-box cavity of radius `a` resonates in the TM₀₁₀ mode at

  `f = j₀₁ c / (2π a)`,  `j₀₁ = 2.404825557695773…` (first zero of the Bessel function `J₀`),

independent of the length `L` (D. M. Pozar, *Microwave Engineering*, 4th ed., 2012, §6.7;
J. D. Jackson, *Classical Electrodynamics*, 3rd ed., 1999, §8.7; to check).

## Main results

Only dimensional consistency and length independence are proved:
* `dim_cavityFrequency`: `c/a` (speed over length) is a frequency.
* `cavityFrequency_length_free`: the value is the same for every length and wall conductivity
  (trivially, since `L` and `σ` do not enter).

## Not proved

That `2.404825557695773` is the first zero of `J₀` (Bessel functions are not used
here), and the eigenvalue problem for the cavity fields.
-/

noncomputable section

namespace Stoodfast.Fields.EM.Cavity

open Real

/-- Spec `cylindrical-cavity-tm010-frequency`: `2.404825557695773/a · c/(2π)` (the cavity length
`L` and wall conductivity `σ` are spec inputs that do not enter the frequency). -/
def cavityFrequency (c a _L _σ : ℝ) : ℝ := 2.404825557695773 / a * c / (2 * π)

/-- The frequency does not depend on the cavity length or the wall conductivity. -/
theorem cavityFrequency_length_free (c a L L' σ σ' : ℝ) :
    cavityFrequency c a L σ = cavityFrequency c a L' σ' := rfl

open Stoodfast.Dim in
/-- `c / a` (speed over length) is a frequency, so `j₀₁ c/(2π a)` has the dimension of hertz. -/
theorem dim_cavityFrequency : velocity / L = frequency := by dim_eq

end Stoodfast.Fields.EM.Cavity

end

#print axioms Stoodfast.Fields.EM.Cavity.cavityFrequency_length_free
#print axioms Stoodfast.Fields.EM.Cavity.dim_cavityFrequency
