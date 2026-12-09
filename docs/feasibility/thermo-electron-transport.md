# Feasibility: the Einstein relation (thermodynamics and electron transport)

File: `Stoodfast/Feasibility/Thermo.lean` (namespace `Stoodfast.Feasibility.Thermo`).
Spec: `transport/einstein-relation` (Nullius ledger library).

## Result: worked, and it settled a disputed spec

An independent AI review marked this spec "wrong" (twice), saying the factor 2 in
`D/μ = (k_B T/e) · 2 F_{1/2}(η)/F_{-1/2}(η)` should not be there. Nullius defines
`fermi(j, η) = ∫₀^∞ x^j/(1 + exp(x − η)) dx` (the *unnormalised* integral). For that
convention Lean proves `dF_j/dη = j · F_{j−1}`, hence `dF_{1/2}/dη = ½ F_{−1/2}`, so the
factor 2 is **required**. The spec is right; the reviewer applied the normalised-integral
rule (`F_j/Γ(j+1)`) to the unnormalised integrals. Recommendation: record this proof against
the review in the ledger (not done here: the ledger is read-only for this work).

## Theorems proved

| Theorem | Plain-English meaning |
|---|---|
| `einstein_general` | For *any* carrier statistics `n = N_c 𝓕(η)`, zero current in a non-zero field forces `D/μ = (kT/e) 𝓕(η)/𝓕'(η)`. |
| `einstein_boltzmann` | Classical case (`𝓕 = exp`): `D/μ = kT/e` (Einstein 1905). |
| `occ_*` lemmas | Facts about the Fermi–Dirac occupation `1/(1+e^{x−η})`: positive, ≤ 1, ≤ e^{η−x}, its derivatives. |
| `ibp` | Integration by parts on (0, ∞): `∫ x^j occ(1−occ) = j F_{j−1}`. |
| `fermi_hasDerivAt` | `d F_j/dη = j F_{j−1}` for every `j > 0` (differentiation under the integral sign, dominated by a Gamma-function integrand). |
| `einstein_fermi_dirac` | The spec's degenerate formula, factor 2 included. |
| `dim_D_over_mu`, `dim_eta` | `kT/e` has the dimension of `D/μ` (a voltage); `eφ/(kT)` is a pure number. |

## Effort

About 35 minutes, 7 compile rounds. Hardest part: the improper-integral analysis
(dominated differentiation and integration by parts with boundary limits), all of which
Mathlib already supports.

## Limits

* Drift–diffusion current and the equilibrium density are models, stated as definitions.
* `F_{−1/2}(η) ≠ 0` is a hypothesis (true, since the integrand is positive; not yet proved).
* The non-degenerate limit (`η → −∞`) and the Sommerfeld (degenerate) series are not proved.
* Mathlib has no polylogarithm, so the closed form `F_j(η) = −Γ(j+1) Li_{j+1}(−e^η)` that
  Nullius uses numerically cannot yet be stated; we worked from the integral definition.

## Sources
* S. M. Sze and K. K. Ng, *Physics of Semiconductor Devices*, 3rd ed. (Wiley, 2007),
  §1.4 (carrier concentration), §1.5.4 (current-density equations). Equation numbers to check.
* A. Einstein, *Ann. Phys.* 17, 549 (1905).
