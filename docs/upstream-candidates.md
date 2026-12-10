# Upstream candidates

General lemmas in Stoodfast Lean that could be offered to
[Mathlib](https://github.com/leanprover-community/mathlib4) (pure mathematics) or
[Physlib](https://github.com/leanprover-community/physlib) (formerly PhysLean; physics).
Nothing here has been proposed yet: each needs the owner's yes, a human who vouches for the
statement and talks to reviewers (Physlib's AI policy), and rework to the target library's
conventions (naming, generality, `module` system, its own units). Searches were made on
11 December 2026 against the Mathlib checkout this library pins (`v4.36.0`), a fresh clone
of Physlib `master`, and the projects listed in `docs/survey-sources.md`.

Ordered by how ready and how useful each one is.

## For Mathlib

### 1. Uniqueness for `y' = g y` with the closed form

* **Name:** `Stoodfast.Physics.ODE.eq_mul_exp_of_hasDerivAt_on`
  (`Stoodfast/Physics/ODE/FirstOrderLinear.lean`), with the whole-line form
  `eq_mul_exp_of_hasDerivAt`.
* **Statement:** on an open preconnected `s ⊆ ℝ`, if `HasDerivAt G (g x) x` and
  `HasDerivAt y (g x * y x) x` for all `x ∈ s`, then `y x = y x₀ * exp (G x - G x₀)` for all
  `x, x₀ ∈ s`.
* **Why general:** it is the integrating-factor method, used here for chemical decay, drug
  elimination, RC and RL circuits, the isothermal atmosphere, the ideal-gas adiabat and the
  van 't Hoff and Clausius–Clapeyron equations. It needs no Lipschitz hypothesis and no
  non-vanishing hypothesis.
* **Nearest in Mathlib:** `logDeriv_eqOn_iff` (`Mathlib/Analysis/Calculus/LogDeriv.lean`)
  gives `f = z • g` when the logarithmic derivatives agree, but requires `f` and `g` to be
  non-zero on `s`; `ODE_solution_unique` (`Mathlib/Analysis/ODE/ExistUnique.lean`) gives
  uniqueness for Lipschitz vector fields through Grönwall, without the closed form;
  `IsOpen.is_const_of_deriv_eq_zero` is the step the proof rests on. No lemma with this
  statement was found.

### 2. Integrating factor with a continuous coefficient

* **Name:** `Stoodfast.Physics.ODE.eq_mul_exp_integral`.
* **Statement:** if `g` is continuous and `HasDerivAt y (g t * y t) t` for all `t`, then
  `y t = y t₀ * exp (∫ s in t₀..t, g s)`.
* **Why general:** the standard way to show a solution never changes sign (used for the SIR
  epidemic model); it is the variable-coefficient case of item 1.
* **Nearest in Mathlib:** none found; it is a two-line corollary of item 1 and
  `Continuous.integral_hasStrictDerivAt`, so it would go in the same file.

### 3. Constant-coefficient affine equation `y' = a y + b`

* **Names:** `const_coeff_unique`, `affine_unique`, `relaxation_unique` and the matching
  existence lemmas `const_coeff_solves`, `affine_solves`, `relaxation_solves`.
* **Statement:** `y' = a y + b` with `a ≠ 0` forces
  `y t = -b/a + (y t₀ + b/a) * exp (a * (t - t₀))`; `y' = a y` forces
  `y t = y t₀ * exp (a * (t - t₀))`.
* **Why general:** every exponential relaxation in science (first-order kinetics, Newton
  cooling, charging of a capacitor, approach to equilibrium of `A ⇌ B`).
* **Nearest in Mathlib:** none with this statement; `Real.hasDerivAt_exp` and item 1. A
  reviewer may prefer these stated for `ℝ → E` (a normed space), which item 1's proof also
  supports with `A : E →L[ℝ] E` replaced by a scalar.

### 4. The Bose integral `∫₀^∞ t^p eᵗ/(eᵗ − 1)² dt = p! ζ(p)`

* **Name:** `Stoodfast.Physics.StatMech.integral_kernel_Ioi`
  (`Stoodfast/Physics/StatMech/PhononIntegrals.lean`), with `integral_kernel_four`
  (`= 4π⁴/15`) and `integral_kernel_five` (`= 120 ζ(5)`).
* **Statement:** for natural `p ≥ 2`, `∫ t in Ioi 0, t ^ p * exp t / (exp t - 1) ^ 2 =
  p ! * ∑' n, 1 / n ^ p`.
* **Why general:** the Debye heat capacity, the Bloch–Grüneisen resistivity and black-body
  radiation all reduce to it; it is the derivative form of
  `∫₀^∞ x^(s−1)/(eˣ − 1) dx = Γ(s) ζ(s)`.
* **Nearest in Mathlib:** `riemannZeta` and its special values
  (`Mathlib/NumberTheory/LSeries/RiemannZeta.lean`, `Mathlib/NumberTheory/ZetaValues.lean`)
  and the Gamma integral (`Real.Gamma_eq_integral`); the Bose integral itself was not found.
  The Mathlib-ready form is the general complex-`s` identity, which is more work than what is
  proved here (natural `p` only).

### 5. Complete Fermi–Dirac integrals

* **Names:** `Stoodfast.Physics.StatMech.fermi` with `fermi_integrableOn`, `fermi_pos`,
  `moment_occ_deriv`, `fermi_hasDerivAt` (`FermiDirac.lean`), the limits in
  `FermiDiracLimits.lean`, the reflection identities `fermi_one_add_neg` and similar and the
  values `fermi_one_zero = π²/12`, `fermi_three_zero = 7π⁴/120` (`Sommerfeld.lean`).
* **Statement:** `F_j(η) = ∫₀^∞ x^j/(1 + e^(x−η)) dx` converges for `j > −1`, is positive,
  and satisfies `dF_j/dη = j F_{j−1}` for `j > 0`.
* **Why general:** these are `−Γ(j+1) Li_{j+1}(−e^η)`, a polylogarithm; every property of a
  degenerate electron gas is built from them.
* **Nearest in Mathlib:** none; Mathlib has no polylogarithm (`LeanPool` has a
  polylogarithm-integral development, see `docs/survey-sources.md`). Best offered to Mathlib
  together with, or after, a polylogarithm; otherwise to Physlib's statistical mechanics.

### 6. Weighted conservation for a finite family of rate equations

* **Name:** `Stoodfast.Physics.ODE.sum_const_of_hasDerivAt`
  (`Stoodfast/Physics/ODE/Conservation.lean`).
* **Statement:** if `HasDerivAt (x i) (x' i t) t` for `i ∈ s` and `∑ i ∈ s, w i * x' i t = 0`
  for all `t`, then `∑ i ∈ s, w i * x i t = ∑ i ∈ s, w i * x i t₀`.
* **Why general:** every linear first integral of an ODE system.
* **Nearest in Mathlib:** `is_const_of_deriv_eq_zero` with `HasDerivAt.fun_sum`; the lemma is
  short and may be judged too thin for Mathlib. Listed for completeness.

## For Physlib

### 7. The Buckingham π theorem (linear-algebra form)

* **Names:** `Stoodfast.Dim.buckingham_pi`, `Stoodfast.Dim.exists_pi_group`,
  `Stoodfast.Dim.monomial_dimensionless_iff`, `Stoodfast.Dim.exp_monomial`
  (`Stoodfast/Units/Homogeneity.lean`).
* **Statement:** for quantities with dimensions `d : ι → Dim`, the powers `a : ι → ℚ` for which
  `∏ dᵢ^{aᵢ}` is dimensionless form the kernel of a ℚ-linear map `exponentMap d`, of
  dimension `card ι − rank`; with more than seven quantities a non-zero such `a` exists.
* **Why general:** it is the theorem behind every dimensionless number (Reynolds, Péclet,
  Biot, ...).
* **Nearest:** Physlib's `Physlib/Units/Dimension.lean` defines dimensions over a basis but
  has no π theorem; `docs/survey-sources.md` records that no Lean formalisation of the π
  theorem was found (an Idris/Agda one exists, arXiv:2308.09481); the ATOMSLab
  LeanDimensionalAnalysis project proves homogeneity, not the π theorem. To upstream, restate
  over Physlib's `Dimension` (any basis), where the bound becomes the number of base
  dimensions.

### 8. Boltzmann-factor homogeneity

* **Names:** `Stoodfast.Dim.div_kT_eq_one_iff`, `Stoodfast.Dim.div_RT_eq_one_iff`.
* **Statement:** `d / (k_B T)` is dimensionless if and only if `d` is an energy;
  `d / (R T)` if and only if `d` is a molar energy.
* **Why general:** the argument of every Boltzmann, Arrhenius and van 't Hoff exponential.
* **Nearest:** none found in Physlib's `Units/`. Small; useful mainly as a pattern for
  Physlib's `WithDim` quantities.

### 9. Fermi–Dirac statistics and the Sommerfeld expansion

* Items in `Stoodfast/Physics/StatMech/` (`FermiDirac.lean`, `FermiDiracLimits.lean`,
  `Sommerfeld.lean`, `SommerfeldExpansion.lean`): the non-degenerate limit `F_j(η)/Γ(j+1)e^η
  → 1` as `η → −∞`, the degenerate limit, and the second-order Sommerfeld expansion.
* **Nearest:** Physlib's `StatisticalMechanics/` has the canonical and microcanonical
  ensembles but no Fermi–Dirac or Bose–Einstein statistics (searched for `FermiDirac`,
  `fermiDirac`, `Fermi-Dirac`).

## Not proposed (already done elsewhere)

* **Conservation laws of mass-action networks** (`IsMassActionSolution.conserved` in
  `Stoodfast/Physics/Kinetics/Network.lean`). The CRNT project crnt-lean (MIT) already proves
  the same statement, `CRNT.Network.conservationLaw_const_along_solution`
  (`CRNT/Dynamics/ConservationLaw.lean`), within a full reaction-network theory. Stoodfast
  keeps its small version because it links directly to the library's `massActionRate`; if
  crnt-lean becomes a Mathlib-compatible dependency, Stoodfast should use it instead.
