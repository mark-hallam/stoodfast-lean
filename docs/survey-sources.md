# Survey: Lean 4 formal libraries for scientific formulas (as of 2026-12-09)

Purpose: decide what we can rely on, what we must write, and where new work should be contributed.

Method: repository trees and file headers read directly from GitHub (default branch, 2026-12-09) through the
GitHub API and raw file fetches; GitHub code search for keywords; web search for papers and Zulip threads.
"Not found" means not found by these searches, not proof of absence. Items marked UNVERIFIED come only
from secondary sources (search snippets, aggregators) and were not checked against a primary source.

Activity counts are commits on the default branch from 2026-11-09 to 2026-12-09 (GitHub API).

---

## 0. Summary table

| Library | Licence | Activity (last 30 days) | Role for us |
|---|---|---|---|
| Mathlib (leanprover-community/mathlib4) | Apache-2.0 | ~826 commits; last push 2026-12-09 | Analysis foundation; pure-maths gaps go here |
| Physlib (leanprover-community/physlib) | Apache-2.0 | 194 commits; last push 2026-12-09 | Physics home, including units, thermodynamics, stat mech, fluids |
| SciLean (lecopivo/SciLean) | Apache-2.0 | 0 commits; last master commit 2026-02-18 | Numerics and automatic differentiation; not a formula library |
| ATLAS (facebookresearch/atlas-lean) | Apache-2.0 with an added "no ML training" notice | Very active; last push 2026-12-09 | Large agent-built library of applied science models; overlaps heavily with our scope |

Sources: https://github.com/leanprover-community/mathlib4 ; https://github.com/leanprover-community/physlib ;
https://github.com/lecopivo/SciLean ; https://github.com/facebookresearch/atlas-lean

---

## 1. Mathlib (analysis we would rely on)

Licence Apache-2.0; pushed 2026-12-09 (https://github.com/leanprover-community/mathlib4).

**Exists**
- Real exp, log, and real powers (`rpow`): https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean ,
  https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean ,
  derivative of exp: https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/SpecialFunctions/ExpDeriv.lean
- One-variable derivatives (`HasDerivAt` and friends): https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/Deriv/Basic.lean
- Interval integrals and the fundamental theorem of calculus; integration by parts:
  https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean ,
  https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean
- Improper integrals: `integral_exp_neg_Ioi`, `integral_exp_mul_Ioi`, `integral_Ioi_rpow_of_lt`,
  `integral_univ_inv_one_add_sq` (= π), and integrability criteria for powers on (c, ∞):
  https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/SpecialFunctions/ImproperIntegrals.lean ;
  exponential-decay integrability: https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/MeasureTheory/Integral/ExpDecay.lean ;
  Frullani integrals: https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/SpecialFunctions/FrullaniIntegral.lean
- Gaussian integral and its Fourier transform:
  https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean
- Gamma function: Euler integral `Real.Gamma_eq_integral`, `Gamma_nat_eq_factorial`, and
  `integral_rpow_mul_exp_neg_mul_Ioi` (∫₀^∞ x^(a-1) e^(-r x) dx = Γ(a)/r^a), Beta, Bohr–Mollerup, digamma, derivative:
  https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/SpecialFunctions/Gamma/Basic.lean ,
  https://github.com/leanprover-community/mathlib4/tree/master/Mathlib/Analysis/SpecialFunctions/Gamma
- Stirling's formula: https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/SpecialFunctions/Stirling.lean
- Riemann zeta and special values (ζ(2k) via Bernoulli numbers, Hurwitz zeta values):
  https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/NumberTheory/LSeries/RiemannZeta.lean ,
  https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/NumberTheory/LSeries/HurwitzZetaValues.lean ,
  https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/NumberTheory/ZetaValues.lean
- Hypergeometric functions (ordinary and regularized) and a first Bessel J file:
  https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/SpecialFunctions/OrdinaryHypergeometric.lean ,
  https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/SpecialFunctions/Bessel.lean
- Inverse hyperbolic functions, sigmoid, binary entropy, Chebyshev polynomials:
  https://github.com/leanprover-community/mathlib4/tree/master/Mathlib/Analysis/SpecialFunctions
- ODEs: Gronwall inequality (continuous and discrete), Picard–Lindelöf, packaged existence and uniqueness, local flows:
  https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/ODE/Gronwall.lean ,
  https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/ODE/PicardLindelof.lean ,
  https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/ODE/ExistUnique.lean ,
  https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/ODE/DiscreteGronwall.lean
- Differentiation under the integral sign (dominated-convergence versions, e.g. `hasFDerivAt_integral_of_dominated_of_fderiv_le`):
  https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/ParametricIntegral.lean ,
  https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/Calculus/ParametricIntervalIntegral.lean
- Probability distributions useful in science (exponential, gamma, Gaussian, Poisson, binomial, Pareto, beta, Cauchy):
  https://github.com/leanprover-community/mathlib4/tree/master/Mathlib/Probability/Distributions
- Foundations for partial differential equations (PDE): distributions, test functions, Schwartz space, tempered distributions, a Sobolev file, Laplacian:
  https://github.com/leanprover-community/mathlib4/tree/master/Mathlib/Analysis/Distribution ,
  https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/InnerProductSpace/Laplacian.lean

**Incomplete**
- Bessel functions: only the first kind J_a, defined through ₀F₁; the file's own TODO lists the second kind,
  the differential equation and generating functions as missing:
  https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Analysis/SpecialFunctions/Bessel.lean
- PDE theory: the function-space foundations above exist, but no file for the heat, wave, diffusion or Navier–Stokes
  equations was found in the Mathlib tree (search of all 9,387 `.lean` paths for Heat/Wave/Navier/PDE found none).
  Source: tree listing https://github.com/leanprover-community/mathlib4/tree/master/Mathlib/Analysis

**Missing (not found)**
- Polylogarithm Li_s(z), and therefore the complete Fermi–Dirac and Bose–Einstein integrals in closed form:
  no Mathlib file or code-search hit; an external project states "Mathlib does not (yet) have polylogarithms":
  https://github.com/LeanPool/lean-pool/blob/main/LeanPool/PolylogIntegrals/Defs.lean
- Error function erf, Lambert W, exponential integral Ei / E₁, incomplete gamma: no file names found in the Mathlib tree
  (https://github.com/leanprover-community/mathlib4/tree/master/Mathlib/Analysis/SpecialFunctions). UNVERIFIED that no
  definition exists under another file name.
- Physical units / dimensions: none in Mathlib (only algebraic "dimension" of vector spaces and rings, e.g.
  https://github.com/leanprover-community/mathlib4/tree/master/Mathlib/LinearAlgebra/Dimension). Units live in Physlib (section 4).

**Upstream target**
- General analysis we need (new special functions such as polylog, erf; standard integrals such as
  ∫₀^∞ x^(s-1)/(e^x − 1) dx = Γ(s)ζ(s)) belongs in Mathlib. Physlib keeps a staging folder for such lemmas,
  `Physlib/Mathematics/ForMathlib/` (lint rule in https://github.com/leanprover-community/physlib/blob/master/AGENTS.md ).
- An independent special-function project exists as a possible source or collaborator: lean-DLMF (Apache-2.0, created
  2026-09-28, pushed 2026-12-07), which follows the NIST Digital Library of Mathematical Functions but still carries
  about 820 admitted (unproved) statements per its README, and has a polylog module:
  https://github.com/bjbraams/lean-DLMF , https://github.com/bjbraams/lean-DLMF/blob/main/README.md

---

## 2. Physlib (formerly PhysLean, earlier HepLean)

Licence Apache-2.0; 946 stars; pushed 2026-12-09; 194 commits in the last 30 days
(https://github.com/leanprover-community/physlib). Formed by moving PhysLean to leanprover-community and merging
Lean-QuantumInfo (Zulip: https://leanprover-community.github.io/archive/stream/479953-PhysLean/topic/PhysLean.20moving.20again.html ;
README "THIS REPOSITORY" table: https://github.com/leanprover-community/physlib/blob/master/README.md ).
Three libraries in one repository: `Physlib` (curated, high review bar), `PhyslibAlpha` (lighter "one-look" review,
built for large or AI-generated contributions), `QuantumInfo` (README).

**Exists (file counts from the repository tree, 2026-12-09)**
- Classical mechanics (66 files): harmonic and damped oscillators, pendulums including period formula, Lagrangian and
  Hamiltonian mechanics, rigid bodies, vis-viva, virial, wave equation:
  https://github.com/leanprover-community/physlib/tree/master/Physlib/ClassicalMechanics
- Electromagnetism (36): potentials, fields, gauge, Maxwell equations in 3D, distributional versions, plane waves:
  https://github.com/leanprover-community/physlib/tree/master/Physlib/Electromagnetism
- Quantum mechanics (78), including Planck's law for blackbody radiation and radiation constants:
  https://github.com/leanprover-community/physlib/blob/master/Physlib/QuantumMechanics/Blackbody/PlancksLaw.lean
- Quantum field theory (76), particle physics and the Standard Model (73), relativity (115), space and time (59),
  string theory (13), cosmology / FLRW (15):
  https://github.com/leanprover-community/physlib/tree/master/Physlib
- Statistical mechanics (8): Boltzmann constant, canonical ensemble (measure-theoretic, discrete and continuous,
  two-state system), microcanonical ensemble and ideal gas:
  https://github.com/leanprover-community/physlib/tree/master/Physlib/StatisticalMechanics ,
  https://github.com/leanprover-community/physlib/blob/master/Physlib/StatisticalMechanics/CanonicalEnsemble/Basic.lean
- Fluid dynamics (17): continuity, Cauchy momentum, Newtonian stress, Navier–Stokes as a definition with
  conservative/convective equivalence, Euler, Bernoulli, isentropic flow:
  https://github.com/leanprover-community/physlib/tree/master/Physlib/FluidDynamics ,
  https://github.com/leanprover-community/physlib/blob/master/Physlib/FluidDynamics/CauchyFlow/NavierStokes.lean
- Condensed matter (16: crystals, Bravais lattices, band theory, tight-binding chain), optics (4: wavelength,
  frequency, polarization): https://github.com/leanprover-community/physlib/tree/master/Physlib/CondensedMatter ,
  https://github.com/leanprover-community/physlib/tree/master/Physlib/Optics
- PhyslibAlpha adds larger, less-reviewed developments (e.g. Ising model, quasi-local Gibbs states, Rayleigh–Jeans,
  Klein–Gordon, Kirchhoff wave formula, 240 probabilistic-theory files):
  https://github.com/leanprover-community/physlib/tree/master/PhyslibAlpha
- Quantum information: entropy (von Neumann, relative, strong subadditivity, data processing), channels, capacity:
  https://github.com/leanprover-community/physlib/tree/master/QuantumInfo
- Units and dimensions module: see section 4.
- Physical constants index with exact SI values checked by Lean (speed of light, Boltzmann constant);
  Planck constant and elementary charge exist but are "not yet in this format":
  https://github.com/leanprover-community/physlib/blob/master/Physlib/Units/Constants.lean

**Incomplete**
- Thermodynamics: the directory's own `Basic.lean` says "This directory is currently a place holder. Please feel free to
  contribute!"; contents are an ideal-gas entropy/adiabatic relation and temperature units only (4 files):
  https://github.com/leanprover-community/physlib/blob/master/Physlib/Thermodynamics/Basic.lean ,
  https://github.com/leanprover-community/physlib/blob/master/Physlib/Thermodynamics/IdealGas/Basic.lean ;
  design discussion (Callen-style axioms): https://leanprover-community.github.io/archive/stream/479953-PhysLean/topic/Thermodynamics.html
- Statistical mechanics: 8 files; no grand canonical ensemble, Fermi–Dirac or Bose–Einstein statistics found in
  `Physlib/` file names (tree search). Source: https://github.com/leanprover-community/physlib/tree/master/Physlib/StatisticalMechanics
- Navier–Stokes is a definition plus form equivalence; no existence or regularity theory (file above).
- Units module self-described as "still experimental and should be adapted based on needs":
  https://github.com/leanprover-community/physlib/blob/master/Physlib/Units/Basic.lean

**Missing (not found in Physlib file names)**
- Chemistry, reaction kinetics (Arrhenius), electrochemistry, biology, pharmacology, epidemiology, earth or
  atmospheric science, materials science beyond crystals, heat transfer. (Tree search of all 1,700+ Physlib files.)
  README states scope is "results ... from physics" and "mainstream physics only":
  https://github.com/leanprover-community/physlib/blob/master/README.md

**Contribution process (primary sources)**
- Open a pull request; discuss larger proposals on Zulip; follow review guidelines; add references to the file's
  References section and the `.bib` file: https://github.com/leanprover-community/physlib/blob/master/CONTRIBUTING.md ,
  https://github.com/leanprover-community/physlib/blob/master/README.md , Zulip channel
  https://leanprover.zulipchat.com/#narrow/channel/479953-Physlib/
- AI policy: AI-assisted contributions are welcome, but a human must vouch for every definition and statement, must
  personally verify bibliographic references, and all communication with reviewers must be human-to-human:
  https://github.com/leanprover-community/physlib/blob/master/AI-POLICY.md
- Hard rules for content: no `axiom`, no `sorry`; use the shared constants and units rather than defining your own;
  `lemma` by default, `theorem` only for well-known physics results (registered in a list); fixed module-doc headings;
  proofs ideally under 50 lines; a lint suite must pass:
  https://github.com/leanprover-community/physlib/blob/master/AGENTS.md
- Open tasks list: https://physlib.io/todo

**Upstream target**
- Any physics formula (thermodynamics, stat mech, fluids, radiation, units, constants) should go to Physlib, entering
  through PhyslibAlpha if it is large or AI-generated, then promoted to Physlib. Pure maths lemmas go to
  `Physlib/Mathematics/ForMathlib/` and then Mathlib. Do not build a parallel units or constants system: AGENTS.md
  requires the existing ones.

---

## 3. SciLean

Licence Apache-2.0; 558 stars; last master commit 2026-02-18; 0 commits in the last 30 days
(https://github.com/lecopivo/SciLean).

**Exists**
- Scientific computing in Lean: automatic differentiation, n-dimensional arrays, symbolic manipulation of
  gradients/integrals, optimization, OpenBLAS-backed numerics; book "Scientific Computing in Lean":
  https://github.com/lecopivo/SciLean/blob/master/README.md , https://lecopivo.github.io/scientific-computing-lean/

**Incomplete**
- README: "early stage of development ... just a proof of concept" (same README).
- Activity has paused on master since February 2026 (commit history above). Whether work continues on other
  branches: UNVERIFIED.

**Missing**
- Not a library of proved scientific formulas; no physics/chemistry formula collection found.

**Upstream target**
- Not a target for formula libraries. Possibly useful later for computable evaluation of formulas.

---

## 4. Units and dimensional analysis

**Exists**
- Physlib `Units/` (25 files): `Dimension B` as a commutative group over any basis of base dimensions (default basis
  length, time, mass, charge, temperature; also an ISQ basis), rational exponents, unit systems and SI choices,
  dimension-carrying quantities (`WithDim` for area, energy, mass, momentum, pressure, speed), dimensional versions of
  derivatives (`FDeriv.lean`) and integrals (`Integral.lean`), a bridge to ISQ:
  https://github.com/leanprover-community/physlib/tree/master/Physlib/Units ,
  https://github.com/leanprover-community/physlib/blob/master/Physlib/Units/Dimension.lean
- Paper: Bobbin, Jones, Velkey, Josephson, "Formalizing dimensional analysis using the Lean theorem prover" (2025),
  dimensions as an abelian group, dimensional homogeneity, Lennard-Jones example: https://arxiv.org/abs/2509.13142 ;
  code (Apache-2.0, last push 2025-09-12): https://github.com/ATOMSLab/LeanDimensionalAnalysis
- ecyrbe/lean-units (MIT, last push 2025-10-26): dimensions and SI/Imperial units; formal proofs "work in progress":
  https://github.com/ecyrbe/lean-units , https://reservoir.lean-lang.org/@ecyrbe/lean-units
- Terence Tao's Analysis companion has an SI and unit-system framework:
  https://github.com/teorth/analysis/blob/main/Analysis/Misc/SI.lean ,
  https://github.com/teorth/analysis/blob/main/Analysis/Misc/UnitsSystem.lean
- ctzurcanu/lean-measure (GPL-3.0, last push 2024-08-04): https://github.com/ctzurcanu/lean-measure ;
  discussion https://leanprover-community.github.io/archive/stream/445230-Lean-for-Scientists-and-Engineers-2024/topic/Dims.20and.20Units.20for.20Physics.html
- NASA JPL "PropertyKindCalculus", a formalization of Dybkær's ontology of properties (licence NOASSERTION, pushed 2026-12-08):
  https://github.com/nasa-jpl/PropertyKindCalculus
- ATLAS `PhyslibExt/Units/` adds electrical and engineering dimensions on top of Physlib:
  https://github.com/facebookresearch/atlas-lean/tree/main/PhyslibExt/Units

**Incomplete**
- Physlib units are "experimental" (Units/Basic.lean note); temperature as a fundamental choice is a recorded TODO
  (same file). Zulip threads: https://leanprover.zulipchat.com/#narrow/channel/479953-Physlib/topic/physical.20units. ,
  https://leanprover.zulipchat.com/#narrow/channel/116395-maths/topic/Dimensional.20Analysis.20Revisited/with/530238303
- Buckingham π theorem in Lean: not found (an Idris/Agda formalization exists, not Lean: https://arxiv.org/abs/2308.09481 ).

**Missing**
- Amount of substance (mole) and luminous intensity are not in Physlib's default 5-dimension basis (Dimension.lean
  header); whether the ISQ basis file covers them fully: UNVERIFIED.
- No units support in Mathlib (section 1).

**Upstream target**
- Physlib `Units/`. Its AGENTS.md requires new work to use its constants and units; a separate units library would
  duplicate it.

---

## 5. Chemistry

**Exists**
- ATLAS (facebookresearch/atlas-lean) `Domains/Chemistry` (69 files) and `PhyslibExt/Chemistry` (34 files): adsorption
  isotherms (Langmuir, Freundlich, BET), Arrhenius conductance, Butler–Volmer, Marcus theory, plug-flow and stirred-tank
  reactors, Rachford–Rice, stoichiometry (balance, extent of reaction), rate laws, thermochemistry, first law, entropy,
  kinetic theory, gas equations, Einstein heat capacity, isotope patterns:
  https://github.com/facebookresearch/atlas-lean/tree/main/Domains/Chemistry ,
  https://github.com/facebookresearch/atlas-lean/tree/main/PhyslibExt/Chemistry
- Paper: "Formalizing chemical physics using the Lean theorem prover" (Digital Discovery 2024), Langmuir and BET
  derivations, Boyle's law; Lean 3: https://doi.org/10.1039/D3DD00077J , https://arxiv.org/abs/2210.12150 ;
  code (no licence file; last push 2024-03-12): https://github.com/ATOMSLab/LeanChemicalTheories
- Chemical reaction network theory (CRNT) in Lean 4:
  - marpaia/crnt-lean (MIT, pushed 2026-11-03): https://github.com/marpaia/crnt-lean
  - Global convergence of detailed-balanced mass-action systems (Apache-2.0): https://github.com/BitMiracle-AI/detailed-balance-gac ;
    paper https://arxiv.org/pdf/2610.30808 (title only checked via search: UNVERIFIED content)
  - Complex-balanced and deficiency-zero follow-ups (licences not checked):
    https://github.com/sanaykshah/gac-complex-balanced , https://github.com/hllqkb/deficiency-zero-gac
  - Non-mass-action kinetics (Arrhenius, Hill, Michaelis–Menten) multistability: https://github.com/ivan-fr/crnt-nonmass-action
  - Older attempt (no licence, 2024): https://github.com/mdnestor/ChemicalReactionNetworkTheory
- Mass-action ODE file in DeepMind's formal-papers (Apache-2.0):
  https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ODE/MassAction.lean
- Stereochemistry (CIP rules), Apache-2.0, very new: https://github.com/graviterra/stereolib

**Incomplete**
- Most chemistry formalizations are recent (2026), small-team or single-author, and agent-built; their review depth
  varies (see ATLAS review guide https://github.com/facebookresearch/atlas-lean/blob/main/docs/contributing/reviewing.md ).
- A "LeanChem" project by that name: not found.

**Missing**
- No chemistry library in Mathlib or Physlib (sections 1 and 2). A community-reviewed home for chemistry does not exist.

**Upstream target**
- Physical chemistry that is physics (statistical thermodynamics, radiation, kinetic theory, gas laws) fits Physlib.
- Chemistry proper (stoichiometry, reaction networks, equilibria) has no community upstream; Physlib's scope is
  "mainstream physics only" (README). A separate library is justified here, but it should reuse Physlib units and
  constants and check overlap with ATLAS and crnt-lean first.

---

## 6. Biology, biochemistry, pharmacology, epidemiology

**Exists**
- ATLAS `Domains/Biology` (1,530 files), including epidemiology (180), dynamics (105, incl. Michaelis–Menten quasi-steady-state),
  ecology (114), biophysics (75), neuroscience, phylogenetics, physiology, pharmacokinetics-adjacent clearance models;
  Michaelis–Menten linearizations (Lineweaver–Burk, Hanes–Woolf, Eadie–Hofstee), competitive inhibition, SIR variants:
  https://github.com/facebookresearch/atlas-lean/tree/main/Domains/Biology ,
  https://github.com/facebookresearch/atlas-lean/blob/main/Domains/Biology/LineweaverBurk.lean ,
  https://github.com/facebookresearch/atlas-lean/tree/main/Domains/Biology/Epidemiology
- ATLAS `WantedExt/Biology` holds 948 stated-but-unproved targets (e.g. SIR with ICU constraints, Michaelis–Menten
  window uniqueness): https://github.com/facebookresearch/atlas-lean/tree/main/WantedExt/Biology
- CRNT projects (section 5) cover mass-action biochemistry.

**Incomplete**
- Outside ATLAS, no independent Lean library for epidemiology or pharmacology was found (GitHub code search for
  "Michaelis" and "SIR" in Lean returned ATLAS, LeanPool and DeepMind formal-papers only).

**Missing**
- Compartmental pharmacokinetics as a dedicated library: not found outside ATLAS file names (UNVERIFIED whether ATLAS
  covers one-/two-compartment PK in full).

**Upstream target**
- None in Mathlib/Physlib. ATLAS is the de facto home but is a company project with an unusual licence notice (below).

### Note on ATLAS licence and nature
- `LICENSE` is Apache-2.0 but begins with the line: "Codebase is not intended for use to train, fine-tune, distill,
  evaluate, or otherwise develop ML models": https://github.com/facebookresearch/atlas-lean/blob/main/LICENSE .
  Legal effect of this prefix on reuse: UNVERIFIED; get advice before copying code.
- Built mostly by AI agents with human-set priorities and pull-request review:
  https://github.com/facebookresearch/atlas-lean/blob/main/README.md
- Its `PhyslibExt` follows Physlib conventions and is meant to extend Physlib:
  https://github.com/facebookresearch/atlas-lean/blob/main/PhyslibExt/README.md

---

## 7. Thermodynamics, statistical mechanics, fluids, materials, earth and atmospheric science

**Thermodynamics**
- Exists: Physlib ideal-gas entropy and temperature units (section 2); ATLAS `PhyslibExt/Thermodynamics` (gas cycles,
  exergy, open control volume) and chemistry thermodynamics files:
  https://github.com/facebookresearch/atlas-lean/tree/main/PhyslibExt/Thermodynamics ;
  older Lean 3 Kelvin–Planck/Clausius/Carnot project (Apache-2.0, 2022): https://github.com/allofphysicsgraph/thermodynamics.lean
- Incomplete: Physlib's thermodynamics directory is a declared placeholder (Thermodynamics/Basic.lean).
- Upstream: Physlib `Thermodynamics/`.

**Statistical mechanics**
- Exists: Physlib canonical and microcanonical ensembles (section 2); ATLAS `PhyslibExt/StatisticalMechanics` (635 files,
  almost all random-cluster model): https://github.com/facebookresearch/atlas-lean/tree/main/PhyslibExt/StatisticalMechanics
- Missing: Fermi–Dirac / Bose–Einstein distributions and their integrals (need polylog; section 1). Not found.
- Upstream: Physlib `StatisticalMechanics/`; the polylog part to Mathlib.

**Fluid dynamics**
- Exists: Physlib definitions of Navier–Stokes, Euler, Bernoulli (section 2); ATLAS hydraulics, Poiseuille, water hammer,
  traffic flow: https://github.com/facebookresearch/atlas-lean/tree/main/PhyslibExt/FluidDynamics
- Research-grade Navier–Stokes formalizations (standalone, not libraries):
  Leray–Hopf weak existence on the 3-torus and R³ (Apache-2.0): https://github.com/uda-lab/leray-hopf ;
  2D Galerkin construction: https://arxiv.org/pdf/2609.33033 , https://github.com/wwang-math/FluidGalerkinLean (no licence);
  OpenAI Lean certificates for Navier–Stokes/Euler results (Apache-2.0): https://github.com/openai/NavierStokesAndEuler ;
  non-uniqueness of unforced Leray–Hopf solutions: https://github.com/mcoiculescu/unforced-leray-hopf-public (claims UNVERIFIED).
- Upstream: Physlib `FluidDynamics/` for physics; PDE analysis to Mathlib.

**Materials science**
- Exists: Physlib crystals/Bravais lattices/band theory (section 2); ATLAS composition conventions (1 file):
  https://github.com/facebookresearch/atlas-lean/tree/main/Domains/MaterialsScience ; ATLAS elasticity and condensed matter:
  https://github.com/facebookresearch/atlas-lean/tree/main/PhyslibExt
- Missing: constitutive laws, diffusion in solids (Fick), phase diagrams as a library: not found.
- Upstream: Physlib `CondensedMatter/` for physics content.

**Earth and atmospheric science**
- Exists: ATLAS `PhyslibExt/EarthScience` (186 files: advection–diffusion, Arrhenius law, atmospheric radiation, blackbody
  flux, buoyancy, carbon cycle, carbonate speciation, climate feedback, geotherms, geotechnical) and
  `Domains/EarthScience` (3 files): https://github.com/facebookresearch/atlas-lean/tree/main/PhyslibExt/EarthScience
- Missing outside ATLAS: not found.
- Upstream: no community home; Physlib only for the physics parts.

---

## 8. Other aggregators worth knowing

- Lean4Physics / "PhysLib" benchmark (a different project from leanprover-community Physlib; naming clash):
  https://arxiv.org/abs/2510.26094
- LeanPool (Apache-2.0), mixed formalizations incl. polylog integrals: https://github.com/LeanPool/lean-pool
- Google DeepMind formal-papers (Apache-2.0): https://github.com/google-deepmind/formal-papers
- Physlib name history and the move: https://leanprover-community.github.io/archive/stream/479953-PhysLean/topic/PhysLean.20moving.20again.html

---

## 9. Implications for our project

1. Mathlib already gives us exp/log/rpow, derivatives, FTC, standard improper integrals, Gamma, zeta values, ODE
   existence/uniqueness and differentiation under the integral. The main analysis gaps are polylog (Fermi–Dirac,
   Bose–Einstein), erf, Lambert W and PDE theory. These gaps should be filled in Mathlib.
2. Physics formulas, units and constants should go to Physlib (through PhyslibAlpha for large or AI-assisted work),
   following its AI policy: a human vouches for each statement and talks to reviewers.
3. Chemistry, biology and earth science have no community upstream. ATLAS covers many of them but is a company
   project with a licence notice that needs legal review. A separate library is defensible here if it reuses
   Physlib's units and constants and does not restate what ATLAS or crnt-lean already prove.
