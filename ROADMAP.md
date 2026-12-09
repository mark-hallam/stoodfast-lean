# Stoodfast Lean libraries: roadmap

Date: 9 December 2026. Evidence: the feasibility proofs in `FEASIBILITY.md`, the library survey
in `docs/survey-sources.md` (every claim there has a source link), and a count of the 165
Stoodfast formula specs (Nullius ledger library plus the library-build queue). A spec counts
for every field it is tagged with, so the totals add up to more than 165.

## First principles

1. **Write each fact once, in the place the community will keep it.** A second copy of
   something Mathlib or Physlib already has would drift and split reviewers. Pure maths goes to
   Mathlib, physics to Physlib; Stoodfast keeps only what has no community home.
2. **Units first, because every formula needs them.** The foundation (`Stoodfast/Units`) is
   built now, but it must converge with Physlib's units module rather than compete with it
   (see "Units" below).
3. **Missing special functions block whole families of formulas**, so they come before the
   fields that need them.
4. **Be honest about what a proof shows.** Derivable laws get "follows from the definitions";
   empirical laws get units, consistency, limits and well-posedness only.

## Ranked by how many Stoodfast formulas depend on each field

| Rank | Field | Specs tagged | What exists (source in survey) | What to build | Where it should live |
|---|---|---|---|---|---|
| 1 | Thermodynamics and statistical mechanics | 51 | Physlib `Thermodynamics/` is a self-described placeholder; `StatisticalMechanics/` has canonical and microcanonical ensembles, with no Fermi–Dirac or Bose–Einstein statistics | Gibbs relations, Maxwell relations, heat capacities, ideal and real gas laws, Fermi–Dirac and Bose–Einstein integrals (as done in `Feasibility/Thermo.lean`), partition functions | **Physlib** (via PhyslibAlpha) |
| 2 | Chemistry and electrochemistry | 39 | No community home. ATLAS has about 100 chemistry files (licence notice needs legal review). crnt-lean has reaction networks (MIT) | Equilibrium (van 't Hoff, as done here), kinetics (rate laws and their solutions), Nernst and Butler–Volmer, Debye–Hückel, colligative properties | **Stoodfast** (no upstream), reusing Physlib units |
| 3 | Materials and condensed matter | 36 | Physlib has crystals and some condensed-matter physics | Einstein and Debye solids, free-electron models, magnetism (Brillouin, Langevin), thin-film transport | **Physlib** for the physics; Stoodfast for engineering fits |
| 4 | Mechanics | 35 | Physlib classical mechanics; Mathlib ODE theory | Beams, springs, contact, oscillators | **Physlib** |
| 5 | Electromagnetism | 32 | Physlib electromagnetism | Inductance, cavities, emission laws | **Physlib** |
| 6 | Electron and heat transport, thermoelectrics, superconductivity | 28 | Little found | Drift–diffusion, Einstein relation (done), Wiedemann–Franz, BCS gap | **Physlib** |
| 6 | Fluids and acoustics | 28 | Physlib `FluidDynamics/` has Navier–Stokes only as a definition; Mathlib has little PDE theory | Exact laminar solutions (as done here), compressible-flow relations, boundary-layer results stated from their ODEs | **Physlib** for physics; PDE analysis to **Mathlib** |
| 8 | Quantum and nuclear | 23 | Physlib quantum mechanics | Hydrogen, hyperfine, decay laws | **Physlib** |
| 9 | Optics | 17 | Little found | Fresnel, Fabry–Pérot, waveguides | **Physlib** |
| 10 | Astrophysics | 14 | Physlib cosmology | Orbits, ionisation, stellar structure | **Physlib** |
| 11 | Earth and atmospheric science | 8 | ATLAS has about 186 earth-science files (licence review needed); no community home | Standard atmosphere (done here), groundwater (needs the exponential integral) | **Stoodfast** |
| 11 | Biology and biophysics | 8 | ATLAS has many biology files; crnt-lean for reaction networks | Polymer physics (done here), enzyme kinetics, population models | **Stoodfast** (polymer physics could go to Physlib) |
| 13 | Medicine (pharmacokinetics, physiology) | 0 so far | Not found in Mathlib or Physlib | One-compartment model (done here), multi-compartment models, dose–response | **Stoodfast**; add specs first |

## Cross-cutting work, in order

1. **Units: converge with Physlib.** Physlib already has `Units/` (dimensions as a commutative
   group with rational exponents, dimension-carrying quantities) and asks contributors to use it.
   Its default basis lacks amount of substance (mol) and luminous intensity (cd), which
   chemistry and photometry need. Plan: keep `Stoodfast/Units` (seven SI bases, exact SI
   constants, the bridge to the Nullius kernel) as the working layer now; propose the mole and
   candela bases and the SI exact-constant proofs to Physlib; then prove an equivalence between
   the two `Dim` types and turn Stoodfast's into a thin alias. Short-term cost: one extra bridge
   file. Long-term gain: one units system for the whole community.
2. **Special functions into Mathlib** (they block about 10 specs, and every Fermi–Dirac
   formula benefits): polylogarithm, error function, exponential integral, Lambert W, modified
   Bessel functions. Each is a self-contained Mathlib contribution.
3. **Root-defined formulas.** 22 specs define their answer as the root of an equation. A shared
   lemma pattern ("strictly monotone and continuous, so exactly one root", as in
   `Feasibility/Biology.lean`) should be written once.
4. **PDE reductions.** Until Mathlib has the PDE theory, state each reduction (for example
   Navier–Stokes to the annulus equation) as a cited definition, and list them so they can be
   upgraded to proofs later.
5. **ATLAS licence check.** ATLAS overlaps chemistry, biology and earth science heavily. Its
   Apache-2.0 licence carries an added "not for ML training or evaluation" notice; get legal
   advice before reading it for reuse, and never copy from it until then.

## Contribution rules we will follow

* Physlib's AI policy: a human vouches for every statement and talks to reviewers; no `sorry`,
  no axioms. Large or AI-assisted work goes in first through PhyslibAlpha.
* Mathlib's style and review process for the special functions.
* Nothing is pushed or proposed upstream without the operator's yes.
