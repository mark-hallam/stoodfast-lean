# Stoodfast Lean libraries: roadmap

Date: 9 December 2026 (restructured into layers the same day, at the operator's direction).
Evidence: the feasibility proofs in `FEASIBILITY.md`, the library survey in
`docs/survey-sources.md` (every claim there has a source link), and a count of the 165
Stoodfast formula specs. A spec counts for every field it is tagged with, so the totals add
up to more than 165.

## The design: layers built bottom-up, not field silos

Chemistry, biology, medicine and materials science all rest on the same facts about atoms,
molecules and reactions. So those facts are written **once**, in a shared chemistry layer, and
the layers above reuse them. Each field still works at the right level for its formulas: not
everything is derived from atoms. A population-genetics law comes from probability, and a
fitted drug model comes from statistics.

```mermaid
graph BT
  U["1 · Units and constants<br/>(Stoodfast/Units, converging with Physlib)"]
  M["2 · Mathematics<br/>(Mathlib: calculus, integrals, probability)"]
  P["3 · Physics<br/>quantum · statistical mechanics · continuum mechanics · electromagnetism<br/>(Physlib)"]
  C["4 · Chemistry<br/>bonding · thermodynamics · equilibrium · kinetics<br/>(Stoodfast/Chemistry)"]
  MAT["5a · Materials"]
  BIO["5b · Biochemistry and biology"]
  MED["5c · Medicine"]
  ES["5d · Earth science"]
  M --> P
  U --> P
  P --> C
  U --> C
  C --> MAT
  P -->|continuum mechanics| MAT
  C --> BIO
  M -->|population maths, probability| BIO
  BIO --> MED
  C -->|first-order kinetics| MED
  M -->|statistics, fitted models| MED
  P -->|fluids, thermodynamics| ES
  C --> ES
```

The same diagram in words (each line reads "builds on"):

| Layer | Builds on | Examples of what follows from what |
|---|---|---|
| 1. Units and constants | nothing | SI dimensions, exact constants |
| 2. Mathematics (Mathlib) | nothing | calculus, integrals, probability |
| 3. Physics | 1, 2 | Einstein relation from drift–diffusion and Fermi–Dirac statistics; annular flow from the momentum equation |
| 4. Chemistry | 1, 2, 3 | van 't Hoff from Gibbs energy (thermodynamics); rate laws from mass action |
| 5a. Materials | 4 + continuum mechanics (3) | Einstein-solid heat capacity from statistical mechanics; oxide growth from kinetics and diffusion |
| 5b. Biochemistry and biology | 4 + population maths (2) | Michaelis–Menten from mass-action kinetics; Hardy–Weinberg from probability; polymer stretching from statistical mechanics |
| 5c. Medicine | 5b, 4 + statistics (2) | Pharmacokinetics as first-order kinetics; SIR epidemics as mass-action-style population models; fitted dose–response |
| 5d. Earth science | 3, 4 | Barometric formula from hydrostatics and the ideal gas law |

### The reuse has been tested, not just drawn

* `Stoodfast/Chemistry/Kinetics.lean` is the first file of the chemistry layer: the law of
  mass action and the first-order decay theorem.
* **Biochemistry reuses it:** `Stoodfast/Feasibility/Biochemistry.lean` derives the
  Michaelis–Menten rate law from mass action applied to `E + S ⇌ ES → E + P`. Enzyme
  conservation is proved from the equations, not assumed.
* **Medicine reuses it:** `Stoodfast/Feasibility/Medicine.lean` (`conc_via_chemistry`) obtains
  the drug-concentration curve from the layer's first-order theorem with no new calculus.

## Status (11 December 2026, version 0.2.0)

Version 0.2.0 made the library easier to read and to reuse, without changing what it
proves: API documentation (doc-gen4, published by CI), Mathlib's style linters with a
docstring on every public declaration, and general foundations that repeated facts now
follow from: first-order linear equations and conservation laws (`Physics/ODE/`),
mass-action reaction networks (`Physics/Kinetics/Network.lean`) and dimensional
homogeneity with the Buckingham π theorem (`Units/Homogeneity.lean`). Next steps: outside
review, offering general lemmas upstream
(`docs/upstream-candidates.md`), turning more `units-only` and `limits` links into
`derived` ones, and adopting Lean's module system.

## Status (14 December 2026)

2,229 theorems in 214 Lean files; 416 ledger specs linked (`docs/links.json`): 146 derived
from a lower layer or a stated balance, 59 proved to solve their model, 32 identities, 171
with stated limits proved, 8 with units only. Clean build, no `sorry`, standard axioms only.
The 249 specs added on 14 December are in `Stoodfast/Fields/` (one file per topic) and the
fragments `docs/links/*-2.json`, `acoustics-geophysics.json` and `biophysics-chemistry.json`.

| Layer | State |
|---|---|
| 1. Units | Done: dimensions group, quantities, exact SI constants, Nullius kernel bridge; dimensional homogeneity and the Buckingham π theorem (0.2.0). |
| 3. Physics | Statistical mechanics (canonical ensemble, oscillator, Planck, paramagnet, Fermi–Dirac integrals with limits and the Sommerfeld expansion, phonon integrals), thermodynamics, kinetics, continuum mechanics, electromagnetism (modest), classical mechanics, BCS gap equation. |
| 4. Chemistry | Equilibrium, van 't Hoff, Kirchhoff, Nernst, Eyring, colligative properties, acid–base, electrolytes, Butler–Volmer and more, all on the physics layer. |
| 5. Upper | Transport and thermoelectrics (every thermoelectric spec derived, with both limits), materials, biochemistry, medicine, and field files for fluids, electromagnetism, optics, nuclear, mechanics, astrophysics, quantum, geophysics. |

**Main blockers now** (each one a Mathlib contribution): the error function (3 specs),
Bessel and Kelvin functions beyond `J` (about 6), Lambert W (about 4), elliptic-integral
asymptotics (about 3). Spec findings are in `docs/spec-findings.md`.

## First principles

1. **Write each fact once, in the lowest layer it belongs to.** A formula in an upper layer
   must import the layer below, never restate it.
2. **Write it in the place the community will keep it.** Pure maths goes to Mathlib, physics to
   Physlib; Stoodfast keeps the layers with no community home (chemistry and everything above).
3. **Each field uses the right level.** Derive from the layer below when the formula really
   follows from it; otherwise state the model honestly at its own level.
4. **Be honest about what a proof shows.** Derivable laws get "follows from the layer below";
   empirical laws get units, consistency, limits and well-posedness only.

## Build order (bottom-up), with the number of Stoodfast specs each layer carries

| Order | Layer and module | Specs tagged | What exists (source in survey) | What to build | Where it lives |
|---|---|---|---|---|---|
| 1 | **Units and constants** | all 165 | Physlib `Units/` (experimental; no mole or candela in its default basis). Stoodfast `Units/` built and proved | Converge the two (see below) | Stoodfast now, **Physlib** long-term |
| 2 | **Maths gaps** | about 10 blocked | Mathlib lacks polylogarithm, erf, exponential integral, Lambert W, modified Bessel; little PDE theory | Those special functions; a shared "exactly one root" lemma for the 22 root-defined specs | **Mathlib** |
| 3a | **Physics: thermodynamics and statistical mechanics** | 51 | Physlib `Thermodynamics/` is a self-described placeholder; no Fermi–Dirac or Bose–Einstein statistics | Gibbs and Maxwell relations, partition functions, quantum statistics | **Physlib** (via PhyslibAlpha) |
| 3b | Physics: mechanics | 35 | Physlib classical mechanics | Beams, contact, oscillators | **Physlib** |
| 3c | Physics: electromagnetism and optics | 32 + 17 | Physlib electromagnetism | Inductance, cavities, Fresnel, waveguides | **Physlib** |
| 3d | Physics: transport, fluids, quantum, nuclear, astrophysics | 28 + 28 + 23 + 14 | Navier–Stokes only as a definition in Physlib | Drift–diffusion, exact laminar flows, compressible flow | **Physlib**; PDE analysis to **Mathlib** |
| 4 | **Chemistry**: thermodynamics, equilibrium, kinetics, electrochemistry, bonding | 39 | No community home. ATLAS has about 100 files (licence needs legal review); crnt-lean has reaction networks (MIT) | Kinetics (started), equilibrium (van 't Hoff proved), Nernst, Butler–Volmer, Debye–Hückel, colligative properties | **Stoodfast** |
| 5a | **Materials** | 36 | Physlib crystals | Einstein and Debye solids, magnetism, thin films, oxidation kinetics | Physics parts to **Physlib**, the rest **Stoodfast** |
| 5b | **Biochemistry and biology** | 8 | ATLAS has many biology files | Enzyme kinetics (Michaelis–Menten proved), binding, polymer physics, population genetics | **Stoodfast** |
| 5c | **Medicine** | 0 so far | Not found in Mathlib or Physlib | Compartment models (one-compartment proved), SIR, dose–response; add specs first | **Stoodfast** |
| 5d | **Earth science** | 8 | ATLAS has about 186 files | Standard atmosphere (proved), groundwater (needs the exponential integral) | **Stoodfast** |

Layers 1 and 2 unblock everything, so they come first. Within layer 3, thermodynamics and
statistical mechanics come first because chemistry (layer 4) stands on them and they carry the
most specs. Layer 5 fields can then be built in parallel, since they share layer 4.

## Cross-cutting work

1. **Units: converge with Physlib.** Physlib already has a units module and asks contributors
   to use it, but its default basis lacks amount of substance (mol) and luminous intensity
   (cd), which chemistry needs. Plan: keep `Stoodfast/Units` as the working layer now; propose
   the mole and candela bases and the exact-constant proofs to Physlib; then prove the two
   `Dim` types equivalent and make Stoodfast's a thin alias. Short-term cost: one extra bridge
   file. Long-term gain: one units system for everyone.
2. **PDE reductions.** Until Mathlib has the theory, state each reduction (for example
   Navier–Stokes to the annulus equation) as a cited definition, and list them for later proof.
3. **ATLAS licence check.** ATLAS overlaps layers 4 and 5 heavily. Its Apache-2.0 licence
   carries an added "not for ML training or evaluation" notice; get legal advice before reuse,
   and copy nothing from it until then.

## Contribution rules we will follow

* Physlib's AI policy: a human vouches for every statement and talks to reviewers; no `sorry`,
  no axioms. Large or AI-assisted work goes in first through PhyslibAlpha.
* Mathlib's style and review process for the special functions.
* Nothing is pushed or proposed upstream without the operator's yes.
