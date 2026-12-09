# Can the Stoodfast Lean libraries be built? Feasibility proof by example

Date: 9 December 2026. Lean 4 v4.36.0, Mathlib v4.36.0.

**The question:** "Can you prove it will be possible to build those libraries before we start?"

**The answer:** yes, for the kind of formula Stoodfast holds, with three named limits.
For each of seven fields we took one real formula and formalised it end to end in Lean:
the definitions it rests on (each citing a textbook), its units, and a machine-checked proof
that the formula follows from those definitions. **All seven worked.** There is no `sorry`
(no unfinished proof) and no added axiom; every theorem depends only on Lean's three standard
logical axioms (`propext`, `Classical.choice`, `Quot.sound`). `lake build` is clean.

| Field | Formula (spec) | Result | Effort | Main limit found |
|---|---|---|---|---|
| Thermodynamics and electron transport | Einstein relation, degenerate semiconductor (`einstein-relation`) | **Worked**. Also settled a dispute: the spec's factor 2 is proved correct | ~35 min, 7 compile rounds | Mathlib has no polylogarithm, so we worked from the integral definition of the Fermi–Dirac integral |
| Fluids | Laminar flow through an annulus (`annular-poiseuille-flow`) | **Worked**, plus uniqueness and the narrow-gap limit | ~10 min, 6 rounds | The reduction of Navier–Stokes to the 1-D equation is taken as the definition, not derived |
| Materials | Einstein-solid heat capacity (`einstein-solid-heat-capacity`) | **Worked**, from the partition function, plus the Dulong–Petit limit | ~15 min, 4 rounds | Low-temperature form not yet proved |
| Chemistry | van 't Hoff equation with constant ΔCp (`vant-hoff-equilibrium-constant`) | **Worked**, general law and the spec's integral form | ~15 min, 3 rounds | Constant ΔCp is a modelling hypothesis |
| Biology (biophysics) | Freely jointed polymer chain force (`freely-jointed-chain-extension`) | **Worked**, including proof that the inverse Langevin function the spec needs is well defined | ~20 min, 5 rounds | Sphere integral reduced to one variable by hand; Mathlib lacks `coth` and the Langevin function |
| Medicine | One-compartment pharmacokinetics (standard IV-bolus model; no spec yet) | **Worked** as a fitted model: solution, uniqueness, half-life, AUC = Dose/CL, mass balance | ~10 min, 2 rounds | Empirical model: Lean proves consistency, not that patients obey it |
| Earth science | Air pressure with a temperature lapse rate (`barometric-pressure-lapse-rate`) | **Worked**, plus uniqueness and the isothermal limit | ~5 min, 3 rounds | Uniqueness needs the profile to be differentiable at ground level |

The time box was two hours per field; none needed more than about 35 minutes.

## Layer test: do upper fields really reuse a shared chemistry layer?

The libraries are designed as layers (see `ROADMAP.md`): chemistry is written once and
biology, medicine and materials build on it. Two proofs test that this works in practice.

| Test | What was proved | Result | Effort |
|---|---|---|---|
| Biochemistry on chemistry | The Michaelis–Menten enzyme rate law, derived from the chemistry layer's law of mass action for `E + S ⇌ ES → E + P`. Enzyme and matter conservation are proved from the equations, not assumed (`Feasibility/Biochemistry.lean`) | **Worked** | ~10 min, 1 compile round |
| Medicine on chemistry | The drug-concentration curve, obtained from the layer's first-order decay theorem with no new calculus (`conc_via_chemistry` in `Feasibility/Medicine.lean`) | **Worked** | ~5 min, 2 rounds |

Limit: the Michaelis–Menten law rests on the steady-state approximation. Lean proves the law
holds exactly at instants when the enzyme complex is steady; it does not prove how close the
true rate stays in between (that needs singular-perturbation analysis, not done).

## What "worked" means, honestly

* **Derivable laws** (Einstein relation, annular flow, Einstein solid, van 't Hoff, freely
  jointed chain, barometric formula): Lean proves the formula *follows exactly* from the
  stated model definitions. It does not prove the model describes nature; that is the job of
  Nullius's data gates.
* **Fitted models** (pharmacokinetics): Lean proves units, internal consistency and that the
  stated solution solves the model, never that the model is true.
* **Statements were checked for faithfulness**: each main theorem was read against its
  textbook definition, not just compiled. Remaining "to check" citations (equation numbers)
  are marked in the files.

## The three limits for the whole library (from counting the 165 Stoodfast specs)

1. **Special functions Mathlib lacks.** 20 of 165 specs (12%) use a special function. Most are
   Fermi–Dirac integrals (10), which we have just shown can be handled from the integral
   definition. The truly missing ones are the polylogarithm, Lambert W, erf/erfc, the
   exponential integral and the modified Bessel functions (about 10 specs). These must be
   written first, ideally contributed to Mathlib.
2. **Partial differential equations.** Fluids, heat transfer and groundwater (for example the
   Theis well) start from PDEs. Mathlib has little PDE theory, so for now the reduction to an
   ordinary equation is stated as the definition and cited. That is honest but leaves the
   derivation from Navier–Stokes outside the proof.
3. **Empirical laws** (Colebrook friction, Manning, Sellmeier fits, pharmacokinetic fits)
   cannot be proved true. Lean can prove units, consistency, limits and that a stated solution
   solves the stated model. 22 specs define their answer as the root of an equation; for those,
   proving the root exists and is unique (as done here for the polymer chain) is the key step.

## A finding worth acting on

The Nullius ledger records an independent AI review that marked `einstein-relation` as
"wrong" because of its factor 2. Lean now proves that, for the unnormalised Fermi–Dirac
integral Nullius uses, dF½/dη = ½·F₋½, so the factor 2 is required and **the spec is right**.
This shows the value of the library: a proof settles a disagreement between two AI reviewers.
(The ledger was not edited; this needs the operator's decision.)

## Where the evidence is

* Lean files: `Stoodfast/Feasibility/*.lean` and the chemistry layer `Stoodfast/Chemistry/`, built by `lake build`.
* Per-field notes: `docs/feasibility/*.md` (theorems, effort, limits, sources).
* Plain-English report: `docs/feasibility-report.html`.

## How to re-check

```
lake exe cache get   # download Mathlib's prebuilt files
lake build           # rebuilds everything; prints the axioms of every main theorem
grep -rn sorry Stoodfast   # finds nothing except the words "no `sorry`" in comments
```
