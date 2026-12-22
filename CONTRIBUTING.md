# Contributing to Stoodfast Lean (for people and for AI agents)

## The layers (lower layers never import higher ones)

1. `Stoodfast/Units/` — dimensions, quantities, exact SI constants.
2. Mathlib — all mathematics.
3. `Stoodfast/Physics/` — the root: `StatMech/`, `Thermodynamics/`, `Kinetics/`, `Continuum/`, ...
4. `Stoodfast/Chemistry/` — built on Physics.
5. `Stoodfast/Transport/`, `Stoodfast/Materials/`, `Stoodfast/Biochemistry/`,
   `Stoodfast/Medicine/`, `Stoodfast/Fields/` — built on the layers below.

A formula in an upper layer imports the layer below and reuses its theorems; it never restates them.

## Rules

* **No `sorry`, no `admit`, no new `axiom`, no `native_decide`.** End each file with
  `#print axioms` for its main theorems; only `propext`, `Classical.choice`, `Quot.sound` may appear.
* **Faithful statements.** A correct proof of a wrong statement is worthless. Every definition
  cites its textbook or paper in the docstring. Cite only what you are sure of; write
  "to check" next to an equation or section number you could not confirm.
* **Honest limits.** Modelling assumptions are definitions or hypotheses, never axioms. The
  module docstring says in plain English what is proved, what is assumed and what is NOT proved.
  Never claim more than Lean proved. Empirical laws: prove units, consistency, limits,
  well-posedness only.
* **Real analysis in ℝ; units as separate dimension theorems** proved with `by dim_eq`
  (see `Stoodfast/Units/Dimension.lean`).
* **Nothing private**: no personal names, emails, or machine paths in any file.
* **Mathlib style.** Each file starts with the standard header

  ```
  /-
  Copyright (c) 2026 Stoodfast contributors. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Stoodfast contributors
  -/
  ```

  then its imports, then a module docstring `/-! ... -/` with a title, a `## Main results`
  list (theorem names with one-line statements; add `## Main definitions` where useful), and
  `## Assumptions` / `## Not proved` sections. Every public `def`, `theorem` and `lemma` has
  a `/-- ... -/` docstring. Mathlib's style linters (`linter.mathlibStandardSet`) and Lean's
  `linter.missingDocs` are on for the whole library (`lakefile.toml`), so `lake build` shows
  any warning; a build must have none. `python3 scripts/check-docs.py` checks the headers and
  docstrings, including theorem docstrings, which the Lean linter does not cover.

## Checking

```
export PATH=$HOME/.elan/bin:$PATH
lake env lean -Dweak.linter.mathlibStandardSet=true -Dlinter.missingDocs=true \
  Stoodfast/Path/To/File.lean                 # check one file with the linters (30-60 s)
python3 scripts/check-docs.py Stoodfast/Path/To/File.lean
lake build Stoodfast.Path.To.Module           # build one module so others can import it
```

CI also runs `python3 scripts/second-checker.py`: nanoda, a checker written separately from
Lean, verifies every theorem named in `docs/links.json` again. It needs a finished build, cargo
and about 6 GB of free memory. When `lean-toolchain` changes, change the `lean4export` commit
pinned in that script to the matching release.

When several agents work at once: build only your own modules by name, never a bare
`lake build`, and never edit a file you did not create.

## Linking Stoodfast specs

A *spec* is a formula record in the Nullius ledger library (`library/specs/<field>/<id>.json`,
read only). To link one, prove a theorem that states the spec's `exact` expression (or one of
its `limits`) inside the library, name it, and add an entry to a fragment file
`docs/links/<area>.json`:

```json
[
  {
    "spec": "einstein-relation",
    "field": "transport",
    "lean_file": "Stoodfast/Feasibility/Thermo.lean",
    "theorems": ["Stoodfast.Feasibility.Thermo.einstein_fermi_dirac"],
    "kind": "derived",
    "proved": "The spec's exact formula follows from zero drift-diffusion current and Fermi-Dirac statistics.",
    "assumed": "Drift-diffusion current law; parabolic band; thermal equilibrium.",
    "not_proved": "Non-degenerate limit; that real semiconductors obey the model."
  }
]
```

`kind` is one of:
* `derived` — the spec's exact formula is proved from lower-layer definitions;
* `solves-model` — the formula is proved to solve (and ideally uniquely solve) a stated model equation;
* `limits` — one or more of the spec's stated limits are proved from the exact expression;
* `identity` — an algebraic or closed-form identity of the spec's expression is proved (for example its integral evaluated);
* `units-only` — only dimensional consistency is proved.

If Lean shows a spec is wrong or ambiguous (a stated limit that is false, a formula that does
not follow), do NOT edit the ledger: write the finding with the theorem name in
`docs/spec-findings.md` (append a section).
