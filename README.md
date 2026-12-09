# Stoodfast Lean

Machine-checked foundations for the formulas of science, written in
[Lean 4](https://lean-lang.org) (a programming language whose compiler checks mathematical
proofs step by step) on top of [Mathlib](https://github.com/leanprover-community/mathlib4)
(the community's shared maths library).

Stoodfast is a public, agent-first reference of scientific formulas in exact form. This
library is where those formulas are *proved*: each one is derived from cited textbook
definitions, with its units checked, and nothing is assumed without being stated.

**Status:** early, local only, not yet published.

## What is here

| Folder | What it holds |
|---|---|
| `Stoodfast/Units/Dimension.lean` | Physical dimensions as exponent lists over the seven SI base quantities (metre, kilogram, second, ampere, kelvin, mole, candela), with rational exponents. Proved to be a commutative group. The `dim_eq` tactic checks any dimension identity. |
| `Stoodfast/Units/Quantity.lean` | Quantities that carry their dimension in their type, so Lean refuses to add a length to a time. |
| `Stoodfast/Units/Constants.lean` | The seven exact SI defining constants (since 2019) as exact fractions, with the gas constant R and Faraday constant F proved equal to their exact values. |
| `Stoodfast/Chemistry/` | The shared chemistry layer, written once and reused by biology, medicine and materials. So far: the law of mass action and first-order kinetics. |
| `Stoodfast/Bridge/` | A verbatim copy of the Nullius kernel and a proof that it gives the same verdicts as this units library (`homogeneous_iff`), so Nullius can switch over. |
| `Stoodfast/Feasibility/` | One formula proved end to end in each of seven fields, plus Michaelis–Menten derived through the chemistry layer (see `FEASIBILITY.md`). |
| `FEASIBILITY.md`, `docs/feasibility-report.html` | Can these libraries be built? The evidence, field by field. |
| `ROADMAP.md` | The layered design (units, maths, physics, chemistry, then materials, biology, medicine, earth science), the build order, and what belongs upstream in Mathlib or Physlib. |
| `docs/survey-sources.md` | A sourced survey of existing Lean science libraries. |

## Rules this library keeps

* **No `sorry`** (Lean's placeholder for an unfinished proof) and **no new axioms**. Every main
  theorem ends with `#print axioms`, which must list only `propext`, `Classical.choice` and
  `Quot.sound`, Lean's standard logical axioms.
* **Faithful statements.** A correct proof of the wrong statement is worthless, so every
  definition cites its textbook source.
* **Honest limits.** Empirical laws cannot be proved true. For those, Lean proves units,
  internal consistency and that the stated solution solves the stated model, and says so.

## Build it

Install Lean with [elan](https://github.com/leanprover/elan) (Lean's version manager), then:

```bash
lake exe cache get
```

```bash
lake build
```

The first command downloads Mathlib's prebuilt files, so you do not compile Mathlib yourself.
The second checks every proof and prints the axioms of each main theorem.

To confirm the bridge's kernel copy still matches Nullius:

```bash
scripts/check-kernel-copy.sh path/to/nullius/nullius/NulliusKernel.lean
```

## Licence

Apache 2.0, the same licence as Nullius, Mathlib and Physlib.
