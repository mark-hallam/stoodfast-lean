# Decisions log

Decisions taken while building the library autonomously, with the first-principles reason
for each. Newest last.

## 2026-12-09

1. **Seven SI base quantities with rational exponents, as `Multiplicative (Base → ℚ)`.**
   The group laws then come from Mathlib instead of being re-proved by hand, and rational
   exponents cover laws such as `T ∝ a^(3/2)` exactly.
2. **A verbatim copy of the Nullius kernel, plus a proof that it agrees with the new
   library.** This lets Nullius switch over with no change to any past verdict, and a
   checksum script shows the copy is unchanged.
3. **Layers, built bottom-up** (operator direction): units, maths, physics, chemistry, then
   materials, biology, medicine and earth science. Each fact is written once, at the lowest
   layer it belongs to.

## 2026-12-10 (overnight run)

4. **Physics is the root; kinetics sits in the physics layer.** The law of mass action is a
   statement about collision rates (statistical physics), and chemistry, biochemistry and
   pharmacokinetics all reuse it. So `MassAction.lean` moved from `Chemistry/` to
   `Physics/Kinetics/`.
5. **Fermi–Dirac integrals defined from the integral, not from the polylogarithm.** Mathlib
   has no polylogarithm. The integral definition is the textbook one, is what Nullius
   computes, and its derivative and limits are provable today. A polylogarithm bridge can come
   later without changing any statement.
6. **Transport reduced to Fermi–Dirac integrals once, in `Transport/Boltzmann.lean`.**
   The Seebeck, Lorenz and Hall formulas for all scattering mechanisms are then one-line
   corollaries. This is the layered design paying off: seven specs share one proof.
7. **Specs are linked by stating their exact expression in Lean**, never by paraphrase.
   Where a spec defines a quantity by a relation (for example the weighted mobility through
   the conductivity), that relation is the cited definition and the link is marked
   `identity`, not `derived`.
8. **Link fragments per area (`docs/links/*.json`), merged by a script into
   `docs/links.json`.** This lets several workers add links in parallel without editing one
   shared file, and the merge step checks that every theorem named actually exists.
9. **Partial work that does not compile is kept out of the build** (in `wip/`, not
   committed), so `lake build` is clean at every commit.
10. **Helpers restarted on a different model when the first one hit its usage limit**,
    resuming from their partial files rather than starting over.
11. **Library-build specs** (formulas not yet in the ledger) may be linked, but are marked
    `"spec_source": "library-build"`, so nobody mistakes them for verified ledger entries.
12. **Commit only what is in the verified build** (`scripts/commit-verified.sh`): files that parallel workers have not finished stay untracked until they compile and are imported.
13. **Units-only links are counted but labelled.** A spec whose formula needs a function Mathlib lacks still gets its dimensions checked, but the index and report show it as "units only", never as proved.
14. **This session does not push.** Publishing needs the operator's own yes; a relayed message from another session is not that. The main session, which holds the approval, pushes verified commits.

## 2026-12-11 (maturing the library)

15. **API documentation from doc-gen4, publishing only Stoodfast's own pages.** doc-gen4
    documents every imported module, which here is all of Mathlib: several gigabytes, more
    than GitHub Pages serves, and already published by the Mathlib community. So the docs
    workflow keeps Stoodfast's pages and points Mathlib links at the official Mathlib
    documentation (`scripts/prune-docs.py`).
16. **Mathlib's style linters and Lean's missing-docstring linter are on for the whole
    library**, and any warning fails `scripts/check-sorry.sh`. Theorem docstrings, which
    Lean's linter does not check, are checked by `scripts/check-docs.py`. Where a linter could
    only be satisfied by changing a theorem's statement (an unused hypothesis, an unused
    `Fintype` instance), the statement is kept and the linter is switched off for that one
    declaration with a comment: statements are what `docs/links.json` and readers rely on.
17. **`#print axioms` stays at the end of files.** The axiom audit now covers every linked
    theorem, but the in-file lines keep the check visible to a reader of each file.
18. **Lean's module system is not adopted yet.** Lake suggests `module` headers because
    Mathlib uses them; adopting them changes what each file exports and is a separate,
    library-wide change, left for later.
