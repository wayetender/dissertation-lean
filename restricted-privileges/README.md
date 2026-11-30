# Restricted Privileges for DC-Labels in Lean 4

A formalisation in Lean 4 of Chapter 3, "Restricted Privileges for
Downgrading", of Lucas Waye's PhD dissertation, *Composable
Enhancements for Gradual Assurances* (Harvard, June 2017), based on:

> Waye, Buiras, King, Chong & Russo, "It's My Privilege:
> Controlling Downgrading in DC-Labels", STM 2015, LNCS 9331,
> pp. 203–219. https://lucaswaye.com/papers/rprivs-stm15.pdf

## What is formalised

In `RestrictedPrivileges.lean` (Lean 4.10, core Lean only — no
Mathlib, no `Set`):

| Paper statement | Lean theorem |
|---|---|
| DC-label lattice (§2, Figs. 1–3) | `conf_join_lub`, `conf_meet_glb`, `int_join_lub`, `int_meet_glb`, `labelJoin_lub`, `labelMeet_glb`, `labelLe_refl`, `labelLe_trans` |
| Privileges (Fig. 6) | `confLePriv_of_confLe`, `intLePriv_of_intLe`, `labelLePriv_of_labelLe`, `confLePriv_mono`, `intLePriv_mono` |
| Downgrading bounds, bounded privileges (Defs. 1–2) | `downgradeBounds`, `boundedDeclassifies_iff`, `boundedEndorses_iff` |
| Robust declassification / endorsement (Defs. 3–4) | `robustDeclass`, `robustEndorse` |
| **Thm 1 — Robust Declassification Check (§3.4)** | `robustDeclassCheck` |
| **Thm 2 — Robust Endorsement Check (§3.4)** | `robustEndorseCheck` |
| Cor. 1 — weakened privilege, declassification (§4) | `robustDeclassWeakened` |
| Cor. 2 — weakened privilege, endorsement (§4) | `robustEndorseWeakened` |
| Composition of bounded privileges (§3.5) | `downgradeBounds_compose`, `robust_idempotent` |
| Concrete lattice (axioms are satisfiable) | `boolLattice` (+ a worked example) |
| **CNF model (§2, lowering)** | `cnfLattice`, `evalCNF_conj`, `evalCNF_disj`, `evalCNF_eq_true` |
| **Thm 1 at CNF** | `robustDeclassCheckCNF` |
| **Thm 2 at CNF** | `robustEndorseCheckCNF` |
| Cors. 1–2 at CNF | `robustDeclassWeakenedCNF`, `robustEndorseWeakenedCNF` |
| Worked examples in CNF | `aliceDeclassRobust`, `aliceEndorseRobust` |

Formulas are modelled abstractly: a `FormulaLattice` structure
carries implication `⇒` with the lattice laws for `∧`/`∨`,
`⊤`/`⊥`, and distributivity of `∧` over `∨`. Every theorem is
proved for all such lattices, so the lattice laws are explicit
hypotheses, not hidden axioms. That abstract model is then
lowered to concrete CNF in Parts 9–10: `Principal := String`,
a clause is `List Principal`, a formula is `List (List Principal)`,
`⇒` is semantic implication, `∧` is list append, `∨` is the
pairwise union of clauses, and `cnfLattice` is proved to satisfy
all the lattice laws — the substantive step is `evalCNF_disj`,
that a disjunction is true exactly when one side is true.

## Checking it

Install Lean 4.10.0 (e.g. via [elan](https://lean-lang.org/)), then
from this directory:

```sh
lean RestrictedPrivileges.lean   # exits 0, no errors
```

There is no `sorry` anywhere. Axioms, checked with
`#print axioms <theorem>`:

- `robustDeclassCheck`, `robustEndorseCheck`,
  `robustDeclassWeakened`, `robustEndorseWeakened`:
  `[propext, Classical.choice, Quot.sound]` — the standard
  classical axioms. They arise genuinely: Definitions 3–4 are
  stated with negations, and the forward directions of
  Theorems 1–2 are proved by contrapositive, via
  `Classical.byContradiction` (core Lean has no `by_contra`).
- `boolLattice`: `[propext]`.
- `cnfLattice`, `evalCNF_disj`: `[propext, Quot.sound]` — no
  `Classical.choice`: the lattice instance is proved without
  classical logic.
- `robustDeclassCheckCNF`, `robustEndorseCheckCNF`,
  `robustDeclassWeakenedCNF`, `robustEndorseWeakenedCNF`,
  `aliceDeclassRobust`, `aliceEndorseRobust`:
  `[propext, Classical.choice, Quot.sound]` — inherited from
  the abstract Theorems 1–2.
- Lattice and composition lemmas (`labelLe_meet`,
  `downgradeBounds_compose`, `robust_idempotent`, …): no axioms.

## What is *not* formalised (yet)

- The dissertation PDF's text is garbled (custom font encoding),
  so the definitions and theorems were verified against the STM
  2015 paper instead; the dissertation's Appendix B proofs of
  Theorems 1–2 were not recovered verbatim, so the Lean proofs
  are reconstructions of the paper's argument (contrapositive
  plus a witness instantiation), not a transcription.
- No language or operational semantics: the chapter is about
  labels and privileges, and LIO-style floating labels appear
  only as the current label `Lpc`.
- §3.5's multi-privilege interactions are figure-driven; only
  bounded composition and robust idempotence are formalised.
- §3.6 case studies and the Hails vulnerability (§6) are
  examples, not theorems, and are not formalised.

## Layout

- `RestrictedPrivileges.lean` — the whole formalisation:
  the formula lattice, DC-labels, privileges, bounded and
  robust privileges, Theorems 1–2, Corollaries 1–2,
  composition, the Boolean instance, and the CNF lowering
  (Parts 9–10: `cnfLattice`, the CNF specialisations of
  Theorems 1–2 and Corollaries 1–2, and two worked examples).
- `lean-toolchain` — pins Lean 4.10.0.

Sources: the dissertation and the STM paper are at
https://lucaswaye.com/ (not included in this repo).
