# Restricted Privileges for DC-Labels in Lean 4

A formalisation of Chapter 4, "Restricted Privileges for
Downgrading", of Lucas Waye's PhD dissertation, *Composable
Enhancements for Gradual Assurances* (Harvard, June 2017), §§4.1–4.4, pp. 50–60,
with the proofs of Appendix B (pp. 113–114). The chapter is an
expanded version of:

> Waye, Buiras, King, Chong & Russo, "It's My Privilege:
> Controlling Downgrading in DC-Labels", STM 2015, LNCS 9331,
> pp. 203–219. https://lucaswaye.com/papers/rprivs-stm15.pdf

Everything is in `RestrictedPrivileges.lean` (core Lean 4.10.0, no
Mathlib).

## What is proved

The dissertation numbers definitions and theorems consecutively
through the thesis; the STM paper restarts them. Both are given.

| Dissertation (page) | STM paper | Lean |
|---|---|---|
| Def. 1, downgrading bounds (53) | Def. 1 | `downgradeBounds` |
| Def. 2, bounded privileges (53) | Def. 2 | `BoundedPrivilege`, `Priv.bounded`, `BoundedPrivilege.permits_declass` |
| Def. 3, robust declassification (54) | Def. 3 | `robustDeclass` |
| Def. 4, robust endorsement (55) | Def. 4 | `robustEndorse` |
| Def. 5, robust privilege (55) | Def. 5 | `RobustPrivilege`, `Priv.robust`, `RobustPrivilege.permits_declass`, `RobustPrivilege.permits_endorse` |
| **Thm. 6, robust declassification check (56)** | Thm. 1 | `robustDeclassCheck` |
| **Thm. 7, robust endorsement check (57)** | Thm. 2 | `robustEndorseCheck` |
| Cor. 8, weakened privilege for declassification (57) | Cor. 1 | `robustDeclassWeakened` |
| Cor. 9, weakened privilege for endorsement (57) | Cor. 2 | `robustEndorseWeakened` |
| §4.4, a composition's guarantee is the intersection (58) | §5 | `Priv.permits_comp` |
| §4.4, bounded with bounded, bounded with robust, robust idempotent (58) | §5 | `Priv.bounded_bounded`, `Priv.bounded_robust_comm`, `Priv.robust_robust` |
| §4.4, endorsement then robust declassification (59) | §5 | `Examples.robust_B_refuses`, `Examples.endorse_with_B`, `Examples.robust_B_permits_after_endorse` |
| §4.2, Fig. 4.2 example (55) | §3 | `Examples.fig42_robust`, `Examples.fig42_not_robust` |
| §4.2, "Only Bob controls Alice's privilege" (53–54) | §3 | `Examples.bobControls_refuses`, `Examples.bobControls_permits` |

The proofs of Theorems 6 and 7 follow Appendix B: completeness
instantiates the quantified condition at the witnesses
`C(Lto) ∧ I(Lpc)` and `C(Lto) ∧ I(Lfrom)` (declassification) or
`I(Lpc) ∧ I(Lfrom)` (endorsement); soundness goes through the least
upper bound.

## The model

**Formulas.** `FormulaLattice` is a class: implication `⇒` with the
lattice laws for `∧`/`∨`, `⊤`/`⊥`, and distributivity of `∧` over `∨`
(Corollaries 8–9 need it). Every abstract theorem holds for every
instance. The intended instance, `cnfLattice`, is positive CNF over
principals (`Principal := String`, a clause is a list of principals,
a formula a list of clauses) with semantic implication; this is the
set "CNF" that Definitions 3–4 quantify over. `boolLattice` is a
second instance.

**Restricted privileges.** `Priv` is an inductive type:

```lean
inductive Priv (F : Type) where
  | raw (p : F)
  | bounded (high low : DCLabel F) (mode : Mode) (inner : Priv F)
  | robust (mode : Mode) (inner : Priv F)
```

`Priv.permits q op Lfrom Lto Lpc` says whether `q` allows the
declassification or endorsement (`op`) from `Lfrom` to `Lto` under
current label `Lpc`: every layer's mode allows `op`, every bounded
layer's bounds hold (Def. 1), every robust layer's condition holds
(Defs. 3–4), and the raw privilege at the core permits the flow
(`C(Lfrom) ⊑c_p C(Lto)` or `I(Lfrom) ⊑i_p I(Lto)`). A bounded or robust
privilege on a raw privilege, as in Definitions 2 and 5, is the
one-layer case; `BoundedPrivilege` and `RobustPrivilege` name it.

`Priv.comp q₁ q₂` puts `q₂` in place of the raw core of `q₁`.
`Priv.permits_comp` states the §4.4 claim for every nesting: if the
two privileges share their raw privilege, the composition permits a
downgrade exactly when both do.

## Checking it

With Lean 4.10.0 installed (the `lean-toolchain` file pins it), from
this directory:

```sh
lean RestrictedPrivileges.lean   # exits 0 with no output
```

There is no `sorry` and no `axiom`. Axioms reported by
`#print axioms`:

- Theorems 6–7, Corollaries 8–9, and the examples that use them:
  `[propext, Classical.choice, Quot.sound]`. Definitions 3–4 are
  stated with negations, and completeness is proved by contradiction.
- `cnfLattice`, `evalCNF_disj`, `Priv.permits_comp`,
  `Priv.bounded_bounded`, the bounded-privilege examples: `[propext]`.
- `Priv.robust_robust`, `Priv.bounded_robust_comm`, the
  `BoundedPrivilege`/`RobustPrivilege` unfoldings: none.

## Differences from the dissertation

- In the §4.4 and §4.2 examples the dissertation does not give the
  current label. The Lean examples use `⟨True, False⟩`, a context
  that no principal has influenced, so only the labels in the text
  matter. The Fig. 4.2 example states no privilege; the negative half
  is proved for every privilege, the positive half for privilege `A`.
- §4.4 also discusses flows built from several separate privileges
  used in sequence (Figs. 4.3–4.5). Those are diagrams of reachable
  labels, not theorems, and are not formalised. Neither is the case
  study of §4.5.
- There is no language or operational semantics. LIO's floating
  current label appears only as `Lpc`.
- The CNF evaluation lemmas repeat ones in `clio/ClioBase.lean`,
  because each chapter is a standalone file.

## Layout

- `RestrictedPrivileges.lean`: Part 1 labels and privileges (§4.1);
  Part 2 bounds and robustness (Defs. 1, 3, 4); Part 3 Theorems 6–7
  and Corollaries 8–9; Part 4 `Priv`, composition, Defs. 2 and 5;
  Part 5 the CNF instance; Part 6 the worked examples; an appendix
  with the Boolean instance.
- `lean-toolchain`: pins Lean 4.10.0.
