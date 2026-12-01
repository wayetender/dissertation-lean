# Composable Enhancements for Gradual Assurances

A Lean 4 formalisation of Lucas Waye's PhD dissertation
(Harvard, June 2017), advised by Stephen Chong.

> Waye, *Composable Enhancements for Gradual Assurances*,
> Harvard PhD dissertation, June 2017. https://lucaswaye.com/

## Chapters

| Chapter | Status | Directory |
|---|---|---|
| Whip: Higher-Order Contracts for Modern Services | Formalised — Correct Blame, lift/lower preservation, Thm A.5 | [`whip/`](whip/) |
| Restricted privileges for DC-labels | Formalised (pilot) — DC-label lattice, Thms 1–2 (robust declassification/endorsement checks), Cors. 1–2 | [`restricted-privileges/`](restricted-privileges/) |
| Clio: Cryptographically Secure Information Flow Control on Key-Value Stores | Formalised (pilot) — label lattice, keystores, floor invariant (Lemma B.9, corrected reading), deterministic core of Thm 5.4/B.11, abstract crypto round trip. Bug hunt: Lemma B.9 false as literally stated (syntactic ⋨) — counterexample proved; Start(P) ⊑ Clr(P) needs a private key. CTA game sketched (`CTAGame.lean`); feasibility audit proves Thms 5.3/5.4 as stated there are FALSE (model too thin, `Frac` junk weights — the `Frac` obstruction fixed 2026-11-30: `Frac` now carries `0 < den`, `CompIndist` reflexive/symmetric/transitive, constant scheme CPA secure) — see `clio/README.md` "Proof status". LIO semantics now encoded as the step function (Part 12: concrete term language, `LIOStep`, real store semantics, concrete `lioModel`) — first audit obstruction addressed, ppt still open. §13 proves the two key lemmas for that semantics: `realStepFn_sound` and Lemma B.6 (`lowEquiv_step`, low clause; both-high clause corrected after the `reset` counterexample). §14 proves real-layer invariant preservation (`RealInv`, by one real step / until-low / `j` low steps under a valid strategy). §15 (2026-11-30) restates Thm 5.3 for `lioModel` in concrete bounds (`ctaBound_lio`, stated, not proved): Adv_CTA(A) ≤ Σ_{i<q} Adv_CPA(B_i(A)) + Σ_{p∈ps} Adv_EUF(C(A, p)), with the CPA wrapper `B` defined as a trace-splice hybrid reduction and the EUF wrapper `C` now exhibited (§16, 2026-11-30: instrumented store layer routing one principal's signing through an oracle, query-log origin tagging, forgery extraction proved sound, one-step and whole-run agreement with the uninstrumented layer proved). §19 (2026-11-30) closes the three obstructions blocking `hybridGap_le_cpa`: naive run alignment proved FALSE (a high labeled key can differ across low-equivalent runs), with the conditional form stated (`runAlignment`) and `realStepFn_store_low` proved (high steps don't change the trace); codec length as the named hypothesis `CodecLength`, from which the wrapper's two messages provably have equal length (`cpaWrapper_msgs_equalLength`); granularity identified in range (`hybridGap_le_boundaryGap`: within-put gaps are 0, put-boundary gaps are the boundary gaps) — the last gap, the discharge of `AlignedPut`/`runAlignment`, and the wrapper-advantage identification still open. §24 (2026-12-01) closes the both-high excursion in two-step form: a minimal typing discipline `WellTyped` (ground-string keys, compartment ordering) preserved by `LIOStep`/`LIOReach`, every high excursion ends in a `reset`, and the reset+`label` two-step preserves low equivalence given equal value types (`reset_label_lowEquiv`) — the one-step form is false even for well-typed terms (`reset_breaks_bothHigh_wellTyped`); §24.4 (2026-12-01) formalises the saved-labels provenance (compartment-entries history over `LIOReach`; the final reset of an excursion draws from a shared low-triple pool, and the no-reset condition of `lowEquiv_step_bothHigh` is discharged for well-typed runs) — the type-tag hypothesis, the same-entry claim, and the context agreement remain for `runAlignment` | [`clio/`](clio/) |

Each chapter is a self-contained Lean project in its own subdirectory
(see the chapter's own README for how to check it).

Sources: the dissertation and the Whip paper are at
https://lucaswaye.com/ (not included in this repo).
