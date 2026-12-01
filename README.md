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
| Clio: Cryptographically Secure Information Flow Control on Key-Value Stores | Formalised (pilot) — label lattice, keystores, floor invariant (Lemma B.9, corrected reading), deterministic core of Thm 5.4/B.11, abstract crypto round trip. Bug hunt: Lemma B.9 false as literally stated (syntactic ⋨) — counterexample proved; Start(P) ⊑ Clr(P) needs a private key. CTA game sketched (`CTAGame.lean`); feasibility audit proves Thms 5.3/5.4 as stated there are FALSE (model too thin, `Frac` junk weights — the `Frac` obstruction fixed 2026-11-30: `Frac` now carries `0 < den`, `CompIndist` reflexive/symmetric/transitive, constant scheme CPA secure) — see `clio/README.md` "Proof status". LIO semantics now encoded as the step function (Part 12: concrete term language, `LIOStep`, real store semantics, concrete `lioModel`) — first audit obstruction addressed, ppt still open. §13 proves the two key lemmas for that semantics: `realStepFn_sound` and Lemma B.6 (`lowEquiv_step`, low clause; both-high clause corrected after the `reset` counterexample). §14 proves real-layer invariant preservation (`RealInv`, by one real step / until-low / `j` low steps under a valid strategy). §15 (2026-11-30) restates Thm 5.3 for `lioModel` in concrete bounds (`ctaBound_lio`, stated, not proved): Adv_CTA(A) ≤ Σ_{i<q} Adv_CPA(B_i(A)) + Σ_{p∈ps} Adv_EUF(C(A, p)), with the CPA wrapper `B` defined as a trace-splice hybrid reduction and the EUF wrapper `C` now exhibited (§16, 2026-11-30: instrumented store layer routing one principal's signing through an oracle, query-log origin tagging, forgery extraction proved sound, one-step and whole-run agreement with the uninstrumented layer proved) | [`clio/`](clio/) |

Each chapter is a self-contained Lean project in its own subdirectory
(see the chapter's own README for how to check it).

Sources: the dissertation and the Whip paper are at
https://lucaswaye.com/ (not included in this repo).
