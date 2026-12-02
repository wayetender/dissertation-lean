# Clio in Lean 4

A formalisation in Lean 4 of Chapter 4 of Lucas Waye's PhD
dissertation, *Composable Enhancements for Gradual Assurances*
(Harvard, June 2017), based on:

> Waye, Buiras, Arden, Russo & Chong, "Cryptographically Secure
> Information Flow Control on Key-Value Stores", Proc. ACM CCS
> 2017, pp. 1893–1907. DOI 10.1145/3133956.3134036,
> arXiv:1708.08895. https://lucaswaye.com/papers/clio-ccs17.pdf

Clio is an information-flow control system extending LIO with a
key-value store. Programs run with a current label and a
clearance; `store` puts a labeled value in an untrusted store and
`fetch` reads one back. Clio maps security labels to
cryptographic keys: data is encrypted per confidentiality
category and signed per integrity category (category keys,
§4.1), serialized with its key and a version number to prevent
replay, and decrypted/verified on fetch. Labels are DC labels
extended with an availability component: triples ⟨C, I, A⟩
(App. A.1). The store has a level ℓ describing how trusted it
is; the adversary may read, write and corrupt store entries
subject to ℓ.

Lean 4.10, core Lean only — no Mathlib, no `Set`, no `sorry`.
Two files: `Clio.lean` (the deterministic core) and
`CTAGame.lean` (43,718 lines: the games, the LIO semantics as a
step function, and the reduction). Section numbers §13–§48 below
are our work order in the Lean file, not dissertation
sections.

## What is proved

| Paper statement | Lean theorem |
|---|---|
| Label lattice ⟨C, I, A⟩; keystores min/max/Start/Clr (App. A.1, A.8) | `labelJoin_lub`, `labelMeet_glb`, `hasPriv_iff`, `start_le_clearance` |
| Floor invariant, preserved by every step | `inv_start`, `inv_step`, `inv_reachable` |
| **Lemma B.9 — Starting Label is a Floor (App. B.4), semantic reading** | `starting_label_floor` |
| **Thm 5.4 / B.11 — Leveraged Forgery, deterministic core (App. B.5)** | `no_forged_store`, `max_not_imp_outside` |
| Abstract crypto; layered enc/dec, concatenated signatures (§4.1, App. A.7) | `decFor_encFor`, `verifyFor_signFor`, `deserialize_serialize` |
| LIO semantics as the step function; real-step soundness; Lemma B.6, deterministic part (§3, §4, §13) | `LIOStep`, `LIOReach`, `realStepFn`, `stepP`, `lioModel`, `realStepFn_sound`, `lowEquiv_step`, `realInv_stepP` |
| Context agreement; full run alignment, conditional form (§26–§27) | `ctxAgree_highFR`, `runAlignment_cond` |
| Hybrid gap bound in range (§28, §30) | `hybridGap_le_cpa_in_range`, `hybridGap_le_cpa_in_range_B` |
| Step 3: extraction completeness; simulation relation (§31–§32) | `extractForgery_isSome_iff`, `simCoversForgers_of_layerTracking` |
| **Bound assembled, conditional form (§33)** | `ctaBound_lio_B_proof` |
| **Asymptotic `CTA_secure`, conditional form (§34)** | `CTA_secure_of_uniform` |
| Typed judgment; subject reduction, disjunctive form (§35) | `Typed_step`, `bothHighHyps_of_typed` |
| Corrected type-tag; context-hole-type lemma (§36) | `compTypeTag_corrected`, `bothHighHyps_of_typed_corrected`, `holeTy_congr` |
| Thm 5.4 / B.11 — Leveraged Forgery, asymptotic conditional form (§37) | `LF_secure_of_uniform` |
| PPT runtime; `CTA_secure` with real ppt adversaries (§40) | `CTA_secure_of_ppt` |
| Thm 5.4 / B.11 — Leveraged Forgery with real ppt adversaries, sampled variant (§44) | `LF_secure_of_ppt` |
| Store-typing invariant; non-disjunctive subject reduction; whole-type agreement (§38) | `STyped_step`, `wholeType_agree` |
| Derivation tracking; shared frame-type list via `TypedAgree` (§39) | `plugsShareFrameTys_of_typedAgree`, `bothHighHyps_of_typedAgree` |
| `TypedAgree` at the reset point (§41); `hDone` via `InnerPlugCompat` (§42) | `typedAgree_reset`, `typedAgree_reset_of_innerPlugCompat` |
| `InnerPlugCompat` from run-starts frame agreement, hole case (§43) | `innerPlugCompat_of_runStartsCompat_hole`, `bothHigh_terminal_hole` |
| `LFSimAgrees` refuted as stated (relabeling); corrected conditional form (§45) | `relabel_check_gap`, `LFSimAgreesCorrected` |
| `wholeTy`; compC `InnerPlugCompat` (§46) | `innerPlugCompat_of_runStartsCompat`, `bothHigh_terminal` |
| Corrected step agreement refuted (clearance gap); corrected multi-step induction (§47) | `lfStepAgreementKeylessCorrected_false`, `stepPGoI_agree_keyless` |
| Lemma D plumbing: clearance projection/agreement (§48) | `pureStep_clrAgree`, `realStepFn_pure_branch` |

Formulas are CNF (`Principal := String`, a clause is
`List Principal`, a formula is `List Clause`), with semantic
implication; `∧` is list append, `∨` is the pairwise union of
clauses. Terms are a concrete de Bruijn language (`Term`, `Val`,
evaluation contexts `ECtx`) with the paper's small-step rules
as the inductive `LIOStep`, the ideal store layer, serialization
through a `Cryptosystem` with a `Codec`, and the real layer
(`RealCfg`, `realStepFn`, `runUntilLow`, `lowStepFn`, `stepP`),
wired into a concrete `ClioModel` (`lioModel`) on which the CTA
game runs. Cryptographic correctness is carried by a `Crypto`
structure's fields, never by Lean `axiom`s; `toyCrypto` shows
the structure is satisfiable.

## The main theorems, in conditional form

**Theorem 5.3 (CTA Security)** is proved as
`CTA_secure_of_uniform` — in conditional form. The bound it
rests on, `ctaBound_lio_B_proof` (§33), says the CTA advantage
is at most the sum of the B'-wrapper CPA advantages plus the
sum of the EUF advantages. Its exact hypotheses are: validity
of the adversary's choices (carried, not consumed);
`1 ≤ hybridCount`; the telescope's total-weight hypotheses;
`RunsAligned`; `GapConstInRange`; `EncKeyReind`; and
`BoundaryGapsLeCPA_B` (the `i = 0` and last gaps). The
asymptotic form adds the diagonal hypotheses
(`UniformDiagonalCPA_B`, `DiagonalEUF`, `PolyHybridCount`,
`CTAExperimentsTotalWeight`). The stated `ctaBound_lio` with
the original `cpaWrapper` is *not* proved — only the B'
(re-encryption) version is.

**Theorem 5.4 (Leveraged Forgery)** is proved as
`LF_secure_of_uniform` — in conditional form. The link
(`simWin_le_euf`, §37.3) says the simulated no-replay
verifying-win probability is at most the EUF advantage of a
dedicated wrapper `lfWrapper` that mirrors the LF experiment
(the §16.5 `eufWrapper` cannot be used: it runs different
terms from different starting labels). Its hypotheses are the
uniform package `LFUniformHypotheses`: diagonal EUF security
for `lfWrapper`, simulation agreement (`LFSimAgrees`),
verifying agreement (`LFSimVerifying`), the link weight
condition, and replay negligibility. Restated with real ppt
adversaries in §44 (`LF_secure_of_ppt`, sampled extraction
variant — the exhibited `lfWrapper` passes whole distributions
to `extractForgery` and is not per-sample polynomial, F2; the
diagonal EUF hypothesis is discharged from `EUF_secure_ppt`).
`LFSimAgrees` is still a hypothesis: the sim is blind to
p-confidential entries (the check, not the keys — no key
privacy is needed, the real and sim key draws coincide), so
simulation agreement needs a strategy-information argument.
In §45 that argument's limit is proved: `LFSimAgrees` is
FALSE as stated for hiding schemes (`relabel_check_gap` —
relabeling only the availability component flips the sim
check with no forgery involved, so the strategy-information
lemma cannot close it), and `LFCheckGapNegligible` is FALSE
as stated too. In §47 the corrected step agreement is itself refuted
(`lfStepAgreementKeylessCorrected_false` — a clearance gap:
the genuine run stores a p-free put the sim run cannot
reach, since its clearance is stuck at the `.label` guard),
so `LFSimAgreesCorrected` as stated is vacuous; the real
target is the conditional form from
`LFStepAgreementKeylessCorrected2` (corrected step agreement
plus `ClearanceAgrees`), with the multi-step induction
`stepPGoI_agree_keyless` proved from the same clearance. The verifying win — the
first `p`-signature is checked directly on the trace — is
needed because in the simulation `p`'s keystore entry is
keyless, so a plain win could come from a value whose
`p`-signature is garbage. A win can also be a replay of a
queried message, which extraction correctly refuses (§37.1);
the replay win is a separate negligible term.

The blocker was never "no probability" — Mathlib has
measure-theoretic probability. It is "no computational
cryptography framework": no PPT adversary model, no
game/negligibility library. This project stays in core Lean, so
the framework had to be built here: a sound `Frac`, `Dist`
distributions, `CompIndist` as an equivalence relation,
negligibility, and — in §40 — a real ppt runtime model
(Option B: budget + stipulated efficiency; a fully verified ppt
predicate for arbitrary Lean-function adversaries is
impossible, since their internal computation is unobservable).
The old `True`-bodied ppt markers are deleted; the real
predicates live in §40.4, and `CTA_secure_of_ppt` takes real
degree-uniform `CPA_secure_ppt` plus `IKCPA_secure` (key
privacy, a new scheme assumption) as hypotheses. The diagonal
CPA hypothesis is discharged from scheme security plus the
wrapper budget bounds (the CPA wrapper's budget is independent
of the gap index); the exact `EncKeyReind` does *not* follow
from IK-CPA — only its negligible form (`EncKeyReindPPT`), so
the bound carries a negligible error term. The EUF leg is for
the sampled extraction variant only (the exhibited
`eufWrapper` is not per-sample polynomial); `EUF_secure_ppt`
is not a hypothesis of the final theorem. Still named
hypotheses: `LayerHybridBridge`, `CpaWrapperBIsPpt`,
`CheckGapNegligible`.

## What the audit found

Several statements turned out false, and each falsehood was
proved rather than forced. These are findings about the Lean
sketch, not about the paper: the paper's theorems concern the
real semantics, and the sketch abstracts away exactly the
content their proofs use.

- The game-sketch Theorems 5.3/5.4 as stated in `CTAGame.lean`
  are **false** (the model is too thin), with an explicit
  counterexample — so there is no proof of them to find there.
- The **exact** probabilistic Lemma B.6 is **false**: a
  distinguisher wins with probability 1 at `hybridCount = 0`
  (`probB6_exact_false`). Only the negligible form is the
  consistent reading, and its proof *is* the main reduction.
  The paper is caught between its two low-equivalence rules:
  the printed rule makes the exact form true but breaks
  lock-step preservation; the corrected rule preserves
  lock-step but breaks exact distributional agreement. Naive
  run alignment is **false** for the same reason (store keys
  can be high labeled strings).
- The exact gap-bound identification is **impossible in this
  framework for any wrapper design**: the distinguisher knows
  the keys and the plaintexts, and distributions are finite
  lists, so it checks support membership directly. Keystore
  embedding is obstructed the same way (`embedObstruction`):
  a non-genuine entry breaks the store-layer round trip.
  Re-encryption (Design B') restates the assumption in pure
  key-privacy form (`EncKeyReind`); it does not remove it.
- The naive total-variation bound is **false** for arbitrary
  distinguishers (counterexample: `pure true` vs `pure false`
  gives a difference of 2, not 1); the provable form carries a
  constant factor per distinguisher. Step 3's simulation was
  first proved **vacuous** (the signing oracle was never
  invoked — `eufWrapper_advantage_zero`), then fixed by
  routing on "first principal that has a key or is `p`". In
  the end Step 3 is **not needed for the bound**: the EUF sum
  is nonnegative slack, and the telescope's last-hybrid
  identification is exact, so the gap it bridges is already 0.
- Subject reduction (§35) is **disjunctive**: a step preserves
  the type, *or* it is a `FetchMismatch` — `fetchValid` returns
  an arbitrary value unconstrained by the fetch's default. The
  repair is a store-typing invariant, still open. A genuine bug
  was found and repaired in §35: `Term.shift` / `Term.subst`
  treated `.fix` as a binder; it binds nothing.
- The type-tag (§36) is **false as stated**: two whole terms of
  the same type with the same (low-equivalent) context can have
  comp redexes whose done-bodies have different ground types
  (`compTypeTag_false`) — a `lam` side-term's domain type is
  free when its bound variable is unused. The hole's type *is*
  determined, but by the whole type plus the context plus the
  frame types (`holeTy`); the corrected tag is proved
  (`compTypeTag_corrected`), modulo a shared frame-type list.

## What remains

For the unconditional bound: the type-tag's remaining burden
is discharging the two §46 hypotheses — `HoleTypeAgree`
(start-based `holeTy` pinning) and `SidesAgreeFull` from
`RunStartsCompat` (term-level ground-uniqueness; lam-domain
freedom denies the naive form). The compC case of
`InnerPlugCompat` is proved (§46, conditional on those two),
the hole case is proved (§43, from the run-starts
compatibility assumption `RunStartsCompat`), whole-type
agreement `τ1 = τ2` is proved (§38, `wholeType_agree`), and
`PlugsShareFrameTys` as stated is *not* dischargeable from
term-level hypotheses at all (the §36.2 counterexample; the
fix is the relational judgment `TypedAgree`, §39).
the final reset (needs an I/A-boundedness argument);
`ExcursionsReturn` (typing gives no step bound; `fix` admits
nontermination); the two boundary gaps (`i = 0`
marginalisation; the last gap needs `probB6_negligible`, the
main reduction); the `q = 0` case; the named ppt hypotheses
(`LayerHybridBridge`, `CpaWrapperBIsPpt`,
`CheckGapNegligible`) and the sampled-vs-exhibited EUF gap;
exhibited EUF gap; proving the conditional `LFSimAgrees`
from `LFStepAgreementKeylessCorrected2` (the one-step
relational lemma plus liftings plus the joint transfer
induction — §48 proved the projection/agreement plumbing;
the converse of `TermClrAgree_proj_eq` is FALSE, so
`findRedex` agreement needs a direct induction),
`StoreSigsQueried` provenance, l.I-resolution hypothesis,
`LFSimVerifying`, and replay negligibility for Thm 5.4;
`CodecLength`; `AlignedPut` discharge.

## Two small notes on the statements

Both minor, both with the paper's intended reading proved
alongside — recorded for precision, not as objections.

**(1) Lemma B.9 — strictness is up to logical equivalence.**
Read literally, with `≠` as syntactic list inequality, the
lemma is slightly too strong: unlabeling a value labeled with
the starting label itself produces an integrity formula that
is syntactically a different list but semantically just `p ∧ q`.
Recorded as `starting_label_floor_syn_false`. The lemma holds
under the reading the paper evidently intends — formulas
compared up to logical equivalence — proved as
`starting_label_floor`.

**(2) `Start(P) ⊑ Clr(P)` needs a private key in the keystore.**
All three components reduce to `max(P) ⇒ min(P)`, which holds
iff P contains a private-key principal. Proved as
`start_le_clearance` under `∃ q, q ∈ privPrins P`, and
`start_not_le_clearance_of_no_priv` shows the hypothesis is
necessary. In the paper's games the keystore always contains
freshly generated private keys, so it never bites there.

## Checking it

Install Lean 4.10.0 (e.g. via [elan](https://lean-lang.org/)), then
from this directory:

```sh
lean Clio.lean     # exits 0, no errors
lean CTAGame.lean  # exits 0, no errors
```

There is no `sorry` anywhere. Axioms, checked with
`#print axioms <theorem>`: the deterministic core is
`[propext, Quot.sound]`; the main theorems
(`ctaBound_lio_B_proof`, `CTA_secure_of_uniform`,
`CTA_secure_of_ppt`, `LF_secure_of_uniform`,
`LF_secure_of_ppt`, `runAlignment_cond`, `ctxAgree_highFR`,
`bothHigh_terminal_hole`, `bothHigh_terminal`) are
`[propext, Classical.choice, Quot.sound]`; some lemmas
(`signLayersOracle_agree`, `Typed_wellTyped`) need no axioms
at all. The §36 tag results are `[propext]`
(`compTypeTag_corrected`) and `[propext, Quot.sound]`
(`bothHighHyps_of_typed_corrected`); the refutation
`compTypeTag_false` and `holeTy_congr` need no axioms. The
§45 refutation `relabel_check_gap` is
`[propext, Quot.sound]`. The §47 refutation
`lfStepAgreementKeylessCorrected_false` and the induction
`stepPGoI_agree_keyless` are `[propext, Quot.sound]`. The
§48 plumbing `pureStep_clrAgree` is `[propext]`.

## What is *not* formalised (yet)

- §6 implementation and case study: not theorems, not
  formalised.
- The dissertation PDF's text is garbled (custom font
  encoding), so the definitions and theorems were verified
  against the CCS 2017 / arXiv paper instead; the
  dissertation's Chapter 4 proofs were not recovered verbatim,
  so the Lean proofs are reconstructions of the paper's
  argument, not a transcription.

## Layout

- `Clio.lean` — the deterministic core: CNF formulas, the
  ⟨C, I, A⟩ label lattice, keystores, configurations and steps,
  the floor invariant and Lemma B.9, the deterministic core of
  Theorem 5.4 / B.11, and abstract cryptography with the
  serialize/deserialize round trip.
- `CTAGame.lean` — the CTA security game (§5): probability
  plumbing (`Frac`, `Dist`, `CompIndist`); the CTA/CPA/EUF-CMA
  games and Theorems 5.3/5.4 stated, not proved, in their
  original form; the feasibility audit (proved refutations);
  the LIO semantics as the step function (concrete term
  language, small-step rules, ideal and real store layers,
  serialization, concrete model `lioModel`); and the reduction
  §§13–48.
- `lean-toolchain` — pins Lean 4.10.0.

Sources: the dissertation and the CCS 2017 paper are at
https://lucaswaye.com/ (not included in this repo).
