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
`CTAGame.lean` (60,520 lines: the games, the LIO semantics as a
step function, and the reduction). Section numbers §13–§75 below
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
| Lemma D: clearance transfer; corrected agreement in Full form (§49) | `realStepFn_clearance_agree`, `LFStepAgreementKeylessCorrected2Full` |
| Transfer refuted; corrected side condition; check agreement (§50) | `sideCondTransfer_false`, `LFVerifyResolves`, `StoreSigsQueriedCorrected` |
| Corrected transfer refuted again; `StoreSigsQueried` refuted; weak assembly (§51) | `storeSigsQueried_false`, `sideCondTransferW_false`, `LFStepAgreementKeylessCorrected2FullW` |
| G1+G2 repair; transfer proved; conditional `LFSimAgrees` assembled (§52) | `sideCondTransferW2L`, `lfSimAgrees_of_hypotheses` |
| `probB6_negligible` in conditional form; `q = 0` case; readable-put hybrid (§53) | `hybridTelescope_zero`, `probB6_negligible_of_gapZero`, `probB6_negligible_of_readGap` |
| `StoreSigsQueriedCorrected` + `LFSimVerifying` from `CryptoCorrect` + `KeyPair`; replay negligibility false as stated (§54) | `storeSigsQueriedCorrected_of_cryptoCorrect`, `lfSimVerifying_of_hypotheses`, `verifying_entry_of_plain` |
| Read-hypotheses discharged, conditional/slack form (§55) | `probB6_negligible_of_readGap_discharged`, `probB6_negligible_of_readGap_slack` |
| `ReadTraceAgreeZero` + `ReadGapLastLeCPA` refuted as stated (relabeling strategy); slack form remains the honest final probB6 form (§56) | `readTraceAgreeZero_false`, `readTraceAgreeZero_false_all`, `readGapLastLeCPA_false` |
| LF replay restatement: win restated to non-replay wins (trace-derived `traceNoReplay`), false fifth conjunct dropped (§57) | `LF_secure_noReplay_of_uniform_NR`, `LF_secure_noReplay_of_uniform_sampled_NR`, `LF_secure_noReplay_of_ppt_NR` |
| `HoleTypeAgree` + `SidesAgreeFull` refuted as stated (lam-domain freedom); holeTy existence lemmas; NoFn corrected forms stated (§58) | `holeTypeAgree_false`, `sidesAgreeExtra_not_of_sidesAgree`, `styped_plug_holeTy_exists`, `typedAgree_plug_holeTy_exists` |
| NoFn corrected forms refuted as stated (the `fix` leak); `TyAgreeNF`/`NoFix` development; value uniqueness; NoFnNoFix corrected forms stated (§59) | `holeTypeAgreeNoFn_false`, `sidesAgreeExtraNoFn_not_of_sidesAgree`, `tyAgreeNF_eq_of_noFn`, `styped_typedAgree_value_unique_nofn` |
| Domain-usage development `TyRel`; NoFnNoFix forms discharged from `RunStartsCompat` (§60) | `tyRel_fundamental`, `holeTypeAgreeNoFnNoFix_of_cross`, `sidesAgreeFullNoFnNoFix_of_runStartsCompat`, `runStartsCompatFullNoFnNoFix_of_runStartsCompat` |
| compC-compC re-proof under the corrected hypotheses; side-list equality; both-high reassembly (§61) | `innerPlugCompat_of_runStartsCompat_nofnNoFix`, `sidesAgree_eq`, `bothHigh_terminal_of_runStartsCompat` |
| C-highness at the final reset refuted as stated (low compartment); conditional I/A discharge; IA variant (§62) | `lowComp_counterexample`, `hHighMid_not_implied`, `lcur_high_at_reset_of_last_high`, `bothHigh_terminal_of_runStartsCompat_ia` |
| `ExcursionsReturn` refuted as stated (stuck-high counterexample, no `fix` needed); aligned corrected form (§63) | `excursionsReturn_false`, `excursionsReturnNoFix_false`, `runUntilLow_of_stuck`, `ExcursionsReturnAligned`, `excursionsReturn_to_aligned` |
| Run alignment re-assembled over the aligned excursions hypothesis (§64) | `lowStep_aligned_aligned`, `lowStep_preserves_boundaryAlign_aligned`, `stepPGo_boundaryAlign_aligned`, `runAlignment_cond_aligned` |
| Both-high pieces plugged into the `hBH` slot via a global excursion-starts hypothesis (§65) | `BothHighExcursionHyps`, `lowStep_aligned_aligned_bh`, `stepPGo_boundaryAlign_aligned_bh`, `runAlignment_cond_aligned_bh` |
| `ctxTrack_excursion` strengthened with reachability to the reset config; `hLastHigh` threaded through `ctxAgree_highFR` (§66) | `ctxTrack_excursion_reach`, `ctxAgree_highFR_reach`, `ctxTrack_excursion_cHigh_of_ia` |
| `LCurIABounded` refuted as implied by typing + reachability; conditional discharge via `LabelsBoundedToEll` (§67) | `lcurIA_not_implied_by_typed_reach`, `lcurIA_bounded_of_reach`, `bothHigh_terminal_of_runStartsCompat_ia_bounded` |
| `LabelsBoundedToEll` threaded through the boundary invariant; full IA assembly of `runAlignment_cond`; fetched-value conjunct refuted (§68) | `bothHigh_clause_final_reach`, `BothHighExcursionHypsIA`, `runAlignment_cond_aligned_bh_ia`, `fetch_label_not_bounded_by_got` |
| Full-chain fetched-value refutation; put-label discipline; ∀-form `hGot` unsatisfiable for fetch chains (§69) | `labelsBoundedToEll_not_of_fetchGot`, `hGot_all_unsat_of_fetch`, `fetchGot_all_unsat_69`, `fetchLabel_bounded_of_putDiscipline` |
| Trace-based `hGot` correction; both-high terminals re-assembled over it (§70) | `FRReachGotTyped`, `bothHigh_terminal_of_runStartsCompat_traceGot`, `bothHigh_terminal_of_runStartsCompat_ia_bounded_traceGot`, `hGot_of_deadFetchBranches` |
| Trace-form bundles; both chains replayed over `FRReachGotTyped` (§71) | `BothHighExcursionHypsTrace`, `BothHighExcursionHypsIATrace`, `runAlignment_cond_aligned_bh_trace`, `runAlignment_cond_aligned_bh_ia_trace` |
| Real-layer fetch bridge via `FRReachTraceStored`; `NoForgedStore` stated (§72) | `frStep_lioStep`, `frReachGotTyped_of_traceStored`, `frReachGotTyped_of_fetchBridge`, `deserialize_some_inv` |
| `NoForgedStore` refuted as stated; conditional discharge from four converse hypotheses (§73) | `noForgedStore_toy_false`, `noForgedStore_of_hyps`, `encLayers_of_decLayers`, `codecDecodeEncode_toy`, `verifyImpliesSigned_toy_false` |
| Trace correspondence `realStoreOf`; real-fetch typing; one-step `RealPutsTyped` preservation (§74) | `realStoreOf_eq_some_iff`, `realFetch_typed_matched`, `realFetch_typed_of_noForgedStore`, `realFetch_typed_of_realFetchBridge`, `realStepFn_preserves_realPutsTyped` |
| Full-run bridge across low steps; `VersionsSync`; `RealAdvPutsTyped` refuted as implied by validity (§75) | `runInv_stepPGo`, `stepP_traces_realPutsTyped`, `stepP_traces_versionsSync`, `realFetch_typed_matched_last`, `realAdvPutsTyped_not_of_strategyValid` |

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
(re-encryption) version is. §53 proves `probB6_negligible`
in conditional form (`probB6_negligible_of_readGap`) from
four undischarged named hypotheses (`ReadTelescope`,
`ReadGapLeCPA`, `UniformDiagonalReadCPA`, `PolyReadCount`).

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
`stepPGoI_agree_keyless` proved from the same clearance. §49
proves it in the `Full` form
(`LFStepAgreementKeylessCorrected2Full`), with Lemma D
(`stepPGo_clearance_agree_full`); the original as stated
needs the stronger `ClearanceAgreesFull` (boundary plus every
`runUntilLow` intermediate) plus `P0.lookup p = none`. §52
proves the conditional `LFSimAgrees`
(`lfSimAgrees_of_hypotheses`) from the named bundle
`LFSimAgreesHypotheses`, via the repaired transfer
`sideCondTransferW2L` (G1: fetch coverage over the S-updated
config; G2: the side condition weakened to stop at low).
`StoreSigsQueriedCorrected` is proved in §54
(`storeSigsQueriedCorrected_of_cryptoCorrect`) from
enc-injectivity, i.e. `CryptoCorrect` + `KeyPair`, and
`LFSimVerifying` is proved there too
(`lfSimVerifying_of_hypotheses`, via `verifying_entry_of_plain`).
Replay negligibility, by contrast, is FALSE as stated: a replay
win is achievable with probability 1, since the store's own
message lands in the query log (obstruction documented in §54.3;
the Lean refutation is not yet attempted). The verifying win — the
first `p`-signature is checked directly on the trace — is
needed because in the simulation `p`'s keystore entry is
keyless, so a plain win could come from a value whose
`p`-signature is garbage. A win can also be a replay of a
queried message, which extraction correctly refuses (§37.1) —
and the replay win is not negligible at all, which is why §57
restates Thm 5.4 over non-replay wins (user decision 2026-12-02,
EUF convention): the win is `hasFreshHighValue ∧ traceNoReplay`,
the false fifth conjunct is dropped (the restated bundles have
no replay conjunct), and the three restated theorems are proved
with `Prob[NR win] ≤ eufAdvantage(lfWrapper)`, no replay term.
Limitation: the restated win is trace-derived and narrower than
the full EUF-style non-replay win — only `traceNR ≤ logNR` is
proved, the converse log→trace characterisation is not proved;
the check gap is untouched, and no Lean refutation of the old
replay statement was attempted.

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

## Interesting findings along the way

Formalising the argument kept turning up surprises — statements
that looked true and weren't, each proved false rather than
forced. (These are findings about the Lean sketch, not the
paper: the paper's theorems concern the real semantics, and
the sketch abstracts away exactly the content their proofs
use.)

- **The sketch can't carry the theorems.** The game-sketch
  Theorems 5.3/5.4 as first stated are **false** — the model
  is too thin, with an explicit counterexample. There is no
  proof of them to find there; the real semantics is where
  the content lives.
- **Exact Lemma B.6 is false.** A distinguisher wins with
  probability 1 at `hybridCount = 0`
  (`probB6_exact_false`). Only the negligible form is the
  consistent reading, and its proof *is* the main reduction.
  The paper is caught between its two low-equivalence rules:
  the printed rule makes the exact form true but breaks
  lock-step preservation; the corrected rule preserves
  lock-step but breaks exact distributional agreement. Naive
  run alignment fails for the same reason — store keys can
  be high labeled strings.
- **The exact gap identification is impossible for any
  wrapper.** The distinguisher knows the keys and the
  plaintexts, and distributions are finite lists, so it
  checks support membership directly. Keystore embedding is
  obstructed the same way (`embedObstruction`): a
  non-genuine entry breaks the store-layer round trip.
  Re-encryption (Design B') restates the assumption in pure
  key-privacy form (`EncKeyReind`); it does not remove it.
- **The naive total-variation bound is false** for arbitrary
  distinguishers (`pure true` vs `pure false` gives a
  difference of 2, not 1); the provable form carries a
  constant factor per distinguisher. Step 3's simulation was
  first proved **vacuous** (the signing oracle was never
  invoked — `eufWrapper_advantage_zero`), then fixed by
  routing on "first principal that has a key or is `p`" —
  and in the end Step 3 turned out **not needed for the
  bound**: the EUF sum is nonnegative slack, and the
  telescope's last-hybrid identification is exact, so the
  gap it bridges is already 0.
- **Subject reduction is disjunctive** (§35): a step
  preserves the type, *or* it is a `FetchMismatch` —
  `fetchValid` returns an arbitrary value unconstrained by
  the fetch's default. The repair is a store-typing
  invariant. Along the way a genuine bug surfaced and was
  repaired: `Term.shift` / `Term.subst` treated `.fix` as a
  binder; it binds nothing.
- **The type-tag is false as stated** (§36): two whole terms
  of the same type with the same (low-equivalent) context
  can have comp redexes whose done-bodies have different
  ground types (`compTypeTag_false`) — a `lam` side-term's
  domain type is free when its bound variable is unused.
  The hole's type *is* determined, but by the whole type
  plus the context plus the frame types (`holeTy`); the
  corrected tag is proved (`compTypeTag_corrected`), modulo
  a shared frame-type list.

## What remains

For the unconditional bound: the type-tag's remaining burden
is discharging the two §46 hypotheses — but both are FALSE as
stated, §58: `HoleTypeAgree` (`holeTypeAgree_false`, an
if-redex with lam branches typed `.fn .str (.lio .bool)` by
`STyped` and `.fn .bool (.lio .bool)` by `TypedAgree`) and
`SidesAgreeFull` (`sidesAgreeExtra_not_of_sidesAgree`, an
`ifC` frame satisfying `SidesAgree` but failing the first
extra clause), so `RunStartsCompatFull` does not follow from
`RunStartsCompat`. The common cause is lam-domain freedom (a
`lam` with unused bound variable takes any domain in both
`STyped` and `TypedAgree`); the corrected forms are stated as
defs (§58, `NoFn` — no `.fn` constructor — plus
`HoleTypeAgreeNoFn`/`SidesAgreeFullNoFn`/`RunStartsCompatFullNoFn`),
NOT proved — and both are FALSE as stated too, §59: the leak is
`fix`, not `lam` (`.fix (.lam (.var 0))` is `STyped` at `.str` and
`TypedAgree` at `.bool`, and `.bool` IS `NoFn` — the fix rule takes
`t : .fn τ τ` and returns `τ`, and the lam's domain is free, so the
fixpoint's type is unconstrained, with no application site to pin
it; `holeTypeAgreeNoFn_false`, `sidesAgreeExtraNoFn_not_of_sidesAgree`),
so `RunStartsCompatFullNoFn` does not follow from
`RunStartsCompat` either. What IS proved (§59): `TyAgreeNF`
(agree up to `.fn` domains) with refl/symm/trans and
`tyAgreeNF_eq_of_noFn` (a `NoFn` type is pinned by it), all with no
axioms; the `NoFix` predicate with `nofix_fix_false`, no axioms;
and `styped_typedAgree_value_unique_nofn` `[propext]`
(cross-judgment uniqueness for values). The corrected forms (`HoleTypeAgreeNoFnNoFix` etc. — add `NoFix`
on the redexes/side terms, §59) are now DISCHARGED as stated, §60:
the domain-usage (logical-relations) development `TyRel`
(Kripke-style: the `.fn` case is an implication, defined by
well-founded recursion on type size) gives `tyRel_fundamental`
(induction on all 23 `TypedAgree` cases; the lam case consumes
the implication exactly as designed), and from it
`holeTypeAgreeNoFnNoFix_of_cross`,
`sidesAgreeFullNoFnNoFix_of_runStartsCompat`, and
`runStartsCompatFullNoFnNoFix_of_runStartsCompat` — so
`RunStartsCompatFull` (in its NoFnNoFix form) now follows from
`RunStartsCompat`, closing the §46.6 discharge chain. (The naive
context relation fails — contexts `[.fn .bool .str]` vs
`[.fn .bool .bool]` satisfy pointwise `NoFn σ → τ = σ`, yet
`.app (.var 0) (.val (.bool true))` is `.str` vs `.bool`; §59.4 —
and `tyRel_symm` is unprovable by induction on `τ` alone, so the
right-pin lemma is proved directly instead.) The compC-compC
re-proof under the corrected hypotheses is done, §61, by bypassing
the §58.4 obstruction rather than forcing it: the joint induction
`plug_tyRel` (§61.2) derives the body-type identification directly
from the three plugged derivations, with no rebuild, no side lists,
and no `NoFn` hypothesis on any rebuild type, giving
`innerPlugCompat_of_runStartsCompat_nofnNoFix`, which takes
`RunStartsCompat` (not `Full`) plus `NoFix` of the two run starts
and drops `HoleTypeAgree` and `hUndetIn` (hole-hole and mixed
branches unchanged; `frameAgree` gives one shared `τh`, so both
body types are the same `σ1` and one `hEqσ` serves both conjuncts).
Side-list equality (§46.6 item (b)) is proved in its exact form,
§61: `sidesAgree_eq` (no axioms) — at consuming frames the
`SidesAgree` universal clause identifies the head types itself, so
no type-uniqueness is needed; other frames recurse. And
`bothHigh_terminal_of_runStartsCompat` re-assembles
`bothHigh_terminal` over the §61.3 variant — the hypothesis list
shrinks by two named hypotheses and gains one `NoFix` side
condition. `NoFix` of the run starts remains a named hypothesis
(not discharged from run structure); the original-form
`HoleTypeAgree`/`SidesAgreeFull` are still false as stated
(§58–§59) — the chain routes around them. The forward `holeTy` existence lemmas are
proved (§58, `styped_plug_holeTy_exists`,
`typedAgree_plug_holeTy_exists`, `[propext]`). The compC case of
`InnerPlugCompat` is proved (§46, conditional on those two; §61
re-proves it under the corrected hypotheses),
the hole case is proved (§43, from the run-starts
compatibility assumption `RunStartsCompat`), whole-type
agreement `τ1 = τ2` is proved (§38, `wholeType_agree`), and
`PlugsShareFrameTys` as stated is *not* dischargeable from
term-level hypotheses at all (the §36.2 counterexample; the
fix is the relational judgment `TypedAgree`, §39).
C-highness of `lcur` at the final reset is FALSE as stated, §62:
`lowComp_counterexample` — a low compartment (`L62 = ⟨[[]],
[["p"]], [["p"]]⟩`, term `.comp L62 L62 L62 (.done (.val (.bool
true)))`) satisfies every hypothesis of
`bothHigh_terminal_of_runStartsCompat` except `hHighMid`, while
`confLe cMid1.lcur.C ell.C` holds (`hHighMid_not_implied`).
Mechanism: `label` creates a value with a weak-I label (`l.I =
[]`, i.e. true — the dynamic check only asks `imp lcur.I l.I`),
and `unlabel` joins that weak I into `lcur`, so `intLe lcur.I
ell.I` fails while the C-part stays low. What IS proved
(conditional discharge): `lcur_high_at_reset_of_last_high` (no
axioms) — from the excursion's last step being label-high (`¬
labelLe cMid1.lcur ell`, via `highFRExcursion_last_high`, no
axioms) plus the named hypothesis `LCurIABounded ell cMid1`
(`intLe` ∧ `availLe` of `lcur` vs `ell`), derives `¬ confLe
cMid1.lcur.C ell.C` via the bridge
`not_confLe_of_not_labelLe_ia` (no axioms); the pure-label
refutation `labelLe_not_imply_confLe` `[propext]` shows the I/A
side is load-bearing. Assembled variant
`bothHigh_terminal_of_runStartsCompat_ia` `[propext,
Quot.sound]`: same hypotheses as
`bothHigh_terminal_of_runStartsCompat` with `hHighMid` replaced
by `hLastHigh` + `hIA`. The conditional lemma applies at ANY
excursion's last-step config, so it covers intermediate resets
too — the missing piece at each point is the same
`LCurIABounded` fact plus `¬ labelLe` of that reset's starting
config. Left open: discharging `LCurIABounded` and threading `¬
labelLe cMid1.lcur ell` through `ctxAgree_highFR`. `ExcursionsReturn` is FALSE as stated, §63: from the low config
`rc63` (label `⟨[],[],[]⟩`), one real step unlabels a `p`-labeled
value, raising `lcur` to `⟨[["p"]],[],[]⟩` (high); the next step
reaches `.done`, which is stuck there; `runUntilLow` returns the
current config when fuel runs out, so the whole low step is a
point mass on a stuck high config (`excursionsReturn_false`, and
`excursionsReturnNoFix_false` — the counterexample term is
fix-free, `nofix_t63`, no axioms). The leak is stuckness, not
looping. Corrected form stated as a def, not proved:
`ExcursionsReturnAligned` — the per-run hypothesis the §27 chain
actually consumes (the two `hRet` uses in `lowStep_aligned`);
`excursionsReturn_to_aligned` `[propext, Quot.sound]` (full →
aligned). It is a hypothesis on the adversary's program/strategy,
not a model theorem. The re-assembly over the aligned hypothesis
is done, §64: `lowStep_aligned_aligned`,
`lowStep_preserves_boundaryAlign_aligned`,
`stepPGo_boundaryAlign_aligned`, `runAlignment_cond_aligned`,
all `[propext, Classical.choice, Quot.sound]` — each is the §27
proof verbatim except the hypothesis type and the two `hRet`
uses, replaced by the two conjuncts of one `hRetA hA hLow hP0
hP1` application; the aligned form suffices at both sites with
nothing extra needed. `runAlignment_cond_aligned` takes exactly
the §27 hypothesis list with `ExcursionsReturn` replaced by
`ExcursionsReturnAligned`. The §61/§62 pieces do NOT plug into
the `hBH` slot by substitution (§64.2): `bothHigh_terminal_of_runStartsCompat` is stated for specific run starts; its bundle
(`STyped`/`TypedAgree`/`NoFix` of the starts,
`RunStartsCompat`, decompositions, `hExtend`/`hGot` per-step
facts) is not in scope at the `hBH` application site inside
`lowStep_aligned_aligned` — only `hReach1/2` line up there (via
`frReach_of_highFRExcursion`). The §62 IA variant additionally
needs `hLastHigh` threaded through `ctxAgree_highFR` and
`LCurIABounded` discharged. Two routes forward (§64.2): thread
the bundle through the boundary invariant, or restate §61 for
excursion starts. Route (b) works, §65: the new def
`BothHighExcursionHyps` packages the §61 bundle (typing,
`TypedAgree`, `NoFix`, `RunStartsCompat`, decompositions,
`hExtend`/`hGot`, reachability, C-highness at the reset) as one
global ∀-hypothesis over excursion starts, and the four `_bh`
variants are the §64 chain with `hBH : BothHighHyps ell`
replaced by `hBHB : BothHighExcursionHyps cs codec P ell S` —
at the `hBH` site the bundle is applied to the in-scope
excursion data and `bothHigh_terminal_of_runStartsCompat`
derives the conclusion, so `runAlignment_cond`'s both-high
hypothesis is now discharged from the §61 work, not assumed.
Route (a) fails at the induction step: the bundle for post-step
configs is about different excursions and doesn't follow from
the pre-step bundle; only a global ∀ would survive, which is
route (b) with indirection. The `ctxTrack_excursion` strengthening is done, §66:
`ctxTrack_excursion_reach` is the §26.4 induction with two
extra conjuncts (`FRReach ell c cMid` and `¬ labelLe
cMid.lcur ell` for the reset config; `last` case
`FRReach.refl` + `hhigh`, `cons` case IH reachability
prepended via `FRReach.step hStepCopy`), so reachability is
carried forward through the tracking — no backwards
determinism of the reset step (which fails on `lcur`) is
needed. `ctxAgree_highFR_reach` is the §26.5 assembly with
the strengthened subroutine (only the four calls change) and
gives the §62 IA variant its `hLastHigh` and `hReach1/2` for
the `cMid1/cMid2` it produces. Stretch:
`ctxTrack_excursion_cHigh_of_ia` gives the bundle's
C-highness conjunct from the strengthened tracking + named
`LCurIABounded`. Route (a) from §64.2 remains unneeded.
`LCurIABounded` is NOT implied by typing + reachability +
reset-point + label-high, §67: `lcurIA_not_implied_by_typed_reach`
[propext] — a concrete 9-step run (toLabeled → label a weak-I
value → unlabel it → done) from an `STyped` start reaches a
reset config with `lcur.I = []`, label-high, yet
`¬ LCurIABounded`; the bundle adds no starting-clearance
hypothesis, so it doesn't imply it either. Conditional
discharge: `lcurIA_bounded_of_reach` [propext, Quot.sound] —
`LCurIABounded` follows from start-boundedness + the
corrected hypothesis `LabelsBoundedToEll` (every unlabelled
label and every reset-restored saved label I/A-bounded by
`ell`), via `lcurIA_bounded_directStep` (only `unlabel` /
`reset` change `lcur`; 20-case induction). Stretch:
`bothHigh_terminal_of_runStartsCompat_ia_bounded` — the IA
terminal theorem with `hIA` discharged from start-bound +
`LabelsBoundedToEll`. Why typing can't bound `lcur.I` from
above: the comp discipline + reset side condition bound it
from below only; strategy hypotheses don't touch unlabelled
labels; the floor invariant `LIOInv` gives the opposite
direction (`imp max(P0) lcur.I`); even the game clearance
fails — `label` forces labelled values' `I` to imply
`minFormula P`, but `imp (minFormula P) (maxFormula P0)` is
false in general. `hGot` (fetch bridge) now lands in trace form,
§72.
`LabelsBoundedToEll` is now threaded through the boundary
invariant, §68: `bothHigh_clause_final_reach` is the §26 clause
with the §66 strengthened subroutine (the reset config comes
with `FRReach` from the excursion start and `hLastHigh`), and
the new def `BothHighExcursionHypsIA` is the §65 bundle with
its final conjunct (assumed C-highness) replaced by the IA
inputs — `hStart1` (boundedness at the excursion start) and
`hLB1` (`LabelsBoundedToEll` along the chain); `hLastHigh`
stays out of the bundle, a geometric fact supplied at the site.
The four `_ia` variants (`lowStep_aligned_aligned_bh_ia`,
`lowStep_preserves_boundaryAlign_aligned_bh_ia`,
`stepPGo_boundaryAlign_aligned_bh_ia`,
`runAlignment_cond_aligned_bh_ia`, all `[propext,
Classical.choice, Quot.sound]`) are the §65 chain verbatim
except the bundle type and the `hBH`-site changes (clause is
the `_reach` variant; terminal theorem is
`bothHigh_terminal_of_runStartsCompat_ia_bounded` fed
`hLastHigh0` + `hStart1` + `hLB1`). Stretch: the fetched-value
conjunct does NOT follow from store typing —
`fetch_label_not_bounded_by_got` [propext]: `l = LW67` passes
a fetch (`labelLe l ld`, `availLe ell.A ld.A`, `valTy v = Sig
k`) with a weak-`I` label. Reason: `valTy` drops labels
(`valTy (.labeled v l) = .labeled (valTy v)`), so
`IdealStoreTyped`/`hGot` constrain types only; and with
default label `ld = LW67`, any `l` satisfies `labelLe l ld`.
What the bridge needs instead is a put-label discipline
covering program AND adversary puts (the store is shared;
`applyAdv` puts are arbitrary). The full-chain refutation is
now proved, §69: `labelsBoundedToEll_not_of_fetchGot`
[propext] — §67's nine-step run with the `label` step
replaced by a `fetch` (key `"k"`, event `.got (.bool true)
LW67 (.str "k")`), reaching the same reset config `cMid_67`
with `lcur.I = []`; the same `(v, l)` is pinned at the fetch
step and at the unlabel step, the fetch is type-correct
(`valTy v = Sig k`), yet `LabelsBoundedToEll` fails (the
post-fetch suffix is proved once, parametrically in `v`,
`reachSuffix69`). §69.3: the ∀-form `hGot` is unsatisfiable
for fetch chains — `hGot_all_unsat_of_fetch` (no axioms):
from a fetch redex with a value-independent continuation
(two fetched values of different type both reach `cMid`),
the bundle's ∀-form `hGot` forces two types equal;
`fetchGot_all_unsat_69` (no axioms) is the concrete instance
(`.bool true` vs `.str "x"`). Consequence: the bundle's
`hGot` can never be discharged as stated for a
fetch-containing run. The trace-based correction now lands,
§70: `FRReachGotTyped` (an inductive predicate on the
`FRReach` derivation: every `.got` event in the exhibited
chain is type-correct) replaces the unsatisfiable ∀-form, and
the both-high terminals are re-assembled over it —
`bothHigh_terminal_of_runStartsCompat_traceGot`,
`_ia_traceGot`, `_ia_bounded_traceGot`, all `[propext,
Quot.sound]`, matching the §61/§62/§67 originals (via
`styped_innerPlug_frReach_traceGot`,
`hDone_of_innerPlugCompat_traceGot`,
`typedAgree_reset_of_innerPlugCompat_traceGot`). Key finding:
a standalone inversion lemma is unworkable in Lean 4.10.0
core — `cases` generalizes a constructor-application index
instead of unifying it, and the equation-compiler/recursor
routes for a Prop-valued function on a `Prop` proof are blocked
by large elimination; the fix is to induct on the predicate
itself (`styped_innerPlug_frReach_traceGot` inducts on
`hGotT`), so the eliminator hands over the per-step fact and
the tail directly. The trace form holds on the §69 run where
`fetchGot_all_unsat_69` kills the ∀-form (`gotTypedSuffix69`,
`fetchCond69`, `gotTyped69`, no axioms). Stretch:
`hGot_of_deadFetchBranches` (no axioms; `by_cases`, not
`by_contra`, which doesn't exist in core).
The put-label discipline is now stated precisely, §69:
`PutLabelsBoundedToEll` (program puts),
`AdvPutLabelsBoundedToEll` (adversary puts),
`FetchReturnsStored` (every `.got` matches an earlier
`.put`); `store_put_label_not_bounded` [propext] — store
guards bound the put label from below, so the discipline is
not derivable from typing; `advValid_not_implies_putBounded`
[propext] — validity asks the same below-direction, so a
valid adversary may put a weak-`I` value: the adversary part
is a hypothesis on `S`/`A`. `fetchLabel_bounded_of_putDiscipline`
(no axioms, via `FRReach_trans`) — discipline +
correspondence bounds every fetched label, discharging the
fetched-value part of the unlabel conjunct only; the
label-created part (§67) still needs its own program-level
unlabel discipline. The bundles are now in trace form, §71:
`BothHighExcursionHypsTrace` / `BothHighExcursionHypsIATrace`
are the §65/§68 bundles with the two unsatisfiable ∀-form
`hGot` conjuncts replaced by `FRReachGotTyped Sig hReach0` /
`FRReachGotTyped Sig hReach1`, everything else identical; both
chains replay verbatim except the bundle type and the `hBH`-site
terminal call (`bothHigh_terminal_of_runStartsCompat_traceGot`,
`_ia_bounded_traceGot`), all eight theorems `[propext,
Classical.choice, Quot.sound]`. One fix during the work: a named
binder `(h : P) ∧ Q` does NOT put `h` in scope for `Q` (first
build failed with `unknown identifier 'hReach0'`) — the
`FRReach` proofs became ∃-binders instead, with the obtain
patterns reordered to match. The §71 header states the full
hypothesis list of `runAlignment_cond_aligned_bh_ia_trace` —
the cleanest `runAlignment_cond` variant now in the file
(trace-form bundle, IA route, aligned excursions; no
`BothHighHyps`, no ∀-form `hGot`, no `hHighMid`). Open:
deriving the trace bundles from first principles is now
the §72 bridge, modulo its two named defs — the real-layer
fetch bridge lands, §72: `frStep_lioStep` [propext,
Quot.sound] (FRStep → LIOStep via `LIOStep.ctx` +
`findRedex_ok`); `FRReachTraceStored` (inductive, puts
accumulator) — the corrected trace-based fetch-store
correspondence; `frReachGotTyped_of_traceStored` [propext,
Quot.sound] — STyped start + trace-stored + puts-typed →
`FRReachGotTyped` ∧ STyped at end (induction on the
predicate, maintaining STyped via `STyped_frStep` and typing
each put by `lio_store_typed`); `styped_of_frReachGotTyped`
and `frReachGotTyped_of_fetchBridge` [propext, Quot.sound]
(packaged `FetchBridge`); `mem_putsOfEvent` and
`deserialize_some_inv` [propext] (success yields decoded
triple + `n ≤ n'` + TRUE signature verification). Named defs,
not proved: `NoForgedStore` (forgery direction of
deserialize), `AdvPutTyped` (adversary-put type discipline).
Key scoping: the bridge is a trace fact because `LIOCfg` has
no store and `fetchValid` is non-deterministic in `(v, l)`.
The current `FetchReturnsStored` (§69) does NOT suffice — its
put witness is an arbitrary chain, not a prefix of `h`, so
prefix typing is unavailable in the induction. The real layer
blocks at `NoForgedStore`: needs EUF-CMA (the
`verifyForLabel = true` fact) + decode-direction codec
soundness (`Codec` has only `decode_encode`). `NoForgedStore`
is FALSE as stated, §73: `noForgedStore_toy_false` [propext] —
`.bundled (v,k,0) ["forged"]` deserializes successfully under
the toy scheme (identity decryption, trivially-true
verification) but no genuine serialize produces it (serialize
support is the singleton `[.bundled (v,k,n') []]`). Conditional
discharge: `noForgedStore_of_hyps` [propext, Quot.sound] from
four named converse hypotheses — `CodecDecodeEncode`,
`CodecUnbundleEnc` (encoded-message case only),
`VerifyImpliesSigned` (deterministic EUF), `DecImpliesEnc`
(per-layer decryption soundness) — plus key-pair resolution,
via `encLayers_of_decLayers` [propext, Quot.sound] (dec→enc
lifted through layers, mirroring `decLayers_encLayers`);
`CryptoCorrect` not needed. Toy characterization, 2–2:
`codecDecodeEncode_toy` [propext] and `decImpliesEnc_toy` (no
axioms) hold; `codecUnbundleEnc_toy_false` and
`verifyImpliesSigned_toy_false` (no axioms / [propext]) fail —
a bare `.plain` unbundles with empty sigs, and any sig list
verifies under an empty integrity label. Key scoping: the
deterministic ∀-form cannot follow from `EUF_secure_ppt` — it
is a negligibility statement, and an unbounded adversary can
brute-force keys; only the negligible form has cryptographic
content (F5 point). Open: Lean refutation of the
`FetchReturnsStored` form (mechanism sketched in the §72
header; not attempted in §74); closing the real-layer bridge
from `NoForgedStore` — the trace correspondence lands, §74:
`realStoreOf_eq_some_iff` [propext, Quot.sound]
(`realStoreOf R k = some (c, l)` iff the last `putBits` at `k`
is `.putBits c l k`, via `foldl_realStoreOf_eq_some` /
`foldl_realStoreOf_noPut` [propext]);
`realFetch_typed_matched` [propext, Quot.sound]
(label-matched, via `deserialize_serialize_le`, no
`NoForgedStore`); `realFetch_typed_of_noForgedStore` [propext,
Quot.sound] (general, via `NoForgedStore` + named
`SerializeLabelInj`); `realFetch_typed_of_realFetchBridge`
[propext, Quot.sound] (packaged; bridge = `NoForgedStore` ∧
`SerializeLabelInj`). `RealPutsTyped` is version-free by
design: the `V k ≤ n'` bound holds only for the last put at a
key, so it stays a separate hypothesis in the matched lemma.
One real step preserves `RealPutsTyped` on every support trace
(`realStepFn_preserves_realPutsTyped` [propext, Quot.sound],
via `realStore_put_typed` [propext, Quot.sound] and
`realPutsTyped_store_step` [propext]); `RealAdvPutsTyped` is a
named strategy discipline, unproved. The full-run bridge across
low steps lands, §75: `realStepFn_effect`,
`styped_realStepFn`, `runInv_realStepFn`/`_runUntilLow`/
`_lowStepFn`/`_stepPGo`, `stepP_traces_realPutsTyped` — all
[propext, Classical.choice, Quot.sound] — from an `STyped`
start + `RealFetchBridge` + `RealAdvPutsTyped`, a
`runUntilLow`/`lowStepFn`/`stepPGo` run ends `STyped` at the
same type and `RealPutsTyped` holds on every support trace of
every interaction distribution the game observes (hypotheses:
bridge, strategy put-typing, keystore equality). The
versions-counter invariant lands too: `VersionsSync` (per-put
`n' ≤ V k`; last put at each key `V k ≤ n'`),
`realFetch_typed_matched_last` [propext, Quot.sound],
`versionsSync_last_typed` [propext, Quot.sound], and the
`versionsSync_*` run lemmas + `stepP_traces_versionsSync`
[propext, Classical.choice, Quot.sound]. Two corrections: §74's
`realFetch_typed_matched` takes an all-puts `hPuts` stronger
than its proof needs and undischargable for multi-put traces
(earlier puts have smaller versions) — the last-put form is
the dischargeable one; `StrategyPreservesVersions` is a named
strategy hypothesis. And `RealAdvPutsTyped` discharge is
REFUTED as implied: `realAdvPutsTyped_not_of_strategyValid`
[propext] — the constant forged-put strategy (`.bundled (v,k,0)
["forged"]` at label `⟨[],[],[]⟩`, §73's non-serialize
ciphertext) is `StrategyValid` but breaks `RealPutsTyped`;
`StrategyValid` is label-only and never constrains put values,
so `RealAdvPutsTyped` (and `AdvPutTyped`) remain named
hypotheses on `S`/`A`. Still open: discharging
`StrategyPreservesVersions` and `RealAdvPutsTyped` from first
principles (now known to need a value-constraining strategy
discipline, not validity); deriving
`LabelsBoundedToEll` from first principles (program-level
unlabel discipline for labelled values); deriving
`BothHighExcursionHyps` from first principles (`TypedAgree`
reset-point form; the trace form now comes from the §72
bridge, modulo `NoForgedStore`); `NoFix`
of run starts remains a named hypothesis. The boundary gaps:
`i = 0` is now bounded by the B' wrapper
(`hybridGap_zero_le_cpa_B`, §53, under `EncKeyReindZero`)
and the `q = 0` case is the `i = 0` gap
(`hybridTelescope_zero`, §53) — but
`BoundaryGapsLeCPA_B`'s first conjunct is FALSE at `q = 0`
(`cpaWrapperB_zero_advantage_zero`, §53: the gap is the
whole advantage while the wrapper advantage is 0); the last
gap is now proved in conditional form
(`probB6_negligible_of_gapZero` /
`probB6_negligible_of_readGap`, §53) and the four
read-hypotheses are discharged, §55 — but only in
conditional/slack form: `probB6_negligible_of_readGap_discharged`
cannot be discharged as stated — both `ReadTraceAgreeZero` (the
§19.3 probabilistic Lemma B.6 content) and `ReadGapLastLeCPA`
(the last read gap's marginalisation) are FALSE as stated, §56,
each refuted by a relabeling strategy that relabels puts to
`C = []`, hiding choice-dependent content from the counts while
leaving it visible to the distinguisher; the corrected forms
(stated in the §56 header, not proved) need a strategy
label-preservation hypothesis and the §19.3 last-gap
marginalisation as a hypothesis, respectively — and the honest
final form is the F5 slack version (`probB6_negligible_of_readGap_slack`, no
in-range exact re-keying hypothesis — exact
`ReadEncKeyReind` does not follow from IK-CPA); strict
`PolyReadCount` is FALSE for arbitrary strategies, only the
eventual form holds; the named ppt hypotheses
(`LayerHybridBridge`, `CpaWrapperBIsPpt`,
`CheckGapNegligible`) and the sampled-vs-exhibited EUF gap; the conditional `LFSimAgrees`
is assembled, §52 (`lfSimAgrees_of_hypotheses` from the
named bundle `LFSimAgreesHypotheses`, via the repaired
transfer `sideCondTransferW2L` — G1 repaired by S-aware fetch
coverage, G2 by weakening the side condition to stop at low;
the original `SideCondTransferW2` as stated is NOT proved,
and the earlier transfers are FALSE as stated, §50–§51; the
check-agreement lemmas are proved conditional on
`LFVerifyResolves`), `StoreSigsQueried` provenance (the
as-stated form is FALSE, §51 — `storeSigsQueried_false`;
the corrected form is proved, §54, from `CryptoCorrect` +
`KeyPair`), `LFSimVerifying` (proved, §54), and replay
negligibility, which is FALSE as stated (§54.3 obstruction;
Lean refutation not yet attempted) — restated in §57 over
non-replay wins (EUF convention; restated theorems proved;
the trace-derived win is narrower than the full EUF-style
non-replay win, converse unproved), for Thm 5.4; `CodecLength`;
`AlignedPut` discharge. File hygiene: a Tier 1 dead-code
deletion landed 2026-12-02 — 153 declarations, 3,535 lines,
verified by split compilation with unchanged axiom sets; the
file stands at 60,520 lines. (The first attempt the same day
was blocked: the survey misclassified `mem_catKeys` and
`mem_allAssigns` as dead — both are used by live code through
`.mp`/`.mpr` projections the survey's reference check missed;
the corrected re-verification also excluded `toyModel`,
referenced by a `#check`, and `LFSimAgreesDischarge`, Tier 2.)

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

The file is now ~50,400 lines; a single-file `lean
CTAGame.lean` run needs more than 6 GB of memory (on a 6 GB
machine it is verified by split compilation instead: the
first ~40,000 lines compiled to an `.olean`, then the rest
elaborated against it).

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
§48 plumbing `pureStep_clrAgree` is `[propext]`. The §49
Lemma D results (`realStepFn_clearance_agree`,
`stepPGo_clearance_agree_full`,
`LFStepAgreementKeylessCorrected2Full`) are
`[propext, Classical.choice, Quot.sound]`. The §50
refutation `sideCondTransfer_false` and the
check-agreement lemmas (`deserialize_keyless`,
`valuesOf_agree`, `hasFreshHighValue_agree`) are
`[propext, Quot.sound]`. The §51 refutations
`storeSigsQueried_false` (`[propext]`) and
`sideCondTransferW_false` (`[propext, Quot.sound]`) and the
weak assembly `LFStepAgreementKeylessCorrected2FullW`
(`[propext, Classical.choice, Quot.sound]`). The §53
results (`hybridTelescope_zero`, `hybridGap_zero_le_cpa_B`,
`cpaWrapperB_zero_advantage_zero`) are
`[propext, Quot.sound]`; `probB6_negligible_of_gapZero` and
`probB6_negligible_of_readGap` are
`[propext, Classical.choice, Quot.sound]`. The §52 transfer
and assembly (`sideCondTransferW2L`,
`lfSimAgrees_of_hypotheses`, `lfBody_agree`, `lfSimProb_eq`)
are `[propext, Classical.choice, Quot.sound]`
(`lfSimProb_eq` needs `maxHeartbeats 800000` — its `hpre`
rfl times out in `whnf` at the default 200k). The §55
results (`readTelescope_of_zero`, `readGapLeCPA_of_readGapConst`,
`uniformDiagonalReadCPA_of_cpaSecurePpt`, `polyReadCount_ev`)
are `[propext, Quot.sound]`;
`probB6_negligible_of_readGap_discharged` and
`probB6_negligible_of_readGap_slack` are
`[propext, Classical.choice, Quot.sound]`.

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
  §§13–55.
- `lean-toolchain` — pins Lean 4.10.0.

Sources: the dissertation and the CCS 2017 paper are at
https://lucaswaye.com/ (not included in this repo).
