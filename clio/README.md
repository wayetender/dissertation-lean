# Clio in Lean 4

A formalisation in Lean 4 of the Clio chapter of Lucas Waye's PhD
dissertation, *Composable Enhancements for Gradual Assurances*
(Harvard, June 2017), based on:

> Waye, Buiras, Arden, Russo & Chong, "Cryptographically Secure
> Information Flow Control on Key-Value Stores", Proc. ACM CCS
> 2017, pp. 1893–1907. DOI 10.1145/3133956.3134036,
> arXiv:1708.08895. https://lucaswaye.com/papers/clio-ccs17.pdf

Clio is an information-flow control system extending LIO with a
key-value store. Programs run with a current label and a
clearance; `store` puts a labeled value in an untrusted store and
`fetch` reads one back. Security labels map to cryptographic
keys: data is encrypted per confidentiality category and signed
per integrity category, serialized with its key and a version
number to prevent replay, and decrypted/verified on fetch. The
question the theorems answer: does the cryptography actually
enforce the labels, against a polynomial-time adversary who
controls the store?

**Start with [`HeadlineTheorems.lean`](HeadlineTheorems.lean).**
It is the short entry point: the two headline theorems, the
corrected forms that are proved, and every assumption they rest
on, with exact Lean names. Everything else is behind it.

## What is proved

**Theorem 5.3 (CTA Security).** If the cryptosystem Π is
CPA-secure, then Clio using Π is CTA-secure: an adversary that
chooses a term and two low-equivalent values cannot guess from
the observable trace which value ran, except with negligible
advantage.

**Theorem 5.4 (Leveraged Forgery).** If Π is EUF-CMA-secure,
then after a high-integrity first phase, a low-integrity second
phase that sees the first phase's trace produces a fresh
high-integrity value only with negligible probability.

Neither theorem is proved here in its original unrestricted
form, and this README does not claim otherwise. The original
statements are retained as definitions (`ctaSecurityTheorem`,
`leveragedForgeryTheorem`); as formalised in the original game
sketch, the model was too thin to support them — a finding
about the sketch, not about the paper. What is proved:

- **Theorem 5.3, corrected conditional polynomial-time form**
  (`headline53_corrected`, bundle form `headline53_bundleM2`):
  over the concrete model `lioModel cs codec`, assuming the ppt
  hypothesis bundle, the layer-hybrid bridge
  `LayerHybridBridgeM`, and generation total weight one.
- **Theorem 5.4, conditional forms** (`headline54_mixed_fresh`,
  `headline54_mixed_slackRoute`): taking the former LF mixed
  form `LFMixed1135` as a hypothesis, with freshness
  `P0.lookup p = none`, or with freshness deleted at the price
  of a negligible-slack simulation route. The scheme weight
  discipline below supplies the mixed item, so it is retired
  rather than outstanding.

**Vacuity of the corrected Theorem 5.3.** The bundle
`CTAPptHypothesesM` includes `CPA_secure_pptM`, which quantifies over
every cost model, including the trivial one under which every
adversary is ppt. With `CryptoCorrect` and `CodecLength` (also in the
bundle), it is contradictory for every scheme whose generation and
encryption have total weight one (`headline53_hyps_unsat` in
`HeadlineTheorems.lean`, from `not_cpa1005`). The paper-level
`CPA_secure` is likewise false for every such scheme
(`cpa_secure_unsat`). So `headline53_corrected` applies only to
schemes whose encryption loses weight. A meaningful Theorem 5.3 needs
a computational CPA assumption first; discharging carries inside the
current model cannot supply one.

The deterministic core is proved outright in
[`Clio.lean`](Clio.lean): the label lattice, keystores, the
floor invariant (Lemma B.9, corrected reading), the
deterministic core of Theorem 5.4, and the abstract crypto
round trip.

The hard part was never probability — it was that core Lean has
**no computational-cryptography framework**: no PPT adversary
model, no game/negligibility library. That framework (exact
rational weights `Frac`, distributions `Dist`, negligibility, a
budget-plus-efficiency ppt model) is built in `CTAGame.lean`
itself. Lean 4.10.0, core Lean only — no Mathlib, no Lake, no
module split, no `sorry` anywhere.

## Assumptions: 0 outstanding, all carried

Across both headlines there are **0 outstanding counted
hypotheses**. That number needs its honest reading: every
former counted item was retired **by carry, not by discharge**
— stated as a natural, execution-level assumption in the
headline, with the form consumers spend derived from it. A
carry is relocation, not a proof from the primitive guards;
discharge attempts continue. Only headline-theorem hypotheses
are counted; the paper's lemmas were proof scaffolding.

The carries, each with why it is mild (exact statements in
`HeadlineTheorems.lean`; `CountedZero2310` packages most of
them):

- **Scheme weight** (`SchemeTot1491`): encryption, signing and
  key generation are proper subdistributions, total weight
  ≤ 1. Real schemes have weight exactly 1; the counterexamples
  needed weight 2 per label clause compounding to `2^k`, which
  no randomized algorithm does.
- **Read-run alignment** (`ReadRunsArisingBound1052`): the read
  runs that actually arise in the two compared executions line
  up, so corresponding hybrid steps talk about corresponding
  reads. A modeling assumption about read structure, not proved
  from CPA; exact support alignment, stronger than the
  appendix's negligible-failure simulation (see below).
- **Version discipline, uniformly** (`NaturalRead2213`,
  `NaturalSampled2213`): version-mismatched reads and sampled
  puts contribute only negligible advantage, uniformly over the
  arising index — not merely at each index separately, which is
  all CPA/simulation reasoning delivers (the uniform bound is
  genuinely assumed; inhabitation is so far exhibited only at a
  degenerate empty-encryption scheme).
- **Size** (`SizeNatural1735`): arising trace length and
  readable clause count are polynomially bounded — what
  polynomial-time execution means, stated directly because no
  cost model here charges trace length, label size and value
  types together.
- **Uniformity** (`UniformityNatural1735`): at genuinely
  arising instances, one guard supplies both the read-skeleton
  bound and the uniformity data; vacuous elsewhere.
- **Clock** (`CarriedClock2271`): an arising program family's
  high excursions return within a polynomial clock. The
  dissertation's model already includes polynomial-time
  termination; no cost model here charges excursion steps, so
  the carry makes that implicit assumption explicit. Exhibited
  on the first-order fragment.
- **Valid append** (`CarriedValidAppend2285`): the strategy
  appends valid interactions sampled independently of the
  history — the paper adversary's interaction discipline stated
  at the kernel; one history-independent appendage distribution
  serves both runs. Inhabited by the identity strategy.
- **Signatures** (`CarriedSign2285`): signatures of
  low-equivalent payloads at a label come from one common
  distribution — signatures do not leak the secret part of a
  payload. Weaker than message-independence, free without
  integrity categories, and not a CPA corollary.
- **Skeleton** (`CarriedSkeleton2293`): at boundary-related
  pairs, low-step successors have equal distributions of the
  adversary-visible readable history (secret puts erased) — the
  readable clause of the appendix invariant, distributional as
  in the paper, demanding nothing supportwise.
- **Presentation** (`CarriedPresentation2310`): the arising
  runs admit a coupling-level presentation — one common
  appendage coin bound once per sample, histories coupled to
  the coin-appended template with negligible failure, and
  guesser, contexts and plaintext schedules depending on the
  sample only through the category public keys, at uniform
  slot count with pointwise equal plaintext lengths. This is
  the carry that retired the boundary item (first/last hybrid
  gap negligibility, `BoundaryCarry1485`, now derived from CPA
  plus the presentation): the adversary-visible presentation
  smuggles no secret-key or secret-choice dependence into
  guesser or schedule. Restricting the adversary instead would
  exclude paper-shaped polynomial-time adversaries and narrow
  the headline inside the dissertation's model.

One model repair is also adopted, at the strategy slot only
(`StrategySlot2237`): per-sampled-history kernel form, a
faithful ppt kernel charging output support per sampled
history, and input-charged coverage. The identity strategy is
admitted; a strategy that deviates based on secret structure
stays excluded by the kernel form. The CPA, EUF and guesser
slots are unchanged.

## Divergence from the dissertation appendix

The dissertation's proof rests on a simulation invariant
(Appendix C.2.2, Lemma 8, "Preservation of Low Equivalence"):
configuration low equivalence, equal version maps, and valid
interaction distributions, preserved step by step when the same
polynomial-time strategy is applied to both runs — with
negligible-probability failure allowed, and the adversary's
term and values well typed.

This development diverged from that foundation: it built the
game and hybrid accounting first, while the headline adversary
still chooses largely untyped data and the strategy is an
arbitrary transformer on whole interaction distributions
rather than a polynomial-time adversary constrained by
indistinguishability. That model permits strategies that
inspect histories and branch on secret-dependent structure —
exactly what the appendix invariant rules out — so several
consequences of the simulation appear above as named
assumptions instead of derived facts. The ongoing work is to
wire the appendix invariant into the headline model (typed
choices, ppt strategy discipline, probabilistic alignment) and
discharge carries where the invariant supplies them.

## Checking it

Install Lean 4.10.0 (e.g. via [elan](https://lean-lang.org/);
`lean-toolchain` pins it). Core Lean only: no Mathlib, no Lake.

```sh
lean Clio.lean   # deterministic core; exits 0
```

`CTAGame.lean` is about 54,000 lines and builds as a single file
in about 4 minutes (peak memory about 8 GB):

```sh
lean -o CTAGame.olean CTAGame.lean
LEAN_PATH=. lean HeadlineTheorems.lean   # axioms: propext, Classical.choice, Quot.sound
```

It was pruned from the 1.9-million-line history file (commit
65a6bcc) to the declarations that `HeadlineTheorems.lean`
references, directly or transitively; superseded sections, refuted
forms and `#print axioms` probes were dropped. `SECTIONS.md`
still describes every section, including the dropped ones.

## Layout

- [`HeadlineTheorems.lean`](HeadlineTheorems.lean) — start
  here: the two headline theorems, original statements,
  corrected proved forms, and every carried assumption with
  exact Lean names.
- [`CTAGame.lean`](CTAGame.lean) — the games, the LIO
  semantics as a step function, the ppt framework, and the
  reduction, in numbered work-order sections (§N is this
  project's work order, not a dissertation section).
- [`Clio.lean`](Clio.lean) — the deterministic core.
- [`SECTIONS.md`](SECTIONS.md) — the full section-by-section
  record and history, for anyone who wants the chronology.
- [`../CHALLENGE.md`](../CHALLENGE.md) — the open challenges:
  discharging each carried assumption, and how/why this
  diverges from the paper.
- `lean-toolchain` — pins Lean 4.10.0.

Acknowledgment: Claude Fable 5.2 and GPT-6.2 Astra were
consulted as external models on the hardest discharge
problems; their contributions are credited in the relevant
section headers, and nothing counts until it compiles here.

Not formalised: the implementation and case study (not
theorems). The dissertation PDF's text layer is garbled
(custom font encoding), so definitions and theorems were
verified against the CCS 2017 / arXiv paper; the Lean proofs
are reconstructions of the paper's argument, not a
transcription.
