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
category and signed per integrity category, serialized with its
key and a version number to prevent replay, and
decrypted/verified on fetch.

**Start with [`HeadlineTheorems.lean`](HeadlineTheorems.lean)** —
the two headline theorems hoisted into one short file, with the
original statements, the corrected forms that are proved, and the
7 outstanding counted hypotheses spelled out with exact Lean
names. The full section-by-section record is in
[`SECTIONS.md`](SECTIONS.md).

## Status

- `CTAGame.lean`: 1,035,130 lines, merged through §1304 in
  delivery order (dependency-safe reorder; section numbers are
  this project's work order, not dissertation sections). Merge
  queue begins §§1460, 1309, 1317, … (see `SECTIONS.md`).
- Outstanding counted hypotheses: **7** (headline theorems only).
- No `sorry` anywhere. Lean 4.10.0, core Lean only — no Mathlib,
  no Lake, no module split.

## The two headline theorems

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
form. The original statements are retained as definitions
(`ctaSecurityTheorem`, `leveragedForgeryTheorem`); as formalised
in the original game sketch the model was too thin to support
them — a finding about the sketch, not about the paper. What is
proved:

- Theorem 5.3 in corrected conditional polynomial-time form:
  `cta_secure_of_pptM_corrected` (§102; bundle
  `CTAPptHypothesesM2`, §103) over the concrete model
  `lioModel cs codec`, assuming the ppt hypothesis bundle, the
  layer-hybrid bridge `LayerHybridBridgeM`, and generation total
  weight one. Restated as `headline53_corrected` /
  `headline53_bundleM2` in `HeadlineTheorems.lean`.
- Theorem 5.4 in conditional forms taking counted item 7,
  `LFMixed1135`, as a hypothesis: with freshness
  `P0.lookup p = none` (`lfHeadline1420`), or with freshness
  deleted at the price of a negligible-slack simulation route
  (`consumer1458`). Restated as `headline54_mixed_fresh` /
  `headline54_mixed_slackRoute`. Per Lucas's decision of
  2026-12-15 the LF headline is being restated to carry
  correctness plus nonempty signing support in place of
  freshness (count 9 → 8); at this snapshot that restatement is
  delivered but not yet merged.

The blocker was never "no probability" — it is "no computational
cryptography framework": no PPT adversary model, no
game/negligibility library in core Lean. That framework (sound
`Frac`, `Dist`, negligibility, a budget-plus-efficiency ppt
model) was built in `CTAGame.lean` itself.

## The 7 outstanding counted hypotheses

Named conditions the frontier assembly still carries, not yet
supplied by the primitive guards (CPA/EUF security, correctness,
codec length, disciplines, arising genuineness). Exact
statements are in `HeadlineTheorems.lean` (`CountedSeven`).

1. Boundary-gap negligibility carry — first boundary gap
   (when there are at least two hybrids) plus last-gap residual,
   jointly negligible. Carried as one hypothesis per Lucas's
   decision of 2026-12-15, replacing former items 1+4
   (read-gap-last and ratio/missing-mass); union/relocation, not
   a clean discharge. Formal name `BoundaryCarry1485`, consumer
   `consumer1485`: delivered §1485, merge pending, so the
   headline file spells it out with merged definitions.
2. Read-wrapper version missing mass —
   `ReadVersionMissingMass1063`
3. Read-run alignment — `ReadRunsArisingBound1052`
4. Unified absolute size discipline (trace length + clause
   count polynomial; carried in the headline) —
   `AbsoluteTraceAndClauseSize1024`
5. Version missing mass — `VersionMissingMass1061`
6. Uniformity/ppt assembly —
   `SkeletonDeterministicBoundArising1056` /
   `UniformityArising1057`
7. LF mixed form — `LFMixed1135`

Item 1 is the probB6/read-gap boundary content. Only headline-theorem
hypotheses are counted; the paper's lemmas were proof
scaffolding. The count history and per-section pricing are in
`SECTIONS.md`.

## Checking it

Install Lean 4.10.0 (e.g. via [elan](https://lean-lang.org/);
`lean-toolchain` pins it). Core Lean only: no Mathlib, no Lake.

```sh
lean Clio.lean   # deterministic core; exits 0
```

`CTAGame.lean` is over a million lines: a single-file
`lean CTAGame.lean` run needs more than 6 GB of memory. On a
6 GB machine it is verified by split compilation instead: the
first ~40,000 lines are compiled to an `.olean`, then the rest
is elaborated against it in chained parts, with `#print axioms`
probes at the end of each part (no `sorryAx`; the main theorems
depend only on `propext`, `Classical.choice`, `Quot.sound`).
`HeadlineTheorems.lean` imports `CTAGame`, so checking it needs
a `CTAGame.olean` from such a split build (or a machine with
enough memory for the single-file build) on the search path.

## Layout

- `HeadlineTheorems.lean` — the two headline theorems, hoisted:
  original statements, corrected proved forms, counted 7.
- `CTAGame.lean` — the games, the LIO semantics as a step
  function, the ppt framework, and the reduction, in numbered
  work-order sections.
- `Clio.lean` — the deterministic core: label lattice, keystores,
  floor invariant (Lemma B.9, corrected reading), deterministic
  core of Theorem 5.4/B.11, abstract crypto round trip.
- `SECTIONS.md` — the full section table and history, moved
  verbatim from this README on 2026-12-15. Future merge
  coordinators: append section rows and update the header
  there, and update only the status lines above.
- `lean-toolchain` — pins Lean 4.10.0.

Not formalised: §6 implementation and case study (not theorems).
The dissertation PDF's text is garbled (custom font encoding),
so definitions and theorems were verified against the CCS 2017 /
arXiv paper; the Lean proofs are reconstructions of the paper's
argument, not a transcription. Sources are at
https://lucaswaye.com/ (not included in this repo).
