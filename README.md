# Composable Enhancements for Gradual Assurances

A Lean 4 formalisation of Lucas Waye's Harvard PhD dissertation,
*Composable Enhancements for Gradual Assurances*. Each chapter
is a self-contained Lean project in its own directory, in core
Lean only — no Mathlib, no Lake, no `sorry`.

## Start here: Clio

The main development is [`clio/`](clio/): cryptographically
secure information-flow control on key-value stores. Programs
run with a current label and a clearance; `store` puts a labeled
value in an untrusted store and `fetch` reads one back. Labels
map to cryptographic keys — data is encrypted per
confidentiality category and signed per integrity category — and
the theorems ask whether the cryptography actually enforces the
labels against a polynomial-time adversary who controls the
store:

- **Theorem 5.3 (CTA Security).** If the cryptosystem is
  CPA-secure, an adversary choosing a term and two
  low-equivalent values cannot guess from the observable trace
  which value ran, except with negligible advantage.
- **Theorem 5.4 (Leveraged Forgery).** If the cryptosystem is
  EUF-CMA-secure, a low-integrity second phase that sees a
  high-integrity first phase's trace produces a fresh
  high-integrity value only with negligible probability.

Neither theorem is proved in its original unrestricted form.
What is proved is corrected conditional forms, resting on
natural, execution-level assumptions stated in the headline:
**0 outstanding counted hypotheses, by carry, not by
discharge** — each former counted item is now an explicit
assumption with the form consumers spend derived from it. A
carry is relocation, not a proof from the primitive guards.

Read in this order:

1. [`clio/README.md`](clio/README.md) — what is proved, every
   carried assumption and why it is mild, and how this diverges
   from the dissertation appendix.
2. [`clio/HeadlineTheorems.lean`](clio/HeadlineTheorems.lean) —
   the short entry point: both headline theorems, the corrected
   proved forms, and every assumption, with exact Lean names.
3. [`CHALLENGE.md`](CHALLENGE.md) — the open challenges:
   discharging each carried assumption, and how and why the
   formalisation diverges from the paper.

Behind those, [`clio/CTAGame.lean`](clio/CTAGame.lean) holds the
games, the LIO semantics, the polynomial-time framework, and the
reduction; [`clio/Clio.lean`](clio/Clio.lean) is the
deterministic core, proved outright.

## The other chapters

- [`whip/`](whip/) — Whip, higher-order contracts for modern
  services: Correct Blame and lift/lower preservation.
- [`restricted-privileges/`](restricted-privileges/) —
  restricted privileges for DC-labels: the label lattice and
  the robust declassification/endorsement checks.

Each directory's own README says what is formalised there and
how to check it.

## Checking it

Install Lean 4.10.0 (e.g. via [elan](https://lean-lang.org/);
each `lean-toolchain` pins it), then from a chapter directory:

```sh
lean Whip.lean                 # in whip/
lean RestrictedPrivileges.lean # in restricted-privileges/
lean Clio.lean                 # in clio/, deterministic core
```

`clio/CTAGame.lean` is about 54,000 lines (pruned from 1.9 million
to the declarations the headline theorems depend on; the full
history is in git). It builds as a single file in about 4 minutes (peak memory about
8 GB):

```sh
cd clio
lean -o CTAGame.olean CTAGame.lean
LEAN_PATH=. lean HeadlineTheorems.lean
```

The dissertation and papers are at https://lucaswaye.com/.

## License

MIT — see [`LICENSE`](LICENSE).
