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

- **Theorem 5.3 (CTA Security).** An adversary choosing a
  term and two low-equivalent values, and writing arbitrary bits
  to the store, cannot tell from the trace which value ran.
  Proved as: CTA advantage ≤ K·q × the IND-CCA2 advantage of an
  explicit adversary built from it.
- **Theorem 5.4 (Leveraged Forgery).** A low-integrity second
  phase that sees a high-integrity first phase's trace produces
  a fresh high-integrity value only with negligible probability.
  The literal statement turns out false (a relabelling
  counterexample); the corrected one is proved as: forgery
  probability ≤ the EUF-CMA advantage of an explicit forger.

Both rest only on standard scheme properties, typing (checked by
a decidable type checker), and freshness of the honest
principals; every hypothesis set is shown satisfiable.

Read in this order:

1. [`clio/README.md`](clio/README.md): what is proved and the
   model findings.
2. [`clio/Theorems.lean`](clio/Theorems.lean): the headline
   statements with exact Lean names.
3. [`clio/DESIGN.md`](clio/DESIGN.md): layers, decisions, and
   findings in detail.
4. [`CHALLENGE.md`](CHALLENGE.md): what remains open.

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

For Clio, from `clio/` run `./build.sh` (about 5 minutes; peak
memory about 9 GB while building `Store.lean`).

The dissertation and papers are at https://lucaswaye.com/.

## License

MIT — see [`LICENSE`](LICENSE).
