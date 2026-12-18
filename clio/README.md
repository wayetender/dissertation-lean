# Clio in Lean 4

A formalisation in Lean 4 of the Clio chapter of Lucas Waye's PhD
dissertation, *Composable Enhancements for Gradual Assurances*
(Harvard, June 2017), based on:

> Waye, Buiras, Arden, Russo & Chong, "Cryptographically Secure
> Information Flow Control on Key-Value Stores", Proc. ACM CCS
> 2017, pp. 1893–1907. DOI 10.1145/3133956.3134036,
> arXiv:1708.08895.

Clio extends LIO with a key-value store. Programs run with a current
label and a clearance; `store` puts a labeled value in an untrusted
store and `fetch` reads one back. Labels map to keys: data is
encrypted per confidentiality category and signed per integrity
category, serialized with its key and a version number, and
decrypted and verified on fetch. The theorems ask whether the
cryptography enforces the labels against an adversary who controls
the store.

**Start with [`Theorems.lean`](Theorems.lean).** It lists the
headline statements, the examples showing their hypotheses hold, and
their axioms. [`DESIGN.md`](DESIGN.md) records the layers, the model
decisions and every finding.

## What is proved

Both theorems are proved in *reduction form*: the adversary's
advantage is bounded by the advantage of an explicit adversary,
built from it, against a standard security game. No sorry, no axiom
declarations; the theorems use only `propext`, `Classical.choice`
and `Quot.sound`.

**Theorem 5.3 (CTA security).** The adversary picks a program, two
low-equivalent inputs and a store strategy that may write arbitrary
bits; it must guess which input ran.

- `Sim.cta_le_cca`: CTA advantage ≤ K·q × the IND-CCA2 advantage of
  an explicit adversary, where K bounds the protected categories and
  q the encryption and decryption queries (both polynomial in the
  run length). `Sim.cta_negligible` is the asymptotic form.
- `TypingHigh.cta_le_cca_typedHigh`: the same bound with the
  program condition given by a decidable type checker. Programs may
  compute on secrets inside `toLabeled` blocks.
- Hypotheses: weight-one generation, encryption and signing;
  decryption correctness; honest and adversary principals disjoint,
  adversary principals hold their keys; well-typed programs; a bound
  on how many categories a label names. `Sim.Example.hyps_satisfiable`
  instantiates them all.

**Theorem 5.4 (leveraged forgery).** A high-integrity first phase,
then a low-integrity second phase that sees the first phase's trace.

- The literal statement is false in the model
  (`Forgery.Ex.literal_win`): re-encrypting an existing p-integrity
  entry under another confidentiality label yields a "new" valid
  labeled bitstring without any forgery. Freshness is therefore
  stated over the signed payload.
- `Forgery.lf_le_euf`: forgery probability ≤ the EUF-CMA advantage
  of an explicit forger, exactly, with no scheme assumptions.
  Hypotheses: p is not an adversary principal; the second-phase
  program contains no run-time `comp` node.
  `Forgery.leveraged_forgery` is the asymptotic form.

**Model findings** (details in `DESIGN.md`):

- The earlier `lioModel` leaked secrets with advantage 1
  (`Leak.lean`): its category keys and stored labels did not follow
  the dissertation's C.1.7 semantics. `Store.lean` follows it.
- The earlier CPA hypothesis quantified over all cost models and was
  unsatisfiable for every correct scheme. The rebuild uses explicit
  reductions instead.
- The dissertation's proof assumed a fixed adversary strategy, but its
  interaction grammar lets the adversary write arbitrary bits. With
  arbitrary bits, IND-CCA2 is the right assumption; the dissertation
  already assumed a CCA-secure scheme.
- One key pair cannot serve both signing and decryption under these
  notions, so the store scheme is a pair of an encryption scheme and
  a signature scheme (`Sim.pairCS`).

The deterministic core is proved outright in
[`Clio.lean`](Clio.lean): the label lattice, keystores, the floor
invariant, the deterministic core of Theorem 5.4, and the crypto
round trip.

## Layout

| File | Content |
|---|---|
| `ClioBase.lean` | Frac, Dist, negligible, Cryptosystem, labels, keystores, LIO terms and steps |
| `LR`, `MLR`, `CCA` | left-right hybrids: CPA single-key, CPA multi-key, multi-key with decryption oracle |
| `Store` | corrected store model (C.1.7), kernel strategies, CTA experiment |
| `NI` | lock-step noninterference |
| `Prog`, `Sim`, `SimProof`, `SimStep`, `Headline` | simulator and the Theorem 5.3 reduction |
| `Typing`, `TypingHigh` | type checker implying the program condition |
| `EUF`, `Forgery`, `ForgeryThm`, `ForgeryEx` | EUF-CMA game and Theorem 5.4 |
| `Example`, `Leak` | satisfiability witnesses; the old model's leak |
| `Clio.lean` | deterministic core (standalone) |

## Checking it

Install Lean 4.10.0 (`lean-toolchain` pins it). Core Lean only: no
Mathlib, no Lake. Then:

```sh
./build.sh
```

It builds every file in dependency order and finishes with
`Theorems.lean`. `ClioBase.lean` takes about a minute and
`Store.lean` needs about 9 GB of memory; the rest take seconds.
