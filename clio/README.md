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
- `Typing.cta_le_cca_typed`: the same bound with the program
  condition given by a decidable type checker. Programs may compute
  on secrets inside `toLabeled` blocks.
- Hypotheses: weight-one generation, encryption and signing;
  decryption correctness; honest and adversary principals disjoint,
  adversary principals hold their keys; well-typed programs; a bound
  on how many categories a label names; and equal lengths: the
  scheme's ciphertext length depends only on the plaintext length
  (`EncLenReg`), and the two runs store payloads of equal length
  (`ChoiceLen`, or `PayLenReg` for the typed form).
  `Sim.Example.hyps_satisfiable_len` instantiates them all with a
  non-constant length function.

**Theorem 5.4 (leveraged forgery).** A high-integrity first phase,
then a low-integrity second phase that sees the first phase's trace.

- `Forgery.lfP_le_euf`: the probability that the second phase yields
  a valid entry whose label has an integrity clause ⊆ {p} and whose
  signed payload was never signed under that clause in the first
  phase is ≤ the sum of the EUF-CMA advantages of two explicit
  forgers, one for the category {p} and one for the empty category,
  with no scheme assumptions. Hypotheses: p is not an adversary
  principal; the second-phase program contains no run-time `comp`
  node. `Forgery.leveraged_forgery` is the asymptotic form.

## Relation to the dissertation

| Here | Dissertation |
|---|---|
| CCA game (`CCA.ccaExperiment`) | Definition 10 (printed with CPA), p. 79 |
| CTA game (`Store.ctaExp`) | Definition 11, p. 80 |
| Theorem 5.3 | Theorem 12 (CTA Security), p. 81 |
| Theorem 5.4 | Theorem 13 (Leveraged Forgery), p. 84 |
| `Store.lean` | App. C.1.7–C.1.8 |

The theorem numbers 5.3 and 5.4 are those of the CCS 2017 paper.

- **Store semantics.** `Store.lean` follows App. C.1.7: one key pair
  per category, labels stored in cleartext next to the ciphertext,
  signatures over (value, key, version), and fetch checking the
  stored label against the requested one.
- **Arbitrary adversary writes.** The interaction grammar lets the
  adversary write arbitrary bits to the store, so the honest program
  may decrypt adversary-chosen ciphertexts. The security assumption
  is IND-CCA2. The dissertation prints Definition 10 and Theorem 12
  with CPA security; that is a small mistake in the dissertation, and
  IND-CCA2 is the intended assumption.
- **Separate keys for signing and encryption.** IND-CCA2 says nothing
  about signatures made with the same key pair, so the store scheme
  is a pair of an encryption scheme and a signature scheme
  (`Sim.pairCS`).
- **Freshness in Theorem 5.4.** The dissertation counts any labeled
  bitstring absent from the first phase as fresh. That admits a
  counterexample without forgery (`Forgery.Ex.literal_win`):
  re-encrypting an existing p-integrity entry under another
  confidentiality label gives a new valid bitstring. Freshness is
  therefore stated over the signed payload.
- **Category keys.** In C.1.7 a category's private key is encrypted
  to each member's principal key and the entry is signed. Here the
  category keystore lives in the configuration, the adversary is
  handed the keys of categories it belongs to, and category-key
  entries written by the adversary are ignored.
- **Keystores.** Theorem 5.3 requires every adversary principal to
  hold its private key; the dissertation also allows principals
  known only by public key.
- **Strategies and fuel.** The adversary's strategy maps each history
  to a distribution of interactions, rather than acting on whole
  distributions, and each high excursion is cut off after `fuel`
  steps.
- **Lengths.** Definition 11 has no length condition; the proof of
  Theorem 12 assumes that values of the same type serialize to the
  same length. `PayLenReg` states that assumption on the codec. It
  holds only for length functions that ignore the size of strings and
  pairs, because low equivalence compares values only up to a coarse
  type (`Example.not_payLenReg`); `ChoiceLen` has no such limit.
- **Typing.** The program hypothesis is a decidable type checker
  (`Typing`). Inside a `toLabeled` block, code may nest blocks,
  create labeled values, fetch, and use higher-order functions whose
  function-typed parameters are used at most once. It may not store,
  lower the clearance or use `fix`.

## Layout

| File | Content |
|---|---|
| `ClioBase.lean` | Frac, Dist, negligible, Cryptosystem, labels, keystores, LIO terms and steps |
| `CCA` | IND-CCA2 game and the multi-key left-right hybrid with a decryption oracle |
| `Store` | corrected store model (C.1.7), kernel strategies, CTA experiment |
| `NI` | lock-step noninterference |
| `Prog`, `Sim`, `SimProof`, `SimStep`, `Headline` | simulator and the Theorem 5.3 reduction |
| `Typing` | type checker implying the program condition |
| `EUF`, `Forgery`, `ForgeryThm`, `ForgeryEx` | EUF-CMA game and Theorem 5.4 |
| `Example` | satisfiability witnesses |

## Checking it

Install Lean 4.10.0 (`lean-toolchain` pins it). Core Lean only: no
Mathlib, no Lake. Then:

```sh
./build.sh
```

It builds every file in dependency order and finishes with
`Theorems.lean`. `ClioBase.lean` takes about a minute and
`Store.lean` needs about 9 GB of memory; the rest take seconds.

## Two small examples

### Why Theorem 5.3 needs IND-CCA2

[`CpaVsCca.lean`](CpaVsCca.lean) runs this program in the store model:

```
λ s. store k s;                 -- s : ⟨bool : {p}⟩, the secret
     x ← fetch k2 ⟨"" : lf⟩;     -- lf: confidentiality p, trivial integrity
     store k3 x                  -- copy the record to k3
```

It passes the type checker and never unlabels anything; it copies a
`p`-confidential record from one key to another. The scheme is IND-CPA
but not IND-CCA2: decrypting a special `probe` ciphertext returns the
private key, and encrypting a payload that holds the encryption key's
own private key outputs it in the clear.

1. The adversary writes `probe` at `k2` with label `lf`. The label is
   stored in the clear, and `lf` has no integrity categories, so no
   signature is needed.
2. The fetch decrypts the probe with `p`'s category key and gets `p`'s
   private key, packaged as a valid record for `k2`.
3. `store k3 x` re-encrypts it under `p`'s key, which puts the key in
   the clear at `k3`.
4. The adversary reads the key and decrypts the secret at `k`.

The CTA advantage is 1 (`attack_wins`). If decryption of the probe
returns junk instead, and nothing else changes, the advantage is 0
(`attack_fails`). The same probe sent to the decryption oracle of the
IND-CCA2 game wins that game with probability 1 (`leaky_not_cca`), so
the attack is exactly the gap between CPA and CCA2. The CPA game has
no decryption oracle and cannot see this.

### Why freshness in Theorem 5.4 is over the signed payload

The dissertation's leveraged-forgery statement calls any labeled
bitstring absent from the first phase a forgery. In
[`ForgeryEx.lean`](ForgeryEx.lean):

```
phase 1 (authority p):  store k ⟨true : l1⟩   -- l1: readable by a, integrity p
phase 2 (adversary):    decrypt that entry with a's key and put the
                        inner bundle back at k with l2 = ⟨public, integrity p⟩
```

The store now holds a valid `p`-integrity entry that phase 1 never
wrote, so the literal statement counts a forgery with probability 1
(`literal_win`). But nothing was forged: the signature covers
`(v, vk, n)` and not the label, so the adversary reused `p`'s signature
on the same payload under a different confidentiality label. Phase 2
signs nothing (`literal_no_signing`), and with freshness defined over
the signed payload the adversary's advantage is 0
(`literal_no_forgery`). Against a signature scheme that accepts
everything, the corrected experiment can still be won
(`forger_wins`), so the corrected statement is not vacuous.
