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
their axioms.

## What is proved

Both theorems are proved in *reduction form*: the adversary's
advantage is bounded by the advantages of explicit adversaries, built
from it, against standard security games. The store scheme is a pair
of an encryption scheme (IND-CCA2, `CCA.lean`) and a signature scheme
(EUF-CMA, `EUF.lean`). No sorry, no axiom declarations; the theorems
use only `propext`, `Classical.choice` and `Quot.sound`.

**Theorem 5.3 (CTA security).** The adversary picks a program, two
low-equivalent inputs and a store strategy that may write arbitrary
bits, category-key entries included; it must guess which input ran.

- `Store.cta_le_cca`: the CTA advantage is at most the sum of three
  kinds of terms (`Store.ctaBound`):
  - K·q × the IND-CCA2 advantage of an explicit simulator, for the
    stored data, where K bounds the protected categories and q the
    oracle queries;
  - the EUF-CMA advantages of explicit forgers against the honest
    principals' signing keys, for category-key entries written by the
    adversary;
  - a polynomial factor × the IND-CCA2 advantages of explicit
    adversaries against the honest principals' encryption keys, for
    the wrapped category keys.

  `Store.cta_negligible` is the asymptotic form.
- `Store.cta_le_cca_typed`: the same bound with the program condition
  given by a decidable type checker (`Typing.lean`). Programs may
  compute on secrets inside `toLabeled` blocks.
- Hypotheses: key generation and encryption of total weight one,
  signing of weight one, and sub-probability strategies; decryption
  correctness; honest principals fresh and distinct; every adversary
  principal holds its private key; well-typed programs; a bound on
  how many categories a label names; and equal lengths: ciphertext
  length depends only on plaintext length (`EncLenReg`), encoded
  category keys have a fixed length, and the two runs store payloads
  of equal length (`ChoiceLen`, or `PayLenReg` in the typed form).
  `Store.Example.typed_satisfiable` instantiates them all.

**Theorem 5.4 (leveraged forgery).** A high-integrity first phase,
then a low-integrity second phase that sees the first phase's trace.

- `Forgery.lfK_le_euf_cca`: the probability that the second phase
  yields a valid entry whose label has an integrity clause ⊆ {p} and
  whose signed payload was never signed under that clause in the
  first phase, while at most K category keys are created, is at most
  - the sum of the EUF-CMA advantages of K explicit forgers against
    the category signing keys, plus
  - the EUF-CMA advantage of an explicit forger against p's own
    signing key, for a forged category-key entry, plus
  - 2(K+1) × the IND-CCA2 advantage of an explicit adversary against
    p's encryption key, to which the category key is wrapped.

  `Forgery.lfP_le_euf` removes the restriction on K: if the
  adversary's programs store labels of at most B categories
  (`Forgery.StoreB`), every run creates at most (j + j')·B category
  keys. `Forgery.lfP_le_euf_star` replaces the K forgers by one that
  picks the key index at random, and `Forgery.lf_negligible` is the
  asymptotic form.
- An entry with an empty integrity clause never opens
  (`Forgery.empty_clause_invalid`), so that case needs no term.
- Hypotheses: p is not an adversary principal; the second-phase
  program contains no run-time `comp` node; and the scheme
  hypotheses above. `Forgery.Ex.star_satisfiable` instantiates them.

**Security of the schemes as a hypothesis.** `CostThm.lean` restates
both theorems from a security assumption relative to a class of
adversary families (`CCASecureFor`, `EUFSecureFor`): for any classes
that contain the explicit reduction families, the Clio advantage is
negligible, for polynomially many steps, principals and category
keys (`ctaBound_negligible_for`, `lfBound_negligible_for`). The class
itself is a parameter. Adversaries here are mathematical objects, not
programs, so the only resource that can be counted is oracle queries,
and security against all query-bounded adversaries is statistical: it
fails for every correct scheme with two messages of equal length
(`Cost.len_inj_of_ccaSecure`, `Cost.not_eufSecureQ`). Running time of
the reductions is read off their definitions and is not formalised.

## Relation to the dissertation

| Here | Dissertation |
|---|---|
| CCA game (`CCA.ccaExperiment`) | Definition 10 (printed with CPA), p. 79 |
| CTA game (`Store.ctaExp`) | Definition 11, p. 80 |
| Theorem 5.3 | Theorem 12 (CTA Security), p. 81 |
| Theorem 5.4 | Theorem 13 (Leveraged Forgery), p. 84 |
| `Store.lean` | App. C.1.7–C.1.8 |

The theorem numbers 5.3 and 5.4 are those of the CCS 2017 paper.

- **Store semantics.** `Store.lean` follows App. C.1.7. Labels are
  stored in cleartext next to the ciphertext, signatures cover
  (value, key, version), and fetch checks the stored label against
  the requested one. A category key is an entry of the untrusted
  store: its private key is wrapped to each member's principal key
  and the entry is signed by a member.
- **Two changes to `fetch_ck` / `create_ck`.** The runtime unwraps
  with the first member key in keystore order, adversary principals
  first, and the entry's signature also covers the category name.
  Both are needed, and `KeyRegAttack.lean` checks each by evaluation.
  If the runtime prefers an honest member's wrap, a malicious member
  `a` of `{p ∨ a}` registers the key of the protected category `{p}`
  as the key of `{p ∨ a}` and learns the secret
  (`unwrap_attack_wins`). If the signature covers only the key and
  the wraps, an entry of `{p ∨ q}` is replayed as the entry of `{p}`
  and the leveraged-forgery experiment is won (`replay_attack_wins`).
  Against the runtime of `Store.lean` both attacks fail.
- **Arbitrary adversary writes.** The interaction grammar lets the
  adversary write arbitrary bits to the store, so the honest program
  may decrypt adversary-chosen ciphertexts. The security assumption
  is IND-CCA2. The dissertation prints Definition 10 and Theorem 12
  with CPA security; that is a small mistake in the dissertation, and
  IND-CCA2 is the intended assumption. See the first example below.
- **Separate keys for signing and encryption.** IND-CCA2 says nothing
  about signatures made with the same key pair, so each key is a
  pair of an encryption key and a signing key (`Store.pairCS`).
- **Freshness in Theorem 5.4.** The dissertation counts any labeled
  bitstring absent from the first phase as fresh. That admits a
  counterexample without forgery (`Forgery.Ex.literal_win`), so
  freshness is stated over the signed payload. See the second
  example below.
- **Adversary keystore.** The adversary's power is the label
  authority(P0): the principals whose private keys it holds. The
  theorems require every principal of P0 to carry its private key.
- **Strategies and fuel.** The adversary's strategy maps each history
  to a distribution of interactions, rather than acting on whole
  distributions, and each high excursion is cut off after `fuel`
  steps.
- **Lengths.** Definition 11 has no length condition; the proof of
  Theorem 12 assumes that values of the same type serialize to the
  same length. `PayLenReg` states that assumption on the codec, and
  `ChoiceLen` is the weaker condition that the two runs store
  payloads of equal length.
- **Typing.** The program hypothesis is a decidable type checker
  (`Typing`). Inside a `toLabeled` block, code may nest blocks,
  create labeled values, fetch, and use higher-order functions whose
  function-typed parameters are used at most once. It may not store,
  lower the clearance or use `fix`. Fetch defaults are of base type.

## Layout

| File | Content |
|---|---|
| `ClioBase` | Frac, Dist, negligible, Cryptosystem, labels, keystores, LIO terms and steps |
| `NI`, `Good` | lock-step noninterference; the semantic program condition |
| `CCA`, `EUF` | the IND-CCA2 and EUF-CMA games; multi-key left-right hybrid |
| `Prog`, `GP` | oracle programs and interaction trees over a key module |
| `Store`, `Sym`, `StoreTests` | the store model, a symbolic scheme, kernel-checked regressions |
| `Ideal`, `Hop`, `Games`, `Forge`, `Wrap` | ideal key module; forged-entry and wrapped-key reductions |
| `SimLayers`, `Sim`, `SimProof`, `SimStep`, `Headline` | simulator and the Theorem 5.3 headline |
| `Typing` | type checker implying the program condition |
| `Forgery`, `ForgeryP`, `ForgeryWrap`, `ForgeryInv`, `ForgeryCat`, `ForgeryThm`, `ForgeryKeys`, `ForgeryAsym` | Theorem 5.4 |
| `Cost`, `CostThm` | security against a class of adversary families, and its limits |
| `Example`, `ForgeryEx`, `CpaVsCca`, `KeyRegAttack` | satisfiability witnesses and small attacks |
| `Theorems` | entry point |

[`DESIGN.md`](DESIGN.md) describes the proof structure.

## Checking it

Install Lean 4.10.0 (`lean-toolchain` pins it). Core Lean only: no
Mathlib, no Lake. Then:

```sh
./build.sh
```

It builds every file in dependency order and finishes with
`Theorems.lean`, in about 8 minutes. `StoreTests.lean` needs about
6 GB of memory.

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
2. The fetch decrypts the probe with the private key of the category
   `{p}` and gets that key back, packaged as a valid record for `k2`.
3. `store k3 x` re-encrypts it under the category's public key, which
   puts the private key in the clear at `k3`.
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
on the same payload under a different confidentiality label. With
freshness defined over the signed payload the adversary's advantage
is 0 (`literal_no_forgery`). Against a signature scheme that accepts
everything, the corrected experiment can still be won
(`forger_wins`), so the corrected statement is not vacuous.
