# Rebuilding Theorem 5.3 in reduction form

Goal: a compact, assumption-free statement of Clio's CTA security of
the form

    ctaAdv(A, n) ≤ q(n) · cpaAdv(B_A, n)

where `B_A` is an explicit CPA adversary built from the CTA adversary
`A`. The asymptotic corollary is then "if CPA advantage is negligible
for these `B_A`, CTA advantage is negligible". No cost model is needed.
Efficiency of `B_A` is read off its definition, as in EasyCrypt or
CryptHOL concrete-security proofs.

## Layers

1. **`LR.lean` (done).** A left-right program makes `q` queries, each
   offering two plaintexts; the oracle encrypts one of them under a
   single public key. `adv_le_sum`: LR advantage ≤ Σᵢ cpaAdv(redBq i).
   `adv_le_mul_redStar`: LR advantage ≤ q · cpaAdv(redStar), where
   `redStar` is one adversary that picks the hybrid index at random.
   `adv_negligible` is the asymptotic form. Because `redStar` is a
   single adversary, no per-index uniformity assumption is needed
   (CHALLENGE items 3 and 5 disappear).
2. **`MLR.lean` (done): multi-key LR.** Clio encrypts under one key per protected
   category. Extend LR to `k` keys, either by a key hybrid or by
   running a separate LR game per key.
3. **Clio as an LR program (todo).** Run the two executions (input `v0`
   and input `v1`) in lockstep as one LR program. Every encryption of a
   secret-labelled payload becomes an LR query (payload from run 0,
   payload from run 1). Everything else must coincide across the two
   runs. That coincidence is Clio's noninterference (Lemma 8).

## Model fixes needed (the current `lioModel` is unsound)

Checked against the dissertation, Appendix C.1.7 (store semantics):
category keys are created per category (`create_ck` generates a fresh
key pair and encrypts its private key to each member); the store maps
`vk ↦ ⟨b : l⟩` with the label in the clear; `deserialize` returns the
stored label; FetchValid requires `l ⊑ ld`. Sign/Verify use the
integrity categories, Enc/Dec the confidentiality categories, and the
signature covers only `(v, vk, n)`, not the label.

- **Label-bound payloads.** `Leak.lean` proves `lioModel` leaks with
  advantage 1 for a correct scheme. The rebuild serializes
  `(value, label, key, version)` and `fetch` rejects an entry whose
  stored label differs from the requested one. (Alternatively, give
  each category its own key; binding the label is simpler.)
- **Per-history strategy.** The strategy maps one sampled history to a
  distribution of appended interactions (a kernel), not a whole
  distribution to a distribution. A distribution-level strategy can
  read the exact history distribution and distinguish worlds outright.
- **Proper weights.** Scheme operations have total weight 1, so padding
  queries are free.
- **Sign then encrypt.** Signatures live inside the encrypted payload,
  so they cannot leak (CHALLENGE item 8 does not arise).

## Statement choices that change the theorem (to decide)

- **What the adversary may write to the store.** Decided (Lucas,
  2026-12-18): arbitrary bits, as a random store client, with an
  IND-CCA2 scheme (the paper assumes a CCA-secure cryptosystem). The
  reduction answers the program's decryptions of non-challenge
  ciphertexts with the decryption oracle, so no fetch restriction is
  needed. (Earlier alternative, kept for reference: IND-CPA plus
  EUF-CMA. Clio signs per integrity
  category and then encrypts, so a mauled or forged ciphertext under a
  label with *protected integrity* fails verification except with
  negligible probability. The reduction can then answer "reject"
  without decrypting. Because the cleartext label can be rewritten by
  the adversary and the signature does not cover it, the protection
  comes from FetchValid's `l ⊑ ld`: the restriction is on fetches —
  every fetch whose `ld` has protected confidentiality must also demand
  protected integrity. Without that restriction the program decrypts
  adversary-chosen ciphertexts, and only an IND-CCA2-style assumption
  would let the reduction simulate it (possible later extension).
- **Termination of high excursions.** Clio is termination-insensitive.
  A high excursion whose running time depends on a secret changes how
  many low steps happen, which the adversary sees. The paper assumes
  terminating programs. The rebuild will state this as a restriction
  on the program: every high excursion returns to low within the fuel
  bound.
- **Lengths.** LR queries need equal-length plaintexts, so the
  codec must encode values of the same type to the same length (the
  paper's assumption).

## Layer 3 spec: the rebuilt store model (`Store.lean`)

Reuse from `CTAGame` (now `ClioBase`): `Val`, `Term`, `Label`, `LIOCfg`, `findRedex`,
`plug`, `pureStep`, `labelLeDec`, `impDec`, `Codec`, `Cryptosystem`,
`Dist`. New:

- **Categories.** A category is a clause (`List Principal`), compared
  up to set equality (`catEq`). A category is *protected* for adversary
  principals `adv` iff no member is in `adv`.
- **Category keystore.** `CK := List (Clause × (PubKey × PrivKey))`.
  Initially empty. The first use of a category samples `cs.gen n` and
  emits `putCK cl pk` to the trace (paper: `create_ck`). The adversary
  learns `pk` and, for non-protected categories, the private key too
  (it is encrypted to a member it controls). Model the latter by giving
  the guess and strategy `sk` for non-protected categories.
- **Interactions.** `skip | putCK cl pk | putBits b l vk` with the label
  `l` in the clear.
- **serialize** (`l`, payload `(v, vk, n)`): sign the payload under each
  integrity category key, bundle, then layered-encrypt under each
  confidentiality category key (C.1.7).
- **deserialize** (stored `⟨b : l⟩`, expected type `τ`): decrypt with
  `l`'s confidentiality keys, unbundle, verify with `l`'s integrity
  keys, decode, check the type, and return `⟨v : l⟩` with the *stored*
  label.
- **fetch** `vk` with default `⟨vd : ld⟩`: requires
  `A(ℓstore) ⊑ A(ld)`. If the entry deserializes to `⟨(v, vk', n) : l⟩`
  with `vk' = vk`, `n ≥ version(vk)` and `l ⊑ ld`, return `⟨v : ld⟩`,
  otherwise return `⟨vd : ld⟩` (FetchValid / FetchInvalid / FetchReplay).
- **store**: as now (`lcur ⊑ ℓstore`, `lcur ⊑ l`), with a version
  increment.
- **Strategy** is a kernel `List Interaction → Dist (List Interaction)`
  (appended). The paper's class is the constant kernel adding only low,
  deserializable interactions.
- **Regression check.** The `Leak.lean` attack must have advantage 0
  in this model.

## Layer 4a status (`NI.lean`, done)

Deterministic lock-step noninterference for the LIO fragment, with the
store abstracted as a fetch oracle. Remaining hypotheses: `RetTyped`
(high `toLabeled` blocks return values of the same type in both runs;
the paper gets it from typing), oracle agreement (discharged by the
store relation in Layer 4b), return within fuel (the paper's
termination assumption), `spineOK` (preserved; holds for comp-free
programs). Model findings to fix in Layer 4b: stored payloads and keys
must be flat (no nested labeled values), as Clio's ground-value typing
requires; otherwise a nested secret is encrypted only for the outer
label.

## Layer 2′ status (CCA.lean)
Multi-key left-right hybrid with a decryption oracle, proved: `cadv_le_mul_cStar` bounds the
multi-key LR-CCA advantage by `K * q` times the IND-CCA2 advantage of one explicit adversary
`cStar` (random key slot, random hybrid index; own-key decryptions answered with generated
secret keys, challenge key via the CCA oracle; ciphertexts returned by LR queries are refused
per key). Hypotheses: encryption has weight 1, `Inhabited Msg`, `DecidableEq Cipher`.
`q` counts LR and decryption queries together.

## Layer 4b and headline status (Prog, Sim, SimProof, SimStep, Headline, Example)
Proved: `Sim.cta_le_cca` gives
`ctaAdv (pairCS ce sg) … ≤ (j·B+1)·(j·qLow fuel B+1) · ccaAdvantage ce (cStar …)`, where `cStar`
is an explicit CCA adversary built from the CTA adversary. `Sim.cta_negligible` is the
asymptotic form. `OracleEq` is proved for the simulator (`sim_oracleEq`), no longer assumed.

Remaining hypotheses:
- weight-one `gen`/`enc`/`sign`, and decryption correctness on supports;
- `hdisj` (honest principals are not adversary principals) and `hpriv` (every adversary
  principal holds its private key);
- `ChoiceOK` on the adversary's choices: valid low-equivalent inputs, `Good` (typed returns,
  return to low within fuel, flat store/fetch keys and payloads, at most B categories per
  label), and a strategy-written label has at most B confidentiality clauses.
`Example.hyps_satisfiable` instantiates every hypothesis, so they are jointly satisfiable.

Findings:
- One key pair cannot serve both signing and decryption: IND-CCA2 says nothing about
  `sign`, and a scheme with `sign sk _ = sk` leaks the key. The store scheme is therefore a
  pair `pairCS ce sg` of an encryption scheme and a signature scheme.
- `Good` is semantic. A syntactic type system implying it (the paper's typing) is the
  natural next layer.

Build order: see `build.sh` (each file `LEAN_PATH=. lean -o X.olean X.lean`):
LR, MLR, Store, NI, CCA, Prog, Sim, SimProof, SimStep, Headline, Example. Leak is standalone.
Store needs about 9 GB and 70 s; the rest take seconds.

## Typing layer (Typing.lean), part 1
`Typing.cta_le_cca_typed` replaces the semantic `Good` hypothesis with a decidable checker
`WT`. The fragment is secret-oblivious: secret labeled values can be stored, passed and
relabeled-by-storage but not `unlabel`led above ℓ, so the current label stays low.
`Demo.prog_WT` checks the store/fetch/unlabel/relabel/store program by `decide`;
`Demo.leaky_not_WT` rejects the leaky variant. Open: secret-dependent `toLabeled` blocks
(high excursions), which need a termination measure and a typed-result argument.

## Typing layer, part 2 (TypingHigh.lean)
`TypingHigh.cta_le_cca_typedHigh` allows secret-dependent `toLabeled l body` blocks: inside,
`unlabel` is allowed at labels ⊑ l, with first-order code (if, bind, ret of atoms, labelOf,
join/meet) and no store/fetch/label/lowerClearance/nested blocks/fix. Each block label has a
fixed ground result type, which gives `RetTyped`; a size measure `blk t ≤ fuel` gives the
return to low. `Demo.progH` (negate a secret bit in a block, then store it) passes by
`decide`, and `Demo.progH_runs` checks it really goes high and returns. Build order adds
Typing, TypingHigh after Example.

## Theorem 5.4, leveraged forgery (EUF, Forgery, ForgeryThm, ForgeryEx)
- The literal statement is false in the model (`ForgeryEx.literal_win`): phase 2 decrypts a
  phase-1 p-integrity entry with the adversary's own category key and re-puts it under a
  different confidentiality label, giving a "new" valid labeled bitstring with no forgery.
  Freshness must be about the signed payload, not the labeled bitstring.
- Corrected: `Forgery.lf_le_euf` gives `lfAdv ≤ eufAdv sg n (lfB …)` exactly, with an explicit
  EUF-CMA adversary `lfB` (own EUF game in EUF.lean; the old CTAGame's lets the adversary report its
  own queries). Win: a valid entry whose label has an integrity clause equal to the target
  category and whose payload was not signed under it in phase 1. Hypotheses: the target
  category's members are not adversary principals, and phase-2 terms contain no run-time
  `comp` node. `leveraged_forgery` is the asymptotic form against a parameter class `C`.
  `Ex.hyps_satisfiable` and `Ex.leveraged_forgery_satisfiable` instantiate everything.
- Open: the empty integrity clause (needs a union bound over two target categories).
