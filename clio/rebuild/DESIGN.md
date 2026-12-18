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
2. **Multi-key LR (todo).** Clio encrypts under one key per protected
   category. Extend LR to `k` keys, either by a key hybrid or by
   running a separate LR game per key.
3. **Clio as an LR program (todo).** Run the two executions (input `v0`
   and input `v1`) in lockstep as one LR program. Every encryption of a
   secret-labelled payload becomes an LR query (payload from run 0,
   payload from run 1). Everything else must coincide across the two
   runs. That coincidence is Clio's noninterference (Lemma 8).

## Model fixes needed (the current `lioModel` is unsound)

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

- **What the adversary may write to the store.** If it may write
  arbitrary ciphertexts, the honest program decrypts them, and a CPA
  reduction cannot simulate that decryption (it would need a decryption
  oracle). Options:
  (a) IND-CPA plus a *provenance* adversary. Each store write is either
  an honest serialization of a value the adversary chooses, a copy of
  an existing entry, or a deletion. This matches the paper's "valid
  interactions".
  (b) IND-CCA2 and an unrestricted adversary. This is a stronger
  assumption but an unrestricted adversary class.
- **Termination of high excursions.** Clio is termination-insensitive.
  A high excursion whose running time depends on a secret changes how
  many low steps happen, which the adversary sees. The paper assumes
  terminating programs. The rebuild will state this as a restriction
  on the program: every high excursion returns to low within the fuel
  bound.
- **Lengths.** LR queries need equal-length plaintexts, so the
  codec must encode values of the same type to the same length (the
  paper's assumption).
