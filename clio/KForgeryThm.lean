import KForgeryCat

/-! # Theorem 5.4 (Leveraged Forgery) over the store with category keys
    in the store: the bound

`lfK_le_euf_cca`: for a principal `p ∉ P0` and an adversary whose
phase-2 terms contain no `comp` node, the probability that the final
history holds a valid entry with an integrity clause `cl ⊆ {p}` whose
payload was not signed under `cl`'s category key in phase 1, while at
most `K` category keys are created, is at most

* the EUF-CMA advantages, against `sg`, of the `K` explicit forgers
  `catF i` against the signing halves of the first `K` generated
  category keys (the adversary can destroy category-key entries and
  force re-keying, so the key that signs the forgery is one of several;
  the reduction for the `i`-th key embeds its challenge there);
* plus the EUF-CMA advantage of the explicit forger `lfF` against `p`'s
  *principal* signing key (a forged category-key entry);
* plus `2·(K+1)` times the IND-CCA2 advantage, against `ce`, of the
  explicit adversary built from `lfWrapAdv` (the category private keys,
  signing half included, are wrapped to `p`'s encryption key).

There is no term for the empty category: an entry with an empty
integrity clause never deserializes (`empty_clause_invalid`).

`lfP_le_euf_cca`: the same bound for `lfAdvP` plus the probability that
more than `K` category keys are created; `lfP_le_of_keys`: without that
term if at most `K` keys are ever created. -/

namespace KForgery
open KStore OP GP EUF CCA Forgery

variable {Msg Sig PKe SKe PKs SKs : Type}

section Thm
variable [DecidableEq Msg] [Inhabited SKe] [Inhabited SKs] [Inhabited Msg]
  (ce : Cryptosystem Msg Msg Sig PKe SKe) (sg : Cryptosystem Msg Msg Sig PKs SKs)
  (kc : KCodec Msg (PKe × PKs) (SKe × SKs)) (codec : Codec Msg Sig) (n : Nat)
  (P0 : Keystore (PKe × PKs) (SKe × SKs)) (m0 : Msg)
  (A : LFAdversary Msg Sig (PKe × PKs) (SKe × SKs)) (p : Principal) (j j' fuel : Nat)

/-- The bound of Theorem 5.4 over `KStore`, for at most `K` category keys. -/
def lfBound (K : Nat) : Frac :=
  Frac.add
    (Frac.add
      (Frac.sum ((List.range K).map fun i =>
        eufAdv sg n (catF ce sg kc codec n P0 m0 A p j j' fuel i K)))
      (eufAdv sg n (lfF ce sg kc codec n P0 m0 A p j j' fuel)))
    (Frac.mul ⟨2 * (K + 1), 1, Nat.one_pos⟩
      (ccaAdvantage ce (cStar ce 2
        (fun pks => toC (lfWrapAdv ce sg kc codec n P0 m0 A p j j' fuel K) pks 0 (K + 1))
        (Nat.succ_pos _) (Nat.succ_pos _) n) n))

/-- **Theorem 5.4 over the store with category keys in the store,
    reduction form.**  See the file header.  Hypotheses: `p ∉ P0`; the
    adversary holds the private keys of its principals (`hpriv`); the
    phase-2 terms are `comp`-free (`hA2`); strategies and continuations
    are sub-probabilities (`hA`); and, as in `KStore.cta_le_fake`, key
    generation and encryption of `ce` have weight one, decryption is
    correct on generated keys, the algorithms are sub-probabilities and
    encoded category private keys have the length of `m0`. -/
theorem lfK_le_euf_cca (K : Nat)
    (hG : Dist.totalWeight (ce.gen n) ≈ Frac.one)
    (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hcorr : ∀ pk sk, (pk, sk) ∈ ((pairCS ce sg).gen n).map Prod.fst → ∀ m c,
      c ∈ ((pairCS ce sg).enc pk m).map Prod.fst → (pairCS ce sg).dec sk c = m)
    (hlen : ∀ sk, ce.len (kc.encSK sk) = ce.len m0)
    (hp : p ∉ domPrins P0) (hpriv : ∀ e ∈ P0, e.2.2.isSome = true)
    (hcs : CSSub (pairCS ce sg)) (hA : A.Sub P0) (hA2 : LFAdversary.CompFree P0 A) :
    lfAdvK (pairCS ce sg) kc codec n P0 A p j j' fuel K ≤
      lfBound ce sg kc codec n P0 m0 A p j j' fuel K := by
  have h1 := lf_le_ideal (pairCS ce sg) kc codec n P0 A p j j' fuel m0 K
    (honestOK_gen _ n P0 [p] hcorr (fun q hq => by rw [List.mem_singleton.mp hq]; exact hp)
      ⟨fun h => (by cases h), trivial⟩ hpriv) hcs hA hp
  have h2 := (Frac.absDiff_le_iff.mp
    (lfWrap_le_cca ce sg kc codec n (P0 := P0) m0 A p j j' fuel hG hE hlen K)).1
  have h3 := winI_le_catF ce sg kc codec n P0 m0 A p j j' fuel K hp hA2
  have h4 := forged_le_lfF ce sg kc codec n m0 A p j j' fuel hp
  refine Frac.le_trans h1 (Frac.le_trans (Frac.add_le_add
    (Frac.le_trans h2 (Frac.add_le_add h3 (Frac.le_refl _))) h4) ?_)
  unfold lfBound
  rw [Frac.add_assoc, Frac.add_assoc, Frac.add_comm (Frac.mul _ _)]
  exact Frac.le_refl _

/-- A win, or more than `K` category keys. -/
theorem lfAdvP_le_K (K : Nat) :
    lfAdvP (pairCS ce sg) kc codec n P0 A p j j' fuel ≤
      Frac.add (lfAdvK (pairCS ce sg) kc codec n P0 A p j j' fuel K)
        (Dist.prob (lfRun (pairCS ce sg) kc codec n P0 A p j j' fuel)
          fun r => decide (K < r.2.2.length)) :=
  Frac.le_trans (prob_mono (g := fun r => (lfWin (pairCS ce sg) kc codec P0 p r &&
      decide (r.2.2.length ≤ K)) || decide (K < r.2.2.length)) fun r _ hw => by
    by_cases h : r.2.2.length ≤ K
    · simp [hw, h]
    · simp [Nat.lt_of_not_le h]) (prob_or_le _ _ _)

/-- **Theorem 5.4 over `KStore`, for the full winning probability**:
    the bound for at most `K` category keys, plus the probability that
    the experiment creates more than `K` category keys. -/
theorem lfP_le_euf_cca (K : Nat)
    (hG : Dist.totalWeight (ce.gen n) ≈ Frac.one)
    (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hcorr : ∀ pk sk, (pk, sk) ∈ ((pairCS ce sg).gen n).map Prod.fst → ∀ m c,
      c ∈ ((pairCS ce sg).enc pk m).map Prod.fst → (pairCS ce sg).dec sk c = m)
    (hlen : ∀ sk, ce.len (kc.encSK sk) = ce.len m0)
    (hp : p ∉ domPrins P0) (hpriv : ∀ e ∈ P0, e.2.2.isSome = true)
    (hcs : CSSub (pairCS ce sg)) (hA : A.Sub P0) (hA2 : LFAdversary.CompFree P0 A) :
    lfAdvP (pairCS ce sg) kc codec n P0 A p j j' fuel ≤
      Frac.add (lfBound ce sg kc codec n P0 m0 A p j j' fuel K)
        (Dist.prob (lfRun (pairCS ce sg) kc codec n P0 A p j j' fuel)
          fun r => decide (K < r.2.2.length)) :=
  Frac.le_trans (lfAdvP_le_K ce sg kc codec n P0 A p j j' fuel K)
    (Frac.add_le_add
      (lfK_le_euf_cca ce sg kc codec n P0 m0 A p j j' fuel K hG hE hcorr hlen hp hpriv hcs hA hA2)
      (Frac.le_refl _))

/-- If the experiment never creates more than `K` category keys, the
    bound holds for the full winning probability. -/
theorem lfP_le_of_keys (K : Nat)
    (hG : Dist.totalWeight (ce.gen n) ≈ Frac.one)
    (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hcorr : ∀ pk sk, (pk, sk) ∈ ((pairCS ce sg).gen n).map Prod.fst → ∀ m c,
      c ∈ ((pairCS ce sg).enc pk m).map Prod.fst → (pairCS ce sg).dec sk c = m)
    (hlen : ∀ sk, ce.len (kc.encSK sk) = ce.len m0)
    (hp : p ∉ domPrins P0) (hpriv : ∀ e ∈ P0, e.2.2.isSome = true)
    (hcs : CSSub (pairCS ce sg)) (hA : A.Sub P0) (hA2 : LFAdversary.CompFree P0 A)
    (hK : ∀ r, r ∈ (lfRun (pairCS ce sg) kc codec n P0 A p j j' fuel).map Prod.fst →
      r.2.2.length ≤ K) :
    lfAdvP (pairCS ce sg) kc codec n P0 A p j j' fuel ≤
      lfBound ce sg kc codec n P0 m0 A p j j' fuel K :=
  Frac.le_trans (prob_mono (g := fun r => lfWin (pairCS ce sg) kc codec P0 p r &&
      decide (r.2.2.length ≤ K)) fun r hr hw => by simp [hw, hK r hr])
    (lfK_le_euf_cca ce sg kc codec n P0 m0 A p j j' fuel K hG hE hcorr hlen hp hpriv hcs hA hA2)

end Thm

end KForgery

#print axioms KForgery.lfK_le_euf_cca
#print axioms KForgery.lfP_le_euf_cca
#print axioms KForgery.lfP_le_of_keys
