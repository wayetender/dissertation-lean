import ForgeryKeys
import ForgeryEx

/-! # Theorem 5.4: one forger for the category keys, and the asymptotic form

`lfBound K` sums the EUF-CMA advantages of the `K` forgers `catF i K`.
The number of category keys grows with the security parameter, so the
sum is over a growing family of adversaries.

* `catStar K`: the single forger that picks `i < K` uniformly and runs
  `catF i K`.  Its advantage is the average of theirs
  (`eufAdv_uniform`), so the sum is `K` times the advantage of
  `catStar` (`sum_catF_le`).
* `lfBoundU K`: the bound with `K · eufAdv (catStar K)` for the sum;
  `lfP_le_euf_star`: **Theorem 5.4** against the three explicit
  adversaries `catStar`, `lfF` and `lfWrapAdv`, for
  `K = (j + j') · B + 1`.
* `lf_negligible`: the asymptotic form.  For polynomially many low
  steps and categories per stored label, if those three adversaries
  have negligible advantage, the forgery probability is negligible.
* `Ex.star_satisfiable`: the hypotheses of `lfP_le_euf_star` hold
  together for the adversary of `ForgeryEx.lean`. -/

namespace Forgery
open Store OP GP EUF CCA

variable {Msg Sig PKe SKe PKs SKs : Type}

/-- The EUF-CMA advantage of a uniform mixture of forgers is the
    average of their advantages. -/
theorem eufAdv_uniform [DecidableEq Msg] {Cipher : Type} (sg : Cryptosystem Msg Cipher Sig PKs SKs)
    (n : Nat) (F : Nat → SP PKs Msg Sig (Option (Msg × Sig))) (K : Nat) (hK : 0 < K) :
    eufAdv sg n (.samp (uniformIdx K hK) F) ≈
      Frac.sum ((List.range K).map fun i => Frac.mul ⟨1, K, hK⟩ (eufAdv sg n (F i))) := by
  unfold eufAdv eufExp
  simp only [srun, Dist.bind_assoc]
  refine Frac.equiv_trans (prob_bind_comm2216 (sg.gen n) (uniformIdx K hK) _) ?_
  refine Frac.equiv_trans (Dist.prob_bind _ _ _) ?_
  unfold uniformIdx
  rw [List.map_map]
  exact Frac.equiv_refl _

/-- The advantages of `K` forgers sum to `K` times the advantage of
    their uniform mixture. -/
theorem sum_eufAdv_le [DecidableEq Msg] {Cipher : Type} (sg : Cryptosystem Msg Cipher Sig PKs SKs)
    (n : Nat) (F : Nat → SP PKs Msg Sig (Option (Msg × Sig))) (K : Nat) (hK : 0 < K) :
    Frac.sum ((List.range K).map fun i => eufAdv sg n (F i)) ≤
      Frac.mul ⟨K, 1, Nat.one_pos⟩ (eufAdv sg n (.samp (uniformIdx K hK) F)) := by
  have hQ : ∀ x, Frac.mul ⟨K, 1, Nat.one_pos⟩ (Frac.mul ⟨1, K, hK⟩ x) ≈ x := fun x => by
    show K * (1 * x.num) * x.den = x.num * (1 * (K * x.den))
    simp only [Nat.one_mul]; ac_rfl
  exact Frac.le_of_equiv (Frac.equiv_symm (Frac.equiv_trans
    (Frac.mul_congr (Frac.equiv_refl _) (Frac.equiv_trans (eufAdv_uniform sg n F K hK)
      (Frac.equiv_symm (Frac.mul_sum _ _ _)))) (hQ _)))

section Star
variable [DecidableEq Msg] [Inhabited SKe] [Inhabited SKs] [Inhabited Msg]
  (ce : Cryptosystem Msg Msg Sig PKe SKe) (sg : Cryptosystem Msg Msg Sig PKs SKs)
  (kc : KCodec Msg (PKe × PKs) (SKe × SKs)) (codec : Codec Msg Sig) (n : Nat)
  (P0 : Keystore (PKe × PKs) (SKe × SKs)) (m0 : Msg)
  (A : LFAdversary Msg Sig (PKe × PKs) (SKe × SKs)) (p : Principal) (j j' fuel : Nat)

/-- **The forger against the category signing keys**: pick `i < K`
    uniformly and run `catF i K`, which embeds its challenge as the
    signing half of the `i`-th generated category key. -/
def catStar (K : Nat) (hK : 0 < K) : SP PKs Msg Sig (Option (Msg × Sig)) :=
  .samp (uniformIdx K hK) fun i => catF ce sg kc codec n P0 m0 A p j j' fuel i K

/-- The sum over the forgers `catF i K` is at most `K` times the
    advantage of `catStar K`. -/
theorem sum_catF_le (K : Nat) (hK : 0 < K) :
    Frac.sum ((List.range K).map fun i =>
        eufAdv sg n (catF ce sg kc codec n P0 m0 A p j j' fuel i K)) ≤
      Frac.mul ⟨K, 1, Nat.one_pos⟩
        (eufAdv sg n (catStar ce sg kc codec n P0 m0 A p j j' fuel K hK)) :=
  sum_eufAdv_le sg n _ K hK

/-- The bound of Theorem 5.4 against three adversaries: `K` times the
    EUF-CMA advantage of `catStar K`, the EUF-CMA advantage of `lfF`,
    and `2(K+1)` times the IND-CCA2 advantage of the wrap adversary. -/
def lfBoundU (K : Nat) (hK : 0 < K) : Frac :=
  Frac.add
    (Frac.add
      (Frac.mul ⟨K, 1, Nat.one_pos⟩
        (eufAdv sg n (catStar ce sg kc codec n P0 m0 A p j j' fuel K hK)))
      (eufAdv sg n (lfF ce sg kc codec n P0 m0 A p j j' fuel)))
    (Frac.mul ⟨2 * (K + 1), 1, Nat.one_pos⟩
      (ccaAdvantage ce (cStar ce 2
        (fun pks => toC (lfWrapAdv ce sg kc codec n P0 m0 A p j j' fuel K) pks 0 (K + 1))
        (Nat.succ_pos _) (Nat.succ_pos _) n) n))

theorem lfBound_le_U (K : Nat) (hK : 0 < K) :
    lfBound ce sg kc codec n P0 m0 A p j j' fuel K ≤
      lfBoundU ce sg kc codec n P0 m0 A p j j' fuel K hK :=
  Frac.add_le_add (Frac.add_le_add (sum_catF_le ce sg kc codec n P0 m0 A p j j' fuel K hK)
    (Frac.le_refl _)) (Frac.le_refl _)

/-- **Theorem 5.4 (Leveraged Forgery), against three explicit
    adversaries.**  If the adversary's terms store labels of at most
    `B` categories, the forgery probability is at most `lfBoundU` for
    `K = (j + j') · B + 1`.  Hypotheses as in `lfP_le_euf`. -/
theorem lfP_le_euf_star (B : Nat)
    (hG : Dist.totalWeight (ce.gen n) ≈ Frac.one)
    (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hcorr : ∀ pk sk, (pk, sk) ∈ ((pairCS ce sg).gen n).map Prod.fst → ∀ m c,
      c ∈ ((pairCS ce sg).enc pk m).map Prod.fst → (pairCS ce sg).dec sk c = m)
    (hlen : ∀ sk, ce.len (kc.encSK sk) = ce.len m0)
    (hp : p ∉ domPrins P0) (hpriv : ∀ e ∈ P0, e.2.2.isSome = true)
    (hcs : CSSub (pairCS ce sg)) (hA : A.Sub P0) (hA2 : LFAdversary.CompFree P0 A)
    (hB : A.StoreB (pairCS ce sg) n P0 p B) :
    lfAdvP (pairCS ce sg) kc codec n P0 A p j j' fuel ≤
      lfBoundU ce sg kc codec n P0 m0 A p j j' fuel ((j + j') * B + 1) (Nat.succ_pos _) :=
  Frac.le_trans
    (lfP_le_of_keys ce sg kc codec n P0 m0 A p j j' fuel _ hG hE hcorr hlen hp hpriv hcs hA hA2
      fun r hr => Nat.le_succ_of_le (lfRun_keys (pairCS ce sg) kc codec n P0 A p j j' fuel hB r hr))
    (lfBound_le_U ce sg kc codec n P0 m0 A p j j' fuel _ _)

end Star

section Asym
variable [DecidableEq Msg] [Inhabited SKe] [Inhabited SKs] [Inhabited Msg]
  (ce : Cryptosystem Msg Msg Sig PKe SKe) (sg : Cryptosystem Msg Msg Sig PKs SKs)
  (kc : KCodec Msg (PKe × PKs) (SKe × SKs)) (codec : Codec Msg Sig)

/-- **Theorem 5.4 (Leveraged Forgery), asymptotic form.**  For
    polynomially bounded numbers of low steps and label sizes
    (`K n = (j n + j' n) · B n + 1` category keys): if the forger
    `catStar` against a category signing key and the forger `lfF`
    against `p`'s signing key have negligible EUF-CMA advantage against
    `sg`, and the wrap adversary has negligible IND-CCA2 advantage
    against `ce`, then the forgery probability is negligible. -/
theorem lf_negligible (P0 : Keystore (PKe × PKs) (SKe × SKs))
    (A : Nat → LFAdversary Msg Sig (PKe × PKs) (SKe × SKs)) (p : Principal)
    (j j' fuel B : Nat → Nat) (m0 : Msg) (dK dw : Nat)
    (hKpoly : ∀ n, (j n + j' n) * B n + 1 ≤ (n + 1) ^ dK)
    (hwpoly : ∀ n, 2 * ((j n + j' n) * B n + 1 + 1) ≤ (n + 1) ^ dw)
    (hG : ∀ n, Dist.totalWeight (ce.gen n) ≈ Frac.one)
    (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hcorr : ∀ n pk sk, (pk, sk) ∈ ((pairCS ce sg).gen n).map Prod.fst → ∀ m c,
      c ∈ ((pairCS ce sg).enc pk m).map Prod.fst → (pairCS ce sg).dec sk c = m)
    (hlen : ∀ sk, ce.len (kc.encSK sk) = ce.len m0)
    (hp : p ∉ domPrins P0) (hpriv : ∀ e ∈ P0, e.2.2.isSome = true)
    (hcs : CSSub (pairCS ce sg)) (hA : ∀ n, (A n).Sub P0)
    (hA2 : ∀ n, LFAdversary.CompFree P0 (A n))
    (hB : ∀ n, (A n).StoreB (pairCS ce sg) n P0 p (B n))
    (hnegC : Negligible fun n => eufAdv sg n
      (catStar ce sg kc codec n P0 m0 (A n) p (j n) (j' n) (fuel n)
        ((j n + j' n) * B n + 1) (Nat.succ_pos _)))
    (hnegP : Negligible fun n => eufAdv sg n
      (lfF ce sg kc codec n P0 m0 (A n) p (j n) (j' n) (fuel n)))
    (hnegW : Negligible fun n => ccaAdvantage ce (cStar ce 2
      (fun pks => toC (lfWrapAdv ce sg kc codec n P0 m0 (A n) p (j n) (j' n) (fuel n)
        ((j n + j' n) * B n + 1)) pks 0 ((j n + j' n) * B n + 1 + 1))
      (Nat.succ_pos _) (Nat.succ_pos _) n) n) :
    Negligible fun n => lfAdvP (pairCS ce sg) kc codec n P0 (A n) p (j n) (j' n) (fuel n) :=
  negligible_mono (fun n => Frac.le_trans
    (lfP_le_euf_star ce sg kc codec n P0 m0 (A n) p (j n) (j' n) (fuel n) (B n) (hG n) hE
      (hcorr n) hlen hp hpriv hcs (hA n) (hA2 n) (hB n))
    (Frac.add_le_add (Frac.add_le_add (Frac.mul_nat_le (hKpoly n) _) (Frac.le_refl _))
      (Frac.mul_nat_le (hwpoly n) _)))
    (negligible_add (negligible_add (negligible_mul_poly dK hnegC) hnegP)
      (negligible_mul_poly dw hnegW))

end Asym

/-! ## The hypotheses are satisfiable -/

namespace Ex
open Store.Regress (SM symCS symCodec)
open Store.Example (pairKC P0)

/-- The adversary of `ForgeryEx.lean` stores one label, of two
    categories. -/
theorem attacker_storeB (n : Nat) :
    LFAdversary.StoreB (pairCS symCS symCS) n P0 "p" attacker 2 := by
  intro P' _ a ha
  rw [mem_pure ha]
  refine ⟨storeB_lit _ kk (.bool true) l1 _ (Or.inl rfl), fun h a' ha' => ?_⟩
  rw [mem_pure ha']
  exact storeB_lit _ kk (.bool true) l1 _ (Or.inr rfl)

/-- **All hypotheses of `lfP_le_euf_star` (and `lfP_le_euf`) hold
    together**, for the symbolic scheme and the adversary `attacker`. -/
theorem star_satisfiable (j j' fuel n : Nat) :
    lfAdvP (pairCS symCS symCS) pairKC symCodec n P0 attacker "p" j j' fuel ≤
      lfBoundU symCS symCS pairKC symCodec n P0 .junk attacker "p" j j' fuel
        ((j + j') * 2 + 1) (Nat.succ_pos _) :=
  lfP_le_euf_star symCS symCS pairKC symCodec n P0 .junk attacker "p" j j' fuel 2
    (Store.Example.weight_gen n) (fun _ _ => Store.Example.weight_pure _)
    (pair_corr symCS n) (fun _ => rfl) p_fresh P0_priv Store.Example.sym_sub attacker_sub
    attacker_compFree (attacker_storeB n)

end Ex

end Forgery

#print axioms Forgery.sum_catF_le
#print axioms Forgery.lfP_le_euf_star
#print axioms Forgery.lf_negligible
#print axioms Forgery.Ex.star_satisfiable
