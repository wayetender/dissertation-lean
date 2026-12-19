import KForgeryP

/-! # Theorem 5.4 over `KStore`: the wrap hop

The category private keys (signing half included) of protected
categories are wrapped to `p`'s principal encryption key.  `lfWrapAdv`
runs the ideal leveraged-forgery experiment against the LR-CCA oracles
(`KStore.hW`): `p`'s encryption key is the challenge key and the first
`K` wrappings of protected category keys for `p` are left-right queries
(the encoded category private key, or the fixed message `m0`).  It
outputs whether the run ends with a forgery under one of the first `K`
generated category keys (`winI`).

* `lfWrap_rel`: with challenge bit `false` this is the ideal experiment
  without fake wrappings, with `true` the one with `K` fake wrappings;
* `lfWrap_le_cca`: so `Pr[winI]` in the two experiments differs by at
  most `2·(K+1)` times the IND-CCA2 advantage, against `ce`, of the
  explicit adversary `cStar … (toC lfWrapAdv)`. -/

namespace KForgery
open KStore OP GP CCA

variable {Msg Sig PKe SKe PKs SKs : Type}

section Wrap
variable [DecidableEq Msg] [Inhabited SKe] (ce : Cryptosystem Msg Msg Sig PKe SKe)
  (sg : Cryptosystem Msg Msg Sig PKs SKs) (kc : KCodec Msg (PKe × PKs) (SKe × SKs))
  (codec : Codec Msg Sig) (n : Nat) (P0 : Keystore (PKe × PKs) (SKe × SKs)) (m0 : Msg)
  (A : LFAdversary Msg Sig (PKe × PKs) (SKe × SKs)) (p : Principal) (j j' fuel : Nat)

/-- **The wrap adversary** of the leveraged-forgery experiment: the
    ideal experiment against the LR-CCA oracles with a budget of `K`
    left-right queries; the output is the event `winI`. -/
def lfWrapAdv (K : Nat) : Prog PKe Msg Bool :=
  (genW (SKe := SKe) sg n [p]).bind fun PW => .samp (A ((P0 ++ PW).map fun e => e.2.1)) fun a =>
    (toProg (hW ce sg kc n P0 m0 PW) (idealLF (pairCS ce sg) kc codec P0 j j' fuel PW a)
      ([], [], K)).bind fun r => .ret (winI (pairCS ce sg) kc codec P0 p PW K r)

/-- `winI` reads the public view of the honest keystore, the outcome
    and the key table only. -/
theorem winI_congr {P1 P2 : Keystore (PKe × PKs) (SKe × SKs)}
    (h : pubView (P0 ++ P1) = pubView (P0 ++ P2)) (K : Nat)
    (o : Out Msg Sig (PKe × PKs)) (s s' : IState Msg (PKe × PKs) (SKe × SKs)) (hs : s.1 = s'.1) :
    winI (pairCS ce sg) kc codec P0 p P1 K (o, s) = winI (pairCS ce sg) kc codec P0 p P2 K (o, s') := by
  simp only [winI, winAt, h, hs]

variable {P0}

/-- **The wrap adversary's runs are the ideal experiments**: without
    fake wrappings for challenge bit `false`, with `K` fake wrappings
    for `true`. -/
theorem lfWrap_rel (β : Bool) (hlen : ∀ sk, ce.len (kc.encSK sk) = ce.len m0) (K : Nat) :
    Rel (fun x y => x.1 = y)
      (runL ce n β (lfWrapAdv ce sg kc codec n P0 m0 A p j j' fuel K) [] [])
      (lfIdealWith (pairCS ce sg) kc codec n P0 A p j j' fuel m0 (if β then K else 0) fun P' r =>
        Dist.pure (winI (pairCS ce sg) kc codec P0 p P' K r)) := by
  simp only [lfWrapAdv, runL_bind, lfIdealWith]
  refine Rel.bind (genW_rel ce sg n β [p] [] []) fun x P' hx => ?_
  obtain ⟨PW, keys, L⟩ := x
  obtain ⟨hL, ks, hk, hwk⟩ := hx
  simp only [List.nil_append] at hL hk hwk
  subst hL hk
  simp only [runL, runL_bind]
  rw [hwk.pubs P0]
  refine Rel.same _ fun a _ => ?_
  have htree : idealLF (pairCS ce sg) kc codec P0 j j' fuel PW a =
      lfTree (ksIdeal (pairCS ce sg) kc (domPrins P0) P0 (pubView (P0 ++ P'))) (pairCS ce sg) kc
        codec (pubView (P0 ++ P')) P0 P' a j j' fuel := by
    simp only [idealLF, hwk.pubView P0]
    exact lfTree_congr _ _ _ _ _ _ (hwk.pubView P0) _ _ _ _
  rw [htree]
  refine Rel.bind (toProg_rel ce n β (WJ β keys)
    (fun q t keys' L s hJ => hW_rel ce sg kc n m0 β hlen hwk q t keys' L s hJ) _ ([], [], K) keys []
    ([], [], if β then K else 0) ⟨rfl, rfl, rfl, by cases β <;> rfl⟩) fun x y hxy => ?_
  obtain ⟨⟨x1, x2⟩, x3, x4⟩ := x; obtain ⟨y1, y2⟩ := y
  obtain ⟨e, -, e2, -⟩ := hxy
  simp only at e e2; subst e
  rw [winI_congr ce sg kc codec P0 p (hwk.pubView P0) K x1 x2 y2 e2]
  exact Rel.pure rfl

/-! ## Key and query bounds -/

theorem lfWrapAdv_KB (K : Nat) :
    Prog.KB (lfWrapAdv ce sg kc codec n P0 m0 A p j j' fuel K) (1 + 0) :=
  (genW_KB sg n [p]).bind fun PW => .samp fun _ =>
    (toProg_KB (hW_KB ce sg kc n m0 PW) _ _).bind (K' := 0) fun _ => .ret _ _

theorem lfWrapAdv_QB (K : Nat) :
    Prog.QB (lfWrapAdv ce sg kc codec n P0 m0 A p j j' fuel K) (0 + (K + 0)) :=
  (genW_QB sg n [p]).bind fun PW => .samp fun _ =>
    (toProg_QB (fun t : IState Msg (PKe × PKs) (SKe × SKs) => t.2.2) (hW_PB ce sg kc n m0 PW) _
      ([], [], K)).bind (q' := 0) fun _ => .ret _ _

/-- **The wrap hop.**  The probabilities of a forgery under one of the
    first `K` generated category keys, in the ideal experiments without
    and with `K` fake wrappings, differ by at most `2·(K+1)` times the
    IND-CCA2 advantage, against `ce`, of the explicit adversary obtained
    from `lfWrapAdv` by the multi-key hybrid `cStar`. -/
theorem lfWrap_le_cca [Inhabited Msg] (hG : Dist.totalWeight (ce.gen n) ≈ Frac.one)
    (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hlen : ∀ sk, ce.len (kc.encSK sk) = ce.len m0) (K : Nat) :
    Frac.absDiff
        (Dist.prob (lfIdealWith (pairCS ce sg) kc codec n P0 A p j j' fuel m0 0 fun P' r =>
          Dist.pure (winI (pairCS ce sg) kc codec P0 p P' K r)) (fun b => b))
        (Dist.prob (lfIdealWith (pairCS ce sg) kc codec n P0 A p j j' fuel m0 K fun P' r =>
          Dist.pure (winI (pairCS ce sg) kc codec P0 p P' K r)) (fun b => b)) ≤
      Frac.mul ⟨2 * (K + 1), 1, Nat.one_pos⟩
        (ccaAdvantage ce (cStar ce 2
          (fun pks => toC (lfWrapAdv ce sg kc codec n P0 m0 A p j j' fuel K) pks 0 (K + 1))
          (Nat.succ_pos _) (Nat.succ_pos _) n) n) := by
  have h := Prog.adv_le ce n hG hE (lfWrapAdv ce sg kc codec n P0 m0 A p j j' fuel K) 2 (K + 1)
    ((lfWrapAdv_KB ce sg kc codec n m0 A p j j' fuel K).mono (by omega))
    ((lfWrapAdv_QB ce sg kc codec n m0 A p j j' fuel K).mono (by omega)) (Nat.succ_pos _)
    (Nat.succ_pos _)
  have e : ∀ β : Bool, Dist.prob (Dist.bind
        (runL ce n β (lfWrapAdv ce sg kc codec n P0 m0 A p j j' fuel K) [] []) fun r =>
        Dist.pure r.1) (fun x => x) ≈
      Dist.prob (lfIdealWith (pairCS ce sg) kc codec n P0 A p j j' fuel m0 (if β then K else 0)
        fun P' r => Dist.pure (winI (pairCS ce sg) kc codec P0 p P' K r)) (fun b => b) := by
    intro β
    have := lfWrap_rel ce sg kc codec n (P0 := P0) m0 A p j j' fuel β hlen K
      (fun r => Dist.pure r.1) Dist.pure
      (fun x y hxy => by have e : x.1 = y := hxy; subst e; exact Frac.equiv_refl _)
    rwa [Dist.bind_pure_right] at this
  exact Frac.le_trans (Frac.le_of_equiv (Frac.absDiff_congr (Frac.equiv_symm (e false))
    (Frac.equiv_symm (e true)))) h

end Wrap

end KForgery

#print axioms KForgery.lfWrap_le_cca
