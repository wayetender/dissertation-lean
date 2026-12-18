import KForge

/-! # The wrap hybrid: wrapped category keys reduce to IND-CCA2

In the ideal experiment of `KGames.lean` over `pairCS ce sg`, no
private decryption key of an honest principal is used.  `wrapAdv` runs that
experiment against the LR-CCA oracles of `Prog`: the encryption keys of
the honest principals are challenge keys, and the first `q` wrappings
of protected category keys for honest principals are left-right
queries (the encoded category private key, or the fixed message `m0`).

* `wrap_run`: with challenge bit `false` this is the ideal experiment
  without fake wrappings, with `true` the one with `q` fake wrappings;
* `wrap_le_cca`: so the two differ by at most `(|ps|+1)·(q+1)` times
  the IND-CCA2 advantage of the explicit adversary `cStar … (toC wrapAdv)`.

The length condition of the left-right oracle is the hypothesis
`∀ sk, ce.len (kc.encSK sk) = ce.len m0`: encoded category private
keys have a fixed length. -/

namespace KStore
open OP GP CCA

variable {Msg Sig PKe SKe PKs SKs : Type}

/-- The position of the first occurrence. -/
def pos (p : Principal) : List Principal → Option Nat
  | [] => none
  | q :: rest => if p = q then some 0 else (pos p rest).map (· + 1)

theorem encO_getElem (ce : Cryptosystem Msg Msg Sig PKe SKe) (m : Msg) {pk : PKe} {o : Option SKe} :
    ∀ {ks : Keys PKe SKe} {i : Nat}, ks[i]? = some (pk, o) → encO ce ks i m = ce.enc pk m
  | [], _, h => by cases h
  | k :: ks, 0, h => by
      have : k = (pk, o) := by simpa using h
      subst this; rfl
  | k :: ks, i + 1, h => by
      simp only [List.getElem?_cons_succ] at h
      show encO ce ks i m = _
      exact encO_getElem ce m h

/-- The ideal key module without the wrap budget: every query but
    `wrap` ignores and preserves it. -/
theorem hIdeal_nowrap {PK SK : Type} [DecidableEq Msg] (cs : Cryptosystem Msg Msg Sig PK SK)
    (kc : KCodec Msg PK SK) (n : Nat) (P0 P' : Keystore PK SK) (m0 : Msg) (q : KQ Msg Sig PK)
    (hq : ∀ i p, q ≠ .wrap i p) (s : IState Msg PK SK) :
    hIdeal cs kc n P0 P' m0 q s =
      Dist.bind (hIdeal cs kc n P0 P' m0 q (s.1, s.2.1, 0)) fun x =>
        Dist.pure (x.1, (x.2.1, x.2.2.1, s.2.2)) := by
  cases q with
  | wrap i p => exact absurd rfl (hq i p)
  | cgen cl => simp only [hIdeal, Dist.bind_assoc, Dist.bind_pure_left_dist]
  | psign p m =>
      simp only [hIdeal]
      split <;> simp only [Dist.bind_assoc, Dist.bind_pure_left_dist]
  | csign i m =>
      simp only [hIdeal]
      split
      · simp only [Dist.bind_assoc, Dist.bind_pure_left_dist]
      · rfl
  | cdec => simp only [hIdeal, Dist.bind_pure_left_dist]
  | chk h => simp only [hIdeal, Dist.bind_pure_left_dist]

/-! ## The adversary's keystore -/

/-- The adversary's view `PW` of the honest keystore `P'` (the private
    encryption keys are dummies) and the challenge keys `ks`. -/
inductive WK [Inhabited SKe] : Keystore (PKe × PKs) (SKe × SKs) →
    Keystore (PKe × PKs) (SKe × SKs) → Keys PKe SKe → Prop
  | nil : WK [] [] []
  | cons {PW P' : Keystore (PKe × PKs) (SKe × SKs)} {ks : Keys PKe SKe} (p : Principal)
      (pke : PKe) (ske : SKe) (k : PKs × SKs) : WK PW P' ks →
      WK ((p, ((pke, k.1), some (default, k.2))) :: PW) ((p, ((pke, k.1), some (ske, k.2))) :: P')
        ((pke, some ske) :: ks)

/-- What the ideal key module reads of a keystore entry. -/
def vis (pe : (PKe × PKs) × Option (SKe × SKs)) : (PKe × PKs) × Option SKs :=
  (pe.1, pe.2.map (·.2))

section WKLemmas
variable [Inhabited SKe] {PW P' : Keystore (PKe × PKs) (SKe × SKs)} {ks : Keys PKe SKe}

theorem WK.pubView (h : WK PW P' ks) (P0 : Keystore (PKe × PKs) (SKe × SKs)) :
    pubView (P0 ++ PW) = pubView (P0 ++ P') := by
  have : KStore.pubView PW = KStore.pubView P' := by
    induction h with
    | nil => rfl
    | cons _ _ _ _ _ ih => simp only [KStore.pubView, List.map_cons] at ih ⊢; rw [ih]; rfl
  simp only [KStore.pubView, List.map_append] at this ⊢
  rw [this]

theorem WK.pubs (h : WK PW P' ks) (P0 : Keystore (PKe × PKs) (SKe × SKs)) :
    ((P0 ++ PW).map fun e => e.2.1) = (P0 ++ P').map fun e => e.2.1 := by
  have := congrArg (List.map fun e : Principal × ((PKe × PKs) × Bool) => e.2.1) (h.pubView P0)
  simpa [KStore.pubView, List.map_map] using this

theorem WK.dom (h : WK PW P' ks) : PW.map Prod.fst = P'.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ ih => simp only [List.map_cons, ih]

theorem WK.priv (h : WK PW P' ks) : privPrins PW = privPrins P' := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ ih =>
      simp only [privPrins] at ih
      simp only [privPrins, List.filter_cons, Option.isSome_some, if_true, List.map_cons, ih]

theorem WK.initCfg (h : WK PW P' ks) (P0 : Keystore (PKe × PKs) (SKe × SKs)) (t : Term)
    (v : Val × Label) :
    initCfg (Msg := Msg) (Sig := Sig) (P0 ++ PW) t v = initCfg (P0 ++ P') t v := by
  have h1 : domPrins (P0 ++ PW) = domPrins (P0 ++ P') := by
    simp only [domPrins, List.map_append, h.dom]
  have h2 : privPrins (P0 ++ PW) = privPrins (P0 ++ P') := by
    have := h.priv
    simp only [privPrins, List.filter_append, List.map_append] at this ⊢
    rw [this]
  simp only [KStore.initCfg, startLabel, clearanceLabel, minFormula, maxFormula, h1, h2]

/-- Lookups in the two keystores: the same visible part, and the
    challenge key of an honest principal is at its position. -/
theorem WK.lookup (h : WK PW P' ks) (p : Principal) :
    (PW.lookup p = none ∧ P'.lookup p = none) ∨
    ∃ pe pe' i ske, PW.lookup p = some pe ∧ P'.lookup p = some pe' ∧ vis pe = vis pe' ∧
      pos p (PW.map Prod.fst) = some i ∧ ks[i]? = some (pe.1.1, some ske) := by
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons PW P' ks q pke ske k _ ih =>
      by_cases hpq : p = q
      · subst hpq
        exact Or.inr ⟨((pke, k.1), some (default, k.2)), ((pke, k.1), some (ske, k.2)), 0, ske,
          by simp [List.lookup], by simp [List.lookup], rfl, by simp [pos], by simp⟩
      · have hb : (p == q) = false := by simpa using hpq
        rcases ih with ⟨h1, h2⟩ | ⟨pe, pe', i, ske', h1, h2, h3, h4, h5⟩
        · exact Or.inl ⟨by simp only [List.lookup, hb, h1], by simp only [List.lookup, hb, h2]⟩
        · refine Or.inr ⟨pe, pe', i + 1, ske', by simp only [List.lookup, hb, h1],
            by simp only [List.lookup, hb, h2], h3, ?_, by simpa using h5⟩
          simp only [List.map_cons, pos, if_neg hpq, h4, Option.map]

theorem lookup_append_eq {β γ : Type} (f : β → γ) {l1 l2 : List (Principal × β)} (p : Principal)
    (h : (l1.lookup p).map f = (l2.lookup p).map f) : ∀ l0 : List (Principal × β),
    ((l0 ++ l1).lookup p).map f = ((l0 ++ l2).lookup p).map f
  | [] => h
  | (k, v) :: l0 => by
      simp only [List.cons_append, List.lookup]
      split
      · rfl
      · exact lookup_append_eq f p h l0

/-- With a keystore prefix `P0`: the same visible part. -/
theorem WK.lookup_vis (h : WK PW P' ks) (P0 : Keystore (PKe × PKs) (SKe × SKs)) (p : Principal) :
    ((P0 ++ PW).lookup p).map vis = ((P0 ++ P').lookup p).map vis := by
  refine lookup_append_eq vis p ?_ P0
  rcases h.lookup p with ⟨h1, h2⟩ | ⟨pe, pe', i, ske, h1, h2, h3, -, -⟩
  · rw [h1, h2]
  · rw [h1, h2]; simp only [Option.map, h3]

end WKLemmas

/-! ## The adversary's key module -/

section Wrap
variable [DecidableEq Msg] [Inhabited SKe] (ce : Cryptosystem Msg Msg Sig PKe SKe)
  (sg : Cryptosystem Msg Msg Sig PKs SKs) (kc : KCodec Msg (PKe × PKs) (SKe × SKs))
  (codec : Codec Msg Sig) (n : Nat) (P0 : Keystore (PKe × PKs) (SKe × SKs)) (m0 : Msg)

/-- The ideal key module agrees on keystores with the same visible part. -/
theorem hIdeal_vis {PW P' : Keystore (PKe × PKs) (SKe × SKs)}
    (hv : ∀ p, ((P0 ++ PW).lookup p).map vis = ((P0 ++ P').lookup p).map vis)
    (hpv : pubView (P0 ++ PW) = pubView (P0 ++ P')) (q : KQ Msg Sig (PKe × PKs))
    (hq : ∀ i p, q ≠ .wrap i p) (s : IState Msg (PKe × PKs) (SKe × SKs)) :
    hIdeal (pairCS ce sg) kc n P0 PW m0 q s = hIdeal (pairCS ce sg) kc n P0 P' m0 q s := by
  cases q with
  | wrap i p => exact absurd rfl (hq i p)
  | cgen cl => rfl
  | csign i m => rfl
  | cdec => rfl
  | chk h => simp only [hIdeal, hpv]
  | psign p m =>
      have h := hv p
      simp only [hIdeal]
      generalize (P0 ++ PW).lookup p = a at h ⊢
      generalize (P0 ++ P').lookup p = b at h ⊢
      rcases a with _ | ⟨pk, _ | sk⟩ <;> rcases b with _ | ⟨pk', _ | sk'⟩ <;> simp [vis] at h
      all_goals first | rfl | (simp only [pairCS, h.2])

/-- Queries other than `wrap`: answered as the ideal key module does,
    keeping the adversary's own wrap budget. -/
def hWn (PW : Keystore (PKe × PKs) (SKe × SKs)) (q : KQ Msg Sig (PKe × PKs))
    (t : IState Msg (PKe × PKs) (SKe × SKs)) :
    Prog PKe Msg (KR Msg Sig (PKe × PKs) q × IState Msg (PKe × PKs) (SKe × SKs)) :=
  .samp (hIdeal (pairCS ce sg) kc n P0 PW m0 q (t.1, t.2.1, 0)) fun x =>
    .ret (x.1, (x.2.1, x.2.2.1, t.2.2))

/-- **The wrap adversary's key module**: the ideal key module for the
    keystore `PW`, except that, while the budget lasts, the wrapping of
    a protected category key for an honest principal is a left-right
    query to that principal's challenge key. -/
def hW (PW : Keystore (PKe × PKs) (SKe × SKs)) :
    (q : KQ Msg Sig (PKe × PKs)) → IState Msg (PKe × PKs) (SKe × SKs) →
      Prog PKe Msg (KR Msg Sig (PKe × PKs) q × IState Msg (PKe × PKs) (SKe × SKs))
  | .wrap i p, t =>
      match t.1[i]?, (P0 ++ PW).lookup p with
      | some e, some pe =>
          if protectedCat (domPrins P0) e.1 && !(domPrins P0).contains p && decide (0 < t.2.2) then
            match pos p (PW.map Prod.fst) with
            | some ix => .lr ix (kc.encSK e.2.2) m0 fun c => .ret (some c, (t.1, t.2.1, t.2.2 - 1))
            | none => .ret (none, t)
          else .samp ((pairCS ce sg).enc pe.1 (kc.encSK e.2.2)) fun c => .ret (some c, t)
      | _, _ => .ret (none, t)
  | .cgen cl, t => hWn ce sg kc n P0 m0 PW (.cgen cl) t
  | .psign p m, t => hWn ce sg kc n P0 m0 PW (.psign p m) t
  | .csign i m, t => hWn ce sg kc n P0 m0 PW (.csign i m) t
  | .cdec, t => hWn ce sg kc n P0 m0 PW .cdec t
  | .chk h, t => hWn ce sg kc n P0 m0 PW (.chk h) t

/-- The relation between the adversary's state (with the LR game's
    state) and the ideal key module's: the challenge keys are `ks`; the
    same table and signed messages; the ideal module's budget is the
    adversary's if the challenge bit is set, and zero otherwise. -/
def WJ (β : Bool) (ks : Keys PKe SKe)
    (x : IState Msg (PKe × PKs) (SKe × SKs) × Keys PKe SKe × List (Nat × Msg))
    (s : IState Msg (PKe × PKs) (SKe × SKs)) : Prop :=
  x.2.1 = ks ∧ x.1.1 = s.1 ∧ x.1.2.1 = s.2.1 ∧ s.2.2 = (if β then x.1.2.2 else 0)

variable {P0}

theorem hWn_rel (β : Bool) {PW P' : Keystore (PKe × PKs) (SKe × SKs)} {ks : Keys PKe SKe}
    (hWK : WK PW P' ks) (q : KQ Msg Sig (PKe × PKs)) (hq : ∀ i p, q ≠ .wrap i p)
    (t : IState Msg (PKe × PKs) (SKe × SKs)) (keys : Keys PKe SKe) (L : List (Nat × Msg))
    (s : IState Msg (PKe × PKs) (SKe × SKs)) (hJ : WJ β ks (t, keys, L) s) :
    Rel (fun x y => x.1.1 = y.1 ∧ WJ β ks (x.1.2, x.2) y.2)
      (runL ce n β (hWn ce sg kc n P0 m0 PW q t) keys L)
      (hIdeal (pairCS ce sg) kc n P0 P' m0 q s) := by
  obtain ⟨T, Q, c⟩ := t; obtain ⟨T', Q', c'⟩ := s
  obtain ⟨h1, h2, h3, h4⟩ := hJ
  simp only at h1 h2 h3 h4
  subst h1 h2 h3
  rw [hIdeal_nowrap _ _ _ _ _ _ q hq (T, Q, c')]
  simp only [hWn, runL]
  rw [hIdeal_vis ce sg kc n P0 m0 (hWK.lookup_vis P0) (hWK.pubView P0) q hq]
  exact Rel.same _ fun x _ => Rel.pure ⟨rfl, rfl, rfl, rfl, h4⟩

/-- The wrap adversary's key module simulates the ideal key module:
    without fake wrappings if the challenge bit is `false`, with the
    adversary's budget of fake wrappings if it is `true`. -/
theorem hW_rel (β : Bool) (hlen : ∀ sk, ce.len (kc.encSK sk) = ce.len m0)
    {PW P' : Keystore (PKe × PKs) (SKe × SKs)} {ks : Keys PKe SKe}
    (hWK : WK PW P' ks) (q : KQ Msg Sig (PKe × PKs))
    (t : IState Msg (PKe × PKs) (SKe × SKs)) (keys : Keys PKe SKe) (L : List (Nat × Msg))
    (s : IState Msg (PKe × PKs) (SKe × SKs)) (hJ : WJ β ks (t, keys, L) s) :
    Rel (fun x y => x.1.1 = y.1 ∧ WJ β ks (x.1.2, x.2) y.2)
      (runL ce n β (hW ce sg kc n P0 m0 PW q t) keys L)
      (hIdeal (pairCS ce sg) kc n P0 P' m0 q s) := by
  cases q with
  | cgen cl => exact hWn_rel ce sg kc n m0 β hWK _ (fun _ _ h => by cases h) t keys L s hJ
  | psign p m => exact hWn_rel ce sg kc n m0 β hWK _ (fun _ _ h => by cases h) t keys L s hJ
  | csign i m => exact hWn_rel ce sg kc n m0 β hWK _ (fun _ _ h => by cases h) t keys L s hJ
  | cdec => exact hWn_rel ce sg kc n m0 β hWK _ (fun _ _ h => by cases h) t keys L s hJ
  | chk h => exact hWn_rel ce sg kc n m0 β hWK _ (fun _ _ h => by cases h) t keys L s hJ
  | wrap i p =>
      obtain ⟨T, Q, c⟩ := t; obtain ⟨T', Q', c'⟩ := s
      obtain ⟨h1, h2, h3, h4⟩ := hJ
      simp only at h1 h2 h3 h4
      subst h1 h2 h3
      simp only [hW, hIdeal]
      cases T[i]? with
      | none => exact Rel.pure ⟨rfl, rfl, rfl, rfl, h4⟩
      | some e =>
          have hv := hWK.lookup_vis P0 p
          cases hL : (P0 ++ PW).lookup p with
          | none =>
              cases hL' : (P0 ++ P').lookup p with
              | none => exact Rel.pure ⟨rfl, rfl, rfl, rfl, h4⟩
              | some pe' => rw [hL, hL'] at hv; cases hv
          | some pe =>
              cases hL' : (P0 ++ P').lookup p with
              | none => rw [hL, hL'] at hv; cases hv
              | some pe' =>
                  rw [hL, hL'] at hv
                  have hpk : pe.1 = pe'.1 := by
                    have := congrArg (Option.map Prod.fst) hv
                    simpa [vis] using this
                  simp only
                  by_cases hC : (protectedCat (domPrins P0) e.1 && !(domPrins P0).contains p &&
                      decide (0 < c)) = true
                  · have hC' := hC
                    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hC'
                    have hp : ∀ e0 ∈ P0, e0.1 ≠ p := fun e0 he0 h => by
                      have : (domPrins P0).contains p = true := by
                        simpa using (h ▸ List.mem_map_of_mem Prod.fst he0 : p ∈ domPrins P0)
                      rw [hC'.1.2] at this; cases this
                    rw [lookup_append_not_dom hp] at hL
                    rcases hWK.lookup p with ⟨h1, -⟩ | ⟨pe0, pe0', ix, ske, h1, -, -, hpos, hks⟩
                    · rw [h1] at hL; cases hL
                    · rw [h1] at hL; cases hL
                      simp only [if_pos hC, hpos, runL, hlen, if_true]
                      rw [encO_getElem ce _ hks]
                      cases β with
                      | false =>
                          simp only at h4
                          subst h4
                          simp only [Nat.lt_irrefl, decide_False, Bool.and_false, Bool.false_eq_true,
                            if_false, pairCS, ← hpk]
                          exact Rel.same _ fun c0 _ => Rel.pure ⟨rfl, rfl, rfl, rfl, rfl⟩
                      | true =>
                          simp only [if_true] at h4
                          subst h4
                          simp only [if_pos hC, pairCS, ← hpk]
                          exact Rel.same _ fun c0 _ => Rel.pure ⟨rfl, rfl, rfl, rfl, rfl⟩
                  · have hC2 : ¬ (protectedCat (domPrins P0) e.1 && !(domPrins P0).contains p &&
                        decide (0 < c')) = true := by
                      cases β with
                      | false => simp only at h4; subst h4; simp
                      | true => simp only [if_true] at h4; subst h4; exact hC
                    simp only [if_neg hC, if_neg hC2, runL, ← hpk]
                    exact Rel.same _ fun c0 _ => Rel.pure ⟨rfl, rfl, rfl, rfl, h4⟩

/-! ## The adversary -/

variable (P0) (A : Adversary Msg Sig (PKe × PKs) (SKe × SKs)) (ps : List Principal) (j fuel : Nat)

/-- The honest keystore with challenge encryption keys. -/
def genW : List Principal → Prog PKe Msg (Keystore (PKe × PKs) (SKe × SKs))
  | [] => .ret []
  | p :: rest => .key fun _ pke => .samp (sg.gen n) fun k => (genW rest).bind fun PW =>
      .ret ((p, ((pke, k.1), some (default, k.2))) :: PW)

/-- **The wrap adversary**: the ideal experiment (input `b'`) against
    the LR-CCA oracles, with a budget of `q` left-right queries. -/
def wrapAdv (q : Nat) (b' : Bool) : Prog PKe Msg Bool :=
  (genW (SKe := SKe) sg n ps).bind fun PW => .samp (A ((P0 ++ PW).map fun e => e.2.1)) fun ch =>
    (toProg (hW ce sg kc n P0 m0 PW) (idealTree ce sg kc codec P0 j fuel PW ch b')
      ([], [], q)).bind fun r => .samp (ch.2.2.2.2 (advSKs P0) r.1.hist) .ret

theorem genW_rel (β : Bool) : ∀ (ps : List Principal) (keys0 : Keys PKe SKe) (L : List (Nat × Msg)),
    Rel (fun x P' => x.2.2 = L ∧ ∃ ks, x.2.1 = keys0 ++ ks ∧ WK x.1 P' ks)
      (runL ce n β (genW (SKe := SKe) sg n ps) keys0 L) (genKeystoreOf (pairCS ce sg) ps n)
  | [], keys0, L => Rel.pure ⟨rfl, [], by simp, .nil⟩
  | p :: rest, keys0, L => by
      simp only [genW, runL, runL_bind, genKeystoreOf, pairCS, Dist.bind_assoc,
        Dist.bind_pure_left_dist]
      refine Rel.same _ fun kp _ => Rel.same _ fun k _ =>
        Rel.bind (genW_rel β rest (keys0 ++ [(kp.1, some kp.2)]) L) fun x P' hx => ?_
      obtain ⟨hL, ks, hk, hwk⟩ := hx
      exact Rel.pure ⟨hL, (kp.1, some kp.2) :: ks, by rw [hk]; simp, .cons p kp.1 kp.2 k hwk⟩

variable {P0}

/-- **The wrap adversary's runs are the ideal experiments**: without
    fake wrappings for challenge bit `false`, with `q` fake wrappings
    for `true`. -/
theorem wrap_rel (β : Bool) (hlen : ∀ sk, ce.len (kc.encSK sk) = ce.len m0) (q : Nat) (b' : Bool) :
    Rel (fun x y => x.1 = y) (runL ce n β (wrapAdv ce sg kc codec n P0 m0 A ps j fuel q b') [] [])
      (ctaIdeal (pairCS ce sg) kc codec P0 A ps j fuel n m0 (if β then q else 0) b') := by
  simp only [wrapAdv, runL_bind, ctaIdeal, ctaIdealWith]
  refine Rel.bind (genW_rel ce sg n β ps [] []) fun x P' hx => ?_
  obtain ⟨PW, keys, L⟩ := x
  obtain ⟨hL, ks, hk, hwk⟩ := hx
  simp only [List.nil_append] at hL hk hwk
  subst hL hk
  simp only [runL, runL_bind]
  rw [hwk.pubs P0]
  refine Rel.same _ fun ch _ => ?_
  have htree : idealTree ce sg kc codec P0 j fuel PW ch b' =
      stepJ (ksIdeal (pairCS ce sg) kc (domPrins P0) P0 (pubView (P0 ++ P'))) (pairCS ce sg) kc codec
        (pubView (P0 ++ P')) (authorityLabel P0) (ch.2.2.2.1 (advSKs P0)) fuel j
        (initCfg (P0 ++ P') ch.1 (if b' then ch.2.2.1 else ch.2.1)) := by
    simp only [idealTree, hwk.pubView P0, hwk.initCfg P0]
  rw [htree]
  refine Rel.bind (toProg_rel ce n β (WJ β keys)
    (fun q t keys' L s hJ => hW_rel ce sg kc n m0 β hlen hwk q t keys' L s hJ) _ ([], [], q) keys []
    ([], [], if β then q else 0) ⟨rfl, rfl, rfl, by cases β <;> rfl⟩) fun x y hxy => ?_
  obtain ⟨⟨x1, x2⟩, x3, x4⟩ := x; obtain ⟨y1, y2⟩ := y
  obtain ⟨e, -⟩ := hxy
  simp only at e; subst e
  exact Rel.map (f := fun g => (g, x3, x4)) fun g _ => rfl

/-! ## Key and query bounds -/

theorem genW_KB : ∀ ps : List Principal, Prog.KB (genW (PKe := PKe) (SKe := SKe) (Msg := Msg) sg n ps) ps.length
  | [] => .ret _ _
  | _ :: rest => .key fun _ _ => .samp fun _ => (genW_KB rest).bind (K' := 0) fun _ => .ret _ _

theorem genW_QB : ∀ ps : List Principal, Prog.QB (genW (PKe := PKe) (SKe := SKe) (Msg := Msg) sg n ps) 0
  | [] => .ret _ _
  | _ :: rest => .key fun _ _ => .samp fun _ => (genW_QB rest).bind (q' := 0) fun _ => .ret _ _

theorem hW_KB (PW : Keystore (PKe × PKs) (SKe × SKs)) (q : KQ Msg Sig (PKe × PKs))
    (t : IState Msg (PKe × PKs) (SKe × SKs)) : Prog.KB (hW ce sg kc n P0 m0 PW q t) 0 := by
  cases q with
  | wrap i p =>
      simp only [hW]
      split
      · split
        · split
          · exact .lr fun _ => .ret _ _
          · exact .ret _ _
        · exact .samp fun _ => .ret _ _
      · exact .ret _ _
  | cgen cl => exact .samp fun _ => .ret _ _
  | psign p m => exact .samp fun _ => .ret _ _
  | csign i m => exact .samp fun _ => .ret _ _
  | cdec => exact .samp fun _ => .ret _ _
  | chk h => exact .samp fun _ => .ret _ _

theorem hW_PB (PW : Keystore (PKe × PKs) (SKe × SKs)) (q : KQ Msg Sig (PKe × PKs))
    (t : IState Msg (PKe × PKs) (SKe × SKs)) :
    PB (fun t : IState Msg (PKe × PKs) (SKe × SKs) => t.2.2) (hW ce sg kc n P0 m0 PW q t) t.2.2 := by
  cases q with
  | wrap i p =>
      simp only [hW]
      split
      · split
        · rename_i hC
          have hc : 0 < t.2.2 := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hC; exact hC.2
          split
          · obtain ⟨c, hc'⟩ : ∃ c, t.2.2 = c + 1 := ⟨t.2.2 - 1, by omega⟩
            rw [hc']
            exact .lr fun _ => .ret _ _ _ (Nat.le_refl _)
          · exact .ret _ _ _ (Nat.le_refl _)
        · exact .samp fun _ => .ret _ _ _ (Nat.le_refl _)
      · exact .ret _ _ _ (Nat.le_refl _)
  | cgen cl => exact .samp fun _ => .ret _ _ _ (Nat.le_refl _)
  | psign p m => exact .samp fun _ => .ret _ _ _ (Nat.le_refl _)
  | csign i m => exact .samp fun _ => .ret _ _ _ (Nat.le_refl _)
  | cdec => exact .samp fun _ => .ret _ _ _ (Nat.le_refl _)
  | chk h => exact .samp fun _ => .ret _ _ _ (Nat.le_refl _)

theorem wrapAdv_KB (q : Nat) (b' : Bool) :
    Prog.KB (wrapAdv ce sg kc codec n P0 m0 A ps j fuel q b') (ps.length + 0) :=
  (genW_KB sg n ps).bind fun PW => .samp fun _ =>
    (toProg_KB (hW_KB ce sg kc n m0 PW) _ _).bind (K' := 0) fun _ => .samp fun _ => .ret _ _

theorem wrapAdv_QB (q : Nat) (b' : Bool) :
    Prog.QB (wrapAdv ce sg kc codec n P0 m0 A ps j fuel q b') (0 + (q + 0)) :=
  (genW_QB sg n ps).bind fun PW => .samp fun _ =>
    (toProg_QB (fun t : IState Msg (PKe × PKs) (SKe × SKs) => t.2.2) (hW_PB ce sg kc n m0 PW) _
      ([], [], q)).bind (q' := 0) fun _ => .samp fun _ => .ret _ _

/-- **The wrap hybrid.**  The ideal experiments without and with `q`
    fake wrappings differ by at most `(|ps|+1)·(q+1)` times the
    IND-CCA2 advantage, against `ce`, of the explicit adversary obtained
    from `wrapAdv` by the multi-key hybrid `cStar`. -/
theorem wrap_le_cca [Inhabited Msg] (hG : Dist.totalWeight (ce.gen n) ≈ Frac.one)
    (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hlen : ∀ sk, ce.len (kc.encSK sk) = ce.len m0) (q : Nat) (b' : Bool) :
    Frac.absDiff (Dist.prob (ctaIdeal (pairCS ce sg) kc codec P0 A ps j fuel n m0 0 b') id)
        (Dist.prob (ctaIdeal (pairCS ce sg) kc codec P0 A ps j fuel n m0 q b') id) ≤
      Frac.mul ⟨(ps.length + 1) * (q + 1), 1, Nat.one_pos⟩
        (ccaAdvantage ce (cStar ce (ps.length + 1)
          (fun pks => toC (wrapAdv ce sg kc codec n P0 m0 A ps j fuel q b') pks 0 (q + 1))
          (Nat.succ_pos _) (Nat.succ_pos _) n) n) := by
  have h := Prog.adv_le ce n hG hE (wrapAdv ce sg kc codec n P0 m0 A ps j fuel q b')
    (ps.length + 1) (q + 1) ((wrapAdv_KB ce sg kc codec n m0 A ps j fuel q b').mono (by omega))
    ((wrapAdv_QB ce sg kc codec n m0 A ps j fuel q b').mono (by omega)) (Nat.succ_pos _)
    (Nat.succ_pos _)
  have e : ∀ β : Bool, Dist.prob (Dist.bind
        (runL ce n β (wrapAdv ce sg kc codec n P0 m0 A ps j fuel q b') [] []) fun r =>
        Dist.pure r.1) (fun x => x) ≈
      Dist.prob (ctaIdeal (pairCS ce sg) kc codec P0 A ps j fuel n m0 (if β then q else 0) b')
        id := by
    intro β
    have := wrap_rel ce sg kc codec n (P0 := P0) m0 A ps j fuel β hlen q b' (fun r => Dist.pure r.1) Dist.pure
      (fun x y hxy => by have e : x.1 = y := hxy; subst e; exact Frac.equiv_refl _)
    rwa [Dist.bind_pure_right] at this
  exact Frac.le_trans (Frac.le_of_equiv (Frac.absDiff_congr (Frac.equiv_symm (e false))
    (Frac.equiv_symm (e true)))) h

end Wrap

/-- Assemble the hops: `adv ≤ |a − b| + E`, `|a − a'| ≤ W0`, `|b − b'| ≤ W1`. -/
theorem hops_add {adv a b a' b' E W0 W1 : Frac} (h1 : adv ≤ Frac.add (Frac.absDiff a b) E)
    (h2 : Frac.absDiff a a' ≤ W0) (h3 : Frac.absDiff b b' ≤ W1) :
    adv ≤ Frac.add (Frac.absDiff a' b') (Frac.add E (Frac.add W0 W1)) := by
  have t1 := Frac.absDiff_triangle a b' b
  have t2 := Frac.absDiff_triangle a a' b'
  rw [Frac.absDiff_comm b' b] at t1
  have t : Frac.absDiff a b ≤ Frac.add (Frac.add W0 (Frac.absDiff a' b')) W1 :=
    Frac.le_trans t1 (Frac.add_le_add (Frac.le_trans t2 (Frac.add_le_add h2 (Frac.le_refl _))) h3)
  refine Frac.le_trans h1 (Frac.le_trans (Frac.add_le_add t (Frac.le_refl E)) ?_)
  rw [Frac.add_comm W0, Frac.add_assoc (Frac.absDiff a' b'), Frac.add_assoc (Frac.absDiff a' b'),
    Frac.add_comm (Frac.add W0 W1) E]
  exact Frac.le_refl _

section Both
variable [DecidableEq Msg] [Inhabited SKe] [Inhabited SKs] [Inhabited Msg]
  (ce : Cryptosystem Msg Msg Sig PKe SKe) (sg : Cryptosystem Msg Msg Sig PKs SKs)
  (kc : KCodec Msg (PKe × PKs) (SKe × SKs)) (codec : Codec Msg Sig) (n : Nat)
  {P0 : Keystore (PKe × PKs) (SKe × SKs)} (m0 : Msg)
  (A : Adversary Msg Sig (PKe × PKs) (SKe × SKs)) (ps : List Principal) (j fuel : Nat)

/-- **Theorem 5.3, the category-key part.**  The CTA advantage over the
    store with category keys in the store is at most

    * the advantage in the ideal experiment with `q` fake wrappings:
      forged category-key entries are rejected, no private decryption
      key of an honest principal is used, and the first `q` wrappings of
      protected category keys for honest principals encrypt `m0`;
    * plus the EUF-CMA advantages, against `sg`, of the forgers for the
      honest principals (adversary-written category-key entries);
    * plus `(|ps|+1)·(q+1)` times the IND-CCA2 advantages, against
      `ce`, of the wrap adversaries (wrapped category private keys). -/
theorem cta_le_fake (q : Nat)
    (hG : Dist.totalWeight (ce.gen n) ≈ Frac.one)
    (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hcorr : ∀ pk sk, (pk, sk) ∈ ((pairCS ce sg).gen n).map Prod.fst → ∀ m c,
      c ∈ ((pairCS ce sg).enc pk m).map Prod.fst → (pairCS ce sg).dec sk c = m)
    (hlen : ∀ sk, ce.len (kc.encSK sk) = ce.len m0)
    (hdisj : ∀ p ∈ ps, p ∉ domPrins P0) (hdist : Distinct ps)
    (hpriv : ∀ e ∈ P0, e.2.2.isSome = true) (hcs : CSSub (pairCS ce sg)) (hA : A.Sub P0) :
    ctaAdv (pairCS ce sg) kc codec P0 A ps j fuel n ≤
      Frac.add
        (Frac.absDiff (Dist.prob (ctaIdeal (pairCS ce sg) kc codec P0 A ps j fuel n m0 q false) id)
          (Dist.prob (ctaIdeal (pairCS ce sg) kc codec P0 A ps j fuel n m0 q true) id))
        (Frac.add
          (Frac.add
            (Frac.sum ((List.range ps.length).map fun i =>
              EUF.eufAdv sg n (forgerAt ce sg kc codec n (P0 := P0) m0 A j fuel ps i false)))
            (Frac.sum ((List.range ps.length).map fun i =>
              EUF.eufAdv sg n (forgerAt ce sg kc codec n (P0 := P0) m0 A j fuel ps i true))))
          (Frac.add
            (Frac.mul ⟨(ps.length + 1) * (q + 1), 1, Nat.one_pos⟩
              (ccaAdvantage ce (cStar ce (ps.length + 1)
                (fun pks => toC (wrapAdv ce sg kc codec n P0 m0 A ps j fuel q false) pks 0 (q + 1))
                (Nat.succ_pos _) (Nat.succ_pos _) n) n))
            (Frac.mul ⟨(ps.length + 1) * (q + 1), 1, Nat.one_pos⟩
              (ccaAdvantage ce (cStar ce (ps.length + 1)
                (fun pks => toC (wrapAdv ce sg kc codec n P0 m0 A ps j fuel q true) pks 0 (q + 1))
                (Nat.succ_pos _) (Nat.succ_pos _) n) n)))) :=
  hops_add (cta_le_ideal_euf ce sg kc codec n m0 A j fuel ps hcorr hdisj hdist hpriv hcs hA)
    (wrap_le_cca ce sg kc codec n m0 A ps j fuel hG hE hlen q false)
    (wrap_le_cca ce sg kc codec n m0 A ps j fuel hG hE hlen q true)

end Both

end KStore

#print axioms KStore.wrap_le_cca
#print axioms KStore.cta_le_fake
