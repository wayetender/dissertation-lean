import KHop

/-! # The CTA experiment against the ideal key module

`ctaIdeal` is the CTA experiment of `KStore.lean` run against the ideal
key module under the ideal policy (`cnt` fake wrappings), and
`ctaForged` the event that this run ends with a forged category-key
entry in the store.

`cta_le_ideal`: the CTA advantage is at most the advantage in the
ideal experiment without fake wrappings plus the two forgery
probabilities.  This is the first game hop of Theorem 5.3; the
forgery events are bounded by EUF-CMA advantages against the signing
keys of the honest principals in `KForge.lean`. -/

namespace KStore
open OP GP

variable {Msg Sig PK SK : Type}

/-- A list of pairwise distinct principals. -/
def Distinct : List Principal → Prop
  | [] => True
  | p :: ps => p ∉ ps ∧ Distinct ps

/-! ## Generated keystores -/

theorem genKeystoreOf_spec (cs : Cryptosystem Msg Msg Sig PK SK) (n : Nat) :
    ∀ (ps : List Principal) (P' : Keystore PK SK),
    P' ∈ (genKeystoreOf cs ps n).map Prod.fst →
    P'.map (·.1) = ps ∧ ∀ e ∈ P', ∃ sk, e.2.2 = some sk ∧ (e.2.1, sk) ∈ (cs.gen n).map Prod.fst
  | [], P', h => by
      have : P' = [] := by simpa [genKeystoreOf, Dist.pure] using h
      subst this; exact ⟨rfl, fun _ he => by cases he⟩
  | p :: rest, P', h => by
      simp only [genKeystoreOf] at h
      obtain ⟨k, hk, h⟩ := (mem_bind_fst _ _ _).mp h
      obtain ⟨pk, sk⟩ := k
      obtain ⟨Q, hQ, h⟩ := (mem_bind_fst _ _ _).mp h
      have : P' = (p, (pk, some sk)) :: Q := by simpa [Dist.pure] using h
      subst this
      obtain ⟨h1, h2⟩ := genKeystoreOf_spec cs n rest Q hQ
      refine ⟨by simp only [List.map_cons, h1], fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨sk, rfl, hk⟩
      · exact h2 e he

theorem lookup_append_not_dom {β : Type} {a : Principal} : ∀ {l l' : List (Principal × β)},
    (∀ e ∈ l, e.1 ≠ a) → (l ++ l').lookup a = l'.lookup a
  | [], _, _ => rfl
  | (k, v) :: l, l', h => by
      have h1 : (a == k) = false := by
        have := h (k, v) (List.mem_cons_self _ _)
        simpa using fun e => this e.symm
      simp only [List.cons_append, List.lookup, h1]
      exact lookup_append_not_dom fun e he => h e (List.mem_cons_of_mem _ he)

theorem lookup_distinct {β : Type} : ∀ {l : List (Principal × β)}, Distinct (l.map (·.1)) →
    ∀ e ∈ l, l.lookup e.1 = some e.2
  | [], _, _, he => by cases he
  | (k, v) :: l, hd, e, he => by
      rcases List.mem_cons.mp he with rfl | he
      · simp [List.lookup]
      · have h1 : (e.1 == k) = false := by
          have : e.1 ≠ k := fun h => hd.1 (h ▸ List.mem_map_of_mem (·.1) he)
          simpa using this
        simp only [List.lookup, h1]
        exact lookup_distinct hd.2 e he

/-- Generated keystores satisfy `HonestOK`: for a correct encryption
    scheme, fresh pairwise distinct honest principals, and an adversary
    keystore `P0` with all private keys. -/
theorem honestOK_gen (cs : Cryptosystem Msg Msg Sig PK SK) (n : Nat) (P0 : Keystore PK SK)
    (ps : List Principal)
    (hcorr : ∀ pk sk, (pk, sk) ∈ (cs.gen n).map Prod.fst → ∀ m c,
      c ∈ (cs.enc pk m).map Prod.fst → cs.dec sk c = m)
    (hdisj : ∀ p ∈ ps, p ∉ domPrins P0) (hdist : Distinct ps)
    (hpriv : ∀ e ∈ P0, e.2.2.isSome = true) (P' : Keystore PK SK)
    (hP' : P' ∈ (genKeystoreOf cs ps n).map Prod.fst) : HonestOK cs P0 P' := by
  obtain ⟨h1, h2⟩ := genKeystoreOf_spec cs n ps P' hP'
  have hd : ∀ e ∈ P', e.1 ∉ domPrins P0 := fun e he =>
    hdisj e.1 (h1 ▸ List.mem_map_of_mem (·.1) he)
  refine ⟨hpriv, hd, fun e he => ?_, fun e he => ?_⟩
  · rw [lookup_append_not_dom fun e0 he0 h => hd e he (by rw [← h]; exact List.mem_map_of_mem Prod.fst he0)]
    exact lookup_distinct (h1 ▸ hdist) e he
  · obtain ⟨sk, hs, hg⟩ := h2 e he
    exact ⟨sk, hs, hcorr _ _ hg⟩

/-! ## The ideal experiment -/

section Exp
variable [DecidableEq Msg] (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK)
  (codec : Codec Msg Sig) (P0 : Keystore PK SK) (A : Adversary Msg Sig PK SK)
  (ps : List Principal) (j fuel n : Nat) (m0 : Msg) (cnt : Nat)

/-- The CTA experiment against the ideal key module (with `cnt` fake
    wrappings) under the ideal policy, with the test `F` of the choice
    and the final configuration. -/
def ctaIdealWith (F : Keystore PK SK → Choice Msg Sig PK SK →
    Cfg Msg Sig PK × IState Msg PK SK → Dist Bool) (b : Bool) : Dist Bool :=
  Dist.bind (genKeystoreOf cs ps n) fun P' =>
    Dist.bind (A ((P0 ++ P').map fun e => e.2.1)) fun ch =>
      Dist.bind (GP.run (hIdeal cs kc n P0 P' m0)
          (stepJ (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))) cs kc codec
            (pubView (P0 ++ P')) (authorityLabel P0) (ch.2.2.2.1 (advSKs P0)) fuel j
            (initCfg (P0 ++ P') ch.1 (if b then ch.2.2.1 else ch.2.1))) ([], [], cnt))
        fun r => F P' ch r

/-- The ideal CTA experiment: the guesser's output. -/
def ctaIdeal (b : Bool) : Dist Bool :=
  ctaIdealWith cs kc codec P0 A ps j fuel n m0 cnt (fun _ ch r => ch.2.2.2.2 (advSKs P0) r.1.hist) b

/-- Does the ideal run end with a forged category-key entry in the store? -/
def ctaForged (b : Bool) : Dist Bool :=
  ctaIdealWith cs kc codec P0 A ps j fuel n m0 cnt
    (fun P' _ r => Dist.pure (hasForged cs kc P0 P' r)) b

/-- The adversary's strategies and guessers are sub-probabilities. -/
def Adversary.Sub (P0 : Keystore PK SK) (A : Adversary Msg Sig PK SK) : Prop :=
  ∀ pubs ch, ch ∈ (A pubs).map Prod.fst →
    (∀ h, GP.Sub (ch.2.2.2.1 (advSKs P0) h)) ∧
    ∀ h, Dist.prob (ch.2.2.2.2 (advSKs P0) h) (fun b => b) ≤ Frac.one

variable {cs kc P0 A ps n}

theorem inv_init (P' : Keystore PK SK) :
    Inv cs kc P0 P' ([] : Log Msg) ([] : Hist Msg Sig PK) ([], [], 0) :=
  ⟨rfl, fun _ h => (by cases h), fun _ h => (by cases h), rfl⟩

theorem ctaExp_le_ideal (hok : ∀ P', P' ∈ (genKeystoreOf cs ps n).map Prod.fst → HonestOK cs P0 P')
    (hcs : CSSub cs) (hA : A.Sub P0) (b : Bool) :
    Dist.prob (ctaExp cs kc codec P0 A ps j fuel n b) (fun b => b) ≤
      Frac.add (Dist.prob (ctaIdeal cs kc codec P0 A ps j fuel n m0 0 b) (fun b => b))
        (Dist.prob (ctaForged cs kc codec P0 A ps j fuel n m0 0 b) (fun b => b)) := by
  unfold ctaExp ctaIdeal ctaForged ctaIdealWith
  refine prob_bind_le_add fun P' hP' => prob_bind_le_add fun ch hch => ?_
  have h := real_le_ideal (kc := kc) codec n m0 (authorityLabel P0) (ch.2.2.2.1 (advSKs P0)) fuel
    (hok P' hP') hcs (hA _ ch hch).1 (fun c => ch.2.2.2.2 (advSKs P0) c.hist)
    (fun c => (hA _ ch hch).2 _) j (initCfg (P0 ++ P') ch.1 (if b then ch.2.2.1 else ch.2.1))
    ([], [], 0) (inv_init P')
  simp only [realRun, idealRun] at h
  exact h

theorem ctaIdeal_le_exp (hok : ∀ P', P' ∈ (genKeystoreOf cs ps n).map Prod.fst → HonestOK cs P0 P')
    (hA : A.Sub P0) (b : Bool) :
    Dist.prob (ctaIdeal cs kc codec P0 A ps j fuel n m0 0 b) (fun b => b) ≤
      Frac.add (Dist.prob (ctaExp cs kc codec P0 A ps j fuel n b) (fun b => b))
        (Dist.prob (ctaForged cs kc codec P0 A ps j fuel n m0 0 b) (fun b => b)) := by
  unfold ctaExp ctaIdeal ctaForged ctaIdealWith
  refine prob_bind_le_add fun P' hP' => prob_bind_le_add fun ch hch => ?_
  have h := ideal_le_real (kc := kc) codec n m0 (authorityLabel P0) (ch.2.2.2.1 (advSKs P0)) fuel
    (hok P' hP') (fun c => ch.2.2.2.2 (advSKs P0) c.hist)
    (fun c => (hA _ ch hch).2 _) j (initCfg (P0 ++ P') ch.1 (if b then ch.2.2.1 else ch.2.1))
    ([], [], 0) (inv_init P')
  simp only [realRun, idealRun] at h
  exact h

/-- `|a0 − a1| ≤ |i0 − i1| + (f0 + f1)` from the four one-sided bounds. -/
theorem absDiff_hop {a0 a1 i0 i1 f0 f1 : Frac} (h0 : a0 ≤ Frac.add i0 f0)
    (h0' : i0 ≤ Frac.add a0 f0) (h1 : a1 ≤ Frac.add i1 f1) (h1' : i1 ≤ Frac.add a1 f1) :
    Frac.absDiff a0 a1 ≤ Frac.add (Frac.absDiff i0 i1) (Frac.add f0 f1) := by
  obtain ⟨d1, d2⟩ := Frac.absDiff_le_iff.mp (Frac.le_refl (Frac.absDiff i0 i1))
  refine Frac.absDiff_le_iff.mpr ⟨?_, ?_⟩
  · refine Frac.le_trans h0 (Frac.le_trans (Frac.add_le_add d1 (Frac.le_refl f0)) ?_)
    refine Frac.le_trans (Frac.add_le_add (Frac.add_le_add h1' (Frac.le_refl _)) (Frac.le_refl f0)) ?_
    rw [Frac.add_assoc a1, Frac.add_assoc a1, Frac.add_comm f1, Frac.add_assoc (Frac.absDiff i0 i1),
      Frac.add_comm f1 f0]
    exact Frac.le_refl _
  · refine Frac.le_trans h1 (Frac.le_trans (Frac.add_le_add d2 (Frac.le_refl f1)) ?_)
    refine Frac.le_trans (Frac.add_le_add (Frac.add_le_add h0' (Frac.le_refl _)) (Frac.le_refl f1)) ?_
    rw [Frac.add_assoc a0, Frac.add_assoc a0, Frac.add_comm f0, Frac.add_assoc (Frac.absDiff i0 i1)]
    exact Frac.le_refl _

/-- **First hop of Theorem 5.3.**  The CTA advantage is at most the
    advantage in the ideal experiment plus the probabilities that the
    two ideal runs end with a forged category-key entry. -/
theorem cta_le_ideal (hok : ∀ P', P' ∈ (genKeystoreOf cs ps n).map Prod.fst → HonestOK cs P0 P')
    (hcs : CSSub cs) (hA : A.Sub P0) :
    ctaAdv cs kc codec P0 A ps j fuel n ≤
      Frac.add
        (Frac.absDiff (Dist.prob (ctaIdeal cs kc codec P0 A ps j fuel n m0 0 false) id)
          (Dist.prob (ctaIdeal cs kc codec P0 A ps j fuel n m0 0 true) id))
        (Frac.add (Dist.prob (ctaForged cs kc codec P0 A ps j fuel n m0 0 false) id)
          (Dist.prob (ctaForged cs kc codec P0 A ps j fuel n m0 0 true) id)) :=
  absDiff_hop (ctaExp_le_ideal codec j fuel m0 hok hcs hA false)
    (ctaIdeal_le_exp codec j fuel m0 hok hA false)
    (ctaExp_le_ideal codec j fuel m0 hok hcs hA true) (ctaIdeal_le_exp codec j fuel m0 hok hA true)

end Exp

end KStore

#print axioms KStore.cta_le_ideal
