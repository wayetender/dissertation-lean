import ForgeryThm

/-! # Theorem 5.4: a static bound on the category keys

`lfK_le_euf_cca` bounds the forgery probability on the runs that create
at most `K` category keys.  This file bounds the number of keys of
every run and removes the restriction.

* A category key is created only by `initialize_ck` (`initCK`), once
  per category of a stored label; `fetch` creates none; a step above
  `ℓ` does not store.  So a low step creates at most as many keys as
  the label it stores has categories (`realStep_keys`,
  `runUntilLow_keys`, `lowStep_keys`).
* `StoreB ℓ B c`: along every configuration reachable from `c`, with
  fetches answered by arbitrary values of the default's type, a store
  that fires has a label of at most `B` categories.  This is the bound
  `B` of `Sim.FlatStore`, for one run.  It is a semantic condition:
  labels are computed (`join`, `meet`), so the label literals of a term
  do not bound the labels it stores.  `StoreB.of_inv` derives it from
  an invariant; `storeB_lit` is the case of a literal store.
* `LFAdversary.StoreB`: `StoreB` for the phase-1 term from `Start(P)`
  and for every phase-2 term from `Start(P0)`.
* `lfRun_keys`: every outcome of the experiment has at most
  `(j + j') · B` category keys.
* `lfP_le_euf`: **Theorem 5.4** for the full winning probability, with
  `K = (j + j') · B` and no residual term. -/

namespace Forgery
open Store OP GP EUF CCA

variable {Msg Sig PK SK : Type}

/-! ## Reachable configurations of one run -/

/-- One step of a configuration: a pure step, a store, or a fetch
    answered by any value of the default's type. -/
inductive Next (ell : Label) : LIOCfg → LIOCfg → Prop
  | cfg {c c' : LIOCfg} (h : nextAction ell c = .cfg c') : Next ell c c'
  | store {c : LIOCfg} {E : ECtx} {k v : Val} {l : Label} (h : nextAction ell c = .store E k v l) :
      Next ell c ⟨c.lcur, c.lclr, plug E (.ret (.val .unit))⟩
  | fetch {c : LIOCfg} {E : ECtx} {k vd : Val} {ld : Label} (w : Val)
      (h : nextAction ell c = .fetch E k vd ld) (hw : typeOf w = typeOf vd) :
      Next ell c ⟨c.lcur, c.lclr, plug E (.ret (.val (.labeled w ld)))⟩

/-- The configurations reachable from `c0`. -/
inductive Reach (ell : Label) (c0 : LIOCfg) : LIOCfg → Prop
  | init : Reach ell c0 c0
  | step {c c' : LIOCfg} (h : Reach ell c0 c) (hn : Next ell c c') : Reach ell c0 c'

/-- **Stored labels have at most `B` categories**: at every
    configuration reachable from `c0`, a store that fires has a label
    with at most `B` integrity and confidentiality categories. -/
def StoreB (ell : Label) (B : Nat) (c0 : LIOCfg) : Prop :=
  ∀ c, Reach ell c0 c → ∀ E k v l, nextAction ell c = .store E k v l →
    l.I.length + l.C.length ≤ B

/-- The hypothesis on the adversary: its phase-1 term, started at
    `Start(P)`, and its phase-2 terms, started at `Start(P0)`, store
    labels of at most `B` categories. -/
def LFAdversary.StoreB (cs : Cryptosystem Msg Msg Sig PK SK) (n : Nat) (P0 : Keystore PK SK)
    (p : Principal) (A : LFAdversary Msg Sig PK SK) (B : Nat) : Prop :=
  ∀ P', P' ∈ (genKeystoreOf cs [p] n).map Prod.fst →
    ∀ a, a ∈ (A ((P0 ++ P').map fun e => e.2.1)).map Prod.fst →
      Forgery.StoreB (authorityLabel P0) B
        ⟨startLabel (P0 ++ P'), clearanceLabel (P0 ++ P'), a.1⟩ ∧
      ∀ h a', a' ∈ (a.2.2 (advSKs P0) h).map Prod.fst →
        Forgery.StoreB (authorityLabel P0) B ⟨startLabel P0, clearanceLabel (P0 ++ P'), a'.1⟩

/-- `StoreB` from an invariant of the reachable configurations. -/
theorem StoreB.of_inv {ell : Label} {B : Nat} {c0 : LIOCfg} (Inv : LIOCfg → Prop) (h0 : Inv c0)
    (hstep : ∀ c c', Inv c → Next ell c c' → Inv c')
    (hst : ∀ c, Inv c → ∀ E k v l, nextAction ell c = .store E k v l →
      l.I.length + l.C.length ≤ B) : StoreB ell B c0 := fun c hc =>
  hst c (by induction hc with
    | init => exact h0
    | step _ hn ih => exact hstep _ _ ih hn)

theorem StoreB.mono {ell : Label} {B B' : Nat} {c0 : LIOCfg} (h : StoreB ell B c0)
    (hB : B ≤ B') : StoreB ell B' c0 := fun c hc E k v l e => Nat.le_trans (h c hc E k v l e) hB

theorem nextAction_storeLit (ell : Label) (c : LIOCfg) (k v : Val) (l : Label)
    (h : c.term = .store (.val k) (.val (.labeled v l))) :
    nextAction ell c =
      if labelLeDec c.lcur ell && labelLeDec c.lcur l then .store .hole k v l else .cfg c := by
  unfold nextAction; rw [h]; rfl

theorem nextAction_retUnit (ell : Label) (c : LIOCfg) (h : c.term = .ret (.val .unit)) :
    nextAction ell c = .cfg ⟨c.lcur, c.lclr, .done (.val .unit)⟩ := by
  unfold nextAction; rw [h]; rfl

theorem nextAction_doneUnit (ell : Label) (c : LIOCfg) (h : c.term = .done (.val .unit)) :
    nextAction ell c = .cfg c := by
  unfold nextAction; rw [h]; rfl

/-- Example: a term that is a single store of a literal `⟨v : l⟩`, or
    `ret ()`, stores labels of at most as many categories as `l` has. -/
theorem storeB_lit (ell : Label) (k v : Val) (l : Label) (c0 : LIOCfg)
    (h0 : c0.term = .store (.val k) (.val (.labeled v l)) ∨ c0.term = .ret (.val .unit)) :
    StoreB ell (l.I.length + l.C.length) c0 := by
  refine StoreB.of_inv (fun c => c.term = .store (.val k) (.val (.labeled v l)) ∨
    c.term = .ret (.val .unit) ∨ c.term = .done (.val .unit))
    (h0.elim Or.inl fun h => Or.inr (Or.inl h)) ?_ ?_
  · intro c c' hi hn
    rcases hi with h | h | h
    · cases hn with
      | cfg e =>
          rw [nextAction_storeLit ell c k v l h] at e; split at e <;> cases e
          exact Or.inl h
      | store e =>
          rw [nextAction_storeLit ell c k v l h] at e; split at e <;> cases e
          exact Or.inr (Or.inl rfl)
      | fetch w e _ => rw [nextAction_storeLit ell c k v l h] at e; split at e <;> cases e
    · cases hn with
      | cfg e => rw [nextAction_retUnit ell c h] at e; cases e; exact Or.inr (Or.inr rfl)
      | store e => rw [nextAction_retUnit ell c h] at e; cases e
      | fetch w e _ => rw [nextAction_retUnit ell c h] at e; cases e
    · cases hn with
      | cfg e => rw [nextAction_doneUnit ell c h] at e; cases e; exact Or.inr (Or.inr h)
      | store e => rw [nextAction_doneUnit ell c h] at e; cases e
      | fetch w e _ => rw [nextAction_doneUnit ell c h] at e; cases e
  · intro c hi E k' v' l' e
    rcases hi with h | h | h
    · rw [nextAction_storeLit ell c k v l h] at e; split at e <;> cases e; exact Nat.le_refl _
    · rw [nextAction_retUnit ell c h] at e; cases e
    · rw [nextAction_doneUnit ell c h] at e; cases e

/-- A store fires at a low label only. -/
theorem store_low {ell : Label} {c : LIOCfg} {E : ECtx} {k v : Val} {l : Label}
    (h : nextAction ell c = .store E k v l) : labelLeDec c.lcur ell = true := by
  unfold nextAction at h
  split at h
  · cases h
  · split at h
    · split at h
      · rename_i hg; simp only [Bool.and_eq_true] at hg; exact hg.1
      · cases h
    · split at h <;> cases h
    · split at h <;> cases h

section Fetch
variable (ks : KS Msg Sig PK SK) (cs : Cryptosystem Msg Msg Sig PK SK) (codec : Codec Msg Sig)

/-- A fetch returns a value of the default's type. -/
theorem fetchVal_ty (D : Nat → Msg → Msg) (rc : Cfg Msg Sig PK) (vk vd : Val) (ld : Label) :
    typeOf (fetchVal ks cs codec D rc vk vd ld) = typeOf vd := by
  unfold fetchVal
  split
  · split
    · rename_i v vk' n l' hd
      split
      · exact ((deserialize_iff ks cs codec D _ _ _ _ _ _ _).mp hd).2.1
      · rfl
    · rfl
  · rfl

end Fetch

/-! ## Keys created by the runtime -/

/-- The keys a query adds to the key table. -/
def newKeys : KQ Msg Sig PK → Nat
  | .cgen _ => 1
  | _ => 0

section Keys
variable (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK) (codec : Codec Msg Sig)
  (n : Nat) (P : Keystore PK SK) (pv : PubView PK)

local notation "hR" => hReal cs kc n P

/-- Only `cgen` extends the key table, by one key. -/
theorem hReal_keys {q : KQ Msg Sig PK} {T : Tbl PK SK} {r : KR Msg Sig PK q × Tbl PK SK}
    (hr : r ∈ (hR q T).map Prod.fst) : r.2.length = T.length + newKeys q := by
  cases q with
  | cgen cl =>
      simp only [hReal] at hr
      obtain ⟨k, -, hr⟩ := (mem_bind_fst _ _ _).mp hr
      rw [mem_pure hr]; simp [newKeys]
  | wrap i q =>
      simp only [hReal] at hr
      split at hr
      · obtain ⟨c, -, hr⟩ := (mem_bind_fst _ _ _).mp hr
        rw [mem_pure hr]; rfl
      · rw [mem_pure hr]; rfl
  | psign q m =>
      simp only [hReal] at hr
      split at hr
      · obtain ⟨c, -, hr⟩ := (mem_bind_fst _ _ _).mp hr
        rw [mem_pure hr]; rfl
      · rw [mem_pure hr]; rfl
  | csign i m =>
      simp only [hReal] at hr
      split at hr
      · obtain ⟨c, -, hr⟩ := (mem_bind_fst _ _ _).mp hr
        rw [mem_pure hr]; rfl
      · cases hr
  | cdec => rw [mem_pure hr]; rfl
  | chk h => rw [mem_pure hr]; rfl

theorem wrapAll_keys (i : Nat) : ∀ (ps : List Principal) (T : Tbl PK SK),
    Tri hR (wrapAll (Sig := Sig) i ps) T (fun _ T' => T'.length = T.length)
  | [], _ => Tri.ret rfl
  | _ :: rest, _ => Tri.ask fun r hr =>
      Tri.bind (wrapAll_keys i rest r.2) fun _ _ h =>
        Tri.ret (h.trans (hReal_keys cs kc n P hr))

theorem createCK_keys (cl : Clause) (T : Tbl PK SK) :
    Tri hR (createCK (Sig := Sig) kc pv cl) T (fun _ T' => T'.length = T.length + 1) := by
  unfold createCK
  refine Tri.ask fun r hr => Tri.bind (wrapAll_keys cs kc n P r.1.2 _ r.2) fun ws T1 h1 => ?_
  have h0 : r.2.length = T.length + 1 := hReal_keys cs kc n P hr
  split
  · exact Tri.ask fun r2 hr2 => Tri.ret ((hReal_keys cs kc n P hr2).trans (h1.trans h0))
  · exact Tri.ret (h1.trans h0)

variable (ks : KS Msg Sig PK SK)

/-- `initialize_ck` creates at most one key. -/
theorem initCK_keys (log : Store.Log Msg) (h : Hist Msg Sig PK) (cl : Clause) (T : Tbl PK SK) :
    Tri hR (initCK ks kc pv log h cl) T (fun _ T' => T'.length ≤ T.length + 1) := by
  unfold initCK
  split
  · exact Tri.ret (Nat.le_succ _)
  · exact Tri.bind (createCK_keys cs kc n P pv cl T) fun _ _ h1 => Tri.ret (Nat.le_of_eq h1)

theorem initCKs_keys : ∀ (cls : List Clause) (log : Store.Log Msg) (h : Hist Msg Sig PK)
    (T : Tbl PK SK),
    Tri hR (initCKs ks kc pv log h cls) T (fun _ T' => T'.length ≤ T.length + cls.length)
  | [], _, _, _ => Tri.ret (Nat.le_refl _)
  | cl :: rest, log, h, T =>
      Tri.bind (initCK_keys cs kc n P pv ks log h cl T) fun r T1 h1 =>
        Tri.bind (initCKs_keys rest r.2.1 (h ++ r.2.2) T1) fun _ T2 h2 =>
          Tri.ret (by simp only [List.length_cons]; omega)

theorem signT_keys (m : Msg) : ∀ (ts : List (Tok PK SK)) (T : Tbl PK SK),
    Tri hR (signT cs ts m) T (fun _ T' => T'.length = T.length)
  | [], _ => Tri.ret rfl
  | t :: rest, T => by
      unfold signT
      refine Tri.bind (P1 := fun _ T' => T'.length = T.length) ?_ fun s T1 h1 =>
        Tri.bind (signT_keys m rest T1) fun _ T2 h2 => Tri.ret (h2.trans h1)
      split
      · exact Tri.samp fun _ _ => Tri.ret rfl
      · exact Tri.ask fun r hr => Tri.ret (hReal_keys cs kc n P hr)

theorem encT_keys : ∀ (ts : List (Tok PK SK)) (m : Msg) (T : Tbl PK SK),
    Tri hR (encT (Sig := Sig) cs ts m) T (fun _ T' => T'.length = T.length)
  | [], _, _ => Tri.ret rfl
  | _ :: rest, _, T => Tri.samp fun c _ => encT_keys rest c T

/-- `serialize` creates at most one key per category of the label. -/
theorem serialize_keys (log : Store.Log Msg) (h : Hist Msg Sig PK) (l : Label)
    (x : Val × Val × Nat) (T : Tbl PK SK) :
    Tri hR (serialize ks cs kc codec pv log h l x) T
      (fun _ T' => T'.length ≤ T.length + (l.I.length + l.C.length)) := by
  unfold serialize
  refine Tri.bind (initCKs_keys cs kc n P pv ks l.I log h T) fun r1 T1 h1 =>
    Tri.bind (signT_keys cs kc n P _ r1.1 T1) fun sigs T2 h2 =>
      Tri.bind (initCKs_keys cs kc n P pv ks l.C r1.2.1 _ T2) fun r2 T3 h3 =>
        Tri.bind (encT_keys cs kc n P r2.1 _ T3) fun c T4 h4 => Tri.ret (by omega)

variable {ell : Label} {B : Nat} {c0 : LIOCfg}

/-- A step creates at most `B` keys, and none above `ℓ`. -/
theorem realStep_keys (hB : StoreB ell B c0) (rc : Cfg Msg Sig PK) (hc : Reach ell c0 rc.cfg)
    (T : Tbl PK SK) :
    Tri hR (realStep ks cs kc codec pv ell rc) T (fun rc' T' => Reach ell c0 rc'.cfg ∧
      T'.length ≤ T.length + (if labelLeDec rc.cfg.lcur ell then B else 0)) := by
  unfold realStep
  split
  · rename_i c heq
    exact Tri.ret ⟨hc.step (.cfg heq), Nat.le_add_right _ _⟩
  · rename_i E k v l heq
    refine Tri.bind (serialize_keys cs kc codec n P pv ks rc.log rc.hist l _ T) fun r T1 h1 =>
      Tri.ret ⟨hc.step (.store heq), ?_⟩
    rw [store_low heq]
    exact Nat.le_trans h1 (Nat.add_le_add_left (hB _ hc E k v l heq) _)
  · rename_i E k vd ld heq
    refine Tri.ask fun r hr => Tri.ret
      ⟨hc.step (.fetch _ heq (fetchVal_ty ks cs codec _ rc k vd ld)), ?_⟩
    rw [hReal_keys cs kc n P hr]; exact Nat.le_add_right _ _

/-- A high excursion creates no key. -/
theorem runUntilLow_keys (hB : StoreB ell B c0) : ∀ (fuel : Nat) (rc : Cfg Msg Sig PK),
    Reach ell c0 rc.cfg → ∀ T : Tbl PK SK,
    Tri hR (runUntilLow ks cs kc codec pv ell fuel rc) T (fun rc' T' =>
      Reach ell c0 rc'.cfg ∧ T'.length ≤ T.length)
  | 0, _, hc, _ => Tri.ret ⟨hc, Nat.le_refl _⟩
  | fuel + 1, rc, hc, T => by
      unfold Store.runUntilLow
      split
      · exact Tri.ret ⟨hc, Nat.le_refl _⟩
      · rename_i hlow
        refine Tri.bind (realStep_keys cs kc codec n P pv ks hB rc hc T) fun rc1 T1 h1 =>
          (runUntilLow_keys hB fuel rc1 h1.1 T1).mono fun rc2 T2 h2 => ⟨h2.1, ?_⟩
        have := h1.2
        simp only [hlow] at this
        exact Nat.le_trans h2.2 this

end Keys

section Run
variable (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK) (codec : Codec Msg Sig)
  (n : Nat) (P : Keystore PK SK) (pv : PubView PK) {ell : Label} {B : Nat} {c0 : LIOCfg}

local notation "hR" => hReal cs kc n P
local notation "ksR" => ksReal cs kc P

/-- A low step creates at most `B` keys. -/
theorem lowStep_keys (hB : StoreB ell B c0) (S : Strategy Msg Sig PK) (fuel : Nat)
    (rc : Cfg Msg Sig PK) (hc : Reach ell c0 rc.cfg) (T : Tbl PK SK) :
    Tri hR (lowStep ksR cs kc codec pv ell S fuel rc) T (fun rc' T' =>
      Reach ell c0 rc'.cfg ∧ T'.length ≤ T.length + B) := by
  unfold lowStep
  split
  · exact Tri.ret ⟨hc, Nat.le_add_right _ _⟩
  · refine Tri.samp fun ext _ => ?_
    simp only [ksReal, ret_bind, if_true]
    refine Tri.bind (realStep_keys cs kc codec n P pv _ hB { rc with hist := rc.hist ++ ext } hc T)
      fun rc1 T1 h1 => (runUntilLow_keys cs kc codec n P pv _ hB fuel rc1 h1.1 T1).mono
        fun rc2 T2 h2 => ⟨h2.1, Nat.le_trans h2.2 (Nat.le_trans h1.2 ?_)⟩
    split <;> omega

/-- `j` low steps create at most `j · B` keys. -/
theorem stepJL_keys (hB : StoreB ell B c0) (S : Strategy Msg Sig PK) (fuel : Nat) :
    ∀ (j : Nat) (y : Cfg Msg Sig PK × GLog), Reach ell c0 y.1.cfg → ∀ T : Tbl PK SK,
    Tri hR (stepJL ksR cs kc codec pv ell S fuel j y) T (fun _ T' => T'.length ≤ T.length + j * B)
  | 0, _, _, _ => Tri.ret (by simp)
  | j + 1, y, hc, T => by
      unfold stepJL
      refine Tri.bind (lowStep_keys cs kc codec n P pv hB S fuel y.1 hc T) fun rc T1 h1 =>
        (stepJL_keys hB S fuel j (rc, _) h1.1 T1).mono fun _ T2 h2 => ?_
      rw [Nat.succ_mul]; omega

end Run

section Exp
variable (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK) (codec : Codec Msg Sig)
  (n : Nat) (P0 : Keystore PK SK) (A : LFAdversary Msg Sig PK SK) (p : Principal)
  (j j' fuel : Nat)

/-- **Every run of the experiment creates at most `(j + j') · B`
    category keys**, if the adversary's terms store labels of at most
    `B` categories. -/
theorem lfRun_keys {B : Nat} (hB : A.StoreB cs n P0 p B) :
    ∀ r, r ∈ (lfRun cs kc codec n P0 A p j j' fuel).map Prod.fst →
      r.2.2.length ≤ (j + j') * B := by
  intro r hr
  obtain ⟨P', hP', hr⟩ := (mem_bind_fst _ _ _).mp hr
  obtain ⟨a, ha, hr⟩ := (mem_bind_fst _ _ _).mp hr
  obtain ⟨y, hy, hr⟩ := (mem_bind_fst _ _ _).mp hr
  rw [mem_pure hr]
  obtain ⟨h1, h2⟩ := hB P' hP' a ha
  have key : Tri (hReal cs kc n (P0 ++ P'))
      (lfTree (ksReal cs kc (P0 ++ P')) cs kc codec (pubView (P0 ++ P')) P0 P' a j j' fuel) []
      (fun _ T => T.length ≤ (j + j') * B) := by
    unfold lfTree
    refine Tri.bind (stepJL_keys cs kc codec n _ _ h1 _ fuel j _ (by exact .init) []) fun y1 T1 e1 => ?_
    unfold lfPhase2
    split
    · exact Tri.ret (Nat.le_trans e1 (by rw [Nat.add_mul]; simp; exact Nat.le_add_right _ _))
    · refine Tri.samp fun a' ha' => Tri.bind
        (stepJL_keys cs kc codec n _ _ (h2 _ a' ha') _ fuel j' _ (by exact .init) T1) fun y2 T2 e2 =>
          Tri.ret ?_
      rw [Nat.add_mul]; simp at e1; omega
  exact key y hy

end Exp

/-! ## Theorem 5.4 without a residual term -/

section Thm
variable {PKe SKe PKs SKs : Type} [DecidableEq Msg] [Inhabited SKe] [Inhabited SKs]
  [Inhabited Msg]
  (ce : Cryptosystem Msg Msg Sig PKe SKe) (sg : Cryptosystem Msg Msg Sig PKs SKs)
  (kc : KCodec Msg (PKe × PKs) (SKe × SKs)) (codec : Codec Msg Sig) (n : Nat)
  (P0 : Keystore (PKe × PKs) (SKe × SKs)) (m0 : Msg)
  (A : LFAdversary Msg Sig (PKe × PKs) (SKe × SKs)) (p : Principal) (j j' fuel : Nat)

/-- **Theorem 5.4 (Leveraged Forgery), reduction form, for the full
    winning probability.**  If the adversary's terms store labels of at
    most `B` categories (`hB`), the probability that the second phase
    yields a valid entry of `p`-integrity whose payload the first phase
    never signed is at most `lfBound` for `K = (j + j') · B` category
    keys: the EUF-CMA advantages of the forgers `catF i K`, `i < K`,
    and `lfF`, and `2(K+1)` times the IND-CCA2 advantage of the wrap
    adversary.  The other hypotheses are those of `lfK_le_euf_cca`. -/
theorem lfP_le_euf (B : Nat)
    (hG : Dist.totalWeight (ce.gen n) ≈ Frac.one)
    (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hcorr : ∀ pk sk, (pk, sk) ∈ ((pairCS ce sg).gen n).map Prod.fst → ∀ m c,
      c ∈ ((pairCS ce sg).enc pk m).map Prod.fst → (pairCS ce sg).dec sk c = m)
    (hlen : ∀ sk, ce.len (kc.encSK sk) = ce.len m0)
    (hp : p ∉ domPrins P0) (hpriv : ∀ e ∈ P0, e.2.2.isSome = true)
    (hcs : CSSub (pairCS ce sg)) (hA : A.Sub P0) (hA2 : LFAdversary.CompFree P0 A)
    (hB : A.StoreB (pairCS ce sg) n P0 p B) :
    lfAdvP (pairCS ce sg) kc codec n P0 A p j j' fuel ≤
      lfBound ce sg kc codec n P0 m0 A p j j' fuel ((j + j') * B) :=
  lfP_le_of_keys ce sg kc codec n P0 m0 A p j j' fuel _ hG hE hcorr hlen hp hpriv hcs hA hA2
    (lfRun_keys (pairCS ce sg) kc codec n P0 A p j j' fuel hB)

end Thm

end Forgery

#print axioms Forgery.lfRun_keys
#print axioms Forgery.lfP_le_euf
