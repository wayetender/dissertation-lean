import Games

/-! # Forged category-key entries reduce to EUF-CMA

In the ideal experiment of `Games.lean` over `pairCS ce sg`, the event
that the store ends up with a forged category-key entry (`ctaForged`)
is bounded by the sum, over the honest principals, of the EUF-CMA
advantages against `sg` of explicit forgers:

* `forger`: the forger for the honest principal at a position of `ps`.
  It runs the ideal experiment itself (the same tree, `GP.toSP`), with
  the challenge verification key as that principal's key and the
  signing oracle for that principal's signatures (`hF`), and outputs
  the first entry of the final store forged under that key;
* `forged_le_euf`: `Pr[ctaForged] ≤ Σ_i eufAdv (forger i)`. -/

namespace Store
open OP GP EUF

variable {Msg Sig PKe SKe PKs SKs : Type}

/-! ## Generic lemmas -/

theorem prob_append {α : Type} (p : α → Bool) : ∀ D1 D2 : Dist α,
    Dist.prob (D1 ++ D2) p = Frac.add (Dist.prob D1 p) (Dist.prob D2 p)
  | [], D2 => by
      show Dist.prob D2 p = Frac.add Frac.zero (Dist.prob D2 p)
      rw [Frac.zero_add]
  | (a, w) :: D1, D2 => by
      have ih := prob_append p D1 D2
      simp only [Dist.prob] at ih ⊢
      simp only [List.cons_append, List.filter_cons]
      split
      · simp only [List.foldr_cons, ih, Frac.add_assoc]
      · exact ih

/-- Union bound. -/
theorem prob_or_le {α : Type} (f g : α → Bool) : ∀ d : Dist α,
    Dist.prob d (fun a => f a || g a) ≤ Frac.add (Dist.prob d f) (Dist.prob d g)
  | [] => Frac.le_refl _
  | (a, w) :: d => by
      have ih := prob_or_le f g d
      have hl : Dist.prob d g ≤ Frac.add w (Dist.prob d g) := by
        rw [Frac.add_comm]; exact Frac.le_add_left
      simp only [Dist.prob_cons]
      cases f a <;> cases g a <;> simp only [Bool.or_self, Bool.or_true, Bool.or_false, if_true,
        Bool.false_eq_true, if_false]
      · exact ih
      · rw [Frac.add_comm (Dist.prob d f), Frac.add_assoc, Frac.add_comm (Dist.prob d g)]
        exact Frac.add_le_add (Frac.le_refl _) ih
      · rw [Frac.add_assoc]; exact Frac.add_le_add (Frac.le_refl _) ih
      · rw [Frac.add_assoc]
        exact Frac.add_le_add (Frac.le_refl _)
          (Frac.le_trans ih (Frac.add_le_add (Frac.le_refl _) hl))

/-- Pointwise implication of events. -/
theorem prob_mono {α : Type} {d : Dist α} {f g : α → Bool}
    (h : ∀ a ∈ d.map Prod.fst, f a = true → g a = true) : Dist.prob d f ≤ Dist.prob d g := by
  rw [← Dist.prob_bind_pure, ← Dist.prob_bind_pure (q := g)]
  refine Dist.prob_bind_le fun a ha => ?_
  cases hf : f a with
  | false => exact Frac.zero_le _
  | true => rw [h a ha hf]; exact Frac.le_refl _

/-- The union bound, for a finite family of continuations. -/
theorem prob_bind_le_sum {α β ι : Type} {d : Dist α} {f : α → Dist β} (g : ι → α → Dist β)
    {p : β → Bool} : ∀ (L : List ι),
    (∀ a ∈ d.map Prod.fst, Dist.prob (f a) p ≤ Frac.sum (L.map fun i => Dist.prob (g i a) p)) →
    Dist.prob (Dist.bind d f) p ≤ Frac.sum (L.map fun i => Dist.prob (Dist.bind d (g i)) p) := by
  intro L h
  let U : List ι → α → Dist β := fun L a => L.foldr (fun i acc => g i a ++ acc) []
  have hU : ∀ (L : List ι) (a : α),
      Dist.prob (U L a) p = Frac.sum (L.map fun i => Dist.prob (g i a) p) := by
    intro L a
    induction L with
    | nil => rfl
    | cons i L ih =>
        show Dist.prob (g i a ++ U L a) p = _
        rw [prob_append, ih]; rfl
  have hL : ∀ L : List ι, Dist.prob (Dist.bind d (U L)) p ≤
      Frac.sum (L.map fun i => Dist.prob (Dist.bind d (g i)) p) := by
    intro L
    induction L with
    | nil =>
        refine Frac.le_trans (Frac.le_of_equiv (Dist.prob_bind d _ p)) ?_
        refine Frac.le_trans (Frac.sum_le_sum (g := fun _ => Frac.zero) fun aw _ => ?_) ?_
        · exact Frac.le_of_equiv (Frac.mul_zero_equiv _)
        · clear h hU
          induction d with
          | nil => exact Frac.le_refl _
          | cons x d ih => simp only [List.map_cons, Frac.sum_cons, Frac.zero_add]; exact ih
    | cons i L ih =>
        refine Frac.le_trans (prob_bind_le_add (g1 := g i) (g2 := U L) fun a _ => ?_)
          (Frac.add_le_add (Frac.le_refl _) ih)
        show Dist.prob (g i a ++ U L a) p ≤ _
        rw [prob_append]; exact Frac.le_refl _
  exact Frac.le_trans (Dist.prob_bind_le fun a ha => by rw [hU]; exact h a ha) (hL L)

/-- From a coupling to an inequality (the left outcome determined by
    the right one). -/
theorem Rel.le {α β : Type} {R : α → β → Prop} {D : Dist α} {D' : Dist β} (h : Rel R D D')
    (φ : β → α) (hφ : ∀ x y, R x y → x = φ y) {K : α → Dist Bool} {K1 : β → Dist Bool}
    (hK : ∀ x y, R x y → Dist.prob (K x) (fun b => b) ≤ Dist.prob (K1 y) (fun b => b)) :
    Dist.prob (Dist.bind D K) (fun b => b) ≤ Dist.prob (Dist.bind D' K1) (fun b => b) := by
  let G : β → Dist Bool := fun y =>
    @ite _ (R (φ y) y) (Classical.propDecidable _) (K (φ y)) []
  have h1 := h K G (fun x y hxy => by
    have := hφ x y hxy; subst this; simp only [G, if_pos hxy]; exact Frac.equiv_refl _)
  refine Frac.le_trans (Frac.le_of_equiv h1) (Dist.prob_bind_le fun y _ => ?_)
  by_cases hy : R (φ y) y
  · simp only [G, if_pos hy]; exact hK _ _ hy
  · simp only [G, if_neg hy]; exact Frac.zero_le _

/-- Couplings can be turned around. -/
theorem Rel.symm' {α β : Type} {R : α → β → Prop} {D : Dist α} {D' : Dist β} (h : Rel R D D') :
    Rel (fun y x => R x y) D' D := fun F G hFG =>
  Frac.equiv_symm (h G F fun x y hxy => Frac.equiv_symm (hFG y x hxy))

/-! ## The forger -/

/-- A category/principal key is an encryption key pair of `ce` and a
    signing key pair of `sg`. -/
def pairCS (ce : Cryptosystem Msg Msg Sig PKe SKe) (sg : Cryptosystem Msg Msg Sig PKs SKs) :
    Cryptosystem Msg Msg Sig (PKe × PKs) (SKe × SKs) where
  gen := fun n => Dist.bind (ce.gen n) fun e => Dist.bind (sg.gen n) fun s =>
    Dist.pure ((e.1, s.1), (e.2, s.2))
  enc := fun pk m => ce.enc pk.1 m
  dec := fun sk c => ce.dec sk.1 c
  sign := fun sk m => sg.sign sk.2 m
  verify := fun pk m s => sg.verify pk.2 m s
  len := ce.len

theorem lookup_mid {β : Type} {q p : Principal} (hq : q ≠ p) (v v' : β)
    (R : List (Principal × β)) : ∀ L : List (Principal × β),
    (L ++ (p, v) :: R).lookup q = (L ++ (p, v') :: R).lookup q
  | [] => by
      have : (q == p) = false := by simpa using hq
      simp only [List.nil_append, List.lookup, this]
  | (k, w) :: L => by
      simp only [List.cons_append, List.lookup]
      split
      · rfl
      · exact lookup_mid hq v v' R L

theorem lookup_mid_self {β : Type} {p : Principal} (v : β) (R : List (Principal × β))
    {L : List (Principal × β)} (hL : ∀ e ∈ L, e.1 ≠ p) : (L ++ (p, v) :: R).lookup p = some v := by
  rw [lookup_append_not_dom hL]; simp [List.lookup]

/-- The ideal key module only adds signed messages. -/
theorem hIdeal_Q_mono {PK SK : Type} [DecidableEq Msg] (cs : Cryptosystem Msg Msg Sig PK SK)
    (kc : KCodec Msg PK SK) (n : Nat) (P0 P' : Keystore PK SK) (m0 : Msg) (q : KQ Msg Sig PK)
    (s : IState Msg PK SK) (y : KR Msg Sig PK q × IState Msg PK SK)
    (hy : y ∈ (hIdeal cs kc n P0 P' m0 q s).map Prod.fst) : ∀ m ∈ s.2.1, m ∈ y.2.2.1 := by
  have pure_mem : ∀ {α : Type} {a x : α}, x ∈ (Dist.pure a).map Prod.fst → x = a := by
    intro α a x h; simpa [Dist.pure] using h
  intro m hm
  cases q with
  | cgen cl =>
      simp only [hIdeal] at hy
      obtain ⟨k, _, hy⟩ := (mem_bind_fst _ _ _).mp hy
      rw [pure_mem hy]; exact hm
  | wrap i p =>
      simp only [hIdeal] at hy
      split at hy
      · split at hy
        · obtain ⟨k, _, hy⟩ := (mem_bind_fst _ _ _).mp hy
          rw [pure_mem hy]; exact hm
        · obtain ⟨k, _, hy⟩ := (mem_bind_fst _ _ _).mp hy
          rw [pure_mem hy]; exact hm
      · rw [pure_mem hy]; exact hm
  | psign p m' =>
      simp only [hIdeal] at hy
      split at hy
      · obtain ⟨k, _, hy⟩ := (mem_bind_fst _ _ _).mp hy
        rw [pure_mem hy]; exact List.mem_append_left _ hm
      · rw [pure_mem hy]; exact hm
  | csign i m' =>
      simp only [hIdeal] at hy
      split at hy
      · obtain ⟨k, _, hy⟩ := (mem_bind_fst _ _ _).mp hy
        rw [pure_mem hy]; exact hm
      · cases hy
  | cdec => rw [pure_mem hy]; exact hm
  | chk h => rw [pure_mem hy]; exact hm

section Forger
variable [DecidableEq Msg] [Inhabited SKs] (ce : Cryptosystem Msg Msg Sig PKe SKe)
  (sg : Cryptosystem Msg Msg Sig PKs SKs) (kc : KCodec Msg (PKe × PKs) (SKe × SKs))
  (codec : Codec Msg Sig) (n : Nat) (P0 : Keystore (PKe × PKs) (SKe × SKs)) (m0 : Msg)

/-- A keystore of honest principals with `p`'s keys in the middle. -/
def mkP (P1 : Keystore (PKe × PKs) (SKe × SKs)) (p : Principal) (ke : PKe × SKe) (k : PKs × SKs)
    (P2 : Keystore (PKe × PKs) (SKe × SKs)) : Keystore (PKe × PKs) (SKe × SKs) :=
  P1 ++ (p, ((ke.1, k.1), some (ke.2, k.2))) :: P2

/-- **The forger's key module**: the ideal key module for the keystore
    `PF` (in which `p`'s private signing key is a dummy), except that
    `p`'s signatures come from the signing oracle. -/
def hF (PF : Keystore (PKe × PKs) (SKe × SKs)) (p : Principal) :
    (q : KQ Msg Sig (PKe × PKs)) → IState Msg (PKe × PKs) (SKe × SKs) →
      SP PKs Msg Sig (KR Msg Sig (PKe × PKs) q × IState Msg (PKe × PKs) (SKe × SKs))
  | .psign q m, s =>
      if q = p then .sign m fun sg' => .ret (some sg', (s.1, s.2.1 ++ [m], s.2.2))
      else .samp (hIdeal (pairCS ce sg) kc n P0 PF m0 (.psign q m) s) .ret
  | .cgen cl, s => .samp (hIdeal (pairCS ce sg) kc n P0 PF m0 (.cgen cl) s) .ret
  | .wrap i q, s => .samp (hIdeal (pairCS ce sg) kc n P0 PF m0 (.wrap i q) s) .ret
  | .csign i m, s => .samp (hIdeal (pairCS ce sg) kc n P0 PF m0 (.csign i m) s) .ret
  | .cdec, s => .samp (hIdeal (pairCS ce sg) kc n P0 PF m0 .cdec s) .ret
  | .chk h, s => .samp (hIdeal (pairCS ce sg) kc n P0 PF m0 (.chk h) s) .ret

/-- The relation between the forger's state (with the EUF game's
    state) and the ideal key module's state: the same state, the
    challenge key is `k`, the oracle queries are among the signed
    messages. -/
def FJ (k : PKs × SKs)
    (x : IState Msg (PKe × PKs) (SKe × SKs) × (Option (PKs × SKs) × List Msg))
    (s : IState Msg (PKe × PKs) (SKe × SKs)) : Prop :=
  x.1 = s ∧ x.2.1 = some k ∧ ∀ m ∈ x.2.2, m ∈ s.2.1

variable {P0}

/-- The forger's key module simulates the ideal key module. -/
theorem hF_rel {P1 P2 : Keystore (PKe × PKs) (SKe × SKs)} {p : Principal} (ke : PKe × SKe)
    (k : PKs × SKs) (hp0 : p ∉ domPrins P0) (hp1 : ∀ e ∈ P1, e.1 ≠ p)
    (q : KQ Msg Sig (PKe × PKs)) (t : IState Msg (PKe × PKs) (SKe × SKs))
    (st : Option (PKs × SKs) × List Msg) (s : IState Msg (PKe × PKs) (SKe × SKs))
    (hJ : FJ k (t, st) s) :
    Rel (fun x y => x.1.1 = y.1 ∧ FJ k (x.1.2, x.2) y.2)
      (lrun sg n (hF ce sg kc n P0 m0 (mkP P1 p ke (k.1, default) P2) p q t) st)
      (hIdeal (pairCS ce sg) kc n P0 (mkP P1 p ke k P2) m0 q s) := by
  obtain ⟨rfl, hk, hQ⟩ := hJ
  obtain ⟨kst, Qg⟩ := st
  simp only at hk hQ
  subst hk
  have hL : ∀ e ∈ P0 ++ P1, e.1 ≠ p := by
    intro e he h
    rcases List.mem_append.mp he with he | he
    · exact hp0 (h ▸ List.mem_map_of_mem Prod.fst he)
    · exact hp1 e he h
  have hpv : pubView (P0 ++ mkP P1 p ke (k.1, default) P2) = pubView (P0 ++ mkP P1 p ke k P2) := by
    simp [pubView, mkP]
  have hoth : ∀ q, q ≠ p → (P0 ++ mkP P1 p ke (k.1, default) P2).lookup q =
      (P0 ++ mkP P1 p ke k P2).lookup q := by
    intro q hq
    simp only [mkP, ← List.append_assoc]
    exact lookup_mid hq _ _ _ _
  have hself : ∀ k' : PKs × SKs, (P0 ++ mkP P1 p ke k' P2).lookup p =
      some ((ke.1, k'.1), some (ke.2, k'.2)) := by
    intro k'
    simp only [mkP, ← List.append_assoc]
    exact lookup_mid_self _ _ hL
  -- the queries answered as the ideal key module does
  have same : ∀ q' : KQ Msg Sig (PKe × PKs),
      hF ce sg kc n P0 m0 (mkP P1 p ke (k.1, default) P2) p q' t =
        .samp (hIdeal (pairCS ce sg) kc n P0 (mkP P1 p ke (k.1, default) P2) m0 q' t) .ret →
      hIdeal (pairCS ce sg) kc n P0 (mkP P1 p ke (k.1, default) P2) m0 q' t =
        hIdeal (pairCS ce sg) kc n P0 (mkP P1 p ke k P2) m0 q' t →
      Rel (fun x y => x.1.1 = y.1 ∧ FJ k (x.1.2, x.2) y.2)
        (lrun sg n (hF ce sg kc n P0 m0 (mkP P1 p ke (k.1, default) P2) p q' t) (some k, Qg))
        (hIdeal (pairCS ce sg) kc n P0 (mkP P1 p ke k P2) m0 q' t) := by
    intro q' e1 e2
    rw [e1, e2]
    exact Rel.map (f := fun y => (y, (some k, Qg))) fun y hy =>
      ⟨rfl, rfl, rfl, fun m hm => hIdeal_Q_mono _ _ _ _ _ _ _ _ _ hy m (hQ m hm)⟩
  cases q with
  | cgen cl => exact same _ rfl rfl
  | csign i m => exact same _ rfl rfl
  | cdec => exact same _ rfl rfl
  | chk h => exact same _ rfl (by simp only [hIdeal, hpv])
  | wrap i q =>
      refine same _ rfl ?_
      by_cases hq : q = p
      · subst hq; simp only [hIdeal, hself]; cases t.1[i]? <;> rfl
      · simp only [hIdeal, hoth q hq]
  | psign q m =>
      by_cases hq : q = p
      · subst hq
        simp only [hF, if_true, lrun, hIdeal, hself, pairCS, Dist.bind_assoc,
          Dist.bind_pure_left_dist]
        exact Rel.same _ fun sg' _ => Rel.pure ⟨rfl, rfl, rfl, fun m' hm' => by
          rcases List.mem_append.mp hm' with h | h
          · exact List.mem_append_left _ (hQ m' h)
          · exact List.mem_append_right _ h⟩
      · exact same _ (by simp only [hF, if_neg hq]) (by simp only [hIdeal, hoth q hq])


variable (P0) (A : Adversary Msg Sig (PKe × PKs) (SKe × SKs)) (j fuel : Nat)

/-- An entry forged under the key of the honest principal `p`: its
    signature verifies under `p`'s key although its content is not
    among the signed messages. -/
def forgedFor (p : Principal) (pkp : PKe × PKs) (Q : List Msg) :
    Interaction Msg Sig (PKe × PKs) → Option (Msg × Sig)
  | .putCK c pk ws (some s) =>
      if protectedCat (domPrins P0) c && c.contains p &&
          sg.verify pkp.2 (kc.encCK (c, pk, ws)) s && !decide (kc.encCK (c, pk, ws) ∈ Q) then
        some (kc.encCK (c, pk, ws), s)
      else none
  | _ => none

/-- The forger's output: the first entry of the final store forged
    under `p`'s key. -/
def extract (p : Principal) (pkp : PKe × PKs)
    (r : Cfg Msg Sig (PKe × PKs) × IState Msg (PKe × PKs) (SKe × SKs)) : Option (Msg × Sig) :=
  r.1.hist.findSome? (forgedFor sg kc P0 p pkp r.2.2.1)

/-- The run of the ideal experiment, as a tree, for the honest keystore
    `P'` and the choice `ch`. -/
def idealTree (P' : Keystore (PKe × PKs) (SKe × SKs)) (ch : Choice Msg Sig (PKe × PKs) (SKe × SKs))
    (b : Bool) : KM Msg Sig (PKe × PKs) (Cfg Msg Sig (PKe × PKs)) :=
  stepJ (ksIdeal (pairCS ce sg) kc (domPrins P0) P0 (pubView (P0 ++ P'))) (pairCS ce sg) kc codec
    (pubView (P0 ++ P')) (authorityLabel P0) (ch.2.2.2.1 (advSKs P0)) fuel j
    (initCfg (P0 ++ P') ch.1 (if b then ch.2.2.1 else ch.2.1))

/-- The forger for the honest principal `p` of `pre ++ p :: post`,
    before its output is extracted: it generates all other keys,
    embeds the challenge verification key as `p`'s, and runs the ideal
    experiment against `hF`. -/
def forgerPre (pre : List Principal) (p : Principal) (post : List Principal) (b : Bool) :
    SP PKs Msg Sig (Keystore (PKe × PKs) (SKe × SKs) × (PKe × SKe) × PKs ×
      Keystore (PKe × PKs) (SKe × SKs) × Choice Msg Sig (PKe × PKs) (SKe × SKs) ×
      (Cfg Msg Sig (PKe × PKs) × IState Msg (PKe × PKs) (SKe × SKs))) :=
  .samp (genKeystoreOf (pairCS ce sg) pre n) fun P1 => .samp (ce.gen n) fun ke => .key fun pks =>
    .samp (genKeystoreOf (pairCS ce sg) post n) fun P2 =>
      .samp (A ((P0 ++ mkP P1 p ke (pks, default) P2).map fun e => e.2.1)) fun ch =>
        (toSP (hF ce sg kc n P0 m0 (mkP P1 p ke (pks, default) P2) p)
          (idealTree ce sg kc codec P0 j fuel (mkP P1 p ke (pks, default) P2) ch b)
          ([], [], 0)).bind fun r => .ret (P1, ke, pks, P2, ch, r)

/-- **The forger** against `sg` for the honest principal `p`. -/
def forger (pre : List Principal) (p : Principal) (post : List Principal) (b : Bool) :
    SP PKs Msg Sig (Option (Msg × Sig)) :=
  (forgerPre ce sg kc codec n P0 m0 A j fuel pre p post b).bind fun z =>
    .ret (extract sg kc P0 p (z.2.1.1, z.2.2.1) z.2.2.2.2.2)

/-- The ideal experiment as one distribution of the honest keystore,
    the choice and the outcome of the run. -/
def idealJoint (ps : List Principal) (b : Bool) :
    Dist (Keystore (PKe × PKs) (SKe × SKs) × Choice Msg Sig (PKe × PKs) (SKe × SKs) ×
      (Cfg Msg Sig (PKe × PKs) × IState Msg (PKe × PKs) (SKe × SKs))) :=
  Dist.bind (genKeystoreOf (pairCS ce sg) ps n) fun P' =>
    Dist.bind (A ((P0 ++ P').map fun e => e.2.1)) fun ch =>
      Dist.bind (run (hIdeal (pairCS ce sg) kc n P0 P' m0)
        (idealTree ce sg kc codec P0 j fuel P' ch b) ([], [], 0)) fun r => Dist.pure (P', ch, r)

theorem ctaIdealWith_joint (ps : List Principal) (b : Bool)
    (F : Keystore (PKe × PKs) (SKe × SKs) → Choice Msg Sig (PKe × PKs) (SKe × SKs) →
      Cfg Msg Sig (PKe × PKs) × IState Msg (PKe × PKs) (SKe × SKs) → Dist Bool) :
    ctaIdealWith (pairCS ce sg) kc codec P0 A ps j fuel n m0 0 F b =
      Dist.bind (idealJoint ce sg kc codec n P0 m0 A j fuel ps b) fun x => F x.1 x.2.1 x.2.2 := by
  simp only [ctaIdealWith, idealJoint, idealTree, Dist.bind_assoc, Dist.bind_pure_left_dist]

theorem genKeystoreOf_append {PK SK : Type} (cs : Cryptosystem Msg Msg Sig PK SK) (n : Nat)
    (post : List Principal) : ∀ pre : List Principal,
    genKeystoreOf cs (pre ++ post) n = Dist.bind (genKeystoreOf cs pre n) fun P1 =>
      Dist.bind (genKeystoreOf cs post n) fun P2 => Dist.pure (P1 ++ P2)
  | [] => by
      simp only [List.nil_append, genKeystoreOf, Dist.bind_pure_left_dist, Dist.bind_pure_right]
  | p :: pre => by
      show genKeystoreOf cs (p :: (pre ++ post)) n = _
      simp only [genKeystoreOf, genKeystoreOf_append cs n post pre, Dist.bind_assoc,
        Dist.bind_pure_left_dist, List.cons_append]

theorem gen_split (pre : List Principal) (p : Principal) (post : List Principal) :
    genKeystoreOf (pairCS ce sg) (pre ++ p :: post) n =
      Dist.bind (genKeystoreOf (pairCS ce sg) pre n) fun P1 => Dist.bind (ce.gen n) fun ke =>
        Dist.bind (sg.gen n) fun k => Dist.bind (genKeystoreOf (pairCS ce sg) post n) fun P2 =>
          Dist.pure (mkP P1 p ke k P2) := by
  simp only [genKeystoreOf_append, genKeystoreOf, pairCS, Dist.bind_assoc,
    Dist.bind_pure_left_dist, mkP]

/-- The ideal outcome determined by an outcome of the forger. -/
def phi (p : Principal)
    (y : (Keystore (PKe × PKs) (SKe × SKs) × (PKe × SKe) × PKs ×
      Keystore (PKe × PKs) (SKe × SKs) × Choice Msg Sig (PKe × PKs) (SKe × SKs) ×
      (Cfg Msg Sig (PKe × PKs) × IState Msg (PKe × PKs) (SKe × SKs))) ×
      (Option (PKs × SKs) × List Msg)) :
    Keystore (PKe × PKs) (SKe × SKs) × Choice Msg Sig (PKe × PKs) (SKe × SKs) ×
      (Cfg Msg Sig (PKe × PKs) × IState Msg (PKe × PKs) (SKe × SKs)) :=
  match y.2.1 with
  | some k => (mkP y.1.1 p y.1.2.1 k y.1.2.2.2.1, y.1.2.2.2.2.1, y.1.2.2.2.2.2)
  | none => ([], y.1.2.2.2.2.1, y.1.2.2.2.2.2)

/-- The coupling of the ideal experiment with the forger's run. -/
def FRel (pre : List Principal) (p : Principal)
    (x : Keystore (PKe × PKs) (SKe × SKs) × Choice Msg Sig (PKe × PKs) (SKe × SKs) ×
      (Cfg Msg Sig (PKe × PKs) × IState Msg (PKe × PKs) (SKe × SKs)))
    (y : (Keystore (PKe × PKs) (SKe × SKs) × (PKe × SKe) × PKs ×
      Keystore (PKe × PKs) (SKe × SKs) × Choice Msg Sig (PKe × PKs) (SKe × SKs) ×
      (Cfg Msg Sig (PKe × PKs) × IState Msg (PKe × PKs) (SKe × SKs))) ×
      (Option (PKs × SKs) × List Msg)) : Prop :=
  ∃ P1 ke k P2 ch r Qg, y = ((P1, ke, k.1, P2, ch, r), (some k, Qg)) ∧
    x = (mkP P1 p ke k P2, ch, r) ∧ P1.length = pre.length ∧ ∀ m ∈ Qg, m ∈ r.2.2.1

theorem idealTree_dummy (P1 P2 : Keystore (PKe × PKs) (SKe × SKs)) (p : Principal) (ke : PKe × SKe)
    (k : PKs × SKs) (ch : Choice Msg Sig (PKe × PKs) (SKe × SKs)) (b : Bool) :
    idealTree ce sg kc codec P0 j fuel (mkP P1 p ke (k.1, default) P2) ch b =
      idealTree ce sg kc codec P0 j fuel (mkP P1 p ke k P2) ch b := by
  have hpv : pubView (P0 ++ mkP P1 p ke (k.1, default) P2) = pubView (P0 ++ mkP P1 p ke k P2) := by
    simp [pubView, mkP]
  have hc : initCfg (Msg := Msg) (Sig := Sig) (P0 ++ mkP P1 p ke (k.1, default) P2) ch.1
        (if b then ch.2.2.1 else ch.2.1) =
      initCfg (P0 ++ mkP P1 p ke k P2) ch.1 (if b then ch.2.2.1 else ch.2.1) := by
    simp [initCfg, startLabel, clearanceLabel, minFormula, maxFormula, domPrins, privPrins, mkP,
      List.filter_cons]
  simp only [idealTree, hpv, hc]

variable {P0}

theorem forger_rel (pre : List Principal) (p : Principal) (post : List Principal) (b : Bool)
    (hp0 : p ∉ domPrins P0) (hp1 : p ∉ pre) :
    Rel (FRel pre p) (idealJoint ce sg kc codec n P0 m0 A j fuel (pre ++ p :: post) b)
      (lrun sg n (forgerPre ce sg kc codec n P0 m0 A j fuel pre p post b) (none, [])) := by
  simp only [idealJoint, gen_split, forgerPre, lrun, lrun_bind, Dist.bind_assoc,
    Dist.bind_pure_left_dist]
  refine Rel.same _ fun P1 hP1 => Rel.same _ fun ke _ => Rel.same _ fun k _ =>
    Rel.same _ fun P2 _ => ?_
  obtain ⟨hdom, -⟩ := genKeystoreOf_spec _ n pre P1 hP1
  have hp1' : ∀ e ∈ P1, e.1 ≠ p := fun e he h =>
    hp1 (hdom ▸ h ▸ List.mem_map_of_mem (·.1) he)
  have hpub : ((P0 ++ mkP P1 p ke (k.1, default) P2).map fun e => e.2.1) =
      (P0 ++ mkP P1 p ke k P2).map fun e => e.2.1 := by simp [mkP]
  rw [hpub]
  refine Rel.same _ fun ch _ => ?_
  rw [idealTree_dummy]
  refine Rel.bind (Rel.symm' (toSP_rel sg n (FJ k)
    (fun q t st s hJ => hF_rel ce sg kc n m0 ke k hp0 hp1' q t st s hJ)
    (idealTree ce sg kc codec P0 j fuel (mkP P1 p ke k P2) ch b) ([], [], 0) (some k, [])
    ([], [], 0) ⟨rfl, rfl, fun _ h => by cases h⟩)) fun x y hxy => ?_
  obtain ⟨⟨y1, y2⟩, yk, Qg⟩ := y
  obtain ⟨e1, e2, e3, e4⟩ := hxy
  simp only at e1 e2 e3 e4
  subst e2 e3
  obtain ⟨x1, x2⟩ := x
  simp only at e1; subst e1
  exact Rel.pure ⟨P1, ke, k, P2, ch, _, Qg, rfl, rfl, by rw [← hdom, List.length_map], e4⟩

end Forger


/-! ## The bound -/

theorem findSome?_some {α β : Type} {f : α → Option β} {b : β} : ∀ {l : List α},
    l.findSome? f = some b → ∃ a ∈ l, f a = some b
  | [], h => by cases h
  | a :: l, h => by
      simp only [List.findSome?] at h
      split at h
      · rename_i hb; cases h; exact ⟨a, List.mem_cons_self _ _, hb⟩
      · obtain ⟨a', h1, h2⟩ := findSome?_some h; exact ⟨a', List.mem_cons_of_mem _ h1, h2⟩

theorem findSome?_isSome_of_mem {α β : Type} {f : α → Option β} : ∀ {l : List α} {a : α},
    a ∈ l → (f a).isSome = true → (l.findSome? f).isSome = true
  | [], _, h, _ => by cases h
  | x :: l, a, h, hf => by
      simp only [List.findSome?]
      split
      · rfl
      · rename_i hx
        rcases List.mem_cons.mp h with rfl | h
        · rw [hx] at hf; cases hf
        · exact findSome?_isSome_of_mem h hf

theorem mem_getElem? {α : Type} {a : α} : ∀ {l : List α}, a ∈ l → ∃ i, i < l.length ∧ l[i]? = some a
  | [], h => by cases h
  | x :: l, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨0, Nat.succ_pos _, by simp⟩
      · obtain ⟨i, h1, h2⟩ := mem_getElem? h
        exact ⟨i + 1, Nat.succ_lt_succ h1, by simpa using h2⟩

theorem getElem?_append_cons {α : Type} (x : α) (r : List α) : ∀ l : List α,
    (l ++ x :: r)[l.length]? = some x
  | [] => by simp
  | _ :: l => by simpa using getElem?_append_cons x r l

theorem split_at {α : Type} [Inhabited α] : ∀ (l : List α) (i : Nat), i < l.length →
    l = l.take i ++ l.getD i default :: l.drop (i + 1) ∧ (l.take i).length = i
  | [], _, h => by cases h
  | x :: l, 0, _ => ⟨rfl, rfl⟩
  | x :: l, i + 1, h => by
      obtain ⟨h1, h2⟩ := split_at l i (Nat.lt_of_succ_lt_succ h)
      refine ⟨?_, by simp only [List.take, List.length_cons, h2]⟩
      show x :: l = x :: (l.take i ++ l.getD i default :: l.drop (i + 1))
      rw [← h1]

theorem mem_range_of_lt : ∀ {q i : Nat}, i < q → i ∈ List.range q
  | 0, _, h => by cases h
  | q + 1, i, h => by
      rw [list_range_succ, List.mem_append]
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
      · exact Or.inl (mem_range_of_lt h)
      · exact Or.inr (by simp [h])

theorem distinct_mid {p : Principal} {l2 : List Principal} : ∀ {l1 : List Principal},
    Distinct (l1 ++ p :: l2) → p ∉ l1
  | [], _, h => by cases h
  | a :: l1, hd, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact hd.1 (List.mem_append_right _ (List.mem_cons_self _ _))
      · exact distinct_mid hd.2 h

theorem one_le_sum {ι : Type} (g : ι → Frac) {i : ι} : ∀ {L : List ι}, i ∈ L → Frac.one ≤ g i →
    Frac.one ≤ Frac.sum (L.map g)
  | [], h, _ => by cases h
  | x :: L, h, hg => by
      simp only [List.map_cons, Frac.sum_cons]
      rcases List.mem_cons.mp h with rfl | h
      · exact Frac.le_trans hg Frac.le_add_left
      · exact Frac.le_trans (one_le_sum g h hg) (by rw [Frac.add_comm]; exact Frac.le_add_left)

section Bound
variable [DecidableEq Msg] [Inhabited SKs] (ce : Cryptosystem Msg Msg Sig PKe SKe)
  (sg : Cryptosystem Msg Msg Sig PKs SKs) (kc : KCodec Msg (PKe × PKs) (SKe × SKs))
  (codec : Codec Msg Sig) (n : Nat) (P0 : Keystore (PKe × PKs) (SKe × SKs)) (m0 : Msg)
  (A : Adversary Msg Sig (PKe × PKs) (SKe × SKs)) (j fuel : Nat)

/-- The store ends with an entry forged under the key of the honest
    principal at position `i`. -/
def forgedAt (i : Nat)
    (x : Keystore (PKe × PKs) (SKe × SKs) × Choice Msg Sig (PKe × PKs) (SKe × SKs) ×
      (Cfg Msg Sig (PKe × PKs) × IState Msg (PKe × PKs) (SKe × SKs))) : Bool :=
  match x.1[i]? with
  | some e => (extract sg kc P0 e.1 e.2.1 x.2.2).isSome
  | none => false

variable {P0}

/-- One honest principal: the probability of an entry forged under
    its key is at most the EUF-CMA advantage of its forger. -/
theorem forgedAt_le_euf (pre : List Principal) (p : Principal) (post : List Principal) (b : Bool)
    (hp0 : p ∉ domPrins P0) (hp1 : p ∉ pre) (i : Nat) (hi : pre.length = i) :
    Dist.prob (Dist.bind (idealJoint ce sg kc codec n P0 m0 A j fuel (pre ++ p :: post) b) fun x =>
        Dist.pure (forgedAt sg kc P0 i x)) (fun b => b) ≤
      eufAdv sg n (forger ce sg kc codec n P0 m0 A j fuel pre p post b) := by
  refine Frac.le_trans ?_ (Frac.le_of_equiv (Frac.equiv_symm (eufAdv_lazy sg n _)))
  unfold forger
  rw [lrun_bind, Dist.bind_assoc]
  refine Rel.le (forger_rel ce sg kc codec n m0 A j fuel pre p post b hp0 hp1) (phi p)
    (fun x y hxy => ?_) fun x y hxy => ?_
  · obtain ⟨P1, ke, k, P2, ch, r, Qg, rfl, rfl, -, -⟩ := hxy; rfl
  · obtain ⟨P1, ke, k, P2, ch, r, Qg, rfl, rfl, hlen, hQ⟩ := hxy
    simp only [lrun, Dist.bind_pure_left_dist, fin, forgedAt, mkP, ← hi, ← hlen,
      getElem?_append_cons]
    cases hex : extract sg kc P0 p (ke.1, k.1) r with
    | none => exact Frac.zero_le _
    | some ms =>
        obtain ⟨m, s⟩ := ms
        obtain ⟨a, -, ha⟩ := findSome?_some hex
        have hwin : eufWin sg k.1 (some (m, s)) Qg = true := by
          cases a with
          | skip => cases ha
          | putBits _ _ _ => cases ha
          | putCK c pk ws sg' =>
              cases sg' with
              | none => cases ha
              | some s' =>
                  simp only [forgedFor] at ha
                  split at ha
                  · rename_i hc
                    cases ha
                    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
                    simp only [eufWin, hc.1.2, Bool.true_and, decide_eq_true_eq]
                    exact fun h => hc.2 (hQ _ h)
                  · cases ha
        rw [hwin]; exact Frac.le_refl _

/-- A forged entry is forged under the key of some honest principal. -/
theorem forged_some
    (x : Keystore (PKe × PKs) (SKe × SKs) × Choice Msg Sig (PKe × PKs) (SKe × SKs) ×
      (Cfg Msg Sig (PKe × PKs) × IState Msg (PKe × PKs) (SKe × SKs)))
    (h : hasForged (pairCS ce sg) kc P0 x.1 x.2.2 = true) :
    ∃ i, i < x.1.length ∧ forgedAt sg kc P0 i x = true := by
  obtain ⟨P', ch, r⟩ := x
  simp only [hasForged, List.any_eq_true] at h
  obtain ⟨a, ha, hf⟩ := h
  cases a with
  | skip => cases hf
  | putBits _ _ _ => cases hf
  | putCK c pk ws sg' =>
      cases sg' with
      | none => cases hf
      | some s =>
          simp only [forged, verifies, Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not] at hf
          obtain ⟨⟨hprot, e', he', hc, hv⟩, hQ⟩ := hf
          simp only [pubView, List.mem_map] at he'
          obtain ⟨e, he, rfl⟩ := he'
          have heP : e ∈ P' := by
            rcases List.mem_append.mp he with h0 | h0
            · exfalso
              simp only [protectedCat, List.all_eq_true] at hprot
              have h1 := hprot e.1 (by simpa using hc)
              have h2 : e.1 ∈ domPrins P0 := List.mem_map_of_mem Prod.fst h0
              simp [h2] at h1
            · exact h0
          obtain ⟨i, hi, hie⟩ := mem_getElem? heP
          refine ⟨i, hi, ?_⟩
          simp only [forgedAt, hie, extract]
          refine findSome?_isSome_of_mem ha ?_
          have hv' : sg.verify e.2.1.2 (kc.encCK (c, pk, ws)) s = true := hv
          have hc' : c.contains e.1 = true := hc
          have hQ' : decide (kc.encCK (c, pk, ws) ∈ r.2.2.1) = false := by simpa using hQ
          simp only [forgedFor, hprot, hc', hv', hQ', Bool.and_self, Bool.not_false, if_true,
            Option.isSome]

/-- The forger for the honest principal at position `i` of `ps`. -/
def forgerAt (ps : List Principal) (i : Nat) (b : Bool) : SP PKs Msg Sig (Option (Msg × Sig)) :=
  forger ce sg kc codec n P0 m0 A j fuel (ps.take i) (ps.getD i default) (ps.drop (i + 1)) b

/-- **Forged category-key entries reduce to EUF-CMA.**  In the ideal
    experiment, the probability that the store ends with a forged
    category-key entry is at most the sum over the honest principals of
    the EUF-CMA advantages, against `sg`, of their forgers. -/
theorem forged_le_euf (ps : List Principal) (b : Bool) (hdisj : ∀ p ∈ ps, p ∉ domPrins P0)
    (hdist : Distinct ps) :
    Dist.prob (ctaForged (pairCS ce sg) kc codec P0 A ps j fuel n m0 0 b) (fun b => b) ≤
      Frac.sum ((List.range ps.length).map fun i =>
        eufAdv sg n (forgerAt ce sg kc codec n (P0 := P0) m0 A j fuel ps i b)) := by
  unfold ctaForged
  rw [ctaIdealWith_joint]
  refine Frac.le_trans (prob_bind_le_sum (fun i x => Dist.pure (forgedAt sg kc P0 i x))
    (List.range ps.length) fun x hx => ?_) (Frac.sum_le_sum fun i hi => ?_)
  · have hlen : x.1.length = ps.length := by
      obtain ⟨P', hP', hx⟩ := (mem_bind_fst _ _ _).mp hx
      obtain ⟨ch, _, hx⟩ := (mem_bind_fst _ _ _).mp hx
      obtain ⟨r, _, hx⟩ := (mem_bind_fst _ _ _).mp hx
      have : x = (P', ch, r) := by simpa [Dist.pure] using hx
      subst this
      rw [← (genKeystoreOf_spec _ n ps P' hP').1, List.length_map]
    show Dist.prob (Dist.pure (hasForged (pairCS ce sg) kc P0 x.1 x.2.2)) (fun b => b) ≤ _
    cases hf : hasForged (pairCS ce sg) kc P0 x.1 x.2.2 with
    | false => exact Frac.zero_le _
    | true =>
        obtain ⟨i, hi, hfi⟩ := forged_some ce sg kc x hf
        exact one_le_sum (fun i => Dist.prob (Dist.pure (forgedAt sg kc P0 i x)) fun b => b)
          (mem_range_of_lt (hlen ▸ hi))
          (by show Frac.one ≤ Dist.prob (Dist.pure (forgedAt sg kc P0 i x)) fun b => b
              rw [hfi]; exact Frac.le_refl _)
  · obtain ⟨e, hl⟩ := split_at ps i (mem_range_lt hi)
    have hmem : ps.getD i default ∈ ps := by
      have : ps.getD i default ∈ ps.take i ++ ps.getD i default :: ps.drop (i + 1) :=
        List.mem_append_right _ (List.mem_cons_self _ _)
      rw [← e] at this; exact this
    have hd : Distinct (ps.take i ++ ps.getD i default :: ps.drop (i + 1)) := by
      rw [← e]; exact hdist
    have h := forgedAt_le_euf ce sg kc codec n m0 A j fuel (ps.take i) (ps.getD i default)
      (ps.drop (i + 1)) b (hdisj _ hmem) (distinct_mid hd) i hl
    rw [← e] at h
    exact h

/-- **Theorem 5.3, first part.**  The CTA advantage is at most the
    advantage in the ideal experiment (no private decryption key of an
    honest principal is used, forged entries are rejected) plus the EUF-CMA advantages of the forgers
    for the honest principals, in both experiments. -/
theorem cta_le_ideal_euf (ps : List Principal)
    (hcorr : ∀ pk sk, (pk, sk) ∈ ((pairCS ce sg).gen n).map Prod.fst → ∀ m c,
      c ∈ ((pairCS ce sg).enc pk m).map Prod.fst → (pairCS ce sg).dec sk c = m)
    (hdisj : ∀ p ∈ ps, p ∉ domPrins P0) (hdist : Distinct ps)
    (hpriv : ∀ e ∈ P0, e.2.2.isSome = true) (hcs : CSSub (pairCS ce sg)) (hA : A.Sub P0) :
    ctaAdv (pairCS ce sg) kc codec P0 A ps j fuel n ≤
      Frac.add
        (Frac.absDiff (Dist.prob (ctaIdeal (pairCS ce sg) kc codec P0 A ps j fuel n m0 0 false) id)
          (Dist.prob (ctaIdeal (pairCS ce sg) kc codec P0 A ps j fuel n m0 0 true) id))
        (Frac.add
          (Frac.sum ((List.range ps.length).map fun i =>
            eufAdv sg n (forgerAt ce sg kc codec n (P0 := P0) m0 A j fuel ps i false)))
          (Frac.sum ((List.range ps.length).map fun i =>
            eufAdv sg n (forgerAt ce sg kc codec n (P0 := P0) m0 A j fuel ps i true)))) :=
  Frac.le_trans
    (cta_le_ideal codec j fuel m0 (honestOK_gen _ n P0 ps hcorr hdisj hdist hpriv) hcs hA)
    (Frac.add_le_add (Frac.le_refl _)
      (Frac.add_le_add (forged_le_euf ce sg kc codec n m0 A j fuel ps false hdisj hdist)
        (forged_le_euf ce sg kc codec n m0 A j fuel ps true hdisj hdist)))

end Bound

end Store

#print axioms Store.forged_le_euf
#print axioms Store.cta_le_ideal_euf
