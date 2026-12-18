import KIdeal

/-! # Real runs and ideal runs agree until a forgery

The first game hop of Theorem 5.3 over the store model of `KStore.lean`:
a run against the real key module under the real policy and a run
against the ideal key module (without fake wrappings) under the ideal
policy are coupled as long as the ideal run does not freeze.

* `initCK_rel`, `serialize_rel`, `fetchVal_eq`, `realStep_rel`: the
  coupling, layer by layer, preserving the invariant `Inv`;
* `real_le_ideal`, `ideal_le_real`: acceptance probabilities differ by
  at most the probability that the ideal run ends with a forged
  category-key entry in the store (`hasForged`). -/

namespace KStore
open OP GP

variable {Msg Sig PK SK : Type}

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)} {a : α} {b : β},
    l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by cases h
  | (k, v) :: l, a, b, h => by
      simp only [List.lookup] at h
      split at h
      · rename_i hk; cases h; rw [eq_of_beq hk]; exact List.mem_cons_self _ _
      · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem lookup_isSome_of_mem {α β : Type} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)} {a : α}
    {b : β}, (a, b) ∈ l → ∃ b', l.lookup a = some b'
  | [], _, _, h => by cases h
  | (k, v) :: l, a, b, h => by
      simp only [List.lookup]
      split
      · exact ⟨v, rfl⟩
      · rename_i hk
        rcases List.mem_cons.mp h with h | h
        · cases h; simp at hk
        · exact lookup_isSome_of_mem h

theorem getElem?_append_some {α : Type} {x : α} {l' : List α} : ∀ {l : List α} {i : Nat},
    l[i]? = some x → (l ++ l')[i]? = some x
  | [], _, h => by cases h
  | a :: l, 0, h => by simpa using h
  | a :: l, i + 1, h => by
      simp only [List.cons_append, List.getElem?_cons_succ] at h ⊢
      exact getElem?_append_some h

theorem getElem?_length_append {α : Type} (x : α) (l : List α) : (l ++ [x])[l.length]? = some x := by
  simp

theorem any_false_of {α : Type} {p : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = false) →
    l.any p = false
  | [], _ => rfl
  | a :: l, h => by
      simp only [List.any_cons, Bool.or_eq_false_iff]
      exact ⟨h a (List.mem_cons_self _ _), any_false_of fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

section Hop
variable [DecidableEq Msg] (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK)
  (codec : Codec Msg Sig) (n : Nat) (P0 P' : Keystore PK SK) (m0 : Msg)

/-- What `wrapAll` returns: wrappings of the key behind the handle
    under the principals' public keys, one for each principal that has
    a public key. -/
def WrapPost (T : Tbl PK SK) (i : Nat) (ps : List Principal) (ws : List (Principal × Msg)) :
    Prop :=
  (∀ p w, (p, w) ∈ ws → ∃ e pe, T[i]? = some e ∧ (P0 ++ P').lookup p = some pe ∧
    w ∈ (cs.enc pe.1 (kc.encSK e.2.2)).map Prod.fst) ∧
  (∀ p ∈ ps, T[i]?.isSome = true → ((P0 ++ P').lookup p).isSome = true → ∃ w, (p, w) ∈ ws)

theorem wrapAll_rel (s : IState Msg PK SK) (hc : s.2.2 = 0) (i : Nat) : ∀ ps : List Principal,
    Rel (fun x y => x.1 = y.1 ∧ x.2 = s.1 ∧ y.2 = s ∧ WrapPost cs kc P0 P' s.1 i ps x.1)
      (run (hReal cs kc n (P0 ++ P')) (wrapAll (Sig := Sig) i ps) s.1)
      (run (hIdeal cs kc n P0 P' m0) (wrapAll i ps) s)
  | [] => Rel.pure ⟨rfl, rfl, rfl, ⟨fun _ _ h => (by cases h), fun _ h => (by cases h)⟩⟩
  | p :: rest => by
      have ih := wrapAll_rel s hc i rest
      simp only [wrapAll, run_ask, run_bind, run_ret, hReal, hIdeal]
      cases hT : s.1[i]? with
      | none =>
          simp only [Dist.bind_pure_left_dist]
          refine Rel.bind ih fun x y hxy => Rel.pure ⟨hxy.1, hxy.2.1, hxy.2.2.1, ⟨?_, ?_⟩⟩
          · exact hxy.2.2.2.1
          · intro q _ hq; rw [hT] at hq; cases hq
      | some e =>
          cases hL : (P0 ++ P').lookup p with
          | none =>
              simp only [Dist.bind_pure_left_dist]
              refine Rel.bind ih fun x y hxy => Rel.pure ⟨hxy.1, hxy.2.1, hxy.2.2.1, ⟨?_, ?_⟩⟩
              · exact hxy.2.2.2.1
              · intro q hq h1 h2
                rcases List.mem_cons.mp hq with rfl | hq
                · rw [hL] at h2; cases h2
                · exact hxy.2.2.2.2 q hq h1 h2
          | some pe =>
              simp only [hc, Nat.lt_irrefl, decide_False, Bool.and_false, Bool.false_eq_true,
                if_false, Dist.bind_assoc, Dist.bind_pure_left_dist]
              refine Rel.same _ fun c hcm => Rel.bind ih fun x y hxy =>
                Rel.pure ⟨by rw [hxy.1], hxy.2.1, hxy.2.2.1, ⟨?_, ?_⟩⟩
              · intro q w hq
                rcases List.mem_cons.mp hq with hq | hq
                · cases hq; exact ⟨e, pe, hT, hL, hcm⟩
                · exact hxy.2.2.2.1 q w hq
              · intro q hq h1 h2
                rcases List.mem_cons.mp hq with rfl | hq
                · exact ⟨c, List.mem_cons_self _ _⟩
                · obtain ⟨w, hw⟩ := hxy.2.2.2.2 q hq h1 h2
                  exact ⟨w, List.mem_cons_of_mem _ hw⟩

/-- What `create_ck` returns and does to the ideal key module. -/
def CreatePost (cl : Clause) (s : IState Msg PK SK)
    (r : PK × Nat × List (Principal × Msg) × Option Sig) (s' : IState Msg PK SK) : Prop :=
  ∃ k : PK × SK, s'.1 = s.1 ++ [(cl, k)] ∧ r.1 = k.1 ∧ r.2.1 = s.1.length ∧ s'.2.2 = 0 ∧
    WrapPost cs kc P0 P' (s.1 ++ [(cl, k)]) s.1.length (members (pubView (P0 ++ P')) cl) r.2.2.1 ∧
    (s'.2.1 = s.2.1 ∨ s'.2.1 = s.2.1 ++ [kc.encCK (cl, r.1, r.2.2.1)]) ∧
    (r.2.2.2.isSome = true → s'.2.1 = s.2.1 ++ [kc.encCK (cl, r.1, r.2.2.1)])

theorem createCK_rel (s : IState Msg PK SK) (hc : s.2.2 = 0) (cl : Clause) :
    Rel (fun x y => x.1 = y.1 ∧ x.2 = y.2.1 ∧ CreatePost cs kc P0 P' cl s x.1 y.2)
      (run (hReal cs kc n (P0 ++ P')) (createCK (Sig := Sig) kc (pubView (P0 ++ P')) cl) s.1)
      (run (hIdeal cs kc n P0 P' m0) (createCK kc (pubView (P0 ++ P')) cl) s) := by
  simp only [createCK, run_ask, run_bind, hReal, hIdeal, Dist.bind_assoc,
    Dist.bind_pure_left_dist]
  refine Rel.same _ fun k _ =>
    Rel.bind (wrapAll_rel cs kc n P0 P' m0 (s.1 ++ [(cl, k)], s.2) hc _ _) fun x y hxy => ?_
  obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
  obtain ⟨h1, h2, h3, h4⟩ := hxy
  simp only at h1 h2 h3 h4
  subst h1 h2 h3
  cases signer (pubView (P0 ++ P')) cl with
  | none =>
      exact Rel.pure ⟨rfl, rfl, k, rfl, rfl, rfl, hc, h4, Or.inl rfl, fun h => by cases h⟩
  | some p =>
      simp only [run_ask, run_ret, hReal, hIdeal]
      cases hL : (P0 ++ P').lookup p with
      | none =>
          simp only [Dist.bind_pure_left_dist]
          exact Rel.pure ⟨rfl, rfl, k, rfl, rfl, rfl, hc, h4, Or.inl rfl, fun h => by cases h⟩
      | some pe =>
          obtain ⟨pk, o⟩ := pe
          cases o with
          | none =>
              simp only [Dist.bind_pure_left_dist]
              exact Rel.pure ⟨rfl, rfl, k, rfl, rfl, rfl, hc, h4, Or.inl rfl, fun h => by cases h⟩
          | some sk =>
              simp only [Dist.bind_assoc, Dist.bind_pure_left_dist]
              exact Rel.same _ fun sg _ =>
                Rel.pure ⟨rfl, rfl, k, rfl, rfl, rfl, hc, h4, Or.inr rfl, fun _ => rfl⟩

variable {cs kc P0 P'}

theorem TokRel.mono {T : Tbl PK SK} {t t' : Tok PK SK} (h : TokRel T t t') (T2 : Tbl PK SK) :
    TokRel (T ++ T2) t t' := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with h2 | ⟨sk, i, e, h1, h2, h3, h4⟩
  · exact Or.inl h2
  · exact Or.inr ⟨sk, i, e, h1, h2, getElem?_append_some h3, h4⟩

theorem forged_mono {Q Q' : List Msg} (hsub : ∀ m ∈ Q, m ∈ Q') (i : Interaction Msg Sig PK)
    (h : forged cs kc (domPrins P0) (pubView (P0 ++ P')) Q i = false) :
    forged cs kc (domPrins P0) (pubView (P0 ++ P')) Q' i = false := by
  cases i with
  | skip => rfl
  | putBits _ _ _ => rfl
  | putCK c pk ws sg =>
      cases sg with
      | none => rfl
      | some sg =>
          simp only [forged, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at h ⊢
          rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (hsub _ h)

/-- `create_ck` preserves the invariant. -/
theorem Inv.create (hok : HonestOK cs P0 P') {log : Log Msg} {h : Hist Msg Sig PK}
    {s s' : IState Msg PK SK} (hI : Inv cs kc P0 P' log h s) {cl : Clause}
    {r : PK × Nat × List (Principal × Msg) × Option Sig} (hp : CreatePost cs kc P0 P' cl s r s') :
    Inv cs kc P0 P' (log ++ [(kc.encCK (cl, r.1, r.2.2.1), r.2.1)])
      (h ++ [.putCK cl r.1 r.2.2.1 r.2.2.2]) s' := by
  obtain ⟨k, hT, hr1, hr2, hc, hw, hQ, hsg⟩ := hp
  have hsub : ∀ m ∈ s.2.1, m ∈ s'.2.1 := by
    intro m hm
    rcases hQ with hQ | hQ <;> rw [hQ]
    · exact hm
    · exact List.mem_append_left _ hm
  refine ⟨hc, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨c, pk, ws, sk, h1, h2, h3⟩ := hI.logOK e he
      exact ⟨c, pk, ws, sk, h1, by rw [hT]; exact getElem?_append_some h2, h3⟩
    · have he' : e = (kc.encCK (cl, r.1, r.2.2.1), r.2.1) := by simpa using he
      subst he'
      refine ⟨cl, r.1, r.2.2.1, k.2, rfl, ?_, ?_⟩
      · rw [hT, hr2, hr1]; exact getElem?_length_append _ _
      · intro hprot p pkp skp hf
        obtain ⟨hmem, hpred⟩ := find?_some_mem hf
        have hcl : cl.contains p = true := by simpa using hpred
        have hP' : (p, (pkp, some skp)) ∈ P' := by
          rcases List.mem_append.mp hmem with h0 | h0
          · exfalso
            simp only [protectedCat, List.all_eq_true] at hprot
            have h1 := hprot p (by simpa using hcl)
            have h2 : p ∈ domPrins P0 := List.mem_map.mpr ⟨_, h0, rfl⟩
            simp [h2] at h1
          · exact h0
        have hlk := hok.look _ hP'
        have hm : p ∈ members (pubView (P0 ++ P')) cl :=
          List.mem_map.mpr ⟨(p, (pkp, true)), List.mem_filter.mpr
            ⟨List.mem_map.mpr ⟨(p, (pkp, some skp)), hmem, rfl⟩, hcl⟩, rfl⟩
        obtain ⟨w, hw'⟩ := hw.2 p hm (by rw [getElem?_length_append]; rfl) (by rw [hlk]; rfl)
        obtain ⟨w2, hw2⟩ := lookup_isSome_of_mem hw'
        obtain ⟨e, pe, he1, he2, he3⟩ := hw.1 p w2 (lookup_mem hw2)
        rw [getElem?_length_append] at he1; cases he1
        rw [hlk] at he2; cases he2
        obtain ⟨sk', hsk', hcorr⟩ := hok.corr _ hP'
        cases hsk'
        exact ⟨w2, hw2, by rw [hcorr _ _ he3, kc.decSK_encSK]⟩
  · intro m hm
    rcases hQ with hQ | hQ <;> rw [hQ] at hm
    · obtain ⟨e, he, h1⟩ := hI.signed m hm; exact ⟨e, List.mem_append_left _ he, h1⟩
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨e, he, h1⟩ := hI.signed m hm; exact ⟨e, List.mem_append_left _ he, h1⟩
      · have hm' : m = kc.encCK (cl, r.1, r.2.2.1) := by simpa using hm
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hm'.symm⟩
  · apply any_false_of
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact forged_mono hsub i (any_false_mem hI.nof i hi)
    · have hi' : i = .putCK cl r.1 r.2.2.1 r.2.2.2 := by simpa using hi
      subst hi'
      cases hsig : r.2.2.2 with
      | none => rfl
      | some sg =>
          have := hsg (by rw [hsig]; rfl)
          simp [forged, this]

/-- **`initialize_ck`, real and ideal**: tokens for the same key, the
    same log and entries, the invariant is preserved. -/
theorem initCK_rel (hok : HonestOK cs P0 P') {log : Log Msg} {h : Hist Msg Sig PK}
    {s : IState Msg PK SK} (hI : Inv cs kc P0 P' log h s) (cl : Clause) :
    Rel (fun x y => TokRel y.2.1 x.1.1 y.1.1 ∧ x.1.2 = y.1.2 ∧ x.2 = y.2.1 ∧
        Inv cs kc P0 P' x.1.2.1 (h ++ x.1.2.2) y.2 ∧ ∃ T2, y.2.1 = s.1 ++ T2)
      (run (hReal cs kc n (P0 ++ P'))
        (initCK (ksReal cs kc (P0 ++ P')) kc (pubView (P0 ++ P')) log h cl) s.1)
      (run (hIdeal cs kc n P0 P' m0)
        (initCK (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))) kc (pubView (P0 ++ P'))
          log h cl) s) := by
  unfold initCK
  simp only [ksReal, ksIdeal]
  rcases fetch_rel hok hI cl with ⟨h1, h2⟩ | ⟨t, t', h1, h2, h3⟩
  · simp only [h1, h2, run_bind, run_ret]
    refine Rel.bind (createCK_rel cs kc n P0 P' m0 s hI.cnt cl) fun x y hxy => ?_
    obtain ⟨⟨r1, r2, r3, r4⟩, x2⟩ := x; obtain ⟨y1, y2⟩ := y
    obtain ⟨e1, e2, hp⟩ := hxy
    simp only at e1 e2
    subst e1 e2
    obtain ⟨k, hk⟩ := id hp
    exact Rel.pure ⟨⟨rfl, Or.inl rfl⟩, rfl, rfl, hI.create hok hp, [(cl, k)], hk.1⟩
  · simp only [h1, h2, run_ret]
    exact Rel.pure ⟨h3, rfl, rfl, by simpa using hI, [], by simp⟩

/-- Pointwise `TokRel`. -/
inductive ToksRel (T : Tbl PK SK) : List (Tok PK SK) → List (Tok PK SK) → Prop
  | nil : ToksRel T [] []
  | cons {t t' : Tok PK SK} {ts ts' : List (Tok PK SK)} :
      TokRel T t t' → ToksRel T ts ts' → ToksRel T (t :: ts) (t' :: ts')

theorem ToksRel.mono {T : Tbl PK SK} {ts ts' : List (Tok PK SK)} (h : ToksRel T ts ts')
    (T2 : Tbl PK SK) : ToksRel (T ++ T2) ts ts' := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (h1.mono T2) ih

/-- `initialize_ck` for a formula, real and ideal. -/
theorem initCKs_rel (hok : HonestOK cs P0 P') : ∀ (cls : List Clause) {log : Log Msg}
    {h : Hist Msg Sig PK} {s : IState Msg PK SK}, Inv cs kc P0 P' log h s →
    Rel (fun x y => ToksRel y.2.1 x.1.1 y.1.1 ∧ x.1.2 = y.1.2 ∧ x.2 = y.2.1 ∧
        Inv cs kc P0 P' x.1.2.1 (h ++ x.1.2.2) y.2 ∧ ∃ T2, y.2.1 = s.1 ++ T2)
      (run (hReal cs kc n (P0 ++ P'))
        (initCKs (ksReal cs kc (P0 ++ P')) kc (pubView (P0 ++ P')) log h cls) s.1)
      (run (hIdeal cs kc n P0 P' m0)
        (initCKs (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))) kc (pubView (P0 ++ P'))
          log h cls) s)
  | [], log, h, s, hI => Rel.pure ⟨.nil, rfl, rfl, by simpa using hI, [], by simp⟩
  | cl :: rest, log, h, s, hI => by
      simp only [initCKs, run_bind, run_ret]
      refine Rel.bind (initCK_rel n m0 hok hI cl) fun x y hxy => ?_
      obtain ⟨⟨t, lg, ext⟩, x2⟩ := x; obtain ⟨⟨t', lg', ext'⟩, y2⟩ := y
      obtain ⟨h1, h2, h3, h4, T2, h5⟩ := hxy
      simp only [Prod.mk.injEq] at h1 h2 h3 h4 h5
      obtain ⟨rfl, rfl⟩ := h2; subst h3
      refine Rel.bind (initCKs_rel hok rest h4) fun x y hxy => ?_
      obtain ⟨⟨ts, lg2, ext2⟩, x3⟩ := x; obtain ⟨⟨ts', lg2', ext2'⟩, y3⟩ := y
      obtain ⟨g1, g2, g3, g4, T3, g5⟩ := hxy
      simp only [Prod.mk.injEq] at g1 g2 g3 g4 g5
      obtain ⟨rfl, rfl⟩ := g2; subst g3
      exact Rel.pure ⟨.cons (by rw [g5]; exact h1.mono T3) g1, rfl, rfl,
        by rw [← List.append_assoc]; exact g4, T2 ++ T3, by rw [g5, h5, List.append_assoc]⟩

/-- Signing with related tokens. -/
theorem signT_rel (s : IState Msg PK SK) (m : Msg) {ts ts' : List (Tok PK SK)}
    (h : ToksRel s.1 ts ts') :
    Rel (fun x y => x.1 = y.1 ∧ x.2 = s.1 ∧ y.2 = s)
      (run (hReal cs kc n (P0 ++ P')) (signT cs ts m) s.1)
      (run (hIdeal cs kc n P0 P' m0) (signT cs ts' m) s) := by
  induction h with
  | nil => exact Rel.pure ⟨rfl, rfl, rfl⟩
  | @cons t t' ts ts' ht _ ih =>
      obtain ⟨t1, t2⟩ := t; obtain ⟨t1', t2'⟩ := t'
      obtain ⟨e1, e2⟩ := ht
      simp only at e1 e2
      subst e1
      simp only [signT, run_bind, run_ret]
      have tail : ∀ sg : Sig, Rel (fun x y => x.1 = y.1 ∧ x.2 = s.1 ∧ y.2 = s)
          (Dist.bind (run (hReal cs kc n (P0 ++ P')) (signT cs ts m) s.1) fun r =>
            Dist.pure (sg :: r.1, r.2))
          (Dist.bind (run (hIdeal cs kc n P0 P' m0) (signT cs ts' m) s) fun r =>
            Dist.pure (sg :: r.1, r.2)) := fun sg =>
        Rel.bind ih fun x y hxy => Rel.pure ⟨by rw [hxy.1], hxy.2.1, hxy.2.2⟩
      rcases e2 with e2 | ⟨sk, i, e, e2, e3, e4, e5⟩
      · subst e2
        cases t2 with
        | inl sk =>
            simp only [run_samp, run_ret, Dist.bind_assoc, Dist.bind_pure_left_dist]
            exact Rel.same _ fun sg _ => tail sg
        | inr i =>
            simp only [run_ask, run_ret, hReal, hIdeal]
            cases s.1[i]? with
            | none => exact Rel.nil
            | some e =>
                simp only [Dist.bind_assoc, Dist.bind_pure_left_dist]
                exact Rel.same _ fun sg _ => tail sg
      · subst e2 e3 e5
        simp only [run_samp, run_ask, run_ret, hIdeal, e4, Dist.bind_assoc,
          Dist.bind_pure_left_dist]
        exact Rel.same _ fun sg _ => tail sg

theorem encT_eq {T : Tbl PK SK} {ts ts' : List (Tok PK SK)} (h : ToksRel T ts ts') :
    ∀ m : Msg, encT (Sig := Sig) cs ts m = encT cs ts' m := by
  induction h with
  | nil => intro m; rfl
  | cons ht _ ih => intro m; simp only [encT, ht.1]; congr 1; funext c; exact ih c

theorem encT_rel (s : IState Msg PK SK) : ∀ (ts : List (Tok PK SK)) (m : Msg),
    Rel (fun x y => x.1 = y.1 ∧ x.2 = s.1 ∧ y.2 = s)
      (run (hReal cs kc n (P0 ++ P')) (encT cs ts m) s.1)
      (run (hIdeal cs kc n P0 P' m0) (encT cs ts m) s)
  | [], _ => Rel.pure ⟨rfl, rfl, rfl⟩
  | _ :: ts, _ => Rel.same _ fun c _ => encT_rel s ts c

/-- **`serialize`, real and ideal**: the same bitstring, log and
    entries; the invariant is preserved. -/
theorem serialize_rel (hok : HonestOK cs P0 P') {log : Log Msg} {h : Hist Msg Sig PK}
    {s : IState Msg PK SK} (hI : Inv cs kc P0 P' log h s) (l : Label) (x : Val × Val × Nat) :
    Rel (fun a b => a.1 = b.1 ∧ a.2 = b.2.1 ∧ Inv cs kc P0 P' a.1.2.1 (h ++ a.1.2.2) b.2)
      (run (hReal cs kc n (P0 ++ P'))
        (serialize (ksReal cs kc (P0 ++ P')) cs kc codec (pubView (P0 ++ P')) log h l x) s.1)
      (run (hIdeal cs kc n P0 P' m0)
        (serialize (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))) cs kc codec
          (pubView (P0 ++ P')) log h l x) s) := by
  simp only [serialize, run_bind, run_ret]
  refine Rel.bind (initCKs_rel n m0 hok l.I hI) fun a b hab => ?_
  obtain ⟨⟨ts, lg, ext⟩, a2⟩ := a; obtain ⟨⟨ts', lg', ext'⟩, b2⟩ := b
  obtain ⟨h1, h2, h3, h4, -⟩ := hab
  simp only [Prod.mk.injEq] at h1 h2 h3 h4
  obtain ⟨rfl, rfl⟩ := h2; subst h3
  refine Rel.bind (signT_rel n m0 b2 _ h1) fun a b hab => ?_
  obtain ⟨sg, a3⟩ := a; obtain ⟨sg', b3⟩ := b
  obtain ⟨e1, e2, e3⟩ := hab
  simp only at e1 e2 e3
  subst e1 e2 e3
  refine Rel.bind (initCKs_rel n m0 hok l.C h4) fun a b hab => ?_
  obtain ⟨⟨us, lg2, ext2⟩, a4⟩ := a; obtain ⟨⟨us', lg2', ext2'⟩, b4⟩ := b
  obtain ⟨g1, g2, g3, g4, -⟩ := hab
  simp only [Prod.mk.injEq] at g1 g2 g3 g4
  obtain ⟨rfl, rfl⟩ := g2; subst g3
  rw [encT_eq g1]
  refine Rel.bind (encT_rel n m0 b4 _ _) fun a b hab => ?_
  obtain ⟨c, a5⟩ := a; obtain ⟨c', b5⟩ := b
  obtain ⟨e1, e2, e3⟩ := hab
  simp only at e1 e2 e3
  subst e1 e2 e3
  exact Rel.pure ⟨rfl, rfl, by rw [← List.append_assoc]; exact g4⟩

/-! ### Fetching -/

theorem fetchCKs_rel (hok : HonestOK cs P0 P') {log : Log Msg} {h : Hist Msg Sig PK}
    {s : IState Msg PK SK} (hI : Inv cs kc P0 P' log h s) : ∀ cls : List Clause,
    (fetchCKs (ksReal cs kc (P0 ++ P')) log h cls = none ∧
      fetchCKs (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))) log h cls = none) ∨
    ∃ ts ts', fetchCKs (ksReal cs kc (P0 ++ P')) log h cls = some ts ∧
      fetchCKs (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))) log h cls = some ts' ∧
      ToksRel s.1 ts ts'
  | [] => Or.inr ⟨[], [], rfl, rfl, .nil⟩
  | cl :: rest => by
      have ih := fetchCKs_rel hok hI rest
      have hf : ((ksReal cs kc (P0 ++ P')).fetch log h cl = none ∧
          (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))).fetch log h cl = none) ∨
          ∃ t t', (ksReal cs kc (P0 ++ P')).fetch log h cl = some t ∧
            (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))).fetch log h cl = some t' ∧
            TokRel s.1 t t' := fetch_rel hok hI cl
      simp only [fetchCKs]
      rcases hf with ⟨a, b⟩ | ⟨t, t', a, b, c⟩
      · rw [a, b]; exact Or.inl ⟨rfl, rfl⟩
      · rcases ih with ⟨a', b'⟩ | ⟨ts, ts', a', b', c'⟩
        · rw [a, b, a', b']; exact Or.inl ⟨rfl, rfl⟩
        · rw [a, b, a', b']; exact Or.inr ⟨_, _, rfl, rfl, .cons c c'⟩

theorem decT_eq {T : Tbl PK SK} {ts ts' : List (Tok PK SK)} (h : ToksRel T ts ts') (c : Msg) :
    decT cs (tblDec cs T) ts c = decT cs (tblDec cs T) ts' c := by
  induction h with
  | nil => rfl
  | @cons t t' ts ts' ht _ ih =>
      obtain ⟨t1, t2⟩ := t; obtain ⟨t1', t2'⟩ := t'
      obtain ⟨-, e2⟩ := ht
      simp only at e2
      rcases e2 with e2 | ⟨sk, i, e, e2, e3, e4, e5⟩
      · subst e2; simp only [decT, ih]
      · subst e2 e3 e5; simp only [decT, ih, tblDec, e4]

theorem verT_eq {T : Tbl PK SK} {ts ts' : List (Tok PK SK)} (h : ToksRel T ts ts') (m : Msg) :
    ∀ sigs : List Sig, verT cs ts m sigs = verT cs ts' m sigs := by
  induction h with
  | nil => intro sigs; rfl
  | cons ht _ ih =>
      intro sigs
      cases sigs with
      | nil => rfl
      | cons sg sigs => simp only [verT, ht.1, ih]

theorem deserialize_eq (hok : HonestOK cs P0 P') {log : Log Msg} {h : Hist Msg Sig PK}
    {s : IState Msg PK SK} (hI : Inv cs kc P0 P' log h s) (c : Msg) (l : Label) (ty : VTy) :
    deserialize (ksReal cs kc (P0 ++ P')) cs codec (tblDec cs s.1) log h c l ty =
      deserialize (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))) cs codec (tblDec cs s.1)
        log h c l ty := by
  unfold deserialize
  rcases fetchCKs_rel hok hI l.C with ⟨a, b⟩ | ⟨ts, ts', a, b, c1⟩
  · rw [a, b]
  · rcases fetchCKs_rel hok hI l.I with ⟨a', b'⟩ | ⟨us, us', a', b', c2⟩
    · rw [a, b, a', b']
    · rw [a, b, a', b']
      simp only [decT_eq c1, verT_eq c2]

theorem fetchVal_eq (hok : HonestOK cs P0 P') {rc : Cfg Msg Sig PK} {s : IState Msg PK SK}
    (hI : Inv cs kc P0 P' rc.log rc.hist s) (vk vd : Val) (ld : Label) :
    fetchVal (ksReal cs kc (P0 ++ P')) cs codec (tblDec cs s.1) rc vk vd ld =
      fetchVal (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))) cs codec (tblDec cs s.1)
        rc vk vd ld := by
  unfold fetchVal
  cases storeOf rc.hist vk with
  | none => rfl
  | some e => simp only [deserialize_eq codec hok hI]

/-! ### Steps -/

theorem Inv.putBits {log : Log Msg} {h : Hist Msg Sig PK} {s : IState Msg PK SK}
    (hI : Inv cs kc P0 P' log h s) (b : Msg) (l : Label) (k : Val) :
    Inv cs kc P0 P' log (h ++ [.putBits b l k]) s :=
  ⟨hI.cnt, hI.logOK, hI.signed, any_false_of fun i hi => by
    rcases List.mem_append.mp hi with hi | hi
    · exact any_false_mem hI.nof i hi
    · have hi' : i = .putBits b l k := by simpa using hi
      subst hi'; rfl⟩

/-- A real outcome and an ideal outcome: the same configuration and
    key table, and the invariant. -/
def StRel (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK) (P0 P' : Keystore PK SK)
    (x : Cfg Msg Sig PK × Tbl PK SK) (y : Cfg Msg Sig PK × IState Msg PK SK) : Prop :=
  x.1 = y.1 ∧ x.2 = y.2.1 ∧ Inv cs kc P0 P' y.1.log y.1.hist y.2

theorem realStep_rel (hok : HonestOK cs P0 P') (ell : Label) (rc : Cfg Msg Sig PK)
    {s : IState Msg PK SK} (hI : Inv cs kc P0 P' rc.log rc.hist s) :
    Rel (StRel cs kc P0 P')
      (run (hReal cs kc n (P0 ++ P'))
        (realStep (ksReal cs kc (P0 ++ P')) cs kc codec (pubView (P0 ++ P')) ell rc) s.1)
      (run (hIdeal cs kc n P0 P' m0)
        (realStep (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))) cs kc codec
          (pubView (P0 ++ P')) ell rc) s) := by
  unfold realStep
  cases nextAction ell rc.cfg with
  | cfg c => exact Rel.pure ⟨rfl, rfl, hI⟩
  | store E k v l =>
      simp only [run_bind, run_ret]
      refine Rel.bind (serialize_rel codec n m0 hok hI l _) fun a b hab => ?_
      obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
      obtain ⟨e1, e2, e3⟩ := hab
      simp only at e1 e2 e3
      subst e1 e2
      exact Rel.pure ⟨rfl, rfl, e3.putBits _ _ _⟩
  | fetch E k vd ld =>
      simp only [run_ask, run_ret, hReal, hIdeal, Dist.bind_pure_left_dist]
      exact Rel.pure ⟨by rw [fetchVal_eq codec hok hI], rfl, hI⟩

theorem runUntilLow_rel (hok : HonestOK cs P0 P') (ell : Label) : ∀ (fuel : Nat)
    (rc : Cfg Msg Sig PK) {s : IState Msg PK SK}, Inv cs kc P0 P' rc.log rc.hist s →
    Rel (StRel cs kc P0 P')
      (run (hReal cs kc n (P0 ++ P'))
        (runUntilLow (ksReal cs kc (P0 ++ P')) cs kc codec (pubView (P0 ++ P')) ell fuel rc) s.1)
      (run (hIdeal cs kc n P0 P' m0)
        (runUntilLow (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))) cs kc codec
          (pubView (P0 ++ P')) ell fuel rc) s)
  | 0, rc, s, hI => Rel.pure ⟨rfl, rfl, hI⟩
  | fuel + 1, rc, s, hI => by
      simp only [runUntilLow]
      split
      · exact Rel.pure ⟨rfl, rfl, hI⟩
      · rw [run_bind, run_bind]
        refine Rel.bind (realStep_rel codec n m0 hok ell rc hI) fun x y hxy => ?_
        obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
        obtain ⟨e1, e2, e3⟩ := hxy
        simp only at e1 e2 e3
        subst e1 e2
        exact runUntilLow_rel hok ell fuel x1 e3

end Hop

/-! ### Sub-probability of the real run -/

/-- The algorithms of the cryptosystem are sub-probabilities. -/
structure CSSub (cs : Cryptosystem Msg Msg Sig PK SK) : Prop where
  gen : ∀ n, Sub (cs.gen n)
  enc : ∀ pk m, Sub (cs.enc pk m)
  sign : ∀ sk m, Sub (cs.sign sk m)

section SubTrees
variable (ks : KS Msg Sig PK SK) {cs : Cryptosystem Msg Msg Sig PK SK} (kc : KCodec Msg PK SK)
  (codec : Codec Msg Sig) (pv : PubView PK) (hcs : CSSub cs) (hks : ∀ h, SubT (ks.ok h))

theorem wrapAll_subT (i : Nat) : ∀ ps : List Principal, SubT (wrapAll (Msg := Msg) (Sig := Sig) (PK := PK) i ps)
  | [] => .ret _
  | _ :: rest => .ask fun _ => (wrapAll_subT i rest).bind fun _ => .ret _

theorem createCK_subT (cl : Clause) : SubT (createCK (Sig := Sig) kc pv cl) := by
  refine .ask fun r => (wrapAll_subT _ _).bind fun ws => ?_
  split
  · exact .ask fun _ => .ret _
  · exact .ret _

theorem initCK_subT (log : Log Msg) (h : Hist Msg Sig PK) (cl : Clause) :
    SubT (initCK ks kc pv log h cl) := by
  unfold initCK
  split
  · exact .ret _
  · exact (createCK_subT kc pv cl).bind fun _ => .ret _

theorem initCKs_subT : ∀ (cls : List Clause) (log : Log Msg) (h : Hist Msg Sig PK),
    SubT (initCKs ks kc pv log h cls)
  | [], _, _ => .ret _
  | _ :: rest, _, _ => (initCK_subT ks kc pv _ _ _).bind fun _ =>
      (initCKs_subT rest _ _).bind fun _ => .ret _

theorem signT_subT (m : Msg) : ∀ ts : List (Tok PK SK), SubT (signT (Sig := Sig) cs ts m)
  | [] => .ret _
  | t :: rest => by
      simp only [signT]
      refine SubT.bind ?_ fun _ => (signT_subT m rest).bind fun _ => .ret _
      split
      · exact .samp (hcs.sign _ _) fun _ => .ret _
      · exact .ask fun _ => .ret _

theorem encT_subT : ∀ (ts : List (Tok PK SK)) (m : Msg), SubT (encT (Sig := Sig) cs ts m)
  | [], _ => .ret _
  | _ :: rest, _ => .samp (hcs.enc _ _) fun c => encT_subT rest c

theorem serialize_subT (log : Log Msg) (h : Hist Msg Sig PK) (l : Label) (x : Val × Val × Nat) :
    SubT (serialize ks cs kc codec pv log h l x) :=
  (initCKs_subT ks kc pv _ _ _).bind fun _ => (signT_subT hcs _ _).bind fun _ =>
    (initCKs_subT ks kc pv _ _ _).bind fun _ => (encT_subT hcs _ _).bind fun _ => .ret _

theorem realStep_subT (ell : Label) (rc : Cfg Msg Sig PK) :
    SubT (realStep ks cs kc codec pv ell rc) := by
  unfold realStep
  split
  · exact .ret _
  · exact (serialize_subT ks kc codec pv hcs _ _ _ _).bind fun _ => .ret _
  · exact .ask fun _ => .ret _

theorem runUntilLow_subT (ell : Label) : ∀ (fuel : Nat) (rc : Cfg Msg Sig PK),
    SubT (runUntilLow ks cs kc codec pv ell fuel rc)
  | 0, _ => .ret _
  | fuel + 1, rc => by
      simp only [runUntilLow]
      split
      · exact .ret _
      · exact (realStep_subT ks kc codec pv hcs ell rc).bind (runUntilLow_subT ell fuel)

theorem lowStep_subT (ell : Label) {S : Strategy Msg Sig PK} (hS : ∀ h, Sub (S h)) (fuel : Nat)
    (rc : Cfg Msg Sig PK) : SubT (lowStep ks cs kc codec pv ell S fuel rc) := by
  unfold lowStep
  split
  · exact .ret _
  · refine .samp (hS _) fun ext => (hks _).bind fun ok => ?_
    split
    · exact (realStep_subT ks kc codec pv hcs ell _).bind (runUntilLow_subT ks kc codec pv hcs ell fuel)
    · exact .ret _

theorem stepJ_subT (ell : Label) {S : Strategy Msg Sig PK} (hS : ∀ h, Sub (S h)) (fuel : Nat) :
    ∀ (j : Nat) (rc : Cfg Msg Sig PK), SubT (stepJ ks cs kc codec pv ell S fuel j rc)
  | 0, _ => .ret _
  | j + 1, rc => (lowStep_subT ks kc codec pv hcs hks ell hS fuel rc).bind (stepJ_subT ell hS fuel j)

/-- A frozen run stays where it is. -/
theorem stepJ_frozen (ell : Label) (S : Strategy Msg Sig PK) (fuel : Nat) : ∀ (j : Nat)
    (rc : Cfg Msg Sig PK), rc.frozen = true → stepJ ks cs kc codec pv ell S fuel j rc = .ret rc
  | 0, _, _ => rfl
  | j + 1, rc, h => by
      simp only [stepJ, lowStep, h, ↓reduceIte, ret_bind]
      exact stepJ_frozen ell S fuel j rc h

end SubTrees

theorem hReal_sub {cs : Cryptosystem Msg Msg Sig PK SK} (hcs : CSSub cs) (kc : KCodec Msg PK SK)
    (n : Nat) (P : Keystore PK SK) : ∀ (q : KQ Msg Sig PK) (T : Tbl PK SK),
    Sub (hReal cs kc n P q T) := by
  intro q T
  cases q with
  | cgen cl => simp only [hReal]; exact (hcs.gen n).bind fun _ _ => Sub.pure _
  | wrap i p =>
      simp only [hReal]
      split
      · exact (hcs.enc _ _).bind fun _ _ => Sub.pure _
      · exact Sub.pure _
  | psign p m =>
      simp only [hReal]
      split
      · exact (hcs.sign _ _).bind fun _ _ => Sub.pure _
      · exact Sub.pure _
  | csign i m =>
      simp only [hReal]
      split
      · exact (hcs.sign _ _).bind fun _ _ => Sub.pure _
      · exact Sub.nil
  | cdec => exact Sub.pure _
  | chk h => exact Sub.pure _

/-! ### The hop -/

section Main
variable [DecidableEq Msg] (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK)
  (codec : Codec Msg Sig) (n : Nat) (P0 P' : Keystore PK SK) (m0 : Msg) (ell : Label)
  (S : Strategy Msg Sig PK) (fuel : Nat)

/-- `j` low steps against the real key module under the real policy. -/
def realRun (j : Nat) (rc : Cfg Msg Sig PK) (T : Tbl PK SK) : Dist (Cfg Msg Sig PK × Tbl PK SK) :=
  run (hReal cs kc n (P0 ++ P'))
    (stepJ (ksReal cs kc (P0 ++ P')) cs kc codec (pubView (P0 ++ P')) ell S fuel j rc) T

/-- `j` low steps against the ideal key module under the ideal policy. -/
def idealRun (j : Nat) (rc : Cfg Msg Sig PK) (s : IState Msg PK SK) :
    Dist (Cfg Msg Sig PK × IState Msg PK SK) :=
  run (hIdeal cs kc n P0 P' m0)
    (stepJ (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))) cs kc codec (pubView (P0 ++ P'))
      ell S fuel j rc) s

/-- The bad event of an ideal run: the final history contains a forged
    category-key entry (with respect to the messages signed so far). -/
def hasForged (r : Cfg Msg Sig PK × IState Msg PK SK) : Bool :=
  r.1.hist.any (forged cs kc (domPrins P0) (pubView (P0 ++ P')) r.2.2.1)

theorem realRun_succ (j : Nat) (rc : Cfg Msg Sig PK) (T : Tbl PK SK) :
    realRun cs kc codec n P0 P' ell S fuel (j + 1) rc T =
      if rc.frozen then realRun cs kc codec n P0 P' ell S fuel j rc T
      else Dist.bind (S rc.hist) fun ext =>
        Dist.bind
          (Dist.bind (run (hReal cs kc n (P0 ++ P'))
              (realStep (ksReal cs kc (P0 ++ P')) cs kc codec (pubView (P0 ++ P')) ell
                { rc with hist := rc.hist ++ ext }) T) fun r =>
            run (hReal cs kc n (P0 ++ P'))
              (runUntilLow (ksReal cs kc (P0 ++ P')) cs kc codec (pubView (P0 ++ P')) ell fuel r.1)
              r.2)
          fun r => realRun cs kc codec n P0 P' ell S fuel j r.1 r.2 := by
  cases h : rc.frozen with
  | true => simp only [realRun, stepJ, lowStep, h, ↓reduceIte, ret_bind]
  | false =>
      simp only [realRun, stepJ, lowStep, h, Bool.false_eq_true, ↓reduceIte, ksReal, ret_bind,
        samp_bind, run_samp, run_bind, Dist.bind_assoc]

theorem idealRun_succ (j : Nat) (rc : Cfg Msg Sig PK) (s : IState Msg PK SK) :
    idealRun cs kc codec n P0 P' m0 ell S fuel (j + 1) rc s =
      if rc.frozen then idealRun cs kc codec n P0 P' m0 ell S fuel j rc s
      else Dist.bind (S rc.hist) fun ext =>
        if (rc.hist ++ ext).any (forged cs kc (domPrins P0) (pubView (P0 ++ P')) s.2.1) then
          idealRun cs kc codec n P0 P' m0 ell S fuel j
            { rc with hist := rc.hist ++ ext, frozen := true } s
        else Dist.bind
          (Dist.bind (run (hIdeal cs kc n P0 P' m0)
              (realStep (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))) cs kc codec
                (pubView (P0 ++ P')) ell { rc with hist := rc.hist ++ ext }) s) fun r =>
            run (hIdeal cs kc n P0 P' m0)
              (runUntilLow (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))) cs kc codec
                (pubView (P0 ++ P')) ell fuel r.1) r.2)
          fun r => idealRun cs kc codec n P0 P' m0 ell S fuel j r.1 r.2 := by
  cases h : rc.frozen with
  | true => simp only [idealRun, stepJ, lowStep, h, ↓reduceIte, ret_bind]
  | false =>
      simp only [idealRun, stepJ, lowStep, h, Bool.false_eq_true, ↓reduceIte, ksIdeal, ret_bind,
        samp_bind, ask_bind, run_samp, run_ask, run_bind, hIdeal, Dist.bind_assoc,
        Dist.bind_pure_left_dist]
      congr 1; funext ext
      cases (rc.hist ++ ext).any (forged cs kc (domPrins P0) (pubView (P0 ++ P')) s.2.1) with
      | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, run_bind, run_ret,
          Dist.bind_pure_left_dist]
      | false => simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, run_bind,
          Dist.bind_assoc]

theorem idealRun_frozen (j : Nat) {rc : Cfg Msg Sig PK} (h : rc.frozen = true)
    (s : IState Msg PK SK) :
    idealRun cs kc codec n P0 P' m0 ell S fuel j rc s = Dist.pure (rc, s) := by
  unfold idealRun; rw [stepJ_frozen _ _ _ _ _ _ _ _ _ h]; rfl

variable {cs kc P0 P'}

/-- One low step after the strategy's move, real and ideal. -/
theorem lowBody_rel (hok : HonestOK cs P0 P') (rc : Cfg Msg Sig PK) {s : IState Msg PK SK}
    (hI : Inv cs kc P0 P' rc.log rc.hist s) :
    Rel (StRel cs kc P0 P')
      (Dist.bind (run (hReal cs kc n (P0 ++ P'))
          (realStep (ksReal cs kc (P0 ++ P')) cs kc codec (pubView (P0 ++ P')) ell rc) s.1) fun r =>
        run (hReal cs kc n (P0 ++ P'))
          (runUntilLow (ksReal cs kc (P0 ++ P')) cs kc codec (pubView (P0 ++ P')) ell fuel r.1) r.2)
      (Dist.bind (run (hIdeal cs kc n P0 P' m0)
          (realStep (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))) cs kc codec
            (pubView (P0 ++ P')) ell rc) s) fun r =>
        run (hIdeal cs kc n P0 P' m0)
          (runUntilLow (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))) cs kc codec
            (pubView (P0 ++ P')) ell fuel r.1) r.2) := by
  refine Rel.bind (realStep_rel codec n m0 hok ell rc hI) fun x y hxy => ?_
  obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
  obtain ⟨e1, e2, e3⟩ := hxy
  simp only at e1 e2 e3
  subst e1 e2
  exact runUntilLow_rel codec n m0 hok ell fuel x1 e3

theorem sub_bind2 {α β : Type} {A : Dist α} {B : α → Dist β} {C : β → Dist Bool} (hA : Sub A)
    (hB : ∀ a, Sub (B a)) (hC : ∀ b, Dist.prob (C b) (fun b => b) ≤ Frac.one) :
    Dist.prob (Dist.bind (Dist.bind A B) C) (fun b => b) ≤ Frac.one :=
  (hA.bind fun a _ => hB a) _ fun b _ => hC b

theorem one_le_add_one (x : Frac) :
    Frac.one ≤ Frac.add x (Dist.prob (Dist.pure true) fun b => b) := by
  rw [Frac.add_comm]; exact Frac.le_add_left

/-- **Real ≤ ideal + forgery.**  From related states, the acceptance
    probability of any test `K` of the final configuration in the real
    run is at most that in the ideal run plus the probability that the
    ideal run ends with a forged entry in the store. -/
theorem real_le_ideal (hok : HonestOK cs P0 P') (hcs : CSSub cs) (hS : ∀ h, Sub (S h))
    (K : Cfg Msg Sig PK → Dist Bool) (hK : ∀ c, Dist.prob (K c) (fun b => b) ≤ Frac.one) :
    ∀ (j : Nat) (rc : Cfg Msg Sig PK) (s : IState Msg PK SK), Inv cs kc P0 P' rc.log rc.hist s →
    Dist.prob (Dist.bind (realRun cs kc codec n P0 P' ell S fuel j rc s.1) fun r => K r.1)
        (fun b => b) ≤
      Frac.add
        (Dist.prob (Dist.bind (idealRun cs kc codec n P0 P' m0 ell S fuel j rc s) fun r => K r.1)
          (fun b => b))
        (Dist.prob (Dist.bind (idealRun cs kc codec n P0 P' m0 ell S fuel j rc s) fun r =>
          Dist.pure (hasForged cs kc P0 P' r)) (fun b => b))
  | 0, rc, s, _ => by
      simp only [realRun, idealRun, stepJ, run_ret, Dist.bind_pure_left_dist]
      exact Frac.le_add_left
  | j + 1, rc, s, hI => by
      have hh := hReal_sub hcs kc n (P0 ++ P')
      have hreal : ∀ (rc : Cfg Msg Sig PK) (T : Tbl PK SK),
          Sub (realRun cs kc codec n P0 P' ell S fuel j rc T) := fun rc T =>
        SubT.run hh (stepJ_subT (ksReal cs kc (P0 ++ P')) kc codec _ hcs (fun _ => SubT.ret true)
          ell hS fuel j rc) T
      rw [realRun_succ, idealRun_succ]
      by_cases hfz : rc.frozen = true
      · rw [if_pos hfz, if_pos hfz]; exact real_le_ideal hok hcs hS K hK j rc s hI
      · rw [if_neg hfz, if_neg hfz]
        · simp only [Dist.bind_assoc (S rc.hist)]
          refine prob_bind_le_add fun ext _ => ?_
          cases hchk : (rc.hist ++ ext).any
              (forged cs kc (domPrins P0) (pubView (P0 ++ P')) s.2.1) with
          | true =>
              simp only [↓reduceIte]
              rw [idealRun_frozen cs kc codec n P0 P' m0 ell S fuel j
                (rc := { rc with hist := rc.hist ++ ext, frozen := true }) rfl s]
              simp only [Dist.bind_pure_left_dist, hasForged, hchk]
              refine Frac.le_trans ?_ (one_le_add_one _)
              exact sub_bind2
                ((SubT.run hh (realStep_subT (ksReal cs kc (P0 ++ P')) kc codec
                  (pubView (P0 ++ P')) hcs ell { rc with hist := rc.hist ++ ext }) s.1).bind
                  fun r _ => SubT.run hh (runUntilLow_subT (ksReal cs kc (P0 ++ P')) kc codec
                    (pubView (P0 ++ P')) hcs ell fuel r.1) r.2)
                (fun r' => hreal r'.1 r'.2) (fun x => hK x.1)
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Dist.bind_assoc (Dist.bind _ _)]
              have hI' : Inv cs kc P0 P' rc.log (rc.hist ++ ext) s :=
                ⟨hI.cnt, hI.logOK, hI.signed, hchk⟩
              refine Rel.le_add (lowBody_rel codec n m0 ell fuel hok
                { rc with hist := rc.hist ++ ext } hI') (fun y => (y.1, y.2.1))
                (fun x y hxy => Prod.ext hxy.1 hxy.2.1) fun x y hxy => ?_
              obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
              obtain ⟨e1, e2, e3⟩ := hxy
              simp only at e1 e2 e3
              subst e1 e2
              exact real_le_ideal hok hcs hS K hK j x1 y2 e3

/-- **Ideal ≤ real + forgery.** -/
theorem ideal_le_real (hok : HonestOK cs P0 P')
    (K : Cfg Msg Sig PK → Dist Bool) (hK : ∀ c, Dist.prob (K c) (fun b => b) ≤ Frac.one) :
    ∀ (j : Nat) (rc : Cfg Msg Sig PK) (s : IState Msg PK SK), Inv cs kc P0 P' rc.log rc.hist s →
    Dist.prob (Dist.bind (idealRun cs kc codec n P0 P' m0 ell S fuel j rc s) fun r => K r.1)
        (fun b => b) ≤
      Frac.add
        (Dist.prob (Dist.bind (realRun cs kc codec n P0 P' ell S fuel j rc s.1) fun r => K r.1)
          (fun b => b))
        (Dist.prob (Dist.bind (idealRun cs kc codec n P0 P' m0 ell S fuel j rc s) fun r =>
          Dist.pure (hasForged cs kc P0 P' r)) (fun b => b))
  | 0, rc, s, _ => by
      simp only [realRun, idealRun, stepJ, run_ret, Dist.bind_pure_left_dist]
      exact Frac.le_add_left
  | j + 1, rc, s, hI => by
      rw [realRun_succ, idealRun_succ]
      by_cases hfz : rc.frozen = true
      · rw [if_pos hfz, if_pos hfz]; exact ideal_le_real hok K hK j rc s hI
      · rw [if_neg hfz, if_neg hfz]
        · simp only [Dist.bind_assoc (S rc.hist)]
          refine prob_bind_le_add fun ext _ => ?_
          cases hchk : (rc.hist ++ ext).any
              (forged cs kc (domPrins P0) (pubView (P0 ++ P')) s.2.1) with
          | true =>
              simp only [↓reduceIte]
              rw [idealRun_frozen cs kc codec n P0 P' m0 ell S fuel j
                (rc := { rc with hist := rc.hist ++ ext, frozen := true }) rfl s]
              simp only [Dist.bind_pure_left_dist, hasForged, hchk]
              exact Frac.le_trans (hK _) (one_le_add_one _)
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Dist.bind_assoc (Dist.bind _ _)]
              have hI' : Inv cs kc P0 P' rc.log (rc.hist ++ ext) s :=
                ⟨hI.cnt, hI.logOK, hI.signed, hchk⟩
              refine Rel.le_add' (lowBody_rel codec n m0 ell fuel hok
                { rc with hist := rc.hist ++ ext } hI') (fun y => (y.1, y.2.1))
                (fun x y hxy => Prod.ext hxy.1 hxy.2.1) fun x y hxy => ?_
              obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
              obtain ⟨e1, e2, e3⟩ := hxy
              simp only at e1 e2 e3
              subst e1 e2
              exact ideal_le_real hok K hK j x1 y2 e3

end Main

end KStore
