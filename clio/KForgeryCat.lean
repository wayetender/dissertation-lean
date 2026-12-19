import KForgeryInv

/-! # Theorem 5.4 over `KStore`: forgeries under category keys

In the ideal leveraged-forgery experiment with `K` fake wrappings, a
forgery under the `is`-th generated category key (`winAt`, `is < K`)
reduces to EUF-CMA against `sg`:

* `abort_le`: a key module that sets a flag on bad queries is dominated
  by the one that aborts on them, for events that exclude the flag;
* `hFc`: the forger's key module.  It is the ideal key module, except
  that the signing half of the `is`-th generated category key, if its
  category is protected with member `p`, is the challenge key: its
  signatures come from the signing oracle, and a query that would wrap
  it for real aborts;
* `catF`: the forger.  It generates all principal keys, runs the ideal
  experiment (the same tree, `GP.toSP`) against `hFc` and outputs a
  signature, valid under the challenge key, from an entry of the final
  store whose signed message it never asked the oracle to sign;
* `winAt_le_catF`: `Pr[winAt is] ≤ eufAdv sg (catF is)`, and
  `winI_le_catF`: the union bound over `is < K`. -/

namespace KForgery
open KStore OP GP EUF

/-! ## Generic lemmas -/

/-- From a coupling to an inequality, through a test `G0` of the right
    outcome that agrees with the left test on related outcomes; `V` is
    what the relation says about the right outcome alone. -/
theorem Rel.le' {α β : Type} {R : α → β → Prop} {D : Dist α} {D' : Dist β} (h : Rel R D D')
    (G0 : β → Dist Bool) (V : β → Prop) {K : α → Dist Bool} {K1 : β → Dist Bool}
    (hR : ∀ x y, R x y → V y ∧ Dist.prob (K x) (fun b => b) ≈ Dist.prob (G0 y) (fun b => b))
    (hK : ∀ y, V y → Dist.prob (G0 y) (fun b => b) ≤ Dist.prob (K1 y) (fun b => b)) :
    Dist.prob (Dist.bind D K) (fun b => b) ≤ Dist.prob (Dist.bind D' K1) (fun b => b) := by
  let G : β → Dist Bool := fun y => @ite _ (V y) (Classical.propDecidable _) (G0 y) []
  have h1 := h K G (fun x y hxy => by
    simp only [G, if_pos (hR x y hxy).1]; exact (hR x y hxy).2)
  refine Frac.le_trans (Frac.le_of_equiv h1) (Dist.prob_bind_le fun y _ => ?_)
  by_cases hy : V y
  · simp only [G, if_pos hy]; exact hK y hy
  · simp only [G, if_neg hy]; exact Frac.zero_le _

theorem bind_nil_right {α β : Type} : ∀ d : Dist α, Dist.bind d (fun _ => ([] : Dist β)) = []
  | [] => rfl
  | x :: d => by
      have ih := bind_nil_right (β := β) d
      simp only [Dist.bind, List.bind, List.map_cons, List.map_nil, List.join, List.nil_append] at ih ⊢
      exact ih

section Abort
variable {Q : Type} {R : Q → Type} {α σ : Type} {h : Handler Q R σ} (bad : σ → Bool)

/-- Once the flag is set, the flag-free part of a run is empty. -/
theorem dead_run (hm : ∀ q s y, y ∈ (h q s).map Prod.fst → bad s = true → bad y.2 = true)
    (F : α × σ → Dist Bool) : ∀ (t : GP Q R α) (s : σ), bad s = true →
    Dist.prob (Dist.bind (run h t s) fun y => if bad y.2 then [] else F y) (fun b => b) ≤
      Frac.zero := by
  intro t
  induction t with
  | ret a => intro s hs; simp only [run, Dist.bind_pure_left_dist, hs, if_true]; exact Frac.le_refl _
  | samp d k ih =>
      intro s hs
      simp only [run, Dist.bind_assoc]
      exact Frac.le_trans (Dist.prob_bind_le (g := fun _ => []) fun x _ => ih x s hs)
        (by rw [bind_nil_right]; exact Frac.le_refl _)
  | ask q k ih =>
      intro s hs
      simp only [run, Dist.bind_assoc]
      exact Frac.le_trans (Dist.prob_bind_le (g := fun _ => []) fun y hy =>
        ih y.1 y.2 (hm q s y hy hs)) (by rw [bind_nil_right]; exact Frac.le_refl _)

/-- **Flag or abort.**  If bad queries (`isB`) set an absorbing flag
    (`bad`), the flag-free part of a run is dominated by the run
    against the key module that aborts on bad queries. -/
theorem abort_le (isB : (q : Q) → σ → Bool)
    (hm : ∀ q s y, y ∈ (h q s).map Prod.fst → bad s = true ∨ isB q s = true → bad y.2 = true)
    (F : α × σ → Dist Bool) : ∀ (t : GP Q R α) (s : σ),
    Dist.prob (Dist.bind (run h t s) fun y => if bad y.2 then [] else F y) (fun b => b) ≤
      Dist.prob (Dist.bind (run (fun q s => if isB q s then [] else h q s) t s) F)
        (fun b => b) := by
  intro t
  induction t with
  | ret a =>
      intro s
      simp only [run, Dist.bind_pure_left_dist]
      split
      · exact Frac.zero_le _
      · exact Frac.le_refl _
  | samp d k ih =>
      intro s
      simp only [run, Dist.bind_assoc]
      exact Dist.prob_bind_le fun x _ => ih x s
  | ask q k ih =>
      intro s
      simp only [run, Dist.bind_assoc]
      by_cases hB : isB q s = true
      · simp only [hB, if_true]
        exact Frac.le_trans (Dist.prob_bind_le (g := fun _ => []) fun y hy =>
          dead_run bad (fun q s y hy hs => hm q s y hy (Or.inl hs)) F (k y.1) y.2
            (hm q s y hy (Or.inr hB))) (by rw [bind_nil_right]; exact Frac.zero_le _)
      · simp only [hB, Bool.false_eq_true, if_false]
        exact Dist.prob_bind_le fun y _ => ih y.1 y.2

end Abort

variable {Msg Sig PKe SKe PKs SKs : Type}

/-! ## The forger's key module -/

section CatForger
variable [DecidableEq Msg] [Inhabited SKs] (ce : Cryptosystem Msg Msg Sig PKe SKe)
  (sg : Cryptosystem Msg Msg Sig PKs SKs) (kc : KCodec Msg (PKe × PKs) (SKe × SKs))
  (codec : Codec Msg Sig) (n : Nat) (P0 : Keystore (PKe × PKs) (SKe × SKs)) (m0 : Msg)
  (p : Principal) (P' : Keystore (PKe × PKs) (SKe × SKs)) (is : Nat)

/-- State of the forger's key module: the ideal state (with a dummy
    for the private signing key behind `is`) and the messages signed
    with the key behind `is`. -/
abbrev FS (Msg PKe SKe PKs SKs : Type) := IState Msg (PKe × PKs) (SKe × SKs) × List Msg

/-- **The forger's key module** for the handle `is`. -/
def hFc : (q : KQ Msg Sig (PKe × PKs)) → FS Msg PKe SKe PKs SKs →
    SP PKs Msg Sig (KR Msg Sig (PKe × PKs) q × FS Msg PKe SKe PKs SKs)
  | .cgen cl, t =>
      if t.1.1.length = is ∧ good P0 p cl = true then
        .samp (ce.gen n) fun ke => .key fun pks =>
          .ret (((ke.1, pks), t.1.1.length),
            ((t.1.1 ++ [(cl, ((ke.1, pks), (ke.2, default)))], t.1.2), t.2))
      else .samp (hIdeal (pairCS ce sg) kc n P0 P' m0 (.cgen cl) t.1) fun r => .ret (r.1, (r.2, t.2))
  | .csign i m, t =>
      if i = is ∧ (match t.1.1[i]? with | some e => good P0 p e.1 | none => false) = true then
        .sign m fun s => .ret (s, (t.1, t.2 ++ [m]))
      else .samp (hIdeal (pairCS ce sg) kc n P0 P' m0 (.csign i m) t.1) fun r =>
        .ret (r.1, (r.2, t.2 ++ if i = is then [m] else []))
  | .wrap i q, t =>
      if isBad P0 P' p is (.wrap i q : KQ Msg Sig (PKe × PKs)) t.1 then
        .samp ([] : Dist Unit) fun _ => .ret (none, t)
      else .samp (hIdeal (pairCS ce sg) kc n P0 P' m0 (.wrap i q) t.1) fun r => .ret (r.1, (r.2, t.2))
  | .psign q m, t =>
      .samp (hIdeal (pairCS ce sg) kc n P0 P' m0 (.psign q m) t.1) fun r => .ret (r.1, (r.2, t.2))
  | .cdec, t => .samp (hIdeal (pairCS ce sg) kc n P0 P' m0 .cdec t.1) fun r => .ret (r.1, (r.2, t.2))
  | .chk h, t =>
      .samp (hIdeal (pairCS ce sg) kc n P0 P' m0 (.chk h) t.1) fun r => .ret (r.1, (r.2, t.2))

/-- The monitored key module that aborts on bad queries. -/
def hAb : Handler (KQ Msg Sig (PKe × PKs)) (KR Msg Sig (PKe × PKs))
    (MS Msg (PKe × PKs) (SKe × SKs)) := fun q ms =>
  if isBad P0 P' p is q ms.1 then [] else hM (pairCS ce sg) kc n P0 P' m0 p is q ms

/-- The forger's key table `T` and the ideal one `S`: the same, except
    that the private signing key behind `is`, if its category is good,
    is the challenge key in `S` and a dummy in `T`. -/
def TRel (ko : Option (PKs × SKs)) (T S : Tbl (PKe × PKs) (SKe × SKs)) : Prop :=
  T.length = S.length ∧ (T.length ≤ is → ko = none) ∧
  ∀ j e, S[j]? = some e →
    (j = is ∧ good P0 p e.1 = true → ∃ k, ko = some k ∧ e.2.1.2 = k.1 ∧ e.2.2.2 = k.2 ∧
      T[j]? = some (e.1, (e.2.1, (e.2.2.1, default)))) ∧
    (¬(j = is ∧ good P0 p e.1 = true) → T[j]? = some e)

/-- The relation between the forger's state (with the EUF game's
    state) and the state of the aborting monitored key module. -/
def CJ (x : FS Msg PKe SKe PKs SKs × (Option (PKs × SKs) × List Msg))
    (ms : MS Msg (PKe × PKs) (SKe × SKs)) : Prop :=
  x.1.2 = ms.2.1 ∧ ms.2.2 = false ∧ x.1.1.2 = ms.1.2 ∧ (∀ m ∈ x.2.2, m ∈ x.1.2) ∧
    TRel P0 p is x.2.1 x.1.1.1 ms.1.1

variable {P0 p is}

theorem TRel.get_none {ko : Option (PKs × SKs)} {T S : Tbl (PKe × PKs) (SKe × SKs)}
    (h : TRel P0 p is ko T S) {j : Nat} (hj : S[j]? = none) : T[j]? = none := by
  cases Nat.lt_or_ge j S.length with
  | inl hl => rw [List.getElem?_eq_getElem hl] at hj; cases hj
  | inr hl => exact List.getElem?_eq_none (h.1 ▸ hl)

/-- The visible part of an entry: category, public key, private
    decryption key. -/
theorem TRel.get_some {ko : Option (PKs × SKs)} {T S : Tbl (PKe × PKs) (SKe × SKs)}
    (h : TRel P0 p is ko T S) {j : Nat} {e : Clause × ((PKe × PKs) × (SKe × SKs))}
    (hj : S[j]? = some e) :
    ∃ e', T[j]? = some e' ∧ e'.1 = e.1 ∧ e'.2.1 = e.2.1 ∧ e'.2.2.1 = e.2.2.1 ∧
      (¬(j = is ∧ good P0 p e.1 = true) → e' = e) := by
  by_cases hc : j = is ∧ good P0 p e.1 = true
  · obtain ⟨k, -, -, -, hT⟩ := (h.2.2 j e hj).1 hc
    exact ⟨_, hT, rfl, rfl, rfl, fun h => absurd hc h⟩
  · exact ⟨e, (h.2.2 j e hj).2 hc, rfl, rfl, rfl, fun _ => rfl⟩

theorem TRel.dec {ko : Option (PKs × SKs)} {T S : Tbl (PKe × PKs) (SKe × SKs)}
    (h : TRel P0 p is ko T S) : tblDec (pairCS ce sg) T = tblDec (pairCS ce sg) S := by
  funext j c
  unfold tblDec
  cases hj : S[j]? with
  | none => rw [h.get_none hj]
  | some e =>
      obtain ⟨e', h1, -, -, h3, -⟩ := h.get_some hj
      rw [h1]; show ce.dec e'.2.2.1 c = ce.dec e.2.2.1 c; rw [h3]

theorem TRel.bad {ko : Option (PKs × SKs)} {T S : Tbl (PKe × PKs) (SKe × SKs)}
    (h : TRel P0 p is ko T S) (q : KQ Msg Sig (PKe × PKs)) (Q : List Msg) (b : Nat) :
    isBad P0 P' p is q (T, Q, b) = isBad P0 P' p is q (S, Q, b) := by
  cases q with
  | wrap i q' =>
      simp only [isBad]
      cases hj : S[i]? with
      | none => rw [h.get_none hj]
      | some e =>
          obtain ⟨e', h1, h2, -⟩ := h.get_some hj
          rw [h1]
          cases (P0 ++ P').lookup q' with
          | none => rfl
          | some pe => simp only [h2]
  | _ => rfl

theorem snoc_getElem? {α : Type} {S : List α} {x e : α} {j : Nat}
    (h : (S ++ [x])[j]? = some e) : S[j]? = some e ∨ (j = S.length ∧ e = x) := by
  cases Nat.lt_or_ge j S.length with
  | inl hl =>
      have h1 : S[j]? = some S[j] := List.getElem?_eq_getElem hl
      rw [getElem?_append_some h1] at h
      exact Or.inl (h1.trans h)
  | inr hl =>
      cases Nat.lt_or_ge S.length j with
      | inl hl2 =>
          rw [List.getElem?_eq_none (by simp; omega)] at h; cases h
      | inr hl2 =>
          have : j = S.length := Nat.le_antisymm hl2 hl
          subst this
          rw [getElem?_length_append] at h
          exact Or.inr ⟨rfl, (Option.some.inj h).symm⟩

theorem TRel.snoc {ko : Option (PKs × SKs)} {T S : Tbl (PKe × PKs) (SKe × SKs)}
    (h : TRel P0 p is ko T S) (x : Clause × ((PKe × PKs) × (SKe × SKs)))
    (hx : ¬(T.length = is ∧ good P0 p x.1 = true)) : TRel P0 p is ko (T ++ [x]) (S ++ [x]) := by
  refine ⟨by simp [h.1], fun hl => h.2.1 (by simp at hl; omega), fun j e hj => ?_⟩
  rcases snoc_getElem? hj with hj | ⟨rfl, rfl⟩
  · exact ⟨fun hc => by
      obtain ⟨k, a1, a2, a3, a4⟩ := (h.2.2 j e hj).1 hc
      exact ⟨k, a1, a2, a3, getElem?_append_some a4⟩,
      fun hc => getElem?_append_some ((h.2.2 j e hj).2 hc)⟩
  · exact ⟨fun hc => absurd ⟨h.1.trans hc.1, hc.2⟩ hx,
      fun _ => by rw [← h.1]; exact getElem?_length_append _ _⟩

theorem TRel.snoc_embed {T S : Tbl (PKe × PKs) (SKe × SKs)} (h : TRel P0 p is none T S)
    (cl : Clause) (ke : PKe × SKe) (k : PKs × SKs) (hl : T.length = is)
    (hg : good P0 p cl = true) :
    TRel P0 p is (some k) (T ++ [(cl, ((ke.1, k.1), (ke.2, default)))])
      (S ++ [(cl, ((ke.1, k.1), (ke.2, k.2)))]) := by
  refine ⟨by simp [h.1], fun hl' => by simp at hl'; omega, fun j e hj => ?_⟩
  rcases snoc_getElem? hj with hj | ⟨rfl, rfl⟩
  · have hlt : j < S.length := by
      cases Nat.lt_or_ge j S.length with
      | inl h' => exact h'
      | inr h' => rw [List.getElem?_eq_none h'] at hj; cases hj
    have hne : ¬(j = is ∧ good P0 p e.1 = true) := fun hc => by
      have := h.1; omega
    exact ⟨fun hc => absurd hc hne, fun _ => getElem?_append_some ((h.2.2 j e hj).2 hne)⟩
  · exact ⟨fun _ => ⟨k, rfl, rfl, rfl, by rw [← h.1]; exact getElem?_length_append _ _⟩,
      fun hc => absurd ⟨h.1.symm.trans hl, hg⟩ hc⟩

/-- **The forger's key module simulates the aborting monitored key
    module.** -/
theorem hFc_rel (q : KQ Msg Sig (PKe × PKs)) (t : FS Msg PKe SKe PKs SKs)
    (st : Option (PKs × SKs) × List Msg) (ms : MS Msg (PKe × PKs) (SKe × SKs))
    (hJ : CJ P0 p is (t, st) ms) :
    Rel (fun x y => x.1.1 = y.1 ∧ CJ P0 p is (x.1.2, x.2) y.2)
      (lrun sg n (hFc ce sg kc n P0 m0 p P' is q t) st) (hAb ce sg kc n P0 m0 p P' is q ms) := by
  obtain ⟨⟨T, Q, b⟩, C⟩ := t
  obtain ⟨ko, Qg⟩ := st
  obtain ⟨⟨S, Q', b'⟩, C', bad⟩ := ms
  obtain ⟨h1, h2, h3, hQ, hT⟩ := hJ
  simp only [Prod.mk.injEq] at h1 h2 h3 hQ hT
  obtain ⟨rfl, rfl⟩ := h3
  subst h1 h2
  have hbad := hT.bad (P' := P') (Msg := Msg) (Sig := Sig) q Q b
  cases q with
  | chk h =>
      simp only [hFc, hAb, isBad, hM, hIdeal, lrun, recC, Dist.bind_pure_left_dist,
        Bool.false_eq_true, if_false, List.append_nil, Bool.or_false]
      exact Rel.pure ⟨rfl, rfl, rfl, rfl, hQ, hT⟩
  | cdec =>
      simp only [hFc, hAb, isBad, hM, hIdeal, lrun, recC, Dist.bind_pure_left_dist,
        Bool.false_eq_true, if_false, List.append_nil, Bool.or_false]
      rw [hT.dec ce sg]
      exact Rel.pure ⟨rfl, rfl, rfl, rfl, hQ, hT⟩
  | psign q' m =>
      simp only [hFc, hAb, isBad, hM, hIdeal, lrun, recC, Bool.false_eq_true, if_false,
        List.append_nil, Bool.or_false]
      rcases (P0 ++ P').lookup q' with _ | ⟨pk, _ | sk⟩
      · simp only [Dist.bind_pure_left_dist]
        exact Rel.pure ⟨rfl, rfl, rfl, rfl, hQ, hT⟩
      · simp only [Dist.bind_pure_left_dist]
        exact Rel.pure ⟨rfl, rfl, rfl, rfl, hQ, hT⟩
      · simp only [Dist.bind_assoc, Dist.bind_pure_left_dist]
        exact Rel.same _ fun s _ => Rel.pure ⟨rfl, rfl, rfl, rfl, hQ, hT⟩
  | cgen cl =>
      by_cases hc : T.length = is ∧ good P0 p cl = true
      · have hko := hT.2.1 (Nat.le_of_eq hc.1)
        subst hko
        simp only [hFc, if_pos hc, hAb, isBad, hM, hIdeal, pairCS, lrun, recC, Bool.false_eq_true,
          if_false, List.append_nil, Bool.or_false, Dist.bind_assoc, Dist.bind_pure_left_dist]
        exact Rel.same _ fun ke _ => Rel.same _ fun k _ =>
          Rel.pure ⟨by rw [hT.1], rfl, rfl, rfl, hQ, hT.snoc_embed cl ke k hc.1 hc.2⟩
      · simp only [hFc, if_neg hc, hAb, isBad, hM, hIdeal, pairCS, lrun, recC, Bool.false_eq_true,
          if_false, List.append_nil, Bool.or_false, Dist.bind_assoc, Dist.bind_pure_left_dist]
        exact Rel.same _ fun ke _ => Rel.same _ fun k _ =>
          Rel.pure ⟨by rw [hT.1], rfl, rfl, rfl, hQ, hT.snoc _ hc⟩
  | csign i m =>
      by_cases hc : i = is ∧
          (match T[i]? with | some e => good P0 p e.1 | none => false) = true
      · obtain ⟨rfl, hg⟩ := hc
        cases hS : S[i]? with
        | none => rw [hT.get_none hS] at hg; cases hg
        | some e =>
            obtain ⟨e', a1, a2, -⟩ := hT.get_some hS
            rw [a1] at hg
            simp only [a2] at hg
            obtain ⟨k, rfl, -, k2, -⟩ := (hT.2.2 i e hS).1 ⟨rfl, hg⟩
            simp only [hFc, a1, a2, hg, and_self, if_true, hAb, isBad, hM, hIdeal, hS, pairCS, lrun,
              recC, Bool.false_eq_true, if_false, Bool.or_false, Dist.bind_assoc,
              Dist.bind_pure_left_dist, k2]
            exact Rel.same _ fun s _ => Rel.pure ⟨rfl, rfl, rfl, rfl, fun m' hm' => by
              rcases List.mem_append.mp hm' with h | h
              · exact List.mem_append_left _ (hQ m' h)
              · exact List.mem_append_right _ h, hT⟩
      · simp only [hFc, if_neg hc, hAb, isBad, hM, hIdeal, lrun, recC, Bool.false_eq_true,
          if_false, Bool.or_false]
        cases hS : S[i]? with
        | none => rw [hT.get_none hS]; exact Rel.nil
        | some e =>
            obtain ⟨e', a1, a2, -, -, a5⟩ := hT.get_some hS
            have he : e' = e := a5 fun hh => hc ⟨hh.1, by rw [a1]; simp only [a2]; exact hh.2⟩
            subst he
            rw [a1]
            simp only [Dist.bind_assoc, Dist.bind_pure_left_dist]
            exact Rel.same _ fun s _ => Rel.pure ⟨rfl, rfl, rfl, rfl,
              fun m' hm' => List.mem_append_left _ (hQ m' hm'), hT⟩
  | wrap i q' =>
      by_cases hB : isBad P0 P' p is (.wrap i q' : KQ Msg Sig (PKe × PKs)) (S, Q, b) = true
      · simp only [hFc, hAb, hbad, hB, if_true]
        exact Rel.nil
      · have hB' := hB
        simp only [hFc, hAb, hbad, hB, Bool.false_eq_true, if_false, hM, hIdeal, lrun, recC,
          List.append_nil, Bool.or_false]
        cases hS : S[i]? with
        | none =>
            rw [hT.get_none hS]
            simp only [Dist.bind_pure_left_dist]
            exact Rel.pure ⟨rfl, rfl, rfl, rfl, hQ, hT⟩
        | some e =>
            obtain ⟨e', a1, a2, -, -, a5⟩ := hT.get_some hS
            rw [a1]
            cases hl : (P0 ++ P').lookup q' with
            | none =>
                simp only [Dist.bind_pure_left_dist]
                exact Rel.pure ⟨rfl, rfl, rfl, rfl, hQ, hT⟩
            | some pe =>
                simp only [a2]
                by_cases hcond : (protectedCat (domPrins P0) e.1 && !(domPrins P0).contains q' &&
                    decide (0 < b)) = true
                · simp only [hcond, if_true, Dist.bind_assoc, Dist.bind_pure_left_dist]
                  exact Rel.same _ fun c _ => Rel.pure ⟨rfl, rfl, rfl, rfl, hQ, hT⟩
                · have he : e' = e := a5 fun hh => hB' (by
                    obtain ⟨rfl, hg⟩ := hh
                    rw [Bool.not_eq_true] at hcond
                    simp only [isBad, hS, hl, hg, decide_True, Bool.true_and, hcond, Bool.not_false])
                  subst he
                  simp only [hcond, Bool.false_eq_true, if_false, Dist.bind_assoc,
                    Dist.bind_pure_left_dist]
                  exact Rel.same _ fun c _ => Rel.pure ⟨rfl, rfl, rfl, rfl, hQ, hT⟩

end CatForger

/-! ## The forger -/

section Bound
variable [DecidableEq Msg] [Inhabited SKs] (ce : Cryptosystem Msg Msg Sig PKe SKe)
  (sg : Cryptosystem Msg Msg Sig PKs SKs) (kc : KCodec Msg (PKe × PKs) (SKe × SKs))
  (codec : Codec Msg Sig) (n : Nat) (P0 : Keystore (PKe × PKs) (SKe × SKs)) (m0 : Msg)
  (A : LFAdversary Msg Sig (PKe × PKs) (SKe × SKs)) (p : Principal) (j j' fuel : Nat)

/-- The forgery in an outcome: a signature, valid under the public key
    behind `is` (of a good category), from an entry of the final store
    that opens to a message not among `C`. -/
def extractC (P' : Keystore (PKe × PKs) (SKe × SKs)) (is : Nat) (y : Out Msg Sig (PKe × PKs))
    (T : Tbl (PKe × PKs) (SKe × SKs)) (C : List Msg) : Option (Msg × Sig) :=
  match T[is]? with
  | some e =>
      if good P0 p e.1 then
        y.2.1.hist.findSome? fun
          | .putBits c l _ =>
              match openEntry (ksIdeal (pairCS ce sg) kc (domPrins P0) P0 (pubView (P0 ++ P')))
                (pairCS ce sg) codec (tblDec (pairCS ce sg) T) y.2.1.log y.2.1.hist c l with
              | some o =>
                  if o.1 ∈ C then none
                  else (o.2.1.find? fun s => sg.verify e.2.1.2 o.1 s).map fun s => (o.1, s)
              | none => none
          | _ => none
      else none
  | none => none

/-- The forger for the handle `is`, before its output is extracted. -/
def catFPre (is K : Nat) : SP PKs Msg Sig (Keystore (PKe × PKs) (SKe × SKs) ×
    LFChoice Msg Sig (PKe × PKs) (SKe × SKs) ×
    (Out Msg Sig (PKe × PKs) × FS Msg PKe SKe PKs SKs)) :=
  .samp (genKeystoreOf (pairCS ce sg) [p] n) fun P' =>
    .samp (A ((P0 ++ P').map fun e => e.2.1)) fun a =>
      (toSP (hFc ce sg kc n P0 m0 p P' is)
        (idealLF (pairCS ce sg) kc codec P0 j j' fuel P' a) (([], [], K), [])).bind fun r =>
        .ret (P', a, r)

/-- **The forger against the signing half of the `is`-th generated
    category key** (in the ideal experiment with `K` fake wrappings). -/
def catF (is K : Nat) : SP PKs Msg Sig (Option (Msg × Sig)) :=
  (catFPre ce sg kc codec n P0 m0 A p j j' fuel is K).bind fun z =>
    .ret (extractC ce sg kc codec P0 p z.1 is z.2.2.1 z.2.2.2.1.1 z.2.2.2.2)

variable {P0 p}

/-- The extraction reads the visible part of the key table only. -/
theorem extractC_congr {P' : Keystore (PKe × PKs) (SKe × SKs)} {is : Nat}
    {ko : Option (PKs × SKs)} {T S : Tbl (PKe × PKs) (SKe × SKs)} (h : TRel P0 p is ko T S)
    (y : Out Msg Sig (PKe × PKs)) (C : List Msg) :
    extractC ce sg kc codec P0 p P' is y T C = extractC ce sg kc codec P0 p P' is y S C := by
  unfold extractC
  rw [h.dec ce sg]
  cases hS : S[is]? with
  | none => rw [h.get_none hS]
  | some e =>
      obtain ⟨e', a1, a2, a3, -⟩ := h.get_some hS
      rw [a1]; simp only [a2, a3]

/-- **A forgery under the key behind `is` is extracted**: a win at
    `is` whose monitored run satisfies the postcondition of
    `lfTree_tri` yields a forgery on a message never signed with that
    key. -/
theorem winAt_extract {P' : Keystore (PKe × PKs) (SKe × SKs)} {is : Nat}
    (y : Out Msg Sig (PKe × PKs)) (ms : MS Msg (PKe × PKs) (SKe × SKs))
    (hpost : LFPost codec P0 is y ms)
    (hw : winAt (pairCS ce sg) kc codec P0 p P' is (y, ms.1) = true) :
    (extractC ce sg kc codec P0 p P' is y ms.1.1 ms.2.1).isSome = true := by
  unfold winAt at hw
  unfold extractC
  cases hT : ms.1.1[is]? with
  | none => simp [hT] at hw
  | some e =>
      simp only [hT, Bool.and_eq_true, List.any_eq_true] at hw
      obtain ⟨⟨hprot, hpc⟩, it, hit, hw⟩ := hw
      have hg : good P0 p e.1 = true := by simp only [good, hprot, hpc, Bool.and_self]
      simp only [hg, if_true]
      refine findSome?_isSome_of_mem hit ?_
      cases it with
      | skip => cases hw
      | putCK _ _ _ _ => cases hw
      | putBits c l vk =>
          simp only at hw ⊢
          cases ho : openEntry (ksIdeal (pairCS ce sg) kc (domPrins P0) P0 (pubView (P0 ++ P')))
              (pairCS ce sg) codec (tblDec (pairCS ce sg) ms.1.1) y.2.1.log y.2.1.hist c l with
          | none => simp [ho] at hw
          | some o =>
              simp only [ho, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hw
              obtain ⟨⟨s, hs, hv⟩, hfresh⟩ := hw
              obtain ⟨-, -, -, hd⟩ := openEntry_some (pairCS ce sg) codec ho
              have hC : o.1 ∉ ms.2.1 := fun hm => by
                obtain ⟨x, hx, hx'⟩ := sig_logged codec hpost hT hprot _ hm
                rw [hx, codec.decode_encode] at hd
                cases hd; exact hfresh hx'
              simp only [hC, if_false]
              obtain ⟨s', hs'⟩ := find?_isSome_of_mem (p := fun s => sg.verify e.2.1.2 o.1 s) hs hv
              simp [hs']

/-- The phase-2 terms of the adversary contain no `comp` node. -/
def LFAdversary.CompFree (P0 : Keystore (PKe × PKs) (SKe × SKs))
    (A : LFAdversary Msg Sig (PKe × PKs) (SKe × SKs)) : Prop :=
  ∀ pubs a, a ∈ (A pubs).map Prod.fst → ∀ h a', a' ∈ (a.2.2 (advSKs P0) h).map Prod.fst →
    compTriples a'.1 = []

/-- What the coupling says about the forger's outcome alone. -/
def CValid (is : Nat)
    (r : (Out Msg Sig (PKe × PKs) × FS Msg PKe SKe PKs SKs) × (Option (PKs × SKs) × List Msg)) :
    Prop :=
  (∀ m ∈ r.2.2, m ∈ r.1.2.2) ∧ ∀ e, r.1.2.1.1[is]? = some e → good P0 p e.1 = true →
    ∃ k, r.2.1 = some k ∧ e.2.1.2 = k.1

theorem CJ.valid {is : Nat}
    {r : (Out Msg Sig (PKe × PKs) × FS Msg PKe SKe PKs SKs) × (Option (PKs × SKs) × List Msg)}
    {ms : MS Msg (PKe × PKs) (SKe × SKs)} (h : CJ P0 p is (r.1.2, r.2) ms) :
    CValid (P0 := P0) (p := p) is r := by
  obtain ⟨-, -, -, hQ, hT⟩ := h
  refine ⟨hQ, fun e' he' hg => ?_⟩
  cases hS : ms.1.1[is]? with
  | none => rw [hT.get_none hS] at he'; cases he'
  | some e =>
      obtain ⟨e'', a1, a2, a3, -, a5⟩ := hT.get_some hS
      rw [a1] at he'; cases he'
      rw [a2] at hg
      obtain ⟨k, b1, b2, -⟩ := (hT.2.2 is e hS).1 ⟨rfl, hg⟩
      exact ⟨k, b1, by rw [a3]; exact b2⟩

/-- A valid outcome with an extracted forgery wins the EUF-CMA game. -/
theorem extract_wins {P' : Keystore (PKe × PKs) (SKe × SKs)} {is : Nat}
    (r : (Out Msg Sig (PKe × PKs) × FS Msg PKe SKe PKs SKs) × (Option (PKs × SKs) × List Msg))
    (hV : CValid (P0 := P0) (p := p) is r) :
    Dist.prob (Dist.pure (extractC ce sg kc codec P0 p P' is r.1.1 r.1.2.1.1 r.1.2.2).isSome)
        (fun b => b) ≤
      Dist.prob (fin sg n (fun out k Q => Dist.pure (eufWin sg k.1 out Q))
        (extractC ce sg kc codec P0 p P' is r.1.1 r.1.2.1.1 r.1.2.2, r.2)) (fun b => b) := by
  cases hex : extractC ce sg kc codec P0 p P' is r.1.1 r.1.2.1.1 r.1.2.2 with
  | none => exact Frac.zero_le _
  | some ms =>
      obtain ⟨m, s⟩ := ms
      have hex' := hex
      unfold extractC at hex'
      cases hT : r.1.2.1.1[is]? with
      | none => simp [hT] at hex'
      | some e =>
          simp only [hT] at hex'
          by_cases hg : good P0 p e.1 = true
          · simp only [hg, if_true] at hex'
            obtain ⟨k, hk, hk1⟩ := hV.2 e hT hg
            obtain ⟨it, -, hit⟩ := findSome?_some hex'
            have hwin : eufWin sg k.1 (some (m, s)) r.2.2 = true := by
              cases it with
              | skip => cases hit
              | putCK _ _ _ _ => cases hit
              | putBits c l vk =>
                  simp only at hit
                  split at hit
                  · rename_i o _
                    split at hit
                    · cases hit
                    · rename_i hC
                      cases hf : o.2.1.find? (fun s => sg.verify e.2.1.2 o.1 s) with
                      | none => simp [hf] at hit
                      | some s0 =>
                          simp only [hf, Option.map, Option.some.injEq, Prod.mk.injEq] at hit
                          obtain ⟨rfl, rfl⟩ := hit
                          have hv := (find?_some_mem hf).2
                          simp only [eufWin, ← hk1, hv, Bool.true_and, decide_eq_true_eq]
                          exact fun h => hC (hV.1 _ h)
                  · cases hit
            simp only [fin, hk, hwin]
            exact Frac.le_refl _
          · simp [hg] at hex'

variable (P0 p)

/-- **Forgeries under a category key reduce to EUF-CMA.**  In the ideal
    experiment with `K` fake wrappings, for `p ∉ P0` and phase-2 terms
    without `comp` nodes, the probability of a forgery under the
    `is`-th generated category key (`is < K`) is at most the EUF-CMA
    advantage, against `sg`, of the forger `catF`. -/
theorem winAt_le_catF (is K : Nat) (hK : is < K) (hp : p ∉ domPrins P0)
    (hA : LFAdversary.CompFree P0 A) :
    Dist.prob (lfIdealWith (pairCS ce sg) kc codec n P0 A p j j' fuel m0 K fun P' r =>
        Dist.pure (winAt (pairCS ce sg) kc codec P0 p P' is r)) (fun b => b) ≤
      eufAdv sg n (catF ce sg kc codec n P0 m0 A p j j' fuel is K) := by
  refine Frac.le_trans ?_ (Frac.le_of_equiv (Frac.equiv_symm (eufAdv_lazy sg n _)))
  unfold catF catFPre lfIdealWith
  simp only [lrun_bind, lrun, Dist.bind_assoc, Dist.bind_pure_left_dist]
  refine Dist.prob_bind_le fun P' hP' => Dist.prob_bind_le fun a ha => ?_
  obtain ⟨hdom, -⟩ := genKeystoreOf_spec _ n [p] P' hP'
  obtain ⟨pe, rfl⟩ : ∃ pe, P' = [(p, pe)] := by
    match P', hdom with
    | [e], h =>
        obtain ⟨q, pe⟩ := e
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
        exact ⟨pe, by rw [h]⟩
  -- the monitored key module
  have s1 : Dist.prob (Dist.bind (run (hIdeal (pairCS ce sg) kc n P0 [(p, pe)] m0)
        (idealLF (pairCS ce sg) kc codec P0 j j' fuel [(p, pe)] a) ([], [], K)) fun r =>
        Dist.pure (winAt (pairCS ce sg) kc codec P0 p [(p, pe)] is r)) (fun b => b) ≤
      Dist.prob (Dist.bind (run (hM (pairCS ce sg) kc n P0 [(p, pe)] m0 p is)
        (idealLF (pairCS ce sg) kc codec P0 j j' fuel [(p, pe)] a) (([], [], K), [], false))
        fun y => Dist.pure (winAt (pairCS ce sg) kc codec P0 p [(p, pe)] is (y.1, y.2.1)))
        (fun b => b) := by
    refine Rel.le (run_rel (fun s ms => s = ms.1) (fun q s s' hs => ?_) _ _ _ rfl)
      (fun y => (y.1, y.2.1)) (fun x y hxy => Prod.ext hxy.1 hxy.2) fun x y hxy => ?_
    · subst hs
      exact Rel.symm' (Rel.map
        (R := fun (m : KR Msg Sig (PKe × PKs) q × MS Msg (PKe × PKs) (SKe × SKs))
          (i : KR Msg Sig (PKe × PKs) q × IState Msg (PKe × PKs) (SKe × SKs)) =>
          i.1 = m.1 ∧ i.2 = m.2.1)
        (f := fun r => (r.1, (r.2, s'.2.1 ++ recC is q, s'.2.2 || isBad P0 [(p, pe)] p is q s'.1)))
        fun y _ => ⟨rfl, rfl⟩)
    · rw [show x = (y.1, y.2.1) from Prod.ext hxy.1 hxy.2]; exact Frac.le_refl _
  -- the flag is not set, and a win yields a forgery
  have s2 : Dist.prob (Dist.bind (run (hM (pairCS ce sg) kc n P0 [(p, pe)] m0 p is)
        (idealLF (pairCS ce sg) kc codec P0 j j' fuel [(p, pe)] a) (([], [], K), [], false))
        fun y => Dist.pure (winAt (pairCS ce sg) kc codec P0 p [(p, pe)] is (y.1, y.2.1)))
        (fun b => b) ≤
      Dist.prob (Dist.bind (run (hM (pairCS ce sg) kc n P0 [(p, pe)] m0 p is)
        (idealLF (pairCS ce sg) kc codec P0 j j' fuel [(p, pe)] a) (([], [], K), [], false))
        fun y => if (fun ms : MS Msg (PKe × PKs) (SKe × SKs) => ms.2.2) y.2 then [] else
          Dist.pure (extractC ce sg kc codec P0 p [(p, pe)] is y.1 y.2.1.1 y.2.2.1).isSome)
        (fun b => b) := by
    refine Dist.prob_bind_le fun y hy => ?_
    have hpost := lfTree_tri codec hp hK a j j' fuel (hA _ a ha) K (Nat.le_refl _) y hy
    simp only [hpost.1, Bool.false_eq_true, if_false]
    cases hw : winAt (pairCS ce sg) kc codec P0 p [(p, pe)] is (y.1, y.2.1) with
    | false => exact Frac.zero_le _
    | true => rw [winAt_extract ce sg kc codec y.1 y.2 hpost hw]; exact Frac.le_refl _
  -- abort instead of setting the flag
  have s3 := abort_le (h := hM (pairCS ce sg) kc n P0 [(p, pe)] m0 p is)
    (fun ms : MS Msg (PKe × PKs) (SKe × SKs) => ms.2.2)
    (fun q ms => isBad P0 [(p, pe)] p is q ms.1)
    (fun q s y hy hb => by
      obtain ⟨r, -, rfl⟩ := hM_mem hy
      rcases hb with hb | hb <;> simp [hb])
    (fun y => Dist.pure (extractC ce sg kc codec P0 p [(p, pe)] is y.1 y.2.1.1 y.2.2.1).isSome)
    (idealLF (pairCS ce sg) kc codec P0 j j' fuel [(p, pe)] a) (([], [], K), [], false)
  -- the forger
  have hJ0 : CJ P0 p is ((([], [], K), []), ((none : Option (PKs × SKs)), ([] : List Msg)))
      ((([], [], K), [], false) : MS Msg (PKe × PKs) (SKe × SKs)) :=
    ⟨rfl, rfl, rfl, fun _ h => (by cases h), rfl, fun _ => rfl, fun j e h => (by simp at h)⟩
  have s4 := Rel.le' (Rel.symm' (toSP_rel sg n (CJ P0 p is)
      (fun q t st s hJ => hFc_rel ce sg kc n m0 [(p, pe)] q t st s hJ)
      (idealLF (pairCS ce sg) kc codec P0 j j' fuel [(p, pe)] a) (([], [], K), []) (none, [])
      (([], [], K), [], false) hJ0))
    (fun r => Dist.pure (extractC ce sg kc codec P0 p [(p, pe)] is r.1.1 r.1.2.1.1 r.1.2.2).isSome)
    (CValid (P0 := P0) (p := p) is)
    (K := fun y => Dist.pure (extractC ce sg kc codec P0 p [(p, pe)] is y.1 y.2.1.1 y.2.2.1).isSome)
    (K1 := fun r => fin sg n (fun out k Q => Dist.pure (eufWin sg k.1 out Q))
      (extractC ce sg kc codec P0 p [(p, pe)] is r.1.1 r.1.2.1.1 r.1.2.2, r.2))
    (fun x y hxy => ⟨hxy.2.valid, by
      have e : extractC ce sg kc codec P0 p [(p, pe)] is y.1.1 y.1.2.1.1 y.1.2.2 =
          extractC ce sg kc codec P0 p [(p, pe)] is x.1 x.2.1.1 x.2.2.1 := by
        rw [hxy.1, hxy.2.1, extractC_congr ce sg kc codec hxy.2.2.2.2.2]
      simp only [e]; exact Frac.equiv_refl _⟩)
    (fun r hV => extract_wins ce sg kc codec n r hV)
  exact Frac.le_trans s1 (Frac.le_trans s2 (Frac.le_trans s3 s4))

/-- **The union bound over the first `K` category keys.** -/
theorem winI_le_catF (K : Nat) (hp : p ∉ domPrins P0) (hA : LFAdversary.CompFree P0 A) :
    Dist.prob (lfIdealWith (pairCS ce sg) kc codec n P0 A p j j' fuel m0 K fun P' r =>
        Dist.pure (winI (pairCS ce sg) kc codec P0 p P' K r)) (fun b => b) ≤
      Frac.sum ((List.range K).map fun i =>
        eufAdv sg n (catF ce sg kc codec n P0 m0 A p j j' fuel i K)) := by
  rw [lfIdealWith_joint]
  refine Frac.le_trans (prob_bind_le_sum
    (fun i x => Dist.pure (winAt (pairCS ce sg) kc codec P0 p x.1 i x.2.2)) (List.range K)
    fun x _ => ?_) (Frac.sum_le_sum fun i hi => ?_)
  · cases hw : winI (pairCS ce sg) kc codec P0 p x.1 K x.2.2 with
    | false => exact Frac.zero_le _
    | true =>
        obtain ⟨i, hi, hwi⟩ := List.any_eq_true.mp hw
        exact one_le_sum
          (fun i => Dist.prob (Dist.pure (winAt (pairCS ce sg) kc codec P0 p x.1 i x.2.2))
            fun b => b) hi
          (by show Frac.one ≤ Dist.prob (Dist.pure (winAt (pairCS ce sg) kc codec P0 p x.1 i x.2.2))
                fun b => b
              rw [hwi]; exact Frac.le_refl _)
  · have := winAt_le_catF ce sg kc codec n P0 m0 A p j j' fuel i K (mem_range_lt hi) hp hA
    rw [lfIdealWith_joint] at this; exact this

end Bound

end KForgery

#print axioms KForgery.winAt_le_catF
#print axioms KForgery.winI_le_catF
