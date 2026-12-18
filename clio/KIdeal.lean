import KStore

/-! # The ideal category-key policy and key module

`ksIdeal` / `hIdeal` are the proof-side counterparts of `ksReal` /
`hReal`:

* the key of a *protected* category (no member in `adv = dom P0`) is
  looked up in the log of created keys, by the signed content of the
  latest store entry, and used through its handle: no private
  decryption key of an honest principal is used any more (their
  signing keys still sign the entries);
* the key module records the messages signed with principal keys, and
  its `chk` rejects a history containing a *forged* entry: one for a
  protected category whose signature verifies under a member's public
  key but whose content was never signed; the run then freezes;
* the first `cnt` wrappings of protected category keys for honest
  principals encrypt the fixed message `m0` instead of the key.

`fetch_rel` (here): under the invariant `Inv`, the real and the ideal
`fetch_ck` agree.  `real_le_ideal` / `ideal_le_real` (`KHop.lean`): for
`cnt = 0`, a real run and an ideal run from the same state have the
same acceptance probabilities up to the probability that the ideal run
ends with a forged entry in the store. -/

namespace KStore
open OP

variable {Msg Sig PK SK : Type}

section Defs
variable [DecidableEq Msg] (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK)
  (adv : List Principal)

/-- **Ideal `fetch_ck`.**  Protected category: the latest entry must
    verify, and its content must be in the log, which gives the handle.
    Any other category: the real `fetch_ck` with the decryption keys of
    `D` (the adversary's keystore). -/
def fetchIdeal (D : Keystore PK SK) (pv : PubView PK) (log : Log Msg) (h : Hist Msg Sig PK)
    (cl : Clause) : Option (Tok PK SK) :=
  if protectedCat adv cl then
    match lastCK h cl with
    | some (c, pk, ws, some s) =>
        if (signer pv cl).isSome && verifies cs pv cl (kc.encCK (c, pk, ws)) s then
          (log.find? fun e => decide (e.1 = kc.encCK (c, pk, ws))).map fun e => (pk, .inr e.2)
        else none
    | _ => none
  else fetchWith cs kc D pv h cl

/-- A forged entry: a category-key entry for a protected category whose
    signature verifies under a member's public key although its content
    is not among the signed messages `Q`. -/
def forged (pv : PubView PK) (Q : List Msg) : Interaction Msg Sig PK → Bool
  | .putCK c pk ws (some s) =>
      protectedCat adv c && verifies cs pv c (kc.encCK (c, pk, ws)) s &&
        !decide (kc.encCK (c, pk, ws) ∈ Q)
  | _ => false

/-- **The ideal policy.** -/
def ksIdeal (D : Keystore PK SK) (pv : PubView PK) : KS Msg Sig PK SK where
  fetch := fetchIdeal cs kc adv D pv
  ok := fun h => .ask (.chk h) .ret

/-- The state of the ideal key module: key table, signed messages,
    remaining fake wrappings. -/
abbrev IState (Msg PK SK : Type) := Tbl PK SK × List Msg × Nat

/-- **The ideal key module** for the keystore `P0 ++ P'` (adversary
    principals `dom P0`). -/
def hIdeal (n : Nat) (P0 P' : Keystore PK SK) (m0 : Msg) :
    GP.Handler (KQ Msg Sig PK) (KR Msg Sig PK) (IState Msg PK SK)
  | .cgen cl, s => Dist.bind (cs.gen n) fun k =>
      Dist.pure ((k.1, s.1.length), (s.1 ++ [(cl, k)], s.2))
  | .wrap i p, s =>
      match s.1[i]?, (P0 ++ P').lookup p with
      | some e, some pe =>
          if protectedCat (domPrins P0) e.1 && !(domPrins P0).contains p && decide (0 < s.2.2) then
            Dist.bind (cs.enc pe.1 m0) fun c => Dist.pure (some c, (s.1, s.2.1, s.2.2 - 1))
          else Dist.bind (cs.enc pe.1 (kc.encSK e.2.2)) fun c => Dist.pure (some c, s)
      | _, _ => Dist.pure (none, s)
  | .psign p m, s =>
      match (P0 ++ P').lookup p with
      | some (_, some sk) => Dist.bind (cs.sign sk m) fun sg =>
          Dist.pure (some sg, (s.1, s.2.1 ++ [m], s.2.2))
      | _ => Dist.pure (none, s)
  | .csign i m, s =>
      match s.1[i]? with
      | some e => Dist.bind (cs.sign e.2.2 m) fun sg => Dist.pure (sg, s)
      | none => []
  | .cdec, s => Dist.pure (tblDec cs s.1, s)
  | .chk h, s =>
      Dist.pure (!h.any (forged cs kc (domPrins P0) (pubView (P0 ++ P')) s.2.1), s)

end Defs

/-! ## Categories -/

theorem catEq_contains {c d : Clause} (h : catEq c d = true) (p : Principal) :
    c.contains p = d.contains p := by
  simp only [catEq, Bool.and_eq_true, List.all_eq_true] at h
  rw [Bool.eq_iff_iff]
  simp only [List.contains, List.elem_eq_mem, decide_eq_true_eq] at h ⊢
  exact ⟨fun hp => by simpa using h.1 p hp, fun hp => by simpa using h.2 p hp⟩

theorem protectedCat_catEq (adv : List Principal) {c d : Clause} (h : catEq c d = true) :
    protectedCat adv c = protectedCat adv d := by
  rw [Bool.eq_iff_iff]
  simp only [protectedCat, List.all_eq_true]
  constructor
  · intro hc p hp; exact hc p (by have := catEq_contains h p; simp_all)
  · intro hc p hp; exact hc p (by have := catEq_contains h p; simp_all)

theorem verifies_catEq (cs : Cryptosystem Msg Msg Sig PK SK) (pv : PubView PK) {c d : Clause}
    (h : catEq c d = true) (m : Msg) (s : Sig) : verifies cs pv c m s = verifies cs pv d m s := by
  unfold verifies; congr 1; funext e; rw [catEq_contains h]

/-- The latest entry for a category is an entry of that category. -/
theorem lastCK_catEq (cl : Clause) : ∀ (h : Hist Msg Sig PK)
    (acc : Option (Clause × PK × List (Principal × Msg) × Option Sig))
    (r : Clause × PK × List (Principal × Msg) × Option Sig),
    h.foldl (fun acc i => match i with
      | .putCK c pk ws s => if catEq cl c then some (c, pk, ws, s) else acc
      | _ => acc) acc = some r →
    acc = some r ∨ (catEq cl r.1 = true ∧ Interaction.putCK r.1 r.2.1 r.2.2.1 r.2.2.2 ∈ h)
  | [], _, _, h => Or.inl h
  | i :: rest, acc, r, h => by
      simp only [List.foldl_cons] at h
      rcases lastCK_catEq cl rest _ r h with h' | ⟨h1, h2⟩
      · cases i with
        | skip => exact Or.inl h'
        | putBits _ _ _ => exact Or.inl h'
        | putCK c pk ws s =>
            simp only at h'
            split at h'
            · rename_i hc
              cases h'
              exact Or.inr ⟨hc, List.mem_cons_self _ _⟩
            · exact Or.inl h'
      · exact Or.inr ⟨h1, List.mem_cons_of_mem _ h2⟩

theorem lastCK_mem {h : Hist Msg Sig PK} {cl : Clause}
    {r : Clause × PK × List (Principal × Msg) × Option Sig} (hr : lastCK h cl = some r) :
    catEq cl r.1 = true ∧ Interaction.putCK r.1 r.2.1 r.2.2.1 r.2.2.2 ∈ h := by
  rcases lastCK_catEq cl h none r hr with h' | h'
  · cases h'
  · exact h'

/-! ## List lemmas -/

theorem find?_append_some' {α : Type} (p : α → Bool) {x : α} : ∀ (l l' : List α),
    l.find? p = some x → (l ++ l').find? p = some x
  | [], _, h => by cases h
  | a :: l, l', h => by
      simp only [List.cons_append, List.find?_cons] at h ⊢
      split
      · rename_i hp; rw [hp] at h; exact h
      · rename_i hp; rw [hp] at h; exact find?_append_some' p l l' h

theorem find?_append_none' {α : Type} (p : α → Bool) : ∀ (l l' : List α),
    l.find? p = none → (l ++ l').find? p = l'.find? p
  | [], _, _ => rfl
  | a :: l, l', h => by
      simp only [List.cons_append, List.find?_cons] at h ⊢
      split
      · rename_i hp; rw [hp] at h; cases h
      · rename_i hp; rw [hp] at h; exact find?_append_none' p l l' h

theorem find?_some_mem {α : Type} {p : α → Bool} : ∀ {l : List α} {x : α},
    l.find? p = some x → x ∈ l ∧ p x = true
  | [], _, h => by cases h
  | a :: l, x, h => by
      simp only [List.find?_cons] at h
      split at h
      · rename_i hp; cases h; exact ⟨List.mem_cons_self _ _, hp⟩
      · obtain ⟨h1, h2⟩ := find?_some_mem h; exact ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem find?_none_all {α : Type} {p : α → Bool} : ∀ {l : List α},
    l.find? p = none → ∀ x ∈ l, p x = false
  | [], _, _, hx => by cases hx
  | a :: l, h, x, hx => by
      simp only [List.find?_cons] at h
      split at h
      · cases h
      · rename_i hp
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hp
        · exact find?_none_all h x hx

theorem find?_isSome_of_mem {α : Type} {p : α → Bool} {l : List α} {x : α} (hx : x ∈ l)
    (hp : p x = true) : ∃ y, l.find? p = some y := by
  cases h : l.find? p with
  | some y => exact ⟨y, rfl⟩
  | none => rw [find?_none_all h x hx] at hp; cases hp

theorem any_false_mem {α : Type} {p : α → Bool} : ∀ {l : List α}, l.any p = false →
    ∀ x ∈ l, p x = false
  | [], _, _, hx => by cases hx
  | a :: l, h, x, hx => by
      simp only [List.any_cons, Bool.or_eq_false_iff] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · exact any_false_mem h.2 x hx

theorem signer_pubView (P : Keystore PK SK) (cl : Clause) :
    signer (pubView P) cl =
      (P.find? fun e => e.2.2.isSome && cl.contains e.1).map (·.1) := by
  unfold signer pubView
  induction P with
  | nil => rfl
  | cons e P ih =>
      simp only [List.map_cons, List.find?_cons]
      cases (e.2.2.isSome && cl.contains e.1) with
      | true => rfl
      | false => exact ih

/-! ## Real runs and ideal runs -/

section Hop
variable [DecidableEq Msg] (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK)
  (codec : Codec Msg Sig) (n : Nat) (P0 P' : Keystore PK SK) (m0 : Msg)

/-- The hypotheses on the keystores: the adversary holds the private
    key of each of its principals; the honest principals are fresh and
    pairwise distinct (`look`); their keys decrypt correctly. -/
structure HonestOK : Prop where
  priv : ∀ e ∈ P0, e.2.2.isSome = true
  disj : ∀ e ∈ P', e.1 ∉ domPrins P0
  look : ∀ e ∈ P', (P0 ++ P').lookup e.1 = some e.2
  corr : ∀ e ∈ P', ∃ sk, e.2.2 = some sk ∧
    ∀ m c, c ∈ (cs.enc e.2.1 m).map Prod.fst → cs.dec sk c = m

/-- A real token and an ideal token for the same key. -/
def TokRel (T : Tbl PK SK) (t t' : Tok PK SK) : Prop :=
  t.1 = t'.1 ∧ (t.2 = t'.2 ∨ ∃ sk i e, t.2 = .inl sk ∧ t'.2 = .inr i ∧ T[i]? = some e ∧ e.2.2 = sk)

/-- The wrapped keys `ws` unwrap to `sk` for the member of `cl` that
    the real `fetch_ck` uses. -/
def WrapOK (cl : Clause) (sk : SK) (ws : List (Principal × Msg)) : Prop :=
  ∀ p pkp skp, (P0 ++ P').find? (fun e => e.2.2.isSome && cl.contains e.1) =
      some (p, (pkp, some skp)) →
    ∃ w, ws.lookup p = some w ∧ kc.decSK (cs.dec skp w) = some sk

/-- The invariant of an ideal run without fake wrappings: logged
    entries are backed by the key table and unwrap correctly; signed
    messages are logged; the history contains no forged entry. -/
structure Inv (log : Log Msg) (h : Hist Msg Sig PK) (s : IState Msg PK SK) : Prop where
  cnt : s.2.2 = 0
  logOK : ∀ e ∈ log, ∃ c pk ws sk, e.1 = kc.encCK (c, pk, ws) ∧ s.1[e.2]? = some (c, (pk, sk)) ∧
    (protectedCat (domPrins P0) c = true → WrapOK cs kc P0 P' c sk ws)
  signed : ∀ m ∈ s.2.1, ∃ e ∈ log, e.1 = m
  nof : h.any (forged cs kc (domPrins P0) (pubView (P0 ++ P')) s.2.1) = false

variable {cs kc P0 P'}

theorem unprot_find (hok : HonestOK cs P0 P') {cl : Clause}
    (hp : protectedCat (domPrins P0) cl = false) :
    (P0 ++ P').find? (fun e => e.2.2.isSome && cl.contains e.1) =
      P0.find? (fun e => e.2.2.isSome && cl.contains e.1) := by
  have : ∃ a, a ∈ cl ∧ a ∈ domPrins P0 := by
    apply Classical.byContradiction
    intro hne
    have : protectedCat (domPrins P0) cl = true := by
      simp only [protectedCat, List.all_eq_true]
      intro a ha
      cases hc : (domPrins P0).contains a with
      | false => rfl
      | true => exact absurd ⟨a, ha, by simpa using hc⟩ hne
    rw [this] at hp; cases hp
  obtain ⟨a, ha, hd⟩ := this
  simp only [domPrins, List.mem_map] at hd
  obtain ⟨e, he, rfl⟩ := hd
  obtain ⟨y, hy⟩ := find?_isSome_of_mem (p := fun e => e.2.2.isSome && cl.contains e.1) he
    (by simp [hok.priv e he, ha])
  rw [hy]; exact find?_append_some' _ _ _ hy

/-- **`fetch_ck`, real and ideal.**  Under the invariant both fail, or
    both succeed with tokens for the same key. -/
theorem fetch_rel (hok : HonestOK cs P0 P') {log : Log Msg} {h : Hist Msg Sig PK}
    {s : IState Msg PK SK} (hI : Inv cs kc P0 P' log h s) (cl : Clause) :
    (fetchWith cs kc (P0 ++ P') (pubView (P0 ++ P')) h cl = none ∧
      fetchIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P')) log h cl = none) ∨
    ∃ t t', fetchWith cs kc (P0 ++ P') (pubView (P0 ++ P')) h cl = some t ∧
      fetchIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P')) log h cl = some t' ∧
      TokRel s.1 t t' := by
  cases hp : protectedCat (domPrins P0) cl with
  | false =>
      have e : fetchIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P')) log h cl =
          fetchWith cs kc (P0 ++ P') (pubView (P0 ++ P')) h cl := by
        simp only [fetchIdeal, hp, fetchWith, unprot_find hok hp]
        rfl
      rw [e]
      cases fetchWith cs kc (P0 ++ P') (pubView (P0 ++ P')) h cl with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some t => exact Or.inr ⟨t, t, rfl, rfl, rfl, Or.inl rfl⟩
  | true =>
      simp only [fetchIdeal, hp, if_true, fetchWith]
      cases hl : lastCK h cl with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some r =>
          obtain ⟨c, pk, ws, sg⟩ := r
          obtain ⟨hcat, hmem⟩ := lastCK_mem hl
          simp only at hcat hmem
          cases sg with
          | none => exact Or.inl ⟨rfl, rfl⟩
          | some sg =>
              simp only
              cases hv : verifies cs (pubView (P0 ++ P')) cl (kc.encCK (c, pk, ws)) sg with
              | false =>
                  refine Or.inl ⟨?_, by simp⟩
                  split
                  · split
                    · split
                      · rfl
                      · rfl
                    · rfl
                  · rfl
              | true =>
                  have hnf' := any_false_mem hI.nof _ hmem
                  simp only [forged, ← protectedCat_catEq _ hcat, hp, ← verifies_catEq cs _ hcat, hv,
                    Bool.true_and, Bool.not_eq_true, Bool.not_eq_false', decide_eq_true_eq] at hnf'
                  obtain ⟨e0, he0, hm0⟩ := hI.signed _ hnf'
                  obtain ⟨e', he'⟩ := find?_isSome_of_mem
                    (p := fun e : Msg × Nat => decide (e.1 = kc.encCK (c, pk, ws))) he0 (by simp [hm0])
                  obtain ⟨hmem', hpe'⟩ := find?_some_mem he'
                  obtain ⟨c', pk', ws', sk, h1, h2, h3⟩ := hI.logOK e' hmem'
                  have hpe'' : e'.1 = kc.encCK (c, pk, ws) := by simpa using hpe'
                  have hinj := kc.encCK_inj _ _ (h1.symm.trans hpe'')
                  simp only [Prod.mk.injEq] at hinj
                  obtain ⟨rfl, rfl, rfl⟩ := hinj
                  have hpc : protectedCat (domPrins P0) c' = true := by
                    rw [← protectedCat_catEq _ hcat]; exact hp
                  have hpred : (fun e : Principal × (PK × Option SK) => e.2.2.isSome && cl.contains e.1) =
                      (fun e => e.2.2.isSome && c'.contains e.1) := by
                    funext e; rw [catEq_contains hcat]
                  rw [signer_pubView, he', hpred]
                  cases hf : (P0 ++ P').find? (fun e => e.2.2.isSome && c'.contains e.1) with
                  | none => exact Or.inl ⟨rfl, by simp⟩
                  | some e1 =>
                      obtain ⟨p, pkp, o⟩ := e1
                      obtain ⟨-, hpr⟩ := find?_some_mem hf
                      cases o with
                      | none => simp at hpr
                      | some skp =>
                          obtain ⟨w, hw1, hw2⟩ := h3 hpc p pkp skp hf
                          refine Or.inr ⟨(pk', .inl sk), (pk', .inr e'.2), ?_, ?_, rfl,
                            Or.inr ⟨sk, e'.2, _, rfl, rfl, h2, rfl⟩⟩
                          · simp only [hw1, hw2, if_true]
                          · simp
end Hop

end KStore
