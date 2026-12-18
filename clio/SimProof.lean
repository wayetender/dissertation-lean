import Sim

/-! # Correctness of the CTA simulator (Layer 4b, part 2)

For each challenge bit `b`, the lazy semantics `runL … b` of the
simulator's operations is coupled (`OP.Rel`) with the corresponding
operation of the real store of `Store.lean`, run on the side-`b`
projection of the simulator state. -/

namespace Sim
open OP Store CCA

variable {Msg Sig PKe SKe PKs SKs : Type}

@[simp] theorem pairCS_gen (ce : Cryptosystem Msg Msg Sig PKe SKe)
    (sg : Cryptosystem Msg Msg Sig PKs SKs) (n : Nat) :
    (pairCS ce sg).gen n = Dist.bind (ce.gen n) fun e => Dist.bind (sg.gen n) fun s =>
      Dist.pure ((e.1, s.1), (e.2, s.2)) := rfl
@[simp] theorem pairCS_enc (ce : Cryptosystem Msg Msg Sig PKe SKe)
    (sg : Cryptosystem Msg Msg Sig PKs SKs) (pk : PKe × PKs) (m : Msg) :
    (pairCS ce sg).enc pk m = ce.enc pk.1 m := rfl
@[simp] theorem pairCS_dec (ce : Cryptosystem Msg Msg Sig PKe SKe)
    (sg : Cryptosystem Msg Msg Sig PKs SKs) (sk : SKe × SKs) (c : Msg) :
    (pairCS ce sg).dec sk c = ce.dec sk.1 c := rfl
@[simp] theorem pairCS_sign (ce : Cryptosystem Msg Msg Sig PKe SKe)
    (sg : Cryptosystem Msg Msg Sig PKs SKs) (sk : SKe × SKs) (m : Msg) :
    (pairCS ce sg).sign sk m = sg.sign sk.2 m := rfl
@[simp] theorem pairCS_verify (ce : Cryptosystem Msg Msg Sig PKe SKe)
    (sg : Cryptosystem Msg Msg Sig PKs SKs) (pk : PKe × PKs) (m : Msg) (s : Sig) :
    (pairCS ce sg).verify pk m s = sg.verify pk.2 m s := rfl

/-! ## The simulator keystore of a real keystore -/

/-- The simulator keystore corresponding to the real keystore `ck`:
    protected categories are numbered in order of creation. -/
def simCKgo (adv : List Principal) : Nat → CK (PKe × PKs) (SKe × SKs) → SCK PKe SKe PKs SKs
  | _, [] => []
  | i, e :: rest =>
      if protectedCat adv e.1 then (e.1, (e.2.1, (e.2.2.2, .inr i))) :: simCKgo adv (i + 1) rest
      else (e.1, (e.2.1, (e.2.2.2, .inl e.2.2.1))) :: simCKgo adv i rest

def simCK (adv : List Principal) (ck : CK (PKe × PKs) (SKe × SKs)) : SCK PKe SKe PKs SKs :=
  simCKgo adv 0 ck

/-- The challenge keys: the encryption keys of the protected categories. -/
def chalKeys (adv : List Principal) (ck : CK (PKe × PKs) (SKe × SKs)) : Keys PKe SKe :=
  (ck.filter fun e => protectedCat adv e.1).map fun e => (e.2.1.1, some e.2.2.1)

/-- A simulator key `k'` represents the real key `k` of category `cl`. -/
def KeyRel (adv : List Principal) (keys : Keys PKe SKe) (cl : Clause)
    (k' : SKey PKe SKe PKs SKs) (k : (PKe × PKs) × (SKe × SKs)) : Prop :=
  k'.1 = k.1 ∧ k'.2.1 = k.2.2 ∧
    match k'.2.2 with
    | .inl ske => ske = k.2.1 ∧ protectedCat adv cl = false
    | .inr i => keys[i]? = some (k.1.1, some k.2.1) ∧ protectedCat adv cl = true

inductive KeysRel (adv : List Principal) (keys : Keys PKe SKe) :
    List Clause → List (SKey PKe SKe PKs SKs) → List ((PKe × PKs) × (SKe × SKs)) → Prop
  | nil : KeysRel adv keys [] [] []
  | cons {cl : Clause} {cls : List Clause} {k' : SKey PKe SKe PKs SKs}
      {ks' : List (SKey PKe SKe PKs SKs)} {k : (PKe × PKs) × (SKe × SKs)}
      {ks : List ((PKe × PKs) × (SKe × SKs))} (h : KeyRel adv keys cl k' k)
      (t : KeysRel adv keys cls ks' ks) : KeysRel adv keys (cl :: cls) (k' :: ks') (k :: ks)

theorem protectedCat_catEq (adv : List Principal) {c d : Clause} (h : catEq c d = true) :
    protectedCat adv c = protectedCat adv d := by
  simp only [catEq, Bool.and_eq_true, List.all_eq_true] at h
  have key : ∀ {x y : Clause}, (∀ p ∈ y, x.contains p = true) → protectedCat adv x = true →
      protectedCat adv y = true := by
    intro x y hxy hx
    simp only [protectedCat, List.all_eq_true] at hx ⊢
    intro p hp
    exact hx p (by simpa using hxy p hp)
  cases h1 : protectedCat adv c <;> cases h2 : protectedCat adv d <;> try rfl
  · rw [key h.1 h2] at h1; cases h1
  · rw [key h.2 h1] at h2; cases h2

theorem KeyRel.mono {adv : List Principal} {keys : Keys PKe SKe} {cl : Clause}
    {k' : SKey PKe SKe PKs SKs} {k : (PKe × PKs) × (SKe × SKs)} (h : KeyRel adv keys cl k' k)
    (more : Keys PKe SKe) : KeyRel adv (keys ++ more) cl k' k := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  split
  · rename_i ske he; rw [he] at h3; exact h3
  · rename_i i he
    rw [he] at h3
    refine ⟨?_, h3.2⟩
    have hlt : i < keys.length := by
      rcases Nat.lt_or_ge i keys.length with h' | h'
      · exact h'
      · have := h3.1; rw [List.getElem?_eq_none h'] at this; cases this
    rw [List.getElem?_append hlt]; exact h3.1

theorem KeysRel.mono {adv : List Principal} {keys : Keys PKe SKe} {cls : List Clause}
    {ks' : List (SKey PKe SKe PKs SKs)} {ks : List ((PKe × PKs) × (SKe × SKs))}
    (h : KeysRel adv keys cls ks' ks) (more : Keys PKe SKe) :
    KeysRel adv (keys ++ more) cls ks' ks := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.mono more) ih

theorem lookup_rel (adv : List Principal) (cl : Clause) :
    ∀ (ck : CK (PKe × PKs) (SKe × SKs)) (pre : Keys PKe SKe),
      (ckLookup ck cl = none → sLookup (simCKgo adv pre.length ck) cl = none) ∧
      (∀ k, ckLookup ck cl = some k → ∃ k', sLookup (simCKgo adv pre.length ck) cl = some k' ∧
        KeyRel adv (pre ++ chalKeys adv ck) cl k' k)
  | [], _ => ⟨fun _ => rfl, fun k h => by cases h⟩
  | e :: rest, pre => by
      by_cases hp : protectedCat adv e.1 = true
      · have ih := lookup_rel adv cl rest (pre ++ [(e.2.1.1, some e.2.2.1)])
        have e1 : (pre ++ [(e.2.1.1, some e.2.2.1)]).length = pre.length + 1 := by simp
        have e2 : pre ++ chalKeys adv (e :: rest) =
            (pre ++ [(e.2.1.1, some e.2.2.1)]) ++ chalKeys adv rest := by
          simp [chalKeys, List.filter_cons, hp]
        rw [e1] at ih
        by_cases hc : catEq cl e.1 = true
        · refine ⟨fun h => ?_, fun k h => ?_⟩
          · simp [ckLookup, List.find?_cons, hc] at h
          · simp only [ckLookup, List.find?_cons, hc, Option.map_some', Option.some.injEq] at h
            subst h
            refine ⟨(e.2.1, (e.2.2.2, .inr pre.length)),
              by simp [sLookup, simCKgo, hp, List.find?_cons, hc], rfl, rfl, ?_⟩
            show (pre ++ chalKeys adv (e :: rest))[pre.length]? = _ ∧ _
            rw [e2, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
            simp [protectedCat_catEq adv hc, hp]
        · have hs : ∀ x, sLookup (simCKgo adv pre.length (e :: rest)) cl = x ↔
              sLookup (simCKgo adv (pre.length + 1) rest) cl = x := by
            intro x; simp [sLookup, simCKgo, hp, List.find?_cons, hc]
          have hk : ckLookup (e :: rest) cl = ckLookup rest cl := by
            simp [ckLookup, List.find?_cons, hc]
          rw [hk, e2]
          exact ⟨fun h => (hs _).mpr (ih.1 h), fun k h => by
            obtain ⟨k', a, b⟩ := ih.2 k h; exact ⟨k', (hs _).mpr a, b⟩⟩
      · have ih := lookup_rel adv cl rest pre
        have e2 : chalKeys adv (e :: rest) = chalKeys adv rest := by
          simp [chalKeys, List.filter_cons, hp]
        by_cases hc : catEq cl e.1 = true
        · refine ⟨fun h => ?_, fun k h => ?_⟩
          · simp [ckLookup, List.find?_cons, hc] at h
          · simp only [ckLookup, List.find?_cons, hc, Option.map_some', Option.some.injEq] at h
            subst h
            refine ⟨(e.2.1, (e.2.2.2, .inl e.2.2.1)),
              by simp [sLookup, simCKgo, hp, List.find?_cons, hc], rfl, rfl, ?_⟩
            simp [protectedCat_catEq adv hc, hp]
        · have hs : ∀ x, sLookup (simCKgo adv pre.length (e :: rest)) cl = x ↔
              sLookup (simCKgo adv pre.length rest) cl = x := by
            intro x; simp [sLookup, simCKgo, hp, List.find?_cons, hc]
          have hk : ckLookup (e :: rest) cl = ckLookup rest cl := by
            simp [ckLookup, List.find?_cons, hc]
          rw [hk, e2]
          exact ⟨fun h => (hs _).mpr (ih.1 h), fun k h => by
            obtain ⟨k', a, b⟩ := ih.2 k h; exact ⟨k', (hs _).mpr a, b⟩⟩

theorem fetch_rel (adv : List Principal) (ck : CK (PKe × PKs) (SKe × SKs)) :
    ∀ cls : List Clause,
      (fetchCKs ck cls = none → sFetchCKs (simCK adv ck) cls = none) ∧
      (∀ ks, fetchCKs ck cls = some ks → ∃ ks', sFetchCKs (simCK adv ck) cls = some ks' ∧
        KeysRel adv (chalKeys adv ck) cls ks' ks)
  | [] => ⟨fun h => (by cases h), fun ks h => by cases h; exact ⟨[], rfl, .nil⟩⟩
  | cl :: rest => by
      have hl := lookup_rel adv cl ck []
      have ih := fetch_rel adv ck rest
      simp only [List.length_nil, List.nil_append] at hl
      cases h1 : ckLookup ck cl with
      | none =>
          refine ⟨fun _ => ?_, fun ks h => ?_⟩
          · simp [sFetchCKs, simCK, hl.1 h1]
          · simp [fetchCKs, h1] at h
      | some k =>
          obtain ⟨k', a, b⟩ := hl.2 k h1
          cases h2 : fetchCKs ck rest with
          | none =>
              refine ⟨fun _ => ?_, fun ks h => ?_⟩
              · simp [sFetchCKs, ih.1 h2]
              · simp [fetchCKs, h1, h2] at h
          | some ks0 =>
              obtain ⟨ks0', a2, b2⟩ := ih.2 ks0 h2
              refine ⟨fun h => ?_, fun ks h => ?_⟩
              · simp [fetchCKs, h1, h2] at h
              · simp only [fetchCKs, h1, h2, Option.some.injEq] at h
                subst h
                exact ⟨k' :: ks0', by unfold simCK at a2 ⊢; simp [sFetchCKs, a, a2], .cons b b2⟩

theorem sAdvKeys_simCK (adv : List Principal) : ∀ (ck : CK (PKe × PKs) (SKe × SKs)) (i : Nat),
    sAdvKeys (simCKgo adv i ck) = advKeys adv ck
  | [], _ => rfl
  | e :: rest, i => by
      by_cases hp : protectedCat adv e.1 = true
      · simp [sAdvKeys, simCKgo, hp, advKeys, List.filter_cons, List.filterMap_cons]
        exact sAdvKeys_simCK adv rest (i + 1)
      · simp [sAdvKeys, simCKgo, hp, advKeys, List.filter_cons, List.filterMap_cons]
        exact sAdvKeys_simCK adv rest i

theorem simCKgo_append (adv : List Principal) (e : Clause × ((PKe × PKs) × (SKe × SKs))) :
    ∀ (ck : CK (PKe × PKs) (SKe × SKs)) (i : Nat),
      simCKgo adv i (ck ++ [e]) = simCKgo adv i ck ++
        [(e.1, (e.2.1, (e.2.2.2, if protectedCat adv e.1 then .inr (i + (chalKeys adv ck).length)
          else .inl e.2.2.1)))]
  | [], i => by
      by_cases hp : protectedCat adv e.1 = true <;> simp [simCKgo, hp, chalKeys]
  | e0 :: rest, i => by
      by_cases hp : protectedCat adv e0.1 = true
      · simp [simCKgo, hp, chalKeys, List.filter_cons, simCKgo_append adv e rest (i + 1)]
        split <;> simp [chalKeys] <;> omega
      · simp [simCKgo, hp, chalKeys, List.filter_cons, simCKgo_append adv e rest i]

theorem chalKeys_append (adv : List Principal) (ck ck' : CK (PKe × PKs) (SKe × SKs)) :
    chalKeys adv (ck ++ ck') = chalKeys adv ck ++ chalKeys adv ck' := by
  simp [chalKeys, List.filter_append]

/-! ## Lookups under keystore extension -/

theorem find?_append_some {α : Type} (p : α → Bool) {x : α} : ∀ (l l' : List α),
    l.find? p = some x → (l ++ l').find? p = some x
  | [], _, h => by cases h
  | a :: l, l', h => by
      simp only [List.cons_append, List.find?_cons] at h ⊢
      split
      · rename_i hp; rw [hp] at h; exact h
      · rename_i hp; rw [hp] at h; exact find?_append_some p l l' h

theorem find?_append_none {α : Type} (p : α → Bool) : ∀ (l l' : List α),
    l.find? p = none → (l ++ l').find? p = l'.find? p
  | [], _, _ => rfl
  | a :: l, l', h => by
      simp only [List.cons_append, List.find?_cons] at h ⊢
      split
      · rename_i hp; rw [hp] at h; cases h
      · rename_i hp; rw [hp] at h; exact find?_append_none p l l' h

theorem catEq_refl (c : Clause) : catEq c c = true := by simp [catEq]

theorem ckLookup_append_some {PK SK : Type} {ck : CK PK SK} {cl : Clause} {k : PK × SK}
    (ext : CK PK SK) (h : ckLookup ck cl = some k) : ckLookup (ck ++ ext) cl = some k := by
  unfold ckLookup at h ⊢
  cases hf : ck.find? (fun e => catEq cl e.1) with
  | none => rw [hf] at h; cases h
  | some e => rw [hf] at h; rw [find?_append_some _ _ _ hf]; exact h

theorem fetchCKs_append {PK SK : Type} {ck : CK PK SK} (ext : CK PK SK) :
    ∀ (cls : List Clause) (ks : List (PK × SK)), fetchCKs ck cls = some ks →
      fetchCKs (ck ++ ext) cls = some ks
  | [], _, h => h
  | cl :: rest, ks, h => by
      simp only [fetchCKs] at h ⊢
      cases h1 : ckLookup ck cl with
      | none => simp [h1] at h
      | some k =>
          cases h2 : fetchCKs ck rest with
          | none => simp [h1, h2] at h
          | some ks0 =>
              simp only [h1, h2] at h
              simp only [ckLookup_append_some ext h1, fetchCKs_append ext rest ks0 h2]
              exact h

section Core
variable [DecidableEq Msg] (ce : Cryptosystem Msg Msg Sig PKe SKe)
  (sg : Cryptosystem Msg Msg Sig PKs SKs) (codec : Codec Msg Sig) (n : Nat)
  (adv : List Principal) (b : Bool)

/-- Every category key was generated by `gen`. -/
def KeysGen (ck : CK (PKe × PKs) (SKe × SKs)) : Prop :=
  ∀ e ∈ ck, (e.2.1.1, e.2.2.1) ∈ (ce.gen n).map Prod.fst

/-- Every challenge key was generated by `gen`. -/
def KeysOK (keys : Keys PKe SKe) : Prop :=
  ∀ (i : Nat) (pk : PKe) (sk : SKe), keys[i]? = some (pk, some sk) → (pk, sk) ∈ (ce.gen n).map Prod.fst

/-- The table is correct for side `b`: each recorded ciphertext
    decrypts, under its key, to the side-`b` plaintext. -/
def TabOK (keys : Keys PKe SKe) (T : Tab Msg) : Prop :=
  ∀ e ∈ T, ∃ pk sk, keys[e.1.1]? = some (pk, some sk) ∧
    ce.dec sk e.1.2 = (if b then e.2.2 else e.2.1)

theorem TabOK.mono {keys : Keys PKe SKe} {T : Tab Msg} (h : TabOK ce b keys T)
    (more : Keys PKe SKe) : TabOK ce b (keys ++ more) T := by
  intro e he
  obtain ⟨pk, sk, h1, h2⟩ := h e he
  refine ⟨pk, sk, ?_, h2⟩
  have hlt : e.1.1 < keys.length := by
    rcases Nat.lt_or_ge e.1.1 keys.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at h1; cases h1
  rw [List.getElem?_append hlt]; exact h1

theorem KeysGen.chal {ck : CK (PKe × PKs) (SKe × SKs)} (h : KeysGen ce n ck) :
    KeysOK ce n (chalKeys adv ck) := by
  intro i pk sk hi
  have hm := List.getElem?_mem hi
  simp only [chalKeys, List.mem_map, List.mem_filter] at hm
  obtain ⟨e, ⟨he, -⟩, heq⟩ := hm
  have := h e he
  simp only [Prod.mk.injEq, Option.some.injEq] at heq
  rw [← heq.1, ← heq.2]; exact this

theorem mem_pure {α : Type} {x a : α} (h : x ∈ (Dist.pure a).map Prod.fst) : x = a := by
  simpa [Dist.pure] using h

theorem initCK_supp {ck : CK (PKe × PKs) (SKe × SKs)} {cl : Clause}
    {r : ((PKe × PKs) × (SKe × SKs)) × CK (PKe × PKs) (SKe × SKs) × Hist Msg (PKe × PKs)}
    (hr : r ∈ (initCK (pairCS ce sg) n ck cl).map Prod.fst) :
    ckLookup r.2.1 cl = some r.1 ∧ (∃ ext, r.2.1 = ck ++ ext) ∧
      (KeysGen ce n ck → KeysGen ce n r.2.1) ∧
      (∀ m l vk, Interaction.putBits m l vk ∉ r.2.2) := by
  unfold initCK at hr
  cases h : ckLookup ck cl with
  | some k =>
      rw [h] at hr
      have := mem_pure hr; subst this
      exact ⟨h, ⟨[], by simp⟩, fun x => x, fun m l vk hm => by cases hm⟩
  | none =>
      rw [h] at hr
      rw [mem_bind_fst] at hr
      obtain ⟨k, hk, hr⟩ := hr
      have := mem_pure hr; subst this
      refine ⟨?_, ⟨_, rfl⟩, fun hg e he => ?_, fun m l vk hm => by simp at hm⟩
      · unfold ckLookup at h ⊢
        cases hf : ck.find? (fun e => catEq cl e.1) with
        | some e => rw [hf] at h; cases h
        | none => rw [find?_append_none _ _ _ hf]; simp [List.find?_cons, catEq_refl]
      · rcases List.mem_append.mp he with he | he
        · exact hg e he
        · simp only [List.mem_singleton] at he
          subst he
          rw [pairCS_gen, mem_bind_fst] at hk
          obtain ⟨e1, he1, hk⟩ := hk
          rw [mem_bind_fst] at hk
          obtain ⟨s1, -, hk⟩ := hk
          have := mem_pure hk; subst this
          exact he1

theorem initCKs_supp : ∀ (cls : List Clause) {ck : CK (PKe × PKs) (SKe × SKs)}
    {r : List ((PKe × PKs) × (SKe × SKs)) × CK (PKe × PKs) (SKe × SKs) × Hist Msg (PKe × PKs)},
    r ∈ (initCKs (pairCS ce sg) n ck cls).map Prod.fst →
    fetchCKs r.2.1 cls = some r.1 ∧ (∃ ext, r.2.1 = ck ++ ext) ∧
      (KeysGen ce n ck → KeysGen ce n r.2.1) ∧
      (∀ m l vk, Interaction.putBits m l vk ∉ r.2.2)
  | [], ck, r, hr => by
      have := mem_pure hr; subst this
      exact ⟨rfl, ⟨[], by simp⟩, fun x => x, fun m l vk hm => by cases hm⟩
  | cl :: rest, ck, r, hr => by
      unfold initCKs at hr
      rw [mem_bind_fst] at hr
      obtain ⟨⟨k, ck1, i1⟩, h1, hr⟩ := hr
      rw [mem_bind_fst] at hr
      obtain ⟨⟨ks, ck2, i2⟩, h2, hr⟩ := hr
      have := mem_pure hr; subst this
      obtain ⟨a1, ⟨e1, a2⟩, a3, a4⟩ := initCK_supp ce sg n h1
      obtain ⟨b1, ⟨e2, b2⟩, b3, b4⟩ := initCKs_supp rest h2
      simp only at a1 a2 a3 a4 b1 b2 b3 b4 ⊢
      refine ⟨?_, ⟨e1 ++ e2, by rw [b2, a2, List.append_assoc]⟩, fun hg => b3 (a3 hg),
        fun m l vk hm => by
          rcases List.mem_append.mp hm with hm | hm
          · exact a4 m l vk hm
          · exact b4 m l vk hm⟩
      simp only [fetchCKs, b1]
      rw [b2, ckLookup_append_some e2 a1]

/-! ## Key creation -/

theorem initCK_sim (ck : CK (PKe × PKs) (SKe × SKs)) (cl : Clause) (L : List (Nat × Msg)) :
    runL ce n b (sInitCK ce sg n adv (simCK adv ck) cl) (chalKeys adv ck) L =
      Dist.bind (initCK (pairCS ce sg) n ck cl) fun r =>
        Dist.pure ((simCK adv r.2.1, r.2.2), chalKeys adv r.2.1, L) := by
  have hl := lookup_rel adv cl ck []
  simp only [List.length_nil, List.nil_append] at hl
  unfold sInitCK initCK
  cases h : ckLookup ck cl with
  | some k =>
      obtain ⟨k', a, -⟩ := hl.2 k h
      rw [show sLookup (simCK adv ck) cl = some k' from a]
      simp only [runL, Dist.bind_pure_left_dist]
  | none =>
      rw [show sLookup (simCK adv ck) cl = none from hl.1 h]
      by_cases hp : protectedCat adv cl = true
      · simp only [hp, if_true, runL, pairCS_gen, Dist.bind_assoc, Dist.bind_pure_left_dist]
        congr 1; funext e; congr 1; funext s
        simp [simCK, simCKgo_append, chalKeys_append, hp, chalKeys, List.filter_cons]
      · simp only [hp, if_false, runL, pairCS_gen, Dist.bind_assoc, Dist.bind_pure_left_dist]
        congr 1; funext e; congr 1; funext s
        simp [simCK, simCKgo_append, chalKeys_append, hp, chalKeys, List.filter_cons]

theorem initCKs_sim : ∀ (cls : List Clause) (ck : CK (PKe × PKs) (SKe × SKs))
    (L : List (Nat × Msg)),
    runL ce n b (sInitCKs ce sg n adv (simCK adv ck) cls) (chalKeys adv ck) L =
      Dist.bind (initCKs (pairCS ce sg) n ck cls) fun r =>
        Dist.pure ((simCK adv r.2.1, r.2.2), chalKeys adv r.2.1, L)
  | [], ck, L => by simp only [sInitCKs, initCKs, runL, Dist.bind_pure_left_dist]
  | cl :: rest, ck, L => by
      simp only [sInitCKs, initCKs, runL_bind, initCK_sim, Dist.bind_assoc,
        Dist.bind_pure_left_dist]
      congr 1; funext r; obtain ⟨k, ck1, i1⟩ := r
      simp only [initCKs_sim rest ck1 L, Dist.bind_assoc, Dist.bind_pure_left_dist, runL]

/-! ## Signatures and layered encryption -/

theorem sSign_eq {keys : Keys PKe SKe} {cls : List Clause} {ks' : List (SKey PKe SKe PKs SKs)}
    {ks : List ((PKe × PKs) × (SKe × SKs))} (h : KeysRel adv keys cls ks' ks) (m : Msg) :
    sSign sg ks' m = signLayers (pairCS ce sg) ks m := by
  induction h with
  | nil => rfl
  | @cons cl cls k' ks' k ks hk _ ih =>
      obtain ⟨pk, sk⟩ := k
      show Dist.bind (sg.sign k'.2.1 m) _ = Dist.bind (sg.sign sk.2 m) _
      rw [hk.2.1, ih]

theorem sVerify_eq {keys : Keys PKe SKe} {cls : List Clause} {ks' : List (SKey PKe SKe PKs SKs)}
    {ks : List ((PKe × PKs) × (SKe × SKs))} (h : KeysRel adv keys cls ks' ks) (m : Msg) :
    ∀ sigs : List Sig, sVerify sg ks' m sigs = verifyLayers (pairCS ce sg) ks m sigs := by
  induction h with
  | nil => intro sigs; rfl
  | @cons cl cls k' ks' k ks hk _ ih =>
      obtain ⟨pk, sk⟩ := k
      intro sigs
      cases sigs with
      | nil => rfl
      | cons s sigs =>
          show (sg.verify k'.1.2 m s && _) = (sg.verify pk.2 m s && _)
          rw [hk.1, ih]

theorem weight_sSign (hS : ∀ sk m, Dist.totalWeight (sg.sign sk m) ≈ Frac.one) (m : Msg) :
    ∀ ks' : List (SKey PKe SKe PKs SKs), Dist.totalWeight (sSign sg ks' m) ≈ Frac.one
  | [] => Frac.equiv_refl _
  | _ :: rest => Dist.totalWeight_bind_eq_one (hS _ _) fun _ _ =>
      Dist.totalWeight_bind_eq_one (weight_sSign hS m rest) fun _ _ => Frac.equiv_refl _

theorem encO_getElem : ∀ (keys : Keys PKe SKe) (i : Nat) (pk : PKe) (x : Option SKe) (m : Msg),
    keys[i]? = some (pk, x) → encO ce keys i m = ce.enc pk m
  | [], _, _, _, _, h => by cases h
  | k :: _, 0, pk, x, m, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; rfl
  | _ :: keys, i + 1, pk, x, m, h => encO_getElem keys i pk x m (by simpa using h)

theorem decO_getElem : ∀ (keys : Keys PKe SKe) (i : Nat) (pk : PKe) (sk : SKe) (c : Msg),
    keys[i]? = some (pk, some sk) → decO ce keys i c = some (ce.dec sk c)
  | [], _, _, _, _, h => by cases h
  | k :: _, 0, pk, sk, c, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; rfl
  | _ :: keys, i + 1, pk, sk, c, h => decO_getElem keys i pk sk c (by simpa using h)

theorem sEnc_inl {k' : SKey PKe SKe PKs SKs} {ske : SKe} (he : k'.2.2 = .inl ske)
    (ks' : List (SKey PKe SKe PKs SKs)) (m0 m1 : Msg) (T : Tab Msg) :
    sEnc ce (k' :: ks') m0 m1 T =
      if m0 = m1 then .samp (ce.enc k'.1.1 m0) fun c => sEnc ce ks' c c T
      else .samp (ce.enc k'.1.1 m0) fun c0 => .samp (ce.enc k'.1.1 m1) fun c1 =>
        sEnc ce ks' c0 c1 T := by
  simp only [sEnc, he]

theorem sEnc_inr {k' : SKey PKe SKe PKs SKs} {i : Nat} (he : k'.2.2 = .inr i)
    (ks' : List (SKey PKe SKe PKs SKs)) (m0 m1 : Msg) (T : Tab Msg) :
    sEnc ce (k' :: ks') m0 m1 T =
      .lr i m0 m1 fun c => sEnc ce ks' c c (((i, c), (m0, m1)) :: T) := by
  simp only [sEnc, he]

/-- Layered signing yields one signature per key. -/
theorem signLayers_length {PK SK : Type} (cs : Cryptosystem Msg Msg Sig PK SK) :
    ∀ (ks : List (PK × SK)) (m : Msg) (ss : List Sig),
      ss ∈ (signLayers cs ks m).map Prod.fst → ss.length = ks.length
  | [], _, ss, h => by rw [mem_pure h]; rfl
  | (_, sk) :: rest, m, ss, h => by
      rw [signLayers, mem_bind_fst] at h
      obtain ⟨s, -, h⟩ := h
      rw [mem_bind_fst] at h
      obtain ⟨ss', hss, h⟩ := h
      rw [mem_pure h, List.length_cons, List.length_cons, signLayers_length cs rest m ss' hss]

/-- **Layered encryption.**  On side `b` the simulator's layered
    encryption is the real one; the table stays correct; and the two
    final ciphertexts coincide if the inputs do or some layer is
    protected.  The inputs have equal length, so (by `EncLenReg`) every
    left-right query does. -/
theorem sEnc_rel (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one) (hlenE : EncLenReg ce)
    (hcorr : ∀ pk sk, (pk, sk) ∈ (ce.gen n).map Prod.fst → ∀ m c,
      c ∈ (ce.enc pk m).map Prod.fst → ce.dec sk c = m)
    {keys : Keys PKe SKe} (hK : KeysOK ce n keys) {cls : List Clause}
    {ks' : List (SKey PKe SKe PKs SKs)} {ks : List ((PKe × PKs) × (SKe × SKs))}
    (h : KeysRel adv keys cls ks' ks) :
    ∀ (m0 m1 : Msg) (T : Tab Msg), ce.len m0 = ce.len m1 → TabOK ce b keys T →
      Rel (fun (x : (Msg × Msg × Tab Msg) × Keys PKe SKe × List (Nat × Msg)) (c : Msg) =>
          (if b then x.1.2.1 else x.1.1) = c ∧ x.2.1 = keys ∧ x.2.2 = x.1.2.2.map (·.1) ∧
          TabOK ce b keys x.1.2.2 ∧
          ((m0 = m1 ∨ ∃ cl ∈ cls, protectedCat adv cl = true) → x.1.1 = x.1.2.1))
        (runL ce n b (sEnc ce ks' m0 m1 T) keys (T.map (·.1)))
        (encLayers (pairCS ce sg) ks (if b then m1 else m0)) := by
  induction h with
  | nil =>
      intro m0 m1 T _ hT
      refine Rel.pure ⟨by cases b <;> rfl, rfl, rfl, hT, ?_⟩
      intro h
      rcases h with h | ⟨cl, hc, -⟩
      · exact h
      · cases hc
  | @cons cl cls k' ks' k ks hk _ ih =>
      intro m0 m1 T hl hT
      obtain ⟨pk, sk⟩ := k
      obtain ⟨h1, h2, h3⟩ := hk
      show Rel _ _ (Dist.bind (ce.enc pk.1 (if b then m1 else m0)) (encLayers (pairCS ce sg) ks))
      cases he : k'.2.2 with
      | inl ske =>
        rw [sEnc_inl ce he]
        rw [he] at h3
        simp only at h3
        by_cases hm : m0 = m1
        · rw [if_pos hm]
          subst hm
          have e : ∀ c : Msg, (if b then c else c) = c := fun c => by cases b <;> rfl
          simp only [runL, h1, e]
          refine Rel.same _ fun c _ => ?_
          have ih' := ih c c T rfl hT
          rw [e] at ih'
          refine ih'.mono ?_
          intro x y ⟨a1, a2, a3, a4, a5⟩
          exact ⟨a1, a2, a3, a4, fun _ => a5 (Or.inl rfl)⟩
        · rw [if_neg hm]
          have hrest : ∀ c0 c1 : Msg, ce.len c0 = ce.len c1 →
              Rel _ (runL ce n b (sEnc ce ks' c0 c1 T) keys (T.map (·.1)))
                (encLayers (pairCS ce sg) ks (if b then c1 else c0)) := fun c0 c1 hc =>
            (ih c0 c1 T hc hT).mono (R' := fun x c =>
              (if b then x.1.2.1 else x.1.1) = c ∧ x.2.1 = keys ∧ x.2.2 = x.1.2.2.map (·.1) ∧
              TabOK ce b keys x.1.2.2 ∧
              ((m0 = m1 ∨ ∃ cl' ∈ cl :: cls, protectedCat adv cl' = true) → x.1.1 = x.1.2.1))
              (by
                intro x y ⟨a1, a2, a3, a4, a5⟩
                refine ⟨a1, a2, a3, a4, fun hh => a5 (Or.inr ?_)⟩
                rcases hh with hh | ⟨cl', hc', hp'⟩
                · exact absurd hh hm
                · rcases List.mem_cons.mp hc' with rfl | hc'
                  · rw [h3.2] at hp'; cases hp'
                  · exact ⟨cl', hc', hp'⟩)
          simp only [runL, h1]
          cases b
          · exact Rel.same _ fun c0 h0 => Rel.dropL (hE _ _) fun c1 h1 =>
              hrest c0 c1 (hlenE _ _ _ _ _ hl h0 h1)
          · exact Rel.dropL (hE _ _) fun c0 h0 => Rel.same _ fun c1 h1 =>
              hrest c0 c1 (hlenE _ _ _ _ _ hl h0 h1)
      | inr i =>
        rw [sEnc_inr ce he]
        rw [he] at h3
        simp only at h3
        simp only [runL, if_pos hl, encO_getElem ce keys i pk.1 (some sk.1) _ h3.1]
        refine Rel.same _ fun c hc => ?_
        have hT' : TabOK ce b keys (((i, c), (m0, m1)) :: T) := by
          intro e he'
          rcases List.mem_cons.mp he' with rfl | he'
          · exact ⟨pk.1, sk.1, h3.1, hcorr _ _ (hK _ _ _ h3.1) _ _ hc⟩
          · exact hT e he'
        have ih' := ih c c _ rfl hT'
        rw [show (if b then c else c) = c from by cases b <;> rfl] at ih'
        refine ih'.mono ?_
        intro x y ⟨a1, a2, a3, a4, a5⟩
        exact ⟨a1, a2, a3, a4, fun _ => a5 (Or.inl rfl)⟩

/-! ## Serialization -/

/-- The coupling invariant between the output of the simulator's
    `sSerialize` (with its lazy state) and the real `serialize`. -/
def SerR (x : (Msg × SCK PKe SKe PKs SKs × Hist Msg (PKe × PKs) × Tab Msg) × Keys PKe SKe ×
      List (Nat × Msg))
    (y : Msg × CK (PKe × PKs) (SKe × SKs) × Hist Msg (PKe × PKs)) : Prop :=
  x.1.1 = y.1 ∧ x.1.2.1 = simCK adv y.2.1 ∧ x.1.2.2.1 = y.2.2 ∧ x.2.1 = chalKeys adv y.2.1 ∧
    x.2.2 = x.1.2.2.2.map (·.1) ∧ KeysGen ce n y.2.1 ∧ TabOK ce b (chalKeys adv y.2.1) x.1.2.2.2 ∧
    (∀ m l vk, Interaction.putBits m l vk ∉ y.2.2)

theorem serialize_rel (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hlenE : EncLenReg ce) (hS : ∀ sk m, Dist.totalWeight (sg.sign sk m) ≈ Frac.one)
    (hcorr : ∀ pk sk, (pk, sk) ∈ (ce.gen n).map Prod.fst → ∀ m c,
      c ∈ (ce.enc pk m).map Prod.fst → ce.dec sk c = m)
    (ck : CK (PKe × PKs) (SKe × SKs)) (T : Tab Msg) (l : Label) (x0 x1 : Val × Val × Nat)
    (hG : KeysGen ce n ck) (hT : TabOK ce b (chalKeys adv ck) T)
    (hx : x0 = x1 ∨ ∃ cl ∈ l.C, protectedCat adv cl = true)
    (hlenB : x0 ≠ x1 → ∀ s0 s1 : List Sig, s0.length = s1.length →
      ce.len (codec.bundle (codec.encode x0) s0) = ce.len (codec.bundle (codec.encode x1) s1)) :
    Rel (SerR ce n adv b)
      (runL ce n b (sSerialize ce sg codec n adv (simCK adv ck) T l x0 x1) (chalKeys adv ck)
        (T.map (·.1)))
      (serialize (pairCS ce sg) codec n ck l (if b then x1 else x0)) := by
  unfold sSerialize Store.serialize
  rw [runL_bind, initCKs_sim, Dist.bind_assoc]
  refine Rel.same _ fun r1 hr1 => ?_
  obtain ⟨iks, ck1, i1⟩ := r1
  obtain ⟨f1, ⟨e1, rfl⟩, g1, n1⟩ := initCKs_supp ce sg n l.I hr1
  simp only at f1 g1 n1
  obtain ⟨iks', fi, ri⟩ := (fetch_rel adv (ck ++ e1) l.I).2 iks f1
  simp only [Dist.bind_pure_left_dist, fi]
  have hT1 : TabOK ce b (chalKeys adv (ck ++ e1)) T := by
    rw [chalKeys_append]; exact hT.mono _
  -- the common tail, for signatures `sigs0`, `sigs1` that agree when the payloads do
  have tail : ∀ sigs0 sigs1 : List Sig, (x0 = x1 → sigs0 = sigs1) →
      (x0 ≠ x1 → sigs0.length = sigs1.length) →
      Rel (SerR ce n adv b)
        (runL ce n b ((sInitCKs ce sg n adv (simCK adv (ck ++ e1)) l.C).bind fun r2 =>
            match sFetchCKs r2.1 l.C with
            | none => Prog.ret (codec.encode x0, r2.1, i1 ++ r2.2, T)
            | some cks =>
                (sEnc ce cks (codec.bundle (codec.encode x0) sigs0)
                    (codec.bundle (codec.encode x1) sigs1) T).bind fun r3 =>
                  Prog.ret (r3.1, r2.1, i1 ++ r2.2, r3.2.2))
          (chalKeys adv (ck ++ e1)) (T.map (·.1)))
        (Dist.bind (initCKs (pairCS ce sg) n (ck ++ e1) l.C) fun r =>
          Dist.bind (encLayers (pairCS ce sg) r.1
              (codec.bundle (codec.encode (if b then x1 else x0)) (if b then sigs1 else sigs0)))
            fun c => Dist.pure (c, r.2.1, i1 ++ r.2.2)) := by
    intro sigs0 sigs1 hs hsl
    rw [runL_bind, initCKs_sim, Dist.bind_assoc]
    refine Rel.same _ fun r2 hr2 => ?_
    obtain ⟨cks, ck2, i2⟩ := r2
    obtain ⟨f2, ⟨e2, rfl⟩, g2, n2⟩ := initCKs_supp ce sg n l.C hr2
    simp only at f2 g2 n2
    obtain ⟨cks', fc, rc⟩ := (fetch_rel adv (ck ++ e1 ++ e2) l.C).2 cks f2
    simp only [Dist.bind_pure_left_dist, fc, runL_bind]
    have hT2 : TabOK ce b (chalKeys adv (ck ++ e1 ++ e2)) T := by
      rw [chalKeys_append]; exact hT1.mono _
    have hG2 := g2 (g1 hG)
    have hb : codec.bundle (codec.encode (if b then x1 else x0)) (if b then sigs1 else sigs0) =
        (if b then codec.bundle (codec.encode x1) sigs1
          else codec.bundle (codec.encode x0) sigs0) := by cases b <;> rfl
    rw [hb]
    have hl : ce.len (codec.bundle (codec.encode x0) sigs0) =
        ce.len (codec.bundle (codec.encode x1) sigs1) := by
      by_cases h : x0 = x1
      · rw [h, hs h]
      · exact hlenB h _ _ (hsl h)
    refine Rel.bind (sEnc_rel ce sg n adv b hE hlenE hcorr (hG2.chal ce n adv) rc _ _ T hl hT2) ?_
    intro x c ⟨a1, a2, a3, a4, a5⟩
    refine Rel.pure ⟨?_, rfl, rfl, a2, a3, hG2, a4, fun m l' vk hm => by
      rcases List.mem_append.mp hm with hm | hm
      · exact n1 m l' vk hm
      · exact n2 m l' vk hm⟩
    show x.1.1 = c
    have heq : x.1.1 = x.1.2.1 := a5 (by
      rcases hx with hx | hx
      · left; rw [hx, hs hx]
      · right; exact hx)
    cases b
    · exact a1
    · rw [heq]; exact a1
  rw [sSign_eq ce sg adv ri]
  by_cases hxe : codec.encode x0 = codec.encode x1
  · have hx01 : x0 = x1 := by
      have := congrArg codec.decode hxe
      rw [codec.decode_encode, codec.decode_encode] at this
      exact Option.some.inj this
    have e : (if b then x1 else x0) = x0 := by cases b <;> simp [hx01]
    simp only [runL, if_pos hxe, Prog.ret_bind, e]
    refine Rel.same _ fun sigs _ => ?_
    have := tail sigs sigs (fun _ => rfl) (fun _ => rfl)
    simp only [e, ite_self] at this
    exact this
  · have hx01 : x0 ≠ x1 := fun h => hxe (by rw [h])
    simp only [runL, if_neg hxe, Prog.samp_bind, Prog.ret_bind]
    rw [sSign_eq ce sg adv ri]
    have hw : ∀ m, Dist.totalWeight (signLayers (pairCS ce sg) iks m) ≈ Frac.one := fun m => by
      rw [← sSign_eq ce sg adv ri]; exact weight_sSign sg hS m _
    cases b
    · exact Rel.same _ fun sigs0 h0 => Rel.dropL (hw _) fun sigs1 h1 =>
        tail sigs0 sigs1 (fun h => absurd h hx01) fun _ => by
          rw [signLayers_length _ _ _ _ h0, signLayers_length _ _ _ _ h1]
    · exact Rel.dropL (hw _) fun sigs0 h0 => Rel.same _ fun sigs1 h1 =>
        tail sigs0 sigs1 (fun h => absurd h hx01) fun _ => by
          rw [signLayers_length _ _ _ _ h0, signLayers_length _ _ _ _ h1]

/-! ## Decryption, deserialization and the fetch oracle -/

theorem find?_some' {α : Type} {p : α → Bool} : ∀ {l : List α} {x : α},
    l.find? p = some x → x ∈ l ∧ p x = true
  | [], _, h => by cases h
  | a :: l, x, h => by
      simp only [List.find?_cons] at h
      split at h
      · rename_i hp; cases h; exact ⟨List.mem_cons_self _ _, hp⟩
      · obtain ⟨h1, h2⟩ := find?_some' h; exact ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem find?_none' {α : Type} {p : α → Bool} : ∀ {l : List α},
    l.find? p = none → ∀ x ∈ l, p x = false
  | [], _, _, hx => by cases hx
  | a :: l, h, x, hx => by
      simp only [List.find?_cons] at h
      split at h
      · cases h
      · rename_i hp
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hp
        · exact find?_none' h x hx

theorem tabLookup_some {T : Tab Msg} {j : Nat} {c : Msg} {p : Msg × Msg}
    (h : tabLookup T j c = some p) : ((j, c), p) ∈ T := by
  unfold tabLookup at h
  cases hf : T.find? (fun e => decide (e.1 = (j, c))) with
  | none => rw [hf] at h; cases h
  | some e =>
      rw [hf] at h
      obtain ⟨h1, h2⟩ := find?_some' hf
      simp only [Option.map_some', Option.some.injEq] at h
      have h2' : e.1 = (j, c) := by simpa using h2
      have : e = ((j, c), p) := by rw [← h2', ← h]
      rw [← this]; exact h1

theorem tabLookup_none {T : Tab Msg} {j : Nat} {c : Msg} (h : tabLookup T j c = none) :
    (j, c) ∉ T.map (·.1) := by
  unfold tabLookup at h
  cases hf : T.find? (fun e => decide (e.1 = (j, c))) with
  | some e => rw [hf] at h; cases h
  | none =>
      intro hm
      obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
      have := find?_none' hf e he
      simp [heq] at this

/-- Layered decryption on side `b` is the real layered decryption. -/
theorem sDec_eq {keys : Keys PKe SKe} {T : Tab Msg} (hT : TabOK ce b keys T) {cls : List Clause}
    {ks' : List (SKey PKe SKe PKs SKs)} {ks : List ((PKe × PKs) × (SKe × SKs))}
    (h : KeysRel adv keys cls ks' ks) (c : Msg) :
    DProg.eval (decQ ce keys (T.map (·.1))) (sDecLayers ce T b ks' c) =
      decLayers (pairCS ce sg) ks c := by
  induction h with
  | nil => rfl
  | @cons cl cls k' ks' k ks hk _ ih =>
      obtain ⟨pk, sk⟩ := k
      obtain ⟨h1, h2, h3⟩ := hk
      show _ = ce.dec sk.1 (decLayers (pairCS ce sg) ks c)
      rw [← ih]
      simp only [sDecLayers, DProg.eval_bind]
      generalize DProg.eval _ (sDecLayers ce T b ks' c) = m'
      cases he : k'.2.2 with
      | inl ske =>
          rw [he] at h3
          simp only at h3
          simp only [DProg.eval_ret, h3.1]
      | inr i =>
          rw [he] at h3
          simp only at h3
          simp only
          cases ht : tabLookup T i m' with
          | some p =>
              obtain ⟨pk0, sk0, e1, e2⟩ := hT _ (tabLookup_some ht)
              simp only at e1 e2
              rw [h3.1] at e1
              simp only [Option.some.injEq, Prod.mk.injEq] at e1
              simp only [DProg.eval_ret]
              rw [e1.2]; exact e2.symm
          | none =>
              simp only [DProg.eval, decQ, if_neg (tabLookup_none ht),
                decO_getElem ce keys i pk.1 sk.1 m' h3.1, Option.getD_some]

/-- The side-`b` projection of a simulator state over the real
    keystore `ck`. -/
def proj (s : SSt Msg PKe SKe PKs SKs) (ck : CK (PKe × PKs) (SKe × SKs)) :
    Cfg Msg (PKe × PKs) (SKe × SKs) :=
  { cfg := if b then s.c1 else s.c0, hist := s.hist, versions := s.versions, ck := ck }

theorem sDeserialize_eq (s : SSt Msg PKe SKe PKs SKs) (ck : CK (PKe × PKs) (SKe × SKs))
    (hs : s.sck = simCK adv ck) (hT : TabOK ce b (chalKeys adv ck) s.tab) (c : Msg) (l : Label)
    (ty : String) :
    DProg.eval (decQ ce (chalKeys adv ck) (s.tab.map (·.1))) (sDeserialize ce sg codec s b c l ty) =
      Store.deserialize (pairCS ce sg) codec ck c l ty := by
  unfold sDeserialize Store.deserialize
  rw [hs]
  have hC := fetch_rel adv ck l.C
  have hI := fetch_rel adv ck l.I
  cases h1 : fetchCKs ck l.C with
  | none => rw [hC.1 h1]; rfl
  | some cks =>
      obtain ⟨cks', a1, r1⟩ := hC.2 cks h1
      cases h2 : fetchCKs ck l.I with
      | none => rw [hI.1 h2, a1]; rfl
      | some iks =>
          obtain ⟨iks', a2, r2⟩ := hI.2 iks h2
          rw [a1, a2]
          simp only [DProg.eval_bind, DProg.eval_ret, sDec_eq ce sg adv b hT r1,
            sVerify_eq ce sg adv r2]
          rfl

theorem deserialize_label {PK SK : Type} (cs : Cryptosystem Msg Msg Sig PK SK) (codec : Codec Msg Sig)
    (ck : CK PK SK) (c : Msg) (l : Label) (ty : String) (x : Val × Val × Nat) (l' : Label)
    (h : Store.deserialize cs codec ck c l ty = some (x, l')) : l' = l ∧ valType x.1 = ty := by
  unfold Store.deserialize at h
  split at h
  · split at h
    · split at h
      · split at h
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          exact ⟨h.2.symm, by rw [← h.1]; exact hc.2⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- **The simulator's fetch on side `b` is the real fetch** (flat keys,
    stored labels within the bound). -/
theorem sFetch_eq (B : Nat) (s : SSt Msg PKe SKe PKs SKs) (ck : CK (PKe × PKs) (SKe × SKs))
    (hs : s.sck = simCK adv ck) (hT : TabOK ce b (chalKeys adv ck) s.tab) (k vd : Val) (ld : Label)
    (hflat : NI.flat k = true)
    (hB : ∀ c l, storeOf s.hist k = some (c, l) → l.C.length ≤ B) :
    DProg.eval (decQ ce (chalKeys adv ck) (s.tab.map (·.1))) (sFetch ce sg codec B s b k vd ld) =
      fetchVal (pairCS ce sg) codec (proj b s ck) k vd ld := by
  unfold sFetch fetchVal
  rw [if_pos hflat]
  show _ = match storeOf s.hist k with
    | some (c, l) =>
        match Store.deserialize (pairCS ce sg) codec ck c l (valType vd) with
        | some ((v, vk', n), l') =>
            if vk' = k ∧ s.versions k ≤ n ∧ labelLeDec l' ld = true then v else vd
        | none => vd
    | none => vd
  cases hst : storeOf s.hist k with
  | none => rfl
  | some cl =>
      obtain ⟨c, l⟩ := cl
      simp only
      by_cases hle : labelLeDec l ld = true
      · rw [if_pos ⟨hB c l hst, hle⟩]
        simp only [DProg.eval_bind, DProg.eval_ret, sDeserialize_eq ce sg codec adv b s ck hs hT]
        rfl
      · rw [if_neg (fun h => hle h.2)]
        simp only [DProg.eval_ret]
        cases hd : Store.deserialize (pairCS ce sg) codec ck c l (valType vd) with
        | none => rfl
        | some r =>
            obtain ⟨⟨v, vk', n'⟩, l'⟩ := r
            obtain ⟨rfl, -⟩ := deserialize_label _ _ _ _ _ _ _ _ hd
            simp only
            rw [if_neg (fun h => hle h.2.2)]

theorem sDeserialize_ty (dq : Nat → Msg → Option Msg) (s : SSt Msg PKe SKe PKs SKs) (side : Bool)
    (c : Msg) (l : Label) (ty : String) (x : Val × Val × Nat) (l' : Label)
    (h : DProg.eval dq (sDeserialize ce sg codec s side c l ty) = some (x, l')) :
    valType x.1 = ty := by
  unfold sDeserialize at h
  split at h
  · simp only [DProg.eval_bind, DProg.eval_ret] at h
    split at h
    · split at h
      · split at h
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          rw [← h.1]; exact hc.2
        · cases h
      · cases h
    · cases h
  · cases h

/-- The simulator's fetch oracles respect types. -/
theorem sFetch_ty (B : Nat) (dq : Nat → Msg → Option Msg) (s : SSt Msg PKe SKe PKs SKs)
    (side : Bool) (k vd : Val) (ld : Label) :
    valType (DProg.eval dq (sFetch ce sg codec B s side k vd ld)) = valType vd := by
  unfold sFetch
  split
  · split
    · split
      · simp only [DProg.eval_bind, DProg.eval_ret]
        split
        · rename_i hr
          split
          · exact sDeserialize_ty ce sg codec dq s side _ _ _ _ _ hr
          · rfl
        · rfl
      · rfl
    · rfl
  · rfl

theorem sDec_indep (dq : Nat → Msg → Option Msg) (T : Tab Msg) (side side' : Bool) (c : Msg) :
    ∀ ks' : List (SKey PKe SKe PKs SKs), (∀ k' ∈ ks', ∃ ske, k'.2.2 = .inl ske) →
      DProg.eval dq (sDecLayers ce T side ks' c) = DProg.eval dq (sDecLayers ce T side' ks' c)
  | [], _ => rfl
  | k' :: rest, h => by
      obtain ⟨ske, he⟩ := h k' (List.mem_cons_self _ _)
      simp only [sDecLayers, DProg.eval_bind, he,
        sDec_indep dq T side side' c rest fun k hk => h k (List.mem_cons_of_mem _ hk)]

theorem KeysRel.allInl {keys : Keys PKe SKe} {cls : List Clause}
    {ks' : List (SKey PKe SKe PKs SKs)} {ks : List ((PKe × PKs) × (SKe × SKs))}
    (h : KeysRel adv keys cls ks' ks) (hp : ∀ cl ∈ cls, protectedCat adv cl = false) :
    ∀ k' ∈ ks', ∃ ske, k'.2.2 = .inl ske := by
  induction h with
  | nil => intro k' hk; cases hk
  | @cons cl cls k' ks' k ks hk _ ih =>
      intro k0 hk0
      rcases List.mem_cons.mp hk0 with rfl | hk0
      · obtain ⟨-, -, h3⟩ := hk
        cases he : k0.2.2 with
        | inl ske => exact ⟨ske, rfl⟩
        | inr i =>
            rw [he] at h3
            have := hp cl (List.mem_cons_self _ _)
            rw [h3.2] at this; cases this
      · exact ih (fun cl hc => hp cl (List.mem_cons_of_mem _ hc)) k0 hk0

theorem sDeserialize_indep (dq : Nat → Msg → Option Msg) (s : SSt Msg PKe SKe PKs SKs)
    (ck : CK (PKe × PKs) (SKe × SKs)) (hs : s.sck = simCK adv ck) (side side' : Bool) (c : Msg)
    (l : Label) (ty : String) (hp : ∀ cl ∈ l.C, protectedCat adv cl = false) :
    DProg.eval dq (sDeserialize ce sg codec s side c l ty) =
      DProg.eval dq (sDeserialize ce sg codec s side' c l ty) := by
  unfold sDeserialize
  rw [hs]
  have hC := fetch_rel adv ck l.C
  cases h1 : fetchCKs ck l.C with
  | none => rw [hC.1 h1]
  | some cks =>
      obtain ⟨cks', a1, r1⟩ := hC.2 cks h1
      rw [a1]
      cases h2 : sFetchCKs (simCK adv ck) l.I with
      | none => rfl
      | some iks' =>
          simp only [DProg.eval_bind, DProg.eval_ret,
            sDec_indep ce dq s.tab side side' c cks' (r1.allInl adv hp)]

theorem flat_lowEquiv {ell : Label} {v v' : Val} (h : valLowEquivC ell v v') :
    NI.flat v = NI.flat v' := by
  induction h <;> simp_all [NI.flat]

/-- **The two fetch oracles of the simulator agree up to `≈ℓ`**
    (`NI.OracleEq`), provided every category of a
    confidentiality-low label is unprotected. -/
theorem sim_oracleEq (ell : Label) (B : Nat)
    (hlow : ∀ l : Label, confLe l.C ell.C → ∀ cl ∈ l.C, protectedCat adv cl = false)
    (dq : Nat → Msg → Option Msg) (s : SSt Msg PKe SKe PKs SKs)
    (ck : CK (PKe × PKs) (SKe × SKs)) (hs : s.sck = simCK adv ck) :
    NI.OracleEq ell (fun k vd ld => DProg.eval dq (sFetch ce sg codec B s false k vd ld))
      (fun k vd ld => DProg.eval dq (sFetch ce sg codec B s true k vd ld)) := by
  intro k k' vd vd' ld hk hv
  by_cases hf : NI.flat k = true
  · have := NI.valLowEquivC_flat hk hf
    subst this
    cases hv with
    | labeled hLow hTy =>
      by_cases hC : confLe ld.C ell.C
      · have hvv := hLow hC
        refine .labeled (fun _ => ?_) (by simp only [sFetch_ty]; exact hTy)
        show valLowEquivC ell (DProg.eval dq (sFetch ce sg codec B s false k vd ld))
          (DProg.eval dq (sFetch ce sg codec B s true k vd' ld))
        unfold sFetch
        rw [if_pos hf, if_pos hf]
        cases hst : storeOf s.hist k with
        | none => exact hvv
        | some cl =>
            obtain ⟨c, l⟩ := cl
            simp only
            by_cases hg : l.C.length ≤ B ∧ labelLeDec l ld = true
            · rw [if_pos hg, if_pos hg]
              have hle := ((labelLeDec_iff l ld).mp hg.2).1
              have hp := hlow l (imp_trans hC hle)
              simp only [DProg.eval_bind, DProg.eval_ret]
              rw [sDeserialize_indep ce sg codec adv dq s ck hs false true c l _ hp, hTy]
              split
              · split
                · exact valLowEquivC_refl ell _
                · exact hvv
              · exact hvv
            · rw [if_neg hg, if_neg hg]; exact hvv
      · exact .labeled (fun h => absurd h hC) (by simp only [sFetch_ty]; exact hTy)
  · have hf' : ¬ NI.flat k' = true := by rw [← flat_lowEquiv hk]; exact hf
    simp only [sFetch, if_neg hf, if_neg hf', DProg.eval_ret]
    exact hv

end Core

end Sim
