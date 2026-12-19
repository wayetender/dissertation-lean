import Good
import Forge

/-! # Layered encryption and decryption through the LR-CCA oracles

The building blocks of the simulator of Theorem 5.3 (`Sim.lean`), which
runs the two executions of the CTA game side by side against the
left-right and decryption oracles of `Prog.lean`.

* `SKey`: a simulator category key.  The encryption key of a
  *protected* category is a challenge key, known by its index; every
  other decryption key, and every signing key, is held in the clear.
* `sEnc`: layered encryption of both partial ciphertexts.  Under an own
  key each is encrypted (once if they agree); under a challenge key the
  pair is one left-right query, recorded in the table `Tab`.
* `sDecLayers`: layered decryption for one side: own keys directly,
  challenge keys through the table (the simulator's own ciphertexts) or
  else through the decryption oracle.
* `sEnc_QB`, `sEnc_KB`, `sDecLayers_DB`: query bounds on every path;
  `qLow`: the queries of one low step.
* `KeysRel`, `TabOK`: simulator keys represent real keys, and the table
  is correct for side `b`.  Then `sEnc_rel` couples `sEnc`, run lazily
  with challenge bit `b`, with the real `encLayers` on the side-`b`
  message, and `sDec_eq` identifies `sDecLayers` with `decLayers`.
* `low_unprotected`, `high_protected`: a label's confidentiality flows
  to the adversary's authority iff none of its categories is protected. -/

namespace Sim

open OP CCA Store

variable {Msg Sig PKe SKe PKs SKs : Type}

/-! ## Simulator keys and the table of left-right queries -/

/-- A simulator category key: the public key, the signing key, and
    either the decryption key or the index of a challenge key. -/
abbrev SKey (PKe SKe PKs SKs : Type) := (PKe × PKs) × (SKs × (SKe ⊕ Nat))

/-- The simulator's category keystore. -/
abbrev SCK (PKe SKe PKs SKs : Type) := List (Clause × SKey PKe SKe PKs SKs)

/-- The table of left-right queries: `(key, ciphertext) ↦ (left, right)`. -/
abbrev Tab (Msg : Type) := List ((Nat × Msg) × (Msg × Msg))

def tabLookup [DecidableEq Msg] (tab : Tab Msg) (j : Nat) (c : Msg) : Option (Msg × Msg) :=
  (tab.find? (fun e => decide (e.1 = (j, c)))).map (·.2)

/-! ## Signing, layered encryption and decryption -/

section

variable [DecidableEq Msg] (ce : Cryptosystem Msg Msg Sig PKe SKe)
  (sg : Cryptosystem Msg Msg Sig PKs SKs)

def sSign : List (SKey PKe SKe PKs SKs) → Msg → Dist (List Sig)
  | [], _ => Dist.pure []
  | k :: rest, m => Dist.bind (sg.sign k.2.1 m) fun s =>
      Dist.bind (sSign rest m) fun ss => Dist.pure (s :: ss)

def sVerify : List (SKey PKe SKe PKs SKs) → Msg → List Sig → Bool
  | [], _, _ => true
  | k :: rest, m, s :: sigs => sg.verify k.1.2 m s && sVerify rest m sigs
  | _ :: _, _, [] => false

/-- Layered encryption of both partial ciphertexts.  Own key: encrypt
    (once if they agree); challenge key: one left-right query. -/
def sEnc : List (SKey PKe SKe PKs SKs) → Msg → Msg → Tab Msg → Prog PKe Msg (Msg × Msg × Tab Msg)
  | [], m0, m1, T => .ret (m0, m1, T)
  | k :: rest, m0, m1, T =>
      match k.2.2 with
      | .inl _ =>
          if m0 = m1 then .samp (ce.enc k.1.1 m0) fun c => sEnc rest c c T
          else .samp (ce.enc k.1.1 m0) fun c0 => .samp (ce.enc k.1.1 m1) fun c1 => sEnc rest c0 c1 T
      | .inr i => .lr i m0 m1 fun c => sEnc rest c c (((i, c), (m0, m1)) :: T)

/-- Layered decryption for one side. -/
def sDecLayers (tab : Tab Msg) (side : Bool) : List (SKey PKe SKe PKs SKs) → Msg → DProg Msg Msg
  | [], m => .ret m
  | k :: rest, m => (sDecLayers tab side rest m).bind fun m' =>
      match k.2.2 with
      | .inl ske => .ret (ce.dec ske m')
      | .inr i =>
          match tabLookup tab i m' with
          | some p => .ret (if side then p.2 else p.1)
          | none => .dec i m' fun r => .ret (r.getD m')

/-! ## Query bounds (every path) -/

theorem sEnc_QB : ∀ (ks : List (SKey PKe SKe PKs SKs)) (m0 m1 : Msg) (T : Tab Msg),
    Prog.QB (sEnc ce ks m0 m1 T) ks.length
  | [], _, _, _ => .ret _ _
  | k :: rest, m0, m1, T => by
      unfold sEnc
      split
      · split
        · exact .samp fun c => (sEnc_QB rest c c T).mono (Nat.le_succ _)
        · exact .samp fun c0 => .samp fun c1 => (sEnc_QB rest c0 c1 T).mono (Nat.le_succ _)
      · exact .lr fun c => sEnc_QB rest c c _

theorem sEnc_KB : ∀ (ks : List (SKey PKe SKe PKs SKs)) (m0 m1 : Msg) (T : Tab Msg),
    Prog.KB (sEnc ce ks m0 m1 T) 0
  | [], _, _, _ => .ret _ _
  | k :: rest, m0, m1, T => by
      unfold sEnc
      split
      · split
        · exact .samp fun c => sEnc_KB rest c c T
        · exact .samp fun c0 => .samp fun c1 => sEnc_KB rest c0 c1 T
      · exact .lr fun c => sEnc_KB rest c c _

theorem sDecLayers_DB (tab : Tab Msg) (side : Bool) : ∀ (ks : List (SKey PKe SKe PKs SKs)) (m : Msg),
    DProg.DB (sDecLayers ce tab side ks m) ks.length
  | [], _ => .ret _ _
  | k :: rest, m => by
      unfold sDecLayers
      refine (sDecLayers_DB tab side rest m).bind (q' := 1) fun m' => ?_
      split
      · exact .ret _ _
      · split
        · exact .ret _ _
        · exact .dec fun _ => .ret _ _

end

/-- Queries per low step. -/
def qLow (fuel B : Nat) : Nat := 2 * B + 2 * (fuel * B)

/-! ## The simulator keystore of a real key table -/

/-- The simulator keystore corresponding to the real key table `ck`:
    protected categories are numbered in order of creation. -/
def simCKgo (adv : List Principal) : Nat → Tbl (PKe × PKs) (SKe × SKs) → SCK PKe SKe PKs SKs
  | _, [] => []
  | i, e :: rest =>
      if protectedCat adv e.1 then (e.1, (e.2.1, (e.2.2.2, .inr i))) :: simCKgo adv (i + 1) rest
      else (e.1, (e.2.1, (e.2.2.2, .inl e.2.2.1))) :: simCKgo adv i rest

def simCK (adv : List Principal) (ck : Tbl (PKe × PKs) (SKe × SKs)) : SCK PKe SKe PKs SKs :=
  simCKgo adv 0 ck

/-- The challenge keys: the encryption keys of the protected categories. -/
def chalKeys (adv : List Principal) (ck : Tbl (PKe × PKs) (SKe × SKs)) : Keys PKe SKe :=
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

theorem simCKgo_append (adv : List Principal) (e : Clause × ((PKe × PKs) × (SKe × SKs))) :
    ∀ (ck : Tbl (PKe × PKs) (SKe × SKs)) (i : Nat),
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

theorem chalKeys_append (adv : List Principal) (ck ck' : Tbl (PKe × PKs) (SKe × SKs)) :
    chalKeys adv (ck ++ ck') = chalKeys adv ck ++ chalKeys adv ck' := by
  simp [chalKeys, List.filter_append]

/-! ## Invariants of keys and table -/

section Core

variable [DecidableEq Msg] (ce : Cryptosystem Msg Msg Sig PKe SKe)
  (sg : Cryptosystem Msg Msg Sig PKs SKs) (codec : Codec Msg Sig) (n : Nat)
  (adv : List Principal) (b : Bool)

/-- Every category key was generated by `gen`. -/
def KeysGen (ck : Tbl (PKe × PKs) (SKe × SKs)) : Prop :=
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

theorem KeysGen.chal {ck : Tbl (PKe × PKs) (SKe × SKs)} (h : KeysGen ce n ck) :
    KeysOK ce n (chalKeys adv ck) := by
  intro i pk sk hi
  have hm := List.getElem?_mem hi
  simp only [chalKeys, List.mem_map, List.mem_filter] at hm
  obtain ⟨e, ⟨he, -⟩, heq⟩ := hm
  have := h e he
  simp only [Prod.mk.injEq, Option.some.injEq] at heq
  rw [← heq.1, ← heq.2]; exact this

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

/-! ## Table lookups and layered decryption -/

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

end Core

/-! ## Protected categories and confidentiality -/

/-- Every category of a confidentiality-low label has an adversary member. -/
theorem low_unprotected {PK SK : Type} (P0 : Keystore PK SK) (ps : List Principal)
    (hdisj : ∀ p ∈ ps, p ∉ domPrins P0) (l : Label)
    (h : confLe l.C (authorityLabel P0).C) :
    ∀ cl ∈ l.C, protectedCat ((domPrins P0).filter (!ps.contains ·)) cl = false := by
  intro cl hcl
  have h1 := h (fun p => decide (p ∈ privPrins P0))
    ((evalCNF_max P0 _).mpr fun p hp => by simpa using hp)
  simp only [evalCNF, List.all_eq_true] at h1
  have h2 := h1 cl hcl
  simp only [evalClause, List.any_eq_true, decide_eq_true_eq] at h2
  obtain ⟨p, hp, hpp⟩ := h2
  cases hpc : protectedCat ((domPrins P0).filter (!ps.contains ·)) cl with
  | false => rfl
  | true =>
      simp only [protectedCat, List.all_eq_true] at hpc
      have := hpc p hp
      have hd := privPrins_sub_dom P0 hpp
      have hnp : ¬ p ∈ ps := fun hps => hdisj p hps hd
      simp [List.mem_filter, hd, hnp] at this

/-- A confidentiality-high label has a protected category. -/
theorem high_protected {PK SK : Type} (P0 : Keystore PK SK) (ps : List Principal)
    (hpriv : ∀ e ∈ P0, e.2.2.isSome = true) (l : Label)
    (h : ¬ confLe l.C (authorityLabel P0).C) :
    ∃ cl ∈ l.C, protectedCat ((domPrins P0).filter (!ps.contains ·)) cl = true := by
  apply Classical.byContradiction
  intro hno
  apply h
  intro v hv
  have hv' := (evalCNF_max P0 v).mp hv
  simp only [evalCNF, List.all_eq_true]
  intro cl hcl
  have hnp : ¬ protectedCat ((domPrins P0).filter (!ps.contains ·)) cl = true :=
    fun hp => hno ⟨cl, hcl, hp⟩
  have hex : ∃ p, p ∈ cl ∧ p ∈ (domPrins P0).filter (!ps.contains ·) :=
    Classical.byContradiction fun hne => hnp (by
      simp only [protectedCat, List.all_eq_true]
      intro p hp
      cases hc : ((domPrins P0).filter (!ps.contains ·)).contains p with
      | false => rfl
      | true => exact absurd ⟨p, hp, by simpa using hc⟩ hne)
  obtain ⟨p, hp, hmem⟩ := hex
  have hd : p ∈ domPrins P0 := (List.mem_filter.mp hmem).1
  have hpp : p ∈ privPrins P0 := by
    simp only [domPrins, List.mem_map] at hd
    obtain ⟨e, he, rfl⟩ := hd
    simp only [privPrins, List.mem_map, List.mem_filter]
    exact ⟨e, ⟨he, hpriv e he⟩, rfl⟩
  simp only [evalClause, List.any_eq_true]
  exact ⟨p, hp, hv' p hpp⟩

end Sim
