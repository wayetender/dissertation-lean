import KSim

/-! # Correctness of the simulator `simK`, layer by layer

For each challenge bit `b`, the lazy semantics `runL … b` of the
simulator's operations is coupled (`OP.Rel`) with the run of the
corresponding tree of `KStore.lean` against the ideal key module
`hIdeal`, on the side-`b` projection of the simulator state.

* `TokFor`, `LogOK`: tokens of the ideal `fetch_ck` are backed by the
  key table; `TokFor.keyRel` turns them into the key relation
  `Sim.KeyRel` of the old proof, so that `Sim.sEnc_rel`, `Sim.sDec_eq`,
  `Sim.sSign_eq` and `Sim.sVerify_eq` apply unchanged;
* `kCreate_rel`, `kInitCK_rel`, `kInitCKs_rel`: key creation.  Every
  wrapping of a protected key is fake on both sides as long as the
  ideal module's budget lasts (`W ≤ cnt` per key);
* `kSerialize_rel`: stores;  `kFetch_eq`, `k_oracleEq`: fetches. -/

namespace KStore
open OP GP CCA

variable {Msg Sig PKe SKe PKs SKs : Type}

@[simp] theorem sp_eq (adv : List Principal) (cl : Clause) :
    Store.protectedCat adv cl = protectedCat adv cl := rfl

/-! ## The key table, by handle -/

theorem simCK_get (adv : List Principal) : ∀ (T : Tbl (PKe × PKs) (SKe × SKs))
    (pre : Keys PKe SKe) (i : Nat) (e : Clause × ((PKe × PKs) × (SKe × SKs))), T[i]? = some e →
    ∃ k', (Sim.simCKgo adv pre.length T)[i]? = some (e.1, k') ∧
      Sim.KeyRel adv (pre ++ Sim.chalKeys adv T) e.1 k' e.2
  | [], _, _, _, h => by cases h
  | e0 :: rest, pre, 0, e, h => by
      have : e0 = e := by simpa using h
      subst this
      by_cases hp : protectedCat adv e0.1 = true
      · refine ⟨(e0.2.1, (e0.2.2.2, .inr pre.length)), by simp [Sim.simCKgo, hp], rfl, rfl, ?_⟩
        show (pre ++ Sim.chalKeys adv (e0 :: rest))[pre.length]? = _ ∧ _
        refine ⟨?_, hp⟩
        rw [List.getElem?_append_right (Nat.le_refl _)]
        simp [Sim.chalKeys, List.filter_cons, hp]
      · refine ⟨(e0.2.1, (e0.2.2.2, .inl e0.2.2.1)), by simp [Sim.simCKgo, hp], rfl, rfl, ?_⟩
        show _ = _ ∧ _
        exact ⟨rfl, by simpa using hp⟩
  | e0 :: rest, pre, i + 1, e, h => by
      have h' : rest[i]? = some e := by simpa using h
      by_cases hp : protectedCat adv e0.1 = true
      · obtain ⟨k', a, b⟩ := simCK_get adv rest (pre ++ [(e0.2.1.1, some e0.2.2.1)]) i e h'
        refine ⟨k', ?_, ?_⟩
        · simpa [Sim.simCKgo, hp] using a
        · have e2 : pre ++ Sim.chalKeys adv (e0 :: rest) =
              (pre ++ [(e0.2.1.1, some e0.2.2.1)]) ++ Sim.chalKeys adv rest := by
            simp [Sim.chalKeys, List.filter_cons, hp]
          rw [e2]; exact b
      · obtain ⟨k', a, b⟩ := simCK_get adv rest pre i e h'
        refine ⟨k', by simpa [Sim.simCKgo, hp] using a, ?_⟩
        have e2 : Sim.chalKeys adv (e0 :: rest) = Sim.chalKeys adv rest := by
          simp [Sim.chalKeys, List.filter_cons, hp]
        rw [e2]; exact b

theorem simCKgo_length (adv : List Principal) : ∀ (T : Tbl (PKe × PKs) (SKe × SKs)) (i : Nat),
    (Sim.simCKgo adv i T).length = T.length
  | [], _ => rfl
  | e :: rest, i => by
      by_cases hp : protectedCat adv e.1 = true
      · simp [Sim.simCKgo, hp, simCKgo_length adv rest (i + 1)]
      · simp [Sim.simCKgo, hp, simCKgo_length adv rest i]

theorem simCK_length (adv : List Principal) (T : Tbl (PKe × PKs) (SKe × SKs)) :
    (Sim.simCK adv T).length = T.length := simCKgo_length adv T 0

/-! ## Tokens -/

/-- The key pair behind a token (ghost). -/
def tokPair {PK SK : Type} [Inhabited SK] (T : Tbl PK SK) (t : Tok PK SK) : PK × SK :=
  match t.2 with
  | .inl sk => (t.1, sk)
  | .inr i =>
      match T[i]? with
      | some e => (t.1, e.2.2)
      | none => (t.1, default)

/-- A token for the category `cl`: an unwrapped private key (only for
    unprotected categories), or the handle of a table entry with the
    token's public key and the protection status of `cl`. -/
def TokFor {PK SK : Type} (adv : List Principal) (T : Tbl PK SK) (cl : Clause) (t : Tok PK SK) :
    Prop :=
  match t.2 with
  | .inl _ => protectedCat adv cl = false
  | .inr i => ∃ c sk, T[i]? = some (c, (t.1, sk)) ∧ protectedCat adv c = protectedCat adv cl

inductive ToksFor {PK SK : Type} (adv : List Principal) (T : Tbl PK SK) :
    List Clause → List (Tok PK SK) → Prop
  | nil : ToksFor adv T [] []
  | cons {cl : Clause} {cls : List Clause} {t : Tok PK SK} {ts : List (Tok PK SK)} :
      TokFor adv T cl t → ToksFor adv T cls ts → ToksFor adv T (cl :: cls) (t :: ts)

/-- Logged entries are backed by the key table. -/
def LogOK {PK SK : Type} (kc : KCodec Msg PK SK) (T : Tbl PK SK) (log : Log Msg) : Prop :=
  ∀ e ∈ log, ∃ c pk ws sk, e.1 = kc.encCK (c, pk, ws) ∧ T[e.2]? = some (c, (pk, sk))

section Generic
variable {PK SK : Type} {adv : List Principal} {T : Tbl PK SK}

theorem TokFor.mono {cl : Clause} {t : Tok PK SK} (h : TokFor adv T cl t) (T2 : Tbl PK SK) :
    TokFor adv (T ++ T2) cl t := by
  obtain ⟨pk, x⟩ := t
  cases x with
  | inl sk => exact h
  | inr i =>
      obtain ⟨c, sk, h1, h2⟩ := h
      exact ⟨c, sk, getElem?_append_some h1, h2⟩

theorem ToksFor.mono {cls : List Clause} {ts : List (Tok PK SK)} (h : ToksFor adv T cls ts)
    (T2 : Tbl PK SK) : ToksFor adv (T ++ T2) cls ts := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (h1.mono T2) ih

theorem ToksFor.length {cls : List Clause} {ts : List (Tok PK SK)} (h : ToksFor adv T cls ts) :
    ts.length = cls.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem LogOK.mono {kc : KCodec Msg PK SK} {log : Log Msg} (h : LogOK kc T log) (T2 : Tbl PK SK) :
    LogOK kc (T ++ T2) log := fun e he => by
  obtain ⟨c, pk, ws, sk, h1, h2⟩ := h e he
  exact ⟨c, pk, ws, sk, h1, getElem?_append_some h2⟩

/-- A token of the ideal `fetch_ck` is a token for its category. -/
theorem fetchIdeal_tokFor [DecidableEq Msg] {cs : Cryptosystem Msg Msg Sig PK SK}
    {kc : KCodec Msg PK SK} {D : Keystore PK SK} {pv : PubView PK} {log : Log Msg}
    {h : Hist Msg Sig PK} {cl : Clause} {t : Tok PK SK} (hL : LogOK kc T log)
    (hf : fetchIdeal cs kc adv D pv log h cl = some t) : TokFor adv T cl t := by
  unfold fetchIdeal at hf
  cases hp : protectedCat adv cl with
  | true =>
      rw [hp] at hf
      simp only [if_true] at hf
      cases hl : lastCK h cl with
      | none => rw [hl] at hf; cases hf
      | some r =>
          obtain ⟨c, pk, ws, sg⟩ := r
          rw [hl] at hf
          cases sg with
          | none => cases hf
          | some s =>
              simp only at hf
              split at hf
              · cases hfind : log.find? (fun e => decide (e.1 = kc.encCK (c, pk, ws))) with
                | none => rw [hfind] at hf; cases hf
                | some e =>
                    rw [hfind] at hf
                    cases hf
                    obtain ⟨hmem, hpe⟩ := find?_some_mem hfind
                    obtain ⟨c', pk', ws', sk, h1, h2⟩ := hL e hmem
                    have h3 : e.1 = kc.encCK (c, pk, ws) := by simpa using hpe
                    have hinj := kc.encCK_inj _ _ (h1.symm.trans h3)
                    simp only [Prod.mk.injEq] at hinj
                    obtain ⟨rfl, rfl, rfl⟩ := hinj
                    exact ⟨c', sk, h2, (protectedCat_catEq adv (lastCK_mem hl).1).symm⟩
              · cases hf
  | false =>
      rw [hp] at hf
      simp only [Bool.false_eq_true, if_false] at hf
      have key : ∃ sk, t.2 = .inl sk := by
        unfold fetchWith at hf
        repeat' split at hf
        all_goals first | (cases hf; exact ⟨_, rfl⟩) | cases hf
      obtain ⟨sk, hsk⟩ := key
      show match t.2 with | .inl _ => _ | .inr i => _
      rw [hsk]; exact hp

theorem fetchCKs_toksFor [DecidableEq Msg] {cs : Cryptosystem Msg Msg Sig PK SK}
    {kc : KCodec Msg PK SK} {D : Keystore PK SK} {pv : PubView PK} {log : Log Msg}
    {h : Hist Msg Sig PK} (hL : LogOK kc T log) : ∀ (cls : List Clause) (ts : List (Tok PK SK)),
    fetchCKs (ksIdeal cs kc adv D pv) log h cls = some ts → ToksFor adv T cls ts
  | [], ts, hf => by cases hf; exact .nil
  | cl :: rest, ts, hf => by
      simp only [fetchCKs] at hf
      split at hf
      · rename_i k ks' h1 h2
        cases hf
        exact .cons (fetchIdeal_tokFor hL h1) (fetchCKs_toksFor hL rest ks' h2)
      · cases hf

end Generic


/-! ## Tokens as simulator keys, and the layers of the ideal run -/

theorem tokPair_fst {PK SK : Type} [Inhabited SK] (T : Tbl PK SK) (t : Tok PK SK) :
    (tokPair T t).1 = t.1 := by
  unfold tokPair; split
  · rfl
  · split <;> rfl

section Layers
variable {PK SK : Type} (cs : Cryptosystem Msg Msg Sig PK SK)

theorem encLayers_cons' (k : PK × SK) (ks : List (PK × SK)) (m : Msg) :
    encLayers cs (k :: ks) m = Dist.bind (cs.enc k.1 m) (encLayers cs ks) := by cases k; rfl

theorem decLayers_cons' (k : PK × SK) (ks : List (PK × SK)) (m : Msg) :
    decLayers cs (k :: ks) m = cs.dec k.2 (decLayers cs ks m) := by cases k; rfl

theorem signLayers_cons' (k : PK × SK) (ks : List (PK × SK)) (m : Msg) :
    signLayers cs (k :: ks) m = Dist.bind (cs.sign k.2 m) fun s =>
      Dist.bind (signLayers cs ks m) fun ss => Dist.pure (s :: ss) := by cases k; rfl

theorem verifyLayers_cons' (k : PK × SK) (ks : List (PK × SK)) (m : Msg) (s : Sig)
    (sigs : List Sig) :
    verifyLayers cs (k :: ks) m (s :: sigs) = (cs.verify k.1 m s && verifyLayers cs ks m sigs) := by
  cases k; rfl

variable [DecidableEq Msg] [Inhabited SK] (kc : KCodec Msg PK SK) (n : Nat)
  (P0 P' : Keystore PK SK) (m0 : Msg) {adv : List Principal}

theorem tokPair_snd {T : Tbl PK SK} {cl : Clause} {t : Tok PK SK} (h : TokFor adv T cl t) :
    (∃ sk, t.2 = .inl sk ∧ (tokPair T t).2 = sk) ∨
    ∃ i e, t.2 = .inr i ∧ T[i]? = some e ∧ (tokPair T t).2 = e.2.2 := by
  obtain ⟨pk, x⟩ := t
  cases x with
  | inl sk => exact Or.inl ⟨sk, rfl, rfl⟩
  | inr i =>
      obtain ⟨c, sk, h1, -⟩ := h
      exact Or.inr ⟨i, _, rfl, h1, by simp [tokPair, h1]⟩

/-- Signing with tokens against the ideal key module is layered signing. -/
theorem run_signT (st : IState Msg PK SK) (m : Msg) {cls : List Clause} {ts : List (Tok PK SK)}
    (h : ToksFor adv st.1 cls ts) :
    run (hIdeal cs kc n P0 P' m0) (signT cs ts m) st =
      Dist.bind (signLayers cs (ts.map (tokPair st.1)) m) fun ss => Dist.pure (ss, st) := by
  induction h with
  | nil => simp only [signT, run_ret, List.map_nil, signLayers, Dist.bind_pure_left_dist]
  | @cons cl cls t ts ht _ ih =>
      simp only [signT, List.map_cons, signLayers_cons', run_bind, Dist.bind_assoc,
        Dist.bind_pure_left_dist]
      rcases tokPair_snd ht with ⟨sk, h1, h2⟩ | ⟨i, e, h1, h2, h3⟩
      · rw [h1, h2]
        simp only [run_samp, run_ret, ih, Dist.bind_assoc, Dist.bind_pure_left_dist]
      · rw [h1, h3]
        simp only [run_ask, run_ret, hIdeal, h2, ih, Dist.bind_assoc, Dist.bind_pure_left_dist]

/-- Layered encryption with tokens makes no query. -/
theorem run_encT (T : Tbl PK SK) (st : IState Msg PK SK) : ∀ (ts : List (Tok PK SK)) (m : Msg),
    run (hIdeal cs kc n P0 P' m0) (encT cs ts m) st =
      Dist.bind (encLayers cs (ts.map (tokPair T)) m) fun c => Dist.pure (c, st)
  | [], m => by simp only [encT, run_ret, List.map_nil, encLayers, Dist.bind_pure_left_dist]
  | t :: rest, m => by
      simp only [encT, run_samp, List.map_cons, encLayers_cons', tokPair_fst, Dist.bind_assoc]
      congr 1; funext c; exact run_encT T st rest c

theorem decT_layers {T : Tbl PK SK} {cls : List Clause} {ts : List (Tok PK SK)}
    (h : ToksFor adv T cls ts) (c : Msg) :
    decT cs (tblDec cs T) ts c = decLayers cs (ts.map (tokPair T)) c := by
  induction h with
  | nil => rfl
  | @cons cl cls t ts ht _ ih =>
      simp only [decT, List.map_cons, decLayers_cons', ih]
      rcases tokPair_snd ht with ⟨sk, h1, h2⟩ | ⟨i, e, h1, h2, h3⟩
      · rw [h1, h2]
      · rw [h1, h3]; simp only [tblDec, h2]

theorem verT_layers (T : Tbl PK SK) (m : Msg) : ∀ (ts : List (Tok PK SK)) (sigs : List Sig),
    verT cs ts m sigs = verifyLayers cs (ts.map (tokPair T)) m sigs
  | [], _ => rfl
  | t :: rest, [] => by cases h : tokPair T t; simp [verT, verifyLayers, h]
  | t :: rest, s :: sigs => by
      simp only [verT, List.map_cons, verifyLayers_cons', tokPair_fst, verT_layers T m rest sigs]

end Layers

section Keys
variable [Inhabited SKe] [Inhabited SKs] {adv : List Principal}
  {T : Tbl (PKe × PKs) (SKe × SKs)}

/-- A token for `cl`, as a simulator key, represents its key pair. -/
theorem TokFor.keyRel {cl : Clause} {t : Tok (PKe × PKs) (SKe × SKs)} (h : TokFor adv T cl t) :
    Sim.KeyRel adv (Sim.chalKeys adv T) cl (tokKey (Sim.simCK adv T) t) (tokPair T t) := by
  obtain ⟨pk, x⟩ := t
  cases x with
  | inl sk => exact ⟨rfl, rfl, rfl, h⟩
  | inr i =>
      obtain ⟨c, sk, hT, hp⟩ := h
      obtain ⟨k', a, b⟩ := simCK_get adv T [] i _ hT
      have a' : (Sim.simCK adv T)[i]? = some (c, k') := a
      obtain ⟨-, b2, b3⟩ := b
      simp only [List.nil_append] at b3
      have e1 : tokKey (Sim.simCK adv T) (pk, .inr i) = (pk, k'.2) := by simp [tokKey, a']
      have e2 : tokPair T (pk, .inr i) = (pk, sk) := by simp [tokPair, hT]
      rw [e1, e2]
      refine ⟨rfl, b2, ?_⟩
      show match k'.2.2 with | .inl ske => _ | .inr i => _
      cases hk : k'.2.2 with
      | inl ske => rw [hk] at b3; exact ⟨b3.1, hp.symm.trans b3.2⟩
      | inr ix => rw [hk] at b3; exact ⟨b3.1, hp.symm.trans b3.2⟩

theorem ToksFor.keysRel {cls : List Clause} {ts : List (Tok (PKe × PKs) (SKe × SKs))}
    (h : ToksFor adv T cls ts) :
    Sim.KeysRel adv (Sim.chalKeys adv T) cls (ts.map (tokKey (Sim.simCK adv T)))
      (ts.map (tokPair T)) := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons h1.keyRel ih

end Keys


/-! ## Key creation -/

theorem mem_members {PK : Type} {pv : PubView PK} {cl : Clause} {p : Principal}
    (h : p ∈ members pv cl) : cl.contains p = true := by
  simp only [members, List.mem_map, List.mem_filter] at h
  obtain ⟨e, ⟨-, he⟩, rfl⟩ := h
  exact he

theorem protected_not_adv {adv : List Principal} {cl : Clause} {p : Principal}
    (hp : protectedCat adv cl = true) (h : cl.contains p = true) : adv.contains p = false := by
  simp only [protectedCat, List.all_eq_true] at hp
  have := hp p (by simpa using h)
  simpa using this

/-- A protected category has at most `|P'|` members with public keys. -/
theorem members_length {PK SK : Type} (P0 P' : Keystore PK SK) {cl : Clause}
    (hp : protectedCat (domPrins P0) cl = true) :
    (members (pubView (P0 ++ P')) cl).length ≤ P'.length := by
  have h0 : (pubView P0).filter (fun e => cl.contains e.1) = [] := by
    rw [List.filter_eq_nil]
    intro e he hc
    simp only [pubView, List.mem_map] at he
    obtain ⟨e0, he0, rfl⟩ := he
    have := protected_not_adv hp hc
    have hd : e0.1 ∈ domPrins P0 := List.mem_map_of_mem Prod.fst he0
    simp [hd] at this
  have e : pubView (P0 ++ P') = pubView P0 ++ pubView P' := by simp [pubView]
  simp only [members, e, List.filter_append, h0, List.nil_append, List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp [pubView])

section Create
variable [DecidableEq Msg] [Inhabited SKe] [Inhabited SKs] (ce : Cryptosystem Msg Msg Sig PKe SKe)
  (sg : Cryptosystem Msg Msg Sig PKs SKs) (kc : KCodec Msg (PKe × PKs) (SKe × SKs)) (n : Nat)
  (P0 P' : Keystore (PKe × PKs) (SKe × SKs)) (m0 : Msg) (b : Bool)

/-- The simulator's key module and challenge keys represent the ideal
    key module's state. -/
structure MRel (md : KMod Msg PKe SKe PKs SKs) (keys : Keys PKe SKe)
    (st : IState Msg (PKe × PKs) (SKe × SKs)) : Prop where
  sck : md.1 = Sim.simCK (domPrins P0) st.1
  keys : keys = Sim.chalKeys (domPrins P0) st.1
  signed : md.2 = st.2.1
  gen : Sim.KeysGen ce n st.1

theorem kGen_rel {md : KMod Msg PKe SKe PKs SKs} {keys : Keys PKe SKe} (L : List (Nat × Msg))
    {st : IState Msg (PKe × PKs) (SKe × SKs)} (hM : MRel ce n P0 md keys st) (cl : Clause) :
    Rel (fun x y => x.2.2 = L ∧ ∃ k : (PKe × PKs) × (SKe × SKs),
        y = ((k.1, st.1.length), (st.1 ++ [(cl, k)], st.2)) ∧ x.1.1 = k.1 ∧ x.1.2.1 = k.2.2 ∧
        (match x.1.2.2 with
          | .inl ske => ske = k.2.1 ∧ protectedCat (domPrins P0) cl = false
          | .inr _ => protectedCat (domPrins P0) cl = true) ∧
        MRel ce n P0 (md.1 ++ [(cl, x.1)], md.2) x.2.1 (st.1 ++ [(cl, k)], st.2))
      (runL ce n b (kGen ce sg n P0 cl) keys L)
      (hIdeal (pairCS ce sg) kc n P0 P' m0 (.cgen cl) st) := by
  obtain ⟨h1, h2, h3, h4⟩ := hM
  subst h2
  have hgen : ∀ (e : PKe × SKe) (s : PKs × SKs), e ∈ (ce.gen n).map Prod.fst →
      Sim.KeysGen ce n (st.1 ++ [(cl, ((e.1, s.1), (e.2, s.2)))]) := by
    intro e s he x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h4 x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact he
  simp only [kGen, hIdeal, pairCS, Dist.bind_assoc, Dist.bind_pure_left_dist]
  by_cases hp : protectedCat (domPrins P0) cl = true
  · simp only [hp, if_true, runL]
    refine Rel.same _ fun e he => Rel.same _ fun s _ =>
      Rel.pure ⟨rfl, ((e.1, s.1), (e.2, s.2)), rfl, rfl, rfl, by simp [hp], ?_, ?_, h3, hgen e s he⟩
    · simp [Sim.simCK, Sim.simCKgo_append, hp, h1]
    · simp [Sim.chalKeys_append, Sim.chalKeys, List.filter_cons, hp]
  · simp only [hp, if_false, runL]
    refine Rel.same _ fun e he => Rel.same _ fun s _ =>
      Rel.pure ⟨rfl, ((e.1, s.1), (e.2, s.2)), rfl, rfl, rfl, by simp [hp], ?_, ?_, h3,
        hgen e s he⟩
    · simp [Sim.simCK, Sim.simCKgo_append, hp, h1]
    · simp [Sim.chalKeys_append, Sim.chalKeys, List.filter_cons, hp]

/-- Wrapping: a protected key is wrapped as `m0` on both sides while
    the ideal module's budget lasts; an own key for real. -/
theorem kWrapAll_rel (keys : Keys PKe SKe) (L : List (Nat × Msg))
    (T : Tbl (PKe × PKs) (SKe × SKs)) (Q : List Msg) (i : Nat) (cl : Clause)
    (k : (PKe × PKs) × (SKe × SKs)) (hT : T[i]? = some (cl, k)) (kind : SKs × (SKe ⊕ Nat))
    (hk1 : kind.1 = k.2.2)
    (hk2 : match kind.2 with
      | .inl ske => ske = k.2.1 ∧ protectedCat (domPrins P0) cl = false
      | .inr _ => protectedCat (domPrins P0) cl = true) :
    ∀ (ps' : List Principal) (cnt : Nat),
      (protectedCat (domPrins P0) cl = true →
        (∀ p ∈ ps', (domPrins P0).contains p = false) ∧ ps'.length ≤ cnt) →
      Rel (fun x y => x.1 = y.1 ∧ x.2 = (keys, L) ∧ y.2.1 = T ∧ y.2.2.1 = Q ∧
          cnt ≤ y.2.2.2 + (if protectedCat (domPrins P0) cl = true then ps'.length else 0))
        (runL ce n b (kWrapAll ce kc P0 P' m0 kind ps') keys L)
        (run (hIdeal (pairCS ce sg) kc n P0 P' m0) (wrapAll i ps') (T, Q, cnt))
  | [], cnt, _ => Rel.pure ⟨rfl, rfl, rfl, rfl, Nat.le_add_right _ _⟩
  | p :: rest, cnt, hc => by
      have tail : ∀ (f : List (Principal × Msg) → List (Principal × Msg)) (cnt' : Nat),
          cnt ≤ cnt' + (if protectedCat (domPrins P0) cl = true then 1 else 0) →
          (protectedCat (domPrins P0) cl = true → rest.length ≤ cnt') →
          Rel (fun x y => x.1 = y.1 ∧ x.2 = (keys, L) ∧ y.2.1 = T ∧ y.2.2.1 = Q ∧
              cnt ≤ y.2.2.2 + (if protectedCat (domPrins P0) cl = true then (p :: rest).length
                else 0))
            (Dist.bind (runL ce n b (kWrapAll ce kc P0 P' m0 kind rest) keys L) fun r =>
              Dist.pure (f r.1, r.2.1, r.2.2))
            (Dist.bind (run (hIdeal (pairCS ce sg) kc n P0 P' m0) (wrapAll i rest) (T, Q, cnt'))
              fun r => Dist.pure (f r.1, r.2)) := by
        intro f cnt' h1 h2
        refine Rel.bind (kWrapAll_rel keys L T Q i cl k hT kind hk1 hk2 rest cnt' fun hp =>
          ⟨fun q hq => (hc hp).1 q (List.mem_cons_of_mem _ hq), h2 hp⟩) fun x y hxy => ?_
        obtain ⟨x1, x2, x3⟩ := x; obtain ⟨y1, yT, yQ, yc⟩ := y
        obtain ⟨e1, e2, e3, e4, e5⟩ := hxy
        simp only [Prod.mk.injEq] at e1 e2 e3 e4 e5
        obtain ⟨rfl, rfl⟩ := e2
        subst e1 e3 e4
        exact Rel.pure ⟨rfl, rfl, rfl, rfl, by
          cases hpc : protectedCat (domPrins P0) cl <;> simp [hpc] at h1 e5 ⊢ <;> omega⟩
      simp only [kWrapAll, wrapAll, runL_bind, run_ask, run_bind, run_ret, hIdeal, hT]
      cases (P0 ++ P').lookup p with
      | none =>
          simp only [runL, Dist.bind_pure_left_dist]
          exact tail (fun ws => ws) cnt (Nat.le_add_right _ _) fun hp => by
            have := (hc hp).2; simp only [List.length_cons] at this; omega
      | some pe =>
          cases hk : kind.2 with
          | inl ske =>
              rw [hk] at hk2
              simp only [hk2.2, Bool.false_and, Bool.false_eq_true, if_false, runL,
                Dist.bind_assoc, Dist.bind_pure_left_dist, hk2.1, hk1]
              exact Rel.same _ fun c _ => (tail (fun ws => (p, c) :: ws) cnt (Nat.le_add_right _ _)
                fun hp => by rw [hk2.2] at hp; cases hp).mono fun x y h => by simpa [hk2.2] using h
          | inr ix =>
              rw [hk] at hk2
              obtain ⟨ha, hl⟩ := hc hk2
              have hpa := ha p (List.mem_cons_self _ _)
              simp only [List.length_cons] at hl
              have hpos : 0 < cnt := by omega
              simp only [hk2, hpa, hpos, Bool.not_false, Bool.and_self, decide_True, if_true, runL,
                Dist.bind_assoc, Dist.bind_pure_left_dist]
              exact Rel.same _ fun c _ => (tail (fun ws => (p, c) :: ws) (cnt - 1)
                (by rw [if_pos hk2]; omega) fun _ => by omega).mono fun x y h => by
                  simpa [hk2] using h

/-- **`create_ck`**: the simulator's key creation is the ideal one. -/
theorem kCreate_rel {md : KMod Msg PKe SKe PKs SKs} {keys : Keys PKe SKe} (L : List (Nat × Msg))
    {st : IState Msg (PKe × PKs) (SKe × SKs)} (hM : MRel ce n P0 md keys st) (cl : Clause)
    (hcnt : protectedCat (domPrins P0) cl = true → P'.length ≤ st.2.2) :
    Rel (fun x y => x.1.1 = y.1 ∧ x.2.2 = L ∧ MRel ce n P0 x.1.2 x.2.1 y.2 ∧
        (∃ k, y.2.1 = st.1 ++ [(cl, k)] ∧ y.1.1 = k.1) ∧ y.1.2.1 = st.1.length ∧
        st.2.2 ≤ y.2.2.2 + P'.length)
      (runL ce n b (kCreate ce sg kc n P0 P' m0 md cl) keys L)
      (run (hIdeal (pairCS ce sg) kc n P0 P' m0) (createCK kc (pubView (P0 ++ P')) cl) st) := by
  have hlen : md.1.length = st.1.length := by rw [hM.sck, simCK_length]
  simp only [kCreate, createCK, runL_bind, run_ask, run_bind]
  refine Rel.bind (kGen_rel ce sg kc n P0 P' m0 b L hM cl) fun x y hxy => ?_
  obtain ⟨⟨pk, kind⟩, keys', L'⟩ := x
  obtain ⟨hL', k, rfl, h1, h2, h3, hM'⟩ := hxy
  simp only at hL' h1 h2 h3 hM'
  subst hL' h1
  obtain ⟨T, Q, cnt⟩ := st
  refine Rel.bind (kWrapAll_rel ce sg kc n P0 P' m0 b keys' L' (T ++ [(cl, k)]) Q T.length cl k
    (getElem?_length_append _ _) kind h2 h3 (members (pubView (P0 ++ P')) cl) cnt fun hp =>
      ⟨fun p hp' => protected_not_adv hp (mem_members hp'),
        Nat.le_trans (members_length P0 P' hp) (hcnt hp)⟩) fun x y hxy => ?_
  obtain ⟨ws, keys2, L2⟩ := x; obtain ⟨ws', T2, Q2, cnt2⟩ := y
  obtain ⟨e1, e2, e3, e4, e5⟩ := hxy
  simp only [Prod.mk.injEq] at e1 e2 e3 e4 e5
  obtain ⟨rfl, rfl⟩ := e2
  subst e1 e3 e4
  have hb : cnt ≤ cnt2 + P'.length := by
    cases hpc : protectedCat (domPrins P0) cl
    · simp [hpc] at e5; omega
    · have := members_length P0 P' hpc
      simp [hpc] at e5; omega
  simp only at hlen hM'
  have plain : Rel (fun x y => x.1.1 = y.1 ∧ x.2.2 = L2 ∧ MRel ce n P0 x.1.2 x.2.1 y.2 ∧
        (∃ k', y.2.1 = T ++ [(cl, k')] ∧ y.1.1 = k'.1) ∧ y.1.2.1 = T.length ∧
        cnt ≤ y.2.2.2 + P'.length)
      (Dist.pure (((k.1, md.1.length, ws, (none : Option Sig)), (md.1 ++ [(cl, (k.1, kind))], md.2)),
        keys2, L2))
      (Dist.pure ((k.1, T.length, ws, (none : Option Sig)), (T ++ [(cl, k)], Q2, cnt2))) :=
    Rel.pure ⟨by rw [hlen], rfl, ⟨hM'.sck, hM'.keys, hM'.signed, hM'.gen⟩, ⟨k, rfl, rfl⟩, rfl, hb⟩
  cases signer (pubView (P0 ++ P')) cl with
  | none => exact plain
  | some p =>
      simp only [run_ask, run_ret, hIdeal]
      cases (P0 ++ P').lookup p with
      | none => simp only [runL, Dist.bind_pure_left_dist]; exact plain
      | some pe =>
          obtain ⟨ppk, o⟩ := pe
          cases o with
          | none => simp only [runL, Dist.bind_pure_left_dist]; exact plain
          | some sk =>
              simp only [runL, Dist.bind_assoc, Dist.bind_pure_left_dist]
              exact Rel.same _ fun sgn _ => Rel.pure ⟨by rw [hlen], rfl,
                ⟨hM'.sck, hM'.keys, by rw [show md.2 = Q2 from hM'.signed], hM'.gen⟩, ⟨k, rfl, rfl⟩,
                rfl, hb⟩

/-- **`initialize_ck`**: the same token, log and entry; the key table
    grows; the log stays backed by it; at most `|P'|` fake wrappings. -/
theorem kInitCK_rel {md : KMod Msg PKe SKe PKs SKs} {keys : Keys PKe SKe} (L : List (Nat × Msg))
    {st : IState Msg (PKe × PKs) (SKe × SKs)} {log : Log Msg} (h : Hist Msg Sig (PKe × PKs))
    (hM : MRel ce n P0 md keys st) (hLog : LogOK kc st.1 log) (cl : Clause)
    (hcnt : P'.length ≤ st.2.2) :
    Rel (fun x y => x.1.1 = y.1 ∧ x.2.2 = L ∧ MRel ce n P0 x.1.2 x.2.1 y.2 ∧
        (∃ T2, y.2.1 = st.1 ++ T2) ∧ st.2.2 ≤ y.2.2.2 + P'.length ∧ LogOK kc y.2.1 y.1.2.1 ∧
        TokFor (domPrins P0) y.2.1 cl y.1.1 ∧ (∀ m l vk, Interaction.putBits m l vk ∉ y.1.2.2))
      (runL ce n b (kInitCK ce sg kc n P0 P' m0 md log h cl) keys L)
      (run (hIdeal (pairCS ce sg) kc n P0 P' m0)
        (initCK (ksI ce sg kc P0 P') kc (pubView (P0 ++ P')) log h cl) st) := by
  unfold kInitCK initCK
  simp only [ksI, ksIdeal]
  cases hf : fetchIdeal (pairCS ce sg) kc (domPrins P0) P0 (pubView (P0 ++ P')) log h cl with
  | some t =>
      exact Rel.pure ⟨rfl, rfl, hM, ⟨[], by simp⟩, Nat.le_add_right _ _, hLog,
        fetchIdeal_tokFor hLog hf, fun _ _ _ hm => by cases hm⟩
  | none =>
      simp only [runL_bind, run_bind, run_ret]
      refine Rel.bind (kCreate_rel ce sg kc n P0 P' m0 b L hM cl fun _ => hcnt) fun x y hxy => ?_
      obtain ⟨⟨r, md'⟩, keys', L'⟩ := x; obtain ⟨r', st'⟩ := y
      obtain ⟨e1, e2, hM', ⟨k, hk1, hk2⟩, e3, e4⟩ := hxy
      simp only at e1 e2 hM' hk1 hk2 e3 e4
      subst e1 e2
      have hget : st'.1[st.1.length]? = some (cl, (r.1, k.2)) := by
        rw [hk1, hk2]; exact getElem?_length_append _ _
      refine Rel.pure ⟨rfl, rfl, hM', ⟨_, hk1⟩, e4, ?_, ?_, fun _ _ _ hm => by simp at hm⟩
      · intro e he
        rcases List.mem_append.mp he with he | he
        · rw [hk1]; exact (hLog.mono _) e he
        · simp only [List.mem_singleton] at he
          subst he
          exact ⟨cl, r.1, r.2.2.1, k.2, rfl, by rw [e3]; exact hget⟩
      · exact ⟨cl, k.2, by rw [e3]; exact hget, rfl⟩

theorem kInitCKs_rel : ∀ (cls : List Clause) {md : KMod Msg PKe SKe PKs SKs}
    {keys : Keys PKe SKe} (L : List (Nat × Msg)) {st : IState Msg (PKe × PKs) (SKe × SKs)}
    {log : Log Msg} (h : Hist Msg Sig (PKe × PKs)), MRel ce n P0 md keys st →
    LogOK kc st.1 log → cls.length * P'.length ≤ st.2.2 →
    Rel (fun x y => x.1.1 = y.1 ∧ x.2.2 = L ∧ MRel ce n P0 x.1.2 x.2.1 y.2 ∧
        (∃ T2, y.2.1 = st.1 ++ T2) ∧ st.2.2 ≤ y.2.2.2 + cls.length * P'.length ∧
        LogOK kc y.2.1 y.1.2.1 ∧ ToksFor (domPrins P0) y.2.1 cls y.1.1 ∧
        (∀ m l vk, Interaction.putBits m l vk ∉ y.1.2.2))
      (runL ce n b (kInitCKs ce sg kc n P0 P' m0 md log h cls) keys L)
      (run (hIdeal (pairCS ce sg) kc n P0 P' m0)
        (initCKs (ksI ce sg kc P0 P') kc (pubView (P0 ++ P')) log h cls) st)
  | [], md, keys, L, st, log, _, hM, hLog, _ =>
      Rel.pure ⟨rfl, rfl, hM, ⟨[], by simp⟩, Nat.le_add_right _ _, hLog, .nil,
        fun _ _ _ hm => by cases hm⟩
  | cl :: rest, md, keys, L, st, log, h, hM, hLog, hcnt => by
      simp only [List.length_cons, Nat.succ_mul] at hcnt
      simp only [kInitCKs, initCKs, runL_bind, run_bind, run_ret]
      refine Rel.bind (kInitCK_rel ce sg kc n P0 P' m0 b L h hM hLog cl
        (Nat.le_trans (Nat.le_add_left _ _) hcnt)) fun x y hxy => ?_
      obtain ⟨⟨⟨t, lg, ext⟩, md'⟩, keys', L'⟩ := x; obtain ⟨⟨t', lg', ext'⟩, st'⟩ := y
      obtain ⟨e1, e2, hM', ⟨T2, hT2⟩, e4, hLog', hTok, hnb⟩ := hxy
      simp only [Prod.mk.injEq] at e1 e2 hM' hT2 e4 hLog' hTok hnb
      obtain ⟨rfl, rfl, rfl⟩ := e1
      subst e2
      refine Rel.bind (kInitCKs_rel rest L' (h ++ ext) hM' hLog'
        (by show rest.length * P'.length ≤ st'.2.2; omega)) fun x y hxy => ?_
      obtain ⟨⟨⟨ts, lg2, ext2⟩, md2⟩, keys2, L2⟩ := x; obtain ⟨⟨ts', lg2', ext2'⟩, st2⟩ := y
      obtain ⟨g1, g2, hM2, ⟨T3, hT3⟩, g4, hLog2, hToks, hnb2⟩ := hxy
      simp only [Prod.mk.injEq] at g1 g2 hM2 hT3 g4 hLog2 hToks hnb2
      obtain ⟨rfl, rfl, rfl⟩ := g1
      subst g2
      refine Rel.pure ⟨rfl, rfl, hM2, ⟨T2 ++ T3, by rw [hT3, hT2, List.append_assoc]⟩, ?_, hLog2,
        .cons (by rw [hT3]; exact hTok.mono T3) hToks, fun m l vk hm => ?_⟩
      · simp only [List.length_cons, Nat.succ_mul]; omega
      · rcases List.mem_append.mp hm with hm | hm
        · exact hnb m l vk hm
        · exact hnb2 m l vk hm

end Create


/-! ## Serialization -/

section Ser
variable [DecidableEq Msg] [Inhabited SKe] [Inhabited SKs] (ce : Cryptosystem Msg Msg Sig PKe SKe)
  (sg : Cryptosystem Msg Msg Sig PKs SKs) (kc : KCodec Msg (PKe × PKs) (SKe × SKs))
  (codec : Codec Msg Sig) (n : Nat) (P0 P' : Keystore (PKe × PKs) (SKe × SKs)) (m0 : Msg)
  (b : Bool)

/-- The coupling invariant between the output of the simulator's
    `kSerialize` (with its lazy state) and the ideal `serialize`. -/
def SerR (W cnt : Nat)
    (x : ((Msg × Log Msg × Hist Msg Sig (PKe × PKs)) × KMod Msg PKe SKe PKs SKs × Sim.Tab Msg) ×
      Keys PKe SKe × List (Nat × Msg))
    (y : (Msg × Log Msg × Hist Msg Sig (PKe × PKs)) × IState Msg (PKe × PKs) (SKe × SKs)) :
    Prop :=
  x.1.1 = y.1 ∧ MRel ce n P0 x.1.2.1 x.2.1 y.2 ∧ x.2.2 = x.1.2.2.map (·.1) ∧
    Sim.TabOK ce b (Sim.chalKeys (domPrins P0) y.2.1) x.1.2.2 ∧ LogOK kc y.2.1 y.1.2.1 ∧
    cnt ≤ y.2.2.2 + W ∧ (∀ m l vk, Interaction.putBits m l vk ∉ y.1.2.2)

/-- **`serialize`**: on side `b` the simulator's serialization of the
    two payloads is the ideal serialization of the side-`b` payload. -/
theorem kSerialize_rel (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hlenE : Sim.EncLenReg ce) (hS : ∀ sk m, Dist.totalWeight (sg.sign sk m) ≈ Frac.one)
    (hcorr : ∀ pk sk, (pk, sk) ∈ (ce.gen n).map Prod.fst → ∀ m c,
      c ∈ (ce.enc pk m).map Prod.fst → ce.dec sk c = m)
    {md : KMod Msg PKe SKe PKs SKs} {keys : Keys PKe SKe} (tab : Sim.Tab Msg)
    {st : IState Msg (PKe × PKs) (SKe × SKs)} {log : Log Msg} (h : Hist Msg Sig (PKe × PKs))
    (l : Label) (x0 x1 : Val × Val × Nat) (hM : MRel ce n P0 md keys st)
    (hLog : LogOK kc st.1 log) (hT : Sim.TabOK ce b (Sim.chalKeys (domPrins P0) st.1) tab)
    (hcnt : (l.I.length + l.C.length) * P'.length ≤ st.2.2)
    (hx : x0 = x1 ∨ ∃ cl ∈ l.C, protectedCat (domPrins P0) cl = true)
    (hlenB : x0 ≠ x1 → ∀ s0 s1 : List Sig, s0.length = s1.length →
      ce.len (codec.bundle (codec.encode x0) s0) = ce.len (codec.bundle (codec.encode x1) s1)) :
    Rel (SerR ce kc n P0 b ((l.I.length + l.C.length) * P'.length) st.2.2)
      (runL ce n b (kSerialize ce sg kc codec n P0 P' m0 md tab log h l x0 x1) keys
        (tab.map (·.1)))
      (run (hIdeal (pairCS ce sg) kc n P0 P' m0)
        (serialize (ksI ce sg kc P0 P') (pairCS ce sg) kc codec (pubView (P0 ++ P')) log h l
          (if b then x1 else x0)) st) := by
  rw [Nat.add_mul] at hcnt ⊢
  unfold kSerialize serialize
  rw [runL_bind, run_bind]
  refine Rel.bind (kInitCKs_rel ce sg kc n P0 P' m0 b l.I (tab.map (·.1)) h hM hLog
    (Nat.le_trans (Nat.le_add_right _ _) hcnt)) fun x y hxy => ?_
  obtain ⟨⟨⟨iks, lg, ext⟩, md1⟩, keys1, L1⟩ := x; obtain ⟨⟨iks', lg', ext'⟩, st1⟩ := y
  obtain ⟨e1, e2, hM1, ⟨T1, hT1⟩, c1, hLog1, hToks1, hnb1⟩ := hxy
  simp only [Prod.mk.injEq] at e1 e2 hM1 hT1 c1 hLog1 hToks1 hnb1
  obtain ⟨rfl, rfl, rfl⟩ := e1
  subst e2
  dsimp only
  have hk1 := hM1.keys
  subst hk1
  have hkr := hToks1.keysRel
  have hT1' : Sim.TabOK ce b (Sim.chalKeys (domPrins P0) st1.1) tab := by
    rw [hT1, Sim.chalKeys_append]; exact hT.mono _
  have hc2 : l.C.length * P'.length ≤ st1.2.2 := by omega
  -- the common tail, for signatures `sigs0`, `sigs1` that agree when the payloads do
  have tail : ∀ sigs0 sigs1 : List Sig, (x0 = x1 → sigs0 = sigs1) →
      (x0 ≠ x1 → sigs0.length = sigs1.length) →
      Rel (SerR ce kc n P0 b (l.I.length * P'.length + l.C.length * P'.length) st.2.2)
        (runL ce n b ((kInitCKs ce sg kc n P0 P' m0 md1 lg (h ++ ext) l.C).bind fun r2 =>
            (Sim.sEnc ce ((r2.1.1.map (tokKey r2.2.1)).take l.C.length)
                (codec.bundle (codec.encode x0) sigs0) (codec.bundle (codec.encode x1) sigs1)
                tab).bind fun r3 =>
              Prog.ret ((r3.1, r2.1.2.1, ext ++ r2.1.2.2), r2.2, r3.2.2))
          (Sim.chalKeys (domPrins P0) st1.1) (tab.map (·.1)))
        (run (hIdeal (pairCS ce sg) kc n P0 P' m0)
          ((initCKs (ksI ce sg kc P0 P') kc (pubView (P0 ++ P')) lg (h ++ ext) l.C).bind fun r2 =>
            (encT (pairCS ce sg) r2.1 (codec.bundle (codec.encode (if b then x1 else x0))
                (if b then sigs1 else sigs0))).bind fun c =>
              .ret (c, r2.2.1, ext ++ r2.2.2)) st1) := by
    intro sigs0 sigs1 hs hsl
    rw [runL_bind, run_bind]
    refine Rel.bind (kInitCKs_rel ce sg kc n P0 P' m0 b l.C (tab.map (·.1)) (h ++ ext) hM1 hLog1
      hc2) fun x y hxy => ?_
    obtain ⟨⟨⟨cks, lg2, ext2⟩, md2⟩, keys2, L2⟩ := x; obtain ⟨⟨cks', lg2', ext2'⟩, st2⟩ := y
    obtain ⟨g1, g2, hM2, ⟨T2, hT2⟩, c2, hLog2, hToks2, hnb2⟩ := hxy
    simp only [Prod.mk.injEq] at g1 g2 hM2 hT2 c2 hLog2 hToks2 hnb2
    obtain ⟨rfl, rfl, rfl⟩ := g1
    subst g2
    dsimp only
    have hk2 := hM2.keys
    subst hk2
    have hkr2 := hToks2.keysRel
    have htake : (cks.map (tokKey md2.1)).take l.C.length =
        cks.map (tokKey (Sim.simCK (domPrins P0) st2.1)) := by
      rw [hM2.sck]
      have hl : (cks.map (tokKey (Sim.simCK (domPrins P0) st2.1))).length = l.C.length := by
        rw [List.length_map, hToks2.length]
      rw [← hl, List.take_length]
    have hT2' : Sim.TabOK ce b (Sim.chalKeys (domPrins P0) st2.1) tab := by
      rw [hT2, Sim.chalKeys_append]; exact hT1'.mono _
    have hb : codec.bundle (codec.encode (if b then x1 else x0)) (if b then sigs1 else sigs0) =
        (if b then codec.bundle (codec.encode x1) sigs1
          else codec.bundle (codec.encode x0) sigs0) := by cases b <;> rfl
    have hl : ce.len (codec.bundle (codec.encode x0) sigs0) =
        ce.len (codec.bundle (codec.encode x1) sigs1) := by
      by_cases hh : x0 = x1
      · rw [hh, hs hh]
      · exact hlenB hh _ _ (hsl hh)
    have henc := Sim.sEnc_rel ce sg n (domPrins P0) b hE hlenE hcorr
      (hM2.gen.chal ce n (domPrins P0)) hkr2 _ _ tab hl hT2'
    rw [runL_bind, run_bind, run_encT (pairCS ce sg) kc n P0 P' m0 st2.1 st2, Dist.bind_assoc,
      htake, hb]
    refine Rel.bind henc fun x c hx => ?_
    obtain ⟨a1, a2, a3, a4, a5⟩ := hx
    simp only [runL, run_ret, Dist.bind_pure_left_dist]
    refine Rel.pure ⟨?_, by rw [a2]; exact hM2, a3, a4, hLog2, by show st.2.2 ≤ st2.2.2 + _; omega,
      fun m l' vk hm => ?_⟩
    · have heq : x.1.1 = x.1.2.1 := a5 (by
        rcases hx with hx | hx
        · left; rw [hx, hs hx]
        · right; exact hx)
      have hc : x.1.1 = c := by
        cases b
        · exact a1
        · rw [heq]; exact a1
      show (x.1.1, lg2, ext ++ ext2) = (c, lg2, ext ++ ext2)
      rw [hc]
    · rcases List.mem_append.mp hm with hm | hm
      · exact hnb1 m l' vk hm
      · exact hnb2 m l' vk hm
  have hss : ∀ m, Sim.sSign sg (iks.map (tokKey md1.1)) m =
      signLayers (pairCS ce sg) (iks.map (tokPair st1.1)) m := fun m => by
    rw [hM1.sck]; exact Sim.sSign_eq ce sg _ hkr m
  have hw : ∀ m, Dist.totalWeight (signLayers (pairCS ce sg) (iks.map (tokPair st1.1)) m) ≈
      Frac.one := fun m => by rw [← hss]; exact Sim.weight_sSign sg hS m _
  rw [run_bind, run_signT (pairCS ce sg) kc n P0 P' m0 st1 _ hToks1, Dist.bind_assoc]
  simp only [Dist.bind_pure_left_dist, runL, hss]
  by_cases hxe : codec.encode x0 = codec.encode x1
  · have hx01 : x0 = x1 := by
      have := congrArg codec.decode hxe
      rw [codec.decode_encode, codec.decode_encode] at this
      exact Option.some.inj this
    have e : (if b then x1 else x0) = x0 := by cases b <;> simp [hx01]
    simp only [if_pos hxe, Prog.ret_bind, e]
    refine Rel.same _ fun sigs _ => ?_
    have := tail sigs sigs (fun _ => rfl) (fun _ => rfl)
    simp only [e, ite_self] at this
    exact this
  · have hx01 : x0 ≠ x1 := fun h => hxe (by rw [h])
    simp only [if_neg hxe, Prog.samp_bind, Prog.ret_bind, runL, hss]
    cases b
    · exact Rel.same _ fun sigs0 h0 => Rel.dropL (hw _) fun sigs1 h1 =>
        tail sigs0 sigs1 (fun h => absurd h hx01) fun _ => by
          rw [Sim.signLayers_length _ _ _ _ h0, Sim.signLayers_length _ _ _ _ h1]
    · exact Rel.dropL (hw _) fun sigs0 h0 => Rel.same _ fun sigs1 h1 =>
        tail sigs0 sigs1 (fun h => absurd h hx01) fun _ => by
          rw [Sim.signLayers_length _ _ _ _ h0, Sim.signLayers_length _ _ _ _ h1]

end Ser


/-! ## Decryption, deserialization and the fetch oracle -/

theorem valType_of_typeOf {v w : Val} (h : typeOf v = typeOf w) : valType v = valType w := by
  cases v <;> cases w <;> simp_all [typeOf, valType]

theorem deserialize_label {PK SK : Type} (ks : KS Msg Sig PK SK)
    (cs : Cryptosystem Msg Msg Sig PK SK) (codec : Codec Msg Sig) (D : Nat → Msg → Msg)
    (log : Log Msg) (h : Hist Msg Sig PK) (c : Msg) (l : Label) (ty : VTy) (x : Val × Val × Nat)
    (l' : Label) (hd : deserialize ks cs codec D log h c l ty = some (x, l')) :
    l' = l ∧ typeOf x.1 = ty := by
  unfold deserialize at hd
  split at hd
  · split at hd
    · split at hd
      · split at hd
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hd
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          exact ⟨hd.2.symm, by rw [← hd.1]; exact hc.2⟩
        · cases hd
      · cases hd
    · cases hd
  · cases hd

section Fetch
variable [DecidableEq Msg] [Inhabited SKe] [Inhabited SKs] (ce : Cryptosystem Msg Msg Sig PKe SKe)
  (sg : Cryptosystem Msg Msg Sig PKs SKs) (kc : KCodec Msg (PKe × PKs) (SKe × SKs))
  (codec : Codec Msg Sig) (P0 P' : Keystore (PKe × PKs) (SKe × SKs)) (b : Bool)

theorem kDeserialize_eq (s : KSt Msg Sig PKe SKe PKs SKs) (T : Tbl (PKe × PKs) (SKe × SKs))
    (hs : s.sck = Sim.simCK (domPrins P0) T) (hLog : LogOK kc T s.log)
    (hT : Sim.TabOK ce b (Sim.chalKeys (domPrins P0) T) s.tab) (c : Msg) (l : Label) (ty : VTy) :
    DProg.eval (decQ ce (Sim.chalKeys (domPrins P0) T) (s.tab.map (·.1)))
        (kDeserialize ce sg kc codec P0 P' s b c l ty) =
      deserialize (ksI ce sg kc P0 P') (pairCS ce sg) codec (tblDec (pairCS ce sg) T) s.log s.hist
        c l ty := by
  unfold kDeserialize deserialize
  cases h1 : fetchCKs (ksI ce sg kc P0 P') s.log s.hist l.C with
  | none => rfl
  | some cks =>
      cases h2 : fetchCKs (ksI ce sg kc P0 P') s.log s.hist l.I with
      | none => rfl
      | some iks =>
          have r1 := fetchCKs_toksFor hLog l.C cks h1
          have r2 := fetchCKs_toksFor hLog l.I iks h2
          simp only [DProg.eval_bind, DProg.eval_ret, hs]
          rw [Sim.sDec_eq ce sg (domPrins P0) b hT r1.keysRel]
          simp only [Sim.sVerify_eq ce sg (domPrins P0) r2.keysRel, decT_layers (pairCS ce sg) r1,
            verT_layers (pairCS ce sg) T]
          rfl

/-- **The simulator's fetch on side `b` is the ideal fetch** (flat keys
    and defaults, stored labels within the bound). -/
theorem kFetch_eq (B : Nat) (s : KSt Msg Sig PKe SKe PKs SKs) (T : Tbl (PKe × PKs) (SKe × SKs))
    (hs : s.sck = Sim.simCK (domPrins P0) T) (hLog : LogOK kc T s.log)
    (hT : Sim.TabOK ce b (Sim.chalKeys (domPrins P0) T) s.tab) (k vd : Val) (ld : Label)
    (hflat : NI.flat k = true) (hfd : NI.flat vd = true)
    (hB : ∀ c l, storeOf s.hist k = some (c, l) → l.C.length ≤ B) (cfg : LIOCfg) :
    DProg.eval (decQ ce (Sim.chalKeys (domPrins P0) T) (s.tab.map (·.1)))
        (kFetch ce sg kc codec P0 P' B s b k vd ld) =
      fetchVal (ksI ce sg kc P0 P') (pairCS ce sg) codec (tblDec (pairCS ce sg) T)
        ⟨cfg, s.hist, s.versions, s.log, s.frozen⟩ k vd ld := by
  unfold kFetch fetchVal
  rw [if_pos ⟨hflat, hfd⟩]
  dsimp only
  cases hst : storeOf s.hist k with
  | none => rfl
  | some cl =>
      obtain ⟨c, l⟩ := cl
      simp only
      by_cases hle : labelLeDec l ld = true
      · rw [if_pos ⟨hB c l hst, hle⟩]
        simp only [DProg.eval_bind, DProg.eval_ret,
          kDeserialize_eq ce sg kc codec P0 P' b s T hs hLog hT]
        rfl
      · rw [if_neg (fun h => hle h.2)]
        simp only [DProg.eval_ret]
        cases hd : deserialize (ksI ce sg kc P0 P') (pairCS ce sg) codec (tblDec (pairCS ce sg) T)
            s.log s.hist c l (typeOf vd) with
        | none => rfl
        | some r =>
            obtain ⟨⟨v, vk', n'⟩, l'⟩ := r
            obtain ⟨rfl, -⟩ := deserialize_label _ _ _ _ _ _ _ _ _ _ _ hd
            simp only
            rw [if_neg (fun h => hle h.2.2)]

theorem kDeserialize_ty (dq : Nat → Msg → Option Msg) (s : KSt Msg Sig PKe SKe PKs SKs)
    (side : Bool) (c : Msg) (l : Label) (ty : VTy) (x : Val × Val × Nat) (l' : Label)
    (h : DProg.eval dq (kDeserialize ce sg kc codec P0 P' s side c l ty) = some (x, l')) :
    typeOf x.1 = ty := by
  unfold kDeserialize at h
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
theorem kFetch_ty (B : Nat) (dq : Nat → Msg → Option Msg) (s : KSt Msg Sig PKe SKe PKs SKs)
    (side : Bool) (k vd : Val) (ld : Label) :
    valType (DProg.eval dq (kFetch ce sg kc codec P0 P' B s side k vd ld)) = valType vd := by
  unfold kFetch
  split
  · split
    · split
      · simp only [DProg.eval_bind, DProg.eval_ret]
        split
        · rename_i hr
          split
          · exact valType_of_typeOf (kDeserialize_ty ce sg kc codec P0 P' dq s side _ _ _ _ _ hr)
          · rfl
        · rfl
      · rfl
    · rfl
  · rfl

theorem kDeserialize_indep (dq : Nat → Msg → Option Msg) (s : KSt Msg Sig PKe SKe PKs SKs)
    (T : Tbl (PKe × PKs) (SKe × SKs)) (hs : s.sck = Sim.simCK (domPrins P0) T)
    (hLog : LogOK kc T s.log) (side side' : Bool) (c : Msg) (l : Label) (ty : VTy)
    (hp : ∀ cl ∈ l.C, protectedCat (domPrins P0) cl = false) :
    DProg.eval dq (kDeserialize ce sg kc codec P0 P' s side c l ty) =
      DProg.eval dq (kDeserialize ce sg kc codec P0 P' s side' c l ty) := by
  unfold kDeserialize
  cases h1 : fetchCKs (ksI ce sg kc P0 P') s.log s.hist l.C with
  | none => rfl
  | some cks =>
      cases fetchCKs (ksI ce sg kc P0 P') s.log s.hist l.I with
      | none => rfl
      | some iks =>
          have r1 := fetchCKs_toksFor hLog l.C cks h1
          simp only [DProg.eval_bind, DProg.eval_ret, hs]
          rw [Sim.sDec_indep ce dq s.tab side side' c _ (r1.keysRel.allInl _ hp)]

/-- **The two fetch oracles of the simulator agree up to `≈ℓ`**
    (`NI.OracleEq`), provided every category of a
    confidentiality-low label is unprotected. -/
theorem k_oracleEq (ell : Label) (B : Nat)
    (hlow : ∀ l : Label, confLe l.C ell.C → ∀ cl ∈ l.C, protectedCat (domPrins P0) cl = false)
    (dq : Nat → Msg → Option Msg) (s : KSt Msg Sig PKe SKe PKs SKs)
    (T : Tbl (PKe × PKs) (SKe × SKs)) (hs : s.sck = Sim.simCK (domPrins P0) T)
    (hLog : LogOK kc T s.log) :
    NI.OracleEq ell (fun k vd ld => DProg.eval dq (kFetch ce sg kc codec P0 P' B s false k vd ld))
      (fun k vd ld => DProg.eval dq (kFetch ce sg kc codec P0 P' B s true k vd ld)) := by
  intro k k' vd vd' ld hk hv
  cases hv with
  | labeled hLow hTy =>
    by_cases hC : confLe ld.C ell.C
    · have hvv := hLow hC
      have hfk := Sim.flat_lowEquiv hk
      have hfv := Sim.flat_lowEquiv hvv
      refine .labeled (fun _ => ?_) (by simp only [kFetch_ty]; exact hTy)
      show valLowEquivC ell (DProg.eval dq (kFetch ce sg kc codec P0 P' B s false k vd ld))
        (DProg.eval dq (kFetch ce sg kc codec P0 P' B s true k' vd' ld))
      by_cases hf : NI.flat k = true ∧ NI.flat vd = true
      · have := NI.valLowEquivC_flat hk hf.1
        subst this
        have := NI.valLowEquivC_flat hvv hf.2
        subst this
        unfold kFetch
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
              rw [kDeserialize_indep ce sg kc codec P0 P' dq s T hs hLog false true c l _ hp]
              exact valLowEquivC_refl ell _
            · rw [if_neg hg, if_neg hg]; exact hvv
      · have hf' : ¬ (NI.flat k' = true ∧ NI.flat vd' = true) := by rw [← hfk, ← hfv]; exact hf
        simp only [kFetch, if_neg hf, if_neg hf', DProg.eval_ret]
        exact hvv
    · exact .labeled (fun h => absurd h hC) (by simp only [kFetch_ty]; exact hTy)

end Fetch

end KStore
