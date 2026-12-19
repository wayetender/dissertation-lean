import Wrap

/-! # Theorem 5.4 (Leveraged Forgery): the experiment and the first hop

The leveraged-forgery experiment on the store model of `Store.lean`
(category keys are entries of the untrusted store, wrapped to the
members' principal keys and signed by a member): principal `p` gets
fresh keys (`P = P0;P'`); the adversary sees `pub(P)` and picks a term
`t`, a strategy and a continuation; `t` runs for `j` low steps with
`p`'s authority; the continuation sees the history and picks `t'` and
a strategy; `t'` runs for `j'` low steps without `p`'s authority on the
same store.  The adversary wins if the final store holds a valid entry
of `p`-integrity whose payload `p`'s phase never signed.

* `stepLogA`, `stepJL`: `Store.stepJ` with the *ghost log* of signed
  payloads `(v, vk, n)`, each tagged with the integrity clause whose
  category key signed it.
* `lfTree`: the two phases as one interaction tree over the key module:
  phase 1 from `⟨Start(P), Clr(P) | t⟩`, the adversary's continuation
  on the phase-1 history, phase 2 from `⟨Start(P0), Clr(P) | t'⟩` on the
  same store.  `lfRun` runs it against the real key module `hReal`
  under the real policy `ksReal`.
* `lfWinP`: the final history has an entry that deserializes (with the
  category keys fetched from the final history) whose label has an
  integrity clause `cl ⊆ {p}` and whose payload was not signed under
  `cl` in phase 1.  `lfAdvP` is its probability, `lfAdvK` the
  probability that moreover at most `K` category keys were created.
* `empty_clause_invalid`: an entry with an empty integrity clause never
  deserializes (a category without key-holding member is never
  fetchable), so no term for the empty category is needed.
* `lf_le_ideal`: first hop.  `lfAdvK` is at most the probability that
  the *ideal* run (`hIdeal`, `ksIdeal`, no fake wrappings) ends with a
  signature, valid under one of the first `K` generated category keys
  (of a protected category with member `p`), on a payload not signed in
  phase 1 (`winI`), plus the probability that it ends with a forged
  category-key entry.
* `lfF`, `forged_le_lfF`: the latter is at most the EUF-CMA advantage
  of an explicit forger against `p`'s *principal* signing key.

`lfF` and `forged_le_lfF` are in `ForgeryP.lean`; the remaining hops
are in `ForgeryWrap.lean` (wrapped category keys, IND-CCA2) and
`ForgeryInv.lean`, `ForgeryCat.lean` (category signing keys,
EUF-CMA); `ForgeryThm.lean` assembles them (`lfK_le_euf_cca`) and
`ForgeryEx.lean` has the examples. -/

namespace Forgery
open Store OP GP EUF

variable {Msg Sig PK SK : Type}

/-- Signed payloads: value, store key, version. -/
abbrev Payload := Val × Val × Nat

/-- A ghost log: signed payloads with the integrity clause whose
    category key signed them. -/
abbrev GLog := List (Clause × Payload)

/-- The payloads of a ghost log signed under the key of the category `tc`. -/
def logOf (tc : Clause) (L : GLog) : List Payload :=
  (L.filter (catEq ·.1 tc)).map Prod.snd

theorem logOf_append (tc : Clause) (L L' : GLog) :
    logOf tc (L ++ L') = logOf tc L ++ logOf tc L' := by simp [logOf]

theorem catEq_iff {c d : Clause} : catEq c d = true ↔ ∀ x, x ∈ c ↔ x ∈ d := by
  simp only [catEq, Bool.and_eq_true, List.all_eq_true, List.elem_eq_mem, List.contains,
    decide_eq_true_eq]
  exact ⟨fun h x => ⟨h.1 x, h.2 x⟩, fun h => ⟨fun x => (h x).1, fun x => (h x).2⟩⟩

theorem catEq_trans {a b c : Clause} (h1 : catEq a b = true) (h2 : catEq b c = true) :
    catEq a c = true := by
  simp only [catEq_iff] at *; exact fun x => (h1 x).trans (h2 x)

theorem catEq_symm {a b : Clause} (h : catEq a b = true) : catEq b a = true := by
  simp only [catEq_iff] at *; exact fun x => (h x).symm

theorem logOf_congr {a b : Clause} (h : catEq a b = true) (L : GLog) : logOf a L = logOf b L := by
  unfold logOf; congr 2; funext e
  rw [Bool.eq_iff_iff]
  exact ⟨fun h1 => catEq_trans h1 h, fun h1 => catEq_trans h1 (catEq_symm h)⟩

theorem mem_logOf {tc cl : Clause} {x : Payload} {L : GLog} (h : (cl, x) ∈ L)
    (hc : catEq cl tc = true) : x ∈ logOf tc L :=
  List.mem_map.mpr ⟨(cl, x), List.mem_filter.mpr ⟨h, hc⟩, rfl⟩

/-! ## The experiment -/

section Defs
variable (ks : KS Msg Sig PK SK) (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK)
  (codec : Codec Msg Sig) (pv : PubView PK)

/-- `deserialize` without the type check, returning the signed message,
    the signatures and the payload (see `deserialize_iff`). -/
def openEntry (D : Nat → Msg → Msg) (log : Store.Log Msg) (h : Hist Msg Sig PK) (c : Msg)
    (l : Label) : Option (Msg × List Sig × Payload) :=
  match fetchCKs ks log h l.C, fetchCKs ks log h l.I with
  | some cks, some iks =>
      match codec.unbundle (decT cs D cks c) with
      | some (m, sigs) =>
          match codec.decode m with
          | some x => if verT cs iks m sigs then some (m, sigs, x) else none
          | none => none
      | none => none
  | _, _ => none

/-- An entry is valid (deserializes at some type) iff `openEntry` opens it. -/
theorem deserialize_iff (D : Nat → Msg → Msg) (log : Store.Log Msg) (h : Hist Msg Sig PK)
    (c : Msg) (l l' : Label) (ty : VTy) (x : Payload) :
    Store.deserialize ks cs codec D log h c l ty = some (x, l') ↔
      (∃ m sigs, openEntry ks cs codec D log h c l = some (m, sigs, x)) ∧
        typeOf x.1 = ty ∧ l' = l := by
  unfold Store.deserialize openEntry
  cases fetchCKs ks log h l.C <;> cases fetchCKs ks log h l.I <;> simp
  rename_i cks iks
  cases hu : codec.unbundle (decT cs D cks c) with
  | none => simp
  | some ms =>
      obtain ⟨m, sigs⟩ := ms
      cases hd : codec.decode m with
      | none => simp [hd]
      | some y =>
          by_cases hv : verT cs iks m sigs = true <;> simp [hd, hv]
          constructor
          · rintro ⟨h1, rfl, rfl⟩; exact ⟨rfl, h1, rfl⟩
          · rintro ⟨rfl, h1, rfl⟩; exact ⟨h1, rfl, rfl⟩

/-- The ghost log of the next real step: a firing store of `⟨v : l⟩` at
    `k` signs `(v, k, version)` once per integrity clause of `l`. -/
def stepLogA (ell : Label) (rc : Cfg Msg Sig PK) : GLog :=
  match nextAction ell rc.cfg with
  | .store _ k v l => l.I.map fun cl => (cl, (v, k, rc.versions k + 1))
  | _ => []

/-- `Store.stepJ` with the ghost log of signed payloads.  (High steps
    never store, so only the low step of each round signs.) -/
def stepJL (ell : Label) (S : Strategy Msg Sig PK) (fuel : Nat) :
    Nat → Cfg Msg Sig PK × GLog → KM Msg Sig PK (Cfg Msg Sig PK × GLog)
  | 0, y => .ret y
  | j + 1, y => (lowStep ks cs kc codec pv ell S fuel y.1).bind fun rc =>
      stepJL ell S fuel j (rc, y.2 ++ stepLogA ell y.1)

/-- A phase-2 choice: a term and a strategy. -/
abbrev Phase2 (Msg Sig PK SK : Type) := Term × (List (Principal × SK) → Strategy Msg Sig PK)

/-- A leveraged-forgery adversary: from `pub(P)` to a phase-1 term and
    strategy and a continuation which, given the phase-1 history, picks
    the phase-2 term and strategy.  Strategies and continuation receive
    the private keys of the adversary's principals (`advSKs P0`). -/
abbrev LFAdversary (Msg Sig PK SK : Type) :=
  List PK → Dist (Term × (List (Principal × SK) → Strategy Msg Sig PK) ×
    (List (Principal × SK) → Hist Msg Sig PK → Dist (Phase2 Msg Sig PK SK)))

/-- A choice of the adversary. -/
abbrev LFChoice (Msg Sig PK SK : Type) :=
  Term × (List (Principal × SK) → Strategy Msg Sig PK) ×
    (List (Principal × SK) → Hist Msg Sig PK → Dist (Phase2 Msg Sig PK SK))

/-- The outcome of the two phases: configuration and ghost log after
    phase 1 and after phase 2. -/
abbrev Out (Msg Sig PK : Type) := (Cfg Msg Sig PK × GLog) × (Cfg Msg Sig PK × GLog)

/-- **The two phases as one tree** (dissertation Theorem 13): phase 1
    (`lfTree`) from `⟨Start(P), Clr(P) | t⟩`, then phase 2 (`lfPhase2`):
    the adversary's continuation picks `t'`, `S'` from the history, and
    `t'` runs from `⟨Start(P0), Clr(P) | t'⟩` on the same store, with
    `P = P0;P'` and `ℓstore = authority(P0)`.  (The test of the ghost
    flag `frozen` is never taken under the real policy; under a policy
    with a check a frozen run stops.) -/
def lfPhase2 (P0 P' : Keystore PK SK) (a : LFChoice Msg Sig PK SK) (j' fuel : Nat)
    (y1 : Cfg Msg Sig PK × GLog) : KM Msg Sig PK (Out Msg Sig PK) :=
  if y1.1.frozen then .ret (y1, y1)
  else .samp (a.2.2 (advSKs P0) y1.1.hist) fun a' =>
    (stepJL ks cs kc codec pv (authorityLabel P0) (a'.2 (advSKs P0)) fuel j'
      ({ y1.1 with cfg := ⟨startLabel P0, clearanceLabel (P0 ++ P'), a'.1⟩ }, y1.2)).bind fun y2 =>
      .ret (y1, y2)

@[inherit_doc lfPhase2]
def lfTree (P0 P' : Keystore PK SK) (a : LFChoice Msg Sig PK SK) (j j' fuel : Nat) :
    KM Msg Sig PK (Out Msg Sig PK) :=
  (stepJL ks cs kc codec pv (authorityLabel P0) (a.2.1 (advSKs P0)) fuel j
    ({ cfg := ⟨startLabel (P0 ++ P'), clearanceLabel (P0 ++ P'), a.1⟩, hist := [],
       versions := fun _ => 0, log := [], frozen := false }, [])).bind
    (lfPhase2 ks cs kc codec pv P0 P' a j' fuel)

/-- **The winning condition** (`I(l) ⊑ p`, freshness over the signed
    payload): the final history has an entry, valid under the category
    keys fetched from the final history, whose label has an integrity
    clause `cl ⊆ {p}` such that the entry's payload was never signed
    under the key of `cl`'s category in phase 1. -/
def lfWinP (D : Nat → Msg → Msg) (p : Principal) (y : Out Msg Sig PK) : Bool :=
  y.2.1.hist.any fun
    | .putBits c l _ => l.I.any fun cl => cl.all (· == p) &&
        match openEntry ks cs codec D y.2.1.log y.2.1.hist c l with
        | some r => decide (r.2.2 ∉ logOf cl y.1.2)
        | none => false
    | _ => false

/-- The *literal* winning condition of the dissertation: some labeled
    bitstring `⟨b : l⟩` with `I(l) ⊑ p` is valid at the end but does not
    occur in the phase-1 history.  Refuted in `ForgeryEx.lean`. -/
def lfWinLit [DecidableEq Msg] (D : Nat → Msg → Msg) (p : Principal) (y : Out Msg Sig PK) : Bool :=
  y.2.1.hist.any fun
    | .putBits c l _ => l.I.any (fun cl => cl.all (· == p)) &&
        (openEntry ks cs codec D y.2.1.log y.2.1.hist c l).isSome &&
        !(y.1.1.hist.any fun
          | .putBits c' l' _ => decide (c' = c ∧ l' = l)
          | _ => false)
    | _ => false

end Defs

section Exp
variable (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK) (codec : Codec Msg Sig)
  (n : Nat) (P0 : Keystore PK SK) (A : LFAdversary Msg Sig PK SK) (p : Principal)
  (j j' fuel : Nat)

/-- **The leveraged-forgery experiment**: fresh principal keys for `p`;
    the adversary sees `pub(P)` and chooses; the two phases run against
    the real key module under the real policy.  Returns `P'`, the
    outcome and the final key table. -/
def lfRun : Dist (Keystore PK SK × Out Msg Sig PK × Tbl PK SK) :=
  Dist.bind (genKeystoreOf cs [p] n) fun P' =>
    Dist.bind (A ((P0 ++ P').map fun e => e.2.1)) fun a =>
      Dist.bind (GP.run (hReal cs kc n (P0 ++ P'))
        (lfTree (ksReal cs kc (P0 ++ P')) cs kc codec (pubView (P0 ++ P')) P0 P' a j j' fuel) [])
        fun r => Dist.pure (P', r)

/-- The winning condition on an outcome of `lfRun`.  (The real policy
    yields unwrapped private keys only, so no handle is decrypted.) -/
def lfWin (r : Keystore PK SK × Out Msg Sig PK × Tbl PK SK) : Bool :=
  lfWinP (ksReal cs kc (P0 ++ r.1)) cs codec (fun _ m => m) p r.2.1

/-- The probability that the adversary wins the experiment. -/
def lfAdvP : Frac := Dist.prob (lfRun cs kc codec n P0 A p j j' fuel) (lfWin cs kc codec P0 p)

/-- The probability that the adversary wins while at most `K` category
    keys are created during the experiment. -/
def lfAdvK (K : Nat) : Frac :=
  Dist.prob (lfRun cs kc codec n P0 A p j j' fuel)
    fun r => lfWin cs kc codec P0 p r && decide (r.2.2.length ≤ K)

end Exp

/-! ## The real policy uses unwrapped keys only -/

section RealPolicy
variable (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK) (codec : Codec Msg Sig)

theorem fetchWith_inl {D : Keystore PK SK} {pv : PubView PK} {h : Hist Msg Sig PK} {cl : Clause}
    {t : Tok PK SK} (ht : fetchWith cs kc D pv h cl = some t) : ∃ sk, t.2 = .inl sk := by
  unfold fetchWith at ht
  repeat' split at ht
  all_goals first | cases ht | skip
  exact ⟨_, rfl⟩

theorem fetchCKs_real_inl (P : Keystore PK SK) (log : Store.Log Msg) (h : Hist Msg Sig PK) :
    ∀ (cls : List Clause) (ts : List (Tok PK SK)),
      fetchCKs (ksReal cs kc P) log h cls = some ts → ∀ t ∈ ts, ∃ sk, t.2 = .inl sk
  | [], ts, ht, t, hm => by cases ht; cases hm
  | cl :: rest, ts, ht, t, hm => by
      simp only [fetchCKs] at ht
      cases h1 : (ksReal cs kc P).fetch log h cl <;>
        cases h2 : fetchCKs (ksReal cs kc P) log h rest <;> simp [h1, h2] at ht
      subst ht
      rcases List.mem_cons.mp hm with rfl | hm
      · exact fetchWith_inl cs kc h1
      · exact fetchCKs_real_inl P log h rest _ h2 t hm

theorem decT_inl (D D' : Nat → Msg → Msg) : ∀ (ts : List (Tok PK SK)) (c : Msg),
    (∀ t ∈ ts, ∃ sk, t.2 = .inl sk) → decT cs D ts c = decT cs D' ts c
  | [], _, _ => rfl
  | t :: rest, c, h => by
      obtain ⟨sk, hsk⟩ := h t (List.mem_cons_self _ _)
      simp only [decT, hsk]
      rw [decT_inl D D' rest c fun t ht => h t (List.mem_cons_of_mem _ ht)]

/-- Under the real policy the decryption function for handles is irrelevant. -/
theorem openEntry_real_D (P : Keystore PK SK) (D D' : Nat → Msg → Msg) (log : Store.Log Msg)
    (h : Hist Msg Sig PK) (c : Msg) (l : Label) :
    openEntry (ksReal cs kc P) cs codec D log h c l =
      openEntry (ksReal cs kc P) cs codec D' log h c l := by
  unfold openEntry
  cases h1 : fetchCKs (ksReal cs kc P) log h l.C with
  | none => rfl
  | some cks =>
      have e := decT_inl cs D D' cks c (fetchCKs_real_inl cs kc P log h _ _ h1)
      cases fetchCKs (ksReal cs kc P) log h l.I with
      | none => rfl
      | some iks => simp only [e]

theorem fetchCKs_mem {ks : KS Msg Sig PK SK} {log : Store.Log Msg} {h : Hist Msg Sig PK} :
    ∀ {cls : List Clause} {ts : List (Tok PK SK)}, fetchCKs ks log h cls = some ts →
      ∀ cl ∈ cls, ∃ t, ks.fetch log h cl = some t ∧ t ∈ ts
  | [], _, _, cl, hcl => by cases hcl
  | c0 :: rest, ts, ht, cl, hcl => by
      simp only [fetchCKs] at ht
      cases h1 : ks.fetch log h c0 <;> cases h2 : fetchCKs ks log h rest <;> simp [h1, h2] at ht
      subst ht
      rcases List.mem_cons.mp hcl with rfl | hcl
      · exact ⟨_, h1, List.mem_cons_self _ _⟩
      · obtain ⟨t, ht, hm⟩ := fetchCKs_mem h2 cl hcl
        exact ⟨t, ht, List.mem_cons_of_mem _ hm⟩

theorem verT_mem (m : Msg) : ∀ (ts : List (Tok PK SK)) (sigs : List Sig),
    verT cs ts m sigs = true → ∀ t ∈ ts, ∃ s ∈ sigs, cs.verify t.1 m s = true
  | [], _, _, t, ht => by cases ht
  | _ :: _, [], h, _, _ => by simp [verT] at h
  | t0 :: ts, s :: sigs, h, t, ht => by
      simp only [verT, Bool.and_eq_true] at h
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨s, List.mem_cons_self _ _, h.1⟩
      · obtain ⟨s', hs', hv⟩ := verT_mem m ts sigs h.2 t ht
        exact ⟨s', List.mem_cons_of_mem _ hs', hv⟩

/-- What an opened entry gives: tokens for the integrity clauses that
    verify the signatures on the message, which decodes to the payload. -/
theorem openEntry_some {ks : KS Msg Sig PK SK} {D : Nat → Msg → Msg} {log : Store.Log Msg}
    {h : Hist Msg Sig PK} {c : Msg} {l : Label} {r : Msg × List Sig × Payload}
    (ho : openEntry ks cs codec D log h c l = some r) :
    ∃ iks, fetchCKs ks log h l.I = some iks ∧ verT cs iks r.1 r.2.1 = true ∧
      codec.decode r.1 = some r.2.2 := by
  unfold openEntry at ho
  cases h1 : fetchCKs ks log h l.C <;> cases h2 : fetchCKs ks log h l.I <;>
    simp only [h1, h2] at ho <;> try cases ho
  rename_i cks iks
  cases hu : codec.unbundle (decT cs D cks c) with
  | none => simp [hu] at ho
  | some ms =>
      obtain ⟨m', sigs'⟩ := ms
      cases hd : codec.decode m' with
      | none => simp [hu, hd] at ho
      | some x' =>
          by_cases hv : verT cs iks m' sigs' = true <;> simp [hu, hd, hv] at ho
          subst ho
          exact ⟨iks, rfl, hv, hd⟩

/-- **A category without key-holding member is never fetchable.**  In
    particular the empty category: its `initialize_ck` entries are
    unsigned. -/
theorem fetchWith_noSigner {D : Keystore PK SK} {pv : PubView PK} {h : Hist Msg Sig PK}
    {cl : Clause} (hn : D.find? (fun e => e.2.2.isSome && cl.contains e.1) = none) :
    fetchWith cs kc D pv h cl = none := by
  unfold fetchWith
  rw [hn]
  cases lastCK h cl with
  | none => rfl
  | some r => obtain ⟨c, pk, ws, s⟩ := r; cases s <;> rfl

/-- **Entries with an empty integrity clause never deserialize**: the
    empty-clause case of the dissertation's `I(l) ⊑ p` is void in this
    model, and needs no term in the bound. -/
theorem empty_clause_invalid (P : Keystore PK SK) (D : Nat → Msg → Msg) (log : Store.Log Msg)
    (h : Hist Msg Sig PK) (c : Msg) (l : Label) (hl : [] ∈ l.I) :
    openEntry (ksReal cs kc P) cs codec D log h c l = none := by
  cases ho : openEntry (ksReal cs kc P) cs codec D log h c l with
  | none => rfl
  | some r =>
      obtain ⟨iks, hf, -, -⟩ := openEntry_some cs codec ho
      obtain ⟨t, ht, -⟩ := fetchCKs_mem hf [] hl
      have : fetchWith cs kc P (pubView P) h [] = none := fetchWith_noSigner cs kc (by
        cases hfd : P.find? (fun e => e.2.2.isSome && ([] : Clause).contains e.1) with
        | none => rfl
        | some e => have := (find?_some_mem hfd).2; simp at this)
      rw [show (ksReal cs kc P).fetch log h [] = fetchWith cs kc P (pubView P) h [] from rfl,
        this] at ht
      cases ht

end RealPolicy

/-! ## First hop: real runs and ideal runs agree until a forgery -/

section SubTrees
variable (ks : KS Msg Sig PK SK) {cs : Cryptosystem Msg Msg Sig PK SK} (kc : KCodec Msg PK SK)
  (codec : Codec Msg Sig) (pv : PubView PK) (hcs : CSSub cs) (hks : ∀ h, SubT (ks.ok h))

theorem stepJL_subT (ell : Label) {S : Strategy Msg Sig PK} (hS : ∀ h, Sub (S h)) (fuel : Nat) :
    ∀ (j : Nat) (y : Cfg Msg Sig PK × GLog), SubT (stepJL ks cs kc codec pv ell S fuel j y)
  | 0, _ => .ret _
  | j + 1, y => (lowStep_subT ks kc codec pv hcs hks ell hS fuel y.1).bind fun _ =>
      stepJL_subT ell hS fuel j _

/-- A frozen run stays where it is (only the ghost log grows). -/
theorem stepJL_frozen (ell : Label) (S : Strategy Msg Sig PK) (fuel : Nat) : ∀ (j : Nat)
    (rc : Cfg Msg Sig PK) (L : GLog), rc.frozen = true →
    ∃ L', stepJL ks cs kc codec pv ell S fuel j (rc, L) = .ret (rc, L')
  | 0, _, L, _ => ⟨L, rfl⟩
  | j + 1, rc, L, h => by
      simp only [stepJL, lowStep, h, ↓reduceIte, ret_bind]
      exact stepJL_frozen ell S fuel j rc _ h

/-- Phase 2 against a sub-probability key module is a sub-probability. -/
theorem lfPhase2_sub (P0 P' : Keystore PK SK) (a : LFChoice Msg Sig PK SK) (j' fuel : Nat)
    (hA' : ∀ h, Sub (a.2.2 (advSKs P0) h))
    (hS' : ∀ h a', a' ∈ (a.2.2 (advSKs P0) h).map Prod.fst → ∀ h', Sub (a'.2 (advSKs P0) h'))
    {T : Type} (h : Handler (KQ Msg Sig PK) (KR Msg Sig PK) T) (hh : ∀ q s, Sub (h q s))
    (y1 : Cfg Msg Sig PK × GLog) (s : T) :
    Sub (run h (lfPhase2 ks cs kc codec pv P0 P' a j' fuel y1) s) := by
  unfold lfPhase2
  split
  · exact Sub.pure _
  · rw [run_samp]
    refine (hA' _).bind fun a' ha' => ?_
    rw [run_bind]
    exact (SubT.run hh (stepJL_subT ks kc codec pv hcs hks _ (hS' _ a' ha') fuel j' _) _).bind
      fun _ _ => Sub.pure _

end SubTrees

section Hop
variable [DecidableEq Msg] (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK)
  (codec : Codec Msg Sig) (n : Nat) (P0 P' : Keystore PK SK) (m0 : Msg) (ell : Label)
  (S : Strategy Msg Sig PK) (fuel : Nat)

theorem real_low_bind {β : Type} (rc : Cfg Msg Sig PK) (T : Tbl PK SK)
    (G : Cfg Msg Sig PK × Tbl PK SK → Dist β) :
    Dist.bind (run (hReal cs kc n (P0 ++ P'))
        (lowStep (ksReal cs kc (P0 ++ P')) cs kc codec (pubView (P0 ++ P')) ell S fuel rc) T) G =
      if rc.frozen then G (rc, T)
      else Dist.bind (S rc.hist) fun ext =>
        Dist.bind
          (Dist.bind (run (hReal cs kc n (P0 ++ P'))
              (realStep (ksReal cs kc (P0 ++ P')) cs kc codec (pubView (P0 ++ P')) ell
                { rc with hist := rc.hist ++ ext }) T) fun r =>
            run (hReal cs kc n (P0 ++ P'))
              (runUntilLow (ksReal cs kc (P0 ++ P')) cs kc codec (pubView (P0 ++ P')) ell fuel r.1)
              r.2) G := by
  cases h : rc.frozen with
  | true => simp only [lowStep, h, ↓reduceIte, run_ret, Dist.bind_pure_left_dist]
  | false =>
      simp only [lowStep, h, Bool.false_eq_true, ↓reduceIte, ksReal, ret_bind, run_samp, run_bind,
        Dist.bind_assoc]

theorem ideal_low_bind {β : Type} (rc : Cfg Msg Sig PK) (s : IState Msg PK SK)
    (G : Cfg Msg Sig PK × IState Msg PK SK → Dist β) :
    Dist.bind (run (hIdeal cs kc n P0 P' m0)
        (lowStep (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))) cs kc codec
          (pubView (P0 ++ P')) ell S fuel rc) s) G =
      if rc.frozen then G (rc, s)
      else Dist.bind (S rc.hist) fun ext =>
        if (rc.hist ++ ext).any (forged cs kc (domPrins P0) (pubView (P0 ++ P')) s.2.1) then
          G ({ rc with hist := rc.hist ++ ext, frozen := true }, s)
        else Dist.bind
          (Dist.bind (run (hIdeal cs kc n P0 P' m0)
              (realStep (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))) cs kc codec
                (pubView (P0 ++ P')) ell { rc with hist := rc.hist ++ ext }) s) fun r =>
            run (hIdeal cs kc n P0 P' m0)
              (runUntilLow (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))) cs kc codec
                (pubView (P0 ++ P')) ell fuel r.1) r.2) G := by
  cases h : rc.frozen with
  | true => simp only [lowStep, h, ↓reduceIte, run_ret, Dist.bind_pure_left_dist]
  | false =>
      simp only [lowStep, h, Bool.false_eq_true, ↓reduceIte, ksIdeal, ret_bind, samp_bind,
        ask_bind, run_samp, run_ask, run_bind, hIdeal, Dist.bind_assoc, Dist.bind_pure_left_dist]
      congr 1; funext ext
      cases (rc.hist ++ ext).any (forged cs kc (domPrins P0) (pubView (P0 ++ P')) s.2.1) with
      | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, run_ret,
          Dist.bind_pure_left_dist]
      | false => simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, run_bind,
          Dist.bind_assoc]

variable {cs kc P0 P'}

/-- **Real ≤ ideal + forgery, with ghost log and key tables.**  For
    tests `K` of the real outcome and `K'`, `F` of the ideal outcome
    with `K ≤ K' + F` on related outcomes and `F = 1` on frozen ideal
    outcomes with a forged entry. -/
theorem real_le_idealL (hok : HonestOK cs P0 P') (hcs : CSSub cs) (hS : ∀ h, Sub (S h))
    (K : (Cfg Msg Sig PK × GLog) × Tbl PK SK → Dist Bool)
    (K' F : (Cfg Msg Sig PK × GLog) × IState Msg PK SK → Dist Bool)
    (hK : ∀ x, Dist.prob (K x) (fun b => b) ≤ Frac.one)
    (ha : ∀ y s, Inv cs kc P0 P' y.1.log y.1.hist s →
      Dist.prob (K (y, s.1)) (fun b => b) ≤
        Frac.add (Dist.prob (K' (y, s)) (fun b => b)) (Dist.prob (F (y, s)) (fun b => b)))
    (hb : ∀ y s, y.1.frozen = true → hasForged cs kc P0 P' (y.1, s) = true →
      Frac.one ≤ Dist.prob (F (y, s)) (fun b => b)) :
    ∀ (j : Nat) (y : Cfg Msg Sig PK × GLog) (s : IState Msg PK SK),
      Inv cs kc P0 P' y.1.log y.1.hist s →
      Dist.prob (Dist.bind (run (hReal cs kc n (P0 ++ P'))
          (stepJL (ksReal cs kc (P0 ++ P')) cs kc codec (pubView (P0 ++ P')) ell S fuel j y) s.1) K)
          (fun b => b) ≤
        Frac.add
          (Dist.prob (Dist.bind (run (hIdeal cs kc n P0 P' m0)
            (stepJL (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))) cs kc codec
              (pubView (P0 ++ P')) ell S fuel j y) s) K') (fun b => b))
          (Dist.prob (Dist.bind (run (hIdeal cs kc n P0 P' m0)
            (stepJL (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))) cs kc codec
              (pubView (P0 ++ P')) ell S fuel j y) s) F) (fun b => b))
  | 0, y, s, hI => by
      simp only [stepJL, run_ret, Dist.bind_pure_left_dist]
      exact ha y s hI
  | j + 1, y, s, hI => by
      have hh := hReal_sub hcs kc n (P0 ++ P')
      simp only [stepJL, run_bind, Dist.bind_assoc]
      rw [real_low_bind, ideal_low_bind, ideal_low_bind]
      by_cases hfz : y.1.frozen = true
      · rw [if_pos hfz, if_pos hfz, if_pos hfz]
        exact real_le_idealL hok hcs hS K K' F hK ha hb j _ s hI
      · rw [if_neg hfz, if_neg hfz, if_neg hfz]
        refine prob_bind_le_add fun ext _ => ?_
        cases hchk : (y.1.hist ++ ext).any
            (forged cs kc (domPrins P0) (pubView (P0 ++ P')) s.2.1) with
        | true =>
            simp only [↓reduceIte]
            obtain ⟨L', hL'⟩ := stepJL_frozen (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P')))
              (cs := cs) kc codec (pubView (P0 ++ P')) ell S fuel j
              { y.1 with hist := y.1.hist ++ ext, frozen := true } (y.2 ++ stepLogA ell y.1) rfl
            rw [hL']
            simp only [run_ret, Dist.bind_pure_left_dist]
            refine Frac.le_trans ?_ (Frac.le_trans
              (hb ({ y.1 with hist := y.1.hist ++ ext, frozen := true }, L') s rfl
                (by simpa [hasForged] using hchk))
              (by rw [Frac.add_comm]; exact Frac.le_add_left))
            exact sub_bind2
              (SubT.run hh (realStep_subT (ksReal cs kc (P0 ++ P')) kc codec
                (pubView (P0 ++ P')) hcs ell { y.1 with hist := y.1.hist ++ ext }) s.1)
              (fun r => SubT.run hh (runUntilLow_subT (ksReal cs kc (P0 ++ P')) kc codec
                  (pubView (P0 ++ P')) hcs ell fuel r.1) r.2)
              (fun r => SubT.run hh (stepJL_subT (ksReal cs kc (P0 ++ P')) kc codec _ hcs
                  (fun _ => SubT.ret true) ell hS fuel j _) r.2 K fun x _ => hK x)
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hI' : Inv cs kc P0 P' y.1.log (y.1.hist ++ ext) s :=
              ⟨hI.cnt, hI.logOK, hI.signed, hchk⟩
            refine Rel.le_add (lowBody_rel codec n m0 ell fuel hok
              { y.1 with hist := y.1.hist ++ ext } hI') (fun y => (y.1, y.2.1))
              (fun x y hxy => Prod.ext hxy.1 hxy.2.1) fun x y hxy => ?_
            obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
            obtain ⟨e1, e2, e3⟩ := hxy
            simp only at e1 e2 e3
            subst e1 e2
            exact real_le_idealL hok hcs hS K K' F hK ha hb j _ y2 e3

end Hop

/-! ## The ideal experiment -/

section Ideal
variable [DecidableEq Msg] (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK)
  (codec : Codec Msg Sig) (n : Nat) (P0 : Keystore PK SK) (A : LFAdversary Msg Sig PK SK)
  (p : Principal) (j j' fuel : Nat) (m0 : Msg)

/-- The leveraged-forgery experiment against the ideal key module (with
    `cnt` fake wrappings) under the ideal policy, with the test `F` of
    the outcome and the final state of the key module. -/
def lfIdealWith (cnt : Nat)
    (F : Keystore PK SK → Out Msg Sig PK × IState Msg PK SK → Dist Bool) : Dist Bool :=
  Dist.bind (genKeystoreOf cs [p] n) fun P' =>
    Dist.bind (A ((P0 ++ P').map fun e => e.2.1)) fun a =>
      Dist.bind (GP.run (hIdeal cs kc n P0 P' m0)
        (lfTree (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))) cs kc codec
          (pubView (P0 ++ P')) P0 P' a j j' fuel) ([], [], cnt)) (F P')

/-- A forgery under the `i`-th generated category key: the key belongs
    to a protected category with member `p`, and the final history has
    an entry that opens (under the ideal policy) to a message with a
    signature valid under that key, whose payload was not signed under
    the key's category in phase 1. -/
def winAt (P' : Keystore PK SK) (i : Nat) (r : Out Msg Sig PK × IState Msg PK SK) : Bool :=
  match r.2.1[i]? with
  | some e => protectedCat (domPrins P0) e.1 && e.1.contains p && r.1.2.1.hist.any fun
      | .putBits c l _ =>
          match openEntry (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))) cs codec
            (tblDec cs r.2.1) r.1.2.1.log r.1.2.1.hist c l with
          | some o => o.2.1.any (cs.verify e.2.1 o.1) && decide (o.2.2 ∉ logOf e.1 r.1.1.2)
          | none => false
      | _ => false
  | none => false

/-- A forgery under one of the first `K` generated category keys. -/
def winI (P' : Keystore PK SK) (K : Nat) (r : Out Msg Sig PK × IState Msg PK SK) : Bool :=
  (List.range K).any fun i => winAt cs kc codec P0 p P' i r

/-- The adversary's strategies and continuations are sub-probabilities. -/
def LFAdversary.Sub (P0 : Keystore PK SK) (A : LFAdversary Msg Sig PK SK) : Prop :=
  ∀ pubs a, a ∈ (A pubs).map Prod.fst →
    (∀ h, GP.Sub (a.2.1 (advSKs P0) h)) ∧ (∀ h, GP.Sub (a.2.2 (advSKs P0) h)) ∧
    ∀ h a', a' ∈ (a.2.2 (advSKs P0) h).map Prod.fst → ∀ h', GP.Sub (a'.2 (advSKs P0) h')

variable {cs kc P0}

/-- The two phases, real and ideal. -/
theorem lfTree_le_ideal {P' : Keystore PK SK} (hok : HonestOK cs P0 P') (hcs : CSSub cs)
    (a : LFChoice Msg Sig PK SK)
    (hS : ∀ h, GP.Sub (a.2.1 (advSKs P0) h)) (hA' : ∀ h, GP.Sub (a.2.2 (advSKs P0) h))
    (hS' : ∀ h a', a' ∈ (a.2.2 (advSKs P0) h).map Prod.fst → ∀ h', GP.Sub (a'.2 (advSKs P0) h'))
    (K : Out Msg Sig PK × Tbl PK SK → Dist Bool)
    (K' F : Out Msg Sig PK × IState Msg PK SK → Dist Bool)
    (hK : ∀ x, Dist.prob (K x) (fun b => b) ≤ Frac.one)
    (ha : ∀ y s, Inv cs kc P0 P' y.2.1.log y.2.1.hist s →
      Dist.prob (K (y, s.1)) (fun b => b) ≤
        Frac.add (Dist.prob (K' (y, s)) (fun b => b)) (Dist.prob (F (y, s)) (fun b => b)))
    (hb : ∀ y s, y.2.1.frozen = true → hasForged cs kc P0 P' (y.2.1, s) = true →
      Frac.one ≤ Dist.prob (F (y, s)) (fun b => b)) :
    Dist.prob (Dist.bind (run (hReal cs kc n (P0 ++ P'))
        (lfTree (ksReal cs kc (P0 ++ P')) cs kc codec (pubView (P0 ++ P')) P0 P' a j j' fuel) []) K)
        (fun b => b) ≤
      Frac.add
        (Dist.prob (Dist.bind (run (hIdeal cs kc n P0 P' m0)
          (lfTree (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))) cs kc codec
            (pubView (P0 ++ P')) P0 P' a j j' fuel) ([], [], 0)) K') (fun b => b))
        (Dist.prob (Dist.bind (run (hIdeal cs kc n P0 P' m0)
          (lfTree (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))) cs kc codec
            (pubView (P0 ++ P')) P0 P' a j j' fuel) ([], [], 0)) F) (fun b => b)) := by
  have hh := hReal_sub hcs kc n (P0 ++ P')
  unfold lfTree
  simp only [run_bind, Dist.bind_assoc]
  refine real_le_idealL codec n m0 _ _ fuel hok hcs hS
    (fun x => Dist.bind (run (hReal cs kc n (P0 ++ P'))
      (lfPhase2 (ksReal cs kc (P0 ++ P')) cs kc codec (pubView (P0 ++ P')) P0 P' a j' fuel x.1)
      x.2) K) _ _ (fun x => ?_) (fun y1 s hI => ?_) (fun y1 s hfz hf => ?_) j _ ([], [], 0)
    (inv_init P')
  · exact lfPhase2_sub (ksReal cs kc (P0 ++ P')) kc codec _ hcs (fun _ => SubT.ret true) P0 P' a
      j' fuel hA' hS' _ hh
      x.1 x.2 K fun x _ => hK x
  · unfold lfPhase2
    by_cases hfz : y1.1.frozen = true
    · simp only [hfz, ↓reduceIte, run_ret, Dist.bind_pure_left_dist]
      exact ha (y1, y1) s hI
    · simp only [hfz, Bool.false_eq_true, ↓reduceIte, run_samp, run_bind, run_ret,
        Dist.bind_assoc, Dist.bind_pure_left_dist]
      refine prob_bind_le_add fun a' ha' => ?_
      exact real_le_idealL codec n m0 _ _ fuel hok hcs (hS' _ a' ha')
        (fun x => K ((y1, x.1), x.2)) (fun x => K' ((y1, x.1), x.2)) (fun x => F ((y1, x.1), x.2))
        (fun x => hK _) (fun y s hI => ha (y1, y) s hI) (fun y s h1 h2 => hb (y1, y) s h1 h2)
        j' _ s hI
  · simp only [lfPhase2, hfz, ↓reduceIte, run_ret, Dist.bind_pure_left_dist]
    exact hb (y1, y1) s hfz hf

theorem openEntry_eq {P' : Keystore PK SK} (hok : HonestOK cs P0 P') {log : Store.Log Msg}
    {h : Hist Msg Sig PK} {s : IState Msg PK SK} (hI : Inv cs kc P0 P' log h s) (c : Msg)
    (l : Label) :
    openEntry (ksReal cs kc (P0 ++ P')) cs codec (tblDec cs s.1) log h c l =
      openEntry (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))) cs codec (tblDec cs s.1)
        log h c l := by
  unfold openEntry
  rcases fetchCKs_rel hok hI l.C with ⟨a, b⟩ | ⟨ts, ts', a, b, c1⟩
  · rw [a, b]
  · rcases fetchCKs_rel hok hI l.I with ⟨a', b'⟩ | ⟨us, us', a', b', c2⟩
    · rw [a, b, a', b']
    · rw [a, b, a', b']
      simp only [decT_eq c1, verT_eq c2]

/-- What the ideal `fetch_ck` returns for a protected category: the
    handle logged for the content of the latest entry. -/
theorem fetchIdeal_prot {adv : List Principal} {D : Keystore PK SK} {pv : PubView PK}
    {log : Store.Log Msg} {h : Hist Msg Sig PK} {cl : Clause} {t : Tok PK SK}
    (hp : protectedCat adv cl = true) (ht : fetchIdeal cs kc adv D pv log h cl = some t) :
    ∃ c pk ws e, catEq cl c = true ∧ e ∈ log ∧ e.1 = kc.encCK (c, pk, ws) ∧ t = (pk, .inr e.2) ∧
      (signer pv cl).isSome = true := by
  simp only [fetchIdeal, hp, if_true] at ht
  cases hl : lastCK h cl with
  | none => simp [hl] at ht
  | some r =>
      obtain ⟨c, pk, ws, sg⟩ := r
      cases sg with
      | none => simp [hl] at ht
      | some sg =>
          simp only [hl] at ht
          split at ht
          · rename_i hc
            cases hf : log.find? (fun e => decide (e.1 = kc.encCK (c, pk, ws))) with
            | none => simp [hf] at ht
            | some e =>
                simp only [hf, Option.map, Option.some.injEq] at ht
                obtain ⟨hm, he⟩ := find?_some_mem hf
                simp only [Bool.and_eq_true] at hc
                exact ⟨c, pk, ws, e, (lastCK_mem hl).1, hm, by simpa using he, ht.symm, hc.1⟩
          · cases ht

theorem signer_mem {pv : PubView PK} {cl : Clause} (h : (signer pv cl).isSome = true) :
    ∃ q, q ∈ cl := by
  cases hf : pv.find? (fun e => e.2.2 && cl.contains e.1) with
  | none => unfold signer at h; rw [hf] at h; cases h
  | some e =>
      have := (find?_some_mem hf).2
      simp only [Bool.and_eq_true] at this
      exact ⟨e.1, by simpa using this.2⟩

/-- **A win of the real experiment is a forgery under a generated
    category key** in the related ideal outcome. -/
theorem win_winI {P' : Keystore PK SK} (hok : HonestOK cs P0 P') (hp : p ∉ domPrins P0)
    (y : Out Msg Sig PK) (s : IState Msg PK SK) (hI : Inv cs kc P0 P' y.2.1.log y.2.1.hist s)
    (K : Nat) (hK : s.1.length ≤ K)
    (hw : lfWinP (ksReal cs kc (P0 ++ P')) cs codec (fun _ m => m) p y = true) :
    winI cs kc codec P0 p P' K (y, s) = true := by
  simp only [lfWinP, List.any_eq_true] at hw
  obtain ⟨it, hit, hw⟩ := hw
  cases it with
  | skip => cases hw
  | putCK _ _ _ _ => cases hw
  | putBits c l vk =>
      simp only [List.any_eq_true, Bool.and_eq_true] at hw
      obtain ⟨cl, hcl, hsub, ho⟩ := hw
      rw [openEntry_real_D cs kc codec _ _ (tblDec cs s.1), openEntry_eq codec hok hI] at ho
      cases hoe : openEntry (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))) cs codec
          (tblDec cs s.1) y.2.1.log y.2.1.hist c l with
      | none => simp [hoe] at ho
      | some r =>
          simp only [hoe, decide_eq_true_eq] at ho
          obtain ⟨iks, hf, hv, -⟩ := openEntry_some cs codec hoe
          obtain ⟨t, ht, htm⟩ := fetchCKs_mem hf cl hcl
          obtain ⟨sg, hsg, hvs⟩ := verT_mem cs _ _ _ hv t htm
          have hall : ∀ q ∈ cl, q = p := by simpa using hsub
          have hprot : protectedCat (domPrins P0) cl = true := by
            simp only [protectedCat, List.all_eq_true]
            intro q hq
            rw [hall q hq]; simpa using hp
          obtain ⟨c', pk, ws, e, hcat, he, he1, rfl, hsig⟩ := fetchIdeal_prot hprot ht
          obtain ⟨q, hq⟩ := signer_mem hsig
          have hpc : cl.contains p = true := by simpa using (hall q hq) ▸ hq
          obtain ⟨c2, pk2, ws2, sk, h1, h2, -⟩ := hI.logOK e he
          have hinj := kc.encCK_inj _ _ (h1.symm.trans he1)
          simp only [Prod.mk.injEq] at hinj
          obtain ⟨rfl, rfl, rfl⟩ := hinj
          have hlt : e.2 < s.1.length := by
            cases Nat.lt_or_ge e.2 s.1.length with
            | inl h => exact h
            | inr h => rw [List.getElem?_eq_none h] at h2; cases h2
          refine List.any_eq_true.mpr ⟨e.2, mem_range_of_lt (Nat.lt_of_lt_of_le hlt hK), ?_⟩
          simp only [winAt, h2, Bool.and_eq_true, List.any_eq_true]
          refine ⟨⟨by rw [← protectedCat_catEq _ hcat]; exact hprot,
            by rw [← catEq_contains hcat]; exact hpc⟩, _, hit, ?_⟩
          simp only [hoe, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
          exact ⟨⟨sg, hsg, hvs⟩, by rw [← logOf_congr hcat]; exact ho⟩

variable (cs kc P0)

/-- **First hop.**  The probability of a win with at most `K` category
    keys is at most the probability that the ideal run ends with a
    forgery under one of the first `K` generated category keys, plus
    the probability that it ends with a forged category-key entry. -/
theorem lf_le_ideal (K : Nat)
    (hok : ∀ P', P' ∈ (genKeystoreOf cs [p] n).map Prod.fst → HonestOK cs P0 P')
    (hcs : CSSub cs) (hA : A.Sub P0) (hp : p ∉ domPrins P0) :
    lfAdvK cs kc codec n P0 A p j j' fuel K ≤
      Frac.add
        (Dist.prob (lfIdealWith cs kc codec n P0 A p j j' fuel m0 0 fun P' r =>
          Dist.pure (winI cs kc codec P0 p P' K r)) (fun b => b))
        (Dist.prob (lfIdealWith cs kc codec n P0 A p j j' fuel m0 0 fun P' r =>
          Dist.pure (hasForged cs kc P0 P' (r.1.2.1, r.2))) (fun b => b)) := by
  unfold lfAdvK lfRun lfIdealWith
  rw [← Dist.prob_bind_pure]
  simp only [Dist.bind_assoc, Dist.bind_pure_left_dist]
  refine prob_bind_le_add fun P' hP' => prob_bind_le_add fun a ha => ?_
  obtain ⟨hS, hA', hS'⟩ := hA _ a ha
  refine lfTree_le_ideal codec n j j' fuel m0 (hok P' hP') hcs a hS hA' hS' _ _ _
    (fun x => prob_pure_le_one _) (fun y s hI => ?_) (fun y s _ hf => ?_)
  · cases hw : (lfWin cs kc codec P0 p (P', y, s.1) && decide (s.1.length ≤ K)) with
    | false => exact Frac.zero_le _
    | true =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        rw [win_winI codec p (hok P' hP') hp y s hI K hw.2 hw.1]
        exact Frac.le_add_left
  · rw [hf]; exact Frac.le_refl _

end Ideal

end Forgery

#print axioms Forgery.empty_clause_invalid
#print axioms Forgery.lf_le_ideal
