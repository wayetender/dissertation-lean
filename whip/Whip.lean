/-
  Whip — Correct Blame, in Lean 4
  ================================
  Source: Lucas Waye, Stephen Chong, Christos Dimoulas,
  "Whip: Higher-Order Contracts for Modern Services",
  Proc. ACM Program. Lang. 1, ICFP, Article 36 (Sept 2017),
  and Ch. 2 / App. A of Waye's PhD dissertation
  "Composable Enhancements for Gradual Assurances" (Harvard, June 2017).

  What is formalised here (pilot, §5 "Correct Blame"):
  * Core WM syntax (§4.1, Fig. 6–7): hosts, messages, service/request entries.
  * Adapter state σ = (S, B, C, errors, V) (§4.3, Fig. 8).
    The specification S is represented by the (total) pre/post predicates
    `σ.pre`, `σ.post` on messages; the confirmation map C is not needed
    for the blame theorem itself and is omitted from this core model.
  * Blame-consistent-with-provenance, `P ⊩ blame l for se` (§5, p. 36:20),
    as an inductive predicate on the adapter state.
  * Well-formedness of an adapter state (App. A.3):
    every blame label in the registry is blame-consistent with provenance,
    for service entries and for request entries, and blame/provenance
    domains agree on non-empty entries.
  * The error-generating part of `lift` (Fig. 10):
    - a request whose pre-condition fails logs `Pre se l`, where `l` is
      the sending adapter's own label (Enhanced-Send, §4.4.1), or `†`
      when the message is received from an unenhanced sender
      (Unenhanced-Receive, §4.4.2);
    - a reply whose post-condition fails logs `Post se H`, where `H` is
      the blame recorded for the request entry (Fig. 10, line 8).
  * The Correct Blame theorem (§5, p. 36:21), for this core model.

  What is now proved (Part II, App. A, Lemmas A.2–A.4):
  * Executable `lift` / `lower` / `updateLift` / `updateLower`
    (Figs. 10–11), with `entries` per Fig. 10.
  * Lemma A.2: `lift_preserves_wellFormed` — `lift` preserves
    well-formedness, under the label condition of A.2
    (`LabelCond`: the lift label is the adapter's own label when the
    sender is the wrapped host, and `†` otherwise). Proved via a
    pointwise transport lemma for `BlameConsistentAux`
    (`blameConsistentAux_transport_pointwise`) and a generic
    conditional-insert preservation lemma (`wellFormed_insertSE`).
  * Lemma A.4(1) for `lift` and for `lower`: pre/post predicates,
    host, label (and blameReq for `lift`) do not change. The
    domain-coherence direction WellFormed needs (non-empty blame
    implies provenance isSome) is preserved by both, as the third
    component of the preservation theorems; the paper's A.4(2) iff
    about presence in the maps is *not* claimed — in our List model
    an inserted entry can carry an empty blame list (e.g.
    `blameReq re = []` in the reply case).
  * Lemma A.3: `lower_preserves_wellFormed` — `lower` preserves
    well-formedness, under message well-formedness
    (`MsgWellFormed (lower σ em k) em k`): the blame labels carried
    by the enhanced message are blame-consistent in the result
    state. See the Part II header note below for why this is a
    hypothesis here.
  * `correctBlame_lift`: a `lift` step that logs a new error satisfies
    the conclusions of `correctBlame`, proved directly from
    `lift_preserves_wellFormed`. Note: a `lift` step is in general
    *not* a `Step` of Part I — `updateLift` inserts into
    blame/provenance, while `Step` requires those to be unchanged —
    so it is not cast as a `Step`; the conclusions are the same.

  What is now proved (Part III, App. A, Thm A.5):
  * Process syntax `Proc` (§4.1, Fig. 6): black boxes, raw and
    enhanced messages, adapters `mon_l(σ, Pa)`, parallel composition.
  * Process-level blame consistency `ProcBlameConsistent` (§5): a
    label is consistent for `se` in P if some adapter of P justifies
    it locally, or if a `seIntro`/`learned` link recorded by some
    adapter of P leads to it. In the paper every link is anchored at
    one adapter; here each link is anchored at whichever adapter of P
    records it — this is the repair that makes A.3 go through (see
    the Part III header note in the file).
  * Process well-formedness `WellFormedProc` (App. A.3, p. 36:2),
    the paper's definition: every blame label in every adapter is
    consistent in the whole process P, and every enhanced message in
    P is well-formed in P (`MsgWellFormedProc`).
  * `process_preserves_wellFormed` (Thm A.5): well-formedness is
    preserved over all eight `ProcStep` steps (black-box send/receive,
    enhanced/unenhanced adapter send/receive, bypass send/receive),
    via `wf_lift_adapter` (A.2 at process level) and
    `wf_lower_adapter` (A.3 at process level).
  * `correctBlame_proc_sendEnhanced`: Correct Blame at process level
    for an enhanced send.

  What is deliberately abstracted / remains (not hidden):
  * Full structural congruence (App. A.2, Thm A.1) is not formalised:
    steps are stated with the acting component at the left of the
    top-level parallel composition. A.5 is proved for steps in this
    normal form.
  * The confirmation map C of Fig. 8 is still omitted from `State`,
    so the confirmation lines of Fig. 11 have no counterpart, and
    `enhance` carries `idConf = false`.
  * The state-level `lower_preserves_wellFormed` (Part II) still
    carries its `MsgWellFormed (lower σ em k) em k` hypothesis. That
    hypothesis is NOT discharged by a local bridge — no such bridge
    exists in general, since a message label's process-level
    derivation may be anchored at the sender, not the receiver.
    Instead Thm A.5 is proved directly at process level from
    process-level message well-formedness, which is the paper's
    actual A.3 argument. The state-level lemma remains as the local
    special case.
  * The `learned` provenance case is modelled with an explicit source
    entry (`Prov.learned src`): blame for a learned entry follows blame
    for its source, mirroring the message-well-formedness condition in
    App. A.3 that an enhanced message's blame labels are themselves
    blame-consistent.

  No `sorry` anywhere in this file: `lean Whip.lean` must succeed.
-/

/-- §4.1: host names. -/
abbrev Host := String

/-- §4.2, Fig. 7: contract names `k ∈ K` and contract indices `v ∈ V`. -/
abbrev ContractName := String
abbrev Index := String

/-- Fig. 7: blame labels `l ∈ L`, plus the unknown label `†` (§3.3).
    `†` is used for blame from non-Whip-enhanced services, and whenever
    the sender's adapter label is not known. -/
inductive Label where
  | ofHost : Host → Label
  | unknown : Label
  deriving DecidableEq, Repr

/-- Fig. 7: service entries `se ::= a satisfies k⟨v⟩`. -/
structure ServiceEntry where
  host : Host
  contract : ContractName
  index : Index
  deriving DecidableEq, Repr

/-- Fig. 7: request entries `re ::= #n from a expects se`. -/
structure RequestEntry where
  reqId : Nat
  sender : Host
  se : ServiceEntry
  deriving DecidableEq, Repr

/-- §4.1: messages are requests or replies, `req #n from a : s` /
    `reply #n from a : s`. The payload `s` is opaque (a bit string in
    the paper); `identified` is the single service identified in the
    payload (§4.4), if any. -/
inductive MsgKind where
  | req : MsgKind
  | reply : MsgKind
  deriving DecidableEq, Repr

structure Msg where
  kind : MsgKind
  reqId : Nat
  sender : Host
  dest : Host
  index : Index
  identified : Option ServiceEntry
  payload : String
  deriving DecidableEq, Repr

/-- Fig. 8, shaded part (§5): provenance entries.
    `intro h`        — `se` was introduced because host `h` sent a request.
    `seIntro se`     — `se` was identified in a reply from the service `se`.
    `learned src`    — `se` was learned from another adapter, via `src`
                        (the `learned` case of §5 / Fig. 11 `update-lower`). -/
inductive Prov where
  | intro : Host → Prov
  | seIntro : ServiceEntry → Prov
  | learned : ServiceEntry → Prov
  deriving DecidableEq, Repr

/-- Fig. 7: log entries. `Pre (se, l)` — the black box wrapped by the
    adapter with label `l` violated the pre-condition for `se` while
    making a request. `Post (se, H)` — a reply failed the post-condition
    for `se`, and the adapters in `H` are to blame (§4.3). -/
inductive LogEntry where
  | pre : ServiceEntry → Label → LogEntry
  | post : ServiceEntry → List Label → LogEntry

/-- §4.3, Fig. 8: adapter state `σ ::= (S, B, C, errors, V)`.
    `spec` is the pair of total pre/post predicates for each contract
    (here: predicates on the message itself); `blame` / `blameReq`
    together are the blame registry `B`; `prov` is the provenance map
    `V`; `errors` is the error log. The confirmation map `C` is omitted:
    it selects which reduction rule applies, not what blame is assigned. -/
structure State where
  host : Host
  label : Label
  blame : ServiceEntry → List Label
  blameReq : RequestEntry → List Label
  prov : ServiceEntry → Option Prov
  errors : List LogEntry
  pre : Msg → Bool
  post : Msg → Bool

/-- §5, p. 36:20: blame consistent with provenance, `P ⊩ blame l for se`.
    The auxiliary inductive is parametrised by the three fields of the
    adapter state the judgment actually reads — provenance, wrapped
    host and adapter label — so transporting a derivation across a
    step that preserves those fields is just rewriting (see
    `blameConsistent_transport` below).
    - `introSelf`: `prov se = a intro`, where `a` is the wrapped host,
      so the adapter's own label `l` is to blame.
    - `introOther`: `prov se = b intro` with `b ≠ a` (partial deployment,
      §5): the precise provenance is unknown, so blame is `†`. This is
      the only case where Whip introduces non-precise blame.
    - `seIntro`: `se'` was introduced by a reply from `se`; blame
      whoever introduced `se`.
    - `learned`: `se` was learned via `src`; blame whoever is to blame
      for `src`. -/
inductive BlameConsistentAux (prov : ServiceEntry → Option Prov)
    (host : Host) (label : Label) : ServiceEntry → Label → Prop where
  | introSelf {se : ServiceEntry} {h : Host} :
      prov se = some (Prov.intro h) → h = host → label = l →
      BlameConsistentAux prov host label se l
  | introOther {se : ServiceEntry} {h : Host} :
      prov se = some (Prov.intro h) → h ≠ host → l = Label.unknown →
      BlameConsistentAux prov host label se l
  | seIntro {se se' : ServiceEntry} {l : Label} :
      prov se' = some (Prov.seIntro se) → BlameConsistentAux prov host label se l →
      BlameConsistentAux prov host label se' l
  | learned {se src : ServiceEntry} {l : Label} :
      prov se = some (Prov.learned src) → BlameConsistentAux prov host label src l →
      BlameConsistentAux prov host label se l

/-- Blame consistency for an adapter state: the auxiliary judgment
    applied to that state's provenance, host and label. -/
def BlameConsistent (σ : State) (se : ServiceEntry) (l : Label) : Prop :=
  BlameConsistentAux σ.prov σ.host σ.label se l

/-- App. A.3, well-formedness of an adapter state (the blame/provenance
    part). Every label in the blame registry — for a service entry, and
    for a request entry (whose blame must be consistent for its service
    entry) — is blame-consistent with provenance; and a non-empty blame
    entry has provenance recorded (`se ∈ dom(blame) ↔ se ∈ dom(prov)`). -/
def WellFormed (σ : State) : Prop :=
  (∀ se l, l ∈ σ.blame se → BlameConsistent σ se l) ∧
  (∀ re l, l ∈ σ.blameReq re → BlameConsistent σ re.se l) ∧
  (∀ se, (∃ l, l ∈ σ.blame se) → (σ.prov se).isSome = true)

/-- The error-generating part of `lift` (Fig. 10), as a step relation
    on adapter states. A step adds exactly one new log entry and
    otherwise preserves the blame-relevant state — the content of
    App. A, Lemmas A.2–A.4 for `lift`/`lower` (see the header note).
    - `preSend`: Enhanced-Send (§4.4.1): a request failing its
      pre-condition blames the sending adapter, `σ₁.label`.
    - `preRecvUnknown`: Unenhanced-Receive (§4.4.2): a request failing
      its pre-condition on receipt from an unenhanced sender blames `†`.
    - `postSend`: a reply failing its post-condition logs the blame
      recorded for its request entry `re` (Fig. 10, line 8). -/
inductive Step : State → State → Prop where
  | preSend (σ₁ σ₂ : State) (se : ServiceEntry) :
      σ₂.errors = (LogEntry.pre se σ₁.label) :: σ₁.errors →
      σ₂.blame = σ₁.blame → σ₂.blameReq = σ₁.blameReq →
      σ₂.prov = σ₁.prov → σ₂.host = σ₁.host → σ₂.label = σ₁.label →
      Step σ₁ σ₂
  | preRecvUnknown (σ₁ σ₂ : State) (se : ServiceEntry) :
      σ₂.errors = (LogEntry.pre se Label.unknown) :: σ₁.errors →
      σ₂.blame = σ₁.blame → σ₂.blameReq = σ₁.blameReq →
      σ₂.prov = σ₁.prov → σ₂.host = σ₁.host → σ₂.label = σ₁.label →
      Step σ₁ σ₂
  | postSend (σ₁ σ₂ : State) (se : ServiceEntry) (re : RequestEntry) :
      re.se = se →
      σ₂.errors = (LogEntry.post se (σ₁.blameReq re)) :: σ₁.errors →
      σ₂.blame = σ₁.blame → σ₂.blameReq = σ₁.blameReq →
      σ₂.prov = σ₁.prov → σ₂.host = σ₁.host → σ₂.label = σ₁.label →
      Step σ₁ σ₂

/-- Transport of blame consistency across a step that preserves
    provenance, host and label: the judgment only reads those fields. -/
theorem blameConsistent_transport {σ₁ σ₂ : State}
    (hprov : σ₂.prov = σ₁.prov) (hhost : σ₂.host = σ₁.host)
    (hlabel : σ₂.label = σ₁.label)
    {se : ServiceEntry} {l : Label} (h : BlameConsistent σ₁ se l) :
    BlameConsistent σ₂ se l := by
  show BlameConsistentAux σ₂.prov σ₂.host σ₂.label se l
  rw [hprov, hhost, hlabel]
  exact h

/-- The new log entry of a step is the inserted one, given it was not
    already logged. -/
private theorem new_entry_eq {σ₁ σ₂ : State} {le inserted : LogEntry}
    (herr : σ₂.errors = inserted :: σ₁.errors)
    (hnew : le ∉ σ₁.errors) (hmem : le ∈ σ₂.errors) : le = inserted := by
  rw [herr] at hmem
  simp only [List.mem_cons] at hmem
  rcases hmem with h | h
  · exact h
  · exact absurd h hnew

/-- §5, p. 36:21 — Correct Blame (core model).
    If a well-formed adapter takes a step that logs a new entry `le`,
    then (1) a pre-condition violation blames the sending adapter's own
    label, or `†` for an unenhanced sender; and (2) a post-condition
    violation blames only labels that are blame-consistent with
    provenance for that service entry. -/
theorem correctBlame {σ₁ σ₂ : State} {le : LogEntry}
    (hwf : WellFormed σ₁) (hstep : Step σ₁ σ₂)
    (herr : σ₂.errors = le :: σ₁.errors) (hnew : le ∉ σ₁.errors) :
    (∀ se l, le = LogEntry.pre se l → l = σ₁.label ∨ l = Label.unknown) ∧
    (∀ se H, le = LogEntry.post se H → ∀ l ∈ H, BlameConsistent σ₂ se l) := by
  have hle_mem : le ∈ σ₂.errors := by
    rw [herr]; exact List.mem_cons_self _ _
  constructor
  · intro se l hle
    cases hstep with
    | preSend se' herr' _ _ _ _ _ =>
        have hle2 : le = LogEntry.pre se' σ₁.label :=
          new_entry_eq herr' hnew hle_mem
        rw [hle] at hle2
        injection hle2 with _ hl
        exact Or.inl hl
    | preRecvUnknown se' herr' _ _ _ _ _ =>
        have hle2 : le = LogEntry.pre se' Label.unknown :=
          new_entry_eq herr' hnew hle_mem
        rw [hle] at hle2
        injection hle2 with _ hl
        exact Or.inr hl
    | postSend se' re _ herr' _ _ _ _ _ =>
        have hle2 : le = LogEntry.post se' (σ₁.blameReq re) :=
          new_entry_eq herr' hnew hle_mem
        rw [hle] at hle2
        injection hle2
  · intro se H hle l hl
    cases hstep with
    | preSend se' herr' _ _ _ _ _ =>
        have hle2 : le = LogEntry.pre se' σ₁.label :=
          new_entry_eq herr' hnew hle_mem
        rw [hle] at hle2
        injection hle2
    | preRecvUnknown se' herr' _ _ _ _ _ =>
        have hle2 : le = LogEntry.pre se' Label.unknown :=
          new_entry_eq herr' hnew hle_mem
        rw [hle] at hle2
        injection hle2
    | postSend se' re hre herr' _ _ hprov hhost hlabel =>
        have hle2 : le = LogEntry.post se' (σ₁.blameReq re) :=
          new_entry_eq herr' hnew hle_mem
        rw [hle] at hle2
        injection hle2 with hse hH
        -- `H` is exactly the blame recorded for `re`, whose service
        -- entry is `se'`; well-formedness of `σ₁` gives consistency
        -- for `re.se`, and `hre` / `hse` identify that with `se`.
        have hl' : l ∈ σ₁.blameReq re := by
          rw [← hH]; exact hl
        have hcons : BlameConsistent σ₁ re.se l := hwf.2.1 re l hl'
        rw [hre, ← hse] at hcons
        exact blameConsistent_transport hprov hhost hlabel hcons

/-- Sanity check: the Evernote-style example from §2/§5.
    A service entry introduced by the wrapped host itself is blamed
    on the adapter's own label. -/
example (σ : State) (se : ServiceEntry)
    (hprov : σ.prov se = some (Prov.intro σ.host)) :
    BlameConsistent σ se σ.label :=
  BlameConsistentAux.introSelf hprov rfl rfl

/- ============================================================================
   Part II — Executable lift / lower and preservation (App. A, Lemmas A.2–A.4)
   ============================================================================
   Header note for Part II (see also the file header, updated below):
   * `lift` / `lower` below are executable versions of Figs. 10–11. The
     confirmation map C of Fig. 8 is still omitted from `State`, so the
     confirmation lines of Fig. 11 (lines 7, 11, 16–19, 22) have no
     counterpart here; everything else follows the figures.
   * `Set` is not available in core Lean 4.10, so blame sets are `List`s
     (as in Part I) and "insert only if fresh" is `σ.prov x = none`.
   * The paper's A.4(2) is an iff about presence in the maps. In our
     List model an inserted entry can carry an empty blame list (e.g.
     `blameReq re = []` in the reply case), so we prove only the
     direction WellFormed needs: non-empty blame implies prov isSome
     (see `lift_preserves_wellFormed` / `lower_preserves_wellFormed`,
     third component), and do not claim the iff.
   * For `lower`, well-formedness of the incoming enhanced message is
     taken as a hypothesis `MsgWellFormed (lower σ em k) em` (see its
     definition below). That is the local form of the argument in A.3's
     proof ("since the message is well-formed, there will be blame
     consistent with provenance for the reply and service identified").
     In the paper that argument is at process level P — the sender
     adapter's derivation lives in P, not in the receiver's local state
     — which our single-adapter model cannot capture. That process-level
     upgrade is the remaining gap, not a hidden assumption. `lift`
     carries no such hypothesis: it is proved from first principles
     plus the label condition of A.2.
-/

/-- Point update of a total function, `Function.update` in core Lean.
    Used for the blame/provenance registries. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else f x

theorem upd_apply_eq {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) :
    upd f a b a = b := by simp [upd]

theorem upd_apply_ne {α β : Type} [DecidableEq α] (f : α → β) {a x : α} (b : β)
    (h : x ≠ a) : upd f a b x = f x := by simp [upd, h]

/-- Fig. 10, `entries(m, k)`: the service entry, the request entry and
    the identified service entry for a message. For a request the
    service entry is at the destination, for a reply at the sender;
    the request entry's sender is the request's sender, resp. the
    reply's destination. -/
def entries (m : Msg) (k : ContractName) :
    ServiceEntry × RequestEntry × Option ServiceEntry :=
  match m.kind with
  | MsgKind.req =>
      (⟨m.dest, k, m.index⟩, ⟨m.reqId, m.sender, ⟨m.dest, k, m.index⟩⟩, m.identified)
  | MsgKind.reply =>
      (⟨m.sender, k, m.index⟩, ⟨m.reqId, m.dest, ⟨m.sender, k, m.index⟩⟩, m.identified)

theorem entries_fst (m : Msg) (k : ContractName) :
    (entries m k).1 = match m.kind with
      | MsgKind.req => ⟨m.dest, k, m.index⟩
      | MsgKind.reply => ⟨m.sender, k, m.index⟩ := by
  cases h : m.kind <;> simp [entries, h]

theorem entries_re_se (m : Msg) (k : ContractName) :
    (entries m k).2.1.se = (entries m k).1 := by
  cases h : m.kind <;> simp [entries, h]

theorem entries_seid (m : Msg) (k : ContractName) :
    (entries m k).2.2 = m.identified := by
  cases h : m.kind <;> simp [entries, h]

/-- §4.4, Fig. 7: an enhanced message `m̂`, the message a sending
    adapter attaches blame/confirmation information to. `idConf` is
    carried but not stored: the confirmation map C is omitted from
    `State` (see the Part II header note). -/
structure EnhancedMsg where
  raw : Msg
  seBlame : List Label
  idBlame : List Label
  idConf : Bool
  deriving DecidableEq, Repr

/-- Message well-formedness for `lower` (App. A.3): the blame labels
    carried by an enhanced message are blame-consistent, in the
    *result* state, with provenance — for the service entry (via
    `seBlame`) and for the identified service entry (via `idBlame`).
    See the Part II header note for why this is a hypothesis here. -/
def MsgWellFormed (σ' : State) (em : EnhancedMsg) (k : ContractName) : Prop :=
  (∀ l ∈ em.seBlame, BlameConsistent σ' (entries em.raw k).1 l) ∧
  (∀ l ∈ em.idBlame, ∀ seid, em.raw.identified = some seid →
    BlameConsistent σ' seid l)

/-- A derivation of blame consistency only ever mentions provenance
    entries that are `some`. -/
theorem blameConsistentAux_prov_some {prov : ServiceEntry → Option Prov}
    {host : Host} {label : Label} {x : ServiceEntry} {l : Label}
    (h : BlameConsistentAux prov host label x l) : (prov x).isSome = true := by
  cases h with
  | introSelf hp _ _ => rw [hp]; rfl
  | introOther hp _ _ => rw [hp]; rfl
  | seIntro hp _ => rw [hp]; rfl
  | learned hp _ => rw [hp]; rfl

/-- Pointwise transport for `BlameConsistentAux`: if `prov'` agrees
    with `prov` on every entry whose provenance is `some`, a derivation
    in `prov` transports to `prov'`. Proved by induction on the
    derivation, with `prov'` and the agreement hypothesis reverted
    before induction so the induction hypotheses are generalised. -/
theorem blameConsistentAux_transport_pointwise
    {prov : ServiceEntry → Option Prov} {host : Host} {label : Label}
    {x : ServiceEntry} {l : Label}
    (h : BlameConsistentAux prov host label x l)
    (prov' : ServiceEntry → Option Prov)
    (hagree : ∀ y, (prov y).isSome = true → prov' y = prov y) :
    BlameConsistentAux prov' host label x l := by
  revert prov' hagree
  induction h with
  | introSelf hp hhost hlab =>
      rename_i x h
      intro prov' hagree
      apply BlameConsistentAux.introSelf
      · have hs : (prov x).isSome = true := by rw [hp]; rfl
        have he : prov' x = prov x := hagree x hs
        rw [he, hp]
      · exact hhost
      · exact hlab
  | introOther hp hne hunk =>
      rename_i x h
      intro prov' hagree
      apply BlameConsistentAux.introOther
      · have hs : (prov x).isSome = true := by rw [hp]; rfl
        have he : prov' x = prov x := hagree x hs
        rw [he, hp]
      · exact hne
      · exact hunk
  | seIntro hp _ih =>
      rename_i x y l ihg
      intro prov' hagree
      apply BlameConsistentAux.seIntro
      · have hs : (prov y).isSome = true := by rw [hp]; rfl
        have he : prov' y = prov y := hagree y hs
        rw [he, hp]
      · exact ihg prov' hagree
  | learned hp _ih =>
      rename_i x s l ihg
      intro prov' hagree
      apply BlameConsistentAux.learned
      · have hs : (prov x).isSome = true := by rw [hp]; rfl
        have he : prov' x = prov x := hagree x hs
        rw [he, hp]
      · exact ihg prov' hagree

/-- State-level form of pointwise transport. -/
theorem blameConsistent_transport_pointwise {σ σ' : State}
    {x : ServiceEntry} {l : Label}
    (hagree : ∀ y, (σ.prov y).isSome = true → σ'.prov y = σ.prov y)
    (hhost : σ'.host = σ.host) (hlabel : σ'.label = σ.label)
    (h : BlameConsistent σ x l) : BlameConsistent σ' x l := by
  show BlameConsistentAux σ'.prov σ'.host σ'.label x l
  rw [hhost, hlabel]
  exact blameConsistentAux_transport_pointwise h σ'.prov hagree

/-- Conditional insert into the blame registry (Fig. 11, `←−`):
    insert `x ↦ bl` in blame and `x ↦ pv` in provenance, but only
    when `x` is fresh, i.e. `σ.prov x = none`. An existing provenance
    derivation can therefore never be overwritten: a
    `BlameConsistent` derivation for an entry requires its provenance
    to be `some` (`blameConsistentAux_prov_some`), so a fresh entry
    occurs in no existing derivation. -/
def insertSE (σ : State) (x : ServiceEntry) (bl : List Label) (pv : Prov) : State :=
  if σ.prov x = none then
    { σ with blame := upd σ.blame x bl, prov := upd σ.prov x (some pv) }
  else σ

theorem insertSE_host (σ : State) (x : ServiceEntry) (bl : List Label) (pv : Prov) :
    (insertSE σ x bl pv).host = σ.host := by
  by_cases h : σ.prov x = none <;> simp [insertSE, h]

theorem insertSE_label (σ : State) (x : ServiceEntry) (bl : List Label) (pv : Prov) :
    (insertSE σ x bl pv).label = σ.label := by
  by_cases h : σ.prov x = none <;> simp [insertSE, h]

theorem insertSE_pre (σ : State) (x : ServiceEntry) (bl : List Label) (pv : Prov) :
    (insertSE σ x bl pv).pre = σ.pre := by
  by_cases h : σ.prov x = none <;> simp [insertSE, h]

theorem insertSE_post (σ : State) (x : ServiceEntry) (bl : List Label) (pv : Prov) :
    (insertSE σ x bl pv).post = σ.post := by
  by_cases h : σ.prov x = none <;> simp [insertSE, h]

theorem insertSE_errors (σ : State) (x : ServiceEntry) (bl : List Label) (pv : Prov) :
    (insertSE σ x bl pv).errors = σ.errors := by
  by_cases h : σ.prov x = none <;> simp [insertSE, h]

theorem insertSE_blameReq (σ : State) (x : ServiceEntry) (bl : List Label) (pv : Prov) :
    (insertSE σ x bl pv).blameReq = σ.blameReq := by
  by_cases h : σ.prov x = none <;> simp [insertSE, h]

theorem insertSE_blame (σ : State) (x : ServiceEntry) (bl : List Label) (pv : Prov)
    (y : ServiceEntry) :
    (insertSE σ x bl pv).blame y =
      if y = x ∧ σ.prov x = none then bl else σ.blame y := by
  by_cases h : σ.prov x = none <;> by_cases hy : y = x <;>
    simp [insertSE, h, hy, upd_apply_eq, upd_apply_ne]

theorem insertSE_prov (σ : State) (x : ServiceEntry) (bl : List Label) (pv : Prov)
    (y : ServiceEntry) :
    (insertSE σ x bl pv).prov y =
      if y = x ∧ σ.prov x = none then some pv else σ.prov y := by
  by_cases h : σ.prov x = none <;> by_cases hy : y = x <;>
    simp [insertSE, h, hy, upd_apply_eq, upd_apply_ne]

theorem insertSE_prov_some (σ : State) (x : ServiceEntry) (bl : List Label) (pv : Prov)
    (h : σ.prov x = none) : (insertSE σ x bl pv).prov x = some pv := by
  rw [insertSE_prov]; simp [h]

/-- An insert agrees with the old provenance on every entry whose
    provenance was already `some`. -/
theorem insertSE_prov_agree_some (σ : State) (x : ServiceEntry) (bl : List Label)
    (pv : Prov) (y : ServiceEntry) (hy : (σ.prov y).isSome = true) :
    (insertSE σ x bl pv).prov y = σ.prov y := by
  rw [insertSE_prov]
  by_cases h : y = x ∧ σ.prov x = none
  · obtain ⟨hyx, hnone⟩ := h
    rw [← hyx] at hnone
    simp [hnone] at hy
  · simp [h]

/-- Well-formedness is preserved by a conditional insert, provided the
    blame list being inserted (when the insert actually fires) is
    itself blame-consistent in the new state. -/
theorem wellFormed_insertSE {σ : State} {x : ServiceEntry} {bl : List Label}
    {pv : Prov} (hwf : WellFormed σ)
    (hbl : σ.prov x = none → ∀ l ∈ bl,
      BlameConsistent (insertSE σ x bl pv) x l) :
    WellFormed (insertSE σ x bl pv) := by
  obtain ⟨hwf1, hwf2, hwf3⟩ := hwf
  have hagree : ∀ y, (σ.prov y).isSome = true →
      (insertSE σ x bl pv).prov y = σ.prov y :=
    fun y hy => insertSE_prov_agree_some σ x bl pv y hy
  have hhost : (insertSE σ x bl pv).host = σ.host := insertSE_host σ x bl pv
  have hlabel : (insertSE σ x bl pv).label = σ.label := insertSE_label σ x bl pv
  refine ⟨?_, ?_, ?_⟩
  · intro y l hl
    rw [insertSE_blame] at hl
    by_cases hfresh : y = x ∧ σ.prov x = none
    · have hl' : l ∈ bl := by
        have : (if y = x ∧ σ.prov x = none then bl else σ.blame y) = bl := by
          simp [hfresh]
        rw [this] at hl; exact hl
      rw [hfresh.1]
      exact hbl hfresh.2 l hl'
    · have hl' : l ∈ σ.blame y := by
        have : (if y = x ∧ σ.prov x = none then bl else σ.blame y) = σ.blame y := by
          simp [hfresh]
        rw [this] at hl; exact hl
      exact blameConsistent_transport_pointwise hagree hhost hlabel (hwf1 y l hl')
  · intro re l hl
    rw [insertSE_blameReq] at hl
    exact blameConsistent_transport_pointwise hagree hhost hlabel (hwf2 re l hl)
  · intro y hy
    obtain ⟨l, hl⟩ := hy
    rw [insertSE_blame] at hl
    by_cases hfresh : y = x ∧ σ.prov x = none
    · have hprov : (insertSE σ x bl pv).prov y = some pv := by
        rw [insertSE_prov]; simp [hfresh]
      rw [hprov]; rfl
    · have hl' : l ∈ σ.blame y := by
        have : (if y = x ∧ σ.prov x = none then bl else σ.blame y) = σ.blame y := by
          simp [hfresh]
        rw [this] at hl; exact hl
      have hprov : (insertSE σ x bl pv).prov y = σ.prov y := by
        rw [insertSE_prov]; simp [hfresh]
      rw [hprov]; exact hwf3 y ⟨l, hl'⟩

/-- The label condition of App. A.2: the label `l` passed to `lift`
    is the adapter's own label when the sender is the wrapped host,
    and `†` otherwise ("if from(m) ≠ a then l = †"). -/
def LabelCond (σ : State) (m : Msg) (l : Label) : Prop :=
  (m.sender = σ.host → l = σ.label) ∧ (m.sender ≠ σ.host → l = Label.unknown)

/-- Blame consistency for a freshly inserted entry in the request
    case of `update-lift` (Fig. 11, lines 3–6): the inserted blame is
    the singleton `[l]` and the provenance is `intro m.sender`, so
    consistency is `introSelf` when the sender is the wrapped host
    and `introOther` (blame `†`) otherwise. -/
theorem blameConsistent_of_fresh_intro {σ : State} {x : ServiceEntry}
    {l : Label} {m : Msg} (hlabel : LabelCond σ m l)
    (hfresh : σ.prov x = none) :
    ∀ l' ∈ [l], BlameConsistent (insertSE σ x [l] (Prov.intro m.sender)) x l' := by
  intro l' hl'
  have hl'l : l' = l := List.mem_singleton.mp hl'
  by_cases hsend : m.sender = σ.host
  · apply BlameConsistentAux.introSelf
    · exact insertSE_prov_some σ x [l] (Prov.intro m.sender) hfresh
    · rw [insertSE_host]; exact hsend
    · rw [insertSE_label, hl'l]; exact (hlabel.1 hsend).symm
  · apply BlameConsistentAux.introOther
    · exact insertSE_prov_some σ x [l] (Prov.intro m.sender) hfresh
    · rw [insertSE_host]; exact hsend
    · rw [hl'l]; exact hlabel.2 hsend

/-- Fig. 11, `update-lift`: request case inserts the invoked service
    entry and (if present) the identified entry with blame `[l]` and
    provenance `intro m.sender`; reply case inserts the identified
    entry (if present) with blame `blameReq re` and provenance
    `seIntro se`. Confirmation lines of Fig. 11 are omitted (no
    confirmation map in `State`). -/
def updateLift (σ : State) (k : ContractName) (m : Msg) (l : Label) : State :=
  match m.kind, m.identified with
  | MsgKind.req, some s =>
      insertSE (insertSE σ (entries m k).1 [l] (Prov.intro m.sender)) s [l]
        (Prov.intro m.sender)
  | MsgKind.req, none =>
      insertSE σ (entries m k).1 [l] (Prov.intro m.sender)
  | MsgKind.reply, some s =>
      insertSE σ s (σ.blameReq (entries m k).2.1) (Prov.seIntro (entries m k).1)
  | MsgKind.reply, none => σ

/-- Fig. 10, `lift`: update the state, then check the contract —
    a failing pre-condition on a request logs `Pre se l`, a failing
    post-condition on a reply logs `Post se (blameReq re)`, with the
    blame taken from the updated state (Fig. 10, line 8). -/
def lift (σ : State) (k : ContractName) (m : Msg) (l : Label) : State :=
  match m.kind with
  | MsgKind.req =>
      let σ1 := updateLift σ k m l
      if σ.pre m = true then σ1
      else { σ1 with errors := LogEntry.pre (entries m k).1 l :: σ1.errors }
  | MsgKind.reply =>
      let σ1 := updateLift σ k m l
      if σ.post m = true then σ1
      else { σ1 with errors :=
        LogEntry.post (entries m k).1 (σ1.blameReq (entries m k).2.1) :: σ1.errors }

theorem updateLift_host (σ : State) (k : ContractName) (m : Msg) (l : Label) :
    (updateLift σ k m l).host = σ.host := by
  cases hkind : m.kind <;> cases hid : m.identified <;>
    simp [updateLift, hkind, hid, insertSE_host]

theorem updateLift_label (σ : State) (k : ContractName) (m : Msg) (l : Label) :
    (updateLift σ k m l).label = σ.label := by
  cases hkind : m.kind <;> cases hid : m.identified <;>
    simp [updateLift, hkind, hid, insertSE_label]

theorem updateLift_pre (σ : State) (k : ContractName) (m : Msg) (l : Label) :
    (updateLift σ k m l).pre = σ.pre := by
  cases hkind : m.kind <;> cases hid : m.identified <;>
    simp [updateLift, hkind, hid, insertSE_pre]

theorem updateLift_post (σ : State) (k : ContractName) (m : Msg) (l : Label) :
    (updateLift σ k m l).post = σ.post := by
  cases hkind : m.kind <;> cases hid : m.identified <;>
    simp [updateLift, hkind, hid, insertSE_post]

theorem updateLift_errors (σ : State) (k : ContractName) (m : Msg) (l : Label) :
    (updateLift σ k m l).errors = σ.errors := by
  cases hkind : m.kind <;> cases hid : m.identified <;>
    simp [updateLift, hkind, hid, insertSE_errors]

theorem updateLift_blameReq (σ : State) (k : ContractName) (m : Msg) (l : Label) :
    (updateLift σ k m l).blameReq = σ.blameReq := by
  cases hkind : m.kind <;> cases hid : m.identified <;>
    simp [updateLift, hkind, hid, insertSE_blameReq]

/-- `updateLift` agrees with the old provenance on `some` entries.
    Goal order from `cases` is (req, none), (req, some),
    (reply, none), (reply, some). -/
theorem updateLift_prov_agree_some (σ : State) (k : ContractName) (m : Msg)
    (l : Label) (y : ServiceEntry) (hy : (σ.prov y).isSome = true) :
    (updateLift σ k m l).prov y = σ.prov y := by
  cases hkind : m.kind <;> cases hid : m.identified
  · -- req, none
    have h1 := insertSE_prov_agree_some σ (entries m k).1 [l] (Prov.intro m.sender) y hy
    simp only [updateLift, hkind, hid]
    exact h1
  · -- req, some s
    rename_i s
    have h1 : (insertSE σ (entries m k).1 [l] (Prov.intro m.sender)).prov y =
        σ.prov y :=
      insertSE_prov_agree_some σ _ _ _ y hy
    have hy1 : ((insertSE σ (entries m k).1 [l] (Prov.intro m.sender)).prov y).isSome
        = true := by rw [h1]; exact hy
    have h2 : (insertSE (insertSE σ (entries m k).1 [l] (Prov.intro m.sender)) s [l]
        (Prov.intro m.sender)).prov y =
        (insertSE σ (entries m k).1 [l] (Prov.intro m.sender)).prov y :=
      insertSE_prov_agree_some _ _ _ _ y hy1
    simp only [updateLift, hkind, hid]
    rw [h2, h1]
  · -- reply, none
    simp [updateLift, hkind, hid]
  · -- reply, some s
    rename_i s
    have h1 : (insertSE σ s (σ.blameReq (entries m k).2.1)
        (Prov.seIntro (entries m k).1)).prov y = σ.prov y :=
      insertSE_prov_agree_some σ _ _ _ y hy
    simp only [updateLift, hkind, hid]
    exact h1

/-- App. A, Lemma A.2 (for `updateLift`): the update step preserves
    well-formedness, under the label condition of A.2. -/
theorem updateLift_preserves_wellFormed (σ : State) (k : ContractName) (m : Msg)
    (l : Label) (hwf : WellFormed σ) (hlabel : LabelCond σ m l) :
    WellFormed (updateLift σ k m l) := by
  cases hkind : m.kind <;> cases hid : m.identified
  · -- req, none
    have hu : updateLift σ k m l =
        insertSE σ (entries m k).1 [l] (Prov.intro m.sender) := by
      simp [updateLift, hkind, hid]
    rw [hu]
    exact wellFormed_insertSE hwf
      (fun hfresh => blameConsistent_of_fresh_intro hlabel hfresh)
  · -- req, some s
    rename_i s
    have hu : updateLift σ k m l =
        insertSE (insertSE σ (entries m k).1 [l] (Prov.intro m.sender)) s [l]
          (Prov.intro m.sender) := by
      simp [updateLift, hkind, hid]
    rw [hu]
    have hwf1 : WellFormed (insertSE σ (entries m k).1 [l] (Prov.intro m.sender)) :=
      wellFormed_insertSE hwf (fun hfresh => blameConsistent_of_fresh_intro hlabel hfresh)
    apply wellFormed_insertSE hwf1
    intro hfresh l' hl'
    have hhost1 : (insertSE σ (entries m k).1 [l] (Prov.intro m.sender)).host = σ.host :=
      insertSE_host _ _ _ _
    have hlab1 : (insertSE σ (entries m k).1 [l] (Prov.intro m.sender)).label = σ.label :=
      insertSE_label _ _ _ _
    have hlabel1 : LabelCond (insertSE σ (entries m k).1 [l] (Prov.intro m.sender)) m l :=
      ⟨fun h => by rw [hhost1] at h; rw [hlab1]; exact hlabel.1 h,
       fun h => by rw [hhost1] at h; exact hlabel.2 h⟩
    exact blameConsistent_of_fresh_intro hlabel1 hfresh l' hl'
  · -- reply, none
    have hu : updateLift σ k m l = σ := by simp [updateLift, hkind, hid]
    rw [hu]; exact hwf
  · -- reply, some s
    rename_i s
    have hu : updateLift σ k m l =
        insertSE σ s (σ.blameReq (entries m k).2.1) (Prov.seIntro (entries m k).1) := by
      simp [updateLift, hkind, hid]
    rw [hu]
    apply wellFormed_insertSE hwf
    intro hfresh l' hl'
    have hcons_old : BlameConsistent σ (entries m k).1 l' := by
      have h := hwf.2.1 (entries m k).2.1 l' hl'
      rwa [entries_re_se] at h
    have hcons_new : BlameConsistent
        (insertSE σ s (σ.blameReq (entries m k).2.1) (Prov.seIntro (entries m k).1))
        (entries m k).1 l' :=
      blameConsistent_transport_pointwise
        (insertSE_prov_agree_some σ s _ _)
        (insertSE_host σ s _ _) (insertSE_label σ s _ _) hcons_old
    exact BlameConsistentAux.seIntro
      (insertSE_prov_some σ s _ _ hfresh) hcons_new

/-- Well-formedness depends only on blame, blameReq, provenance,
    host and label, so it transfers across any state change preserving
    those fields (in particular, changing only `errors`). -/
theorem wellFormed_of_fields_eq {σ σ' : State}
    (hblame : σ'.blame = σ.blame) (hblameReq : σ'.blameReq = σ.blameReq)
    (hprov : σ'.prov = σ.prov) (hhost : σ'.host = σ.host)
    (hlabel : σ'.label = σ.label) (hwf : WellFormed σ) : WellFormed σ' := by
  obtain ⟨w1, w2, w3⟩ := hwf
  have hagree : ∀ y, (σ.prov y).isSome = true → σ'.prov y = σ.prov y :=
    fun y _ => by rw [hprov]
  refine ⟨?_, ?_, ?_⟩
  · intro y l hl
    rw [hblame] at hl
    exact blameConsistent_transport_pointwise hagree hhost hlabel (w1 y l hl)
  · intro re l hl
    rw [hblameReq] at hl
    exact blameConsistent_transport_pointwise hagree hhost hlabel (w2 re l hl)
  · intro y hy
    obtain ⟨l, hl⟩ := hy
    rw [hblame] at hl
    rw [hprov]
    exact w3 y ⟨l, hl⟩

theorem lift_blame (σ : State) (k : ContractName) (m : Msg) (l : Label) :
    (lift σ k m l).blame = (updateLift σ k m l).blame := by
  cases hkind : m.kind
  · by_cases hpre : σ.pre m = true <;> simp [lift, hkind, hpre]
  · by_cases hpost : σ.post m = true <;> simp [lift, hkind, hpost]

theorem lift_prov (σ : State) (k : ContractName) (m : Msg) (l : Label) :
    (lift σ k m l).prov = (updateLift σ k m l).prov := by
  cases hkind : m.kind
  · by_cases hpre : σ.pre m = true <;> simp [lift, hkind, hpre]
  · by_cases hpost : σ.post m = true <;> simp [lift, hkind, hpost]

/-- App. A, Lemma A.4(1) for `lift`: the specification (pre/post
    predicates), host, label and blameReq do not change. -/
theorem lift_pre (σ : State) (k : ContractName) (m : Msg) (l : Label) :
    (lift σ k m l).pre = σ.pre := by
  cases hkind : m.kind
  · by_cases hpre : σ.pre m = true <;> simp [lift, hkind, hpre, updateLift_pre]
  · by_cases hpost : σ.post m = true <;> simp [lift, hkind, hpost, updateLift_pre]

theorem lift_post (σ : State) (k : ContractName) (m : Msg) (l : Label) :
    (lift σ k m l).post = σ.post := by
  cases hkind : m.kind
  · by_cases hpre : σ.pre m = true <;> simp [lift, hkind, hpre, updateLift_post]
  · by_cases hpost : σ.post m = true <;> simp [lift, hkind, hpost, updateLift_post]

theorem lift_host (σ : State) (k : ContractName) (m : Msg) (l : Label) :
    (lift σ k m l).host = σ.host := by
  cases hkind : m.kind
  · by_cases hpre : σ.pre m = true <;> simp [lift, hkind, hpre, updateLift_host]
  · by_cases hpost : σ.post m = true <;> simp [lift, hkind, hpost, updateLift_host]

theorem lift_label (σ : State) (k : ContractName) (m : Msg) (l : Label) :
    (lift σ k m l).label = σ.label := by
  cases hkind : m.kind
  · by_cases hpre : σ.pre m = true <;> simp [lift, hkind, hpre, updateLift_label]
  · by_cases hpost : σ.post m = true <;> simp [lift, hkind, hpost, updateLift_label]

theorem lift_blameReq (σ : State) (k : ContractName) (m : Msg) (l : Label) :
    (lift σ k m l).blameReq = σ.blameReq := by
  cases hkind : m.kind
  · by_cases hpre : σ.pre m = true <;> simp [lift, hkind, hpre, updateLift_blameReq]
  · by_cases hpost : σ.post m = true <;> simp [lift, hkind, hpost, updateLift_blameReq]

/-- App. A, Lemma A.2 — `lift` preserves well-formedness. The error
    addition in `lift` changes only `errors`, which well-formedness
    does not mention. -/
theorem lift_preserves_wellFormed (σ : State) (k : ContractName) (m : Msg)
    (l : Label) (hwf : WellFormed σ) (hlabel : LabelCond σ m l) :
    WellFormed (lift σ k m l) := by
  have hwf1 := updateLift_preserves_wellFormed σ k m l hwf hlabel
  exact wellFormed_of_fields_eq (lift_blame σ k m l)
    (by rw [lift_blameReq σ k m l, updateLift_blameReq σ k m l])
    (lift_prov σ k m l)
    (by rw [lift_host σ k m l, updateLift_host σ k m l])
    (by rw [lift_label σ k m l, updateLift_label σ k m l]) hwf1


/-- Fig. 11, `update-lower`: for the identified entry (if present),
    merge the sender's `idBlame` into its blame and, when fresh,
    record provenance `learned se`; for a request message, set the
    request entry's blame to the message's `seBlame`. Confirmation
    lines of Fig. 11 are omitted (no confirmation map in `State`). -/
def updateLower (σ : State) (em : EnhancedMsg) (k : ContractName) : State :=
  match em.raw.identified with
  | some s =>
      let σ1 : State := { σ with blame := upd σ.blame s (σ.blame s ++ em.idBlame), prov := if σ.prov s = none then upd σ.prov s (some (Prov.learned (entries em.raw k).1)) else σ.prov }
      if em.raw.kind = MsgKind.req then
        { σ1 with blameReq := upd σ1.blameReq (entries em.raw k).2.1 em.seBlame }
      else σ1
  | none =>
      if em.raw.kind = MsgKind.req then
        { σ with blameReq := upd σ.blameReq (entries em.raw k).2.1 em.seBlame }
      else σ

/-- Fig. 10, `lower`: update the state and return the raw message.
    In our State-only model `lower` is exactly `updateLower`. -/
def lower (σ : State) (em : EnhancedMsg) (k : ContractName) : State :=
  updateLower σ em k

theorem lower_host (σ : State) (em : EnhancedMsg) (k : ContractName) :
    (lower σ em k).host = σ.host := by
  cases hid : em.raw.identified <;> by_cases hkind : em.raw.kind = MsgKind.req <;>
    simp [lower, updateLower, hid, hkind]

theorem lower_label (σ : State) (em : EnhancedMsg) (k : ContractName) :
    (lower σ em k).label = σ.label := by
  cases hid : em.raw.identified <;> by_cases hkind : em.raw.kind = MsgKind.req <;>
    simp [lower, updateLower, hid, hkind]

theorem lower_pre (σ : State) (em : EnhancedMsg) (k : ContractName) :
    (lower σ em k).pre = σ.pre := by
  cases hid : em.raw.identified <;> by_cases hkind : em.raw.kind = MsgKind.req <;>
    simp [lower, updateLower, hid, hkind]

theorem lower_post (σ : State) (em : EnhancedMsg) (k : ContractName) :
    (lower σ em k).post = σ.post := by
  cases hid : em.raw.identified <;> by_cases hkind : em.raw.kind = MsgKind.req <;>
    simp [lower, updateLower, hid, hkind]

theorem lower_errors (σ : State) (em : EnhancedMsg) (k : ContractName) :
    (lower σ em k).errors = σ.errors := by
  cases hid : em.raw.identified <;> by_cases hkind : em.raw.kind = MsgKind.req <;>
    simp [lower, updateLower, hid, hkind]

theorem lower_blame_apply (σ : State) (em : EnhancedMsg) (k : ContractName)
    (y : ServiceEntry) :
    (lower σ em k).blame y =
      if em.raw.identified = some y then σ.blame y ++ em.idBlame else σ.blame y := by
  cases hid : em.raw.identified
  · by_cases hkind : em.raw.kind = MsgKind.req <;>
      simp [lower, updateLower, hid, hkind]
  · rename_i s
    by_cases hkind : em.raw.kind = MsgKind.req <;> by_cases hy : y = s
    · subst hy
      simp [lower, updateLower, hid, hkind, upd_apply_eq]
    · have hy2 : em.raw.identified ≠ some y := by
        rw [hid]; intro h; injection h with h'; exact hy h'.symm
      have hys : s ≠ y := fun h => hy h.symm
      simp [lower, updateLower, hid, hkind, hy2, hys, upd_apply_ne _ _ hy]
    · subst hy
      simp [lower, updateLower, hid, hkind, upd_apply_eq]
    · have hy2 : em.raw.identified ≠ some y := by
        rw [hid]; intro h; injection h with h'; exact hy h'.symm
      have hys : s ≠ y := fun h => hy h.symm
      simp [lower, updateLower, hid, hkind, hy2, hys, upd_apply_ne _ _ hy]

theorem lower_blameReq_apply (σ : State) (em : EnhancedMsg) (k : ContractName)
    (re : RequestEntry) :
    (lower σ em k).blameReq re =
      if em.raw.kind = MsgKind.req ∧ re = (entries em.raw k).2.1 then em.seBlame
      else σ.blameReq re := by
  cases hid : em.raw.identified <;> by_cases hkind : em.raw.kind = MsgKind.req <;>
    by_cases hre : re = (entries em.raw k).2.1
  · simp [lower, updateLower, hid, hkind, hre, upd_apply_eq]
  · simp [lower, updateLower, hid, hkind, hre, upd_apply_ne _ _ hre]
  · simp [lower, updateLower, hid, hkind, hre]
  · simp [lower, updateLower, hid, hkind, hre]
  · simp [lower, updateLower, hid, hkind, hre, upd_apply_eq]
  · simp [lower, updateLower, hid, hkind, hre, upd_apply_ne _ _ hre]
  · simp [lower, updateLower, hid, hkind, hre]
  · simp [lower, updateLower, hid, hkind, hre]

theorem lower_prov_apply (σ : State) (em : EnhancedMsg) (k : ContractName)
    (y : ServiceEntry) :
    (lower σ em k).prov y =
      if em.raw.identified = some y ∧ σ.prov y = none then
        some (Prov.learned (entries em.raw k).1) else σ.prov y := by
  cases hid : em.raw.identified
  · by_cases hkind : em.raw.kind = MsgKind.req <;>
      simp [lower, updateLower, hid, hkind]
  · rename_i s
    by_cases hkind : em.raw.kind = MsgKind.req <;> by_cases hy : y = s <;>
      by_cases hnone : σ.prov s = none
    · subst hy
      simp [lower, updateLower, hid, hkind, hnone, upd_apply_eq]
    · subst hy
      simp [lower, updateLower, hid, hkind, hnone, upd_apply_eq]
    · have hys : s ≠ y := fun h => hy h.symm
      simp [lower, updateLower, hid, hkind, hys, hnone, upd_apply_ne _ _ hy]
    · have hys : s ≠ y := fun h => hy h.symm
      simp [lower, updateLower, hid, hkind, hys, hnone, upd_apply_ne _ _ hy]
    · subst hy
      simp [lower, updateLower, hid, hkind, hnone, upd_apply_eq]
    · subst hy
      simp [lower, updateLower, hid, hkind, hnone, upd_apply_eq]
    · have hys : s ≠ y := fun h => hy h.symm
      simp [lower, updateLower, hid, hkind, hys, hnone, upd_apply_ne _ _ hy]
    · have hys : s ≠ y := fun h => hy h.symm
      simp [lower, updateLower, hid, hkind, hys, hnone, upd_apply_ne _ _ hy]

/-- `lower` agrees with the old provenance on `some` entries. -/
theorem lower_prov_agree_some (σ : State) (em : EnhancedMsg) (k : ContractName)
    (y : ServiceEntry) (hy : (σ.prov y).isSome = true) :
    (lower σ em k).prov y = σ.prov y := by
  rw [lower_prov_apply]
  by_cases h : em.raw.identified = some y ∧ σ.prov y = none
  · obtain ⟨-, hnone⟩ := h
    simp [hnone] at hy
  · simp [h]

/-- App. A, Lemma A.3 — `lower` preserves well-formedness, under
    message well-formedness of the incoming enhanced message (see the
    Part II header note: in the paper this argument is at process
    level P, which our single-adapter model cannot capture). -/
theorem lower_preserves_wellFormed (σ : State) (em : EnhancedMsg)
    (k : ContractName) (hwf : WellFormed σ)
    (hmsg : MsgWellFormed (lower σ em k) em k) :
    WellFormed (lower σ em k) := by
  obtain ⟨w1, w2, w3⟩ := hwf
  have hagree : ∀ y, (σ.prov y).isSome = true →
      (lower σ em k).prov y = σ.prov y :=
    fun y hy => lower_prov_agree_some σ em k y hy
  have hhost : (lower σ em k).host = σ.host := lower_host σ em k
  have hlabel : (lower σ em k).label = σ.label := lower_label σ em k
  refine ⟨?_, ?_, ?_⟩
  · intro y l hl
    rw [lower_blame_apply] at hl
    by_cases hyid : em.raw.identified = some y
    · have hl' : l ∈ σ.blame y ++ em.idBlame := by
        have : (if em.raw.identified = some y then σ.blame y ++ em.idBlame
            else σ.blame y) = σ.blame y ++ em.idBlame := by simp [hyid]
        rw [this] at hl; exact hl
      rcases List.mem_append.mp hl' with hlold | hlid
      · exact blameConsistent_transport_pointwise hagree hhost hlabel (w1 y l hlold)
      · exact hmsg.2 l hlid y hyid
    · have hl' : l ∈ σ.blame y := by
        have : (if em.raw.identified = some y then σ.blame y ++ em.idBlame
            else σ.blame y) = σ.blame y := by simp [hyid]
        rw [this] at hl; exact hl
      exact blameConsistent_transport_pointwise hagree hhost hlabel (w1 y l hl')
  · intro re l hl
    rw [lower_blameReq_apply] at hl
    by_cases hreq : em.raw.kind = MsgKind.req ∧ re = (entries em.raw k).2.1
    · have hl' : l ∈ em.seBlame := by
        have : (if em.raw.kind = MsgKind.req ∧ re = (entries em.raw k).2.1 then
            em.seBlame else σ.blameReq re) = em.seBlame := by simp [hreq]
        rw [this] at hl; exact hl
      have hre : re.se = (entries em.raw k).1 := by
        rw [← entries_re_se, hreq.2]
      rw [hre]
      exact hmsg.1 l hl'
    · have hl' : l ∈ σ.blameReq re := by
        have : (if em.raw.kind = MsgKind.req ∧ re = (entries em.raw k).2.1 then
            em.seBlame else σ.blameReq re) = σ.blameReq re := by simp [hreq]
        rw [this] at hl; exact hl
      exact blameConsistent_transport_pointwise hagree hhost hlabel (w2 re l hl')
  · intro y hy
    obtain ⟨l, hl⟩ := hy
    rw [lower_blame_apply] at hl
    by_cases hyid : em.raw.identified = some y
    · rw [lower_prov_apply]
      by_cases hnone : σ.prov y = none
      · simp [hyid, hnone]
      · have hsome : (σ.prov y).isSome = true := by
          cases hprov : σ.prov y with
          | none => exact absurd hprov hnone
          | some _ => rfl
        simp [hyid, hnone, hsome]
    · have hl' : l ∈ σ.blame y := by
        have : (if em.raw.identified = some y then σ.blame y ++ em.idBlame
            else σ.blame y) = σ.blame y := by simp [hyid]
        rw [this] at hl; exact hl
      have hprov : (lower σ em k).prov y = σ.prov y := by
        rw [lower_prov_apply]; simp [hyid]
      rw [hprov]
      exact w3 y ⟨l, hl'⟩

/-- App. A, Lemma A.4(1) for `lower`: the specification does not change. -/
theorem lower_spec (σ : State) (em : EnhancedMsg) (k : ContractName) :
    (lower σ em k).pre = σ.pre ∧ (lower σ em k).post = σ.post :=
  ⟨lower_pre σ em k, lower_post σ em k⟩

/-- Errors produced by `lift`, by case. -/
theorem lift_errors_req (σ : State) (k : ContractName) (m : Msg) (l : Label)
    (h : m.kind = MsgKind.req) :
    (lift σ k m l).errors =
      if σ.pre m = true then σ.errors
      else LogEntry.pre (entries m k).1 l :: σ.errors := by
  by_cases hpre : σ.pre m = true <;> simp [lift, h, hpre, updateLift_errors]

theorem lift_errors_reply (σ : State) (k : ContractName) (m : Msg) (l : Label)
    (h : m.kind = MsgKind.reply) :
    (lift σ k m l).errors =
      if σ.post m = true then σ.errors
      else LogEntry.post (entries m k).1
        ((updateLift σ k m l).blameReq (entries m k).2.1) :: σ.errors := by
  by_cases hpost : σ.post m = true <;> simp [lift, h, hpost, updateLift_errors]

/-- Correct blame for a `lift` step (tie-in to `correctBlame`).
    Note: a `lift` step is in general *not* a `Step` in the sense of
    Part I — `updateLift` inserts into blame/provenance, while `Step`
    requires those to be unchanged. So this is proved directly from
    `lift_preserves_wellFormed` (Lemma A.2) instead of by casting the
    lift step as a `Step` and applying `correctBlame`; the conclusions
    are the same as `correctBlame`'s. -/
theorem correctBlame_lift {σ : State} {k : ContractName} {m : Msg} {l : Label}
    {le : LogEntry} (hwf : WellFormed σ) (hlabel : LabelCond σ m l)
    (herr : (lift σ k m l).errors = le :: σ.errors) (hnew : le ∉ σ.errors) :
    (∀ se l', le = LogEntry.pre se l' → l' = σ.label ∨ l' = Label.unknown) ∧
    (∀ se H, le = LogEntry.post se H → ∀ l' ∈ H,
      BlameConsistent (lift σ k m l) se l') := by
  have hwf' := lift_preserves_wellFormed σ k m l hwf hlabel
  have hle_mem : le ∈ (lift σ k m l).errors := by
    rw [herr]; exact List.mem_cons_self _ _
  -- First determine what the new error must be.
  have hle_form : le = LogEntry.pre (entries m k).1 l ∨
      le = LogEntry.post (entries m k).1
        ((updateLift σ k m l).blameReq (entries m k).2.1) := by
    cases hkind : m.kind
    · by_cases hpre : σ.pre m = true
      · exfalso
        rw [lift_errors_req σ k m l hkind, hpre] at hle_mem
        exact hnew hle_mem
      · left
        have herr2 := lift_errors_req σ k m l hkind
        rw [if_neg hpre] at herr2
        rw [herr] at herr2
        exact (List.cons.inj herr2).1
    · by_cases hpost : σ.post m = true
      · exfalso
        rw [lift_errors_reply σ k m l hkind, hpost] at hle_mem
        exact hnew hle_mem
      · right
        have herr2 := lift_errors_reply σ k m l hkind
        rw [if_neg hpost] at herr2
        rw [herr] at herr2
        exact (List.cons.inj herr2).1
  constructor
  · intro se l' hle
    rcases hle_form with hform | hform
    · rw [hle] at hform
      injection hform with _ hl
      -- `hl : l' = l`; the label condition gives the disjunction.
      by_cases hsend : m.sender = σ.host
      · exact Or.inl (by rw [hl]; exact hlabel.1 hsend)
      · exact Or.inr (by rw [hl]; exact hlabel.2 hsend)
    · rw [hle] at hform
      injection hform
  · intro se H hle l' hl'
    rcases hle_form with hform | hform
    · rw [hle] at hform
      injection hform
    · rw [hle] at hform
      injection hform with hse hH
      have hl'' : l' ∈ (updateLift σ k m l).blameReq (entries m k).2.1 := by
        rw [← hH]; exact hl'
      have hcons : BlameConsistent (lift σ k m l) (entries m k).2.1.se l' :=
        hwf'.2.1 (entries m k).2.1 l' (by
          rw [lift_blameReq, ← updateLift_blameReq]; exact hl'')
      rw [entries_re_se, ← hse] at hcons
      exact hcons

/- ============================================================================
   Part III — Process level (App. A, Thm A.5) and process-level Correct Blame
   ============================================================================
   Header note for Part III.
   * The paper's well-formedness is a judgment about the whole process,
     `P ⊢_SC P'` (App. A.3, p. 36:2): the adapter rule requires that
     every blame label in an adapter's registry be blame-consistent
     *in P*, `P ⊩ blame l for se`. The rules for `⊩` (§5, p. 36:20) are
     written `P[mon_l(σ, Pa)] ⊩ blame l for se`, i.e. anchored at one
     adapter σ — but A.3's proof for `lower` argues from message
     well-formedness, whose derivation lives in the *sender's* adapter,
     to consistency in the *receiver's* new state. That transfer is not
     justified by the anchored rules as printed: it is the gap Part II
     recorded. The repair used here is the process-level judgment
     `ProcBlameConsistent`, whose `seIntro`/`learned` links may be
     anchored at *different* adapters of P (in the paper every link is
     anchored at the same σ; here a link is anchored at whichever
     adapter of P records that provenance entry). With this judgment,
     `WellFormedProc` below is the paper's well-formedness, and
     Thm A.5 is proved for the steps defined here. The state-level
     `WellFormed` of Parts I–II is the special case in which every
     label is justified by its own adapter (the `base` rule below).
   * The state-level `lower_preserves_wellFormed` (Part II) is NOT
     used for A.5, and its `MsgWellFormed` hypothesis is NOT discharged
     by a local bridge — no such bridge exists in general: a
     `ProcBlameConsistent` derivation for a message label may be
     anchored at the sender, and there is no reason it should localise
     to the receiver's state. Instead A.5 is proved directly at process
     level from process-level message well-formedness
     (`MsgWellFormedProc`), which is the paper's actual A.3 argument.
   * Steps are stated with the acting component at the left of the
     top-level parallel composition and the rest of the process as `Q`
     (a normal form); full structural congruence (App. A.2, Thm A.1)
     is not formalised, so A.5 is proved for steps in this form.
     Black-box sends/receives and adapter sends are fused with the
     black box's production of the message, as in Fig. 9: an
     adapter-send step is the wrapped black box producing `m` and the
     adapter lifting it in one step; a receive step consumes the
     message (delivery to the black box is abstracted away).
     Unenhanced send/receive follow the paper (§4.4.2) in applying
     `lift` *then* `lower`, with label `†` for unenhanced receive.
   * The confirmation map C is still omitted, so `idConf` is carried
     as `false` in `enhance` and the confirmation lines of Fig. 11
     have no counterpart.
-/

/-- §4.1, Fig. 6: processes. A black box `a`, a raw message `m to a`,
    an enhanced message `m̂ to a`, an adapter `mon_l(σ, Pa)` wrapping
    a process, and parallel composition. -/
inductive Proc where
  | black (h : Host)
  | msg (m : Msg) (to : Host)
  | emsg (em : EnhancedMsg) (k : ContractName) (to : Host)
  | adapter (l : Label) (σ : State) (p : Proc)
  | par (p q : Proc)

/-- All adapter states occurring in a process. -/
def adapters : Proc → List State
  | .black _ => []
  | .msg _ _ => []
  | .emsg _ _ _ => []
  | .adapter _ σ p => σ :: adapters p
  | .par p q => adapters p ++ adapters q

/-- All enhanced messages occurring in a process, with the contract
    name they are interpreted under. -/
def procMsgs : Proc → List (EnhancedMsg × ContractName)
  | .black _ => []
  | .msg _ _ => []
  | .emsg em k _ => [(em, k)]
  | .adapter _ _ p => procMsgs p
  | .par p q => procMsgs p ++ procMsgs q

/-- §5, p. 36:20, at process level: blame consistent with provenance
    in the whole process P. A label is consistent for `se` if some
    adapter of P justifies it locally (`base`), or if some adapter of
    P records `se'` as introduced by a reply from `se` and the label
    is consistent for `se` (`seIntro`), or if some adapter records
    `se` as learned via `src` and the label is consistent for `src`
    (`learned`). In the paper all links are anchored at one adapter;
    here each link is anchored at whichever adapter of P records it
    (see the Part III header note). -/
inductive ProcBlameConsistent (P : Proc) : ServiceEntry → Label → Prop where
  | base (σ : State) {se : ServiceEntry} {l : Label} :
      σ ∈ adapters P → BlameConsistent σ se l →
      ProcBlameConsistent P se l
  | seIntro (σ : State) {se se' : ServiceEntry} {l : Label} :
      σ ∈ adapters P → σ.prov se' = some (Prov.seIntro se) →
      ProcBlameConsistent P se l → ProcBlameConsistent P se' l
  | learned (σ : State) {se src : ServiceEntry} {l : Label} :
      σ ∈ adapters P → σ.prov se = some (Prov.learned src) →
      ProcBlameConsistent P src l → ProcBlameConsistent P se l

/-- A process-level derivation transports across an adapter-state
    change, provided the changed adapter's provenance agrees with the
    old one on every entry whose provenance was already `some`, and
    host/label are unchanged; every other adapter of P is still
    present in P'. Proved by induction on the derivation. -/
theorem procBC_transport {P P' : Proc} {σold σnew : State}
    {se : ServiceEntry} {l : Label}
    (h : ProcBlameConsistent P se l)
    (hkeep : ∀ σ, σ ∈ adapters P → σ = σold ∨ σ ∈ adapters P')
    (hnew : σnew ∈ adapters P')
    (hagree : ∀ y, (σold.prov y).isSome = true → σnew.prov y = σold.prov y)
    (hhost : σnew.host = σold.host) (hlabel : σnew.label = σold.label) :
    ProcBlameConsistent P' se l := by
  induction h with
  | base σw hmem hcons =>
      rcases hkeep σw hmem with hEq | hmem'
      · subst hEq
        exact ProcBlameConsistent.base σnew hnew
          (blameConsistent_transport_pointwise hagree hhost hlabel hcons)
      · exact ProcBlameConsistent.base σw hmem' hcons
  | seIntro σw hmem hprov _hsub ihP =>
      rcases hkeep σw hmem with hEq | hmem'
      · subst hEq
        refine ProcBlameConsistent.seIntro σnew hnew ?_ ihP
        have hs := congrArg Option.isSome hprov
        simp only [Option.isSome_some] at hs
        rw [hagree _ hs, hprov]
      · exact ProcBlameConsistent.seIntro σw hmem' hprov ihP
  | learned σw hmem hprov _hsub ihP =>
      rcases hkeep σw hmem with hEq | hmem'
      · subst hEq
        refine ProcBlameConsistent.learned σnew hnew ?_ ihP
        have hs := congrArg Option.isSome hprov
        simp only [Option.isSome_some] at hs
        rw [hagree _ hs, hprov]
      · exact ProcBlameConsistent.learned σw hmem' hprov ihP

/-- A process-level derivation transports when every adapter of P is
    still present in P' (e.g. a step that changes no adapter state). -/
theorem procBC_subset {P P' : Proc} {se : ServiceEntry} {l : Label}
    (hsub : ∀ σ, σ ∈ adapters P → σ ∈ adapters P')
    (h : ProcBlameConsistent P se l) : ProcBlameConsistent P' se l := by
  induction h with
  | base σw hmem hcons =>
      exact ProcBlameConsistent.base σw (hsub σw hmem) hcons
  | seIntro σw hmem hprov _hsub ihP =>
      exact ProcBlameConsistent.seIntro σw (hsub σw hmem) hprov ihP
  | learned σw hmem hprov _hsub ihP =>
      exact ProcBlameConsistent.learned σw (hsub σw hmem) hprov ihP

/-- App. A.3, enhanced-message well-formedness at process level: the
    blame labels carried by an enhanced message are blame-consistent
    in P — for the service entry (`seBlame`) and for the identified
    service entry (`idBlame`). -/
def MsgWellFormedProc (P : Proc) (em : EnhancedMsg) (k : ContractName) : Prop :=
  (∀ l ∈ em.seBlame, ProcBlameConsistent P (entries em.raw k).1 l) ∧
  (∀ l ∈ em.idBlame, ∀ seid, em.raw.identified = some seid →
    ProcBlameConsistent P seid l)

/-- App. A.3, at process level: every blame label in every adapter's
    registry is blame-consistent in the whole process P; every
    request entry's blame is consistent for its service entry; a
    non-empty blame entry has provenance recorded; and every enhanced
    message in P is well-formed in P. -/
def WellFormedProc (P : Proc) : Prop :=
  (∀ σ ∈ adapters P, ∀ se l, l ∈ σ.blame se →
    ProcBlameConsistent P se l) ∧
  (∀ σ ∈ adapters P, ∀ re l, l ∈ σ.blameReq re →
    ProcBlameConsistent P re.se l) ∧
  (∀ σ ∈ adapters P, ∀ se, (∃ l, l ∈ σ.blame se) →
    (σ.prov se).isSome = true) ∧
  (∀ em k, (em, k) ∈ procMsgs P → MsgWellFormedProc P em k)

/-- Fig. 10, line 10: the enhanced message `lift` produces, with
    blame taken from the lifted state. `idConf` is `false`: the
    confirmation map C is omitted from `State`. -/
def enhance (σ : State) (k : ContractName) (m : Msg) (l : Label) : EnhancedMsg :=
  { raw := m
    seBlame := (lift σ k m l).blame (entries m k).1
    idBlame := match m.identified with
      | some s => (lift σ k m l).blame s
      | none => []
    idConf := false }

theorem enhance_seBlame (σ : State) (k : ContractName) (m : Msg) (l : Label) :
    (enhance σ k m l).seBlame = (lift σ k m l).blame (entries m k).1 := rfl

theorem enhance_idBlame_some (σ : State) (k : ContractName) (m : Msg) (l : Label)
    (s : ServiceEntry) (h : m.identified = some s) :
    (enhance σ k m l).idBlame = (lift σ k m l).blame s := by
  simp [enhance, h]

theorem enhance_idBlame_none (σ : State) (k : ContractName) (m : Msg) (l : Label)
    (h : m.identified = none) :
    (enhance σ k m l).idBlame = [] := by simp [enhance, h]

/-- Process well-formedness depends only on the adapter list and the
    enhanced-message list, so it transfers across any change that
    preserves both (e.g. adding or removing a raw message). -/
theorem wellFormedProc_of_eq {P P' : Proc}
    (had : adapters P = adapters P') (hms : procMsgs P = procMsgs P')
    (hwf : WellFormedProc P) : WellFormedProc P' := by
  obtain ⟨c1, c2, c3, c4⟩ := hwf
  have hsub : ∀ σ, σ ∈ adapters P → σ ∈ adapters P' := by
    intro σ h; rw [had] at h; exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σw hmem se l hl
    exact procBC_subset hsub (c1 σw (by rw [← had] at hmem; exact hmem) se l hl)
  · intro σw hmem re l hl
    exact procBC_subset hsub (c2 σw (by rw [← had] at hmem; exact hmem) re l hl)
  · intro σw hmem se hne
    exact c3 σw (by rw [← had] at hmem; exact hmem) se hne
  · intro em k hmem
    rw [← hms] at hmem
    obtain ⟨m1, m2⟩ := c4 em k hmem
    exact ⟨fun l hl => procBC_subset hsub (m1 l hl),
      fun l hl seid hid => procBC_subset hsub (m2 l hl seid hid)⟩

/-- A conditional insert preserves the domain clause of
    well-formedness. -/
theorem insertSE_dom {σ : State}
    (hdom : ∀ se, (∃ l, l ∈ σ.blame se) → (σ.prov se).isSome = true)
    (x : ServiceEntry) (bl : List Label) (pv : Prov) :
    ∀ se, (∃ l, l ∈ (insertSE σ x bl pv).blame se) →
      ((insertSE σ x bl pv).prov se).isSome = true := by
  intro se ⟨l, hl⟩
  rw [insertSE_blame] at hl
  by_cases hf : se = x ∧ σ.prov x = none
  · rw [insertSE_prov]; simp [hf]
  · have hl' : l ∈ σ.blame se := by simpa [hf] using hl
    have hprov : (insertSE σ x bl pv).prov se = σ.prov se := by
      rw [insertSE_prov]; simp [hf]
    rw [hprov]; exact hdom se ⟨l, hl'⟩

/-- `updateLift` preserves the domain clause. -/
theorem updateLift_dom {σ : State}
    (hdom : ∀ se, (∃ l, l ∈ σ.blame se) → (σ.prov se).isSome = true)
    (k : ContractName) (m : Msg) (l : Label) :
    ∀ se, (∃ l', l' ∈ (updateLift σ k m l).blame se) →
      ((updateLift σ k m l).prov se).isSome = true := by
  cases hkind : m.kind <;> cases hid : m.identified
  · have hu : updateLift σ k m l =
        insertSE σ (entries m k).1 [l] (Prov.intro m.sender) := by
      simp [updateLift, hkind, hid]
    rw [hu]; exact insertSE_dom hdom _ _ _
  · rename_i s
    have hu : updateLift σ k m l =
        insertSE (insertSE σ (entries m k).1 [l] (Prov.intro m.sender)) s [l]
          (Prov.intro m.sender) := by
      simp [updateLift, hkind, hid]
    rw [hu]; exact insertSE_dom (insertSE_dom hdom _ _ _) _ _ _
  · have hu : updateLift σ k m l = σ := by simp [updateLift, hkind, hid]
    rw [hu]; exact hdom
  · rename_i s
    have hu : updateLift σ k m l =
        insertSE σ s (σ.blameReq (entries m k).2.1)
          (Prov.seIntro (entries m k).1) := by
      simp [updateLift, hkind, hid]
    rw [hu]; exact insertSE_dom hdom _ _ _

/-- `lift` preserves the domain clause (App. A.4(2), the direction
    well-formedness needs). -/
theorem lift_dom {σ : State}
    (hdom : ∀ se, (∃ l, l ∈ σ.blame se) → (σ.prov se).isSome = true)
    (k : ContractName) (m : Msg) (l : Label) :
    ∀ se, (∃ l', l' ∈ (lift σ k m l).blame se) →
      ((lift σ k m l).prov se).isSome = true := by
  intro se ⟨l', hl⟩
  rw [lift_blame] at hl
  rw [lift_prov]
  exact updateLift_dom hdom k m l se ⟨l', hl⟩

/-- `lower` preserves the domain clause. -/
theorem lower_dom {σ : State}
    (hdom : ∀ se, (∃ l, l ∈ σ.blame se) → (σ.prov se).isSome = true)
    (em : EnhancedMsg) (k : ContractName) :
    ∀ se, (∃ l, l ∈ (lower σ em k).blame se) →
      ((lower σ em k).prov se).isSome = true := by
  intro se ⟨l, hl⟩
  rw [lower_blame_apply] at hl
  by_cases hyid : em.raw.identified = some se
  · have hl' : l ∈ σ.blame se ++ em.idBlame := by simpa [hyid] using hl
    rcases List.mem_append.mp hl' with hold | _hnew
    · have hprov : (lower σ em k).prov se = σ.prov se :=
        lower_prov_agree_some σ em k se (hdom se ⟨l, hold⟩)
      rw [hprov]; exact hdom se ⟨l, hold⟩
    · rw [lower_prov_apply]
      by_cases hnone : σ.prov se = none
      · simp [hyid, hnone]
      · have hsome : (σ.prov se).isSome = true := by
          cases hprov : σ.prov se with
          | none => exact absurd hprov hnone
          | some _ => rfl
        simp [hyid, hnone, hsome]
  · have hl' : l ∈ σ.blame se := by simpa [hyid] using hl
    have hprov : (lower σ em k).prov se = σ.prov se := by
      rw [lower_prov_apply]; simp [hyid]
    rw [hprov]; exact hdom se ⟨l, hl'⟩

/-- For a request, `lift` either leaves an entry's blame unchanged or
    sets it to the singleton `[l]` with provenance `intro m.sender`
    (Fig. 11, lines 3–6). -/
theorem lift_blame_req {σ : State} {k : ContractName} {m : Msg} {l : Label}
    (hkind : m.kind = MsgKind.req) (y : ServiceEntry) :
    (lift σ k m l).blame y = σ.blame y ∨
    ((lift σ k m l).blame y = [l] ∧
      (lift σ k m l).prov y = some (Prov.intro m.sender)) := by
  cases hid : m.identified
  · have hu : updateLift σ k m l =
        insertSE σ (entries m k).1 [l] (Prov.intro m.sender) := by
      simp [updateLift, hkind, hid]
    rw [lift_blame, hu]
    by_cases hy : y = (entries m k).1 ∧ σ.prov (entries m k).1 = none
    · right
      constructor
      · rw [insertSE_blame]; simp [hy]
      · rw [lift_prov, hu, insertSE_prov]; simp [hy]
    · left
      rw [insertSE_blame]; simp [hy]
  · rename_i s
    have hu : updateLift σ k m l =
        insertSE (insertSE σ (entries m k).1 [l] (Prov.intro m.sender)) s [l]
          (Prov.intro m.sender) := by
      simp [updateLift, hkind, hid]
    rw [lift_blame, hu]
    by_cases hy1 : y = s ∧
        (insertSE σ (entries m k).1 [l] (Prov.intro m.sender)).prov s = none
    · right
      constructor
      · rw [insertSE_blame]; simp [hy1]
      · rw [lift_prov, hu, insertSE_prov]; simp [hy1]
    · by_cases hy2 : y = (entries m k).1 ∧ σ.prov (entries m k).1 = none
      · right
        constructor
        · rw [insertSE_blame]
          have h1 : (insertSE σ (entries m k).1 [l]
              (Prov.intro m.sender)).blame y = [l] := by
            rw [insertSE_blame]; simp [hy2]
          simp [hy1, h1]
        · rw [lift_prov, hu, insertSE_prov]
          have h1 : (insertSE σ (entries m k).1 [l]
              (Prov.intro m.sender)).prov y =
              some (Prov.intro m.sender) := by
            rw [insertSE_prov]; simp [hy2]
          simp [hy1, h1]
      · left
        rw [insertSE_blame]
        have h1 : (insertSE σ (entries m k).1 [l]
            (Prov.intro m.sender)).blame y = σ.blame y := by
          rw [insertSE_blame]; simp [hy2]
        simp [hy1, h1]

/-- For a reply, `lift` either leaves an entry's blame unchanged or,
    for the identified entry when fresh, sets it to the blame recorded
    for the request entry with provenance `seIntro se`
    (Fig. 11, lines 9–10). -/
theorem lift_blame_reply {σ : State} {k : ContractName} {m : Msg} {l : Label}
    (hkind : m.kind = MsgKind.reply) (y : ServiceEntry) :
    (lift σ k m l).blame y = σ.blame y ∨
    (∃ s, m.identified = some s ∧ y = s ∧
      (lift σ k m l).blame y = σ.blameReq (entries m k).2.1 ∧
      (lift σ k m l).prov y = some (Prov.seIntro (entries m k).1)) := by
  cases hid : m.identified
  · left
    have hu : updateLift σ k m l = σ := by simp [updateLift, hkind, hid]
    rw [lift_blame, hu]
  · rename_i s
    have hu : updateLift σ k m l =
        insertSE σ s (σ.blameReq (entries m k).2.1)
          (Prov.seIntro (entries m k).1) := by
      simp [updateLift, hkind, hid]
    rw [lift_blame, hu]
    by_cases hy : y = s ∧ σ.prov s = none
    · right
      exact ⟨s, rfl, hy.1, by rw [insertSE_blame]; simp [hy],
        by rw [lift_prov, hu, insertSE_prov]; simp [hy]⟩
    · left
      rw [insertSE_blame]; simp [hy]

/-- Replacing one adapter's state in a process preserves process
    well-formedness, provided the new state's blame / request-blame
    labels are already consistent in the new process, its domain
    clause holds, and the enhanced messages already in the process
    stay well-formed. Derivations for the other adapters transport
    from the old process (`procBC_transport`). -/
theorem wf_replace_adapter {l : Label} {σ σ' : State} {a : Host} {Q : Proc}
    (hwf : WellFormedProc (Proc.par (Proc.adapter l σ (Proc.black a)) Q))
    (hagree : ∀ y, (σ.prov y).isSome = true → σ'.prov y = σ.prov y)
    (hhost : σ'.host = σ.host) (hlabel : σ'.label = σ.label)
    (hnew1 : ∀ y l', l' ∈ σ'.blame y →
      ProcBlameConsistent (Proc.par (Proc.adapter l σ' (Proc.black a)) Q) y l')
    (hnew2 : ∀ re l', l' ∈ σ'.blameReq re →
      ProcBlameConsistent (Proc.par (Proc.adapter l σ' (Proc.black a)) Q) re.se l')
    (hdom : ∀ se, (∃ l', l' ∈ σ'.blame se) → (σ'.prov se).isSome = true)
    (hmsg : ∀ em k, (em, k) ∈ procMsgs Q →
      MsgWellFormedProc (Proc.par (Proc.adapter l σ' (Proc.black a)) Q) em k) :
    WellFormedProc (Proc.par (Proc.adapter l σ' (Proc.black a)) Q) := by
  obtain ⟨c1, c2, c3, _c4⟩ := hwf
  have had0 : adapters (Proc.par (Proc.adapter l σ (Proc.black a)) Q) = σ :: adapters Q := by
    simp [adapters]
  have had1 : adapters (Proc.par (Proc.adapter l σ' (Proc.black a)) Q) = σ' :: adapters Q := by
    simp [adapters]
  have hms1 : procMsgs (Proc.par (Proc.adapter l σ' (Proc.black a)) Q) = procMsgs Q := by
    simp [procMsgs]
  have htrans : ∀ {se : ServiceEntry} {l' : Label},
      ProcBlameConsistent (Proc.par (Proc.adapter l σ (Proc.black a)) Q) se l' →
      ProcBlameConsistent (Proc.par (Proc.adapter l σ' (Proc.black a)) Q) se l' := by
    intro se l' h
    apply procBC_transport h
    · intro σw hmem
      rw [had0] at hmem
      rcases List.mem_cons.mp hmem with hEq | hmem'
      · exact Or.inl hEq
      · exact Or.inr (by rw [had1]; exact List.mem_cons_of_mem σ' hmem')
    · rw [had1]; exact List.mem_cons_self _ _
    · exact hagree
    · exact hhost
    · exact hlabel
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σw hmem se l' hl'
    rw [had1] at hmem
    rcases List.mem_cons.mp hmem with hEq | hmem'
    · subst hEq; exact hnew1 se l' hl'
    · exact htrans (c1 σw (by rw [had0]; exact List.mem_cons_of_mem σ hmem')
        se l' hl')
  · intro σw hmem re l' hl'
    rw [had1] at hmem
    rcases List.mem_cons.mp hmem with hEq | hmem'
    · subst hEq; exact hnew2 re l' hl'
    · exact htrans (c2 σw (by rw [had0]; exact List.mem_cons_of_mem σ hmem')
        re l' hl')
  · intro σw hmem se hne
    rw [had1] at hmem
    rcases List.mem_cons.mp hmem with hEq | hmem'
    · subst hEq; exact hdom se hne
    · exact c3 σw (by rw [had0]; exact List.mem_cons_of_mem σ hmem') se hne
  · intro em k hmem
    rw [hms1] at hmem
    exact hmsg em k hmem

/-- App. A, Lemma A.2 at process level: `lift` preserves process
    well-formedness, under the label condition of A.2. The enhanced
    message `lift` produces is itself well-formed in the new process.
    The lift label `l'` is separate from the adapter label `l`: for
    enhanced send they coincide, for unenhanced receive `l'` is `†`. -/
theorem wf_lift_adapter {l l' : Label} {σ : State} {a : Host} {Q : Proc}
    {k : ContractName} {m : Msg}
    (hwf : WellFormedProc (Proc.par (Proc.adapter l σ (Proc.black a)) Q))
    (hlabel : LabelCond σ m l') :
    WellFormedProc (Proc.par (Proc.adapter l (lift σ k m l') (Proc.black a)) Q) ∧
    MsgWellFormedProc (Proc.par (Proc.adapter l (lift σ k m l') (Proc.black a)) Q)
      (enhance σ k m l') k := by
  have had0 : adapters (Proc.par (Proc.adapter l σ (Proc.black a)) Q) =
      σ :: adapters Q := by simp [adapters]
  have had1 : adapters (Proc.par (Proc.adapter l (lift σ k m l') (Proc.black a)) Q) =
      (lift σ k m l') :: adapters Q := by simp [adapters]
  have hmemσ : σ ∈ adapters (Proc.par (Proc.adapter l σ (Proc.black a)) Q) := by
    simp [adapters]
  have htrans : ∀ {se : ServiceEntry} {l₀ : Label},
      ProcBlameConsistent (Proc.par (Proc.adapter l σ (Proc.black a)) Q) se l₀ →
      ProcBlameConsistent (Proc.par (Proc.adapter l (lift σ k m l') (Proc.black a)) Q)
        se l₀ := by
    intro se l₀ h
    apply procBC_transport h
    · intro σw hmem
      rw [had0] at hmem
      rcases List.mem_cons.mp hmem with hEq | hmem'
      · exact Or.inl hEq
      · exact Or.inr (by rw [had1]; exact List.mem_cons_of_mem _ hmem')
    · rw [had1]; exact List.mem_cons_self _ _
    · intro y hy
      rw [lift_prov]
      exact updateLift_prov_agree_some σ k m l' y hy
    · exact lift_host σ k m l'
    · exact lift_label σ k m l'
  have hnew1 : ∀ y l₀, l₀ ∈ (lift σ k m l').blame y →
      ProcBlameConsistent (Proc.par (Proc.adapter l (lift σ k m l') (Proc.black a)) Q)
        y l₀ := by
    intro y l₀ hl₀
    cases hkind : m.kind
    · rcases lift_blame_req hkind y with hEq | ⟨hEq, hprov⟩
      · have hl'' : l₀ ∈ σ.blame y := by rw [← hEq]; exact hl₀
        exact htrans (hwf.1 σ hmemσ y l₀ hl'')
      · have hl'l : l₀ = l' := by
          rw [hEq] at hl₀; exact List.mem_singleton.mp hl₀
        have hcons : BlameConsistent (lift σ k m l') y l₀ := by
          rw [hl'l]
          by_cases hsend : m.sender = σ.host
          · exact BlameConsistentAux.introSelf hprov
              (by rw [lift_host]; exact hsend)
              (by rw [lift_label]; exact (hlabel.1 hsend).symm)
          · exact BlameConsistentAux.introOther hprov
              (by rw [lift_host]; exact hsend)
              (by exact hlabel.2 hsend)
        exact ProcBlameConsistent.base (lift σ k m l')
          (by simp [adapters]) hcons
    · rcases lift_blame_reply hkind y with hEq | ⟨s, _hid, _hys, hEq, hprov⟩
      · have hl'' : l₀ ∈ σ.blame y := by rw [← hEq]; exact hl₀
        exact htrans (hwf.1 σ hmemσ y l₀ hl'')
      · have hP : ProcBlameConsistent
            (Proc.par (Proc.adapter l (lift σ k m l') (Proc.black a)) Q)
            (entries m k).1 l₀ := by
          have hl'' : l₀ ∈ σ.blameReq (entries m k).2.1 := by
            rw [← hEq]; exact hl₀
          have h0 := hwf.2.1 σ hmemσ (entries m k).2.1 l₀ hl''
          rw [entries_re_se] at h0
          exact htrans h0
        exact ProcBlameConsistent.seIntro (lift σ k m l')
          (by simp [adapters]) hprov hP
  have hnew2 : ∀ re l₀, l₀ ∈ (lift σ k m l').blameReq re →
      ProcBlameConsistent (Proc.par (Proc.adapter l (lift σ k m l') (Proc.black a)) Q)
        re.se l₀ := by
    intro re l₀ hl₀
    rw [lift_blameReq] at hl₀
    exact htrans (hwf.2.1 σ hmemσ re l₀ hl₀)
  have hms0 : procMsgs (Proc.par (Proc.adapter l σ (Proc.black a)) Q) =
      procMsgs Q := by simp [procMsgs]
  have hmsg : ∀ em k', (em, k') ∈ procMsgs Q →
      MsgWellFormedProc (Proc.par (Proc.adapter l (lift σ k m l') (Proc.black a)) Q)
        em k' := by
    intro em k' hmem
    obtain ⟨m1, m2⟩ := hwf.2.2.2 em k' (by rw [hms0]; exact hmem)
    exact ⟨fun l₀ hl₀ => htrans (m1 l₀ hl₀),
      fun l₀ hl₀ seid hid => htrans (m2 l₀ hl₀ seid hid)⟩
  have hwf1 : WellFormedProc
      (Proc.par (Proc.adapter l (lift σ k m l') (Proc.black a)) Q) :=
    wf_replace_adapter hwf
      (fun y hy => by rw [lift_prov]; exact updateLift_prov_agree_some σ k m l' y hy)
      (lift_host σ k m l') (lift_label σ k m l')
      hnew1 hnew2
      (lift_dom (hwf.2.2.1 σ hmemσ) k m l')
      hmsg
  refine ⟨hwf1, ?_⟩
  constructor
  · intro l₀ hl₀
    rw [enhance_seBlame] at hl₀
    exact hnew1 _ l₀ hl₀
  · intro l₀ hl₀ seid hid
    by_cases hnone : m.identified = none
    · rw [enhance_idBlame_none σ k m l' hnone] at hl₀
      exact absurd hl₀ (List.not_mem_nil l₀)
    · have hEq : (enhance σ k m l').idBlame = (lift σ k m l').blame seid :=
        enhance_idBlame_some σ k m l' seid hid
      rw [hEq] at hl₀
      exact hnew1 _ l₀ hl₀

/-- App. A, Lemma A.3 at process level: `lower` preserves process
    well-formedness, under process-level message well-formedness of
    the incoming enhanced message. This is the paper's actual A.3
    argument (see the Part III header note): the message's blame
    labels are justified in P, and the receiving adapter's existing
    derivations transport. -/
theorem wf_lower_adapter {l : Label} {σ : State} {a : Host} {Q : Proc}
    {k : ContractName} {em : EnhancedMsg}
    (hwf : WellFormedProc (Proc.par (Proc.adapter l σ (Proc.black a)) Q))
    (hmsg0 : MsgWellFormedProc (Proc.par (Proc.adapter l σ (Proc.black a)) Q)
      em k) :
    WellFormedProc (Proc.par (Proc.adapter l (lower σ em k) (Proc.black a)) Q) := by
  have had0 : adapters (Proc.par (Proc.adapter l σ (Proc.black a)) Q) =
      σ :: adapters Q := by simp [adapters]
  have had1 : adapters (Proc.par (Proc.adapter l (lower σ em k) (Proc.black a)) Q) =
      (lower σ em k) :: adapters Q := by simp [adapters]
  have hmemσ : σ ∈ adapters (Proc.par (Proc.adapter l σ (Proc.black a)) Q) := by
    simp [adapters]
  have htrans : ∀ {se : ServiceEntry} {l' : Label},
      ProcBlameConsistent (Proc.par (Proc.adapter l σ (Proc.black a)) Q) se l' →
      ProcBlameConsistent (Proc.par (Proc.adapter l (lower σ em k) (Proc.black a)) Q)
        se l' := by
    intro se l' h
    apply procBC_transport h
    · intro σw hmem
      rw [had0] at hmem
      rcases List.mem_cons.mp hmem with hEq | hmem'
      · exact Or.inl hEq
      · exact Or.inr (by rw [had1]; exact List.mem_cons_of_mem _ hmem')
    · rw [had1]; exact List.mem_cons_self _ _
    · exact lower_prov_agree_some σ em k
    · exact lower_host σ em k
    · exact lower_label σ em k
  have hnew1 : ∀ y l', l' ∈ (lower σ em k).blame y →
      ProcBlameConsistent (Proc.par (Proc.adapter l (lower σ em k) (Proc.black a)) Q)
        y l' := by
    intro y l' hl'
    rw [lower_blame_apply] at hl'
    by_cases hyid : em.raw.identified = some y
    · have hl'' : l' ∈ σ.blame y ++ em.idBlame := by simpa [hyid] using hl'
      rcases List.mem_append.mp hl'' with hold | hnew
      · exact htrans (hwf.1 σ hmemσ y l' hold)
      · exact htrans (hmsg0.2 l' hnew y hyid)
    · have hl'' : l' ∈ σ.blame y := by simpa [hyid] using hl'
      exact htrans (hwf.1 σ hmemσ y l' hl'')
  have hnew2 : ∀ re l', l' ∈ (lower σ em k).blameReq re →
      ProcBlameConsistent (Proc.par (Proc.adapter l (lower σ em k) (Proc.black a)) Q)
        re.se l' := by
    intro re l' hl'
    rw [lower_blameReq_apply] at hl'
    by_cases hreq : em.raw.kind = MsgKind.req ∧ re = (entries em.raw k).2.1
    · have hl'' : l' ∈ em.seBlame := by simpa [hreq] using hl'
      have hP := htrans (hmsg0.1 l' hl'')
      have hre : re.se = (entries em.raw k).1 := by
        rw [← entries_re_se, hreq.2]
      rw [hre]; exact hP
    · have hl'' : l' ∈ σ.blameReq re := by simpa [hreq] using hl'
      exact htrans (hwf.2.1 σ hmemσ re l' hl'')
  have hms0 : procMsgs (Proc.par (Proc.adapter l σ (Proc.black a)) Q) =
      procMsgs Q := by simp [procMsgs]
  have hmsg : ∀ em' k', (em', k') ∈ procMsgs Q →
      MsgWellFormedProc (Proc.par (Proc.adapter l (lower σ em k) (Proc.black a)) Q)
        em' k' := by
    intro em' k' hmem
    obtain ⟨m1, m2⟩ := hwf.2.2.2 em' k' (by rw [hms0]; exact hmem)
    exact ⟨fun l' hl' => htrans (m1 l' hl'),
      fun l' hl' seid hid => htrans (m2 l' hl' seid hid)⟩
  exact wf_replace_adapter hwf
    (lower_prov_agree_some σ em k) (lower_host σ em k) (lower_label σ em k)
    hnew1 hnew2
    (lower_dom (hwf.2.2.1 σ hmemσ) em k)
    hmsg

/-- §4.4, Fig. 9: process steps. The acting component is at the left
    of the top-level parallel composition and the rest of the process
    is `Q` (see the Part III header note). A black-box send/receive
    is a Core WM step; an adapter send fuses the wrapped black box's
    production of the message with `lift`; an adapter receive
    consumes the message and applies `lower`; unenhanced send/receive
    apply `lift` then `lower` (§4.4.2), with label `†` for unenhanced
    receive; bypass forwards a message with the adapter state
    unchanged. -/
inductive ProcStep : Proc → Proc → Prop where
  | blackSend (a b : Host) (m : Msg) (Q : Proc) :
      m.sender = a → m.dest = b →
      ProcStep (Proc.par (Proc.black a) Q)
        (Proc.par (Proc.black a) (Proc.par (Proc.msg m b) Q))
  | blackRecv (a : Host) (m : Msg) (Q : Proc) :
      m.dest = a →
      ProcStep (Proc.par (Proc.black a) (Proc.par (Proc.msg m a) Q))
        (Proc.par (Proc.black a) Q)
  | adapterSendEnhanced (l : Label) (σ : State) (a : Host)
      (k : ContractName) (m : Msg) (Q : Proc) :
      σ.host = a → m.sender = a → LabelCond σ m l →
      ProcStep (Proc.par (Proc.adapter l σ (Proc.black a)) Q)
        (Proc.par (Proc.adapter l (lift σ k m l) (Proc.black a))
          (Proc.par (Proc.emsg (enhance σ k m l) k m.dest) Q))
  | adapterRecvEnhanced (l : Label) (σ : State) (a : Host)
      (k : ContractName) (em : EnhancedMsg) (Q : Proc) :
      σ.host = a →
      ProcStep (Proc.par (Proc.adapter l σ (Proc.black a))
          (Proc.par (Proc.emsg em k σ.host) Q))
        (Proc.par (Proc.adapter l (lower σ em k) (Proc.black a)) Q)
  | adapterSendUnenhanced (l : Label) (σ : State) (a : Host)
      (k : ContractName) (m : Msg) (Q : Proc) :
      σ.host = a → m.sender = a → LabelCond σ m l →
      ProcStep (Proc.par (Proc.adapter l σ (Proc.black a)) Q)
        (Proc.par (Proc.adapter l
          (lower (lift σ k m l) (enhance σ k m l) k) (Proc.black a))
          (Proc.par (Proc.msg m m.dest) Q))
  | adapterRecvUnenhanced (l : Label) (σ : State) (a : Host)
      (k : ContractName) (m : Msg) (Q : Proc) :
      σ.host = a → m.dest = a → m.sender ≠ σ.host →
      ProcStep (Proc.par (Proc.adapter l σ (Proc.black a))
          (Proc.par (Proc.msg m σ.host) Q))
        (Proc.par (Proc.adapter l
          (lower (lift σ k m Label.unknown) (enhance σ k m Label.unknown) k)
          (Proc.black a)) Q)
  | bypassSend (l : Label) (σ : State) (a : Host) (m : Msg) (Q : Proc) :
      σ.host = a → m.sender = a →
      ProcStep (Proc.par (Proc.adapter l σ (Proc.black a)) Q)
        (Proc.par (Proc.adapter l σ (Proc.black a))
          (Proc.par (Proc.msg m m.dest) Q))
  | bypassRecv (l : Label) (σ : State) (a : Host) (m : Msg) (Q : Proc) :
      σ.host = a → m.dest = a →
      ProcStep (Proc.par (Proc.adapter l σ (Proc.black a))
          (Proc.par (Proc.msg m σ.host) Q))
        (Proc.par (Proc.adapter l σ (Proc.black a)) Q)

/-- App. A, Theorem A.5 — preservation of well-formedness over
    process steps, for the steps defined above. -/
theorem process_preserves_wellFormed {P P' : Proc}
    (hwf : WellFormedProc P) (hstep : ProcStep P P') :
    WellFormedProc P' := by
  cases hstep with
  | blackSend a b m Q _hsend _hdest =>
      have had : adapters (Proc.par (Proc.black a) Q) =
          adapters (Proc.par (Proc.black a) (Proc.par (Proc.msg m b) Q)) := by
        simp [adapters]
      have hms : procMsgs (Proc.par (Proc.black a) Q) =
          procMsgs (Proc.par (Proc.black a) (Proc.par (Proc.msg m b) Q)) := by
        simp [procMsgs]
      exact wellFormedProc_of_eq had hms hwf
  | blackRecv a m Q _hdest =>
      have had : adapters (Proc.par (Proc.black a) (Proc.par (Proc.msg m a) Q)) =
          adapters (Proc.par (Proc.black a) Q) := by
        simp [adapters]
      have hms : procMsgs (Proc.par (Proc.black a) (Proc.par (Proc.msg m a) Q)) =
          procMsgs (Proc.par (Proc.black a) Q) := by
        simp [procMsgs]
      exact wellFormedProc_of_eq had hms hwf
  | adapterSendEnhanced l σ a k m Q _hhost _hsend hlabel =>
      obtain ⟨hwf1, hmsg1⟩ := wf_lift_adapter hwf hlabel
      have had : adapters (Proc.par (Proc.adapter l (lift σ k m l) (Proc.black a)) Q) =
          adapters (Proc.par (Proc.adapter l (lift σ k m l) (Proc.black a))
            (Proc.par (Proc.emsg (enhance σ k m l) k m.dest) Q)) := by
        simp [adapters]
      have hms : procMsgs (Proc.par (Proc.adapter l (lift σ k m l) (Proc.black a))
            (Proc.par (Proc.emsg (enhance σ k m l) k m.dest) Q)) =
          (enhance σ k m l, k) :: procMsgs Q := by
        simp [procMsgs]
      have hms1 : procMsgs (Proc.par (Proc.adapter l (lift σ k m l) (Proc.black a)) Q) =
          procMsgs Q := by simp [procMsgs]
      -- First transfer well-formedness to the process with the emitted
      -- message, using adapter-list equality.
      have hwf2 : WellFormedProc (Proc.par (Proc.adapter l (lift σ k m l) (Proc.black a))
          (Proc.par (Proc.emsg (enhance σ k m l) k m.dest) Q)) := by
        obtain ⟨c1, c2, c3, c4⟩ := hwf1
        have hsub : ∀ σw, σw ∈ adapters
            (Proc.par (Proc.adapter l (lift σ k m l) (Proc.black a)) Q) →
            σw ∈ adapters (Proc.par (Proc.adapter l (lift σ k m l) (Proc.black a))
              (Proc.par (Proc.emsg (enhance σ k m l) k m.dest) Q)) := by
          intro σw h; rw [had] at h; exact h
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro σw hmem se l' hl'
          exact procBC_subset hsub (c1 σw (by rw [← had] at hmem; exact hmem) se l' hl')
        · intro σw hmem re l' hl'
          exact procBC_subset hsub (c2 σw (by rw [← had] at hmem; exact hmem) re l' hl')
        · intro σw hmem se hne
          exact c3 σw (by rw [← had] at hmem; exact hmem) se hne
        · intro em k' hmem
          rw [hms] at hmem
          rcases List.mem_cons.mp hmem with hEq | hmem'
          · -- the emitted enhanced message: well-formed by `wf_lift_adapter`
            have hEq' : (em, k') = (enhance σ k m l, k) := hEq
            injection hEq' with hem hk'
            subst hem; subst hk'
            obtain ⟨m1, m2⟩ := hmsg1
            exact ⟨fun l' hl' => procBC_subset hsub (m1 l' hl'),
              fun l' hl' seid hid => procBC_subset hsub (m2 l' hl' seid hid)⟩
          · have hmemQ : (em, k') ∈ procMsgs Q := hmem'
            obtain ⟨m1, m2⟩ := c4 em k' (by rw [hms1]; exact hmemQ)
            exact ⟨fun l' hl' => procBC_subset hsub (m1 l' hl'),
              fun l' hl' seid hid => procBC_subset hsub (m2 l' hl' seid hid)⟩
      exact hwf2
  | adapterRecvEnhanced l σ a k em Q _hhost =>
      have hms0 : procMsgs (Proc.par (Proc.adapter l σ (Proc.black a))
          (Proc.par (Proc.emsg em k σ.host) Q)) =
          (em, k) :: procMsgs Q := by simp [procMsgs]
      have hmsg0 : MsgWellFormedProc (Proc.par (Proc.adapter l σ (Proc.black a))
          (Proc.par (Proc.emsg em k σ.host) Q)) em k :=
        hwf.2.2.2 em k (by rw [hms0]; exact List.mem_cons_self _ _)
      have had0 : adapters (Proc.par (Proc.adapter l σ (Proc.black a))
          (Proc.par (Proc.emsg em k σ.host) Q)) =
          adapters (Proc.par (Proc.adapter l σ (Proc.black a)) Q) := by
        simp [adapters]
      have hms0' : procMsgs (Proc.par (Proc.adapter l σ (Proc.black a))
          (Proc.par (Proc.emsg em k σ.host) Q)) =
          (em, k) :: procMsgs (Proc.par (Proc.adapter l σ (Proc.black a)) Q) := by
        simp [procMsgs]
      have hwf0 : WellFormedProc (Proc.par (Proc.adapter l σ (Proc.black a)) Q) := by
        obtain ⟨c1, c2, c3, c4⟩ := hwf
        have hsub : ∀ σw, σw ∈ adapters (Proc.par (Proc.adapter l σ (Proc.black a))
            (Proc.par (Proc.emsg em k σ.host) Q)) →
            σw ∈ adapters (Proc.par (Proc.adapter l σ (Proc.black a)) Q) := by
          intro σw h; rw [had0] at h; exact h
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro σw hmem se l' hl'
          exact procBC_subset hsub (c1 σw (by rw [← had0] at hmem; exact hmem) se l' hl')
        · intro σw hmem re l' hl'
          exact procBC_subset hsub (c2 σw (by rw [← had0] at hmem; exact hmem) re l' hl')
        · intro σw hmem se hne
          exact c3 σw (by rw [← had0] at hmem; exact hmem) se hne
        · intro em' k' hmem
          have hmem' : (em', k') ∈ procMsgs (Proc.par (Proc.adapter l σ (Proc.black a))
              (Proc.par (Proc.emsg em k σ.host) Q)) := by
            rw [hms0']; exact List.mem_cons_of_mem _ hmem
          obtain ⟨m1, m2⟩ := c4 em' k' hmem'
          exact ⟨fun l' hl' => procBC_subset hsub (m1 l' hl'),
            fun l' hl' seid hid => procBC_subset hsub (m2 l' hl' seid hid)⟩
      have hmsg0' : MsgWellFormedProc (Proc.par (Proc.adapter l σ (Proc.black a)) Q)
          em k := by
        obtain ⟨m1, m2⟩ := hmsg0
        have hsub : ∀ σw, σw ∈ adapters (Proc.par (Proc.adapter l σ (Proc.black a))
            (Proc.par (Proc.emsg em k σ.host) Q)) →
            σw ∈ adapters (Proc.par (Proc.adapter l σ (Proc.black a)) Q) := by
          intro σw h; rw [had0] at h; exact h
        exact ⟨fun l' hl' => procBC_subset hsub (m1 l' hl'),
          fun l' hl' seid hid => procBC_subset hsub (m2 l' hl' seid hid)⟩
      exact wf_lower_adapter hwf0 hmsg0'
  | adapterSendUnenhanced l σ a k m Q _hhost _hsend hlabel =>
      obtain ⟨hwf1, hmsg1⟩ := wf_lift_adapter hwf hlabel
      have hwf2 := wf_lower_adapter hwf1 hmsg1
      have had : adapters (Proc.par (Proc.adapter l
          (lower (lift σ k m l) (enhance σ k m l) k) (Proc.black a)) Q) =
          adapters (Proc.par (Proc.adapter l
            (lower (lift σ k m l) (enhance σ k m l) k) (Proc.black a))
            (Proc.par (Proc.msg m m.dest) Q)) := by
        simp [adapters]
      have hms : procMsgs (Proc.par (Proc.adapter l
          (lower (lift σ k m l) (enhance σ k m l) k) (Proc.black a)) Q) =
          procMsgs (Proc.par (Proc.adapter l
            (lower (lift σ k m l) (enhance σ k m l) k) (Proc.black a))
            (Proc.par (Proc.msg m m.dest) Q)) := by
        simp [procMsgs]
      exact wellFormedProc_of_eq had hms hwf2
  | adapterRecvUnenhanced l σ a k m Q _hhost _hdest hne =>
      have hlabel : LabelCond σ m Label.unknown :=
        ⟨fun h => absurd h hne, fun _ => rfl⟩
      have had0 : adapters (Proc.par (Proc.adapter l σ (Proc.black a))
          (Proc.par (Proc.msg m σ.host) Q)) =
          adapters (Proc.par (Proc.adapter l σ (Proc.black a)) Q) := by
        simp [adapters]
      have hms0 : procMsgs (Proc.par (Proc.adapter l σ (Proc.black a))
          (Proc.par (Proc.msg m σ.host) Q)) =
          procMsgs (Proc.par (Proc.adapter l σ (Proc.black a)) Q) := by
        simp [procMsgs]
      have hwf0 : WellFormedProc (Proc.par (Proc.adapter l σ (Proc.black a)) Q) :=
        wellFormedProc_of_eq had0 hms0 hwf
      obtain ⟨hwf1, hmsg1⟩ := wf_lift_adapter hwf0 hlabel
      exact wf_lower_adapter hwf1 hmsg1
  | bypassSend l σ a m Q _hhost _hsend =>
      have had : adapters (Proc.par (Proc.adapter l σ (Proc.black a)) Q) =
          adapters (Proc.par (Proc.adapter l σ (Proc.black a))
            (Proc.par (Proc.msg m m.dest) Q)) := by
        simp [adapters]
      have hms : procMsgs (Proc.par (Proc.adapter l σ (Proc.black a)) Q) =
          procMsgs (Proc.par (Proc.adapter l σ (Proc.black a))
            (Proc.par (Proc.msg m m.dest) Q)) := by
        simp [procMsgs]
      exact wellFormedProc_of_eq had hms hwf
  | bypassRecv l σ a m Q _hhost _hdest =>
      have had : adapters (Proc.par (Proc.adapter l σ (Proc.black a))
          (Proc.par (Proc.msg m σ.host) Q)) =
          adapters (Proc.par (Proc.adapter l σ (Proc.black a)) Q) := by
        simp [adapters]
      have hms : procMsgs (Proc.par (Proc.adapter l σ (Proc.black a))
          (Proc.par (Proc.msg m σ.host) Q)) =
          procMsgs (Proc.par (Proc.adapter l σ (Proc.black a)) Q) := by
        simp [procMsgs]
      exact wellFormedProc_of_eq had hms hwf

/-- §5 Correct Blame at process level, for an enhanced send: if the
    `lift` in an `adapterSendEnhanced` step logs a new error, then a
    pre-condition violation blames the sending adapter's own label or
    `†`, and a post-condition violation blames only labels that are
    blame-consistent in the new process. The post case uses clause 2
    of process well-formedness (transported to the new process), so
    no local well-formedness of the sending adapter is needed. The
    unenhanced-send case is identical, since `lower` does not change
    `errors` (`lower_errors`). -/
theorem correctBlame_proc_sendEnhanced {l : Label} {σ : State} {a : Host}
    {k : ContractName} {m : Msg} {Q : Proc} {le : LogEntry}
    (hwf : WellFormedProc (Proc.par (Proc.adapter l σ (Proc.black a)) Q))
    (hlabel : LabelCond σ m l)
    (herr : (lift σ k m l).errors = le :: σ.errors) (hnew : le ∉ σ.errors) :
    (∀ se l', le = LogEntry.pre se l' → l' = σ.label ∨ l' = Label.unknown) ∧
    (∀ se H, le = LogEntry.post se H → ∀ l' ∈ H,
      ProcBlameConsistent
        (Proc.par (Proc.adapter l (lift σ k m l) (Proc.black a))
          (Proc.par (Proc.emsg (enhance σ k m l) k m.dest) Q)) se l') := by
  have hle_mem : le ∈ (lift σ k m l).errors := by
    rw [herr]; exact List.mem_cons_self _ _
  have hle_form : le = LogEntry.pre (entries m k).1 l ∨
      le = LogEntry.post (entries m k).1
        ((updateLift σ k m l).blameReq (entries m k).2.1) := by
    cases hkind : m.kind
    · by_cases hpre : σ.pre m = true
      · exfalso
        rw [lift_errors_req σ k m l hkind, hpre] at hle_mem
        exact hnew hle_mem
      · left
        have herr2 := lift_errors_req σ k m l hkind
        rw [if_neg hpre] at herr2
        rw [herr] at herr2
        exact (List.cons.inj herr2).1
    · by_cases hpost : σ.post m = true
      · exfalso
        rw [lift_errors_reply σ k m l hkind, hpost] at hle_mem
        exact hnew hle_mem
      · right
        have herr2 := lift_errors_reply σ k m l hkind
        rw [if_neg hpost] at herr2
        rw [herr] at herr2
        exact (List.cons.inj herr2).1
  constructor
  · intro se l' hle
    rcases hle_form with hform | hform
    · rw [hle] at hform
      injection hform with _ hl
      by_cases hsend : m.sender = σ.host
      · exact Or.inl (by rw [hl]; exact hlabel.1 hsend)
      · exact Or.inr (by rw [hl]; exact hlabel.2 hsend)
    · rw [hle] at hform
      injection hform
  · intro se H hle l' hl'
    rcases hle_form with hform | hform
    · rw [hle] at hform
      injection hform
    · rw [hle] at hform
      injection hform with hse hH
      have hl'' : l' ∈ (updateLift σ k m l).blameReq (entries m k).2.1 := by
        rw [← hH]; exact hl'
      rw [updateLift_blameReq] at hl''
      have hmemσ : σ ∈ adapters (Proc.par (Proc.adapter l σ (Proc.black a)) Q) := by
        simp [adapters]
      have h0 := hwf.2.1 σ hmemσ (entries m k).2.1 l' hl''
      rw [entries_re_se] at h0
      have had0 : adapters (Proc.par (Proc.adapter l σ (Proc.black a)) Q) =
          σ :: adapters Q := by simp [adapters]
      have had1 : adapters (Proc.par (Proc.adapter l (lift σ k m l) (Proc.black a))
          (Proc.par (Proc.emsg (enhance σ k m l) k m.dest) Q)) =
          (lift σ k m l) :: adapters Q := by simp [adapters]
      have htrans : ProcBlameConsistent
          (Proc.par (Proc.adapter l σ (Proc.black a)) Q) (entries m k).1 l' →
          ProcBlameConsistent (Proc.par (Proc.adapter l (lift σ k m l) (Proc.black a))
            (Proc.par (Proc.emsg (enhance σ k m l) k m.dest) Q))
            (entries m k).1 l' := by
        intro h
        apply procBC_transport h
        · intro σw hmem
          rw [had0] at hmem
          rcases List.mem_cons.mp hmem with hEq | hmem'
          · exact Or.inl hEq
          · exact Or.inr (by rw [had1]; exact List.mem_cons_of_mem _ hmem')
        · rw [had1]; exact List.mem_cons_self _ _
        · intro y hy
          rw [lift_prov]
          exact updateLift_prov_agree_some σ k m l y hy
        · exact lift_host σ k m l
        · exact lift_label σ k m l
      have h1 := htrans h0
      rw [← hse] at h1
      exact h1
