/-
  Whip: Correct Blame, in Lean 4 (core library only)
  ===================================================
  Chapter 2 and Appendix A (pp. 104–111) of L. Waye, "Composable
  Enhancements for Gradual Assurances" (PhD dissertation, Harvard,
  2017); also Waye, Chong & Dimoulas, "Whip: Higher-Order Contracts
  for Modern Services", ICFP 2017.

  Contents.
  1. Syntax (Figs. 2.6–2.8): messages, entries, adapter state
     σ = (S, B, C, errors, V).
  2. Metafunctions (Figs. 2.10–2.11, App. A.1): `entries`,
     `update-lift`, `update-lower`, `lift`, `lower`, `contract_for`.
  3. Processes and reduction (Figs. 2.6, 2.9, App. A.1.1): evaluation
     contexts, structural congruence, the six adapter rules and the
     Core WM rules, labelled with the adapter that intercepted the
     message.
  4. Blame consistent with provenance (§2.5), exactly the paper's three
     rules, and well-formedness (App. A.2).
  5. Facts about `lift` and `lower`.
  6. Lemmas 2–4: one adapter step preserves well-formedness.
  7. What congruence and reduction do to adapters and messages.
  8. Theorem 14 (Preservation) and Theorem 15 (Correct Blame), for
     every step and every execution.

  Modelling choices are listed in README.md.
-/

/-! ## 1. Syntax -/

abbrev Host := String
abbrev ContractName := String
abbrev Index := String

/-- Blame labels, and the unknown label `†`. -/
inductive Label where
  | ofHost (h : Host)
  | unknown
  deriving DecidableEq

/-- `a satisfies k⟨v⟩` -/
structure ServiceEntry where
  host : Host
  contract : ContractName
  index : Index
  deriving DecidableEq

/-- `#n from a expects se` -/
structure RequestEntry where
  reqId : Nat
  sender : Host
  se : ServiceEntry
  deriving DecidableEq

inductive MsgKind where
  | req
  | reply
  deriving DecidableEq

/-- A message `req/reply #n from a : s to b`. The payload is parsed by
    `index` and `identified` (§2.4.4). -/
structure Msg where
  kind : MsgKind
  reqId : Nat
  sender : Host
  dest : Host
  index : Index
  identified : Option ServiceEntry
  payload : String
  deriving DecidableEq

/-- Provenance entries (Fig. 2.8): `a intro`, `se intro`, `learned`. -/
inductive Prov where
  | intro (h : Host)
  | seIntro (se : ServiceEntry)
  | learned
  deriving DecidableEq

inductive LogEntry where
  | pre (se : ServiceEntry) (l : Label)
  | post (se : ServiceEntry) (H : List Label)

/-- A specification maps a contract name to (pre, post). -/
abbrev Spec := ContractName → (Msg → Bool) × (Msg → Bool)

/-- Adapter state (Fig. 2.8), with the wrapped host and the adapter's
    label `l` of `mon^l(σ, P^a)` stored in the state. The blame registry
    `B` and confirmation map `C` are split into their service-entry and
    request-entry parts; `none` means "not in the domain". -/
structure State where
  host : Host
  label : Label
  spec : Spec
  blame : ServiceEntry → Option (List Label)
  blameReq : RequestEntry → Option (List Label)
  conf : ServiceEntry → Option Bool
  confReq : RequestEntry → Option Bool
  prov : ServiceEntry → Option Prov
  errors : List LogEntry

/-- `f[a] ← b` -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else f x

/-- `f[a] ←? b`: add the mapping only if `a ∉ dom f`. -/
def updOpt {α β : Type} [DecidableEq α] (f : α → Option β) (a : α) (b : β) :
    α → Option β :=
  fun x => if x = a then some ((f x).getD b) else f x

/-- `l ∈ B(x)`, with an absent entry read as `∅`. -/
def inB (o : Option (List Label)) (l : Label) : Prop := l ∈ o.getD []

@[simp] theorem getD_false_eq_true (o : Option Bool) : o.getD false = true ↔ o = some true := by
  cases o <;> simp

theorem isSome_iff_ne (o : Option α) : o.isSome = true ↔ ¬ o = none := by cases o <;> simp

@[simp] theorem inB_none (l : Label) : inB none l ↔ False := by simp [inB]
@[simp] theorem inB_some (L : List Label) (l : Label) : inB (some L) l ↔ l ∈ L := by
  simp [inB]

/-! ## 2. Metafunctions -/

/-- `entries(m, k)` (Fig. 2.10): the service entry … -/
def svc (m : Msg) (k : ContractName) : ServiceEntry :=
  match m.kind with
  | .req => ⟨m.dest, k, m.index⟩
  | .reply => ⟨m.sender, k, m.index⟩

/-- … and the request entry. The identified entry is `m.identified`. -/
def reqE (m : Msg) (k : ContractName) : RequestEntry :=
  match m.kind with
  | .req => ⟨m.reqId, m.sender, svc m k⟩
  | .reply => ⟨m.reqId, m.dest, svc m k⟩

@[simp] theorem reqE_se (m : Msg) (k : ContractName) : (reqE m k).se = svc m k := by
  unfold reqE; split <;> rfl

/-- `blame[x] ←? bl; prov[x] ←? pv`, the paired optional assignments of
    Fig. 2.11 (they fire together because the two domains agree). -/
def ins (σ : State) (x : ServiceEntry) (bl : List Label) (pv : Prov) : State :=
  { σ with blame := fun y => if y = x then (if σ.prov y = none then some bl else σ.blame y) else σ.blame y
           prov := updOpt σ.prov x pv }

def insId (σ : State) : Option ServiceEntry → List Label → Prov → State
  | some s, bl, pv => ins σ s bl pv
  | none, _, _ => σ

/-- `conf[se_id] ←? ✗` -/
def unconfId (σ : State) : Option ServiceEntry → State
  | some s => { σ with conf := updOpt σ.conf s false }
  | none => σ

/-- `update-lift` (Fig. 2.11, lines 1–11). -/
def updateLift (σ : State) (c : Bool) (m : Msg) (k : ContractName) (l : Label) : State :=
  match m.kind with
  | .req =>
      let σ₁ := insId (ins σ (svc m k) [l] (.intro m.sender)) m.identified [l] (.intro m.sender)
      unconfId { σ₁ with confReq := upd σ₁.confReq (reqE m k) (some c) } m.identified
  | .reply =>
      unconfId (insId σ m.identified ((σ.blameReq (reqE m k)).getD []) (.seIntro (svc m k)))
        m.identified

/-- The log entry `lift` adds when the contract check fails. -/
def failEntry (σ : State) (m : Msg) (k : ContractName) (l : Label) : LogEntry :=
  match m.kind with
  | .req => .pre (svc m k) l
  | .reply => .post (svc m k) ((σ.blameReq (reqE m k)).getD [])

/-- The contract check of `lift` (Fig. 2.10, lines 4–9). -/
def check (σ : State) (m : Msg) (k : ContractName) : Bool :=
  match m.kind with
  | .req => (σ.spec k).1 m
  | .reply => (σ.spec k).2 m

/-- `lift_σ(k, c, m, l)`, state part (Fig. 2.10, lines 1–9). -/
def lift (σ : State) (k : ContractName) (c : Bool) (m : Msg) (l : Label) : State :=
  let σ₁ := updateLift σ c m k l
  if check σ m k then σ₁ else { σ₁ with errors := failEntry σ m k l :: σ₁.errors }

/-- Enhanced messages `m with {se-blame; id-conf; id-blame}`. -/
structure EnhancedMsg where
  raw : Msg
  seBlame : List Label
  idBlame : List Label
  idConf : Bool

/-- `lift_σ(k, c, m, l)`, message part (Fig. 2.10, line 10). -/
def enhance (σ : State) (k : ContractName) (c : Bool) (m : Msg) (l : Label) : EnhancedMsg :=
  let σ' := lift σ k c m l
  { raw := m
    seBlame := (σ'.blame (svc m k)).getD []
    idBlame := match m.identified with | some s => (σ'.blame s).getD [] | none => []
    idConf := match m.identified with | some s => (σ'.conf s).getD false | none => false }

/-- `lower_σ(k, c, m̂)` with `update-lower` (Fig. 2.10 lines 11–14,
    Fig. 2.11 lines 12–22). The returned message is `em.raw`. -/
def lower (σ : State) (k : ContractName) (c : Bool) (em : EnhancedMsg) : State :=
  let m := em.raw
  let σ₁ : State := match m.identified with
    | some s =>
        { σ with
          blame := upd σ.blame s (some ((σ.blame s).getD [] ++ em.idBlame))
          prov := updOpt σ.prov s .learned
          conf := if em.idConf then upd σ.conf s (some true) else updOpt σ.conf s false }
    | none => σ
  match m.kind with
  | .req => { σ₁ with blameReq := upd σ₁.blameReq (reqE m k) (some em.seBlame)
                      confReq := upd σ₁.confReq (reqE m k) (some c) }
  | .reply => σ₁

/-- `contract_for_σ(b, m) = (k, c)` (App. A.1), with `b = to(m)`. For a
    request, the adapter's confirmation of service entries at `b`; for a
    reply, the confirmation recorded for the request it answers. Where
    no `k` and `c` satisfy it, `contract_for` is undefined. -/
def ContractFor (σ : State) (m : Msg) (k : ContractName) (c : Bool) : Prop :=
  match m.kind with
  | .req =>
      (c = true ∧ ∃ v, σ.conf ⟨m.dest, k, v⟩ = some true) ∨
      (c = false ∧ (∃ v, σ.conf ⟨m.dest, k, v⟩ = some false) ∧
        ∀ s : ServiceEntry, s.host = m.dest → σ.conf s ≠ none →
          s.contract = k ∧ σ.conf s = some false)
  | .reply =>
      σ.confReq (reqE m k) = some c ∧ ∀ k', σ.confReq (reqE m k') ≠ none → k' = k

/-- The label condition of Lemma 2: the label passed to `lift` is the
    adapter's own label when the wrapped host sent the message, and `†`
    otherwise. -/
def LabelCond (σ : State) (m : Msg) (l : Label) : Prop :=
  (m.sender = σ.host → l = σ.label) ∧ (m.sender ≠ σ.host → l = .unknown)

/-! ## 3. Processes and reduction -/

/-- Processes (Figs. 2.6–2.7). A message's destination is `to(m)`, so
    `m to b` is `msg m` with `m.dest = b`. An enhanced message carries
    the contract name its sender checked it against (the `k` of the
    App. A.2 message rule). `mon σ p` is `mon^l(σ, P^a)` with
    `l = σ.label` and `a = σ.host`. -/
inductive Proc where
  | black (a : Host)
  | msg (m : Msg)
  | emsg (em : EnhancedMsg) (k : ContractName)
  | mon (σ : State) (p : Proc)
  | par (p q : Proc)

open Proc

def adapters : Proc → List State
  | mon σ _ => [σ]
  | par p q => adapters p ++ adapters q
  | _ => []

def emsgs : Proc → List (EnhancedMsg × ContractName)
  | emsg em k => [(em, k)]
  | par p q => emsgs p ++ emsgs q
  | _ => []

/-- `names(P)` and `labels(P)` (App. A.1). -/
def names : Proc → List Host
  | black a => [a]
  | mon σ _ => [σ.host]
  | par p q => names p ++ names q
  | _ => []

def labels : Proc → List Label
  | mon σ _ => [σ.label]
  | par p q => labels p ++ labels q
  | _ => []

/-- Structural congruence (App. A.1.1), closed under the contexts in
    which reduction happens. The paper lists reflexivity, commutativity
    and congruence; associativity is added, without which a message
    cannot reach its receiver in `(a ∥ P) ∥ m to a`. -/
inductive Cong : Proc → Proc → Prop where
  | refl (p) : Cong p p
  | symm {p q} : Cong p q → Cong q p
  | trans {p q r} : Cong p q → Cong q r → Cong p r
  | comm (p q) : Cong (par p q) (par q p)
  | assoc (p q r) : Cong (par (par p q) r) (par p (par q r))
  | par {p p' q q'} : Cong p p' → Cong q q' → Cong (par p q) (par p' q')
  | mon {σ p p'} : Cong p p' → Cong (mon σ p) (mon σ p')

/-- Who intercepted a message: nobody (`tau`), the adapter with label
    `l` on the way out (`out l`), or on the way in (`inn l`). -/
inductive Act where
  | tau
  | out (l : Label)
  | inn (l : Label)
  deriving DecidableEq

/-- Reduction (Figs. 2.6 and 2.9). Contexts are `𝒫 ::= [·] | 𝒫 ∥ P`,
    extended into the base process of an adapter. Request identifiers
    are not tracked, so Send-Request and Send-Reply are one rule. -/
inductive Step : Proc → Act → Proc → Prop where
  | send {a m} : m.sender = a → m.dest ≠ a →
      Step (black a) .tau (par (black a) (msg m))
  | recv {a m} : m.dest = a →
      Step (par (black a) (msg m)) .tau (black a)
  | enhSend {σ p k m} : m.sender = σ.host → ContractFor σ m k true →
      Step (mon σ (par p (msg m))) (.out σ.label)
        (par (mon (lift σ k true m σ.label) p) (emsg (enhance σ k true m σ.label) k))
  | enhRecv {σ p k em} : em.raw.dest = σ.host → ContractFor σ em.raw k true →
      Step (par (mon σ p) (emsg em k)) (.inn σ.label)
        (mon (lower σ k true em) (par p (msg em.raw)))
  | unSend {σ p k m} : m.sender = σ.host → ContractFor σ m k false →
      Step (mon σ (par p (msg m))) (.out σ.label)
        (par (mon (lower (lift σ k false m σ.label) k false (enhance σ k false m σ.label)) p)
          (msg m))
  | unRecv {σ p k c m} : m.dest = σ.host → m.sender ≠ σ.host → ContractFor σ m k c →
      Step (par (mon σ p) (msg m)) (.inn σ.label)
        (mon (lower (lift σ k false m .unknown) k false (enhance σ k false m .unknown))
          (par p (msg m)))
  | bySend {σ p m} : m.sender = σ.host → (∀ k c, ¬ ContractFor σ m k c) →
      Step (mon σ (par p (msg m))) .tau (par (mon σ p) (msg m))
  | byRecv {σ p m} : m.dest = σ.host → (∀ k c, ¬ ContractFor σ m k c) →
      Step (par (mon σ p) (msg m)) .tau (mon σ (par p (msg m)))
  | ctx {p o p' q} : Step p o p' → Step (par p q) o (par p' q)
  | inMon {σ p p'} : Step p .tau p' → Step (mon σ p) .tau (mon σ p')
  | cong {p p₁ o p₂ p'} : Cong p p₁ → Step p₁ o p₂ → Cong p₂ p' → Step p o p'

/-- Executions: the reflexive-transitive closure. -/
inductive Steps : Proc → Proc → Prop where
  | refl (p) : Steps p p
  | step {p o q r} : Step p o q → Steps q r → Steps p r

/-- Executions chain through congruence: a client's request reaches a
    server in another part of the process and is consumed there. -/
example (m : Msg) (h1 : m.sender = "c") (h2 : m.dest = "s") :
    Steps (par (black "c") (black "s")) (par (black "c") (black "s")) := by
  have hne : m.dest ≠ "c" := by rw [h2]; decide
  refine .step (.ctx (q := black "s") (.send h1 hne)) (.step (o := .tau) ?_ (.refl _))
  refine .cong (.trans (.assoc _ _ _) (.trans (.comm _ _) (.par (.comm _ _) (.refl _)))) (.ctx (q := black "c") (.recv h2)) (.comm _ _)

/-! ## 4. Blame consistent with provenance, and well-formedness -/

/-- `P ⊩ blame l for se` (§2.5, p. 31), over the adapters `A` of `P`:
    exactly the paper's three rules. `P[mon^l(σ, P^a)]` names an
    adapter of `P`; its label is `σ.label` and its host `σ.host`. -/
inductive BC (A : List State) : ServiceEntry → Label → Prop where
  | intro {σ se} : σ ∈ A → σ.prov se = some (.intro σ.host) → BC A se σ.label
  | partialDeploy {σ se b} : σ ∈ A → σ.prov se = some (.intro b) → b ≠ σ.host →
      BC A se .unknown
  | seIntro {σ se sid l} : σ ∈ A → σ.prov sid = some (.seIntro se) → BC A se l →
      BC A sid l

/-- `σ'` extends `σ`: same host and label, and no provenance entry is
    overwritten. -/
def Ext (σ σ' : State) : Prop :=
  σ'.host = σ.host ∧ σ'.label = σ.label ∧ ∀ y p, σ.prov y = some p → σ'.prov y = some p

theorem Ext.refl (σ : State) : Ext σ σ := ⟨rfl, rfl, fun _ _ h => h⟩

theorem Ext.trans {σ₁ σ₂ σ₃ : State} (h₁ : Ext σ₁ σ₂) (h₂ : Ext σ₂ σ₃) : Ext σ₁ σ₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, fun y p h => h₂.2.2 y p (h₁.2.2 y p h)⟩

/-- Derivations survive any change that extends every adapter. -/
theorem BC.transport {A A' : List State} {se : ServiceEntry} {l : Label} (h : BC A se l)
    (hA : ∀ τ ∈ A, ∃ τ' ∈ A', Ext τ τ') : BC A' se l := by
  induction h with
  | intro hm hp =>
    obtain ⟨τ', hm', hh, hl, hp'⟩ := hA _ hm
    rw [← hl]; exact .intro hm' (by rw [hh]; exact hp' _ _ hp)
  | partialDeploy hm hp hne =>
    obtain ⟨τ', hm', hh, -, hp'⟩ := hA _ hm
    exact .partialDeploy hm' (hp' _ _ hp) (by rw [hh]; exact hne)
  | seIntro hm hp _ ih =>
    obtain ⟨τ', hm', -, -, hp'⟩ := hA _ hm
    exact .seIntro hm' (hp' _ _ hp) ih

theorem BC.mono {A A' : List State} {se : ServiceEntry} {l : Label} (h : BC A se l)
    (hA : ∀ τ ∈ A, τ ∈ A') : BC A' se l :=
  h.transport fun τ hτ => ⟨τ, hA τ hτ, Ext.refl τ⟩

section WF
variable (C : Host → Option ContractName) (S : Spec)

/-- The local premises of the adapter rule of App. A.2: `conf_σ ≼ 𝒞`
    (for service entries, and for the service of a confirmed request
    entry), the adapter's own service is confirmed, `l ≠ †`,
    `S = spec(σ)`, and `dom(blame_σ) = dom(prov_σ)`. -/
def Local (σ : State) : Prop :=
  (∀ s, σ.conf s = some true → C s.host = some s.contract) ∧
  (∀ r, σ.confReq r = some true → C r.se.host = some r.se.contract) ∧
  (∀ n, C σ.host = some n → ∀ v, σ.conf ⟨σ.host, n, v⟩ = some true) ∧
  σ.label ≠ .unknown ∧ σ.spec = S ∧
  ∀ s, (σ.blame s).isSome = (σ.prov s).isSome

/-- The blame premises of the adapter rule: every blame label for a
    service or request entry is consistent with provenance in `P`. -/
def Blame (A : List State) (σ : State) : Prop :=
  (∀ s l, inB (σ.blame s) l → BC A s l) ∧
  (∀ r l, inB (σ.blameReq r) l → BC A r.se l)

/-- The blame premises of the enhanced-message rule of App. A.2. -/
def MsgBlame (A : List State) (em : EnhancedMsg) (k : ContractName) : Prop :=
  (∀ l ∈ em.seBlame, BC A (svc em.raw k) l) ∧
  (∀ s, em.raw.identified = some s → ∀ l ∈ em.idBlame, BC A s l)

/-- The enhanced-message rule of App. A.2: `k = 𝒞(b)` for the service
    the message is about, `{identified(m) ↦ c} ≼ 𝒞`, and the blame
    premises. -/
def MsgWF (A : List State) (e : EnhancedMsg × ContractName) : Prop :=
  C (svc e.1.raw e.2).host = some e.2 ∧
  (∀ s, e.1.raw.identified = some s → e.1.idConf = true → C s.host = some s.contract) ∧
  MsgBlame A e.1 e.2

/-- Adapters and enhanced messages of a process are well formed. -/
def WFS (A : List State) (E : List (EnhancedMsg × ContractName)) : Prop :=
  (∀ σ ∈ A, Local C S σ ∧ Blame A σ) ∧ ∀ e ∈ E, MsgWF C A e

end WF

/-- A base process `P^a ::= a | P^a ∥ m to b`, up to congruence. -/
def Raw (a : Host) : Proc → Prop
  | black b => b = a
  | msg _ => True
  | par p q => Raw a p ∧ Raw a q
  | _ => False

/-- `xs ∩ ys = ∅` -/
def Dj {α : Type} (xs ys : List α) : Prop := ∀ x ∈ xs, x ∉ ys

/-- `names(Q) ∩ names(R) = ∅` and `labels(Q) ∩ labels(R) = ∅` at every
    parallel composition. -/
def Disj : Proc → Prop
  | par p q => Disj p ∧ Disj q ∧ Dj (names p) (names q) ∧ Dj (labels p) (labels q)
  | _ => True

/-- Every adapter wraps a base process with one black box, its own. -/
def Bases : Proc → Prop
  | mon σ p => Raw σ.host p ∧ Disj p ∧ σ.host ∈ names p
  | par p q => Bases p ∧ Bases q
  | _ => True

/-- Well-formedness `⊢^𝒞_S P wf` (App. A.2). -/
def WF (C : Host → Option ContractName) (S : Spec) (P : Proc) : Prop :=
  WFS C S (adapters P) (emsgs P) ∧ Disj P ∧ Bases P

/-! ## 5. Facts about the metafunctions -/

section Facts
variable (σ : State) (k : ContractName) (c : Bool) (m : Msg) (l : Label) (em : EnhancedMsg)

/-- `lift` without its error log is `update-lift`. -/
theorem lift_eq : ∃ es, lift σ k c m l = { updateLift σ c m k l with errors := es } := by
  unfold lift; split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem lift_errors : (lift σ k c m l).errors = σ.errors ∨
    ((lift σ k c m l).errors = failEntry σ m k l :: σ.errors ∧ check σ m k = false) := by
  unfold lift; split
  · left; cases hk : m.kind <;> cases hi : m.identified <;>
      simp [updateLift, hk, hi, insId, unconfId, ins]
  · right; constructor
    · cases hk : m.kind <;> cases hi : m.identified <;>
        simp [updateLift, hk, hi, insId, unconfId, ins]
    · rename_i h; simpa using h

theorem lift_ext : Ext σ (lift σ k c m l) := by
  obtain ⟨es, h⟩ := lift_eq σ k c m l
  rw [h]; refine ⟨?_, ?_, ?_⟩
  · cases hk : m.kind <;> cases hi : m.identified <;> simp [updateLift, hk, hi, insId, unconfId, ins]
  · cases hk : m.kind <;> cases hi : m.identified <;> simp [updateLift, hk, hi, insId, unconfId, ins]
  · intro y p hp
    cases hk : m.kind <;> cases hi : m.identified <;>
      simp [updateLift, hk, hi, insId, unconfId, ins, updOpt, hp]

theorem lift_spec : (lift σ k c m l).spec = σ.spec ∧ (lift σ k c m l).blameReq = σ.blameReq := by
  obtain ⟨es, h⟩ := lift_eq σ k c m l
  rw [h]; cases hk : m.kind <;> cases hi : m.identified <;>
    simp [updateLift, hk, hi, insId, unconfId, ins]

theorem lift_blame (y : ServiceEntry) (l' : Label) (h : inB ((lift σ k c m l).blame y) l') :
    inB (σ.blame y) l' ∨
    (σ.prov y = none ∧ (lift σ k c m l).prov y = some (.intro m.sender) ∧ l' = l) ∨
    (σ.prov y = none ∧ (lift σ k c m l).prov y = some (.seIntro (svc m k)) ∧
      inB (σ.blameReq (reqE m k)) l') := by
  obtain ⟨es, he⟩ := lift_eq σ k c m l
  rw [he] at h ⊢
  by_cases h2 : σ.prov y = none
  · cases hk : m.kind <;> cases hi : m.identified <;>
      simp [updateLift, hk, hi, insId, unconfId, ins, updOpt, h2] at h ⊢ <;>
      (repeat' split at h) <;> simp_all [inB]
  · cases hk : m.kind <;> cases hi : m.identified <;>
      simp [updateLift, hk, hi, insId, unconfId, ins, updOpt, h2] at h ⊢ <;>
      (repeat' split at h) <;> simp_all [inB]

theorem lift_conf (s : ServiceEntry) :
    (lift σ k c m l).conf s = some true ↔ σ.conf s = some true := by
  obtain ⟨es, he⟩ := lift_eq σ k c m l
  rw [he]; cases hk : m.kind <;> cases hi : m.identified <;>
    simp [updateLift, hk, hi, insId, unconfId, ins, updOpt] <;> (repeat' split) <;> simp_all

theorem lift_confReq (r : RequestEntry) (h : (lift σ k c m l).confReq r = some true) :
    σ.confReq r = some true ∨ (r = reqE m k ∧ c = true) := by
  obtain ⟨es, he⟩ := lift_eq σ k c m l
  rw [he] at h; cases hk : m.kind <;> cases hi : m.identified <;>
    simp [updateLift, hk, hi, insId, unconfId, ins, upd] at h ⊢ <;> (repeat' split at h) <;> simp_all

theorem lift_dom (h : ∀ s, (σ.blame s).isSome = (σ.prov s).isSome) (s : ServiceEntry) :
    ((lift σ k c m l).blame s).isSome = ((lift σ k c m l).prov s).isSome := by
  obtain ⟨es, he⟩ := lift_eq σ k c m l
  rw [he]; have := h s
  cases hk : m.kind <;> cases hi : m.identified <;>
    simp [updateLift, hk, hi, insId, unconfId, ins, updOpt] <;> (repeat' split) <;>
    simp_all [isSome_iff_ne]

theorem lower_ext : Ext σ (lower σ k c em) := by
  refine ⟨?_, ?_, ?_⟩
  · cases hk : em.raw.kind <;> cases hi : em.raw.identified <;> simp [lower, hk, hi]
  · cases hk : em.raw.kind <;> cases hi : em.raw.identified <;> simp [lower, hk, hi]
  · intro y p hp
    cases hk : em.raw.kind <;> cases hi : em.raw.identified <;> simp [lower, hk, hi, updOpt, hp]

theorem lower_spec : (lower σ k c em).spec = σ.spec ∧ (lower σ k c em).errors = σ.errors := by
  cases hk : em.raw.kind <;> cases hi : em.raw.identified <;> simp [lower, hk, hi]

theorem lower_blame (y : ServiceEntry) (l' : Label) (h : inB ((lower σ k c em).blame y) l') :
    inB (σ.blame y) l' ∨ (em.raw.identified = some y ∧ l' ∈ em.idBlame) := by
  cases hk : em.raw.kind <;> cases hi : em.raw.identified <;>
    simp [lower, hk, hi, upd] at h ⊢ <;> (repeat' split at h) <;> simp_all [inB]

theorem lower_blameReq (r : RequestEntry) (l' : Label) (h : inB ((lower σ k c em).blameReq r) l') :
    inB (σ.blameReq r) l' ∨ (r = reqE em.raw k ∧ l' ∈ em.seBlame) := by
  cases hk : em.raw.kind <;> cases hi : em.raw.identified <;>
    simp [lower, hk, hi, upd] at h ⊢ <;> (repeat' split at h) <;> simp_all [inB]

theorem lower_conf (s : ServiceEntry) :
    ((lower σ k c em).conf s = some true →
      σ.conf s = some true ∨ (em.raw.identified = some s ∧ em.idConf = true)) ∧
    (σ.conf s = some true → (lower σ k c em).conf s = some true) := by
  cases hi : em.raw.identified with
  | none => cases hk : em.raw.kind <;> simp [lower, hk, hi]
  | some t =>
    by_cases hs : s = t
    · subst hs; cases hk : em.raw.kind <;> cases hc : em.idConf <;>
        simp [lower, hk, hi, hc, upd, updOpt]
    · have : t ≠ s := fun h => hs h.symm
      cases hk : em.raw.kind <;> simp [lower, hk, hi, upd, updOpt, hs, this] <;> split <;> simp [upd, updOpt, hs, this]

theorem lower_confReq (r : RequestEntry) (h : (lower σ k c em).confReq r = some true) :
    σ.confReq r = some true ∨ (r = reqE em.raw k ∧ c = true ∧ em.raw.kind = .req) := by
  cases hk : em.raw.kind <;> cases hi : em.raw.identified <;>
    simp [lower, hk, hi, upd] at h ⊢ <;> (repeat' split at h) <;> simp_all

theorem lower_dom (h : ∀ s, (σ.blame s).isSome = (σ.prov s).isSome) (s : ServiceEntry) :
    ((lower σ k c em).blame s).isSome = ((lower σ k c em).prov s).isSome := by
  have := h s
  cases hk : em.raw.kind <;> cases hi : em.raw.identified <;>
    simp [lower, hk, hi, upd, updOpt] <;> (repeat' split) <;> simp_all

end Facts

/-! ## 6. One adapter step preserves well-formedness -/

section Adapter
variable {C : Host → Option ContractName} {S : Spec}

theorem svc_host_contract (m : Msg) (k : ContractName) : (svc m k).contract = k := by
  unfold svc; split <;> rfl

theorem lift_local {σ : State} {k c m l} (hL : Local C S σ)
    (hc : c = true → C (svc m k).host = some k) : Local C S (lift σ k c m l) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hL
  have he := lift_ext σ k c m l
  refine ⟨fun s hs => h1 s ((lift_conf σ k c m l s).1 hs), fun r hr => ?_, fun n hn v => ?_,
    by rw [he.2.1]; exact h4, by rw [(lift_spec σ k c m l).1]; exact h5, lift_dom σ k c m l h6⟩
  · rcases lift_confReq σ k c m l r hr with h | ⟨rfl, rfl⟩
    · exact h2 r h
    · rw [reqE_se, hc rfl, svc_host_contract]
  · rw [he.1] at hn ⊢; exact (lift_conf σ k c m l _).2 (h3 n hn v)

theorem lower_local {σ : State} {k c em} (hL : Local C S σ)
    (hid : ∀ s, em.raw.identified = some s → em.idConf = true → C s.host = some s.contract)
    (hc : c = true → em.raw.kind = .req → C (svc em.raw k).host = some k) :
    Local C S (lower σ k c em) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hL
  have he := lower_ext σ k c em
  refine ⟨fun s hs => ?_, fun r hr => ?_, fun n hn v => ?_,
    by rw [he.2.1]; exact h4, by rw [(lower_spec σ k c em).1]; exact h5, lower_dom σ k c em h6⟩
  · rcases (lower_conf σ k c em s).1 hs with h | ⟨h, h'⟩
    · exact h1 s h
    · exact hid s h h'
  · rcases lower_confReq σ k c em r hr with h | ⟨rfl, h, h'⟩
    · exact h2 r h
    · rw [reqE_se, hc h h', svc_host_contract]
  · rw [he.1] at hn ⊢; exact (lower_conf σ k c em _).2 (h3 n hn v)

/-- Lemma 2 (blame part): after `lift`, every blame label is consistent
    with provenance, given the label condition. -/
theorem lift_blame_wf {A : List State} {σ : State} {k c m l} (hB : Blame A σ)
    (hlc : LabelCond σ m l) : Blame (lift σ k c m l :: A) (lift σ k c m l) := by
  have he := lift_ext σ k c m l
  have hbl := lift_blame σ k c m l
  have hbr := (lift_spec σ k c m l).2
  generalize lift σ k c m l = σ' at *
  have hsub : ∀ τ ∈ A, τ ∈ σ' :: A := fun τ h => List.mem_cons_of_mem _ h
  have hme : σ' ∈ σ' :: A := List.mem_cons_self _ _
  refine ⟨fun y l' h => ?_, fun r l' h => ?_⟩
  · rcases hbl y l' h with h | ⟨-, hp, rfl⟩ | ⟨-, hp, hr⟩
    · exact (hB.1 y l' h).mono hsub
    · by_cases hs : m.sender = σ.host
      · rw [hlc.1 hs, ← he.2.1]; exact .intro hme (by rw [hp, hs, he.1])
      · rw [hlc.2 hs]; exact .partialDeploy hme hp (by rw [he.1]; exact hs)
    · have := (hB.2 _ l' hr).mono hsub
      rw [reqE_se] at this; exact .seIntro hme hp this
  · rw [hbr] at h; exact (hB.2 r l' h).mono hsub

/-- The enhanced message `lift` sends satisfies the confirmation and
    blame premises of the message rule. -/
theorem enhance_wf {A : List State} {σ : State} {k c m l} (hL : Local C S (lift σ k c m l))
    (hB : Blame A (lift σ k c m l)) :
    (∀ s, m.identified = some s → (enhance σ k c m l).idConf = true →
      C s.host = some s.contract) ∧ MsgBlame A (enhance σ k c m l) k := by
  refine ⟨fun s hs hc => ?_, fun l' h => hB.1 _ l' h, fun s hs l' h => ?_⟩
  · simp only [enhance] at hc; rw [hs] at hc; exact hL.1 s ((getD_false_eq_true _).1 hc)
  · replace hs : m.identified = some s := hs
    simp only [enhance] at h; rw [hs] at h; exact hB.1 s l' h

/-- Lemma 3 (blame part): `lower` keeps every blame label consistent,
    given the message's blame premises. -/
theorem lower_blame_wf {A : List State} {σ : State} {k c em} (hB : Blame A σ)
    (hm : MsgBlame A em k) : Blame (lower σ k c em :: A) (lower σ k c em) := by
  have hsub : ∀ τ ∈ A, τ ∈ lower σ k c em :: A := fun τ h => List.mem_cons_of_mem _ h
  refine ⟨fun y l' h => ?_, fun r l' h => ?_⟩
  · rcases lower_blame σ k c em y l' h with h | ⟨hi, h⟩
    · exact (hB.1 y l' h).mono hsub
    · exact (hm.2 y hi l' h).mono hsub
  · rcases lower_blameReq σ k c em r l' h with h | ⟨rfl, h₂⟩
    · exact (hB.2 r l' h).mono hsub
    · rw [reqE_se]; exact (hm.1 l' h₂).mono hsub

theorem contractFor_conf {σ : State} {m k} (hL : Local C S σ) (h : ContractFor σ m k true) :
    C (svc m k).host = some k := by
  unfold ContractFor at h; unfold svc
  split at h
  · rename_i hk; simp only [hk]
    rcases h with ⟨-, v, hv⟩ | ⟨h, -⟩
    · exact hL.1 _ hv
    · cases h
  · rename_i hk
    have := hL.2.1 _ h.1
    simp only [reqE_se, svc_host_contract] at this
    unfold svc at this; simpa [hk] using this

end Adapter

/-- The six adapter rules of Fig. 2.9, as steps of one adapter state:
    `AStep σ o σ' i e` consumes the enhanced message `i` and emits `e`. -/
inductive AStep : State → Act → State → Option (EnhancedMsg × ContractName) →
    Option (EnhancedMsg × ContractName) → Prop where
  | enhSend {σ k m} : m.sender = σ.host → ContractFor σ m k true →
      AStep σ (.out σ.label) (lift σ k true m σ.label) none (some (enhance σ k true m σ.label, k))
  | unSend {σ k m} : m.sender = σ.host → ContractFor σ m k false →
      AStep σ (.out σ.label) (lower (lift σ k false m σ.label) k false (enhance σ k false m σ.label))
        none none
  | enhRecv {σ k em} : em.raw.dest = σ.host → ContractFor σ em.raw k true →
      AStep σ (.inn σ.label) (lower σ k true em) (some (em, k)) none
  | unRecv {σ k c m} : m.dest = σ.host → m.sender ≠ σ.host → ContractFor σ m k c →
      AStep σ (.inn σ.label)
        (lower (lift σ k false m .unknown) k false (enhance σ k false m .unknown)) none none

theorem AStep.ext {σ o σ' i e} (h : AStep σ o σ' i e) : Ext σ σ' := by
  cases h with
  | enhSend => exact lift_ext ..
  | unSend => exact (lift_ext ..).trans (lower_ext ..)
  | enhRecv => exact lower_ext ..
  | unRecv => exact (lift_ext ..).trans (lower_ext ..)

/-- Lemmas 2–4 together: an adapter step of a well-formed adapter yields
    a well-formed adapter and a well-formed emitted message. -/
theorem AStep.wf {C S A E σ o σ' i e} (h : AStep σ o σ' i e) (hσ : σ ∈ A)
    (hW : WFS C S A E) (hi : ∀ x, i = some x → x ∈ E) :
    Local C S σ' ∧ Blame (σ' :: A) σ' ∧ ∀ x, e = some x → MsgWF C (σ' :: A) x := by
  obtain ⟨hL, hB⟩ := hW.1 σ hσ
  -- Moving from `σ₁ :: A` to `σ₂ :: σ₁ :: A` and back to `σ₂ :: A`.
  have back : ∀ {σ₁ σ₂ : State}, Ext σ₁ σ₂ → ∀ {se l}, BC (σ₂ :: σ₁ :: A) se l →
      BC (σ₂ :: A) se l := fun h₁₂ _ _ hbc => hbc.transport fun τ hτ => by
    rcases List.mem_cons.1 hτ with rfl | hτ
    · exact ⟨τ, List.mem_cons_self _ _, Ext.refl _⟩
    rcases List.mem_cons.1 hτ with rfl | hτ
    · exact ⟨_, List.mem_cons_self _ _, h₁₂⟩
    · exact ⟨τ, List.mem_cons_of_mem _ hτ, Ext.refl _⟩
  have lowerUn : ∀ {σ₁ k em}, Local C S σ₁ → Blame (σ₁ :: A) σ₁ → MsgBlame (σ₁ :: A) em k →
      (∀ s, em.raw.identified = some s → em.idConf = true → C s.host = some s.contract) →
      Local C S (lower σ₁ k false em) ∧ Blame (lower σ₁ k false em :: A) (lower σ₁ k false em) :=
    fun hL₁ hB₁ hm hid => by
      refine ⟨lower_local hL₁ hid (fun h => by cases h), ?_⟩
      have hB₂ := lower_blame_wf (c := false) hB₁ hm
      exact ⟨fun y l h => back (lower_ext ..) (hB₂.1 y l h),
        fun r l h => back (lower_ext ..) (hB₂.2 r l h)⟩
  cases h with
  | @enhSend k m hs hcf =>
    have hk := contractFor_conf hL hcf
    have hL' := lift_local (c := true) (l := σ.label) hL (fun _ => hk)
    have hB' := lift_blame_wf (c := true) (k := k) (m := m) hB ⟨fun _ => rfl, fun h => absurd hs h⟩
    exact ⟨hL', hB', fun x hx => by cases hx; exact ⟨hk, enhance_wf hL' hB'⟩⟩
  | @unSend k m hs hcf =>
    have hL' := lift_local (c := false) (l := σ.label) (k := k) (m := m) hL (fun h => by cases h)
    have hB' := lift_blame_wf (c := false) (k := k) (m := m) hB ⟨fun _ => rfl, fun h => absurd hs h⟩
    have hm := enhance_wf hL' hB'
    exact ⟨(lowerUn hL' hB' hm.2 hm.1).1, (lowerUn hL' hB' hm.2 hm.1).2, fun x hx => by cases hx⟩
  | enhRecv hd hcf =>
    have hm := hW.2 _ (hi _ rfl)
    exact ⟨lower_local hL hm.2.1 (fun _ _ => hm.1), lower_blame_wf hB hm.2.2, fun x hx => by cases hx⟩
  | @unRecv k _ m hd hne hcf =>
    have hL' := lift_local (c := false) (l := .unknown) (k := k) (m := m) hL (fun h => by cases h)
    have hB' := lift_blame_wf (c := false) (k := k) (m := m) hB ⟨fun h => absurd h hne, fun _ => rfl⟩
    have hm := enhance_wf hL' hB'
    exact ⟨(lowerUn hL' hB' hm.2 hm.1).1, (lowerUn hL' hB' hm.2 hm.1).2, fun x hx => by cases hx⟩

/-! ## 7. Congruence and steps, seen from the adapters and messages -/

theorem Dj.congr {α : Type} {xs xs' ys ys' : List α} (hx : ∀ x, x ∈ xs ↔ x ∈ xs')
    (hy : ∀ y, y ∈ ys ↔ y ∈ ys') : Dj xs ys ↔ Dj xs' ys' := by
  simp only [Dj, ← hx, ← hy]

theorem Dj.comm {α : Type} {xs ys : List α} : Dj xs ys ↔ Dj ys xs :=
  ⟨fun h y hy hx => h y hx hy, fun h x hx hy => h x hy hx⟩

theorem Dj.append_left {α : Type} {xs ys zs : List α} : Dj (xs ++ ys) zs ↔ Dj xs zs ∧ Dj ys zs := by
  simp only [Dj, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem Dj.append_right {α : Type} {xs ys zs : List α} : Dj xs (ys ++ zs) ↔ Dj xs ys ∧ Dj xs zs := by
  rw [Dj.comm, Dj.append_left, Dj.comm, @Dj.comm _ zs]

/-- What congruence preserves. -/
def Same (p q : Proc) : Prop :=
  (∀ x, x ∈ names p ↔ x ∈ names q) ∧ (∀ x, x ∈ labels p ↔ x ∈ labels q) ∧
  (∀ σ, σ ∈ adapters p ↔ σ ∈ adapters q) ∧ (∀ e, e ∈ emsgs p ↔ e ∈ emsgs q) ∧
  (Disj p ↔ Disj q) ∧ (Bases p ↔ Bases q) ∧ ∀ a, Raw a p ↔ Raw a q

theorem Cong.same {p q : Proc} (h : Cong p q) : Same p q := by
  induction h with
  | refl => exact ⟨fun _ => .rfl, fun _ => .rfl, fun _ => .rfl, fun _ => .rfl, .rfl, .rfl, fun _ => .rfl⟩
  | symm _ ih =>
    obtain ⟨a, b, c, d, e, f, g⟩ := ih
    exact ⟨fun x => (a x).symm, fun x => (b x).symm, fun x => (c x).symm, fun x => (d x).symm,
      e.symm, f.symm, fun x => (g x).symm⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨a, b, c, d, e, f, g⟩ := ih₁
    obtain ⟨a', b', c', d', e', f', g'⟩ := ih₂
    exact ⟨fun x => (a x).trans (a' x), fun x => (b x).trans (b' x), fun x => (c x).trans (c' x),
      fun x => (d x).trans (d' x), e.trans e', f.trans f', fun x => (g x).trans (g' x)⟩
  | comm p q =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [names, labels, adapters, emsgs, Disj, Bases, Raw, List.mem_append]
    all_goals first
      | exact fun _ => Or.comm | exact fun _ => And.comm
      | exact ⟨fun ⟨a, b, c, d⟩ => ⟨b, a, Dj.comm.1 c, Dj.comm.1 d⟩,
               fun ⟨a, b, c, d⟩ => ⟨b, a, Dj.comm.1 c, Dj.comm.1 d⟩⟩
      | exact And.comm
  | assoc p q r =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [names, labels, adapters, emsgs, Disj, Bases, Raw, List.mem_append,
        Dj.append_left, Dj.append_right]
    all_goals first
      | exact fun _ => or_assoc | exact fun _ => and_assoc | exact and_assoc
      | exact ⟨fun ⟨⟨a, b, c, d⟩, e, ⟨f, g⟩, ⟨h, i⟩⟩ => ⟨a, ⟨b, e, g, i⟩, ⟨c, f⟩, ⟨d, h⟩⟩,
               fun ⟨a, ⟨b, e, g, i⟩, ⟨c, f⟩, ⟨d, h⟩⟩ => ⟨⟨a, b, c, d⟩, e, ⟨f, g⟩, ⟨h, i⟩⟩⟩
  | par _ _ ih₁ ih₂ =>
    obtain ⟨a, b, c, d, e, f, g⟩ := ih₁
    obtain ⟨a', b', c', d', e', f', g'⟩ := ih₂
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [names, labels, adapters, emsgs, Disj, Bases, Raw, List.mem_append]
    · exact fun x => or_congr (a x) (a' x)
    · exact fun x => or_congr (b x) (b' x)
    · exact fun x => or_congr (c x) (c' x)
    · exact fun x => or_congr (d x) (d' x)
    · rw [e, e', Dj.congr a a', Dj.congr b b']
    · rw [f, f']
    · exact fun x => and_congr (g x) (g' x)
  | @mon σ _ _ _ ih =>
    obtain ⟨a, -, -, -, e, -, g⟩ := ih
    refine ⟨fun _ => .rfl, fun _ => .rfl, fun _ => .rfl, fun _ => .rfl, .rfl, ?_, fun _ => .rfl⟩
    simp only [Bases]; rw [g, e, a]

theorem Raw.bases {a : Host} : ∀ {p : Proc}, Raw a p → Bases p
  | black _, _ => trivial
  | msg _, _ => trivial
  | par _ _, ⟨h₁, h₂⟩ => ⟨Raw.bases h₁, Raw.bases h₂⟩

/-- The effect of a step on names, labels, structure, adapters and
    messages: either nobody intercepted a message and the adapters are
    unchanged, or one adapter took an `AStep`. -/
def Effect (p : Proc) (o : Act) (p' : Proc) : Prop :=
  (∀ x, x ∈ names p' ↔ x ∈ names p) ∧ (∀ x, x ∈ labels p' ↔ x ∈ labels p) ∧
  (Disj p → Bases p → Disj p' ∧ Bases p') ∧ (∀ a, Raw a p → Raw a p') ∧
  ((o = .tau ∧ (∀ τ, τ ∈ adapters p' ↔ τ ∈ adapters p) ∧ ∀ e ∈ emsgs p', e ∈ emsgs p) ∨
   ∃ σ σ' i e, σ ∈ adapters p ∧ AStep σ o σ' i e ∧ σ' ∈ adapters p' ∧
    (∀ τ ∈ adapters p', τ = σ' ∨ τ ∈ adapters p) ∧ (∀ τ ∈ adapters p, τ = σ ∨ τ ∈ adapters p') ∧
    (∀ x, i = some x → x ∈ emsgs p) ∧ ∀ x ∈ emsgs p', e = some x ∨ x ∈ emsgs p)

/-- An adapter rule of Fig. 2.9 seen as an effect. -/
theorem Effect.adapter {σ σ' : State} {o i e} {p p' : Proc} (h : AStep σ o σ' i e)
    (hn : ∀ x, x ∈ names p' ↔ x ∈ names p) (hl : ∀ x, x ∈ labels p' ↔ x ∈ labels p)
    (hd : Disj p → Bases p → Disj p' ∧ Bases p') (hr : ∀ a, ¬ Raw a p)
    (ha : adapters p = [σ]) (ha' : adapters p' = [σ'])
    (hi : ∀ x, i = some x → x ∈ emsgs p) (he : ∀ x ∈ emsgs p', e = some x ∨ x ∈ emsgs p) :
    Effect p o p' := by
  refine ⟨hn, hl, hd, fun a h => absurd h (hr a), .inr ⟨σ, σ', i, e, ?_, h, ?_, ?_, ?_, hi, he⟩⟩ <;>
    simp [ha, ha']

theorem Step.effect {p o p'} (h : Step p o p') : Effect p o p' := by
  induction h with
  | send =>
    refine ⟨?_, ?_, ?_, ?_, .inl ⟨rfl, ?_, ?_⟩⟩ <;>
      simp [names, labels, Disj, Bases, Raw, adapters, emsgs, Dj]
  | recv =>
    refine ⟨?_, ?_, ?_, ?_, .inl ⟨rfl, ?_, ?_⟩⟩ <;>
      simp [names, labels, Disj, Bases, Raw, adapters, emsgs, Dj]
  | enhSend hs hcf =>
    refine Effect.adapter (.enhSend hs hcf) ?_ ?_ ?_ ?_ rfl rfl ?_ ?_ <;>
      simp [names, labels, Disj, Bases, Raw, adapters, emsgs, Dj, (lift_ext ..).1, (lift_ext ..).2.1]
  | enhRecv hd hcf =>
    refine Effect.adapter (.enhRecv hd hcf) ?_ ?_ ?_ ?_ rfl rfl ?_ ?_ <;>
      simp [names, labels, Disj, Bases, Raw, adapters, emsgs, Dj, (lower_ext ..).1, (lower_ext ..).2.1]
  | unSend hs hcf =>
    have he := (AStep.unSend hs hcf).ext
    refine Effect.adapter (.unSend hs hcf) ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ <;>
      simp [names, labels, Disj, Bases, Raw, adapters, emsgs, Dj, he.1, he.2.1]
  | unRecv hd hne hcf =>
    have he := (AStep.unRecv hd hne hcf).ext
    refine Effect.adapter (.unRecv hd hne hcf) ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ <;>
      simp [names, labels, Disj, Bases, Raw, adapters, emsgs, Dj, he.1, he.2.1]
  | bySend =>
    refine ⟨?_, ?_, ?_, ?_, .inl ⟨rfl, ?_, ?_⟩⟩ <;>
      simp [names, labels, Disj, Bases, Raw, adapters, emsgs, Dj]
  | byRecv =>
    refine ⟨?_, ?_, ?_, ?_, .inl ⟨rfl, ?_, ?_⟩⟩ <;>
      simp [names, labels, Disj, Bases, Raw, adapters, emsgs, Dj]
  | @ctx p o p' q _ ih =>
    obtain ⟨hn, hl, hd, hr, hx⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [names, hn]
    · simp [labels, hl]
    · rintro ⟨dp, dq, dn, dl⟩ ⟨bp, bq⟩
      obtain ⟨dp', bp'⟩ := hd dp bp
      exact ⟨⟨dp', dq, (Dj.congr hn fun _ => .rfl).2 dn, (Dj.congr hl fun _ => .rfl).2 dl⟩, bp', bq⟩
    · exact fun a ⟨h₁, h₂⟩ => ⟨hr a h₁, h₂⟩
    · rcases hx with ⟨ho, ha, he⟩ | ⟨σ, σ', i, e, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
      · refine .inl ⟨ho, ?_, ?_⟩ <;> simp only [adapters, emsgs, List.mem_append]
        · exact fun τ => or_congr (ha τ) .rfl
        · exact fun x hx => hx.imp (he x) id
      · refine .inr ⟨σ, σ', i, e, ?_, h₂, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [adapters, emsgs, List.mem_append]
        · exact .inl h₁
        · exact .inl h₃
        · exact fun τ hτ => hτ.elim (fun h => (h₄ τ h).imp id .inl) (fun h => .inr (.inr h))
        · exact fun τ hτ => hτ.elim (fun h => (h₅ τ h).imp id .inl) (fun h => .inr (.inr h))
        · exact fun x hx => .inl (h₆ x hx)
        · exact fun x hx => hx.elim (fun h => (h₇ x h).imp id .inl) (fun h => .inr (.inr h))
  | @inMon σ p p' _ ih =>
    obtain ⟨hn, -, hd, hr, -⟩ := ih
    refine ⟨fun _ => .rfl, fun _ => .rfl, fun _ ⟨r, d, n⟩ => ⟨trivial, hr _ r, (hd d r.bases).1,
      (hn _).2 n⟩, fun _ h => h.elim, .inl ⟨rfl, fun _ => .rfl, fun _ h => h⟩⟩
  | cong h₁ _ h₂ ih =>
    obtain ⟨a, b, c, d, e, f, g⟩ := h₁.same
    obtain ⟨a', b', c', d', e', f', g'⟩ := h₂.same
    obtain ⟨hn, hl, hd, hr, hx⟩ := ih
    refine ⟨fun x => (a' x).symm.trans ((hn x).trans (a x).symm),
      fun x => (b' x).symm.trans ((hl x).trans (b x).symm),
      fun hd₀ hb₀ => ?_, fun x h => (g' x).1 (hr x ((g x).1 h)), ?_⟩
    · obtain ⟨d₁, b₁⟩ := hd (e.1 hd₀) (f.1 hb₀); exact ⟨e'.1 d₁, f'.1 b₁⟩
    · rcases hx with ⟨ho, ha, he⟩ | ⟨σ, σ', i, ee, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
      · exact .inl ⟨ho, fun τ => (c' τ).symm.trans ((ha τ).trans (c τ).symm),
          fun x hx => (d x).2 (he x ((d' x).2 hx))⟩
      · refine .inr ⟨σ, σ', i, ee, (c σ).2 h₁, h₂, (c' σ').1 h₃, fun τ hτ => ?_, fun τ hτ => ?_,
          fun x hx => (d x).2 (h₆ x hx), fun x hx => ?_⟩
        · exact (h₄ τ ((c' τ).2 hτ)).imp id (c τ).2
        · exact (h₅ τ ((c τ).1 hτ)).imp id (c' τ).1
        · exact (h₇ x ((d' x).2 hx)).imp id (d x).2

/-! ## 8. Preservation and Correct Blame -/

section Theorems
variable {C : Host → Option ContractName} {S : Spec}

theorem MsgWF.transport {A A' : List State} {e} (h : MsgWF C A e)
    (hA : ∀ τ ∈ A, ∃ τ' ∈ A', Ext τ τ') : MsgWF C A' e :=
  ⟨h.1, h.2.1, fun l hl => (h.2.2.1 l hl).transport hA,
    fun s hs l hl => (h.2.2.2 s hs l hl).transport hA⟩

theorem Blame.transport {A A' : List State} {σ} (h : Blame A σ)
    (hA : ∀ τ ∈ A, ∃ τ' ∈ A', Ext τ τ') : Blame A' σ :=
  ⟨fun s l hl => (h.1 s l hl).transport hA, fun r l hl => (h.2 r l hl).transport hA⟩

theorem mem_labels {σ : State} : ∀ (p : Proc), σ ∈ adapters p → σ.label ∈ labels p
  | mon _ _, h => by simp [adapters] at h; simp [labels, h]
  | par p q, h => by
    simp only [adapters, labels, List.mem_append] at h ⊢
    exact h.imp (mem_labels p) (mem_labels q)
  | black _, h => by simp [adapters] at h
  | msg _, h => by simp [adapters] at h
  | emsg _ _, h => by simp [adapters] at h

/-- Labels identify adapters (from `labels(Q) ∩ labels(R) = ∅`). -/
theorem label_unique {σ τ : State} : ∀ (p : Proc), Disj p → σ ∈ adapters p → τ ∈ adapters p →
    σ.label = τ.label → σ = τ
  | mon _ _, _, h₁, h₂, _ => by simp [adapters] at h₁ h₂; rw [h₁, h₂]
  | par p q, ⟨dp, dq, _, dl⟩, h₁, h₂, hl => by
    simp only [adapters, List.mem_append] at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact label_unique p dp h₁ h₂ hl
    · exact absurd (hl ▸ mem_labels q h₂) (dl _ (mem_labels p h₁))
    · exact absurd (hl ▸ mem_labels q h₁) (dl _ (mem_labels p h₂))
    · exact label_unique q dq h₁ h₂ hl
  | black _, _, h, _, _ => by simp [adapters] at h
  | msg _, _, h, _, _ => by simp [adapters] at h
  | emsg _ _, _, h, _, _ => by simp [adapters] at h

/-- Theorem 14 (Preservation of Well-formedness). -/
theorem preservation {P P' : Proc} {o : Act} (hW : WF C S P) (hs : Step P o P') : WF C S P' := by
  obtain ⟨-, -, hd, -, hx⟩ := hs.effect
  obtain ⟨⟨hA, hE⟩, d, b⟩ := hW
  refine ⟨?_, hd d b⟩
  rcases hx with ⟨-, ha, he⟩ | ⟨σ, σ', i, e, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  · have hm : ∀ τ ∈ adapters P, τ ∈ adapters P' := fun τ h => (ha τ).2 h
    have hT : ∀ τ ∈ adapters P, ∃ τ' ∈ adapters P', Ext τ τ' := fun τ h => ⟨τ, hm τ h, Ext.refl τ⟩
    exact ⟨fun τ h => ⟨(hA τ ((ha τ).1 h)).1, (hA τ ((ha τ).1 h)).2.transport hT⟩,
      fun x h => (hE x (he x h)).transport hT⟩
  · obtain ⟨hL', hB', hM'⟩ := h₂.wf h₁ ⟨hA, hE⟩ h₆
    have hT : ∀ τ ∈ adapters P, ∃ τ' ∈ adapters P', Ext τ τ' := fun τ h =>
      (h₅ τ h).elim (fun h => ⟨σ', h₃, h ▸ h₂.ext⟩) (fun h => ⟨τ, h, Ext.refl τ⟩)
    have hT' : ∀ τ ∈ σ' :: adapters P, ∃ τ' ∈ adapters P', Ext τ τ' := fun τ h =>
      (List.mem_cons.1 h).elim (fun h => ⟨σ', h₃, h ▸ Ext.refl _⟩) (hT τ)
    refine ⟨fun τ h => ?_, fun x h => ?_⟩
    · rcases h₄ τ h with rfl | h
      · exact ⟨hL', hB'.transport hT'⟩
      · exact ⟨(hA τ h).1, (hA τ h).2.transport hT⟩
    · rcases h₇ x h with h | h
      · exact (hM' x h).transport hT'
      · exact (hE x h).transport hT

theorem preservation_steps {P P' : Proc} (hW : WF C S P) (hs : Steps P P') : WF C S P' := by
  induction hs with
  | refl => exact hW
  | step h _ ih => exact ih (preservation hW h)

theorem failEntry_pre {σ : State} {m k l₀ se l} (h : failEntry σ m k l₀ = .pre se l) : l = l₀ := by
  unfold failEntry at h; split at h <;> cases h; rfl

theorem failEntry_post {σ : State} {m k l₀ se H} (h : failEntry σ m k l₀ = .post se H) :
    se = svc m k ∧ H = (σ.blameReq (reqE m k)).getD [] := by
  unfold failEntry at h; split at h <;> cases h; exact ⟨rfl, rfl⟩

/-- Theorem 15 (Correct Blame). If a well-formed process takes a step
    after which the adapter with label `l` has logged a new entry `le`,
    then (1) a pre-condition violation blames `l` when that adapter
    intercepted the message on its way out (case 1a), and `†` when on
    its way in (case 1b); (2) every label blamed for a post-condition
    violation is consistent with provenance in the new process. -/
theorem correctBlame {P₁ P₂ : Proc} {o : Act} {σ₁ σ₂ : State} {le : LogEntry}
    (hW : WF C S P₁) (hs : Step P₁ o P₂) (h₁ : σ₁ ∈ adapters P₁) (h₂ : σ₂ ∈ adapters P₂)
    (hl : σ₂.label = σ₁.label) (he : σ₂.errors = le :: σ₁.errors) :
    (∀ se l, le = .pre se l →
      (o = .out σ₁.label ∧ l = σ₁.label) ∨ (o = .inn σ₁.label ∧ l = .unknown)) ∧
    (∀ se H, le = .post se H → ∀ l ∈ H, BC (adapters P₂) se l) := by
  have hne : ∀ τ : State, τ.errors ≠ le :: τ.errors := fun τ h => by
    have := congrArg List.length h; simp at this; omega
  obtain ⟨-, -, -, -, hx⟩ := hs.effect
  -- An adapter left unchanged cannot have logged anything.
  have stale : σ₂ ∉ adapters P₁ := fun h =>
    hne σ₁ (by rw [← he, label_unique _ hW.2.1 h h₁ hl])
  rcases hx with ⟨-, ha, -⟩ | ⟨σ, σ', i, e, hσ, hA, -, h₄, h₅, -, -⟩
  · exact absurd ((ha σ₂).1 h₂) stale
  obtain rfl := (h₄ σ₂ h₂).resolve_right stale
  have hext := hA.ext
  obtain rfl : σ = σ₁ := label_unique _ hW.2.1 hσ h₁ (hext.2.1.symm.trans hl)
  have hT : ∀ τ ∈ adapters P₁, ∃ τ' ∈ adapters P₂, Ext τ τ' := fun τ h =>
    (h₅ τ h).elim (fun h => ⟨σ₂, h₂, h ▸ hext⟩) (fun h => ⟨τ, h, Ext.refl τ⟩)
  have hB := (hW.1.1 σ hσ).2
  -- The new entry is the failing check of `lift`.
  have post : ∀ {m k l₀ se H}, failEntry σ m k l₀ = .post se H → ∀ l ∈ H, BC (adapters P₂) se l :=
    fun h l hl => by
      obtain ⟨rfl, rfl⟩ := failEntry_post h
      have := (hB.2 _ l hl).transport hT; rwa [reqE_se] at this
  cases hA with
  | @enhSend k m _ _ =>
    rcases lift_errors σ k true m σ.label with h | ⟨h, -⟩
    · exact absurd (h ▸ he) (hne σ)
    rw [he] at h; obtain rfl := (List.cons.inj h).1
    exact ⟨fun _ _ hp => .inl ⟨rfl, failEntry_pre hp⟩, fun _ _ hp => post hp⟩
  | @unSend k m _ _ =>
    rcases lift_errors σ k false m σ.label with h | ⟨h, -⟩
    · rw [(lower_spec ..).2, h] at he; exact absurd he (hne σ)
    rw [← (lower_spec ..).2, he] at h; obtain rfl := (List.cons.inj h).1
    exact ⟨fun _ _ hp => .inl ⟨rfl, failEntry_pre hp⟩, fun _ _ hp => post hp⟩
  | enhRecv =>
    exact absurd ((lower_spec ..).2 ▸ he) (hne σ)
  | @unRecv k _ m _ _ _ =>
    rcases lift_errors σ k false m .unknown with h | ⟨h, -⟩
    · rw [(lower_spec ..).2, h] at he; exact absurd he (hne σ)
    rw [← (lower_spec ..).2, he] at h; obtain rfl := (List.cons.inj h).1
    exact ⟨fun _ _ hp => .inr ⟨rfl, failEntry_pre hp⟩, fun _ _ hp => post hp⟩

/-- Correct Blame holds at every step of every execution that starts
    from a well-formed process. -/
theorem correctBlame_exec {P₀ P₁ P₂ : Proc} {o : Act} {σ₁ σ₂ : State} {le : LogEntry}
    (hW : WF C S P₀) (hex : Steps P₀ P₁) (hs : Step P₁ o P₂) (h₁ : σ₁ ∈ adapters P₁)
    (h₂ : σ₂ ∈ adapters P₂) (hl : σ₂.label = σ₁.label) (he : σ₂.errors = le :: σ₁.errors) :
    (∀ se l, le = .pre se l →
      (o = .out σ₁.label ∧ l = σ₁.label) ∨ (o = .inn σ₁.label ∧ l = .unknown)) ∧
    (∀ se H, le = .post se H → ∀ l ∈ H, BC (adapters P₂) se l) :=
  correctBlame (preservation_steps hW hex) hs h₁ h₂ hl he

end Theorems

/-- Well-formedness is satisfiable with adapters: an adapter with empty
    registries next to an unenhanced service. -/
example (S : Spec) :
    WF (fun _ => none) S
      (par (mon ⟨"a", .ofHost "a", S, fun _ => none, fun _ => none, fun _ => none,
        fun _ => none, fun _ => none, []⟩ (black "a")) (black "b")) := by
  refine ⟨⟨fun σ h => ?_, fun e h => by simp [emsgs] at h⟩, ?_, ?_⟩
  · simp [adapters] at h; subst h
    exact ⟨⟨by simp, by simp, by simp, by simp, rfl, by simp⟩, by simp [Blame], by simp [Blame]⟩
  · simp [Disj, Dj, names, labels]
  · simp [Bases, Raw, Disj, names]
