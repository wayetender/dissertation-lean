/-
  Clio — Cryptographically Secure Information Flow Control on Key-Value
  Stores, in Lean 4
  ========================================================================
  Source: Chapter 4 of Lucas Waye's PhD dissertation
  "Composable Enhancements for Gradual Assurances" (Harvard, June 2017),
  and the standalone paper on which the chapter is based:
  Waye, Buiras, Arden, Russo & Chong,
  "Cryptographically Secure Information Flow Control on Key-Value Stores",
  Proc. ACM CCS 2017, pp. 1893–1907, DOI 10.1145/3133956.3134036,
  arXiv:1708.08895 (https://arxiv.org/pdf/1708.08895).
  Dissertation Ch. 4 is §§4.3–4.7; the paper is §§1–7 plus
  Appendices A (complete definitions) and B (complete theorems/proofs).

  SOURCE RECOVERY. The dissertation PDF (WAYE-DISSERTATION-2017.pdf)
  extracts garbled with every tool tried (pdftotext, PyMuPDF): a custom
  font encoding shifts the glyphs (a +1 Caesar shift on ASCII letters is
  visible in the extracted text). Every definition and theorem below was
  therefore verified against the CCS 2017 / arXiv paper, which extracts
  cleanly and contains the same material (the dissertation chapter is an
  expanded version of it). Nothing below is presented as a verbatim
  quotation of the dissertation.

  What Clio is (paper §1, §4): an information-flow control (IFC) system
  extending LIO with a key-value store. Programs run in the CLIO monad
  with a current label and clearance; `store` puts a labeled value in an
  untrusted store and `fetch` reads one back. Clio transparently maps
  security labels to cryptographic keys: data is encrypted per
  confidentiality category and signed per integrity category (category
  keys, §4.1), serialized with its key and a version number to prevent
  replay, and decrypted/verified on fetch. Labels are DC labels extended
  with an availability component: triples ⟨C, I, A⟩ (App. A.1). The
  store has a level ℓ describing how trusted it is; the adversary may
  read, write and corrupt store entries subject to ℓ.

  What is formalised here (pilot):
  * Part 1 — Formulas (§2, App. A.1): principals, CNF formulas
    (a clause is a disjunction of principals, a formula a conjunction
    of clauses), semantic implication, ∧ as list append, ∨ as the
    pairwise union of clauses, ⊤ = [] and ⊥ = [[]], with the
    evaluation lemmas the rest of the file needs.
  * Part 2 — Labels (App. A.1): the triple lattice ⟨C, I, A⟩ with
    can-flow-to ⊑, join ⊔, meet ⊓, trust order ⪯, and the lub/glb
    lemmas; the strict order ⋨ and the two readings of it (see
    BUG HUNT below).
  * Part 3 — Keystores (App. A.8): min(P) / max(P), Start(P),
    Clr(P), authorityOf(P), and `start_le_clearance` — which needs
    the side condition that P has a private key (see BUG HUNT).
  * Part 4 — Configurations and steps (§3, Fig. 4, App. A.4/A.6):
    the label-level abstraction of the LIO rules that move the
    current label (unlabel joins, toLabeled/reset restores a
    previously held label, everything else leaves it alone), the
    store rule (with its two premises lcur ⊑ l1 and lcur ⊑ ℓ) and
    the ideal adversary put (I(ℓ) ⊑I I(l1)), over a configuration
    that records its history of current labels and of stored labels.
  * Part 5 — The floor invariant and Lemma B.9 (Starting Label is
    a Floor): the current label's integrity never becomes strictly
    more trustworthy than the starting label's — proved in the
    corrected (logical-equivalence) reading, and DISPROVED in the
    literal syntactic reading by an explicit counterexample.
  * Part 6 — The deterministic core of Theorem 5.4 / Theorem B.11
    (Leveraged Forgery): a computation starting from Start(P0),
    where P0 lacks p's private key, never stores a value whose
    integrity implies p (`no_forged_store`).
  * Part 7 — Abstract cryptography (§4.1, App. A.7): a `Crypto`
    structure (encryption/decryption, signing/verification, with
    correctness and wrong-key failure as explicit fields), layered
    encryption over a formula's categories and concatenated
    signatures, with the round-trip theorem
    `deserialize_serialize`, and a toy instance showing the
    structure is satisfiable.

  What is deliberately NOT formalised (not hidden):
  * Theorem 5.3 (CTA Security) and the full Theorem 5.4 / B.11
    are computational cryptographic games: non-uniform ppt
    adversaries, distributions over interaction sequences,
    negligible functions, CPA security and existential forgery
    under chosen-message attack. Core Lean 4 has no probability
    theory, and building a computational-cryptography framework
    is a project of its own; the pilot formalises the deterministic
    language-level core that those theorems rest on (the floor
    invariant and the store-label bound), and states the remaining
    cryptographic step — an adversary cannot forge a valid
    signature for a principal whose private key it lacks — as an
    explicit assumption in the README, not as a theorem.
  * Low equivalence (App. A.5) and its preservation (Lemma B.6):
    these need the full LIO term language; the pilot abstracts
    terms away and keeps only the label effects of the rules.
  * The real (probabilistic) store semantics (Fig. 6–7, App. A.8):
    distributions over interaction sequences, the version map's
    increment rule and the fetch replay/missing cases are modelled
    only through the label-level store/fetch rules of Part 4.
  * §6 implementation and case study: not theorems, not formalised.

  BUG HUNT — READ THIS. The user warned that the statements were
  human-checked and complex, so a statement might be buggy. Two
  findings, both verified in Lean below (not merely suspected):
  (1) Lemma B.9 (Starting Label is a Floor, App. B.4) as literally
      stated is FALSE under the syntactic reading of its strict order.
      The paper defines I ⋨I I′ as I ⊑I I′ ∧ I ≠ I′ (App. A.1), with
      formulas as CNF lists. Take P0 with principals p, q, both with
      private keys, so I(Start(P0)) = [[p],[q]] (p ∧ q). A computation
      may label a value with integrity [[p],[q]], store it, fetch it
      and unlabel it; the new current integrity is
      [[p],[q]] ∨ [[p],[q]] = [[p,p],[p,q],[q,p],[q,q]] (pairwise
      clause union), which is *syntactically* different from [[p],[q]]
      but semantically implies it — so the current integrity IS
      strictly more trustworthy than the starting integrity in the
      syntactic sense, contradicting the lemma. This is proved below
      as `starting_label_floor_syn_false`: an explicit reachable
      trace and a `decide`-checked list inequality. The lemma is TRUE
      under the reading the paper evidently intends — formulas
      compared up to logical equivalence (equivalently, canonical
      CNF) — proved below as `starting_label_floor`, where the
      strict order is `strictImp A B := imp A B ∧ ¬ imp B A`. The
      paper never states which equality ⋨ uses; its proof sketch
      ("in Unlabel, the current label is joined ..., so the flows
      relation ... is preserved") implicitly assumes the equivalence
      reading. The corrected statement is proved; the original is
      kept in the file as the (disproved) `strictSyn` version.
  (2) Start(P) ⊑ Clr(P) needs a side condition the paper never
      states. With P containing a principal but no private key at
      all, max(P) = ⊤ and min(P) = that principal, so ⊤ ⇒ min(P)
      fails and Start(P) ⋢ Clr(P) — the starting configuration
      ⟨Start(P), Clr(P) | t⟩ would not even satisfy lcur ⊑ lclr.
      Proved below as `start_le_clearance` under the hypothesis
      `∃ q, q ∈ privPrins P` (and `start_not_le_clearance_of_no_priv`
      shows the hypothesis is necessary). In the paper's games the
      keystore always contains freshly generated private keys, so
      this never bites there; it is a missing side condition, not a
      refuted theorem.

  MODELLING DECISIONS.
  * Formulas are concrete CNF (Principal := String, a clause is
    `List Principal`, a formula is `List Clause`), with semantic
    implication (∀ assignments). This matches App. A.1 ("formulas
    of principals in conjunctive normal form") and is what makes
    the atom lemma in Part 6 provable (a conjunction of distinct
    principals does not imply a principal outside it).
  * Cryptographic correctness/wrong-key behaviour is carried by a
    `Crypto` structure's fields (Part 7), never by Lean `axiom`s.
  * Terms are abstracted away: Part 4 models only the label
    effects of the LIO/store rules. The step relation is therefore
    a sound abstraction of the paper's rules in the label dimension
    — every rule's label premises and label effects are reproduced
    exactly — but it does not model evaluation of terms.

  No `sorry` anywhere in this file: `lean Clio.lean` must succeed.
-/

/- ============================================================================
   Part 1 — Formulas: CNF over principals, semantic implication
   (§2, App. A.1: "formulas of principals in conjunctive normal form")
   ============================================================================ -/

/-- A principal is identified by name. -/
abbrev Principal := String

/-- A clause is a disjunction of principals. -/
abbrev Clause := List Principal

/-- A CNF formula is a conjunction of clauses. -/
abbrev CNF := List Clause

/-- A clause is true under an assignment iff some principal in it is. -/
def evalClause (v : Principal → Bool) (cl : Clause) : Bool := cl.any v

/-- A CNF formula is true iff every clause in it is. -/
def evalCNF (v : Principal → Bool) (F : CNF) : Bool := F.all (evalClause v)

/-- Semantic implication: every assignment making `F` true makes `G` true. -/
def imp (F G : CNF) : Prop := ∀ v, evalCNF v F = true → evalCNF v G = true

/-- Conjunction of CNF formulas is list append. -/
def cand (F G : CNF) : CNF := F ++ G

/-- Disjunction of CNF formulas is the pairwise union of clauses. -/
def cor (F G : CNF) : CNF := F.bind fun cl => G.map fun dl => cl ++ dl

/-- ⊤ as a CNF formula: the empty conjunction. -/
def ctop : CNF := []

/-- ⊥ as a CNF formula: the single empty clause. -/
def cbot : CNF := [[]]

theorem evalClause_append (v : Principal → Bool) (cl dl : Clause) :
    evalClause v (cl ++ dl) = (evalClause v cl || evalClause v dl) := by
  unfold evalClause
  induction cl with
  | nil => simp
  | cons a cl ih => simp [List.any_cons, ih, Bool.or_assoc]

theorem evalClause_singleton (v : Principal → Bool) (p : Principal) :
    evalClause v [p] = v p := by simp [evalClause]

theorem evalCNF_cand (v : Principal → Bool) (F G : CNF) :
    evalCNF v (cand F G) = (evalCNF v F && evalCNF v G) := by
  unfold evalCNF cand
  induction F with
  | nil => simp
  | cons cl F ih => simp [List.all_cons, ih, Bool.and_assoc]

theorem evalCNF_top (v : Principal → Bool) : evalCNF v ctop = true := rfl

theorem evalCNF_bot (v : Principal → Bool) : evalCNF v cbot = false := rfl

theorem evalCNF_eq_true (v : Principal → Bool) (F : CNF) :
    evalCNF v F = true ↔ ∀ cl ∈ F, evalClause v cl = true :=
  List.all_eq_true

/-- If a formula is false, some clause in it is false. -/
theorem evalCNF_eq_false (v : Principal → Bool) (F : CNF) :
    evalCNF v F = false → ∃ cl ∈ F, evalClause v cl = false := by
  induction F with
  | nil => intro h; simp [evalCNF] at h
  | cons cl F ih =>
      intro h
      simp only [evalCNF, List.all_cons] at h
      by_cases hc : evalClause v cl = true
      · have hF : evalCNF v F = false := by
          rw [hc] at h; simpa using h
        obtain ⟨cl', hmem, hfalse⟩ := ih hF
        exact ⟨cl', List.mem_cons_of_mem _ hmem, hfalse⟩
      · have hcl : evalClause v cl = false := by
          cases hclv : evalClause v cl with
          | true => exact absurd hclv hc
          | false => rfl
        exact ⟨cl, List.mem_cons_self _ _, hcl⟩

/-- A clause of the disjunction is a union of a clause from each side. -/
theorem mem_cor {cl dl : Clause} {F G : CNF}
    (hcl : cl ∈ F) (hdl : dl ∈ G) : cl ++ dl ∈ cor F G := by
  unfold cor
  rw [List.mem_bind]
  exact ⟨cl, hcl, by rw [List.mem_map]; exact ⟨dl, hdl, rfl⟩⟩

/-- If the left side of a disjunction is true, so is the disjunction. -/
theorem evalCNF_cor_of_left (v : Principal → Bool) {F G : CNF}
    (hF : evalCNF v F = true) : evalCNF v (cor F G) = true := by
  rw [evalCNF_eq_true] at hF ⊢
  intro cl hcl
  unfold cor at hcl
  rw [List.mem_bind] at hcl
  obtain ⟨a, ha, hmem⟩ := hcl
  rw [List.mem_map] at hmem
  obtain ⟨b, -, hEq⟩ := hmem
  rw [← hEq, evalClause_append, hF a ha]
  simp

/-- If the right side of a disjunction is true, so is the disjunction. -/
theorem evalCNF_cor_of_right (v : Principal → Bool) {F G : CNF}
    (hG : evalCNF v G = true) : evalCNF v (cor F G) = true := by
  rw [evalCNF_eq_true] at hG ⊢
  intro cl hcl
  unfold cor at hcl
  rw [List.mem_bind] at hcl
  obtain ⟨a, -, hmem⟩ := hcl
  rw [List.mem_map] at hmem
  obtain ⟨b, hb, hEq⟩ := hmem
  rw [← hEq, evalClause_append, hG b hb]
  simp

/-- If a disjunction is false, both sides are false. -/
theorem evalCNF_cor_false_of (v : Principal → Bool) {F G : CNF}
    (hF : evalCNF v F = false) (hG : evalCNF v G = false) :
    evalCNF v (cor F G) = false := by
  obtain ⟨a, ha, hfa⟩ := evalCNF_eq_false v F hF
  obtain ⟨b, hb, hfb⟩ := evalCNF_eq_false v G hG
  have hmem : a ++ b ∈ cor F G := mem_cor ha hb
  have hfalse : evalClause v (a ++ b) = false := by
    rw [evalClause_append, hfa, hfb]; rfl
  by_cases h : evalCNF v (cor F G) = true
  · rw [evalCNF_eq_true] at h
    rw [h _ hmem] at hfalse
    exact absurd hfalse (by simp)
  · cases hcor : evalCNF v (cor F G) with
    | true => exact absurd hcor h
    | false => rfl

/-- Evaluation of a disjunction is the disjunction of the evaluations. -/
theorem evalCNF_cor (v : Principal → Bool) (F G : CNF) :
    evalCNF v (cor F G) = (evalCNF v F || evalCNF v G) := by
  cases hF : evalCNF v F with
  | true =>
      rw [evalCNF_cor_of_left v hF]; simp
  | false =>
      cases hG : evalCNF v G with
      | true =>
          rw [evalCNF_cor_of_right v hG]; simp
      | false =>
          rw [evalCNF_cor_false_of v hF hG]; simp

theorem imp_refl (F : CNF) : imp F F := fun _ h => h

theorem imp_trans {F G H : CNF} (hFG : imp F G) (hGH : imp G H) :
    imp F H := fun v hF => hGH v (hFG v hF)

theorem imp_or_left (F G : CNF) : imp F (cor F G) :=
  fun v hF => evalCNF_cor_of_left v hF

theorem imp_or_right (F G : CNF) : imp G (cor F G) :=
  fun v hG => evalCNF_cor_of_right v hG

theorem imp_and_left (F G : CNF) : imp (cand F G) F := by
  intro v h
  rw [evalCNF_cand, Bool.and_eq_true] at h
  exact h.1

theorem imp_and_right (F G : CNF) : imp (cand F G) G := by
  intro v h
  rw [evalCNF_cand, Bool.and_eq_true] at h
  exact h.2

theorem imp_cand_intro {F G H : CNF} (hFG : imp F G) (hFH : imp F H) :
    imp F (cand G H) := by
  intro v hF
  rw [evalCNF_cand, Bool.and_eq_true]
  exact ⟨hFG v hF, hFH v hF⟩

theorem imp_cor_elim {F G H : CNF} (hFH : imp F H) (hGH : imp G H) :
    imp (cor F G) H := by
  intro v h
  rw [evalCNF_cor] at h
  cases h' : evalCNF v F with
  | true => exact hFH v h'
  | false =>
      have hG : evalCNF v G = true := by
        cases hG' : evalCNF v G with
        | true => rfl
        | false => rw [h', hG'] at h; exact absurd h (by simp)
      exact hGH v hG

theorem imp_top (F : CNF) : imp F ctop := fun _ _ => evalCNF_top _

theorem imp_bot (F : CNF) : imp cbot F := by
  intro v h
  rw [evalCNF_bot] at h
  exact absurd h (by simp)

/- ============================================================================
   Part 2 — Labels: DC labels with an availability component (App. A.1)
   A label is a triple ⟨C, I, A⟩ of CNF formulas.
   ============================================================================ -/

/-- A DC label with confidentiality, integrity and availability components. -/
structure Label where
  C : CNF
  I : CNF
  A : CNF

/-- Confidentiality order: C ⊑C C′ iff C′ ⇒ C (more secret = stronger). -/
def confLe (C C' : CNF) : Prop := imp C' C

/-- Integrity order: I ⊑I I′ iff I ⇒ I′ (more trustworthy = stronger). -/
def intLe (I I' : CNF) : Prop := imp I I'

/-- Availability order: A ⊑A A′ iff A ⇒ A′. -/
def availLe (A A' : CNF) : Prop := imp A A'

/-- Can-flow-to on labels, componentwise (App. A.1). -/
def labelLe (l l' : Label) : Prop :=
  confLe l.C l'.C ∧ intLe l.I l'.I ∧ availLe l.A l'.A

/-- Join of labels: C-join is ∧, I-join and A-join are ∨ (App. A.1). -/
def labelJoin (l l' : Label) : Label :=
  ⟨cand l.C l'.C, cor l.I l'.I, cor l.A l'.A⟩

/-- Meet of labels: C-meet is ∨, I-meet and A-meet are ∧ (App. A.1). -/
def labelMeet (l l' : Label) : Label :=
  ⟨cor l.C l'.C, cand l.I l'.I, cand l.A l'.A⟩

/-- Trust order ⪯: at least as trustworthy as (App. A.1). -/
def trustLe (l l' : Label) : Prop :=
  confLe l.C l'.C ∧ intLe l'.I l.I ∧ availLe l'.A l.A

/-- ⊥ = ⟨True, False, False⟩. -/
def labelBot : Label := ⟨ctop, cbot, cbot⟩

/-- ⊤ = ⟨False, True, True⟩. -/
def labelTop : Label := ⟨cbot, ctop, ctop⟩

theorem labelLe_refl (l : Label) : labelLe l l :=
  ⟨imp_refl _, imp_refl _, imp_refl _⟩

theorem labelLe_trans {l l' l'' : Label}
    (h1 : labelLe l l') (h2 : labelLe l' l'') : labelLe l l'' :=
  ⟨imp_trans h2.1 h1.1, imp_trans h1.2.1 h2.2.1, imp_trans h1.2.2 h2.2.2⟩

theorem labelJoin_lub {l l' l'' : Label}
    (h1 : labelLe l l'') (h2 : labelLe l' l'') :
    labelLe (labelJoin l l') l'' :=
  ⟨imp_cand_intro h1.1 h2.1, imp_cor_elim h1.2.1 h2.2.1,
   imp_cor_elim h1.2.2 h2.2.2⟩

theorem labelMeet_glb {l l' l'' : Label}
    (h1 : labelLe l'' l) (h2 : labelLe l'' l') :
    labelLe l'' (labelMeet l l') :=
  ⟨imp_cor_elim h1.1 h2.1, imp_cand_intro h1.2.1 h2.2.1,
   imp_cand_intro h1.2.2 h2.2.2⟩

theorem labelLe_join_left (l l' : Label) : labelLe l (labelJoin l l') :=
  ⟨imp_and_left _ _, imp_or_left _ _, imp_or_left _ _⟩

theorem labelLe_join_right (l l' : Label) : labelLe l' (labelJoin l l') :=
  ⟨imp_and_right _ _, imp_or_right _ _, imp_or_right _ _⟩

theorem labelMeet_le_left (l l' : Label) : labelLe (labelMeet l l') l :=
  ⟨imp_or_left _ _, imp_and_left _ _, imp_and_left _ _⟩

theorem labelMeet_le_right (l l' : Label) : labelLe (labelMeet l l') l' :=
  ⟨imp_or_right _ _, imp_and_right _ _, imp_and_right _ _⟩

theorem labelBot_le (l : Label) : labelLe labelBot l :=
  ⟨imp_top _, imp_bot _, imp_bot _⟩

theorem labelLe_top (l : Label) : labelLe l labelTop :=
  ⟨imp_bot _, imp_top _, imp_top _⟩

theorem trustLe_refl (l : Label) : trustLe l l :=
  ⟨imp_refl _, imp_refl _, imp_refl _⟩

/-- Strict implication, logical-equivalence reading: A strictly implies B
    when A implies B but B does not imply A back. This is the reading of
    the paper's ⋨ under which Lemma B.9 is true (see BUG HUNT). -/
def strictImp (A B : CNF) : Prop := imp A B ∧ ¬ imp B A

/-- Strict implication, syntactic reading: A implies B and the CNF lists
    differ. Lemma B.9 is FALSE under this reading (see
    `starting_label_floor_syn_false`). -/
def strictSyn (A B : CNF) : Prop := imp A B ∧ A ≠ B

/- ============================================================================
   Part 3 — Keystores (App. A.8)
   A keystore maps a principal to its public key and its private key, if
   known (⊥). min(P) is the disjunction of all principals in the domain;
   max(P) is the conjunction of the principals whose private key is known.
   ============================================================================ -/

/-- A keystore: a list of (principal, private key if known) entries. -/
abbrev Keystore := List (Principal × Option String)

/-- All principals in the keystore's domain. -/
def domPrins (P : Keystore) : List Principal := P.map Prod.fst

/-- Principals whose private key the keystore holds. -/
def privPrins (P : Keystore) : List Principal :=
  (P.filter (fun e => e.2.isSome)).map Prod.fst

/-- `p` has a private key in `P`. -/
def hasPriv (P : Keystore) (p : Principal) : Prop := p ∈ privPrins P

theorem hasPriv_iff (P : Keystore) (p : Principal) :
    hasPriv P p ↔ ∃ k, (p, some k) ∈ P := by
  constructor
  · intro h
    unfold hasPriv privPrins at h
    rw [List.mem_map] at h
    obtain ⟨e, he, hfst⟩ := h
    rw [List.mem_filter] at he
    obtain ⟨heP, heSome⟩ := he
    cases he2 : e.2 with
    | none => simp [he2] at heSome
    | some k =>
        have : e = (p, some k) := by
          cases e with
          | mk a b =>
              simp only [Prod.mk.injEq] at hfst ⊢
              exact ⟨hfst, he2⟩
        rw [this] at heP
        exact ⟨k, heP⟩
  · intro h
    obtain ⟨k, hk⟩ := h
    unfold hasPriv privPrins
    rw [List.mem_map]
    exact ⟨(p, some k), by rw [List.mem_filter]; exact ⟨hk, rfl⟩, rfl⟩

/-- min(P): the disjunction of all principals in the domain. -/
def minFormula (P : Keystore) : CNF := [domPrins P]

/-- max(P): the conjunction of the principals with private keys. -/
def maxFormula (P : Keystore) : CNF := (privPrins P).map fun p => [p]

/-- Start(P) = ⟨min(P), max(P), max(P)⟩ (App. A.8). -/
def startLabel (P : Keystore) : Label :=
  ⟨minFormula P, maxFormula P, maxFormula P⟩

/-- Clr(P) = ⟨max(P), min(P), min(P)⟩ (App. A.8). -/
def clearanceLabel (P : Keystore) : Label :=
  ⟨maxFormula P, minFormula P, minFormula P⟩

/-- authorityOf(P) = ⟨max(P), max(P), max(P)⟩ (App. A.8). -/
def authorityLabel (P : Keystore) : Label :=
  ⟨maxFormula P, maxFormula P, maxFormula P⟩

theorem privPrins_subset_dom (P : Keystore) :
    ∀ q ∈ privPrins P, q ∈ domPrins P := by
  intro q hq
  unfold privPrins at hq
  rw [List.mem_map] at hq
  obtain ⟨e, he, hfst⟩ := hq
  rw [List.mem_filter] at he
  unfold domPrins
  rw [List.mem_map]
  exact ⟨e, he.1, hfst⟩

theorem evalCNF_maxFormula (v : Principal → Bool) (P : Keystore) :
    evalCNF v (maxFormula P) = true ↔ ∀ q ∈ privPrins P, v q = true := by
  unfold maxFormula
  rw [evalCNF_eq_true]
  constructor
  · intro h q hq
    have hcl := h [q] (by rw [List.mem_map]; exact ⟨q, hq, rfl⟩)
    rwa [evalClause_singleton] at hcl
  · intro h cl hcl
    rw [List.mem_map] at hcl
    obtain ⟨q, hq, hEq⟩ := hcl
    rw [← hEq, evalClause_singleton]
    exact h q hq

theorem any_const_false (cl : Clause) :
    cl.any (fun _ => false) = false := by
  induction cl with
  | nil => rfl
  | cons _ cl ih => simp [List.any_cons, ih]

theorem evalClause_const_false (cl : Clause) :
    evalClause (fun _ => false) cl = false := any_const_false cl

/-- max(P) ⇒ min(P), provided P holds at least one private key. -/
theorem max_imp_min (P : Keystore) (h : ∃ q, q ∈ privPrins P) :
    imp (maxFormula P) (minFormula P) := by
  obtain ⟨q0, hq0⟩ := h
  intro v hmax
  have hq0v : v q0 = true := by
    rw [evalCNF_maxFormula] at hmax
    exact hmax q0 hq0
  have hdom : q0 ∈ domPrins P := privPrins_subset_dom P q0 hq0
  show evalCNF v [domPrins P] = true
  rw [evalCNF_eq_true]
  intro cl hcl
  have hEq : cl = domPrins P := List.mem_singleton.mp hcl
  rw [hEq]
  show (domPrins P).any v = true
  rw [List.any_eq_true]
  exact ⟨q0, hdom, hq0v⟩

/-- Start(P) ⊑ Clr(P), provided P holds at least one private key.
    The side condition is needed: see `start_not_le_clearance_of_no_priv`. -/
theorem start_le_clearance (P : Keystore) (h : ∃ q, q ∈ privPrins P) :
    labelLe (startLabel P) (clearanceLabel P) :=
  ⟨max_imp_min P h, max_imp_min P h, max_imp_min P h⟩

/-- Without any private key, Start(P) ⋢ Clr(P): max(P) is ⊤ while
    min(P) is not a tautology, so the starting configuration would not
    even satisfy lcur ⊑ lclr. The paper never states this side
    condition (see BUG HUNT, finding (2)). -/
theorem start_not_le_clearance_of_no_priv (P : Keystore)
    (h : privPrins P = []) : ¬ labelLe (startLabel P) (clearanceLabel P) := by
  intro hle
  have hC : imp (maxFormula P) (minFormula P) := hle.1
  have hmax : evalCNF (fun _ => false) (maxFormula P) = true := by
    show evalCNF (fun _ => false) ((privPrins P).map fun p => [p]) = true
    rw [h]
    rfl
  have hmin : evalCNF (fun _ => false) (minFormula P) = true := hC _ hmax
  have hcl : evalClause (fun _ => false) (domPrins P) = true := by
    have hmin' : evalCNF (fun _ => false) [domPrins P] = true := hmin
    rw [evalCNF_eq_true] at hmin'
    exact hmin' _ (by simp)
  rw [evalClause_const_false] at hcl
  exact Bool.noConfusion hcl

/- ============================================================================
   Part 4 — Configurations, steps, reachability
   (§3, Fig. 4, App. A.4/A.6: the label-level content of the LIO and
   store rules. Terms are abstracted away; each step records exactly the
   label premises and label effects of the corresponding paper rule.)
   ============================================================================ -/

/-- A configuration: the current label, the clearance, the history of
    labels the computation has held (for toLabeled / reset), and the
    labels of values ever stored. -/
structure Config where
  lcur : Label
  lclr : Label
  hist : List Label
  stored : List Label

/-- The label-level step relation, for a computation over keystore `P0`.
    The store level is ℓ = authorityOf(P0) (paper §5, CTA game setup:
    "ℓ = authorityOf(P0)"). -/
inductive Step (P0 : Keystore) : Config → Config → Prop
  /-- Unlabel (App. A.4): lcur ⊔ l, provided it stays below the clearance. -/
  | unlabel {c : Config} {l : Label} (h : labelLe (labelJoin c.lcur l) c.lclr) :
      Step P0 c ⟨labelJoin c.lcur l, c.lclr, labelJoin c.lcur l :: c.hist, c.stored⟩
  /-- toLabeled / reset (App. A.4): restore any previously held label. -/
  | reset {c : Config} {l0 : Label} (h : l0 ∈ c.hist) :
      Step P0 c ⟨l0, c.lclr, c.hist, c.stored⟩
  /-- Any other computation step (label, bind, toLabeled's inner run,
      etc.): the current label does not move. -/
  | noop {c : Config} :
      Step P0 c ⟨c.lcur, c.lclr, c.lcur :: c.hist, c.stored⟩
  /-- lowerClearance (App. A.4): the clearance drops to any label at or
      above the current label. -/
  | lowerClearance {c : Config} {lclr' : Label}
      (h : labelLe c.lcur lclr') :
      Step P0 c ⟨c.lcur, lclr', c.hist, c.stored⟩
  /-- Store (Fig. 4): a value labeled l1 is stored when lcur ⊑ l1 and
      lcur ⊑ ℓ = authorityOf(P0). -/
  | store {c : Config} {l1 : Label} (h1 : labelLe c.lcur l1)
      (h2 : labelLe c.lcur (authorityLabel P0)) :
      Step P0 c ⟨c.lcur, c.lclr, c.hist, l1 :: c.stored⟩
  /-- Adversary put, ideal semantics (Fig. 5, §3.1): the adversary
      stores a value labeled l1 when I(ℓ) ⊑I I(l1); with
      ℓ = authorityOf(P0) this is max(P0) ⇒ I(l1) — the adversary
      cannot lower a stored value's integrity below the keystore's
      authority. -/
  | advPut {c : Config} {l1 : Label}
      (h : imp (maxFormula P0) l1.I) :
      Step P0 c ⟨c.lcur, c.lclr, c.hist, l1 :: c.stored⟩

/-- Reachability: the reflexive-transitive closure of `Step`. -/
inductive Reach (P0 : Keystore) : Config → Config → Prop
  | refl {c : Config} : Reach P0 c c
  | step {c c' c'' : Config} (h1 : Step P0 c c') (h2 : Reach P0 c' c'') :
      Reach P0 c c''

/-- The starting configuration of a computation over keystore `P0`. -/
def startConfig (P0 : Keystore) : Config :=
  ⟨startLabel P0, clearanceLabel P0, [startLabel P0], []⟩

/-- The floor invariant: the starting integrity is at least as
    trustworthy as every integrity the computation ever reaches —
    the current label's, every label in its history, and every label
    it ever stored. -/
def Inv (P0 : Keystore) (c : Config) : Prop :=
  imp (maxFormula P0) c.lcur.I ∧
  (∀ l ∈ c.hist, imp (maxFormula P0) l.I) ∧
  (∀ l ∈ c.stored, imp (maxFormula P0) l.I)

/-- The invariant holds at the start: every component of the starting
    label's integrity is max(P0) itself. -/
theorem inv_start (P0 : Keystore) : Inv P0 (startConfig P0) := by
  refine ⟨imp_refl _, ?_, ?_⟩
  · intro l hl
    have : l = startLabel P0 := List.mem_singleton.mp hl
    rw [this]
    exact imp_refl _
  · intro l hl
    exact absurd hl (List.not_mem_nil l)

/-- One step preserves the invariant. The `unlabel` case is the
    interesting one: the new integrity is `I(lcur) ∨ I(l)`, and the
    left disjunct is already implied by max(P0), so the disjunction
    is too. -/
theorem inv_step {P0 : Keystore} {c c' : Config}
    (hInv : Inv P0 c) (hStep : Step P0 c c') : Inv P0 c' := by
  obtain ⟨hcur, hhist, hstored⟩ := hInv
  cases hStep with
  | unlabel h =>
      refine ⟨?_, ?_, hstored⟩
      · exact imp_trans hcur (imp_or_left _ _)
      · intro l hl
        cases hl with
        | head => exact imp_trans hcur (imp_or_left _ _)
        | tail _ hmem => exact hhist l hmem
  | reset h =>
      exact ⟨hhist _ h, hhist, hstored⟩
  | noop =>
      refine ⟨hcur, ?_, hstored⟩
      intro l hl
      cases hl with
      | head => exact hcur
      | tail _ hmem => exact hhist l hmem
  | lowerClearance h =>
      exact ⟨hcur, hhist, hstored⟩
  | store h1 h2 =>
      refine ⟨hcur, hhist, ?_⟩
      intro l hl
      cases hl with
      | head => exact imp_trans hcur h1.2.1
      | tail _ hmem => exact hstored l hmem
  | advPut h =>
      refine ⟨hcur, hhist, ?_⟩
      intro l hl
      cases hl with
      | head => exact h
      | tail _ hmem => exact hstored l hmem

/-- The invariant holds at every reachable configuration. -/
theorem inv_reachable {P0 : Keystore} {c c' : Config}
    (h : Reach P0 c c') (hInv : Inv P0 c) : Inv P0 c' := by
  induction h with
  | refl => exact hInv
  | step hStep _ ih => exact ih (inv_step hInv hStep)

/-- Corollary: the floor bound for the current label, from any start. -/
theorem floor_reachable {P0 : Keystore} {c c' : Config}
    (h : Reach P0 c c') (hInv : Inv P0 c) :
    imp (maxFormula P0) c'.lcur.I :=
  (inv_reachable h hInv).1

/- ============================================================================
   Part 5 — Lemma B.9 (Starting Label is a Floor), and the bug hunt
   Paper (App. B.4): "Let c0 = ⟨Start(P0), Clr(P0) | t⟩ ... and let
   ci = ⟨PC(ci), Clr(P0) | ti⟩ be a configuration reached after j low
   steps. Then the probability that I(PC(ci)) ⋨I I(Start(P0)) is 0."
   Here ⋨ is the paper's strict order (App. A.1):
   I ⋨I I′ ⟺ I ⊑I I′ ∧ I ≠ I′.
   ============================================================================ -/

/-- Lemma B.9, corrected reading: the current label's integrity never
    strictly implies the starting integrity, where "strictly" means
    "implies but is not implied back" (logical equivalence). The
    probability in the paper's statement is 0 because the event is
    impossible. -/
theorem starting_label_floor {P0 : Keystore} {c' : Config}
    (h : Reach P0 (startConfig P0) c') :
    ¬ strictImp c'.lcur.I (maxFormula P0) := by
  intro hstrict
  obtain ⟨_, hnot⟩ := hstrict
  have hfloor : imp (maxFormula P0) c'.lcur.I :=
    floor_reachable h (inv_start P0)
  exact hnot hfloor

/-- The keystore of the counterexample: principals p and q, both with
    private keys. -/
def counterP0 : Keystore := [("p", some "kp"), ("q", some "kq")]

theorem counterP0_priv : privPrins counterP0 = ["p", "q"] := rfl

theorem counterP0_max : maxFormula counterP0 = [["p"], ["q"]] := rfl

theorem counterP0_min : minFormula counterP0 = [["p", "q"]] := rfl

/-- The counterexample: with P0 having principals p and q, both with
    private keys, I(Start(P0)) = p ∧ q. The computation unlabels a
    value labeled with the starting label itself; the new current
    integrity is (p ∧ q) ∨ (p ∧ q), which as a CNF list is
    [[p,p],[p,q],[q,p],[q,q]] — semantically p ∧ q, but syntactically
    a different list, so the current integrity IS strictly more
    trustworthy than the starting integrity under the syntactic
    reading of ⋨. This is a one-step trace. -/
theorem starting_label_floor_syn_false :
    ∃ (P0 : Keystore) (c' : Config),
      Reach P0 (startConfig P0) c' ∧
      strictSyn c'.lcur.I (maxFormula P0) := by
  have hpriv : ∃ q, q ∈ privPrins counterP0 :=
    ⟨"p", by rw [counterP0_priv]; simp⟩
  have hmaxmin : imp (maxFormula counterP0) (minFormula counterP0) :=
    max_imp_min counterP0 hpriv
  have hprem : labelLe
      (labelJoin (startLabel counterP0) (startLabel counterP0))
      (clearanceLabel counterP0) := by
    refine ⟨?_, ?_, ?_⟩
    · exact imp_trans hmaxmin (imp_cand_intro (imp_refl _) (imp_refl _))
    · exact imp_cor_elim hmaxmin hmaxmin
    · exact imp_cor_elim hmaxmin hmaxmin
  refine ⟨counterP0,
    ⟨labelJoin (startLabel counterP0) (startLabel counterP0),
     clearanceLabel counterP0,
     [labelJoin (startLabel counterP0) (startLabel counterP0),
      startLabel counterP0], []⟩,
    Reach.step (Step.unlabel hprem) Reach.refl, ?_⟩
  constructor
  · exact imp_cor_elim (imp_refl _) (imp_refl _)
  · show cor (maxFormula counterP0) (maxFormula counterP0) ≠
        maxFormula counterP0
    rw [counterP0_max]
    decide

/- ============================================================================
   Part 6 — The deterministic core of Theorem 5.4 / Theorem B.11
   (Leveraged Forgery)
   Paper (App. B.5, Thm B.11): a low-integrity computation cannot
   produce a new valid high-integrity value — for a principal p whose
   private key is not in P0, no stored label's integrity implies p.
   The full theorem is a probabilistic game (existential forgery under
   chosen-message attack); what is proved here is its deterministic
   core: the label-level bound that the game rests on. The remaining
   cryptographic step — that an adversary who lacks p's private key
   cannot produce a signature that verifies under p — is the
   `verify_key` field of the `Crypto` structure in Part 7, i.e. an
   explicit assumption, not a theorem.
   ============================================================================ -/

/-- The atom lemma: the conjunction of the principals with private
    keys does not imply a principal outside that set. The witness
    assignment makes exactly the private-key principals true. -/
theorem max_not_imp_outside (P0 : Keystore) {p : Principal}
    (hp : p ∉ privPrins P0) : ¬ imp (maxFormula P0) [[p]] := by
  intro h
  have htrue : evalCNF (fun q => decide (q ∈ privPrins P0))
      (maxFormula P0) = true := by
    rw [evalCNF_maxFormula]
    intro q hq
    simp [hq]
  have hfalse : decide (p ∈ privPrins P0) = true := by
    have h2 := h _ htrue
    have h3 : evalCNF (fun q => decide (q ∈ privPrins P0)) [[p]] =
        decide (p ∈ privPrins P0) := by simp [evalCNF, evalClause]
    rw [h3] at h2
    exact h2
  have hdec : decide (p ∈ privPrins P0) = false := by simp [hp]
  rw [hdec] at hfalse
  exact Bool.noConfusion hfalse

/-- No reachable stored value has an integrity implying a principal
    whose private key the keystore lacks. This is the deterministic
    core of Theorem B.11. -/
theorem no_forged_store {P0 : Keystore} {p : Principal}
    (hp : p ∉ privPrins P0) {c' : Config}
    (h : Reach P0 (startConfig P0) c') (l1 : Label)
    (hstored : l1 ∈ c'.stored) : ¬ imp l1.I [[p]] := by
  intro himp
  have hInv := inv_reachable h (inv_start P0)
  have hmax : imp (maxFormula P0) l1.I := hInv.2.2 l1 hstored
  have hmaxp : imp (maxFormula P0) [[p]] := imp_trans hmax himp
  exact max_not_imp_outside P0 hp hmaxp

/- ============================================================================
   Part 7 — Abstract cryptography (§4.1, App. A.7)
   Encryption/decryption and signing/verification are carried by a
   `Crypto` structure whose fields are the assumed properties —
   never Lean `axiom`s. Category keys are derived from a clause by a
   caller-supplied function `ckey`; encryption is layered over the
   clauses of the confidentiality formula and signatures are
   concatenated over the clauses of the integrity formula.
   ============================================================================ -/

/-- Abstract cryptographic primitives, with their assumed properties
    as structure fields. -/
structure Crypto (Key Msg Sig : Type) where
  enc : Key → Msg → Msg
  dec : Key → Msg → Msg
  sign : Key → Msg → Sig
  verify : Key → Msg → Sig → Bool
  bundle : Msg → List Sig → Msg
  dec_enc : ∀ k m, dec k (enc k m) = m
  verify_sign : ∀ k m, verify k m (sign k m) = true
  enc_inj : ∀ k m m', enc k m = enc k m' → m = m'
  verify_key : ∀ k k' m, verify k m (sign k' m) = true → k = k'

/-- Layered encryption over a formula's categories: encrypt under
    each clause's key, outermost first. -/
def encFor (C : Crypto Key Msg Sig) (ckey : Clause → Key) (F : CNF)
    (m : Msg) : Msg :=
  F.foldr (fun cl m => C.enc (ckey cl) m) m

/-- Layered decryption: undo the layers in the reverse order. -/
def decFor (C : Crypto Key Msg Sig) (ckey : Clause → Key) (F : CNF)
    (m : Msg) : Msg :=
  F.foldl (fun m cl => C.dec (ckey cl) m) m

/-- Concatenated signatures, one per category of the formula. -/
def signFor (C : Crypto Key Msg Sig) (ckey : Clause → Key) (F : CNF)
    (m : Msg) : List Sig :=
  F.map fun cl => C.sign (ckey cl) m

/-- Verify a concatenated signature list against a formula. -/
def verifyFor (C : Crypto Key Msg Sig) (ckey : Clause → Key) (F : CNF)
    (m : Msg) (sigs : List Sig) : Bool :=
  (List.zip F sigs).all fun p => C.verify (ckey p.1) m p.2

/-- Layered decryption inverts layered encryption. -/
theorem decFor_encFor (C : Crypto Key Msg Sig) (ckey : Clause → Key) :
    ∀ (F : CNF) (m : Msg), decFor C ckey F (encFor C ckey F m) = m := by
  intro F
  induction F with
  | nil => intro m; rfl
  | cons cl F ih =>
      intro m
      show decFor C ckey F (C.dec (ckey cl) (C.enc (ckey cl)
        (encFor C ckey F m))) = m
      rw [C.dec_enc]
      exact ih m

/-- A signature list produced by `signFor` verifies. -/
theorem verifyFor_signFor (C : Crypto Key Msg Sig) (ckey : Clause → Key) :
    ∀ (F : CNF) (m : Msg),
      verifyFor C ckey F m (signFor C ckey F m) = true := by
  intro F
  induction F with
  | nil => intro m; rfl
  | cons cl F ih =>
      intro m
      show (C.verify (ckey cl) m (C.sign (ckey cl) m) &&
        verifyFor C ckey F m (signFor C ckey F m)) = true
      simp [C.verify_sign, ih]

/-- Serialize (§4.1): sign the value per integrity category, bundle
    value with signatures, then encrypt per confidentiality category. -/
def serialize (C : Crypto Key Msg Sig) (ckey : Clause → Key) (l : Label)
    (m : Msg) : Msg :=
  encFor C ckey l.C (C.bundle m (signFor C ckey l.I m))

/-- Deserialize (§4.1): decrypt per confidentiality category, then
    recover the bundled value and signatures. -/
def deserialize (C : Crypto Key Msg Sig) (ckey : Clause → Key) (l : Label)
    (c : Msg) : Msg :=
  decFor C ckey l.C c

/-- Deserialization inverts serialization: the decrypted bundle is
    exactly the value bundled with its integrity signatures. -/
theorem deserialize_serialize (C : Crypto Key Msg Sig)
    (ckey : Clause → Key) (l : Label) (m : Msg) :
    deserialize C ckey l (serialize C ckey l m) =
      C.bundle m (signFor C ckey l.I m) := by
  unfold deserialize serialize
  rw [decFor_encFor]

/-- A toy instance, showing the `Crypto` structure is satisfiable:
    keys are strings, messages and signatures are string lists,
    encryption prepends the key, signing prepends the key, and
    bundling flattens the signature list onto the message. -/
def toyCrypto : Crypto String (List String) (List String) where
  enc k m := k :: m
  dec _ m := m.drop 1
  sign k m := k :: m
  verify k m s := s == k :: m
  bundle m ss := m ++ ss.bind id
  dec_enc k m := rfl
  verify_sign k m := by simp
  enc_inj k m m' h := (List.cons.inj h).2
  verify_key k k' m h := by
    have heq : k' :: m = k :: m := (beq_iff_eq _ _).mp h
    exact (List.cons.inj heq).1.symm
