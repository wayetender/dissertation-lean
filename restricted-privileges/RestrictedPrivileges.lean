/-
  Restricted Privileges for DC-Labels, in Lean 4
  ==============================================
  Source: Chapter 3, "Restricted Privileges for Downgrading"
  (§§3.2–3.8), of Lucas Waye's PhD dissertation
  "Composable Enhancements for Gradual Assurances" (Harvard, June 2017),
  and the standalone paper on which the chapter is based:
  Waye, Buiras, King, Chong & Russo,
  "It's My Privilege: Controlling Downgrading in DC-Labels",
  STM 2015, LNCS 9331, pp. 203–219,
  DOI 10.1007/978-3-319-24858-5_13
  (https://lucaswaye.com/papers/rprivs-stm15.pdf).

  SOURCE RECOVERY — READ THIS FIRST. The dissertation PDF
  (WAYE-DISSERTATION-2017.pdf) extracts garbled with every tool tried
  (pdftotext -layout, PyMuPDF): a custom font encoding shifts the
  glyphs, so the chapter text could not be read directly from it.
  Every definition and theorem below was therefore verified against
  the STM 2015 paper, which extracts cleanly and contains the same
  material (the dissertation chapter is an expanded version of it).
  The dissertation's Appendix B prints full proofs of Theorems 1–2;
  the STM paper omits them "due to space limitations". Those proofs
  were NOT recovered verbatim, so the Lean proofs here are
  reconstructions of the paper's argument — contrapositive plus a
  witness instantiation (see the notes at Theorems 1–2) — not a
  transcription of Appendix B. Nothing below is presented as a
  verbatim quotation of the dissertation.

  What is formalised here (pilot):
  * §2 / Figs. 1–3: DC-labels as pairs ⟨C, I⟩ of positive CNF
    formulas; the confidentiality lattice (⊑c is ⇒ reversed,
    ⊔c = ∧, ⊓c = ∨, ⊥c = True, ⊤c = False) and the integrity
    lattice (⊑i is ⇒, ⊔i = ∨, ⊓i = ∧, ⊥i = False, ⊤i = True);
    the product label lattice with can-flow-to ⊑; privileges
    and can-flow-to-with-privilege ⊑p (Fig. 6).
  * §3.3, Defs. 1–2: downgrading bounds and bounded privileges
    (bounds + mode de/d/e). The bounded-privilege check is
    definitional (Lemma `boundedDeclassifies_iff`).
  * §3.3, Defs. 3–5: robust declassification, robust endorsement,
    robust privileges (the semantic conditions, quantifying over
    all formulas A).
  * §3.4, Theorem 1 (`robustDeclassCheck`) and Theorem 2
    (`robustEndorseCheck`): robustness is equivalent to finite
    run-time checks on Lfrom, Lto, Lpc only. These are the
    headline theorems of the chapter.
  * §4, Corollaries 1–2 (`robustDeclassWeakened`,
    `robustEndorseWeakened`): a robust downgrade is an ordinary
    downgrade with a weakened privilege.
  * §3.5: composition of bounded privileges gives the
    intersection of their guarantees (`downgradeBounds_compose`),
    and robust privileges are idempotent (`robust_idempotent`).
    The paper states these in prose/figures, not as theorems;
    the lemmas here are the direct formal counterparts.
  * Part 9–10, the lowering to CNF: `Principal := String`,
    a clause is `List Principal`, a formula is
    `List (List Principal)`, `⇒` is semantic implication, and
    `cnfLattice` is proved to satisfy all the lattice laws;
    Theorems 1–2 and Corollaries 1–2 are specialised to CNF
    (`robustDeclassCheckCNF`, `robustEndorseCheckCNF`,
    `robustDeclassWeakenedCNF`, `robustEndorseWeakenedCNF`),
    with two worked examples (`aliceDeclassRobust`,
    `aliceEndorseRobust`).

  MODELLING DECISION — formulas are ABSTRACT. The paper's
  formulas are positive propositional formulas in CNF over
  principals, with ⇒ as propositional implication. Here a
  formula is an element of an abstract type `F` equipped with
  a `FormulaLattice` structure: an implication relation `imp`
  with the lattice laws for ∧/∨ (meet/join), ⊤/⊥, and
  distributivity of ∧ over ∨. All theorems are proved for every
  such lattice, so no `axiom` is declared and no assumption is
  hidden: the lattice laws are explicit hypotheses (structure
  fields) of the theorems. Part 9 lowers this to a concrete
  CNF model: `Principal := String`, a clause is
  `List Principal`, a formula is `List (List Principal)`,
  `⇒` is semantic implication (a formula is true under an
  assignment iff every clause has a true principal), `∧` is
  list append, `∨` is the pairwise union of clauses, and
  `cnfLattice` is proved to satisfy all the lattice laws —
  the substantive step is `evalCNF_disj`, evaluation of `∨`.
  Theorems 1–2 and Corollaries 1–2 are then specialised to
  CNF in Part 10. A second concrete instance is given in the
  Appendix (`boolLattice` : the two-element lattice), which
  shows the axioms are satisfiable — the theorems are not
  vacuous.

  CLASSICAL LOGIC. Definitions 3–4 are stated with negations
  (A ⋢c / A ⋢i), and the forward directions of Theorems 1–2
  are proved by contrapositive, via `Classical.byContradiction`
  (core Lean has no `by_contra` tactic). Those two theorems —
  and Corollaries 1–2, which rest on them — therefore depend
  on the standard classical axioms `[propext, Classical.choice,
  Quot.sound]`. The CNF specialisations in Part 10 inherit
  those axioms from Theorems 1–2. The `cnfLattice` instance
  itself depends only on `[propext, Quot.sound]` (no
  `Classical.choice`). Everything else in this file is constructive:
  the lattice and composition lemmas depend on no axioms at
  all, and `boolLattice` on `[propext]` only. See `#print axioms`
  notes in the README.

  What is deliberately abstracted / remains (not hidden):
  * No language or operational semantics: the chapter is about
    labels and privileges, not about a program (unlike Whip,
    there is no process model to build). LIO-style floating
    labels appear only as the current label `Lpc`.
  * §3.5's multi-privilege interactions (§5 of the paper) are
    figure-driven; only the bounded-composition and idempotence
    claims above are formalised.
  * §3.6 case studies and the Hails vulnerability (§6) are
    examples, not theorems, and are not formalised.
  * The full dissertation background (Ch. 2, §§2.2–2.3 on
    DC-labels and LIO) is summarised here only as far as §2 of
    the paper needs it.

  No `sorry` anywhere in this file: `lean RestrictedPrivileges.lean`
  must succeed.
-/

/-- §2, Figs. 1–2: the laws of propositional implication and
    conjunction/disjunction that the paper's formulas satisfy.
    `imp` is implication (⇒) between formulas; `conj` is ∧
    (the meet for ⇒) and `disj` is ∨ (the join for ⇒).
    Distributivity of ∧ over ∨ is included as a law because it
    does not follow from the other lattice laws (there are
    non-distributive lattices), and Corollaries 1–2 need it. -/
structure FormulaLattice (F : Type) where
  imp : F → F → Prop
  conj : F → F → F
  disj : F → F → F
  top : F
  bot : F
  imp_refl : ∀ a, imp a a
  imp_trans : ∀ a b c, imp a b → imp b c → imp a c
  conj_le_left : ∀ a b, imp (conj a b) a
  conj_le_right : ∀ a b, imp (conj a b) b
  le_conj : ∀ a b c, imp a b → imp a c → imp a (conj b c)
  le_disj_left : ∀ a b, imp a (disj a b)
  le_disj_right : ∀ a b, imp b (disj a b)
  disj_le : ∀ a b c, imp a c → imp b c → imp (disj a b) c
  le_top : ∀ a, imp a top
  bot_le : ∀ a, imp bot a
  conj_disj_distrib : ∀ a b c, imp (conj a (disj b c)) (disj (conj a b) (conj a c))

section

variable {F : Type} (L : FormulaLattice F)

/-- Implication between formulas, written `a ⇒ b`. -/
local infixr:25 " ⇒ " => L.imp
/-- Conjunction of formulas (meet for ⇒). -/
local infixl:35 " ⊓ " => L.conj
/-- Disjunction of formulas (join for ⇒). -/
local infixl:30 " ⊔ " => L.disj

/-- ∧-elimination, left. -/
theorem imp_conj_left (a b : F) : a ⊓ b ⇒ a := L.conj_le_left a b

/-- ∧-elimination, right. -/
theorem imp_conj_right (a b : F) : a ⊓ b ⇒ b := L.conj_le_right a b

/-- ∧-introduction. -/
theorem imp_conj {a b c : F} (h1 : a ⇒ b) (h2 : a ⇒ c) : a ⇒ b ⊓ c :=
  L.le_conj a b c h1 h2

/-- ∨-introduction, left. -/
theorem imp_disj_left (a b : F) : a ⇒ a ⊔ b := L.le_disj_left a b

/-- ∨-introduction, right. -/
theorem imp_disj_right (a b : F) : b ⇒ a ⊔ b := L.le_disj_right a b

/-- ∨-elimination. -/
theorem imp_disj_elim {a b c : F} (h1 : a ⇒ c) (h2 : b ⇒ c) : a ⊔ b ⇒ c :=
  L.disj_le a b c h1 h2

/-- ∧ is commutative (as an implication). -/
theorem conj_comm (a b : F) : a ⊓ b ⇒ b ⊓ a :=
  imp_conj L (imp_conj_right L a b) (imp_conj_left L a b)

/-- Distributivity of ∧ over ∨ (the structure law). -/
theorem conj_disj_distrib (a b c : F) : a ⊓ (b ⊔ c) ⇒ (a ⊓ b) ⊔ (a ⊓ c) :=
  L.conj_disj_distrib a b c

/-- Distributivity of ∧ over a two-step ∨, as needed for
    Corollary 1: `a ⊓ (b ⊔ (c ⊔ d))` implies
    `(a ⊓ b) ⊔ ((a ⊓ c) ⊔ (a ⊓ d))`. -/
theorem conj_disj_distrib₂ (a b c d : F) :
    a ⊓ (b ⊔ (c ⊔ d)) ⇒ (a ⊓ b) ⊔ ((a ⊓ c) ⊔ (a ⊓ d)) := by
  have h1 : a ⊓ (b ⊔ (c ⊔ d)) ⇒ (a ⊓ b) ⊔ (a ⊓ (c ⊔ d)) :=
    conj_disj_distrib L a b (c ⊔ d)
  have h2 : a ⊓ (c ⊔ d) ⇒ (a ⊓ c) ⊔ (a ⊓ d) :=
    conj_disj_distrib L a c d
  have h3 : (a ⊓ b) ⊔ (a ⊓ (c ⊔ d)) ⇒ (a ⊓ b) ⊔ ((a ⊓ c) ⊔ (a ⊓ d)) :=
    imp_disj_elim L (imp_disj_left L _ _)
      (L.imp_trans _ _ _ h2 (imp_disj_right L _ _))
  exact L.imp_trans _ _ _ h1 h3

/- ============================================================================
   Part 2 — DC-labels (§2, Fig. 3) and the label lattice
   ============================================================================ -/

/-- §2, Fig. 3: a DC-label is a pair ⟨C, I⟩ of a confidentiality
    policy `c` and an integrity policy `i`. -/
structure DCLabel (F : Type) where
  c : F
  i : F

/-- Fig. 1: `C₁ ⊑c C₂ ⇔ C₂ ⇒ C₁` — `C₂` is at least as
    confidential as `C₁`. -/
@[reducible]
def confLe (a b : F) : Prop := b ⇒ a

/-- Fig. 2: `I₁ ⊑i I₂ ⇔ I₁ ⇒ I₂` — `I₁` is at least as
    trustworthy as `I₂`. -/
@[reducible]
def intLe (a b : F) : Prop := a ⇒ b

/-- Fig. 3: can-flow-to on labels, componentwise. -/
@[reducible]
def labelLe (l₁ l₂ : DCLabel F) : Prop :=
  confLe L l₁.c l₂.c ∧ intLe L l₁.i l₂.i

/-- Fig. 3: join of labels, componentwise (`⊔c = ∧` on
    confidentiality, `⊔i = ∨` on integrity). -/
def labelJoin (l₁ l₂ : DCLabel F) : DCLabel F :=
  ⟨l₁.c ⊓ l₂.c, l₁.i ⊔ l₂.i⟩

/-- Fig. 3: meet of labels, componentwise (`⊓c = ∨` on
    confidentiality, `⊓i = ∧` on integrity). -/
def labelMeet (l₁ l₂ : DCLabel F) : DCLabel F :=
  ⟨l₁.c ⊔ l₂.c, l₁.i ⊓ l₂.i⟩

/-- `⊑c` is reflexive. -/
theorem confLe_refl (a : F) : confLe L a a := L.imp_refl a

/-- `⊑c` is transitive (note the reversed direction: `⊑c`
    is ⇒ read backwards). -/
theorem confLe_trans {a b c : F} (h₁ : confLe L a b) (h₂ : confLe L b c) :
    confLe L a c :=
  L.imp_trans c b a h₂ h₁

/-- `⊑i` is reflexive. -/
theorem intLe_refl (a : F) : intLe L a a := L.imp_refl a

/-- `⊑i` is transitive. -/
theorem intLe_trans {a b c : F} (h₁ : intLe L a b) (h₂ : intLe L b c) :
    intLe L a c :=
  L.imp_trans a b c h₁ h₂

/-- Can-flow-to `⊑` is reflexive. -/
theorem labelLe_refl (l : DCLabel F) : labelLe L l l :=
  ⟨confLe_refl L l.c, intLe_refl L l.i⟩

/-- Can-flow-to `⊑` is transitive. -/
theorem labelLe_trans {l₁ l₂ l₃ : DCLabel F} (h₁ : labelLe L l₁ l₂)
    (h₂ : labelLe L l₂ l₃) : labelLe L l₁ l₃ :=
  ⟨confLe_trans L h₁.1 h₂.1, intLe_trans L h₁.2 h₂.2⟩

/-- Fig. 1: `⊔c = ∧` is the least upper bound for `⊑c`:
    it is an upper bound, and the least one. -/
theorem conf_join_lub (a b : F) :
    confLe L a (a ⊓ b) ∧ confLe L b (a ⊓ b) ∧
      (∀ x : F, confLe L a x → confLe L b x → confLe L (a ⊓ b) x) :=
  ⟨imp_conj_left L a b, imp_conj_right L a b,
   fun _ h₁ h₂ => imp_conj L h₁ h₂⟩

/-- Fig. 1: `⊓c = ∨` is the greatest lower bound for `⊑c`. -/
theorem conf_meet_glb (a b : F) :
    confLe L (a ⊔ b) a ∧ confLe L (a ⊔ b) b ∧
      (∀ x : F, confLe L x a → confLe L x b → confLe L x (a ⊔ b)) :=
  ⟨imp_disj_left L a b, imp_disj_right L a b,
   fun _ h₁ h₂ => imp_disj_elim L h₁ h₂⟩

/-- Fig. 2: `⊔i = ∨` is the least upper bound for `⊑i`. -/
theorem int_join_lub (a b : F) :
    intLe L a (a ⊔ b) ∧ intLe L b (a ⊔ b) ∧
      (∀ x : F, intLe L a x → intLe L b x → intLe L (a ⊔ b) x) :=
  ⟨imp_disj_left L a b, imp_disj_right L a b,
   fun _ h₁ h₂ => imp_disj_elim L h₁ h₂⟩

/-- Fig. 2: `⊓i = ∧` is the greatest lower bound for `⊑i`. -/
theorem int_meet_glb (a b : F) :
    intLe L (a ⊓ b) a ∧ intLe L (a ⊓ b) b ∧
      (∀ x : F, intLe L x a → intLe L x b → intLe L x (a ⊓ b)) :=
  ⟨imp_conj_left L a b, imp_conj_right L a b,
   fun _ h₁ h₂ => imp_conj L h₁ h₂⟩

/-- Fig. 3: `labelJoin` is the least upper bound for `⊑`. -/
theorem labelJoin_lub (l₁ l₂ : DCLabel F) :
    labelLe L l₁ (labelJoin L l₁ l₂) ∧ labelLe L l₂ (labelJoin L l₁ l₂) ∧
      (∀ x : DCLabel F, labelLe L l₁ x → labelLe L l₂ x →
        labelLe L (labelJoin L l₁ l₂) x) :=
  ⟨⟨imp_conj_left L _ _, imp_disj_left L _ _⟩,
   ⟨imp_conj_right L _ _, imp_disj_right L _ _⟩,
   fun _ h₁ h₂ => ⟨imp_conj L h₁.1 h₂.1, imp_disj_elim L h₁.2 h₂.2⟩⟩

/-- Fig. 3: `labelMeet` is the greatest lower bound for `⊑`. -/
theorem labelMeet_glb (l₁ l₂ : DCLabel F) :
    labelLe L (labelMeet L l₁ l₂) l₁ ∧ labelLe L (labelMeet L l₁ l₂) l₂ ∧
      (∀ x : DCLabel F, labelLe L x l₁ → labelLe L x l₂ →
        labelLe L x (labelMeet L l₁ l₂)) :=
  ⟨⟨imp_disj_left L _ _, imp_conj_left L _ _⟩,
   ⟨imp_disj_right L _ _, imp_conj_right L _ _⟩,
   fun _ h₁ h₂ => ⟨imp_disj_elim L h₁.1 h₂.1, imp_conj L h₁.2 h₂.2⟩⟩

/-- `⊑` to a meet, as an iff (used for §3.5 composition). -/
theorem labelLe_meet (x a b : DCLabel F) :
    labelLe L x (labelMeet L a b) ↔ labelLe L x a ∧ labelLe L x b := by
  constructor
  · intro h
    exact ⟨labelLe_trans L h (labelMeet_glb L a b).1,
           labelLe_trans L h (labelMeet_glb L a b).2.1⟩
  · intro h
    exact (labelMeet_glb L a b).2.2 x h.1 h.2

/-- A join `⊑` a label, as an iff (used for §3.5 composition). -/
theorem labelLe_join (a b x : DCLabel F) :
    labelLe L (labelJoin L a b) x ↔ labelLe L a x ∧ labelLe L b x := by
  constructor
  · intro h
    exact ⟨labelLe_trans L (labelJoin_lub L a b).1 h,
           labelLe_trans L (labelJoin_lub L a b).2.1 h⟩
  · intro h
    exact (labelJoin_lub L a b).2.2 x h.1 h.2

/- ============================================================================
   Part 3 — Privileges (§2, Fig. 6)
   ============================================================================ -/

/-- Fig. 6: `C₁ ⊑c_p C₂ ⇔ C₁ ⊑c C₂ ⊔c p`, i.e. `(C₂ ∧ p) ⇒ C₁`:
    with `p`'s privilege, `C₁` may flow to `C₂`. -/
@[reducible]
def confLePriv (p a b : F) : Prop := confLe L a (b ⊓ p)

/-- Fig. 6: `I₁ ⊑i_p I₂ ⇔ I₁ ⊓i p ⊑i I₂`, i.e. `(I₁ ∧ p) ⇒ I₂`. -/
@[reducible]
def intLePriv (p a b : F) : Prop := intLe L (a ⊓ p) b

/-- Fig. 6: can-flow-to-with-privilege-`p` on labels. -/
@[reducible]
def labelLePriv (p : F) (l₁ l₂ : DCLabel F) : Prop :=
  confLePriv L p l₁.c l₂.c ∧ intLePriv L p l₁.i l₂.i

/-- An ordinary flow is also a flow with any privilege: a
    privilege only ever permits more flows. -/
theorem confLePriv_of_confLe {p a b : F} (h : confLe L a b) :
    confLePriv L p a b :=
  L.imp_trans _ _ _ (imp_conj_left L b p) h

/-- The dual for integrity. -/
theorem intLePriv_of_intLe {p a b : F} (h : intLe L a b) :
    intLePriv L p a b :=
  L.imp_trans _ _ _ (imp_conj_left L a p) h

/-- An ordinary label flow is a flow with any privilege. -/
theorem labelLePriv_of_labelLe {p : F} {l₁ l₂ : DCLabel F}
    (h : labelLe L l₁ l₂) : labelLePriv L p l₁ l₂ :=
  ⟨confLePriv_of_confLe L h.1, intLePriv_of_intLe L h.2⟩

/-- §4: a stronger privilege downgrades more. If `p ⇒ q`
    (so `p` is the stronger privilege) then every flow
    permitted by the weaker privilege `q` is also permitted
    by `p`: `⊑c_q ⊆ ⊑c_p`. -/
theorem confLePriv_mono {p q a b : F} (hpq : p ⇒ q)
    (h : confLePriv L q a b) : confLePriv L p a b := by
  apply L.imp_trans _ _ _ _ h
  apply imp_conj L (imp_conj_left L b p)
  exact L.imp_trans _ _ _ (imp_conj_right L b p) hpq

/-- The dual for integrity privileges. -/
theorem intLePriv_mono {p q a b : F} (hpq : p ⇒ q)
    (h : intLePriv L q a b) : intLePriv L p a b := by
  apply L.imp_trans _ _ _ _ h
  apply imp_conj L (imp_conj_left L a p)
  exact L.imp_trans _ _ _ (imp_conj_right L a p) hpq

/- ============================================================================
   Part 4 — Bounded privileges (§3.3, Defs. 1–2)
   ============================================================================ -/

/-- §3.3: the downgrading mode of a restricted privilege.
    `de` permits both declassification and endorsement,
    `d` declassification only, `e` endorsement only. -/
inductive Mode where
  | de : Mode
  | d : Mode
  | e : Mode

/-- Declassification is permitted iff the mode is `de` or `d`. -/
def modePermitsDeclass : Mode → Prop
  | .de => True
  | .d => True
  | .e => False

/-- Endorsement is permitted iff the mode is `de` or `e`. -/
def modePermitsEndorse : Mode → Prop
  | .de => True
  | .d => False
  | .e => True

/-- §3.3, Def. 2: a bounded privilege wraps a raw privilege
    with downgrading bounds `high`/`low` and a mode. (The raw
    privilege itself is the `p` passed to the predicates below;
    the bounds and mode are what restrict its use.) -/
structure BoundedPrivilege (F : Type) where
  high : DCLabel F
  low : DCLabel F
  mode : Mode

/-- §3.3, Def. 1: an operation downgrading from `Lfrom` to
    `Lto` in a context with current label `Lpc` satisfies
    bounds `high`/`low` iff `(Lfrom ⊔ Lpc) ⊑ high` and
    `low ⊑ (Lto ⊔ Lpc)`. -/
def downgradeBounds (bp : BoundedPrivilege F)
    (Lfrom Lto Lpc : DCLabel F) : Prop :=
  labelLe L (labelJoin L Lfrom Lpc) bp.high ∧
    labelLe L bp.low (labelJoin L Lto Lpc)

/-- A bounded privilege permits a declassification exactly
    when its mode allows it and the downgrade satisfies its
    bounds. -/
def boundedDeclassifies (bp : BoundedPrivilege F)
    (Lfrom Lto Lpc : DCLabel F) : Prop :=
  modePermitsDeclass bp.mode ∧ downgradeBounds L bp Lfrom Lto Lpc

/-- A bounded privilege permits an endorsement exactly when
    its mode allows it and the downgrade satisfies its bounds. -/
def boundedEndorses (bp : BoundedPrivilege F)
    (Lfrom Lto Lpc : DCLabel F) : Prop :=
  modePermitsEndorse bp.mode ∧ downgradeBounds L bp Lfrom Lto Lpc

/-- The bounded-privilege check is definitional: using the
    privilege *is* checking the mode and the bounds. -/
theorem boundedDeclassifies_iff (bp : BoundedPrivilege F)
    (Lfrom Lto Lpc : DCLabel F) :
    boundedDeclassifies L bp Lfrom Lto Lpc ↔
      (modePermitsDeclass bp.mode ∧ downgradeBounds L bp Lfrom Lto Lpc) :=
  Iff.rfl

/-- The same for endorsement. -/
theorem boundedEndorses_iff (bp : BoundedPrivilege F)
    (Lfrom Lto Lpc : DCLabel F) :
    boundedEndorses L bp Lfrom Lto Lpc ↔
      (modePermitsEndorse bp.mode ∧ downgradeBounds L bp Lfrom Lto Lpc) :=
  Iff.rfl

/- ============================================================================
   Part 5 — Robust privileges (§3.3, Defs. 3–5)
   ============================================================================ -/

/-- §3.3, Def. 3 (semantic condition): no formula `A` that
    benefits from the declassification — `A` can read the sink
    (`c(Lto) ⊑c A`) but not the source (`c(Lfrom) ⋢c A`) —
    influences the decision (`A ⊑i i(Lpc)`) or the data
    (`A ⊑i i(Lfrom)`). -/
def robustDeclassCond (Lfrom Lto Lpc : DCLabel F) : Prop :=
  ∀ A : F, (confLe L Lto.c A ∧ ¬ confLe L Lfrom.c A) →
    (¬ intLe L A Lpc.i ∧ ¬ intLe L A Lfrom.i)

/-- §3.3, Def. 3: a robust declassification is a declassification
    (with privilege `p`) whose semantic condition holds. -/
def robustDeclass (p : F) (Lfrom Lto Lpc : DCLabel F) : Prop :=
  confLePriv L p Lfrom.c Lto.c ∧ robustDeclassCond L Lfrom Lto Lpc

/-- §3.3, Def. 4 (semantic condition): no formula `A` that
    benefits from the endorsement — `A` is held responsible for
    the source (`A ⊑i i(Lfrom)`) but not for the sink
    (`A ⋢i i(Lto)`) — influences the decision (`A ⊑i i(Lpc)`). -/
def robustEndorseCond (Lfrom Lto Lpc : DCLabel F) : Prop :=
  ∀ A : F, (intLe L A Lfrom.i ∧ ¬ intLe L A Lto.i) →
    ¬ intLe L A Lpc.i

/-- §3.3, Def. 4: a robust endorsement is an endorsement
    (with privilege `p`) whose semantic condition holds. -/
def robustEndorse (p : F) (Lfrom Lto Lpc : DCLabel F) : Prop :=
  intLePriv L p Lfrom.i Lto.i ∧ robustEndorseCond L Lfrom Lto Lpc

/-- §3.3, Def. 5: a robust privilege wraps a raw privilege
    with a mode, and restricts downgrading to robust operations. -/
structure RobustPrivilege (F : Type) where
  p : F
  mode : Mode

/-- A robust privilege permits a declassification exactly when
    its mode allows it and the declassification is robust. -/
def robustPrivDeclassifies (rp : RobustPrivilege F)
    (Lfrom Lto Lpc : DCLabel F) : Prop :=
  modePermitsDeclass rp.mode ∧ robustDeclass L rp.p Lfrom Lto Lpc

/-- A robust privilege permits an endorsement exactly when its
    mode allows it and the endorsement is robust. -/
def robustPrivEndorses (rp : RobustPrivilege F)
    (Lfrom Lto Lpc : DCLabel F) : Prop :=
  modePermitsEndorse rp.mode ∧ robustEndorse L rp.p Lfrom Lto Lpc

/- ============================================================================
   Part 6 — The run-time checks (§3.4, Theorems 1–2)
   ============================================================================ -/

/-- §3.4, Theorem 1 (Robust Declassification Check). A
    declassification is robust iff it is permitted by the
    privilege and two finite confidentiality comparisons hold,
    involving only `Lfrom`, `Lto` and `Lpc`.

    Proof (reconstruction of the Appendix B argument, as
    described in the scoping notes: contrapositive plus a
    witness instantiation). Forward: the privilege check is
    part of the definition of robustness. For the other two
    checks, suppose e.g. `(c(Lto) ∧ i(Lpc)) ⋠ c(Lfrom)`;
    instantiate the semantic condition at the witness
    `A := c(Lto) ∧ i(Lpc)`, which can read the sink and not
    the source, and must therefore not influence the decision —
    but it does, since `A ⇒ i(Lpc)` by ∧-elimination.
    Backward: if `A` can read the sink but not the source and
    `A ⇒ i(Lpc)`, then `A ⇒ c(Lto) ∧ i(Lpc)`, and the second
    check gives `A ⇒ c(Lfrom)` — contradiction; likewise
    for `i(Lfrom)` with the third check. -/
theorem robustDeclassCheck (p : F) (Lfrom Lto Lpc : DCLabel F) :
    robustDeclass L p Lfrom Lto Lpc ↔
      (confLePriv L p Lfrom.c Lto.c ∧
       confLe L Lfrom.c (Lto.c ⊓ Lpc.i) ∧
       confLe L Lfrom.c (Lto.c ⊓ Lfrom.i)) := by
  constructor
  · rintro ⟨hpriv, hcond⟩
    refine ⟨hpriv, ?_, ?_⟩
    · -- Second check, by contrapositive with witness `A := c(Lto) ∧ i(Lpc)`.
      apply Classical.byContradiction
      intro h
      have hA := hcond (Lto.c ⊓ Lpc.i)
        ⟨imp_conj_left L _ _, h⟩
      exact hA.1 (imp_conj_right L _ _)
    · -- Third check, by contrapositive with witness `A := c(Lto) ∧ i(Lfrom)`.
      apply Classical.byContradiction
      intro h
      have hA := hcond (Lto.c ⊓ Lfrom.i)
        ⟨imp_conj_left L _ _, h⟩
      exact hA.2 (imp_conj_right L _ _)
  · rintro ⟨hpriv, h2, h3⟩
    refine ⟨hpriv, ?_⟩
    intro A hA
    obtain ⟨hA1, hA2⟩ := hA
    constructor
    · intro hAi
      exact hA2 (L.imp_trans _ _ _ (imp_conj L hA1 hAi) h2)
    · intro hAi
      exact hA2 (L.imp_trans _ _ _ (imp_conj L hA1 hAi) h3)

/-- §3.4, Theorem 2 (Robust Endorsement Check). An endorsement
    is robust iff it is permitted by the privilege and one
    finite integrity comparison holds, involving only `Lfrom`,
    `Lto` and `Lpc`.

    Proof (same shape as Theorem 1). Forward: the privilege
    check is part of the definition; the second check follows
    by contrapositive with witness `A := i(Lpc) ∧ i(Lfrom)`.
    Backward: if `A` is responsible for the source but not
    the sink and `A ⇒ i(Lpc)`, then `A ⇒ i(Lpc) ∧ i(Lfrom)`,
    and the second check gives `A ⇒ i(Lto)` — contradiction. -/
theorem robustEndorseCheck (p : F) (Lfrom Lto Lpc : DCLabel F) :
    robustEndorse L p Lfrom Lto Lpc ↔
      (intLePriv L p Lfrom.i Lto.i ∧
       intLe L (Lpc.i ⊓ Lfrom.i) Lto.i) := by
  constructor
  · rintro ⟨hpriv, hcond⟩
    refine ⟨hpriv, ?_⟩
    apply Classical.byContradiction
    intro h
    have hA := hcond (Lpc.i ⊓ Lfrom.i)
      ⟨imp_conj_right L _ _, h⟩
    exact hA (imp_conj_left L _ _)
  · rintro ⟨hpriv, h2⟩
    refine ⟨hpriv, ?_⟩
    intro A hA
    obtain ⟨hA1, hA2⟩ := hA
    intro hAi
    exact hA2 (L.imp_trans _ _ _ (imp_conj L hAi hA1) h2)

/- ============================================================================
   Part 7 — Weakened privileges (§4, Corollaries 1–2)
   ============================================================================ -/

/-- §4, Corollary 1. A declassification is robust iff it is
    permitted by the *weakened* privilege
    `p ∨ i(Lfrom) ∨ i(Lpc)` — i.e. robustness can be enforced
    simply by weakening the privilege with the integrity
    labels of the data and of the current label. -/
theorem robustDeclassWeakened (p : F) (Lfrom Lto Lpc : DCLabel F) :
    robustDeclass L p Lfrom Lto Lpc ↔
      confLePriv L (p ⊔ (Lfrom.i ⊔ Lpc.i)) Lfrom.c Lto.c := by
  rw [robustDeclassCheck]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hd : L.imp (Lto.c ⊓ (p ⊔ (Lfrom.i ⊔ Lpc.i)))
        ((Lto.c ⊓ p) ⊔ ((Lto.c ⊓ Lfrom.i) ⊔ (Lto.c ⊓ Lpc.i))) :=
      conj_disj_distrib₂ L Lto.c p Lfrom.i Lpc.i
    exact L.imp_trans _ _ _ hd
      (imp_disj_elim L h1 (imp_disj_elim L h3 h2))
  · intro hw
    refine ⟨?_, ?_, ?_⟩
    · exact L.imp_trans _ _ _
        (L.le_conj _ _ _ (imp_conj_left L _ _)
          (L.imp_trans _ _ _ (imp_conj_right L _ _) (imp_disj_left L _ _))) hw
    · exact L.imp_trans _ _ _
        (L.le_conj _ _ _ (imp_conj_left L _ _)
          (L.imp_trans _ _ _ (imp_conj_right L _ _)
            (L.imp_trans _ _ _ (imp_disj_right L _ _) (imp_disj_right L _ _)))) hw
    · exact L.imp_trans _ _ _
        (L.le_conj _ _ _ (imp_conj_left L _ _)
          (L.imp_trans _ _ _ (imp_conj_right L _ _)
            (L.imp_trans _ _ _ (imp_disj_left L _ _) (imp_disj_right L _ _)))) hw

/-- §4, Corollary 2. An endorsement is robust iff it is
    permitted by the *weakened* privilege `p ∨ i(Lpc)`. -/
theorem robustEndorseWeakened (p : F) (Lfrom Lto Lpc : DCLabel F) :
    robustEndorse L p Lfrom Lto Lpc ↔
      intLePriv L (p ⊔ Lpc.i) Lfrom.i Lto.i := by
  rw [robustEndorseCheck]
  constructor
  · rintro ⟨h1, h2⟩
    have hd : L.imp (Lfrom.i ⊓ (p ⊔ Lpc.i))
        ((Lfrom.i ⊓ p) ⊔ (Lfrom.i ⊓ Lpc.i)) :=
      conj_disj_distrib L Lfrom.i p Lpc.i
    have h2' : L.imp (Lfrom.i ⊓ Lpc.i) Lto.i :=
      L.imp_trans _ _ _ (conj_comm L Lfrom.i Lpc.i) h2
    exact L.imp_trans _ _ _ hd (imp_disj_elim L h1 h2')
  · intro hw
    refine ⟨?_, ?_⟩
    · exact L.imp_trans _ _ _
        (L.le_conj _ _ _ (imp_conj_left L _ _)
          (L.imp_trans _ _ _ (imp_conj_right L _ _) (imp_disj_left L _ _))) hw
    · exact L.imp_trans _ _ _
        (L.le_conj _ _ _ (imp_conj_right L _ _)
          (L.imp_trans _ _ _ (imp_conj_left L _ _) (imp_disj_right L _ _))) hw

/- ============================================================================
   Part 8 — Interaction among restricted privileges (§3.5)
   ============================================================================ -/

/-- §3.5 (prose/figures, no theorem in the paper): the
    guarantee of composed bounded privileges is the
    intersection of their guarantees. The composed bounds —
    meet of the highs, join of the lows — are satisfied
    exactly when both privileges' bounds are satisfied. -/
theorem downgradeBounds_compose (bp₁ bp₂ : BoundedPrivilege F)
    (Lfrom Lto Lpc : DCLabel F) :
    downgradeBounds L ⟨labelMeet L bp₁.high bp₂.high,
      labelJoin L bp₁.low bp₂.low, bp₁.mode⟩ Lfrom Lto Lpc ↔
      downgradeBounds L bp₁ Lfrom Lto Lpc ∧
        downgradeBounds L bp₂ Lfrom Lto Lpc := by
  constructor
  · intro h
    obtain ⟨hm, hj⟩ := h
    obtain ⟨h1, h2⟩ := (labelLe_meet L _ _ _).mp hm
    obtain ⟨h3, h4⟩ := (labelLe_join L _ _ _).mp hj
    exact ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
  · intro h
    obtain ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩ := h
    exact ⟨(labelLe_meet L _ _ _).mpr ⟨h1, h2⟩,
           (labelLe_join L _ _ _).mpr ⟨h3, h4⟩⟩

/-- §3.5: robust privileges are idempotent — requiring
    robustness twice is the same as requiring it once. -/
theorem robust_idempotent (p : F) (Lfrom Lto Lpc : DCLabel F) :
    robustDeclass L p Lfrom Lto Lpc ↔
      (robustDeclass L p Lfrom Lto Lpc ∧
       robustDeclass L p Lfrom Lto Lpc) :=
  ⟨fun h => ⟨h, h⟩, fun h => h.1⟩

end

/- ============================================================================
   Appendix — a concrete lattice: the axioms are satisfiable
   ============================================================================ -/

/-- The two-element lattice of Booleans, with implication as
    `a = true → b = true`. This instance shows the
    `FormulaLattice` axioms are consistent, so the theorems
    above are not vacuous. -/
def boolLattice : FormulaLattice Bool where
  imp a b := a = true → b = true
  conj a b := a && b
  disj a b := a || b
  top := true
  bot := false
  imp_refl a h := h
  imp_trans a b c h1 h2 h := h2 (h1 h)
  conj_le_left a b := by cases a <;> cases b <;> simp
  conj_le_right a b := by cases a <;> cases b <;> simp
  le_conj a b c h1 h2 h := by cases h1 h <;> cases h2 h <;> simp
  le_disj_left a b := by cases a <;> cases b <;> simp
  le_disj_right a b := by cases a <;> cases b <;> simp
  disj_le a b c h1 h2 h := by cases a <;> cases b <;> simp_all
  le_top a _ := rfl
  bot_le a h := by cases h
  conj_disj_distrib a b c := by cases a <;> cases b <;> cases c <;> simp

/-- Sanity check in the concrete lattice: declassifying from
    ⟨true, true⟩ to ⟨false, true⟩ with privilege `true` in
    context ⟨true, true⟩ is robust — no formula benefits from
    the release (nothing can read the source that cannot
    already read the sink, once the definitions are unfolded). -/
example : robustDeclass boolLattice true ⟨true, true⟩ ⟨false, true⟩
    ⟨true, true⟩ := by
  constructor
  · intro h
    exact Bool.noConfusion h
  · intro A hA
    cases A with
    | true => exact Bool.noConfusion (hA.1 rfl)
    | false => exact absurd (fun _ => rfl) hA.2

/- ============================================================================
   Part 9 — A concrete CNF model: the lowering (§2)
   ============================================================================ -/

/-- §2: a principal is a name, e.g. `"Alice"`. The paper's
    formulas are positive propositional formulas in CNF over
    principals: a clause is a disjunction of principals and a
    formula is a conjunction of clauses. This part instantiates
    the abstract `FormulaLattice` with that concrete
    representation — the lowering of the whole chapter to CNF. -/
abbrev Principal := String

/-- A clause: a disjunction of principals. -/
abbrev Clause := List Principal

/-- A CNF formula: a conjunction of clauses. -/
abbrev CNF := List Clause

/-- A clause is true under an assignment iff some principal
    in it is true. -/
def evalClause (v : Principal → Bool) (cl : Clause) : Bool := cl.any v

/-- A CNF formula is true under an assignment iff every
    clause in it is true. -/
def evalCNF (v : Principal → Bool) (F : CNF) : Bool :=
  F.all fun cl => evalClause v cl

/-- A clause of a union is true iff one of the two clauses
    is true. -/
theorem evalClause_append (v : Principal → Bool) (cl dl : Clause) :
    evalClause v (cl ++ dl) = (evalClause v cl || evalClause v dl) := by
  induction cl with
  | nil => simp [evalClause]
  | cons p cl ih =>
    show (v p || evalClause v (cl ++ dl)) =
      (evalClause v (p :: cl) || evalClause v dl)
    rw [ih]
    simp [evalClause, List.any_cons, Bool.or_assoc]

/-- Evaluation of a non-empty CNF formula. -/
theorem evalCNF_cons (v : Principal → Bool) (cl : Clause) (F : CNF) :
    evalCNF v (cl :: F) = (evalClause v cl && evalCNF v F) := rfl

/-- A conjunction of two CNF formulas is true iff both are
    true. -/
theorem evalCNF_append (v : Principal → Bool) (F G : CNF) :
    evalCNF v (F ++ G) = (evalCNF v F && evalCNF v G) := by
  induction F with
  | nil => simp [evalCNF]
  | cons cl F ih =>
    rw [List.cons_append, evalCNF_cons, evalCNF_cons, ih, Bool.and_assoc]

/-- Conjunction of CNF formulas is list append. -/
@[reducible]
def cnfConj (F G : CNF) : CNF := F ++ G

/-- Disjunction of CNF formulas: the pairwise union of
    clauses — each clause of `F` disjoined with each clause
    of `G`. This is the distributive construction that keeps
    the result in CNF: `F ∨ G` is true exactly when `F` or
    `G` is true (see `evalCNF_disj`). -/
@[reducible]
def cnfDisj (F G : CNF) : CNF :=
  F.bind fun cl => G.map fun dl => cl ++ dl

/-- The empty conjunction: always true. -/
@[reducible]
def cnfTop : CNF := []

/-- The empty clause, conjoined: always false. -/
@[reducible]
def cnfBot : CNF := [[]]

/-- Implication, semantically: `F ⇒ G` iff every assignment
    making `F` true also makes `G` true. -/
def cnfImp (F G : CNF) : Prop :=
  ∀ v, evalCNF v F = true → evalCNF v G = true

/-- Evaluation of a conjunction. -/
theorem evalCNF_conj (v : Principal → Bool) (F G : CNF) :
    evalCNF v (cnfConj F G) = (evalCNF v F && evalCNF v G) :=
  evalCNF_append v F G

/-- Evaluation of `⊤` / `⊥`. -/
theorem evalCNF_top (v : Principal → Bool) : evalCNF v cnfTop = true :=
  rfl

theorem evalCNF_bot (v : Principal → Bool) : evalCNF v cnfBot = false :=
  rfl

/-- A CNF formula is true iff every clause in it is true. -/
theorem evalCNF_eq_true (v : Principal → Bool) (F : CNF) :
    evalCNF v F = true ↔ ∀ cl ∈ F, evalClause v cl = true :=
  List.all_eq_true

/-- A CNF formula is false iff some clause in it is false. -/
theorem evalCNF_eq_false (v : Principal → Bool) (F : CNF)
    (h : evalCNF v F = false) : ∃ cl ∈ F, evalClause v cl = false := by
  induction F with
  | nil => simp [evalCNF] at h
  | cons cl F ih =>
    have h' : (evalClause v cl && evalCNF v F) = false := h
    by_cases hc : evalClause v cl = false
    · exact ⟨cl, List.mem_cons_self _ _, hc⟩
    · have hcl : evalClause v cl = true := by
        cases hcl : evalClause v cl <;> simp_all
      have hF : evalCNF v F = false := by
        cases hF : evalCNF v F with
        | true => simp [hcl, hF] at h'
        | false => rfl
      obtain ⟨d, hd, hfd⟩ := ih hF
      exact ⟨d, List.mem_cons_of_mem _ hd, hfd⟩

/-- Membership in a disjunction: a clause of `F ∨ G` is a
    union of a clause of `F` with a clause of `G`. -/
theorem mem_cnfDisj {F G : CNF} {cl : Clause} :
    cl ∈ cnfDisj F G ↔ ∃ a ∈ F, ∃ b ∈ G, cl = a ++ b := by
  simp only [cnfDisj, List.mem_bind, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

/-- The substantive step for `∨`: a disjunction of CNF
    formulas is true iff one of the two formulas is true.
    The key point is the finite distributivity
    `∀ a ∈ F, ∀ b ∈ G, (P a ∨ Q b) ↔ (∀ a ∈ F, P a) ∨
    (∀ b ∈ G, Q b)`, proved here by casing on whether `F`
    (resp. `G`) is true and exhibiting a false witness clause
    in the remaining case. -/
theorem evalCNF_disj (v : Principal → Bool) (F G : CNF) :
    evalCNF v (cnfDisj F G) = (evalCNF v F || evalCNF v G) := by
  by_cases hF : evalCNF v F = true
  · have htrue : evalCNF v (cnfDisj F G) = true := by
      rw [evalCNF_eq_true]
      intro cl hcl
      rw [mem_cnfDisj] at hcl
      obtain ⟨a, ha, b, _hb, rfl⟩ := hcl
      rw [evalClause_append]
      have ha' : evalClause v a = true := (evalCNF_eq_true v F).mp hF a ha
      simp [ha']
    simp [htrue, hF]
  · by_cases hG : evalCNF v G = true
    · have htrue : evalCNF v (cnfDisj F G) = true := by
        rw [evalCNF_eq_true]
        intro cl hcl
        rw [mem_cnfDisj] at hcl
        obtain ⟨a, _ha, b, hb, rfl⟩ := hcl
        rw [evalClause_append]
        have hb' : evalClause v b = true := (evalCNF_eq_true v G).mp hG b hb
        simp [hb']
      simp [htrue, hG]
    · have hF' : evalCNF v F = false := by
        cases h : evalCNF v F <;> simp_all
      have hG' : evalCNF v G = false := by
        cases h : evalCNF v G <;> simp_all
      obtain ⟨a, ha, hfa⟩ := evalCNF_eq_false v F hF'
      obtain ⟨b, hb, hfb⟩ := evalCNF_eq_false v G hG'
      have hmem : a ++ b ∈ cnfDisj F G := mem_cnfDisj.mpr ⟨a, ha, b, hb, rfl⟩
      have hfalse : evalCNF v (cnfDisj F G) = false := by
        cases h : evalCNF v (cnfDisj F G) with
        | true =>
          have hcl : evalClause v (a ++ b) = true :=
            (evalCNF_eq_true v (cnfDisj F G)).mp h _ hmem
          rw [evalClause_append, hfa, hfb] at hcl
          exact Bool.noConfusion hcl
        | false => rfl
      simp [hfalse, hF', hG']

/-- §2, the lowering: CNF formulas over principals form a
    `FormulaLattice`, with implication read semantically.
    Every field is proved from the evaluation lemmas above;
    in particular distributivity of `∧` over `∨` is the
    Boolean distributivity `a && (b || c) =
    (a && b) || (a && c)` after evaluation. -/
def cnfLattice : FormulaLattice CNF where
  imp := cnfImp
  conj := cnfConj
  disj := cnfDisj
  top := cnfTop
  bot := cnfBot
  imp_refl := by intro F v h; exact h
  imp_trans := by intro F G H h1 h2 v h; exact h2 v (h1 v h)
  conj_le_left := by
    intro F G v h
    rw [evalCNF_conj, Bool.and_eq_true] at h
    exact h.1
  conj_le_right := by
    intro F G v h
    rw [evalCNF_conj, Bool.and_eq_true] at h
    exact h.2
  le_conj := by
    intro F G H h1 h2 v h
    rw [evalCNF_conj, Bool.and_eq_true]
    exact ⟨h1 v h, h2 v h⟩
  le_disj_left := by intro F G v h; simp [evalCNF_disj, h]
  le_disj_right := by intro F G v h; simp [evalCNF_disj, h]
  disj_le := by
    intro F G H h1 h2 v h
    rw [evalCNF_disj, Bool.or_eq_true] at h
    cases h with
    | inl hf => exact h1 v hf
    | inr hg => exact h2 v hg
  le_top := by intro F v _; rfl
  bot_le := by
    intro F v h
    rw [evalCNF_bot] at h
    exact Bool.noConfusion h
  conj_disj_distrib := by
    intro F G H v h
    simp only [evalCNF_conj, evalCNF_disj] at h ⊢
    rw [← Bool.and_or_distrib_left]
    exact h

/- ============================================================================
   Part 10 — The lowering: Theorems 1–2 and Corollaries 1–2 at CNF
   ============================================================================ -/

section CNFLowering

local infixr:25 " ⇒ " => cnfLattice.imp
local infixl:35 " ⊓ " => cnfLattice.conj
local infixl:30 " ⊔ " => cnfLattice.disj

/-- Theorem 1 at CNF: the robust-declassification check for
    concrete CNF formulas — the abstract theorem, lowered. -/
theorem robustDeclassCheckCNF (p : CNF) (Lfrom Lto Lpc : DCLabel CNF) :
    robustDeclass cnfLattice p Lfrom Lto Lpc ↔
      (confLePriv cnfLattice p Lfrom.c Lto.c ∧
       confLe cnfLattice Lfrom.c (Lto.c ⊓ Lpc.i) ∧
       confLe cnfLattice Lfrom.c (Lto.c ⊓ Lfrom.i)) :=
  robustDeclassCheck cnfLattice p Lfrom Lto Lpc

/-- Theorem 2 at CNF. -/
theorem robustEndorseCheckCNF (p : CNF) (Lfrom Lto Lpc : DCLabel CNF) :
    robustEndorse cnfLattice p Lfrom Lto Lpc ↔
      (intLePriv cnfLattice p Lfrom.i Lto.i ∧
       intLe cnfLattice (Lpc.i ⊓ Lfrom.i) Lto.i) :=
  robustEndorseCheck cnfLattice p Lfrom Lto Lpc

/-- Corollary 1 at CNF. -/
theorem robustDeclassWeakenedCNF (p : CNF) (Lfrom Lto Lpc : DCLabel CNF) :
    robustDeclass cnfLattice p Lfrom Lto Lpc ↔
      confLePriv cnfLattice (p ⊔ (Lfrom.i ⊔ Lpc.i)) Lfrom.c Lto.c :=
  robustDeclassWeakened cnfLattice p Lfrom Lto Lpc

/-- Corollary 2 at CNF. -/
theorem robustEndorseWeakenedCNF (p : CNF) (Lfrom Lto Lpc : DCLabel CNF) :
    robustEndorse cnfLattice p Lfrom Lto Lpc ↔
      intLePriv cnfLattice (p ⊔ Lpc.i) Lfrom.i Lto.i :=
  robustEndorseWeakened cnfLattice p Lfrom Lto Lpc

/-- Worked example in CNF: Alice's data — confidential to
    Alice, integrity Alice — is declassified to public, with
    privilege Alice, in a context whose integrity is Alice.
    The declassification is robust: anyone who can read the
    public sink and influenced the decision can already read
    the source, because only Alice influenced the decision.
    Each of the three finite checks of Theorem 1 reduces to
    `(⊤ ∧ Alice) ⇒ Alice`. -/
theorem aliceDeclassRobust :
    robustDeclass cnfLattice [["Alice"]]
      ⟨[["Alice"]], [["Alice"]]⟩ ⟨[], [["Alice"]]⟩ ⟨[], [["Alice"]]⟩ := by
  rw [robustDeclassCheckCNF]
  refine ⟨?_, ?_, ?_⟩
  · intro v h; exact h
  · intro v h; exact h
  · intro v h; exact h

/-- Worked example in CNF: data endorsed by anyone (integrity
    `⊤`) is endorsed by Alice, with privilege Alice, in a
    context whose integrity is Alice. The endorsement is
    robust: each finite check of Theorem 2 reduces to
    `Alice ⇒ Alice`. -/
theorem aliceEndorseRobust :
    robustEndorse cnfLattice [["Alice"]]
      ⟨[], []⟩ ⟨[], [["Alice"]]⟩ ⟨[], [["Alice"]]⟩ := by
  rw [robustEndorseCheckCNF]
  refine ⟨?_, ?_⟩
  · intro v h; exact h
  · intro v h; exact h

end CNFLowering
