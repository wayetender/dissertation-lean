/-
  Restricted Privileges for DC-Labels, in Lean 4
  ==============================================
  Source: Chapter 4, "Restricted Privileges for Downgrading", of
  Lucas Waye's PhD dissertation "Composable Enhancements for Gradual
  Assurances" (Harvard, June 2017), §§4.1–4.4, pp. 50–60, with the proofs of
  Appendix B (pp. 113–114). The chapter is an expanded version of
  Waye, Buiras, King, Chong & Russo, "It's My Privilege: Controlling
  Downgrading in DC-Labels", STM 2015, LNCS 9331, pp. 203–219.

  Numbering. The dissertation numbers definitions and theorems
  consecutively through the thesis; the STM paper restarts them.

    Dissertation (page)                 STM paper    Lean
    Def. 1  Downgrading bounds (53)     Def. 1       `downgradeBounds`
    Def. 2  Bounded privileges (53)     Def. 2       `BoundedPrivilege`, `Priv.bounded`
    Def. 3  Robust declass. (54)        Def. 3       `robustDeclass`
    Def. 4  Robust endorsement (55)     Def. 4       `robustEndorse`
    Def. 5  Robust privilege (55)       Def. 5       `RobustPrivilege`, `Priv.robust`
    Thm. 6  Robust declass. check (56)  Thm. 1       `robustDeclassCheck`
    Thm. 7  Robust endorse. check (57)  Thm. 2       `robustEndorseCheck`
    Cor. 8  (57)                        Cor. 1       `robustDeclassWeakened`
    Cor. 9  (57)                        Cor. 2       `robustEndorseWeakened`
    §4.4 composition (58)               §5           `Priv.permits_comp`
    §4.4 examples (59)                  §5           `Examples.*`

  Model.
  * Formulas are an abstract type with a `FormulaLattice` instance:
    implication `⇒` with the lattice laws for `∧`/`∨`, `⊤`/`⊥`, and
    distributivity of `∧` over `∨` (needed by Corollaries 8–9). Every
    theorem holds for every instance. Part 7 gives the intended
    instance, positive CNF over principals with semantic implication,
    which is what "∀ A ∈ CNF" in Definitions 3–4 ranges over.
  * DC-labels, `⊑`, and can-flow-to-with-privilege `⊑_p` follow §4.1.
  * A restricted privilege is the inductive type `Priv`: a raw
    privilege, a bounded privilege wrapping a privilege, or a robust
    privilege wrapping a privilege (§4.4 lets each wrap the other).
    One predicate, `Priv.permits`, says which downgrades a privilege
    allows; Definitions 2 and 5 are its one-layer instances.
  * The Theorem 6–7 proofs use the Appendix B witnesses:
    `A = C(Lto) ∧ I(Lpc)` and `A = C(Lto) ∧ I(Lfrom)` for
    declassification, `A = I(Lpc) ∧ I(Lfrom)` for endorsement.

  Not modelled: a language or operational semantics (the floating
  label of LIO appears only as `Lpc`); flows built from several
  separate privileges in sequence (§4.4, Figs. 4.3–4.5, which are
  diagrams of reachable labels, not theorems); the case study (§4.5).
-/

/-- §4.1: the laws of propositional implication and ∧/∨ that the
    chapter's formulas satisfy. `imp` is ⇒, `conj` (∧) is the meet and
    `disj` (∨) the join. Distributivity does not follow from the other
    laws, and Corollaries 8–9 need it. -/
class FormulaLattice (F : Type) where
  imp : F → F → Prop
  conj : F → F → F
  disj : F → F → F
  top : F
  bot : F
  imp_refl : ∀ a, imp a a
  imp_trans : ∀ {a b c}, imp a b → imp b c → imp a c
  conj_le_left : ∀ a b, imp (conj a b) a
  conj_le_right : ∀ a b, imp (conj a b) b
  le_conj : ∀ {a b c}, imp a b → imp a c → imp a (conj b c)
  le_disj_left : ∀ a b, imp a (disj a b)
  le_disj_right : ∀ a b, imp b (disj a b)
  disj_le : ∀ {a b c}, imp a c → imp b c → imp (disj a b) c
  le_top : ∀ a, imp a top
  bot_le : ∀ a, imp bot a
  conj_disj_distrib : ∀ a b c, imp (conj a (disj b c)) (disj (conj a b) (conj a c))

namespace FormulaLattice

variable {F : Type} [FormulaLattice F]

local infixr:25 " ⇒ " => FormulaLattice.imp
local infixl:35 " ⊓ " => FormulaLattice.conj
local infixl:30 " ⊔ " => FormulaLattice.disj

theorem conj_comm (a b : F) : a ⊓ b ⇒ b ⊓ a :=
  le_conj (conj_le_right a b) (conj_le_left a b)

/-- Monotonicity of `∧` in its right argument. -/
theorem conj_mono_right (a : F) {b c : F} (h : b ⇒ c) : a ⊓ b ⇒ a ⊓ c :=
  le_conj (conj_le_left _ _) (imp_trans (conj_le_right _ _) h)

/-- Distributivity over a two-step `∨`, for Corollary 8. -/
theorem conj_disj_distrib₂ (a b c d : F) :
    a ⊓ (b ⊔ (c ⊔ d)) ⇒ (a ⊓ b) ⊔ ((a ⊓ c) ⊔ (a ⊓ d)) :=
  imp_trans (conj_disj_distrib a b (c ⊔ d))
    (disj_le (le_disj_left _ _)
      (imp_trans (conj_disj_distrib a c d) (le_disj_right _ _)))

end FormulaLattice

open FormulaLattice

section Abstract

variable {F : Type} [FormulaLattice F]

local infixr:25 " ⇒ " => FormulaLattice.imp
local infixl:35 " ⊓ " => FormulaLattice.conj
local infixl:30 " ⊔ " => FormulaLattice.disj

/- ============================================================================
   Part 1 — DC-labels and privileges (§4.1)
   ============================================================================ -/

/-- A DC-label `⟨C, I⟩`: confidentiality `c` and integrity `i`. -/
structure DCLabel (F : Type) where
  c : F
  i : F

/-- `C₁ ⊑c C₂ ⇔ C₂ ⇒ C₁`. -/
@[reducible] def confLe (a b : F) : Prop := b ⇒ a

/-- `I₁ ⊑i I₂ ⇔ I₁ ⇒ I₂`. -/
@[reducible] def intLe (a b : F) : Prop := a ⇒ b

/-- Can-flow-to on labels, componentwise. -/
@[reducible] def labelLe (l₁ l₂ : DCLabel F) : Prop :=
  confLe l₁.c l₂.c ∧ intLe l₁.i l₂.i

/-- Join: `⊔c = ∧` on confidentiality, `⊔i = ∨` on integrity. -/
def labelJoin (l₁ l₂ : DCLabel F) : DCLabel F := ⟨l₁.c ⊓ l₂.c, l₁.i ⊔ l₂.i⟩

/-- Meet: `⊓c = ∨` on confidentiality, `⊓i = ∧` on integrity. -/
def labelMeet (l₁ l₂ : DCLabel F) : DCLabel F := ⟨l₁.c ⊔ l₂.c, l₁.i ⊓ l₂.i⟩

theorem labelLe_refl (l : DCLabel F) : labelLe l l := ⟨imp_refl _, imp_refl _⟩

theorem labelLe_trans {l₁ l₂ l₃ : DCLabel F} (h₁ : labelLe l₁ l₂)
    (h₂ : labelLe l₂ l₃) : labelLe l₁ l₃ :=
  ⟨imp_trans h₂.1 h₁.1, imp_trans h₁.2 h₂.2⟩

/-- `labelJoin` is the least upper bound for `⊑`. -/
theorem labelLe_join (a b x : DCLabel F) :
    labelLe (labelJoin a b) x ↔ labelLe a x ∧ labelLe b x :=
  ⟨fun h => ⟨⟨imp_trans h.1 (conj_le_left _ _), imp_trans (le_disj_left _ _) h.2⟩,
             ⟨imp_trans h.1 (conj_le_right _ _), imp_trans (le_disj_right _ _) h.2⟩⟩,
   fun ⟨h₁, h₂⟩ => ⟨le_conj h₁.1 h₂.1, disj_le h₁.2 h₂.2⟩⟩

/-- `labelMeet` is the greatest lower bound for `⊑`. -/
theorem labelLe_meet (x a b : DCLabel F) :
    labelLe x (labelMeet a b) ↔ labelLe x a ∧ labelLe x b :=
  ⟨fun h => ⟨⟨imp_trans (le_disj_left _ _) h.1, imp_trans h.2 (conj_le_left _ _)⟩,
             ⟨imp_trans (le_disj_right _ _) h.1, imp_trans h.2 (conj_le_right _ _)⟩⟩,
   fun ⟨h₁, h₂⟩ => ⟨disj_le h₁.1 h₂.1, le_conj h₁.2 h₂.2⟩⟩

/-- `C₁ ⊑c_p C₂ ⇔ C₁ ⊑c C₂ ⊔c p`, i.e. `C₂ ∧ p ⇒ C₁`. -/
@[reducible] def confLePriv (p a b : F) : Prop := confLe a (b ⊓ p)

/-- `I₁ ⊑i_p I₂ ⇔ I₁ ⊓i p ⊑i I₂`, i.e. `I₁ ∧ p ⇒ I₂`. -/
@[reducible] def intLePriv (p a b : F) : Prop := intLe (a ⊓ p) b

/-- A privilege only adds flows. -/
theorem confLePriv_of_confLe {p a b : F} (h : confLe a b) : confLePriv p a b :=
  imp_trans (conj_le_left b p) h

theorem intLePriv_of_intLe {p a b : F} (h : intLe a b) : intLePriv p a b :=
  imp_trans (conj_le_left a p) h

/-- A stronger privilege (`p ⇒ q`) permits every flow the weaker
    one permits. -/
theorem confLePriv_mono {p q a b : F} (hpq : p ⇒ q) (h : confLePriv q a b) :
    confLePriv p a b :=
  imp_trans (conj_mono_right b hpq) h

theorem intLePriv_mono {p q a b : F} (hpq : p ⇒ q) (h : intLePriv q a b) :
    intLePriv p a b :=
  imp_trans (conj_mono_right a hpq) h

/- ============================================================================
   Part 2 — Downgrades, bounds and robustness (§4.2, Defs. 1, 3, 4)
   ============================================================================ -/

/-- The two kinds of downgrading operation. -/
inductive Op where
  | declass
  | endorse

/-- The mode of a restricted privilege: `de` both, `d` declassification
    only, `e` endorsement only. -/
inductive Mode where
  | de
  | d
  | e

/-- Which operations a mode permits (Defs. 2 and 5). -/
def Mode.permits : Mode → Op → Prop
  | .de, _ => True
  | .d, .declass => True
  | .d, .endorse => False
  | .e, .declass => False
  | .e, .endorse => True

/-- The downgrade a raw privilege `p` permits: `C(Lfrom) ⊑c_p C(Lto)`
    for declassification, `I(Lfrom) ⊑i_p I(Lto)` for endorsement. -/
def rawPermits (p : F) : Op → DCLabel F → DCLabel F → Prop
  | .declass, Lfrom, Lto => confLePriv p Lfrom.c Lto.c
  | .endorse, Lfrom, Lto => intLePriv p Lfrom.i Lto.i

/-- Def. 1: a downgrade from `Lfrom` to `Lto` under current label `Lpc`
    satisfies bounds `high`/`low` iff `Lfrom ⊔ Lpc ⊑ high` and
    `low ⊑ Lto ⊔ Lpc`. -/
def downgradeBounds (high low Lfrom Lto Lpc : DCLabel F) : Prop :=
  labelLe (labelJoin Lfrom Lpc) high ∧ labelLe low (labelJoin Lto Lpc)

/-- Def. 3, the quantified condition: every `A` that benefits from the
    declassification (`C(Lto) ⊑c A`, `C(Lfrom) ⋢c A`) influences neither
    the decision (`A ⊑i I(Lpc)`) nor the data (`A ⊑i I(Lfrom)`). -/
def robustDeclassCond (Lfrom Lto Lpc : DCLabel F) : Prop :=
  ∀ A : F, confLe Lto.c A → ¬ confLe Lfrom.c A →
    ¬ intLe A Lpc.i ∧ ¬ intLe A Lfrom.i

/-- Def. 4, the quantified condition: every `A` absolved by the
    endorsement (`A ⊑i I(Lfrom)`, `A ⋢i I(Lto)`) does not influence the
    decision (`A ⋢i I(Lpc)`). -/
def robustEndorseCond (Lfrom Lto Lpc : DCLabel F) : Prop :=
  ∀ A : F, intLe A Lfrom.i → ¬ intLe A Lto.i → ¬ intLe A Lpc.i

/-- Def. 3: a robust declassification with privilege `p`. -/
def robustDeclass (p : F) (Lfrom Lto Lpc : DCLabel F) : Prop :=
  confLePriv p Lfrom.c Lto.c ∧ robustDeclassCond Lfrom Lto Lpc

/-- Def. 4: a robust endorsement with privilege `p`. -/
def robustEndorse (p : F) (Lfrom Lto Lpc : DCLabel F) : Prop :=
  intLePriv p Lfrom.i Lto.i ∧ robustEndorseCond Lfrom Lto Lpc

/-- The robustness condition for an operation. -/
def robustCond : Op → DCLabel F → DCLabel F → DCLabel F → Prop
  | .declass => robustDeclassCond
  | .endorse => robustEndorseCond

/- ============================================================================
   Part 3 — Robust checks (§4.3, Theorems 6–7, Corollaries 8–9)
   ============================================================================ -/

/-- Theorem 6 (Robust declassification check). Proof as in App. B:
    completeness instantiates Def. 3 at `C(Lto) ∧ I(Lpc)` and
    `C(Lto) ∧ I(Lfrom)`; soundness is transitivity through the lub. -/
theorem robustDeclassCheck (p : F) (Lfrom Lto Lpc : DCLabel F) :
    robustDeclass p Lfrom Lto Lpc ↔
      (confLePriv p Lfrom.c Lto.c ∧
       confLe Lfrom.c (Lto.c ⊓ Lpc.i) ∧
       confLe Lfrom.c (Lto.c ⊓ Lfrom.i)) := by
  constructor
  · rintro ⟨hpriv, hcond⟩
    refine ⟨hpriv, ?_, ?_⟩
    · exact Classical.byContradiction fun h =>
        (hcond _ (conj_le_left _ _) h).1 (conj_le_right _ _)
    · exact Classical.byContradiction fun h =>
        (hcond _ (conj_le_left _ _) h).2 (conj_le_right _ _)
  · rintro ⟨hpriv, h2, h3⟩
    exact ⟨hpriv, fun A hA1 hA2 =>
      ⟨fun hAi => hA2 (imp_trans (le_conj hA1 hAi) h2),
       fun hAi => hA2 (imp_trans (le_conj hA1 hAi) h3)⟩⟩

/-- Theorem 7 (Robust endorsement check), with the App. B witness
    `I(Lpc) ∧ I(Lfrom)`. -/
theorem robustEndorseCheck (p : F) (Lfrom Lto Lpc : DCLabel F) :
    robustEndorse p Lfrom Lto Lpc ↔
      (intLePriv p Lfrom.i Lto.i ∧ intLe (Lpc.i ⊓ Lfrom.i) Lto.i) := by
  constructor
  · rintro ⟨hpriv, hcond⟩
    exact ⟨hpriv, Classical.byContradiction fun h =>
      hcond _ (conj_le_right _ _) h (conj_le_left _ _)⟩
  · rintro ⟨hpriv, h2⟩
    exact ⟨hpriv, fun A hA1 hA2 hAi => hA2 (imp_trans (le_conj hAi hA1) h2)⟩

/-- Corollary 8: robust declassification is ordinary declassification
    with the weakened privilege `p ∨ I(Lfrom) ∨ I(Lpc)`. -/
theorem robustDeclassWeakened (p : F) (Lfrom Lto Lpc : DCLabel F) :
    robustDeclass p Lfrom Lto Lpc ↔
      confLePriv (p ⊔ (Lfrom.i ⊔ Lpc.i)) Lfrom.c Lto.c := by
  rw [robustDeclassCheck]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact imp_trans (conj_disj_distrib₂ Lto.c p Lfrom.i Lpc.i)
      (disj_le h1 (disj_le h3 h2))
  · intro hw
    refine ⟨?_, ?_, ?_⟩ <;> refine imp_trans (conj_mono_right _ ?_) hw
    · exact le_disj_left _ _
    · exact imp_trans (le_disj_right _ _) (le_disj_right _ _)
    · exact imp_trans (le_disj_left _ _) (le_disj_right _ _)

/-- Corollary 9: robust endorsement is ordinary endorsement with the
    weakened privilege `p ∨ I(Lpc)`. -/
theorem robustEndorseWeakened (p : F) (Lfrom Lto Lpc : DCLabel F) :
    robustEndorse p Lfrom Lto Lpc ↔
      intLePriv (p ⊔ Lpc.i) Lfrom.i Lto.i := by
  rw [robustEndorseCheck]
  constructor
  · rintro ⟨h1, h2⟩
    exact imp_trans (conj_disj_distrib Lfrom.i p Lpc.i)
      (disj_le h1 (imp_trans (conj_comm _ _) h2))
  · intro hw
    exact ⟨imp_trans (conj_mono_right _ (le_disj_left _ _)) hw,
      imp_trans (imp_trans (conj_comm _ _) (conj_mono_right _ (le_disj_right _ _))) hw⟩

/- ============================================================================
   Part 4 — Restricted privileges and their composition (Defs. 2, 5, §4.4)
   ============================================================================ -/

/-- A restricted privilege (§4.4): a raw privilege `p`, a bounded
    privilege `m[q]^high_low` wrapping `q`, or a robust privilege
    `rbst^m{q}` wrapping `q`. -/
inductive Priv (F : Type) where
  | raw (p : F)
  | bounded (high low : DCLabel F) (mode : Mode) (inner : Priv F)
  | robust (mode : Mode) (inner : Priv F)

namespace Priv

/-- The raw privilege at the core. -/
def base : Priv F → F
  | raw p => p
  | bounded _ _ _ q => q.base
  | robust _ q => q.base

/-- The downgrades a privilege permits: every layer's mode and condition
    hold (bounds for a bounded layer, robustness for a robust one) and
    the raw privilege at the core permits the flow. -/
def permits : Priv F → Op → DCLabel F → DCLabel F → DCLabel F → Prop
  | raw p, op, Lfrom, Lto, _ => rawPermits p op Lfrom Lto
  | bounded high low m q, op, Lfrom, Lto, Lpc =>
      m.permits op ∧ downgradeBounds high low Lfrom Lto Lpc ∧ q.permits op Lfrom Lto Lpc
  | robust m q, op, Lfrom, Lto, Lpc =>
      m.permits op ∧ robustCond op Lfrom Lto Lpc ∧ q.permits op Lfrom Lto Lpc

/-- The guarantee a privilege enforces: the restrictions of its layers,
    without the core flow check. -/
def guarantee : Priv F → Op → DCLabel F → DCLabel F → DCLabel F → Prop
  | raw _, _, _, _, _ => True
  | bounded high low m q, op, Lfrom, Lto, Lpc =>
      m.permits op ∧ downgradeBounds high low Lfrom Lto Lpc ∧ q.guarantee op Lfrom Lto Lpc
  | robust m q, op, Lfrom, Lto, Lpc =>
      m.permits op ∧ robustCond op Lfrom Lto Lpc ∧ q.guarantee op Lfrom Lto Lpc

/-- A privilege permits a downgrade iff its guarantee holds and its raw
    privilege permits the flow. -/
theorem permits_iff (q : Priv F) (op : Op) (Lfrom Lto Lpc : DCLabel F) :
    q.permits op Lfrom Lto Lpc ↔
      q.guarantee op Lfrom Lto Lpc ∧ rawPermits q.base op Lfrom Lto := by
  induction q with
  | raw p => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | bounded h l m q ih =>
    simp only [permits, guarantee, base, ih, and_assoc]
  | robust m q ih =>
    simp only [permits, guarantee, base, ih, and_assoc]

/-- Composition: `q₁` wraps `q₂`, i.e. `q₂` replaces the raw core of `q₁`. -/
def comp : Priv F → Priv F → Priv F
  | raw _, q => q
  | bounded high low m r, q => bounded high low m (r.comp q)
  | robust m r, q => robust m (r.comp q)

theorem base_comp (q₁ q₂ : Priv F) : (q₁.comp q₂).base = q₂.base := by
  induction q₁ with
  | raw _ => rfl
  | bounded _ _ _ _ ih => exact ih
  | robust _ _ ih => exact ih

theorem guarantee_comp (q₁ q₂ : Priv F) (op : Op) (Lfrom Lto Lpc : DCLabel F) :
    (q₁.comp q₂).guarantee op Lfrom Lto Lpc ↔
      q₁.guarantee op Lfrom Lto Lpc ∧ q₂.guarantee op Lfrom Lto Lpc := by
  induction q₁ with
  | raw _ => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | bounded _ _ _ _ ih => simp only [comp, guarantee, ih, and_assoc]
  | robust _ _ ih => simp only [comp, guarantee, ih, and_assoc]

/-- §4.4: the guarantee of a composition is the intersection of the
    individual guarantees. For privileges over the same raw privilege,
    the composition permits exactly the downgrades both permit. -/
theorem permits_comp (q₁ q₂ : Priv F) (hbase : q₁.base = q₂.base) (op : Op)
    (Lfrom Lto Lpc : DCLabel F) :
    (q₁.comp q₂).permits op Lfrom Lto Lpc ↔
      q₁.permits op Lfrom Lto Lpc ∧ q₂.permits op Lfrom Lto Lpc := by
  simp only [permits_iff, guarantee_comp, base_comp, hbase]
  exact ⟨fun ⟨⟨g₁, g₂⟩, r⟩ => ⟨⟨g₁, r⟩, g₂, r⟩, fun ⟨⟨g₁, _⟩, g₂, r⟩ => ⟨⟨g₁, g₂⟩, r⟩⟩

/-- §4.4: robust privileges are idempotent. -/
theorem robust_robust (m : Mode) (q : Priv F) (op : Op) (Lfrom Lto Lpc : DCLabel F) :
    (robust m (robust m q)).permits op Lfrom Lto Lpc ↔
      (robust m q).permits op Lfrom Lto Lpc :=
  ⟨fun h => h.2.2, fun h => ⟨h.1, h.2.1, h⟩⟩

/-- §4.4: a bounded privilege wrapping a robust one, and the reverse,
    both require the downgrade to be robust and within the bounds. -/
theorem bounded_robust_comm (high low : DCLabel F) (m₁ m₂ : Mode) (q : Priv F)
    (op : Op) (Lfrom Lto Lpc : DCLabel F) :
    (bounded high low m₁ (robust m₂ q)).permits op Lfrom Lto Lpc ↔
      (robust m₂ (bounded high low m₁ q)).permits op Lfrom Lto Lpc :=
  ⟨fun ⟨a, b, c, d, e⟩ => ⟨c, d, a, b, e⟩, fun ⟨c, d, a, b, e⟩ => ⟨a, b, c, d, e⟩⟩

/-- §4.4: two nested bounded privileges enforce the meet of the upper
    bounds and the join of the lower bounds. -/
theorem bounded_bounded (h₁ l₁ h₂ l₂ : DCLabel F) (m₁ m₂ : Mode) (q : Priv F)
    (op : Op) (Lfrom Lto Lpc : DCLabel F) :
    (bounded h₁ l₁ m₁ (bounded h₂ l₂ m₂ q)).permits op Lfrom Lto Lpc ↔
      m₁.permits op ∧ m₂.permits op ∧
      downgradeBounds (labelMeet h₁ h₂) (labelJoin l₁ l₂) Lfrom Lto Lpc ∧
      q.permits op Lfrom Lto Lpc := by
  simp only [permits, downgradeBounds, labelLe_meet _ h₁ h₂, labelLe_join l₁ l₂]
  exact ⟨fun ⟨a, ⟨b, c⟩, d, ⟨e, f⟩, g⟩ => ⟨a, d, ⟨⟨b, e⟩, c, f⟩, g⟩,
         fun ⟨a, d, ⟨⟨b, e⟩, c, f⟩, g⟩ => ⟨a, ⟨b, c⟩, d, ⟨e, f⟩, g⟩⟩

end Priv

/-- Def. 2: a bounded privilege `m[p]^high_low` on raw privilege `p`. -/
structure BoundedPrivilege (F : Type) where
  p : F
  high : DCLabel F
  low : DCLabel F
  mode : Mode

/-- Def. 5: a robust privilege `rbst^m{p}` on raw privilege `p`. -/
structure RobustPrivilege (F : Type) where
  p : F
  mode : Mode

def BoundedPrivilege.toPriv (bp : BoundedPrivilege F) : Priv F :=
  .bounded bp.high bp.low bp.mode (.raw bp.p)

def RobustPrivilege.toPriv (rp : RobustPrivilege F) : Priv F :=
  .robust rp.mode (.raw rp.p)

/-- Def. 2: a bounded privilege permits a declassification iff its mode
    allows it, the downgrade satisfies the bounds, and `p` permits it. -/
theorem BoundedPrivilege.permits_declass (bp : BoundedPrivilege F) (Lfrom Lto Lpc : DCLabel F) :
    bp.toPriv.permits .declass Lfrom Lto Lpc ↔
      bp.mode.permits .declass ∧ downgradeBounds bp.high bp.low Lfrom Lto Lpc ∧
      confLePriv bp.p Lfrom.c Lto.c := Iff.rfl

/-- Def. 5 with Theorem 6: a robust privilege permits a declassification
    iff its mode allows it and the finite checks of Theorem 6 pass. -/
theorem RobustPrivilege.permits_declass (rp : RobustPrivilege F) (Lfrom Lto Lpc : DCLabel F) :
    rp.toPriv.permits .declass Lfrom Lto Lpc ↔
      rp.mode.permits .declass ∧ robustDeclass rp.p Lfrom Lto Lpc :=
  ⟨fun ⟨m, c, r⟩ => ⟨m, r, c⟩, fun ⟨m, r, c⟩ => ⟨m, c, r⟩⟩

/-- Def. 5 with Theorem 7, for endorsement. -/
theorem RobustPrivilege.permits_endorse (rp : RobustPrivilege F) (Lfrom Lto Lpc : DCLabel F) :
    rp.toPriv.permits .endorse Lfrom Lto Lpc ↔
      rp.mode.permits .endorse ∧ robustEndorse rp.p Lfrom Lto Lpc :=
  ⟨fun ⟨m, c, r⟩ => ⟨m, r, c⟩, fun ⟨m, r, c⟩ => ⟨m, c, r⟩⟩

end Abstract

/- ============================================================================
   Part 5 — Positive CNF over principals (§4.1)
   ============================================================================ -/

abbrev Principal := String
/-- A clause: a disjunction of principals. -/
abbrev Clause := List Principal
/-- A formula: a conjunction of clauses. -/
abbrev CNF := List Clause

def evalClause (v : Principal → Bool) (cl : Clause) : Bool := cl.any v

def evalCNF (v : Principal → Bool) (φ : CNF) : Bool := φ.all (evalClause v)

/-- `F ∨ G` in CNF: the pairwise union of clauses. -/
def cnfDisj (φ ψ : CNF) : CNF := φ.bind fun cl => ψ.map (cl ++ ·)

/-- Semantic implication. -/
def cnfImp (φ ψ : CNF) : Prop := ∀ v, evalCNF v φ = true → evalCNF v ψ = true

theorem evalClause_append (v : Principal → Bool) (cl dl : Clause) :
    evalClause v (cl ++ dl) = (evalClause v cl || evalClause v dl) := by
  induction cl <;> simp_all [evalClause, List.any, Bool.or_assoc]

theorem evalCNF_append (v : Principal → Bool) (φ ψ : CNF) :
    evalCNF v (φ ++ ψ) = (evalCNF v φ && evalCNF v ψ) := by
  induction φ <;> simp_all [evalCNF, List.all, Bool.and_assoc]

/-- A disjunction is true iff one side is. -/
theorem evalCNF_disj (v : Principal → Bool) (φ ψ : CNF) :
    evalCNF v (cnfDisj φ ψ) = (evalCNF v φ || evalCNF v ψ) := by
  have hmap : ∀ cl, evalCNF v (ψ.map (cl ++ ·)) = (evalClause v cl || evalCNF v ψ) := by
    intro cl
    induction ψ with
    | nil => cases evalClause v cl <;> rfl
    | cons d ψ ih =>
      simp only [List.map_cons, evalCNF, List.all_cons] at ih ⊢
      rw [ih, evalClause_append]
      cases evalClause v cl <;> rfl
  induction φ with
  | nil => rfl
  | cons cl φ ih =>
    simp only [cnfDisj, List.bind_cons] at ih ⊢
    rw [evalCNF_append, hmap, ih,
      show evalCNF v (cl :: φ) = (evalClause v cl && evalCNF v φ) from rfl]
    cases evalClause v cl <;> cases evalCNF v φ <;> cases evalCNF v ψ <;> rfl

/-- Positive CNF formulas form a `FormulaLattice`: `∧` is append, `∨`
    is `cnfDisj`, `⊤` the empty conjunction, `⊥` the empty clause. -/
instance cnfLattice : FormulaLattice CNF where
  imp := cnfImp
  conj := (· ++ ·)
  disj := cnfDisj
  top := []
  bot := [[]]
  imp_refl _ _ h := h
  imp_trans h₁ h₂ v h := h₂ v (h₁ v h)
  conj_le_left _ _ v h := by rw [evalCNF_append, Bool.and_eq_true] at h; exact h.1
  conj_le_right _ _ v h := by rw [evalCNF_append, Bool.and_eq_true] at h; exact h.2
  le_conj h₁ h₂ v h := by rw [evalCNF_append, Bool.and_eq_true]; exact ⟨h₁ v h, h₂ v h⟩
  le_disj_left _ _ v h := by simp [evalCNF_disj, h]
  le_disj_right _ _ v h := by simp [evalCNF_disj, h]
  disj_le h₁ h₂ v h := by
    rw [evalCNF_disj, Bool.or_eq_true] at h
    exact h.elim (h₁ v) (h₂ v)
  le_top _ _ _ := rfl
  bot_le _ _ h := nomatch h
  conj_disj_distrib _ _ _ v h := by
    simp only [evalCNF_append, evalCNF_disj] at h ⊢
    rw [← Bool.and_or_distrib_left]; exact h

/- ============================================================================
   Part 6 — Worked examples of §4.2 and §4.4, checked in CNF
   ============================================================================ -/

namespace Examples

/-- Prove a positive CNF implication by evaluating both sides. -/
macro "cnf_imp" : tactic =>
  `(tactic| (intro v h; simp_all [evalCNF, evalClause, cnfDisj, List.all, List.any]))

/-- Refute a CNF implication with a counter-assignment that makes
    exactly the listed principals true. -/
macro "cnf_refute " ps:term : tactic =>
  `(tactic| (intro h; exact absurd (h (fun x => ($ps : List String).contains x) (by decide)) (by decide)))

def A : CNF := [["A"]]
def B : CNF := [["B"]]
/-- `⊤` for confidentiality is `False` (the empty clause); `⊥` is `True`. -/
def topC : CNF := [[]]
def botC : CNF := []
/-- An integrity of `False`: no principal influenced the context. -/
def untainted : DCLabel CNF := ⟨[], [[]]⟩

/-- §4.4, p. 59: declassifying `⟨A ∧ B, A⟩` to `⟨A, A⟩` with
    `rbst^d{B}` is not robust: `A` benefits and may have decided what is
    declassified (the third check of Theorem 6 fails). -/
theorem robust_B_refuses :
    ¬ (RobustPrivilege.toPriv ⟨B, .d⟩).permits .declass
        ⟨A ++ B, A⟩ ⟨A, A⟩ untainted := by
  rw [RobustPrivilege.permits_declass, robustDeclassCheck]
  intro ⟨_, _, _, h3⟩
  revert h3
  show ¬ cnfImp (A ++ A) (A ++ B)
  cnf_refute ["A"]

/-- §4.4, p. 59: an unrestricted endorsement with `B` takes
    `⟨A ∧ B, A⟩` to `⟨A ∧ B, B⟩`. -/
theorem endorse_with_B :
    (Priv.raw B).permits .endorse ⟨A ++ B, A⟩ ⟨A ++ B, B⟩ untainted := by
  show cnfImp (A ++ B) B
  cnf_imp

/-- §4.4, p. 59: after that endorsement, declassifying `⟨A ∧ B, B⟩` to
    `⟨A, B⟩` with `rbst^d{B}` is robust. -/
theorem robust_B_permits_after_endorse :
    (RobustPrivilege.toPriv ⟨B, .d⟩).permits .declass
        ⟨A ++ B, B⟩ ⟨A, B⟩ untainted := by
  rw [RobustPrivilege.permits_declass, robustDeclassCheck]
  refine ⟨trivial, ?_, ?_, ?_⟩ <;>
    show cnfImp _ _ <;> cnf_imp

/-- §4.2, p. 55: with privilege `A`, `⟨A ∧ B, A⟩` may be robustly
    declassified to `⟨B, A⟩` ... -/
theorem fig42_robust : robustDeclass A ⟨A ++ B, A⟩ ⟨B, A⟩ untainted := by
  rw [robustDeclassCheck]
  refine ⟨?_, ?_, ?_⟩ <;> show cnfImp _ _ <;> cnf_imp

/-- ... but not to `⟨A ∨ B, A⟩`, since `A` would learn from a
    declassification it influenced. This holds for every privilege. -/
theorem fig42_not_robust (p : CNF) :
    ¬ robustDeclass p ⟨A ++ B, A⟩ ⟨cnfDisj A B, A⟩ untainted := by
  rw [robustDeclassCheck]
  intro ⟨_, _, h3⟩
  revert h3
  show ¬ cnfImp (cnfDisj A B ++ A) (A ++ B)
  cnf_refute ["A"]

def Alice : CNF := [["Alice"]]
def Bob : CNF := [["Bob"]]

/-- §4.2, p. 54, "Only Bob controls Alice's privilege": the bounded
    privilege `d[Alice]` with bounds `⟨⊤c, Bob⟩` and `⟨⊥c, Bob⟩`. -/
def bobControls : BoundedPrivilege CNF := ⟨Alice, ⟨topC, Bob⟩, ⟨botC, Bob⟩, .d⟩

/-- It refuses to declassify Alice's data in a context with current label
    `⟨Alice, Bob ∨ Charlie⟩`, which Bob has not endorsed. -/
theorem bobControls_refuses :
    ¬ bobControls.toPriv.permits .declass
        ⟨Alice, Bob⟩ ⟨botC, Bob⟩ ⟨Alice, [["Bob", "Charlie"]]⟩ := by
  intro ⟨_, ⟨⟨_, hi⟩, _⟩, _⟩
  revert hi
  show ¬ cnfImp (cnfDisj Bob [["Bob", "Charlie"]]) Bob
  cnf_refute ["Charlie"]

/-- Once Bob has endorsed the current label, it permits the
    declassification. -/
theorem bobControls_permits :
    bobControls.toPriv.permits .declass ⟨Alice, Bob⟩ ⟨botC, Bob⟩ ⟨botC, Bob⟩ := by
  refine ⟨trivial, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩ <;> show cnfImp _ _ <;> cnf_imp

end Examples

/- ============================================================================
   Appendix — the two-element lattice
   ============================================================================ -/

/-- Booleans with `a ⇒ b` as `a = true → b = true`: a second instance. -/
instance boolLattice : FormulaLattice Bool where
  imp a b := a = true → b = true
  conj a b := a && b
  disj a b := a || b
  top := true
  bot := false
  imp_refl _ h := h
  imp_trans h₁ h₂ h := h₂ (h₁ h)
  conj_le_left a b := by cases a <;> cases b <;> simp
  conj_le_right a b := by cases a <;> cases b <;> simp
  le_conj h₁ h₂ h := by simp [h₁ h, h₂ h]
  le_disj_left a b := by cases a <;> cases b <;> simp
  le_disj_right a b := by cases a <;> cases b <;> simp
  disj_le {a b c} h₁ h₂ h := by cases a <;> cases b <;> simp_all
  le_top _ _ := rfl
  bot_le _ h := nomatch h
  conj_disj_distrib a b c := by cases a <;> cases b <;> cases c <;> simp
