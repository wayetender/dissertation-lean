import Typing

/-! # Typing secret-dependent `toLabeled` blocks (Layer 5, part 2)

`Typing.lean` implies `Sim.Good` for a secret-oblivious fragment.  This
file extends it with **high blocks**: `toLabeled l body` whose body may
`unlabel` any value labeled `⊑ l`, so the current label leaves `ℓ`.

* `HT T ℓ B N f m Γ t τ`: the judgment of `Typing.HasTy`, indexed by a
  *mode* `m`: `none` (low code, as in `Typing`) or `some l` (the body
  of a high block with result label `l`).  High mode is first-order and
  straight-line: `ret a` (atomic `a`), `bind`, `if_`, `app`/`lam` at
  data types, `labelOf`, `unlabel` (at labels `⊑ l`), `joinOp`/`meetOp`;
  no `store`, `fetch`, `label`, `lowerClearance`, `toLabeled`, `fix`.
* `T : Label → LTy` assigns every block label its (ground) result type;
  this is the uniqueness argument behind `NI.RetTyped`.
* `sz`: the structural measure.  Every step of a high body decreases it
  (`high_progress`: progress + preservation + decrease), so a block
  whose body has size `< N` is back at its saved low label within `N`
  steps.  `blk t` is the largest block of `t`, the fuel bound `f(t)`.
* `good_of_typedHigh`, `cta_le_cca_typedHigh`: `Sim.Good` and the
  headline for checked programs, for every `fuel ≥ blk t`.
* `Demo`: `toLabeled {p} (unlabel x >>= λb. if b then ret false else
  ret true)` followed by a store of the labeled result. -/

namespace TypingHigh
open OP Sim Store CCA Typing

/-! ## Types, atoms and the measure -/

/-- Data types: everything but functions and computations.  Closed
    values of data type are literals (`lit`). -/
def dataTy : LTy → Bool
  | .fn _ _ | .lio _ => false
  | _ => true

/-- Ground types: the types of `Val`s (block results). -/
def groundTy : LTy → Bool
  | .fn _ _ | .lio _ | .lbl _ => false
  | _ => true

/-- Literals: ground values and label literals. -/
def lit : Term → Bool
  | .val _ | .labLit _ => true
  | _ => false

/-- Atoms: variables and literals (the arguments of a high-mode `ret`). -/
def atomic : Term → Bool
  | .var _ | .val _ | .labLit _ => true
  | _ => false

/-- **The structural measure**: variables and literals weigh 1; `ret`,
    `labelOf` and `unlabel` are weighted so that every step of a high
    body decreases it. -/
def sz : Term → Nat
  | .var _ | .val _ | .labLit _ | .getLabel | .getClearance => 1
  | .lam t | .fix t | .done t | .lowerClearance t | .comp _ _ _ t => sz t + 1
  | .ret t => sz t + 2
  | .labelOf t | .unlabel t => sz t + 3
  | .app a b | .bind a b | .label a b | .toLabeled a b | .store a b | .fetch a b
  | .joinOp a b | .meetOp a b => sz a + sz b + 1
  | .if_ a b c => sz a + sz b + sz c + 1

/-- **The fuel bound** `f(t)`: one more than the size of the largest
    `toLabeled` body of `t` (0 if there is none). -/
def blk : Term → Nat
  | .toLabeled a b => max (sz b + 1) (max (blk a) (blk b))
  | .lam t | .fix t | .done t | .lowerClearance t | .comp _ _ _ t | .ret t | .labelOf t
  | .unlabel t => blk t
  | .app a b | .bind a b | .label a b | .store a b | .fetch a b | .joinOp a b
  | .meetOp a b => max (blk a) (blk b)
  | .if_ a b c => max (blk a) (max (blk b) (blk c))
  | _ => 0

theorem vty_ground (v : Val) : groundTy (vty v) = true := by cases v <;> rfl

theorem valType_of_vty {v w : Val} (h : vty v = vty w) : valType v = valType w := by
  cases v <;> cases w <;> simp [vty] at h <;> rfl

theorem lit_shift {s : Term} (c : Nat) (h : lit s = true) : lit (Term.shift c s) = true := by
  cases s <;> simp [lit] at h <;> rfl

theorem sz_lit {s : Term} (h : lit s = true) : sz s = 1 := by
  cases s <;> simp [lit] at h <;> rfl

theorem lit_atomic {s : Term} (h : lit s = true) : atomic s = true := by
  cases s <;> simp [lit] at h <;> rfl

theorem atomic_shift {t : Term} (c : Nat) (h : atomic t = true) :
    atomic (Term.shift c t) = true := by
  cases t <;> simp [atomic] at h <;> simp only [Term.shift] <;> first | rfl | (split <;> rfl)

theorem sz_shift (t : Term) : ∀ c, sz (Term.shift c t) = sz t := by
  induction t <;> intro c <;> simp only [Term.shift, sz, *]
  split <;> rfl

theorem sz_plug (E : ECtx) {a b : Term} (h : sz a < sz b) : sz (plug E a) < sz (plug E b) := by
  induction E <;> simp only [plug, sz] <;> first | exact h | omega

theorem le_trans' {a b c : Label} (h1 : labelLeDec a b = true) (h2 : labelLeDec b c = true) :
    labelLeDec a c = true := by
  rw [labelLeDec_iff] at *; exact labelLe_trans h1 h2

/-! ## The judgment -/

/-- **The moded typing judgment.**  `T` gives each block label its
    result type, `N` bounds the size of high block bodies, the flag `f`
    enables the ghost rule `compH` (a running high block; used only to
    type whole configurations), and the mode is `none` for low code and
    `some l` inside a high block with result label `l`. -/
inductive HT (T : Label → LTy) (ell : Label) (B N : Nat) (f : Bool) :
    Option Label → Ctx → Term → LTy → Prop
  | val {m Γ v τ} (h : vty v = τ) : HT T ell B N f m Γ (.val v) τ
  | var {m Γ n τ} (hm : m = none ∨ dataTy τ = true) (h : Γ n = some τ) :
      HT T ell B N f m Γ (.var n) τ
  | lam {m Γ t a b} (hm : m = none ∨ dataTy a = true) (h : HT T ell B N f m (Ctx.cons a Γ) t b) :
      HT T ell B N f m Γ (.lam t) (.fn a b)
  | app {m Γ t1 t2 a b} (h1 : HT T ell B N f m Γ t1 (.fn a b)) (h2 : HT T ell B N f m Γ t2 a) :
      HT T ell B N f m Γ (.app t1 t2) b
  | fix {Γ t a} (hd : dataTy a = false) (h : HT T ell B N f none Γ t (.fn a a)) :
      HT T ell B N f none Γ (.fix t) a
  | if_ {m Γ t1 t2 t3 a} (h1 : HT T ell B N f m Γ t1 .bool) (h2 : HT T ell B N f m Γ t2 a)
      (h3 : HT T ell B N f m Γ t3 a) : HT T ell B N f m Γ (.if_ t1 t2 t3) a
  | ret {m Γ t a} (hm : m = none ∨ atomic t = true) (h : HT T ell B N f m Γ t a) :
      HT T ell B N f m Γ (.ret t) (.lio a)
  | done {m Γ t a} (hv : isValue t = true) (h : HT T ell B N f m Γ t a) :
      HT T ell B N f m Γ (.done t) (.lio a)
  | bind {m Γ t1 t2 a b} (h1 : HT T ell B N f m Γ t1 (.lio a))
      (h2 : HT T ell B N f m Γ t2 (.fn a (.lio b))) : HT T ell B N f m Γ (.bind t1 t2) (.lio b)
  | labLit {m Γ l} : HT T ell B N f m Γ (.labLit l) (.lbl l)
  | label {Γ t1 t2 a l} (h1 : HT T ell B N f none Γ t1 (.lbl l)) (h2 : HT T ell B N f none Γ t2 a) :
      HT T ell B N f none Γ (.label t1 t2) (.lio (.labeled a l))
  | labelOf {m Γ t a l} (h : HT T ell B N f m Γ t (.labeled a l)) :
      HT T ell B N f m Γ (.labelOf t) (.lio (.lbl l))
  | unlabel {m Γ t a l} (h : HT T ell B N f m Γ t (.labeled a l))
      (hl : labelLeDec l (m.getD ell) = true) : HT T ell B N f m Γ (.unlabel t) (.lio a)
  | lowerClearance {Γ t l} (h : HT T ell B N f none Γ t (.lbl l)) :
      HT T ell B N f none Γ (.lowerClearance t) (.lio .unit)
  | toLabeledL {Γ t1 t2 l} (h1 : HT T ell B N f none Γ t1 (.lbl l))
      (h2 : HT T ell B N f none Γ t2 (.lio (T l))) (hg : groundTy (T l) = true) :
      HT T ell B N f none Γ (.toLabeled t1 t2) (.lio (.labeled (T l) l))
  | toLabeledH {Γ t1 t2 l} (h1 : HT T ell B N f none Γ t1 (.lbl l))
      (h2 : HT T ell B N f (some l) Γ t2 (.lio (T l))) (hg : groundTy (T l) = true)
      (hN : sz t2 < N) : HT T ell B N f none Γ (.toLabeled t1 t2) (.lio (.labeled (T l) l))
  | compL {Γ t l1 l3 l2} (hl : labelLeDec l1 ell = true)
      (h : HT T ell B N f none Γ t (.lio (T l2))) (hg : groundTy (T l2) = true) :
      HT T ell B N f none Γ (.comp l1 l3 l2 t) (.lio (.labeled (T l2) l2))
  | compH {Γ t l1 l3 l2} (hh : f = true) (h : HT T ell B N f (some l2) Γ t (.lio (T l2)))
      (hg : groundTy (T l2) = true) :
      HT T ell B N f none Γ (.comp l1 l3 l2 t) (.lio (.labeled (T l2) l2))
  | store {Γ t1 t2 k a l} (h1 : HT T ell B N f none Γ t1 k) (hk : flatTy k = true)
      (h2 : HT T ell B N f none Γ t2 (.labeled a l)) (ha : flatTy a = true)
      (hB : l.I.length + l.C.length ≤ B) : HT T ell B N f none Γ (.store t1 t2) (.lio .unit)
  | fetch {Γ t1 t2 k a l} (h1 : HT T ell B N f none Γ t1 k) (hk : flatTy k = true)
      (h2 : HT T ell B N f none Γ t2 (.labeled a l)) (ha : baseTy a = true) :
      HT T ell B N f none Γ (.fetch t1 t2) (.lio (.labeled a l))
  | joinOp {m Γ t1 t2 l1 l2} (h1 : HT T ell B N f m Γ t1 (.lbl l1))
      (h2 : HT T ell B N f m Γ t2 (.lbl l2)) :
      HT T ell B N f m Γ (.joinOp t1 t2) (.lbl (labelJoin l1 l2))
  | meetOp {m Γ t1 t2 l1 l2} (h1 : HT T ell B N f m Γ t1 (.lbl l1))
      (h2 : HT T ell B N f m Γ t2 (.lbl l2)) :
      HT T ell B N f m Γ (.meetOp t1 t2) (.lbl (labelMeet l1 l2))

section
variable {T : Label → LTy} {ell : Label} {B N : Nat}
local notation "HTy" => HT T ell B N

/-- The ghost rule is conservative. -/
theorem mono {f : Bool} {m : Option Label} {Γ : Ctx} {t : Term} {τ : LTy}
    (h : HTy false m Γ t τ) : HTy f m Γ t τ := by
  induction h with
  | compH hh => cases hh
  | toLabeledH _ _ hg hN i1 i2 => exact .toLabeledH i1 i2 hg hN
  | _ => constructor <;> assumption

/-- Literals are typed in every mode and context. -/
theorem lit_ty {f : Bool} {m m' : Option Label} {Γ Γ' : Ctx} {s : Term} {σ : LTy}
    (hl : lit s = true) (h : HTy f m Γ s σ) : HTy f m' Γ' s σ := by
  cases s with
  | val v => cases h with | val e => exact .val e
  | labLit l => cases h; exact .labLit
  | _ => simp [lit] at hl

/-! ## Canonical forms -/

theorem canon {f : Bool} {m : Option Label} {Γ : Ctx} {t : Term} {τ : LTy}
    (hv : isValue t = true) (h : HTy f m Γ t τ) :
    (∃ v, t = .val v ∧ vty v = τ) ∨ (∃ l, t = .labLit l ∧ τ = .lbl l) ∨
    (∃ b a c, t = .lam b ∧ τ = .fn a c) ∨ (∃ w a, t = .done w ∧ τ = .lio a) := by
  cases h with
  | val e => exact .inl ⟨_, rfl, e⟩
  | labLit => exact .inr (.inl ⟨_, rfl, rfl⟩)
  | lam => exact .inr (.inr (.inl ⟨_, _, _, rfl, rfl⟩))
  | done => exact .inr (.inr (.inr ⟨_, _, rfl, rfl⟩))
  | _ => simp [isValue] at hv

theorem canon_val {f : Bool} {m : Option Label} {Γ : Ctx} {t : Term} {τ : LTy}
    (hv : isValue t = true) (h : HTy f m Γ t τ) (hg : groundTy τ = true) :
    ∃ v, t = .val v ∧ vty v = τ := by
  rcases canon hv h with ⟨v, rfl, e⟩ | ⟨l, rfl, rfl⟩ | ⟨b, a, c, rfl, rfl⟩ | ⟨w, a, rfl, rfl⟩
  · exact ⟨v, rfl, e⟩
  all_goals simp [groundTy] at hg

theorem canon_lit {f : Bool} {m : Option Label} {Γ : Ctx} {t : Term} {τ : LTy}
    (hv : isValue t = true) (h : HTy f m Γ t τ) (hd : dataTy τ = true) : lit t = true := by
  rcases canon hv h with ⟨v, rfl, -⟩ | ⟨l, rfl, rfl⟩ | ⟨b, a, c, rfl, rfl⟩ | ⟨w, a, rfl, rfl⟩
  · rfl
  · rfl
  all_goals simp [dataTy] at hd

theorem canon_fn {f : Bool} {m : Option Label} {Γ : Ctx} {t : Term} {a b : LTy}
    (hv : isValue t = true) (h : HTy f m Γ t (.fn a b)) : ∃ t', t = .lam t' := by
  rcases canon hv h with ⟨v, rfl, e⟩ | ⟨l, rfl, e⟩ | ⟨b, a, c, rfl, -⟩ | ⟨w, a, rfl, e⟩
  · have := vty_ground v; rw [e] at this; simp [groundTy] at this
  · cases e
  · exact ⟨_, rfl⟩
  · cases e

theorem canon_lio {f : Bool} {m : Option Label} {Γ : Ctx} {t : Term} {a : LTy}
    (hv : isValue t = true) (h : HTy f m Γ t (.lio a)) : ∃ w, t = .done w := by
  rcases canon hv h with ⟨v, rfl, e⟩ | ⟨l, rfl, e⟩ | ⟨b, a, c, rfl, e⟩ | ⟨w, a, rfl, -⟩
  · have := vty_ground v; rw [e] at this; simp [groundTy] at this
  · cases e
  · cases e
  · exact ⟨_, rfl⟩

theorem canon_lbl {f : Bool} {m : Option Label} {Γ : Ctx} {t : Term} {l : Label}
    (hv : isValue t = true) (h : HTy f m Γ t (.lbl l)) : t = .labLit l := by
  rcases canon hv h with ⟨v, rfl, e⟩ | ⟨l, rfl, e⟩ | ⟨b, a, c, rfl, e⟩ | ⟨w, a, rfl, e⟩
  · have := vty_ground v; rw [e] at this; simp [groundTy] at this
  · cases e; rfl
  · cases e
  · cases e

/-! ## Weakening and substitution -/

theorem shift_ty {f : Bool} {m : Option Label} {Γ : Ctx} {t : Term} {τ : LTy}
    (h : HTy f m Γ t τ) :
    ∀ (Γ' : Ctx) (c : Nat), (∀ n, Γ' (if n < c then n else n + 1) = Γ n) →
      HTy f m Γ' (Term.shift c t) τ := by
  induction h with
  | var hm h =>
      rename_i m Γ n τ
      intro Γ' c hc
      have := hc n
      simp only [Term.shift]
      split <;> rename_i hn <;> simp only [hn, if_true, if_false] at this <;>
        exact .var hm (this.trans h)
  | lam hm _ ih =>
      intro Γ' c hc
      refine .lam hm (ih _ (c + 1) fun n => ?_)
      cases n with
      | zero => simp [Ctx.cons]
      | succ n =>
          have := hc n
          by_cases hn : n < c
          · rw [if_pos (by omega)]; rw [if_pos hn] at this; exact this
          · rw [if_neg (by omega)]; rw [if_neg hn] at this; exact this
  | val h => intro _ _ _; exact .val h
  | labLit => intro _ _ _; exact .labLit
  | app _ _ i1 i2 => intro _ _ hc; exact .app (i1 _ _ hc) (i2 _ _ hc)
  | fix hd _ i => intro _ _ hc; exact .fix hd (i _ _ hc)
  | if_ _ _ _ i1 i2 i3 => intro _ _ hc; exact .if_ (i1 _ _ hc) (i2 _ _ hc) (i3 _ _ hc)
  | ret hm _ i => intro _ c hc; exact .ret (hm.imp id (atomic_shift c)) (i _ _ hc)
  | done hv _ i => intro _ _ hc; exact .done (isValue_shift hv) (i _ _ hc)
  | bind _ _ i1 i2 => intro _ _ hc; exact .bind (i1 _ _ hc) (i2 _ _ hc)
  | label _ _ i1 i2 => intro _ _ hc; exact .label (i1 _ _ hc) (i2 _ _ hc)
  | labelOf _ i => intro _ _ hc; exact .labelOf (i _ _ hc)
  | unlabel _ hl i => intro _ _ hc; exact .unlabel (i _ _ hc) hl
  | lowerClearance _ i => intro _ _ hc; exact .lowerClearance (i _ _ hc)
  | toLabeledL _ _ hg i1 i2 => intro _ _ hc; exact .toLabeledL (i1 _ _ hc) (i2 _ _ hc) hg
  | toLabeledH _ _ hg hN i1 i2 =>
      intro _ _ hc; exact .toLabeledH (i1 _ _ hc) (i2 _ _ hc) hg (by rw [sz_shift]; exact hN)
  | compL hl _ hg i => intro _ _ hc; exact .compL hl (i _ _ hc) hg
  | compH hh _ hg i => intro _ _ hc; exact .compH hh (i _ _ hc) hg
  | store _ hk _ ha hB i1 i2 => intro _ _ hc; exact .store (i1 _ _ hc) hk (i2 _ _ hc) ha hB
  | fetch _ hk _ ha i1 i2 => intro _ _ hc; exact .fetch (i1 _ _ hc) hk (i2 _ _ hc) ha
  | joinOp _ _ i1 i2 => intro _ _ hc; exact .joinOp (i1 _ _ hc) (i2 _ _ hc)
  | meetOp _ _ i1 i2 => intro _ _ hc; exact .meetOp (i1 _ _ hc) (i2 _ _ hc)

/-- Substitution into a high-mode term preserves the measure: its
    variables have data types, and those are replaced by literals. -/
theorem sz_subst {f : Bool} {m : Option Label} {Γ : Ctx} {t : Term} {τ : LTy}
    (h : HTy f m Γ t τ) : m ≠ none → ∀ (n : Nat) (s : Term) (σ : LTy), Γ n = some σ →
      (dataTy σ = true → lit s = true) → sz (Term.subst t n s) = sz t := by
  induction h with
  | var hm h =>
      rename_i m Γ k τ
      intro hne n s σ hn D
      simp only [Term.subst]
      split
      · rename_i e; subst e; rw [h] at hn; cases hn; exact sz_lit (D (hm.resolve_left hne))
      · split <;> rfl
  | lam _ _ ih =>
      intro hne n s σ hn D
      simp only [Term.subst, sz]
      rw [ih hne (n + 1) _ σ hn fun hd => lit_shift 0 (D hd)]
  | val | labLit => intros; rfl
  | app _ _ i1 i2 =>
      intro hne n s σ hn D; simp only [Term.subst, sz, i1 hne n s σ hn D, i2 hne n s σ hn D]
  | if_ _ _ _ i1 i2 i3 =>
      intro hne n s σ hn D
      simp only [Term.subst, sz, i1 hne n s σ hn D, i2 hne n s σ hn D, i3 hne n s σ hn D]
  | ret _ _ i => intro hne n s σ hn D; simp only [Term.subst, sz, i hne n s σ hn D]
  | done _ _ i => intro hne n s σ hn D; simp only [Term.subst, sz, i hne n s σ hn D]
  | bind _ _ i1 i2 =>
      intro hne n s σ hn D; simp only [Term.subst, sz, i1 hne n s σ hn D, i2 hne n s σ hn D]
  | labelOf _ i => intro hne n s σ hn D; simp only [Term.subst, sz, i hne n s σ hn D]
  | unlabel _ _ i => intro hne n s σ hn D; simp only [Term.subst, sz, i hne n s σ hn D]
  | joinOp _ _ i1 i2 =>
      intro hne n s σ hn D; simp only [Term.subst, sz, i1 hne n s σ hn D, i2 hne n s σ hn D]
  | meetOp _ _ i1 i2 =>
      intro hne n s σ hn D; simp only [Term.subst, sz, i1 hne n s σ hn D, i2 hne n s σ hn D]
  | _ => intro hne; exact absurd rfl hne

theorem ret_side {f : Bool} {m : Option Label} {Γ : Ctx} {t s : Term} {a σ : LTy} {n : Nat}
    (h : HTy f m Γ t a) (hm : m = none ∨ atomic t = true) (hn : Γ n = some σ)
    (D : dataTy σ = true → lit s = true) : m = none ∨ atomic (Term.subst t n s) = true := by
  rcases hm with rfl | ha
  · exact .inl rfl
  cases t <;> simp [atomic] at ha
  · cases h with
    | var hm' hk =>
        rcases hm' with rfl | hd
        · exact .inl rfl
        · right
          simp only [Term.subst]
          split
          · rename_i e; subst e; rw [hk] at hn; cases hn; exact lit_atomic (D hd)
          · split <;> rfl
  · exact .inr rfl
  · exact .inr rfl

/-- **Substitution.**  The substituted term is typed in low mode and,
    at data types, is a literal (hence typed in every mode). -/
theorem subst_ty {f : Bool} {m : Option Label} {Γ : Ctx} {t : Term} {τ σ : LTy}
    (h : HTy f m Γ t τ) :
    ∀ (Γ' : Ctx) (n : Nat) (s : Term),
      (∀ k, Γ k = if k = n then some σ else if k > n then Γ' (k - 1) else Γ' k) →
      HTy f none Γ' s σ → (dataTy σ = true → lit s = true) →
      HTy f m Γ' (Term.subst t n s) τ := by
  induction h with
  | var hm h =>
      rename_i m Γ k τ
      intro Γ' n s hc hs D
      have := hc k
      simp only [Term.subst]
      split
      · rename_i e
        rw [if_pos e, h] at this
        cases this
        rcases hm with rfl | hd
        · exact hs
        · exact lit_ty (D hd) hs
      · rename_i e
        rw [if_neg e] at this
        split <;> rename_i hn
        · rw [if_pos hn] at this; exact .var hm (this ▸ h)
        · rw [if_neg hn] at this; exact .var hm (this ▸ h)
  | lam hm _ ih =>
      intro Γ' n s hc hs D
      refine .lam hm (ih _ (n + 1) _ (fun k => ?_)
        (shift_ty hs _ 0 fun n => by rw [if_neg (by omega)]; rfl) fun hd => lit_shift 0 (D hd))
      cases k with
      | zero => simp [Ctx.cons]
      | succ k =>
          have := hc k
          show _ = (if k + 1 = _ then _ else if k + 1 > _ then _ else _)
          by_cases e : k = n
          · rw [if_pos (by omega)]; rw [if_pos e] at this; exact this
          · rw [if_neg (by omega)]; rw [if_neg e] at this
            by_cases hn : k > n
            · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
              rw [if_pos (by omega)]; rw [if_pos hn] at this; exact this
            · rw [if_neg (by omega)]; rw [if_neg hn] at this; exact this
  | val h => intro _ _ _ _ _ _; exact .val h
  | labLit => intro _ _ _ _ _ _; exact .labLit
  | app _ _ i1 i2 => intro _ _ _ hc hs D; exact .app (i1 _ _ _ hc hs D) (i2 _ _ _ hc hs D)
  | fix hd _ i => intro _ _ _ hc hs D; exact .fix hd (i _ _ _ hc hs D)
  | if_ _ _ _ i1 i2 i3 =>
      intro _ _ _ hc hs D; exact .if_ (i1 _ _ _ hc hs D) (i2 _ _ _ hc hs D) (i3 _ _ _ hc hs D)
  | ret hm h i =>
      intro _ n _ hc hs D
      exact .ret (ret_side h hm (by simpa using hc n) D) (i _ _ _ hc hs D)
  | done hv _ i => intro _ _ _ hc hs D; exact .done (isValue_subst hv) (i _ _ _ hc hs D)
  | bind _ _ i1 i2 => intro _ _ _ hc hs D; exact .bind (i1 _ _ _ hc hs D) (i2 _ _ _ hc hs D)
  | label _ _ i1 i2 => intro _ _ _ hc hs D; exact .label (i1 _ _ _ hc hs D) (i2 _ _ _ hc hs D)
  | labelOf _ i => intro _ _ _ hc hs D; exact .labelOf (i _ _ _ hc hs D)
  | unlabel _ hl i => intro _ _ _ hc hs D; exact .unlabel (i _ _ _ hc hs D) hl
  | lowerClearance _ i => intro _ _ _ hc hs D; exact .lowerClearance (i _ _ _ hc hs D)
  | toLabeledL _ _ hg i1 i2 =>
      intro _ _ _ hc hs D; exact .toLabeledL (i1 _ _ _ hc hs D) (i2 _ _ _ hc hs D) hg
  | toLabeledH _ h2 hg hN i1 i2 =>
      intro _ n s hc hs D
      exact .toLabeledH (i1 _ _ _ hc hs D) (i2 _ _ _ hc hs D) hg
        (by rw [sz_subst h2 (by simp) n s _ (by simpa using hc n) D]; exact hN)
  | compL hl _ hg i => intro _ _ _ hc hs D; exact .compL hl (i _ _ _ hc hs D) hg
  | compH hh _ hg i => intro _ _ _ hc hs D; exact .compH hh (i _ _ _ hc hs D) hg
  | store _ hk _ ha hB i1 i2 =>
      intro _ _ _ hc hs D; exact .store (i1 _ _ _ hc hs D) hk (i2 _ _ _ hc hs D) ha hB
  | fetch _ hk _ ha i1 i2 =>
      intro _ _ _ hc hs D; exact .fetch (i1 _ _ _ hc hs D) hk (i2 _ _ _ hc hs D) ha
  | joinOp _ _ i1 i2 => intro _ _ _ hc hs D; exact .joinOp (i1 _ _ _ hc hs D) (i2 _ _ _ hc hs D)
  | meetOp _ _ i1 i2 => intro _ _ _ hc hs D; exact .meetOp (i1 _ _ _ hc hs D) (i2 _ _ _ hc hs D)

/-- Substituting a closed argument for variable 0. -/
theorem subst0_ty {f : Bool} {m : Option Label} {t s : Term} {a b : LTy}
    (h : HTy f m (Ctx.cons a Ctx.nil) t b) (hs : HTy f none Ctx.nil s a)
    (D : dataTy a = true → lit s = true) : HTy f m Ctx.nil (Term.subst t 0 s) b :=
  subst_ty h _ 0 s (fun k => by cases k <;> simp [Ctx.cons, Ctx.nil]) hs D

/-- Typing decomposes along evaluation contexts, in the same mode
    (without the ghost rule no frame changes the mode). -/
theorem plug_ty {Γ : Ctx} {E : ECtx} {r : Term} :
    ∀ {m : Option Label} {τ : LTy}, HTy false m Γ (plug E r) τ →
      ∃ σ, HTy false m Γ r σ ∧ ∀ f r', HTy f m Γ r' σ → HTy f m Γ (plug E r') τ := by
  induction E with
  | hole => intro m τ h; exact ⟨τ, h, fun _ _ h' => h'⟩
  | _ =>
      rename_i ih
      intro m τ h
      simp only [plug] at h ⊢
      cases h <;> (try (cases ‹false = true›)) <;> obtain ⟨σ, hr, K⟩ := ih ‹_› <;>
        refine ⟨σ, hr, fun f r' h' => ?_⟩ <;>
        first
        | exact .toLabeledH (K f r' h') (mono ‹_›) ‹_› ‹_›
        | (constructor <;> first | exact K f r' h' | exact mono ‹_› | assumption)

/-- The hole of a typed plugged term is typed (in some mode). -/
theorem plug_any {f : Bool} {Γ : Ctx} {E : ECtx} {r : Term} :
    ∀ {m : Option Label} {τ : LTy}, HTy f m Γ (plug E r) τ → ∃ m' σ, HTy f m' Γ r σ := by
  induction E with
  | hole => intro m τ h; exact ⟨m, τ, h⟩
  | _ =>
      rename_i ih
      intro m τ h
      simp only [plug] at h
      cases h <;> exact ih ‹_›

/-! ## Low steps -/

/-- **Preservation for low redexes.**  A low-mode redex in a low
    configuration steps to a term of the same type in a low
    configuration, or it is a `toLabeled` that enters a high block. -/
theorem redex_pres {F : NI.Oracle} (hF : OracleTy F) {c c' : LIOCfg} {r : Term} {σ : LTy}
    (hr : HTy false none Ctx.nil r σ) (hc : labelLeDec c.lcur ell = true)
    (h : NI.redexStep ell F c r = some c') :
    (HTy false none Ctx.nil c'.term σ ∧ labelLeDec c'.lcur ell = true) ∨
    (∃ l t2, c'.term = .comp c.lcur c.lclr l t2 ∧ c'.lcur = c.lcur ∧ c'.lclr = c.lclr ∧
      σ = .lio (.labeled (T l) l) ∧ HTy false (some l) Ctx.nil t2 (.lio (T l)) ∧
      groundTy (T l) = true ∧ sz t2 < N ∧ labelLeDec c.lcur l = true ∧
      labelLeDec l c.lclr = true) := by
  unfold NI.redexStep at h
  split at h
  · split at h <;> simp at h
    subst h; cases hr; exact .inl ⟨.ret (.inl rfl) (.val rfl), hc⟩
  · split at h <;> simp at h
    subst h
    cases hr with
    | fetch h1 hk h2 ha =>
        cases h2 with
        | val e =>
            simp only [vty, LTy.labeled.injEq] at e
            obtain ⟨e1, rfl⟩ := e
            exact .inl ⟨.ret (.inl rfl)
              (.val (by simp only [vty, vty_base ha e1 (hF _ _ _)])), hc⟩
  · cases hp : pureStep ell c r with
    | none => simp [hp] at h
    | some p =>
        simp [hp] at h; subst h
        unfold pureStep at hp
        split at hp <;> (try split at hp) <;> simp at hp <;> obtain ⟨rfl, -⟩ := hp
        · cases hr with
          | app h1 h2 =>
              cases h1 with
              | lam _ hb => exact .inl ⟨subst0_ty hb h2 (canon_lit ‹_› h2), hc⟩
        · cases hr with
          | fix hd h =>
              cases h with
              | lam hm hb =>
                  exact .inl ⟨subst0_ty hb (.fix hd (.lam hm hb)) (fun h => by simp [hd] at h), hc⟩
        · cases hr with | if_ _ h2 _ => exact .inl ⟨h2, hc⟩
        · cases hr with | if_ _ _ h3 => exact .inl ⟨h3, hc⟩
        · cases hr with | ret _ h => exact .inl ⟨.done ‹_› h, hc⟩
        · cases hr with
          | bind h1 h2 => cases h1 with | done _ h => exact .inl ⟨.app h2 h, hc⟩
        · cases hr with
          | label h1 h2 =>
              cases h1; cases h2 with
              | val e => exact .inl ⟨.ret (.inl rfl) (.val (by simp [vty, e])), hc⟩
        · cases hr with
          | labelOf h =>
              cases h with
              | val e =>
                  simp only [vty, LTy.labeled.injEq] at e; obtain ⟨-, rfl⟩ := e
                  exact .inl ⟨.ret (.inl rfl) .labLit, hc⟩
        · cases hr with
          | unlabel h hl =>
              cases h with
              | val e =>
                  simp only [vty, LTy.labeled.injEq] at e; obtain ⟨e1, rfl⟩ := e
                  exact .inl ⟨.ret (.inl rfl) (.val e1), low_join hc hl⟩
        · cases hr
        · cases hr
        · cases hr with | lowerClearance h => exact .inl ⟨.ret (.inl rfl) (.val rfl), hc⟩
        · cases hr with | joinOp h1 h2 => cases h1; cases h2; exact .inl ⟨.labLit, hc⟩
        · cases hr with | meetOp h1 h2 => cases h1; cases h2; exact .inl ⟨.labLit, hc⟩
        · rename_i hg
          simp only [Bool.and_eq_true] at hg
          cases hr with
          | toLabeledL h1 h2 hg' => cases h1; exact .inl ⟨.compL hc h2 hg', hc⟩
          | toLabeledH h1 h2 hg' hN =>
              cases h1; exact .inr ⟨_, _, rfl, rfl, rfl, rfl, h2, hg', hN, hg.1, hg.2⟩
        · cases hr with
          | compL hl h hg => cases h with | done _ h => exact .inl ⟨.label .labLit h, hl⟩
          | compH hh => cases hh

/-! ## High steps: progress with measure -/

/-- The term `t`, a high-block body of result label `l2`, takes a step
    in every configuration with `lcur ⊑ l2 ⊑ lclr`: the step keeps the
    clearance, the bound on the label and the type, and decreases `sz`. -/
def HStep (T : Label → LTy) (ell : Label) (B N : Nat) (l2 : Label) (t : Term) (τ : LTy) : Prop :=
  ∃ E r, findRedex t = some (E, r) ∧ ∀ (F : NI.Oracle) (lc lr : Label) (x : Term),
    labelLeDec lc l2 = true → labelLeDec l2 lr = true →
    ∃ c', NI.redexStep ell F ⟨lc, lr, x⟩ r = some c' ∧ c'.lclr = lr ∧
      labelLeDec c'.lcur l2 = true ∧
      HT T ell B N false (some l2) Ctx.nil (plug E c'.term) τ ∧ sz (plug E c'.term) < sz t

theorem hstep_redex {l2 : Label} {t t' : Term} {τ : LTy} (hr : isRedex t = true)
    (hs : ∀ (F : NI.Oracle) lc lr x, NI.redexStep ell F ⟨lc, lr, x⟩ t = some ⟨lc, lr, t'⟩)
    (ht : HTy false (some l2) Ctx.nil t' τ) (hz : sz t' < sz t) : HStep T ell B N l2 t τ :=
  ⟨.hole, t, by simp [findRedex, hr], fun F lc lr x a _ => ⟨_, hs F lc lr x, rfl, a, ht, hz⟩⟩

theorem lift {l2 : Label} {Fr : ECtx} {s : Term} {σ τ : LTy} (hv : ¬ isValue s = true)
    (hok : Fr.ok = true) (hs : HStep T ell B N l2 s σ)
    (K : ∀ s', HTy false (some l2) Ctx.nil s' σ → HTy false (some l2) Ctx.nil (plug Fr s') τ) :
    HStep T ell B N l2 (plug Fr s) τ := by
  obtain ⟨E, r, hf, H⟩ := hs
  refine ⟨ECtx.comp Fr E, r, by rw [findRedex_plug_nonvalue (by simpa using hv) hok, hf]; rfl,
    fun F lc lr x a b => ?_⟩
  obtain ⟨c', e1, e2, e3, e4, e5⟩ := H F lc lr x a b
  refine ⟨c', e1, e2, e3, by rw [plug_comp]; exact K _ e4, ?_⟩
  rw [plug_comp]
  exact sz_plug Fr e5

/-- **Progress with measure in a high block**: a closed high-mode term
    is a value or takes a typed, measure-decreasing step. -/
theorem high_progress {l2 : Label} {m : Option Label} {Γ : Ctx} {t : Term} {τ : LTy}
    (h : HTy false m Γ t τ) :
    m = some l2 → Γ = Ctx.nil → isValue t = true ∨ HStep T ell B N l2 t τ := by
  induction h with
  | val | lam | labLit | done => intros; exact .inl rfl
  | var _ h => intro _ hΓ; subst hΓ; cases h
  | app h1 h2 i1 i2 =>
      rename_i m Γ t1 t2 a b
      intro hm hΓ; subst hm; subst hΓ; right
      by_cases v1 : isValue t1 = true
      · obtain ⟨t', rfl⟩ := canon_fn v1 h1
        by_cases v2 : isValue t2 = true
        · cases h1 with
          | lam hma hb =>
              have hl := canon_lit v2 h2 (hma.resolve_left (by simp))
              exact hstep_redex (by simp [isRedex, v2])
                (fun _ _ _ _ => by simp [NI.redexStep, pureStep, v2])
                (subst0_ty hb (lit_ty hl h2) fun _ => hl)
                (by rw [sz_subst hb (by simp) 0 _ a rfl fun _ => hl]; simp only [sz]; omega)
        · exact lift (Fr := .appR (.lam t') .hole) v2 rfl ((i2 rfl rfl).resolve_left v2)
            fun s' h' => .app h1 h'
      · exact lift (Fr := .appL .hole t2) v1 rfl ((i1 rfl rfl).resolve_left v1)
          fun s' h' => .app h' h2
  | if_ h1 h2 h3 i1 i2 i3 =>
      rename_i m Γ t1 t2 t3 a
      intro hm hΓ; subst hm; subst hΓ; right
      by_cases v1 : isValue t1 = true
      · obtain ⟨v, rfl, e⟩ := canon_val v1 h1 rfl
        cases v <;> simp [vty] at e
        rename_i b
        cases b
        · exact hstep_redex rfl (fun _ _ _ _ => by simp [NI.redexStep, pureStep]) h3
            (by simp only [sz]; omega)
        · exact hstep_redex rfl (fun _ _ _ _ => by simp [NI.redexStep, pureStep]) h2
            (by simp only [sz]; omega)
      · exact lift (Fr := .ifC .hole t2 t3) v1 rfl ((i1 rfl rfl).resolve_left v1)
          fun s' h' => .if_ h' h2 h3
  | ret hma h i =>
      rename_i m Γ t a
      intro hm hΓ; subst hm; subst hΓ; right
      have hv : isValue t = true := by
        have ha := hma.resolve_left (by simp)
        cases t <;> simp [atomic] at ha
        · cases h with | var _ h => cases h
        · rfl
        · rfl
      exact hstep_redex (by simp [isRedex, hv])
        (fun _ _ _ _ => by simp [NI.redexStep, pureStep, hv]) (.done hv h)
        (by simp only [sz]; omega)
  | bind h1 h2 i1 i2 =>
      rename_i m Γ t1 t2 a b
      intro hm hΓ; subst hm; subst hΓ; right
      by_cases v1 : isValue t1 = true
      · obtain ⟨w, rfl⟩ := canon_lio v1 h1
        cases h1 with
        | done _ hw =>
            exact hstep_redex rfl (fun _ _ _ _ => by simp [NI.redexStep, pureStep])
              (.app h2 hw) (by simp only [sz]; omega)
      · exact lift (Fr := .bindL .hole t2) v1 rfl ((i1 rfl rfl).resolve_left v1)
          fun s' h' => .bind h' h2
  | labelOf h i =>
      rename_i m Γ t a l
      intro hm hΓ; subst hm; subst hΓ; right
      by_cases v1 : isValue t = true
      · obtain ⟨v, rfl, e⟩ := canon_val v1 h rfl
        cases v <;> simp [vty] at e
        obtain ⟨-, rfl⟩ := e
        exact hstep_redex rfl (fun _ _ _ _ => by simp [NI.redexStep, pureStep])
          (HT.ret (t := .labLit _) (.inr rfl) .labLit) (by simp only [sz]; omega)
      · exact lift (Fr := .labelOfC .hole) v1 rfl ((i rfl rfl).resolve_left v1)
          fun s' h' => .labelOf h'
  | unlabel h hl i =>
      rename_i m Γ t a l
      intro hm hΓ; subst hm; subst hΓ; right
      by_cases v1 : isValue t = true
      · obtain ⟨v, rfl, e⟩ := canon_val v1 h rfl
        cases v <;> simp [vty] at e
        rename_i v' l'
        obtain ⟨e1, rfl⟩ := e
        refine ⟨.hole, .unlabel (.val (.labeled v' l')), by simp [findRedex, isRedex],
          fun F lc lr x a b => ?_⟩
        have hj : labelLeDec (labelJoin lc l') l2 = true := low_join a hl
        exact ⟨⟨labelJoin lc l', lr, .ret (.val v')⟩,
          by simp [NI.redexStep, pureStep, le_trans' hj b], rfl, hj,
          HT.ret (t := .val v') (.inr rfl) (.val e1), by simp only [plug, sz]; omega⟩
      · exact lift (Fr := .unlabelC .hole) v1 rfl ((i rfl rfl).resolve_left v1)
          fun s' h' => .unlabel h' hl
  | joinOp h1 h2 i1 i2 =>
      rename_i m Γ t1 t2 l1 l2'
      intro hm hΓ; subst hm; subst hΓ; right
      by_cases v1 : isValue t1 = true
      · have e1 := canon_lbl v1 h1; subst e1
        by_cases v2 : isValue t2 = true
        · have e2 := canon_lbl v2 h2; subst e2
          exact hstep_redex rfl (fun _ _ _ _ => by simp [NI.redexStep, pureStep]) .labLit
            (by simp only [sz]; omega)
        · exact lift (Fr := .joinR (.labLit l1) .hole) v2 rfl ((i2 rfl rfl).resolve_left v2)
            fun s' h' => .joinOp h1 h'
      · exact lift (Fr := .joinL .hole t2) v1 rfl ((i1 rfl rfl).resolve_left v1)
          fun s' h' => .joinOp h' h2
  | meetOp h1 h2 i1 i2 =>
      rename_i m Γ t1 t2 l1 l2'
      intro hm hΓ; subst hm; subst hΓ; right
      by_cases v1 : isValue t1 = true
      · have e1 := canon_lbl v1 h1; subst e1
        by_cases v2 : isValue t2 = true
        · have e2 := canon_lbl v2 h2; subst e2
          exact hstep_redex rfl (fun _ _ _ _ => by simp [NI.redexStep, pureStep]) .labLit
            (by simp only [sz]; omega)
        · exact lift (Fr := .meetR (.labLit l1) .hole) v2 rfl ((i2 rfl rfl).resolve_left v2)
            fun s' h' => .meetOp h1 h'
      · exact lift (Fr := .meetL .hole t2) v1 rfl ((i1 rfl rfl).resolve_left v1)
          fun s' h' => .meetOp h' h2
  | _ => intro hm; cases hm

/-! ## Configurations -/

/-- A well-typed low configuration. -/
def LowSt (T : Label → LTy) (ell : Label) (B N : Nat) (c : LIOCfg) : Prop :=
  labelLeDec c.lcur ell = true ∧ ∃ τ, HT T ell B N false none Ctx.nil c.term τ

/-- A configuration inside a high block `E[comp l1 lclr l2 u]`: the
    body `u` is high-typed with `sz u < k`, the context is low-typed,
    `lcur ⊑ l2 ⊑ lclr`, and the saved label `l1` is low. -/
def HighSt (T : Label → LTy) (ell : Label) (B N : Nat) (k : Nat) (c : LIOCfg) : Prop :=
  ∃ E l1 l2 u τ, c.term = plug E (.comp l1 c.lclr l2 u) ∧ E.ok = true ∧
    HT T ell B N false (some l2) Ctx.nil u (.lio (T l2)) ∧ groundTy (T l2) = true ∧
    (∀ f w, HT T ell B N f none Ctx.nil w (.lio (.labeled (T l2) l2)) →
      HT T ell B N f none Ctx.nil (plug E w) τ) ∧
    labelLeDec c.lcur l2 = true ∧ labelLeDec l2 c.lclr = true ∧ labelLeDec l1 ell = true ∧
    sz u < k

/-- The invariant of every configuration of a run. -/
def St (T : Label → LTy) (ell : Label) (B N : Nat) (c : LIOCfg) : Prop :=
  LowSt T ell B N c ∨ HighSt T ell B N N c

theorem HighSt.mono {k k' : Nat} {c : LIOCfg} (h : HighSt T ell B N k c) (hk : k ≤ k') :
    HighSt T ell B N k' c := by
  obtain ⟨E, l1, l2, u, τ, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  exact ⟨E, l1, l2, u, τ, a1, a2, a3, a4, a5, a6, a7, a8, by omega⟩

/-- A step from a low state stays low or enters a high block. -/
theorem low_step {F : NI.Oracle} (hF : OracleTy F) {c : LIOCfg} (h : LowSt T ell B N c) :
    LowSt T ell B N (NI.step ell F c) ∨ HighSt T ell B N N (NI.step ell F c) := by
  unfold NI.step
  split
  · exact .inl h
  · rename_i E r hf
    split
    · exact .inl h
    · rename_i c' hs
      obtain ⟨hl, τ, ht⟩ := h
      rw [← findRedex_plug hf] at ht
      obtain ⟨σ, hr, K⟩ := plug_ty ht
      rcases redex_pres hF hr hl hs with ⟨h1, h2⟩ | ⟨l, t2, e1, e2, e3, rfl, hb, hg, hz, a, b⟩
      · exact .inl ⟨h2, τ, K false _ h1⟩
      · refine .inr ⟨E, c.lcur, l, t2, τ, ?_, findRedex_ok hf, hb, hg, K, ?_, ?_, hl, hz⟩
        · show plug E c'.term = plug E (.comp c.lcur c'.lclr l t2); rw [e1, e3]
        · show labelLeDec c'.lcur l = true; rw [e2]; exact a
        · show labelLeDec l c'.lclr = true; rw [e3]; exact b

/-- **A step inside a high block** returns to the saved low label or
    stays inside with a smaller body. -/
theorem high_step (F : NI.Oracle) {k : Nat} {c : LIOCfg} (h : HighSt T ell B N k c) :
    LowSt T ell B N (NI.step ell F c) ∨ HighSt T ell B N (k - 1) (NI.step ell F c) := by
  obtain ⟨E, l1, l2, u, τ, ht, hok, hu, hg, K, a, b, hl1, hk⟩ := h
  by_cases hv : isValue u = true
  · obtain ⟨w, rfl⟩ := canon_lio hv hu
    have hf : findRedex c.term = some (E, .comp l1 c.lclr l2 (.done w)) := by
      rw [ht]; exact findRedex_plug_redex rfl hok
    have hs : NI.step ell F c = ⟨l1, c.lclr, plug E (.label (.labLit l2) w)⟩ := by
      simp [NI.step, hf, NI.redexStep, pureStep, a]
    rw [hs]
    cases hu with
    | done hw hwt =>
        obtain ⟨v, rfl, e⟩ := canon_val hw hwt hg
        exact .inl ⟨hl1, τ, K false _ (.label .labLit (.val e))⟩
  · obtain ⟨E2, r, hf2, H⟩ := (high_progress hu rfl rfl).resolve_left hv
    obtain ⟨c', e1, e2, e3, e4, e5⟩ := H F c.lcur c.lclr c.term a b
    have e1' : NI.redexStep ell F c r = some c' := e1
    have hc2 : findRedex (.comp l1 c.lclr l2 u) = some (.compC l1 c.lclr l2 E2, r) := by
      have := findRedex_plug_nonvalue (E := .compC l1 c.lclr l2 .hole) (r := u)
        (by simpa using hv) rfl
      simp only [plug] at this
      rw [this, hf2]; rfl
    have hf : findRedex c.term = some (ECtx.comp E (.compC l1 c.lclr l2 E2), r) := by
      rw [ht, findRedex_plug_nonvalue (r := .comp l1 c.lclr l2 u) rfl hok, hc2]; rfl
    have hs : NI.step ell F c =
        ⟨c'.lcur, c'.lclr, plug E (.comp l1 c.lclr l2 (plug E2 c'.term))⟩ := by
      simp only [NI.step, hf, e1', plug_comp, plug]
    rw [hs]
    refine .inr ⟨E, l1, l2, _, τ, ?_, hok, e4, hg, K, e3, ?_, hl1, by omega⟩
    · show plug E _ = plug E (.comp l1 c'.lclr l2 _); rw [e2]
    · show labelLeDec l2 c'.lclr = true; rw [e2]; exact b

theorem step_st {F : NI.Oracle} (hF : OracleTy F) {c : LIOCfg} (h : St T ell B N c) :
    St T ell B N (NI.step ell F c) := by
  rcases h with h | h
  · exact low_step hF h
  · exact (high_step F h).imp id fun h' => h'.mono (by omega)

theorem iter_st {F : NI.Oracle} (hF : OracleTy F) : ∀ (i : Nat) {c : LIOCfg}, St T ell B N c →
    St T ell B N (NI.iter ell F i c)
  | 0, _, h => h
  | i + 1, _, h => iter_st hF i (step_st hF h)

/-- **Return to low within the measure**: from a high block whose body
    has size `< k ≤ fuel`, the run reaches a low label. -/
theorem run_high (F : NI.Oracle) : ∀ (fuel k : Nat) {c : LIOCfg}, HighSt T ell B N k c →
    k ≤ fuel → k ≤ N →
    labelLeDec (NI.run ell F fuel c).lcur ell = true ∧ St T ell B N (NI.run ell F fuel c)
  | 0, k, c, h, hk, _ => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, a9⟩ := h
      omega
  | fuel + 1, k, c, h, hk, hN => by
      simp only [NI.run]
      split
      · exact ⟨‹_›, .inr (h.mono hN)⟩
      · rcases high_step F h with h' | h'
        · rw [NI.run_low _ h'.1]; exact ⟨h'.1, .inl h'⟩
        · exact run_high F fuel (k - 1) h' (by omega) (by omega)

/-- The invariant of a low step of the game (one step, then run until
    low): the result is low-labeled and satisfies `St`. -/
theorem lowstep_st {F : NI.Oracle} (hF : OracleTy F) {fuel : Nat} (hN : N ≤ fuel) {c : LIOCfg}
    (h : St T ell B N c) :
    labelLeDec (NI.run ell F fuel (NI.step ell F c)).lcur ell = true ∧
      St T ell B N (NI.run ell F fuel (NI.step ell F c)) := by
  have key : ∀ k, k ≤ N → LowSt T ell B N (NI.step ell F c) ∨ HighSt T ell B N k (NI.step ell F c) →
      labelLeDec (NI.run ell F fuel (NI.step ell F c)).lcur ell = true ∧
        St T ell B N (NI.run ell F fuel (NI.step ell F c)) := by
    intro k hk h'
    rcases h' with h' | h'
    · rw [NI.run_low _ h'.1]; exact ⟨h'.1, .inl h'⟩
    · exact run_high F fuel k h' (by omega) hk
  rcases h with h | h
  · exact key N (Nat.le_refl _) (low_step hF h)
  · exact key (N - 1) (by omega) (high_step F h)

/-- Every configuration of a run is typed (with the ghost rule). -/
theorem typed_of_st {c : LIOCfg} (h : St T ell B N c) :
    ∃ τ, HTy true none Ctx.nil c.term τ := by
  rcases h with ⟨-, τ, ht⟩ | ⟨E, l1, l2, u, τ, ht, -, hu, hg, K, -⟩
  · exact ⟨τ, mono ht⟩
  · exact ⟨τ, by rw [ht]; exact K true _ (.compH rfl (mono hu) hg)⟩

theorem st_flatStore {c : LIOCfg} (h : St T ell B N c) : FlatStore ell B c := by
  intro E k v l hf _
  obtain ⟨τ, ht⟩ := typed_of_st h
  rw [← findRedex_plug hf] at ht
  obtain ⟨m, σ, hr⟩ := plug_any ht
  cases hr with
  | store h1 hk h2 ha hB =>
      cases h1 with
      | val e1 =>
          cases h2 with
          | val e2 =>
              simp only [vty, LTy.labeled.injEq] at e2
              obtain ⟨rfl, rfl⟩ := e2
              subst e1
              exact ⟨by rw [flat_vty]; exact hk, by rw [flat_vty]; exact ha, hB⟩

theorem st_flatFetch {c : LIOCfg} (h : St T ell B N c) : FlatFetch c := by
  intro E k vd ld hf
  obtain ⟨τ, ht⟩ := typed_of_st h
  rw [← findRedex_plug hf] at ht
  obtain ⟨m, σ, hr⟩ := plug_any ht
  cases hr with
  | fetch h1 hk h2 ha => cases h1 with | val e1 => subst e1; rw [flat_vty]; exact hk

/-- **Typed returns.**  Whenever a configuration of a run has the form
    `E[comp l1 l3 l2 (done w)]` (for any context `E`), `w` is a ground
    value of the type `T l2` that the block label determines. -/
theorem st_ret {c : LIOCfg} (h : St T ell B N c) {E : ECtx} {l1 l3 l2 : Label} {w : Term}
    (e : c.term = plug E (.comp l1 l3 l2 (.done w))) : ∃ v, w = .val v ∧ vty v = T l2 := by
  obtain ⟨τ, ht⟩ := typed_of_st h
  rw [e] at ht
  obtain ⟨m, σ, hr⟩ := plug_any ht
  cases hr with
  | compL _ h hg => cases h with | done hv hw => exact canon_val hv hw hg
  | compH _ h hg => cases h with | done hv hw => exact canon_val hv hw hg

/-- **Typed configurations are `Good`** for every `fuel ≥ N`. -/
theorem good_of_st {fuel : Nat} (hN : N ≤ fuel) {a0 a1 : LIOCfg}
    (l0 : labelLeDec a0.lcur ell = true) (l1 : labelLeDec a1.lcur ell = true)
    (h0 : St T ell B N a0) (h1 : St T ell B N a1) : Good ell fuel B a0 a1 := by
  have reach : ∀ c0 c1, Reach ell fuel a0 a1 c0 c1 →
      (labelLeDec c0.lcur ell = true ∧ St T ell B N c0) ∧
      (labelLeDec c1.lcur ell = true ∧ St T ell B N c1) := by
    intro c0 c1 h
    induction h with
    | init => exact ⟨⟨l0, h0⟩, ⟨l1, h1⟩⟩
    | step _ F0 F1 t0 t1 _ ih =>
        exact ⟨lowstep_st t0 hN ih.1.2, lowstep_st t1 hN ih.2.2⟩
  refine ⟨fun c0 c1 hr F0 F1 t0 t1 _ => ?_⟩
  obtain ⟨⟨-, w0⟩, ⟨-, w1⟩⟩ := reach c0 c1 hr
  refine ⟨?_, (lowstep_st t0 hN w0).1, (lowstep_st t1 hN w1).1,
    st_flatStore w0, st_flatStore w1, fun i _ => st_flatFetch (iter_st t0 i w0),
    fun i _ => st_flatFetch (iter_st t1 i w1)⟩
  intro i j E E' l1 l3 l2 x0 x1 _ _ _ e0 e1
  obtain ⟨v0, rfl, r0⟩ := st_ret (iter_st t0 i w0) e0
  obtain ⟨v1, rfl, r1⟩ := st_ret (iter_st t1 j w1) e1
  exact ⟨v0, v1, rfl, rfl, valType_of_vty (r0.trans r1.symm)⟩

end

/-! ## The checker -/

/-- **Type inference** in mode `m` for the straight-line fragment
    (binders only as `bind t (λ. t')` continuations).  A `toLabeled`
    body is checked in low mode and, failing that, as a high block. -/
def infer (T : Label → LTy) (ell : Label) (B N : Nat) :
    Option Label → List LTy → Term → Option LTy
  | _, _, .val v => some (vty v)
  | m, Γ, .var n =>
      match Γ[n]? with
      | some τ => if m.isNone || dataTy τ then some τ else none
      | none => none
  | _, _, .labLit l => some (.lbl l)
  | m, Γ, .ret t => if m.isNone || atomic t then (infer T ell B N m Γ t).map .lio else none
  | m, Γ, .bind t1 (.lam t2) =>
      match infer T ell B N m Γ t1 with
      | some (.lio a) =>
          if m.isNone || dataTy a then
            match infer T ell B N m (a :: Γ) t2 with
            | some (.lio b) => some (.lio b)
            | _ => none
          else none
      | _ => none
  | m, Γ, .if_ t1 t2 t3 =>
      match infer T ell B N m Γ t1, infer T ell B N m Γ t2, infer T ell B N m Γ t3 with
      | some .bool, some a, some b => if a = b then some a else none
      | _, _, _ => none
  | m, Γ, .label t1 t2 =>
      match m, infer T ell B N m Γ t1, infer T ell B N m Γ t2 with
      | none, some (.lbl l), some a => some (.lio (.labeled a l))
      | _, _, _ => none
  | m, Γ, .labelOf t =>
      match infer T ell B N m Γ t with
      | some (.labeled _ l) => some (.lio (.lbl l))
      | _ => none
  | m, Γ, .unlabel t =>
      match infer T ell B N m Γ t with
      | some (.labeled a l) => if labelLeDec l (m.getD ell) then some (.lio a) else none
      | _ => none
  | m, Γ, .lowerClearance t =>
      match m, infer T ell B N m Γ t with
      | none, some (.lbl _) => some (.lio .unit)
      | _, _ => none
  | m, Γ, .toLabeled t1 t2 =>
      match m, infer T ell B N m Γ t1 with
      | none, some (.lbl l) =>
          if groundTy (T l) = true ∧ (infer T ell B N none Γ t2 = some (.lio (T l)) ∨
              (infer T ell B N (some l) Γ t2 = some (.lio (T l)) ∧ sz t2 < N)) then
            some (.lio (.labeled (T l) l))
          else none
      | _, _ => none
  | m, Γ, .store t1 t2 =>
      match m, infer T ell B N m Γ t1, infer T ell B N m Γ t2 with
      | none, some k, some (.labeled a l) =>
          if flatTy k && flatTy a && decide (l.I.length + l.C.length ≤ B) then some (.lio .unit)
          else none
      | _, _, _ => none
  | m, Γ, .fetch t1 t2 =>
      match m, infer T ell B N m Γ t1, infer T ell B N m Γ t2 with
      | none, some k, some (.labeled a l) =>
          if flatTy k && baseTy a then some (.lio (.labeled a l)) else none
      | _, _, _ => none
  | m, Γ, .joinOp t1 t2 =>
      match infer T ell B N m Γ t1, infer T ell B N m Γ t2 with
      | some (.lbl l1), some (.lbl l2) => some (.lbl (labelJoin l1 l2))
      | _, _ => none
  | m, Γ, .meetOp t1 t2 =>
      match infer T ell B N m Γ t1, infer T ell B N m Γ t2 with
      | some (.lbl l1), some (.lbl l2) => some (.lbl (labelMeet l1 l2))
      | _, _ => none
  | _, _, _ => none

/-- **The checker on programs**: `t = λx. body` and `body` checks in low
    mode, with `x : τ`, at a computation type; block results are typed
    by `T` and high block bodies have size `< N`. -/
def WT (T : Label → LTy) (ell : Label) (B N : Nat) (τ : LTy) : Term → Bool
  | .lam b => match infer T ell B N none [τ] b with
      | some (.lio _) => true
      | _ => false
  | _ => false

section
variable {T : Label → LTy} {ell : Label} {B N : Nat}

theorem modeOr {m : Option Label} {b : Bool} (h : (m.isNone || b) = true) :
    m = none ∨ b = true := by
  cases m <;> simp_all

private def Q (T : Label → LTy) (ell : Label) (B N : Nat) (t : Term) : Prop :=
  ∀ m Γ τ, infer T ell B N m Γ t = some τ →
    HT T ell B N false m (Ctx.ofList Γ) t τ ∧ compTriples t = []

theorem infer_sound_aux (t : Term) : Q T ell B N t ∧ ∀ b, t = .lam b → Q T ell B N b := by
  induction t with
  | lam b ih => exact ⟨fun m Γ τ h => by simp [infer] at h, fun b' e => by cases e; exact ih.1⟩
  | val v =>
      exact ⟨fun m Γ τ h => by simp [infer] at h; exact ⟨.val h, rfl⟩, fun _ e => by cases e⟩
  | var n =>
      refine ⟨fun m Γ τ h => ?_, fun _ e => by cases e⟩
      simp only [infer] at h
      split at h <;> try (cases h; done)
      split at h <;> cases h
      exact ⟨.var (modeOr ‹_›) ‹_›, rfl⟩
  | labLit l =>
      exact ⟨fun m Γ τ h => by simp [infer] at h; subst h; exact ⟨.labLit, rfl⟩,
        fun _ e => by cases e⟩
  | ret t ih =>
      refine ⟨fun m Γ τ h => ?_, fun _ e => by cases e⟩
      simp only [infer] at h
      split at h <;> try (cases h; done)
      simp only [Option.map_eq_some'] at h
      obtain ⟨a, ha, rfl⟩ := h
      exact ⟨.ret (modeOr ‹_›) (ih.1 _ _ _ ha).1, (ih.1 _ _ _ ha).2⟩
  | bind t1 t2 ih1 ih2 =>
      refine ⟨fun m Γ τ h => ?_, fun _ e => by cases e⟩
      cases t2 <;> simp only [infer] at h <;> try (cases h; done)
      rename_i b
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> cases h
      have a1 := ih1.1 _ _ _ ‹_›
      have a2 := ih2.2 b rfl _ _ _ ‹_›
      rw [Ctx.ofList_cons] at a2
      exact ⟨.bind a1.1 (.lam (modeOr ‹_›) a2.1), by simp [compTriples, a1.2, a2.2]⟩
  | if_ t1 t2 t3 ih1 ih2 ih3 =>
      refine ⟨fun m Γ τ h => ?_, fun _ e => by cases e⟩
      simp only [infer] at h
      split at h <;> try (cases h; done)
      split at h <;> cases h
      rename_i e; subst e
      have a1 := ih1.1 _ _ _ ‹_›
      have a2 := ih2.1 _ _ _ ‹_›
      have a3 := ih3.1 _ _ _ ‹_›
      exact ⟨.if_ a1.1 a2.1 a3.1, by simp [compTriples, a1.2, a2.2, a3.2]⟩
  | label t1 t2 ih1 ih2 =>
      refine ⟨fun m Γ τ h => ?_, fun _ e => by cases e⟩
      simp only [infer] at h
      split at h <;> cases h
      have a1 := ih1.1 _ _ _ ‹_›
      have a2 := ih2.1 _ _ _ ‹_›
      exact ⟨.label a1.1 a2.1, by simp [compTriples, a1.2, a2.2]⟩
  | labelOf t ih =>
      refine ⟨fun m Γ τ h => ?_, fun _ e => by cases e⟩
      simp only [infer] at h
      split at h <;> cases h
      have a1 := ih.1 _ _ _ ‹_›
      exact ⟨.labelOf a1.1, a1.2⟩
  | unlabel t ih =>
      refine ⟨fun m Γ τ h => ?_, fun _ e => by cases e⟩
      simp only [infer] at h
      split at h <;> try (cases h; done)
      split at h <;> cases h
      have a1 := ih.1 _ _ _ ‹_›
      exact ⟨.unlabel a1.1 ‹_›, a1.2⟩
  | lowerClearance t ih =>
      refine ⟨fun m Γ τ h => ?_, fun _ e => by cases e⟩
      simp only [infer] at h
      split at h <;> cases h
      have a1 := ih.1 _ _ _ ‹_›
      exact ⟨.lowerClearance a1.1, a1.2⟩
  | toLabeled t1 t2 ih1 ih2 =>
      refine ⟨fun m Γ τ h => ?_, fun _ e => by cases e⟩
      simp only [infer] at h
      split at h <;> try (cases h; done)
      split at h <;> cases h
      rename_i hg
      have a1 := ih1.1 _ _ _ ‹_›
      rcases hg.2 with h2 | ⟨h2, hN⟩
      · have a2 := ih2.1 _ _ _ h2
        exact ⟨.toLabeledL a1.1 a2.1 hg.1, by simp [compTriples, a1.2, a2.2]⟩
      · have a2 := ih2.1 _ _ _ h2
        exact ⟨.toLabeledH a1.1 a2.1 hg.1 hN, by simp [compTriples, a1.2, a2.2]⟩
  | store t1 t2 ih1 ih2 =>
      refine ⟨fun m Γ τ h => ?_, fun _ e => by cases e⟩
      simp only [infer] at h
      split at h <;> try (cases h; done)
      split at h <;> cases h
      rename_i hg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      have a1 := ih1.1 _ _ _ ‹_›
      have a2 := ih2.1 _ _ _ ‹_›
      exact ⟨.store a1.1 hg.1.1 a2.1 hg.1.2 hg.2, by simp [compTriples, a1.2, a2.2]⟩
  | fetch t1 t2 ih1 ih2 =>
      refine ⟨fun m Γ τ h => ?_, fun _ e => by cases e⟩
      simp only [infer] at h
      split at h <;> try (cases h; done)
      split at h <;> cases h
      rename_i hg
      simp only [Bool.and_eq_true] at hg
      have a1 := ih1.1 _ _ _ ‹_›
      have a2 := ih2.1 _ _ _ ‹_›
      exact ⟨.fetch a1.1 hg.1 a2.1 hg.2, by simp [compTriples, a1.2, a2.2]⟩
  | joinOp t1 t2 ih1 ih2 =>
      refine ⟨fun m Γ τ h => ?_, fun _ e => by cases e⟩
      simp only [infer] at h
      split at h <;> cases h
      have a1 := ih1.1 _ _ _ ‹_›
      have a2 := ih2.1 _ _ _ ‹_›
      exact ⟨.joinOp a1.1 a2.1, by simp [compTriples, a1.2, a2.2]⟩
  | meetOp t1 t2 ih1 ih2 =>
      refine ⟨fun m Γ τ h => ?_, fun _ e => by cases e⟩
      simp only [infer] at h
      split at h <;> cases h
      have a1 := ih1.1 _ _ _ ‹_›
      have a2 := ih2.1 _ _ _ ‹_›
      exact ⟨.meetOp a1.1 a2.1, by simp [compTriples, a1.2, a2.2]⟩
  | _ => exact ⟨fun m Γ τ h => by simp [infer] at h, fun _ e => by cases e⟩

/-- **Soundness of the checker.** -/
theorem infer_sound {m : Option Label} {Γ : List LTy} {t : Term} {τ : LTy}
    (h : infer T ell B N m Γ t = some τ) : HT T ell B N false m (Ctx.ofList Γ) t τ :=
  ((infer_sound_aux t).1 m Γ τ h).1

/-- A checked program is a closed low-mode function from its input type
    and has no `comp` nodes. -/
theorem WT_sound {τ : LTy} {t : Term} (h : WT T ell B N τ t = true) :
    (∃ σ, HT T ell B N false none Ctx.nil t (.fn τ σ)) ∧ compTriples t = [] := by
  cases t with
  | lam b =>
      simp only [WT] at h
      split at h <;> try (cases h; done)
      rename_i a hb
      have := (infer_sound_aux b).1 _ _ _ hb
      rw [Ctx.ofList_cons] at this
      exact ⟨⟨_, .lam (.inl rfl) this.1⟩, this.2⟩
  | _ => simp [WT] at h

end

/-- **Checked programs with secret-dependent blocks are `Good`** for
    every `fuel ≥ N`, where `N` bounds the size of high block bodies
    (`N = blk t` always suffices for the size checks).  If `t` checks
    against the types of both inputs and the starting label is below
    `ℓ`, the two initial configurations of the CTA game satisfy the
    semantic hypothesis of `Sim.cta_le_cca`: block results are typed
    (`NI.RetTyped`), every low step returns to low within `fuel`, and
    store/fetch redexes are flat. -/
theorem good_of_typedHigh (T : Label → LTy) (ell : Label) (fuel B N : Nat) (lc lr : Label)
    (t : Term) (v0 v1 : Val) (l0 l1 : Label) (hlc : labelLeDec lc ell = true) (hN : N ≤ fuel)
    (h0 : WT T ell B N (.labeled (vty v0) l0) t = true)
    (h1 : WT T ell B N (.labeled (vty v1) l1) t = true) :
    Good ell fuel B ⟨lc, lr, .app t (.val (.labeled v0 l0))⟩
      ⟨lc, lr, .app t (.val (.labeled v1 l1))⟩ := by
  obtain ⟨σ0, t0⟩ := (WT_sound h0).1
  obtain ⟨σ1, t1⟩ := (WT_sound h1).1
  exact good_of_st hN hlc hlc (.inl ⟨hlc, σ0, .app t0 (.val rfl)⟩)
    (.inl ⟨hlc, σ1, .app t1 (.val rfl)⟩)

/-! ## The headline with secret-dependent blocks -/

variable {Msg Sig PKe SKe PKs SKs : Type}

/-- **The syntactic hypothesis on a choice** `(t, v0, v1, S, G)` for
    programs with secret-dependent blocks: the inputs are
    low-equivalent; for some assignment `T` of result types to block
    labels, `t` passes the checker `WT` (with size bound `blk t`) at the
    type of either input; the fuel covers the largest block,
    `blk t ≤ fuel`; and the strategy writes labels of at most `B`
    confidentiality categories. -/
def ChoiceTypedHigh {PK SK : Type} (ell : Label) (B fuel : Nat) (ch : Choice Msg PK SK) : Prop :=
  lowEquivC ell ch.2.1 ch.2.2.1 ∧
  (∃ T : Label → LTy,
    WT T ell B (blk ch.1) (.labeled (vty ch.2.1.1) ch.2.1.2) ch.1 = true ∧
    WT T ell B (blk ch.1) (.labeled (vty ch.2.2.1.1) ch.2.2.1.2) ch.1 = true) ∧
  blk ch.1 ≤ fuel ∧
  (∀ keys h ext, ext ∈ (ch.2.2.2.1 keys h).map Prod.fst →
    ∀ m l vk, Interaction.putBits m l vk ∈ ext → l.C.length ≤ B)

/-- A typed choice is admissible (`Sim.ChoiceOK`) for every keystore
    whose start label is below `ℓ`. -/
theorem choiceOK_of_typedHigh {PK SK : Type} {ell : Label} {B fuel : Nat}
    (P : Keystore PK SK) {ch : Choice Msg PK SK} (h : ChoiceTypedHigh ell B fuel ch)
    (hP : labelLeDec (startLabel P) ell = true) : ChoiceOK ell fuel B P ch := by
  obtain ⟨h1, ⟨T, w0, w1⟩, hf, h4⟩ := h
  exact ⟨h1, (WT_sound w0).2, good_of_typedHigh T ell fuel B _ _ _ _ _ _ _ _ hP hf w0 w1, h4⟩

/-- **Theorem 5.3, reduction form, for typed programs with
    secret-dependent `toLabeled` blocks.**  As `Sim.cta_le_cca`, with
    the semantic `ChoiceOK`/`Good` replaced by the syntactic
    `ChoiceTypedHigh` (which includes the fuel hypothesis
    `blk t ≤ fuel`); the adversary controls at least one principal. -/
theorem cta_le_cca_typedHigh [DecidableEq Msg] [Inhabited Msg]
    (ce : Cryptosystem Msg Msg Sig PKe SKe) (sg : Cryptosystem Msg Msg Sig PKs SKs)
    (codec : Codec Msg Sig) (P0 : Keystore (PKe × PKs) (SKe × SKs))
    (A : Adversary Msg (PKe × PKs) (SKe × SKs)) (ps : List Principal) (j fuel B n : Nat)
    (hG : Dist.totalWeight (ce.gen n) ≈ Frac.one)
    (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hS : ∀ sk m, Dist.totalWeight (sg.sign sk m) ≈ Frac.one)
    (hcorr : ∀ pk sk, (pk, sk) ∈ (ce.gen n).map Prod.fst → ∀ m c,
      c ∈ (ce.enc pk m).map Prod.fst → ce.dec sk c = m)
    (hdisj : ∀ p ∈ ps, p ∉ domPrins P0) (hpriv : ∀ e ∈ P0, e.2.2.isSome = true)
    (hP0 : P0 ≠ [])
    (hA : ∀ P', P' ∈ (genKeystoreOf (pairCS ce sg) ps n).map Prod.fst →
      ∀ ch, ch ∈ (A ((P0 ++ P').map fun e => e.2.1)).map Prod.fst →
        ChoiceTypedHigh (authorityLabel P0) B fuel ch) :
    ctaAdv (pairCS ce sg) codec P0 A ps j fuel n ≤
      Frac.mul ⟨(j * B + 1) * (j * qLow fuel B + 1), 1, Nat.one_pos⟩
        (ccaAdvantage ce (cStar ce (j * B + 1)
          (fun pks => toC (simProg ce sg codec P0 A ps j fuel B n) pks 0 (j * qLow fuel B + 1))
          (Nat.succ_pos _) (Nat.succ_pos _) n) n) := by
  have hne : privPrins P0 ≠ [] := by
    cases P0 with
    | nil => exact absurd rfl hP0
    | cons e P => simp [privPrins, List.filter_cons, hpriv e (List.mem_cons_self _ _)]
  exact cta_le_cca ce sg codec P0 A ps j fuel B n hG hE hS hcorr hdisj hpriv fun P' hP' ch hch =>
    choiceOK_of_typedHigh _ (hA P' hP' ch hch) (start_low P0 P' hne)

/-! ## A concrete instance: compute on a secret in a block, store the result -/

namespace Demo
open Store.Regress (lh kk)
open Typing.Demo (la)

/-- `λx. toLabeled {p} (unlabel x >>= λb. if b then ret false else ret true)
       >>= λy. store k y`:
    negate the secret bit inside a `toLabeled` block at the secret's
    label `{p}`, then store the labeled result. -/
def progH : Term :=
  .lam (.bind
    (.toLabeled (.labLit lh)
      (.bind (.unlabel (.var 0))
        (.lam (.if_ (.var 0) (.ret (.val (.bool false))) (.ret (.val (.bool true)))))))
    (.lam (.store (.val kk) (.var 0))))

/-- Block results are booleans. -/
def TB : Label → LTy := fun _ => .bool

/-- The fuel bound of `progH`. -/
theorem progH_blk : blk progH = 15 := by decide

/-- `progH` passes the checker at the type of a secret bit `⟨b : {p}⟩`. -/
theorem progH_WT : WT TB la 3 (blk progH) (.labeled .bool lh) progH = true := by decide

/-- The secret-oblivious checker of `Typing` rejects it. -/
theorem progH_not_WT : Typing.WT la 3 (.labeled .bool lh) progH = false := by decide

/-- The checker rejects a `store` inside the secret-dependent block. -/
theorem storeInBlock_not_WT :
    WT TB la 3 100 (.labeled .bool lh)
      (.lam (.toLabeled (.labLit lh) (.bind (.unlabel (.var 0))
        (.lam (.bind (.store (.val kk) (.var 1)) (.lam (.ret (.val (.bool true))))))))) = false := by
  decide

set_option maxRecDepth 100000 in
/-- `progH` really leaves the low state: from the game's initial labels
    (`Start`/`Clr` of the keystore `{a, p}`) on the secret `true`, the
    current label is above `ℓ = la` after 3 steps (inside the block),
    low again after 9, the store redex carries the negated bit at `{p}`,
    and the run ends in `done ()`. -/
theorem progH_runs :
    let st : Label := ⟨[["a", "p"]], [["a"], ["p"]], [["a"], ["p"]]⟩
    let cl : Label := ⟨[["a"], ["p"]], [["a", "p"]], [["a", "p"]]⟩
    let run := fun i => NI.iter la (fun _ v _ => v) i
      ⟨st, cl, .app progH (.val (.labeled (.bool true) lh))⟩
    labelLeDec (run 3).lcur la = false ∧ labelLeDec (run 9).lcur la = true ∧
    (run 13).term = .store (.val kk) (.val (.labeled (.bool false) lh)) ∧
    (run 15).term = .done (.val .unit) := by
  decide

/-- The adversary choosing `progH` on the secret bits `false`/`true` at
    `{p}`, with an arbitrary strategy and guesser. -/
def highAdv {Msg PK SK : Type} (S : List (Clause × SK) → Strategy Msg PK)
    (G : List (Clause × SK) → Hist Msg PK → Dist Bool) : Adversary Msg PK SK :=
  fun _ => Dist.pure (progH, (.bool false, lh), (.bool true, lh), S, G)

/-- **The headline bound for a program that computes on a secret inside
    a `toLabeled` block**, from the type checker alone, for every
    `fuel ≥ 15 = blk progH`. -/
theorem high_le_cca [DecidableEq Msg] [Inhabited Msg]
    (ce : Cryptosystem Msg Msg Sig PKe SKe) (sg : Cryptosystem Msg Msg Sig PKs SKs)
    (codec : Codec Msg Sig) (pka : PKe × PKs) (ska : SKe × SKs)
    (S : List (Clause × (SKe × SKs)) → Strategy Msg (PKe × PKs))
    (G : List (Clause × (SKe × SKs)) → Hist Msg (PKe × PKs) → Dist Bool) (j fuel n : Nat)
    (hfuel : 15 ≤ fuel)
    (hG : Dist.totalWeight (ce.gen n) ≈ Frac.one)
    (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hS : ∀ sk m, Dist.totalWeight (sg.sign sk m) ≈ Frac.one)
    (hcorr : ∀ pk sk, (pk, sk) ∈ (ce.gen n).map Prod.fst → ∀ m c,
      c ∈ (ce.enc pk m).map Prod.fst → ce.dec sk c = m)
    (hSB : ∀ keys h ext, ext ∈ (S keys h).map Prod.fst →
      ∀ m l vk, Interaction.putBits m l vk ∈ ext → l.C.length ≤ 3) :
    ctaAdv (pairCS ce sg) codec [("a", (pka, some ska))] (highAdv S G) ["p"] j fuel n ≤
      Frac.mul ⟨(j * 3 + 1) * (j * qLow fuel 3 + 1), 1, Nat.one_pos⟩
        (ccaAdvantage ce (cStar ce (j * 3 + 1)
          (fun pks => toC (simProg ce sg codec [("a", (pka, some ska))] (highAdv S G) ["p"]
            j fuel 3 n) pks 0 (j * qLow fuel 3 + 1))
          (Nat.succ_pos _) (Nat.succ_pos _) n) n) := by
  refine cta_le_cca_typedHigh ce sg codec _ _ _ j fuel 3 n hG hE hS hcorr (by simp [domPrins])
    (by simp) (by simp) ?_
  intro P' _ ch hch
  have := mem_pure hch; subst this
  refine ⟨⟨rfl, rfl, fun hc => ?_⟩, ⟨TB, progH_WT, progH_WT⟩, by rw [progH_blk]; exact hfuel, hSB⟩
  exfalso
  have := hc (fun p => p == "a")
    (by simp [authorityLabel, maxFormula, privPrins, evalCNF, evalClause])
  simp [lh, evalCNF, evalClause] at this

end Demo

end TypingHigh

#print axioms TypingHigh.high_progress
#print axioms TypingHigh.good_of_typedHigh
#print axioms TypingHigh.cta_le_cca_typedHigh
#print axioms TypingHigh.Demo.progH_WT
#print axioms TypingHigh.Demo.high_le_cca
