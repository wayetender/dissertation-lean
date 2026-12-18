import Headline

/-! # A type system implying `Sim.Good` (Layer 5)

`Sim.Good`, the program hypothesis of `Sim.cta_le_cca`, is semantic.
This file gives one syntactic judgment and a decidable checker for it.

* `LTy`: simple types whose `labeled` and `lbl` (singleton label) types
  carry literal labels.
* `HT T ℓ B N f m Γ t τ`: the judgment, indexed by a *mode* `m`.
  - `none` is **low** code: the current label stays below the observer
    label `ℓ`.  The whole language except `getLabel`/`getClearance`,
    with `unlabel` only at labels `⊑ ℓ`, flat `store`s of at most `B`
    categories, flat-keyed `fetch`es with base-type defaults.  Low code
    may get stuck or diverge (`fix`): it does so at a low label.
  - `some (p, L)` is the body of a **high block** (`toLabeled`): the
    current label stays `⊑ p`, and `p ⊑ L ⊑` clearance.  High code must
    never get stuck, so every guard is discharged statically:
    `unlabel` at labels `⊑ p`; `label l` with `p ⊑ l ⊑ L`; a nested
    `toLabeled l` with `p ⊑ p' ⊑ l ⊑ L`, whose body runs at bound `p'`;
    `fetch` when its guard `ℓ.A ⇒ l.A` holds; `ret` of values, `bind`,
    `if`, `labelOf`, `join`/`meet`; `lam`/`app` at every type, where a
    parameter of function or computation type occurs at most once.
    Not typed in high mode: `store` (its guard `lcur ⊑ ℓ` fails at a
    high label, and a stuck high block never returns to low),
    `lowerClearance`, `fix` (no termination bound).
  The bound `p` is fixed per block (no flow-sensitivity): it is raised
  only by entering a nested block.
* `T : Label → LTy` gives every block label its ground result type;
  this is the uniqueness argument behind `NI.RetTyped`.
* `sz`: the structural measure.  Every step inside a stack of high
  blocks makes progress and decreases it (`high_progress`, `fr_step`),
  so an outermost block whose body has size `< N` is back at its saved
  low label within `N` steps; `blk t` is the canonical `N`.
* `infer`/`WT`: the checker, sound for `HT` (`infer_sound`).  It takes
  annotations `Ann`: result type and label bound of each block label,
  parameter types of free-standing lambdas.
* `good_of_typed`, `cta_le_cca_typed`: `Sim.Good` and the headline for
  checked programs, for every `fuel ≥ N`.  A program whose blocks all
  check in low mode (the secret-oblivious fragment) checks with
  `N = 0`, hence for every fuel.
* `Demo`: a checked program per construct, and rejected variants. -/

namespace Typing
open OP Sim Store CCA

/-! ## Types, the measure -/

/-- Simple types with literal labels: `labeled τ l` is the type of
    `⟨v : l⟩`, `lbl l` the singleton type of the label `l`. -/
inductive LTy where
  | unit | bool | str
  | pair : LTy → LTy → LTy
  | labeled : LTy → Label → LTy
  | lbl : Label → LTy
  | fn : LTy → LTy → LTy
  | lio : LTy → LTy
  deriving DecidableEq, Repr

/-- The type of a ground value. -/
def vty : Val → LTy
  | .unit => .unit
  | .bool _ => .bool
  | .str _ => .str
  | .pair a b => .pair (vty a) (vty b)
  | .labeled v l => .labeled (vty v) l

/-- Flat types: no labeled component, no functions/labels/computations. -/
def flatTy : LTy → Bool
  | .unit | .bool | .str => true
  | .pair a b => flatTy a && flatTy b
  | _ => false

/-- Base types: determined by the `valType` tag. -/
def baseTy : LTy → Bool
  | .unit | .bool | .str => true
  | _ => false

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

def isVar : Term → Bool
  | .var _ => true
  | _ => false

/-- Free occurrences of variable `n`. -/
def occ : Nat → Term → Nat
  | n, .var m => if m = n then 1 else 0
  | n, .lam t => occ (n + 1) t
  | n, .fix t | n, .ret t | n, .done t | n, .labelOf t | n, .unlabel t | n, .lowerClearance t
  | n, .comp _ _ _ t => occ n t
  | n, .app a b | n, .bind a b | n, .label a b | n, .toLabeled a b | n, .store a b
  | n, .fetch a b | n, .joinOp a b | n, .meetOp a b => occ n a + occ n b
  | n, .if_ a b c => occ n a + occ n b + occ n c
  | _, _ => 0

/-- **The structural measure**, weighted so that every step inside a
    high block decreases it. -/
def sz : Term → Nat
  | .var _ | .val _ | .labLit _ | .getLabel | .getClearance => 1
  | .lam t | .fix t | .lowerClearance t => sz t + 1
  | .done t => sz t + 2
  | .ret t => sz t + 3
  | .labelOf t | .unlabel t | .comp _ _ _ t => sz t + 4
  | .app a b | .bind a b | .store a b | .joinOp a b | .meetOp a b => sz a + sz b + 1
  | .label a b | .toLabeled a b | .fetch a b => sz a + sz b + 4
  | .if_ a b c => sz a + sz b + sz c + 1

/-- **The canonical fuel bound** `f(t)`: one more than the size of the
    largest `toLabeled` body of `t` (0 if there is none). -/
def blk : Term → Nat
  | .toLabeled a b => max (sz b + 1) (max (blk a) (blk b))
  | .lam t | .fix t | .done t | .lowerClearance t | .comp _ _ _ t | .ret t | .labelOf t
  | .unlabel t => blk t
  | .app a b | .bind a b | .label a b | .store a b | .fetch a b | .joinOp a b
  | .meetOp a b => max (blk a) (blk b)
  | .if_ a b c => max (blk a) (max (blk b) (blk c))
  | _ => 0

theorem flat_vty (v : Val) : NI.flat v = flatTy (vty v) := by
  induction v <;> simp_all [NI.flat, flatTy, vty]

theorem vty_base {τ : LTy} {v w : Val} (hb : baseTy τ = true) (hv : vty v = τ)
    (hw : valType w = valType v) : vty w = τ := by
  subst hv
  cases v <;> simp [vty, baseTy] at hb <;> cases w <;> simp_all [vty, valType]

theorem vty_ground (v : Val) : groundTy (vty v) = true := by cases v <;> rfl

theorem valType_of_vty {v w : Val} (h : vty v = vty w) : valType v = valType w := by
  cases v <;> cases w <;> simp [vty] at h <;> rfl

theorem lit_shift {s : Term} (c : Nat) (h : lit s = true) : lit (Term.shift c s) = true := by
  cases s <;> simp [lit] at h <;> rfl

theorem sz_lit {s : Term} (h : lit s = true) : sz s = 1 := by
  cases s <;> simp [lit] at h <;> rfl

theorem lit_value {s : Term} (h : lit s = true) : isValue s = true := by
  cases s <;> simp [lit] at h <;> rfl

theorem sz_pos (t : Term) : 0 < sz t := by cases t <;> simp only [sz] <;> omega

theorem sz_shift (t : Term) : ∀ c, sz (Term.shift c t) = sz t := by
  induction t <;> intro c <;> simp only [Term.shift, sz, *]
  split <;> rfl

/-- Substitution replaces each occurrence of the variable (weight 1). -/
theorem sz_subst (t : Term) : ∀ n s, sz (Term.subst t n s) = sz t + occ n t * (sz s - 1) := by
  induction t <;> intro n s <;>
    simp only [Term.subst, sz, occ, sz_shift, Nat.add_mul, Nat.zero_mul, *] <;> try omega
  have := sz_pos s
  split
  · omega
  · split <;> simp [sz]

theorem sz_plug (E : ECtx) {a b : Term} (h : sz a < sz b) : sz (plug E a) < sz (plug E b) := by
  induction E <;> simp only [plug, sz] <;> first | exact h | omega

theorem occ_shift_lt (t : Term) : ∀ k c, k < c → occ k (Term.shift c t) = occ k t := by
  induction t <;> intro k c h <;> simp only [Term.shift, occ] <;>
    first | rfl | simp only [*] | skip
  · split <;> simp only [occ] <;> split <;> split <;> first | rfl | omega
  · rename_i ih; exact ih _ _ (by omega)

theorem occ_shift_ge (t : Term) : ∀ k c, c ≤ k → occ (k + 1) (Term.shift c t) = occ k t := by
  induction t <;> intro k c h <;> simp only [Term.shift, occ] <;>
    first | rfl | simp only [*] | skip
  · split <;> simp only [occ] <;> split <;> split <;> first | rfl | omega
  · rename_i ih; exact ih _ _ (by omega)

theorem occ_shift_eq (t : Term) : ∀ c, occ c (Term.shift c t) = 0 := by
  induction t <;> intro c <;> simp only [Term.shift, occ] <;> first | rfl | simp only [*] | skip
  split <;> simp only [occ] <;> split <;> first | rfl | omega

theorem occ_subst (t : Term) : ∀ k n s, k < n → occ k s = 0 →
    occ k (Term.subst t n s) = occ k t := by
  induction t <;> intro k n s h hs <;> simp only [Term.subst, occ] <;>
    first | rfl | simp only [*] | skip
  · split
    · rw [hs]; split <;> first | rfl | omega
    · split <;> simp only [occ] <;> split <;> split <;> first | rfl | omega
  · rename_i ih; exact ih _ _ _ (by omega) (by rw [occ_shift_ge _ _ _ (Nat.zero_le _)]; exact hs)

theorem isVar_shift {t : Term} (c : Nat) (h : isVar t = true) :
    isVar (Term.shift c t) = true := by
  cases t <;> simp [isVar] at h; simp only [Term.shift]; split <;> rfl

theorem le_trans' {a b c : Label} (h1 : labelLeDec a b = true) (h2 : labelLeDec b c = true) :
    labelLeDec a c = true := by
  rw [labelLeDec_iff] at *; exact labelLe_trans h1 h2

theorem evalCNF_cor_elim (v : Principal → Bool) {F G : CNF} (h : evalCNF v (cor F G) = true) :
    evalCNF v F = true ∨ evalCNF v G = true := by
  cases hF : evalCNF v F with
  | true => exact .inl rfl
  | false =>
      right
      have : ∃ cl ∈ F, evalClause v cl = false := Classical.byContradiction fun hn => by
        have h2 : evalCNF v F = true := (evalCNF_eq_true v F).mpr fun cl hcl => by
          cases hh : evalClause v cl with
          | true => rfl
          | false => exact absurd ⟨cl, hcl, hh⟩ hn
        rw [h2] at hF; cases hF
      obtain ⟨cl, hcl, hv⟩ := this
      rw [evalCNF_eq_true] at h ⊢
      intro dl hdl
      have := h (cl ++ dl) (by
        unfold cor; exact List.mem_bind.mpr ⟨cl, hcl, List.mem_map.mpr ⟨dl, hdl, rfl⟩⟩)
      simpa [evalClause_append, hv] using this

/-- The join of two labels below `q` is below `q`. -/
theorem low_join {a l q : Label} (ha : labelLeDec a q = true) (hl : labelLeDec l q = true) :
    labelLeDec (labelJoin a l) q = true := by
  rw [labelLeDec_iff] at *
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨l1, l2, l3⟩ := hl
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · show evalCNF v (cand a.C l.C) = true
    rw [evalCNF_cand, a1 v hv, l1 v hv]; rfl
  · exact (evalCNF_cor_elim v hv).elim (a2 v) (l2 v)
  · exact (evalCNF_cor_elim v hv).elim (a3 v) (l3 v)

/-! ## Contexts and modes -/

/-- Typing contexts (de Bruijn). -/
abbrev Ctx := Nat → Option LTy

def Ctx.nil : Ctx := fun _ => none
def Ctx.cons (a : LTy) (Γ : Ctx) : Ctx
  | 0 => some a
  | n + 1 => Γ n

/-- Keep an entry only at data types. -/
def dat (o : Option LTy) : Option LTy := o.bind fun τ => if dataTy τ then some τ else none

/-- The context of a high block body: only data-typed variables cross a
    block boundary (they are replaced by literals, of size 1). -/
def Ctx.data (Γ : Ctx) : Ctx := fun n => dat (Γ n)

def Ctx.ofList (L : List (Option LTy)) : Ctx := fun n => (L[n]?).getD none

theorem dat_some {o : Option LTy} {σ : LTy} :
    dat o = some σ ↔ o = some σ ∧ dataTy σ = true := by
  cases o with
  | none => simp [dat]
  | some τ =>
      simp only [dat, Option.bind]
      split <;> rename_i h <;> simp only [Option.some.injEq] <;>
        constructor <;> (try rintro ⟨rfl, h'⟩) <;> (try rintro rfl) <;> simp_all

theorem Ctx.ofList_cons (a : LTy) (L : List (Option LTy)) :
    Ctx.ofList (some a :: L) = Ctx.cons a (Ctx.ofList L) := by
  funext n; cases n <;> simp [Ctx.ofList, Ctx.cons]

theorem Ctx.data_ofList (L : List (Option LTy)) :
    (Ctx.ofList L).data = Ctx.ofList (L.map dat) := by
  funext n
  simp only [Ctx.data, Ctx.ofList, List.getElem?_map]
  cases L[n]? <;> rfl

/-- Modes: `none` is low code; `some (p, L)` is the body of a high
    block, where the current label stays `⊑ p ⊑ L ⊑` clearance. -/
abbrev Mode := Option (Label × Label)

/-- The bound on the current label. -/
def Mode.pc (ell : Label) : Mode → Label
  | none => ell
  | some (p, _) => p

/-- The lower bound on the clearance inside a block labelled `l`
    entered from this mode. -/
def Mode.clr (l : Label) : Mode → Label
  | none => l
  | some (_, L) => L

/-- May `label l` run in this mode without getting stuck? -/
def Mode.inb (m : Mode) (l : Label) : Bool :=
  match m with
  | none => true
  | some (p, L) => labelLeDec p l && labelLeDec l L

/-- May a high block labelled `l`, with body bound `p1`, be entered? -/
def enter (ell : Label) (m : Mode) (l p1 : Label) : Bool :=
  labelLeDec p1 l && match m with
    | none => labelLeDec ell p1 || labelLeDec l p1
    | some (p, L) => labelLeDec p p1 && labelLeDec l L

/-! ## The judgment -/

/-- **The moded typing judgment.**  `T` gives each block label its
    result type, `N` bounds the size of high block bodies entered from
    low code, the flag `f` enables the ghost rule `compH` (a running
    high block; used only to type whole configurations). -/
inductive HT (T : Label → LTy) (ell : Label) (B N : Nat) (f : Bool) :
    Mode → Ctx → Term → LTy → Prop
  | val {m Γ v τ} (h : vty v = τ) : HT T ell B N f m Γ (.val v) τ
  | var {m Γ n τ} (h : Γ n = some τ) : HT T ell B N f m Γ (.var n) τ
  | lam {m Γ t a b} (hm : m = none ∨ dataTy a = true ∨ occ 0 t ≤ 1)
      (h : HT T ell B N f m (Ctx.cons a Γ) t b) : HT T ell B N f m Γ (.lam t) (.fn a b)
  | app {m Γ t1 t2 a b} (h1 : HT T ell B N f m Γ t1 (.fn a b)) (h2 : HT T ell B N f m Γ t2 a) :
      HT T ell B N f m Γ (.app t1 t2) b
  | fix {Γ t a} (hd : dataTy a = false) (h : HT T ell B N f none Γ t (.fn a a)) :
      HT T ell B N f none Γ (.fix t) a
  | if_ {m Γ t1 t2 t3 a} (h1 : HT T ell B N f m Γ t1 .bool) (h2 : HT T ell B N f m Γ t2 a)
      (h3 : HT T ell B N f m Γ t3 a) : HT T ell B N f m Γ (.if_ t1 t2 t3) a
  | ret {m Γ t a} (hm : m = none ∨ isValue t = true ∨ isVar t = true)
      (h : HT T ell B N f m Γ t a) : HT T ell B N f m Γ (.ret t) (.lio a)
  | done {m Γ t a} (hv : isValue t = true) (h : HT T ell B N f m Γ t a) :
      HT T ell B N f m Γ (.done t) (.lio a)
  | bind {m Γ t1 t2 a b} (h1 : HT T ell B N f m Γ t1 (.lio a))
      (h2 : HT T ell B N f m Γ t2 (.fn a (.lio b))) : HT T ell B N f m Γ (.bind t1 t2) (.lio b)
  | labLit {m Γ l} : HT T ell B N f m Γ (.labLit l) (.lbl l)
  | label {m Γ t1 t2 a l} (h1 : HT T ell B N f m Γ t1 (.lbl l)) (h2 : HT T ell B N f m Γ t2 a)
      (hl : m.inb l = true) (hg : m = none ∨ groundTy a = true) :
      HT T ell B N f m Γ (.label t1 t2) (.lio (.labeled a l))
  | labelOf {m Γ t a l} (h : HT T ell B N f m Γ t (.labeled a l)) :
      HT T ell B N f m Γ (.labelOf t) (.lio (.lbl l))
  | unlabel {m Γ t a l} (h : HT T ell B N f m Γ t (.labeled a l))
      (hl : labelLeDec l (m.pc ell) = true) : HT T ell B N f m Γ (.unlabel t) (.lio a)
  | lowerClearance {Γ t l} (h : HT T ell B N f none Γ t (.lbl l)) :
      HT T ell B N f none Γ (.lowerClearance t) (.lio .unit)
  | toLabeledL {Γ t1 t2 l} (h1 : HT T ell B N f none Γ t1 (.lbl l))
      (h2 : HT T ell B N f none Γ t2 (.lio (T l))) (hg : groundTy (T l) = true) :
      HT T ell B N f none Γ (.toLabeled t1 t2) (.lio (.labeled (T l) l))
  | toLabeledH {m Γ t1 t2 l p1} (h1 : HT T ell B N f m Γ t1 (.lbl l))
      (h2 : HT T ell B N f (some (p1, m.clr l)) Γ.data t2 (.lio (T l)))
      (hg : groundTy (T l) = true) (he : enter ell m l p1 = true) (hN : m = none → sz t2 < N) :
      HT T ell B N f m Γ (.toLabeled t1 t2) (.lio (.labeled (T l) l))
  | compL {Γ t l1 l3 l2} (hl : labelLeDec l1 ell = true)
      (h : HT T ell B N f none Γ t (.lio (T l2))) (hg : groundTy (T l2) = true) :
      HT T ell B N f none Γ (.comp l1 l3 l2 t) (.lio (.labeled (T l2) l2))
  | compH {m m' Γ t l1 l3 l2} (hh : f = true) (h : HT T ell B N f m' Γ.data t (.lio (T l2)))
      (hg : groundTy (T l2) = true) :
      HT T ell B N f m Γ (.comp l1 l3 l2 t) (.lio (.labeled (T l2) l2))
  | store {Γ t1 t2 k a l} (h1 : HT T ell B N f none Γ t1 k) (hk : flatTy k = true)
      (h2 : HT T ell B N f none Γ t2 (.labeled a l)) (ha : flatTy a = true)
      (hB : l.I.length + l.C.length ≤ B) : HT T ell B N f none Γ (.store t1 t2) (.lio .unit)
  | fetch {m Γ t1 t2 k a l} (h1 : HT T ell B N f m Γ t1 k) (hk : flatTy k = true)
      (h2 : HT T ell B N f m Γ t2 (.labeled a l)) (ha : baseTy a = true)
      (hm : m = none ∨ impDec ell.A l.A = true) :
      HT T ell B N f m Γ (.fetch t1 t2) (.lio (.labeled a l))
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
theorem mono {f : Bool} {m : Mode} {Γ : Ctx} {t : Term} {τ : LTy}
    (h : HTy false m Γ t τ) : HTy f m Γ t τ := by
  induction h with
  | compH hh => cases hh
  | toLabeledH _ _ hg he hN i1 i2 => exact .toLabeledH i1 i2 hg he hN
  | _ => constructor <;> assumption

/-- Literals are typed in every mode and context. -/
theorem lit_ty {f : Bool} {m m' : Mode} {Γ Γ' : Ctx} {s : Term} {σ : LTy}
    (hl : lit s = true) (h : HTy f m Γ s σ) : HTy f m' Γ' s σ := by
  cases s with
  | val v => cases h with | val e => exact .val e
  | labLit l => cases h; exact .labLit
  | _ => simp [lit] at hl

/-- A variable outside the context does not occur. -/
theorem occ_of_typed {f : Bool} {m : Mode} {Γ : Ctx} {t : Term} {τ : LTy}
    (h : HTy f m Γ t τ) : ∀ n, Γ n = none → occ n t = 0 := by
  induction h <;> intro n hn <;> simp only [occ] <;>
    first
    | rfl
    | (rename_i h; split <;> simp_all)
    | simp_all [Ctx.cons, Ctx.data, dat]

/-! ## Canonical forms -/

theorem canon_val {f : Bool} {m : Mode} {Γ : Ctx} {t : Term} {τ : LTy}
    (hv : isValue t = true) (h : HTy f m Γ t τ) (hg : groundTy τ = true) :
    ∃ v, t = .val v ∧ vty v = τ := by
  cases h <;> first | exact ⟨_, rfl, ‹_›⟩ | (simp [groundTy] at hg; done) | simp [isValue] at hv

theorem canon_lit {f : Bool} {m : Mode} {Γ : Ctx} {t : Term} {τ : LTy}
    (hv : isValue t = true) (h : HTy f m Γ t τ) (hd : dataTy τ = true) : lit t = true := by
  cases h <;> first | rfl | (simp [dataTy] at hd; done) | simp [isValue] at hv

theorem canon_fn {f : Bool} {m : Mode} {Γ : Ctx} {t : Term} {a b : LTy}
    (hv : isValue t = true) (h : HTy f m Γ t (.fn a b)) : ∃ t', t = .lam t' := by
  cases h <;> first | exact ⟨_, rfl⟩ | (rename_i v e; cases v <;> cases e; done) | simp [isValue] at hv

theorem canon_lio {f : Bool} {m : Mode} {Γ : Ctx} {t : Term} {a : LTy}
    (hv : isValue t = true) (h : HTy f m Γ t (.lio a)) : ∃ w, t = .done w := by
  cases h <;> first | exact ⟨_, rfl⟩ | (rename_i v e; cases v <;> cases e; done) | simp [isValue] at hv

theorem canon_lbl {f : Bool} {m : Mode} {Γ : Ctx} {t : Term} {l : Label}
    (hv : isValue t = true) (h : HTy f m Γ t (.lbl l)) : t = .labLit l := by
  cases h <;> first | rfl | (rename_i v e; cases v <;> cases e; done) | simp [isValue] at hv

/-! ## Weakening and substitution -/

theorem shift_ty {f : Bool} {m : Mode} {Γ : Ctx} {t : Term} {τ : LTy}
    (h : HTy f m Γ t τ) :
    ∀ (Γ' : Ctx) (c : Nat), (∀ n, Γ' (if n < c then n else n + 1) = Γ n) →
      HTy f m Γ' (Term.shift c t) τ := by
  induction h with
  | var h =>
      rename_i m Γ n τ
      intro Γ' c hc
      have := hc n
      simp only [Term.shift]
      split <;> rename_i hn <;> simp only [hn, if_true, if_false] at this <;>
        exact .var (this.trans h)
  | lam hm _ ih =>
      intro Γ' c hc
      refine .lam (hm.imp id (Or.imp id fun h => by rwa [occ_shift_lt _ _ _ (Nat.succ_pos c)]))
        (ih _ (c + 1) fun n => ?_)
      cases n with
      | zero => simp [Ctx.cons]
      | succ n =>
          have := hc n
          by_cases hn : n < c
          · rw [if_pos (by omega)]; rw [if_pos hn] at this; exact this
          · rw [if_neg (by omega)]; rw [if_neg hn] at this; exact this
  | ret hm _ i =>
      intro _ c hc; exact .ret (hm.imp id (Or.imp isValue_shift (isVar_shift c))) (i _ _ hc)
  | done hv _ i => intro _ _ hc; exact .done (isValue_shift hv) (i _ _ hc)
  | toLabeledH _ _ hg he hN i1 i2 =>
      intro _ _ hc
      exact .toLabeledH (i1 _ _ hc) (i2 _ _ fun n => congrArg dat (hc n)) hg he
        (by rw [sz_shift]; exact hN)
  | compH hh _ hg i => intro _ _ hc; exact .compH hh (i _ _ fun n => congrArg dat (hc n)) hg
  | _ => intro _ _ hc; constructor <;> first | assumption | (apply_assumption; exact hc)

/-- The substituted term at a data type is a literal, typed everywhere. -/
theorem sub_data {f : Bool} {m m' : Mode} {Γ' Γ'' : Ctx} {s : Term} {o : Option LTy}
    (hs : ∀ σ, o = some σ → HTy f m Γ' s σ ∧ (dataTy σ = true ∨ m ≠ none → isValue s = true)) :
    ∀ σ, dat o = some σ → lit s = true ∧ HTy f m' Γ'' s σ := by
  intro σ e
  obtain ⟨rfl, hd⟩ := dat_some.mp e
  have hl := canon_lit ((hs _ rfl).2 (.inl hd)) (hs _ rfl).1 hd
  exact ⟨hl, lit_ty hl (hs _ rfl).1⟩

/-- Substitution into a block body keeps its size. -/
theorem sz_sub {f : Bool} {m : Mode} {Γ : Ctx} {t s : Term} {τ : LTy} {o : Option LTy} {n : Nat}
    (h : HTy f m Γ t τ) (hn : Γ n = o) (hl : ∀ σ, o = some σ → lit s = true) :
    sz (Term.subst t n s) = sz t := by
  rw [sz_subst]
  cases o with
  | none => rw [occ_of_typed h n hn]; simp
  | some σ => rw [sz_lit (hl σ rfl)]; simp

theorem data_hc {Γ Γ' : Ctx} {n : Nat} {o : Option LTy}
    (hc : ∀ k, Γ k = if k = n then o else if k > n then Γ' (k - 1) else Γ' k) (k : Nat) :
    Γ.data k = if k = n then dat o else if k > n then Γ'.data (k - 1) else Γ'.data k := by
  simp only [Ctx.data, hc k]; split
  · rfl
  · split <;> rfl

/-- **Substitution.**  The substituted term is typed in the same mode;
    at data types and in high mode it is a value. -/
theorem subst_ty {f : Bool} {m : Mode} {Γ : Ctx} {t : Term} {τ : LTy} (h : HTy f m Γ t τ) :
    ∀ (Γ' : Ctx) (n : Nat) (s : Term) (o : Option LTy),
      (∀ k, Γ k = if k = n then o else if k > n then Γ' (k - 1) else Γ' k) →
      (∀ σ, o = some σ → HTy f m Γ' s σ ∧ (dataTy σ = true ∨ m ≠ none → isValue s = true)) →
      HTy f m Γ' (Term.subst t n s) τ := by
  induction h with
  | var h =>
      rename_i m Γ k τ
      intro Γ' n s o hc hs
      have := hc k
      simp only [Term.subst]
      split
      · rename_i e
        rw [if_pos e, h] at this
        exact (hs _ this.symm).1
      · rename_i e
        rw [if_neg e] at this
        split <;> rename_i hn
        · rw [if_pos hn] at this; exact .var (this ▸ h)
        · rw [if_neg hn] at this; exact .var (this ▸ h)
  | lam hm _ ih =>
      intro Γ' n s o hc hs
      refine .lam (hm.imp id (Or.imp id fun h => ?_)) (ih _ (n + 1) _ o (fun k => ?_) fun σ e =>
        ⟨shift_ty (hs σ e).1 _ 0 fun n => by rw [if_neg (by omega)]; rfl,
          fun h => isValue_shift ((hs σ e).2 h)⟩)
      · rwa [occ_subst _ _ _ _ (Nat.succ_pos n) (occ_shift_eq _ _)]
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
  | ret hm h i =>
      rename_i m Γ t a
      intro Γ' n s o hc hs
      refine .ret ?_ (i _ _ _ _ hc hs)
      rcases hm with rfl | hv | hv
      · exact .inl rfl
      · exact .inr (.inl (isValue_subst hv))
      · by_cases hne : m = none
        · exact .inl hne
        cases t <;> simp [isVar] at hv
        cases h with
        | var hk =>
            right
            simp only [Term.subst]
            split
            · rename_i e
              exact .inl ((hs _ (by rw [← hk, hc, if_pos e])).2 (.inr hne))
            · split <;> exact .inr rfl
  | done hv _ i => intro _ _ _ _ hc hs; exact .done (isValue_subst hv) (i _ _ _ _ hc hs)
  | toLabeledH _ h2 hg he hN i1 i2 =>
      intro _ n s o hc hs
      have hd := fun m' Γ'' => sub_data (m' := m') (Γ'' := Γ'') hs
      exact .toLabeledH (i1 _ _ _ _ hc hs)
        (i2 _ n s (dat o) (data_hc hc) fun σ e => ⟨(hd _ _ σ e).2, fun _ => lit_value (hd none Γ σ e).1⟩)
        hg he fun e => by
          rw [sz_sub h2 (data_hc hc n ▸ if_pos rfl) fun σ e => (hd none Γ σ e).1]; exact hN e
  | compH hh _ hg i =>
      intro _ n s o hc hs
      have hd := fun m' Γ'' => sub_data (m' := m') (Γ'' := Γ'') hs
      exact .compH hh (i _ n s (dat o) (data_hc hc) fun σ e =>
        ⟨(hd _ _ σ e).2, fun _ => lit_value (hd none Γ σ e).1⟩) hg
  | _ =>
      intro _ _ _ _ hc hs
      constructor <;> first | assumption | (apply_assumption <;> assumption)

/-- Substituting a closed argument for variable 0. -/
theorem subst0_ty {f : Bool} {m : Mode} {t s : Term} {a b : LTy}
    (h : HTy f m (Ctx.cons a Ctx.nil) t b) (hs : HTy f m Ctx.nil s a)
    (V : dataTy a = true ∨ m ≠ none → isValue s = true) : HTy f m Ctx.nil (Term.subst t 0 s) b :=
  subst_ty h _ 0 s (some a) (fun k => by cases k <;> simp [Ctx.cons, Ctx.nil])
    fun σ e => by cases e; exact ⟨hs, V⟩

/-- Typing decomposes along evaluation contexts, in the same mode
    (without the ghost rule no frame changes the mode). -/
theorem plug_ty {Γ : Ctx} {E : ECtx} {r : Term} :
    ∀ {m : Mode} {τ : LTy}, HTy false m Γ (plug E r) τ →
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
        | exact .toLabeledH (K f r' h') (mono ‹_›) ‹_› ‹_› ‹_›
        | (constructor <;> first | exact K f r' h' | exact mono ‹_› | assumption)

/-- The hole of a typed plugged term is typed (in some mode). -/
theorem plug_any {f : Bool} {E : ECtx} {r : Term} :
    ∀ {m : Mode} {Γ : Ctx} {τ : LTy}, HTy f m Γ (plug E r) τ → ∃ m' Γ' σ, HTy f m' Γ' r σ := by
  induction E with
  | hole => intro m Γ τ h; exact ⟨m, Γ, τ, h⟩
  | _ => rename_i ih; intro m Γ τ h; simp only [plug] at h; cases h <;> exact ih ‹_›

/-! ## Low steps -/

/-- **Preservation for low redexes.**  A low-mode redex in a low
    configuration steps to a term of the same type in a low
    configuration, or it is a `toLabeled` that enters a high block. -/
theorem redex_pres {F : NI.Oracle} (hF : OracleTy F) {c c' : LIOCfg} {r : Term} {σ : LTy}
    (hr : HTy false none Ctx.nil r σ) (hc : labelLeDec c.lcur ell = true)
    (h : NI.redexStep ell F c r = some c') :
    (HTy false none Ctx.nil c'.term σ ∧ labelLeDec c'.lcur ell = true) ∨
    (∃ l p t2, c'.term = .comp c.lcur c.lclr l t2 ∧ c'.lcur = c.lcur ∧ c'.lclr = c.lclr ∧
      σ = .lio (.labeled (T l) l) ∧ HTy false (some (p, l)) Ctx.nil t2 (.lio (T l)) ∧
      groundTy (T l) = true ∧ sz t2 < N ∧ labelLeDec c.lcur p = true ∧
      labelLeDec p l = true ∧ labelLeDec l c.lclr = true) := by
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
          | app h1 h2 => cases h1 with | lam _ hb => exact .inl ⟨subst0_ty hb h2 fun _ => ‹_›, hc⟩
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
          | toLabeledH h1 h2 hg' he hN =>
              cases h1
              simp only [enter, Bool.and_eq_true, Bool.or_eq_true] at he
              exact .inr ⟨_, _, _, rfl, rfl, rfl, rfl, h2, hg', hN rfl,
                he.2.elim (le_trans' hc) (le_trans' hg.1), he.1, hg.2⟩
        · cases hr with
          | compL hl h hg => cases h with | done _ h => exact .inl ⟨.label .labLit h rfl (.inl rfl), hl⟩
          | compH hh => cases hh

end

/-! ## High steps: progress with measure -/

/-- **A stack of running high blocks** with clearance bound `L`: the
    term `t`, of type `τ` at label bound `p`, is static high code
    (`body`, current label `lc ⊑ p`), or a frame `E[comp s c l u]` over
    a smaller stack `u` at bound `p1` (`frame`; on return the saved
    label `s ⊑ p` and clearance `c ⊒ L` are restored). -/
inductive Fr (T : Label → LTy) (ell : Label) (B N : Nat) (L : Label) :
    Label → LTy → Label → Term → Prop
  | body {p τ lc u} (h : HT T ell B N false (some (p, L)) Ctx.nil u τ)
      (hc : labelLeDec lc p = true) : Fr T ell B N L p τ lc u
  | frame {p τ lc E s c l p1 u} (hE : E.ok = true)
      (K : ∀ f w, HT T ell B N f (some (p, L)) Ctx.nil w (.lio (.labeled (T l) l)) →
        HT T ell B N f (some (p, L)) Ctx.nil (plug E w) τ)
      (hs : labelLeDec s p = true) (hcl : labelLeDec L c = true) (hp : labelLeDec p1 l = true)
      (hl : Mode.inb (some (p, L)) l = true) (hg : groundTy (T l) = true)
      (hu : Fr T ell B N L p1 (.lio (T l)) lc u) : Fr T ell B N L p τ lc (plug E (.comp s c l u))

/-- The term `t`, high code at bound `p`, takes a step in every
    configuration with `lcur ⊑ p` and `L ⊑ lclr`: the step keeps the
    clearance, yields a block stack of the same type and decreases `sz`. -/
def HStep (T : Label → LTy) (ell : Label) (B N : Nat) (p L : Label) (t : Term) (τ : LTy) : Prop :=
  ∃ E r, findRedex t = some (E, r) ∧ ∀ (F : NI.Oracle) (lc lr : Label) (x : Term), OracleTy F →
    labelLeDec lc p = true → labelLeDec L lr = true →
    ∃ c', NI.redexStep ell F ⟨lc, lr, x⟩ r = some c' ∧ c'.lclr = lr ∧
      Fr T ell B N L p τ c'.lcur (plug E c'.term) ∧ sz (plug E c'.term) < sz t

/-- Progress of a block stack at current label `lc`: a typed value, or
    a step to a smaller stack. -/
def Prog (T : Label → LTy) (ell : Label) (B N : Nat) (L p : Label) (τ : LTy) (lc : Label)
    (t : Term) : Prop :=
  (isValue t = true ∧ HT T ell B N false (some (p, L)) Ctx.nil t τ ∧ labelLeDec lc p = true) ∨
  ∃ E r, findRedex t = some (E, r) ∧ ∀ (F : NI.Oracle) (lr : Label) (x : Term), OracleTy F →
    labelLeDec L lr = true →
    ∃ c', NI.redexStep ell F ⟨lc, lr, x⟩ r = some c' ∧ labelLeDec L c'.lclr = true ∧
      Fr T ell B N L p τ c'.lcur (plug E c'.term) ∧ sz (plug E c'.term) < sz t

section
variable {T : Label → LTy} {ell : Label} {B N : Nat}
local notation "HTy" => HT T ell B N

theorem comp_ok {C E : ECtx} (hC : C.ok = true) (hE : E.ok = true) : (ECtx.comp C E).ok = true := by
  induction C <;> simp_all [ECtx.comp, ECtx.ok]

theorem not_value_of_findRedex {t : Term} {E : ECtx} {r : Term}
    (h : findRedex t = some (E, r)) : isValue t = false := by
  cases t <;> first | rfl | simp [findRedex, isRedex, findRedexInner] at h

theorem flat_ground {k : LTy} (h : flatTy k = true) : groundTy k = true := by
  cases k <;> first | rfl | simp [flatTy] at h

/-- Every configuration inside a block stack is typed with the ghost rule. -/
theorem Fr.typed {L p lc : Label} {τ : LTy} {t : Term} (h : Fr T ell B N L p τ lc t) :
    HTy true (some (p, L)) Ctx.nil t τ := by
  induction h with
  | body h _ => exact mono h
  | frame _ K _ _ _ _ hg _ ih => exact K true _ (.compH rfl ih hg)

theorem Fr.plug {L p lc : Label} {σ τ : LTy} {t : Term} {C : ECtx} (hC : C.ok = true)
    (K : ∀ f w, HTy f (some (p, L)) Ctx.nil w σ → HTy f (some (p, L)) Ctx.nil (plug C w) τ)
    (h : Fr T ell B N L p σ lc t) : Fr T ell B N L p τ lc (plug C t) := by
  cases h with
  | body h hc => exact .body (K false _ h) hc
  | frame hE K' hs hcl hp hl hg hu =>
      rw [← plug_comp]
      exact .frame (comp_ok hC hE) (fun f w hw => by rw [plug_comp]; exact K f _ (K' f w hw))
        hs hcl hp hl hg hu

theorem hstep_redex {p L : Label} {t t' : Term} {τ : LTy} (hr : isRedex t = true)
    (hs : ∀ (F : NI.Oracle) lc lr x, NI.redexStep ell F ⟨lc, lr, x⟩ t = some ⟨lc, lr, t'⟩)
    (ht : HTy false (some (p, L)) Ctx.nil t' τ) (hz : sz t' < sz t) : HStep T ell B N p L t τ :=
  ⟨.hole, t, by simp [findRedex, hr], fun F lc lr x _ a _ => ⟨_, hs F lc lr x, rfl, .body ht a, hz⟩⟩

/-- Stepping under a frame `C`: if `s` is not yet a value it steps, and
    so does `C[s]`; otherwise `hv` handles `C[v]`. -/
theorem lift {p L : Label} {C : ECtx} {s t : Term} {σ τ : LTy} (hok : C.ok = true)
    (K : ∀ f w, HTy f (some (p, L)) Ctx.nil w σ → HTy f (some (p, L)) Ctx.nil (plug C w) τ)
    (i : isValue s = true ∨ HStep T ell B N p L s σ)
    (hv : isValue s = true → HStep T ell B N p L t τ) (e : plug C s = t := by rfl) :
    HStep T ell B N p L t τ := by
  subst e
  rcases i with v | ⟨E, r, hf, H⟩
  · exact hv v
  refine ⟨ECtx.comp C E, r,
    by rw [findRedex_plug_nonvalue (not_value_of_findRedex hf) hok, hf]; rfl,
    fun F lc lr x hF a b => ?_⟩
  obtain ⟨c', e1, e2, e3, e4⟩ := H F lc lr x hF a b
  refine ⟨c', e1, e2, by rw [plug_comp]; exact e3.plug hok K, ?_⟩
  rw [plug_comp]; exact sz_plug C e4

/-- **Progress with measure in a high block**: closed high code is a
    value or takes a typed, measure-decreasing step. -/
theorem high_progress {p L : Label} {m : Mode} {Γ : Ctx} {t : Term} {τ : LTy}
    (h : HTy false m Γ t τ) (hpL : labelLeDec p L = true) :
    m = some (p, L) → Γ = Ctx.nil → isValue t = true ∨ HStep T ell B N p L t τ := by
  induction h with
  | val | lam | labLit | done => intros; exact .inl rfl
  | var h => intro _ hΓ; subst hΓ; cases h
  | compH hh => cases hh
  | app h1 h2 i1 i2 =>
      rename_i m Γ t1 t2 a b
      intro hm hΓ; subst hm; subst hΓ; right
      refine lift (C := .appL .hole t2) rfl (fun _ _ h' => .app h' (mono h2)) (i1 rfl rfl)
        fun v1 => lift (C := .appR t1 .hole) (by simp [ECtx.ok, v1])
          (fun _ _ h' => .app (mono h1) h') (i2 rfl rfl) fun v2 => ?_
      obtain ⟨t', rfl⟩ := canon_fn v1 h1
      cases h1 with
      | lam hma hb =>
          refine hstep_redex (by simp [isRedex, v2])
            (fun _ _ _ _ => by simp [NI.redexStep, pureStep, v2]) (subst0_ty hb h2 fun _ => v2) ?_
          rw [sz_subst]; simp only [sz]
          rcases hma with hma | hd | ho
          · cases hma
          · rw [sz_lit (canon_lit v2 h2 hd)]; simp; omega
          · have : occ 0 t' * (sz t2 - 1) ≤ 1 * (sz t2 - 1) := Nat.mul_le_mul_right _ ho
            have := sz_pos t2
            omega
  | if_ h1 h2 h3 i1 i2 i3 =>
      rename_i m Γ t1 t2 t3 a
      intro hm hΓ; subst hm; subst hΓ; right
      refine lift (C := .ifC .hole t2 t3) rfl (fun _ _ h' => .if_ h' (mono h2) (mono h3))
        (i1 rfl rfl) fun v1 => ?_
      obtain ⟨v, rfl, e⟩ := canon_val v1 h1 rfl
      cases v <;> simp [vty] at e
      rename_i b
      cases b
      · exact hstep_redex rfl (fun _ _ _ _ => by simp [NI.redexStep, pureStep]) h3
          (by simp only [sz]; omega)
      · exact hstep_redex rfl (fun _ _ _ _ => by simp [NI.redexStep, pureStep]) h2
          (by simp only [sz]; omega)
  | ret hma h i =>
      rename_i m Γ t a
      intro hm hΓ; subst hm; subst hΓ; right
      have hv : isValue t = true := by
        rcases hma with hma | hv | hv
        · cases hma
        · exact hv
        · cases t <;> simp [isVar] at hv; cases h with | var h => cases h
      exact hstep_redex (by simp [isRedex, hv])
        (fun _ _ _ _ => by simp [NI.redexStep, pureStep, hv]) (.done hv h)
        (by simp only [sz]; omega)
  | bind h1 h2 i1 i2 =>
      rename_i m Γ t1 t2 a b
      intro hm hΓ; subst hm; subst hΓ; right
      refine lift (C := .bindL .hole t2) rfl (fun _ _ h' => .bind h' (mono h2)) (i1 rfl rfl)
        fun v1 => ?_
      obtain ⟨w, rfl⟩ := canon_lio v1 h1
      cases h1 with
      | done _ hw =>
          exact hstep_redex rfl (fun _ _ _ _ => by simp [NI.redexStep, pureStep])
            (.app h2 hw) (by simp only [sz]; omega)
  | label h1 h2 hl hg i1 i2 =>
      rename_i m Γ t1 t2 a l
      intro hm hΓ; subst hm; subst hΓ; right
      refine lift (C := .labelL .hole t2) rfl (fun _ _ h' => .label h' (mono h2) hl hg)
        (i1 rfl rfl) fun v1 => lift (C := .labelR t1 .hole) (by simp [ECtx.ok, v1])
          (fun _ _ h' => .label (mono h1) h' hl hg) (i2 rfl rfl) fun v2 => ?_
      cases canon_lbl v1 h1
      obtain ⟨v, rfl, e⟩ := canon_val v2 h2 (hg.resolve_left (by simp))
      have hl' := hl; simp only [Mode.inb, Bool.and_eq_true] at hl'
      refine ⟨.hole, .label (.labLit l) (.val v), by simp [findRedex, isRedex],
        fun F lc lr x _ a b => ?_⟩
      exact ⟨⟨lc, lr, .ret (.val (.labeled v l))⟩,
        by simp [NI.redexStep, pureStep, le_trans' a hl'.1, le_trans' hl'.2 b], rfl,
        .body (.ret (.inr (.inl rfl)) (.val (by simp [vty, e]))) a,
        by simp only [plug, sz]; omega⟩
  | labelOf h i =>
      rename_i m Γ t a l
      intro hm hΓ; subst hm; subst hΓ; right
      refine lift (C := .labelOfC .hole) rfl (fun _ _ h' => .labelOf h') (i rfl rfl) fun v1 => ?_
      obtain ⟨v, rfl, e⟩ := canon_val v1 h rfl
      cases v <;> simp [vty] at e
      obtain ⟨-, rfl⟩ := e
      exact hstep_redex rfl (fun _ _ _ _ => by simp [NI.redexStep, pureStep])
        (HT.ret (t := .labLit _) (.inr (.inl rfl)) .labLit) (by simp only [sz]; omega)
  | unlabel h hl i =>
      rename_i m Γ t a l
      intro hm hΓ; subst hm; subst hΓ; right
      refine lift (C := .unlabelC .hole) rfl (fun _ _ h' => .unlabel h' hl) (i rfl rfl)
        fun v1 => ?_
      obtain ⟨v, rfl, e⟩ := canon_val v1 h rfl
      cases v <;> simp [vty] at e
      rename_i v' l'
      obtain ⟨e1, rfl⟩ := e
      refine ⟨.hole, .unlabel (.val (.labeled v' l')), by simp [findRedex, isRedex],
        fun F lc lr x _ a b => ?_⟩
      have hj : labelLeDec (labelJoin lc l') p = true := low_join a hl
      exact ⟨⟨labelJoin lc l', lr, .ret (.val v')⟩,
        by simp [NI.redexStep, pureStep, le_trans' hj (le_trans' hpL b)], rfl,
        .body (HT.ret (t := .val v') (.inr (.inl rfl)) (.val e1)) hj,
        by simp only [plug, sz]; omega⟩
  | toLabeledH h1 h2 hg he hN i1 i2 =>
      rename_i m Γ t1 t2 l p1
      intro hm hΓ; subst hm; subst hΓ; right
      refine lift (C := .toLabeledL .hole t2) rfl
        (fun _ _ h' => .toLabeledH h' (mono h2) hg he hN) (i1 rfl rfl) fun v1 => ?_
      cases canon_lbl v1 h1
      have he' := he; simp only [enter, Bool.and_eq_true] at he'
      obtain ⟨hp1, hpp, hlL⟩ := he'
      refine ⟨.hole, .toLabeled (.labLit l) t2, by simp [findRedex, isRedex],
        fun F lc lr x _ a b => ?_⟩
      have g1 : labelLeDec lc l = true := le_trans' a (le_trans' hpp hp1)
      exact ⟨⟨lc, lr, .comp lc lr l t2⟩,
        by simp [NI.redexStep, pureStep, g1, le_trans' hlL b], rfl,
        Fr.frame (E := .hole) rfl (fun _ _ h => h) a b hp1
          (by simp [Mode.inb, le_trans' hpp hp1, hlL]) hg (.body h2 (le_trans' a hpp)),
        by simp only [plug, sz]; omega⟩
  | fetch h1 hk h2 ha hm' i1 i2 =>
      rename_i m Γ t1 t2 k a l
      intro hm hΓ; subst hm; subst hΓ; right
      refine lift (C := .fetchL .hole t2) rfl (fun _ _ h' => .fetch h' hk (mono h2) ha hm')
        (i1 rfl rfl) fun v1 => lift (C := .fetchR t1 .hole) (by simp [ECtx.ok, v1])
          (fun _ _ h' => .fetch (mono h1) hk h' ha hm') (i2 rfl rfl) fun v2 => ?_
      obtain ⟨kv, rfl, -⟩ := canon_val v1 h1 (flat_ground hk)
      obtain ⟨v, rfl, e⟩ := canon_val v2 h2 rfl
      cases v <;> simp [vty] at e
      rename_i vd ld
      obtain ⟨e1, rfl⟩ := e
      refine ⟨.hole, .fetch (.val kv) (.val (.labeled vd ld)), by simp [findRedex, isRedex],
        fun F lc lr x hF a _ => ?_⟩
      exact ⟨⟨lc, lr, .ret (.val (.labeled (F kv vd ld) ld))⟩,
        by simp [NI.redexStep, hm'.resolve_left (by simp)], rfl,
        .body (.ret (.inr (.inl rfl)) (.val (by simp only [vty, vty_base ha e1 (hF _ _ _)]))) a,
        by simp only [plug, sz]; omega⟩
  | joinOp h1 h2 i1 i2 =>
      rename_i m Γ t1 t2 l1 l2'
      intro hm hΓ; subst hm; subst hΓ; right
      refine lift (C := .joinL .hole t2) rfl (fun _ _ h' => .joinOp h' (mono h2)) (i1 rfl rfl)
        fun v1 => lift (C := .joinR t1 .hole) (by simp [ECtx.ok, v1])
          (fun _ _ h' => .joinOp (mono h1) h') (i2 rfl rfl) fun v2 => ?_
      cases canon_lbl v1 h1; cases canon_lbl v2 h2
      exact hstep_redex rfl (fun _ _ _ _ => by simp [NI.redexStep, pureStep]) .labLit
        (by simp only [sz]; omega)
  | meetOp h1 h2 i1 i2 =>
      rename_i m Γ t1 t2 l1 l2'
      intro hm hΓ; subst hm; subst hΓ; right
      refine lift (C := .meetL .hole t2) rfl (fun _ _ h' => .meetOp h' (mono h2)) (i1 rfl rfl)
        fun v1 => lift (C := .meetR t1 .hole) (by simp [ECtx.ok, v1])
          (fun _ _ h' => .meetOp (mono h1) h') (i2 rfl rfl) fun v2 => ?_
      cases canon_lbl v1 h1; cases canon_lbl v2 h2
      exact hstep_redex rfl (fun _ _ _ _ => by simp [NI.redexStep, pureStep]) .labLit
        (by simp only [sz]; omega)
  | _ => intro hm; cases hm

/-- A frame `E[comp s c l u]` over a stack `u` that makes progress:
    the block returns its typed result, or `u` steps to a smaller stack. -/
theorem frame_step {L p1 lc s c l : Label} {u : Term} {E : ECtx}
    (h : Prog T ell B N L p1 (.lio (T l)) lc u) (hE : E.ok = true)
    (hp : labelLeDec p1 l = true) (hg : groundTy (T l) = true) :
    ∃ E' r, findRedex (plug E (.comp s c l u)) = some (E', r) ∧
      ∀ (F : NI.Oracle) (lr : Label) (x : Term), OracleTy F → labelLeDec L lr = true →
      ∃ c', NI.redexStep ell F ⟨lc, lr, x⟩ r = some c' ∧
        ((∃ v, vty v = T l ∧ c'.lcur = s ∧ c'.lclr = c ∧ u = .done (.val v) ∧
            plug E' c'.term = plug E (.label (.labLit l) (.val v))) ∨
         (labelLeDec L c'.lclr = true ∧ ∃ u', plug E' c'.term = plug E (.comp s c l u') ∧
            Fr T ell B N L p1 (.lio (T l)) c'.lcur u' ∧ sz u' < sz u)) := by
  rcases h with ⟨hv, hu, hc⟩ | ⟨E2, r, hf, H⟩
  · obtain ⟨w, rfl⟩ := canon_lio hv hu
    cases hu with
    | done hw hwt =>
        obtain ⟨v, rfl, e⟩ := canon_val hw hwt hg
        exact ⟨E, _, findRedex_plug_redex rfl hE, fun F lr x _ _ =>
          ⟨⟨s, c, .label (.labLit l) (.val v)⟩,
            by simp [NI.redexStep, pureStep, le_trans' hc hp], .inl ⟨v, e, rfl, rfl, rfl, rfl⟩⟩⟩
  · have hc2 : findRedex (.comp s c l u) = some (.compC s c l E2, r) := by
      have := findRedex_plug_nonvalue (E := .compC s c l .hole) (r := u)
        (not_value_of_findRedex hf) rfl
      simp only [plug] at this; rw [this, hf]; rfl
    refine ⟨ECtx.comp E (.compC s c l E2), r,
      by rw [findRedex_plug_nonvalue (r := .comp s c l u) rfl hE, hc2]; rfl,
      fun F lr x hF hlr => ?_⟩
    obtain ⟨c', e1, e2, e3, e4⟩ := H F lr x hF hlr
    exact ⟨c', e1, .inr ⟨e2, _, by simp only [plug_comp, plug], e3, e4⟩⟩

/-- **Every block stack makes progress.** -/
theorem fr_step {L p lc : Label} {τ : LTy} {t : Term} (h : Fr T ell B N L p τ lc t) :
    labelLeDec p L = true → Prog T ell B N L p τ lc t := by
  induction h with
  | body h hc =>
      rename_i p τ lc u
      intro hpL
      by_cases hv : isValue u = true
      · exact Or.inl ⟨hv, h, hc⟩
      · obtain ⟨E, r, hf, H⟩ := (high_progress h hpL rfl rfl).resolve_left hv
        refine Or.inr ⟨E, r, hf, fun F lr x hF hlr => ?_⟩
        obtain ⟨c', e1, e2, e3, e4⟩ := H F lc lr x hF hc hlr
        exact ⟨c', e1, by rw [e2]; exact hlr, e3, e4⟩
  | frame hE K hs hcl hp hl hg _ ih =>
      intro _
      have hl' := hl; simp only [Mode.inb, Bool.and_eq_true] at hl'
      obtain ⟨E', r, hf, H⟩ := frame_step (ih (le_trans' hp hl'.2)) hE hp hg
      refine Or.inr ⟨E', r, hf, fun F lr x hF hlr => ?_⟩
      obtain ⟨c', e1, ⟨v, ev, a, b, rfl, e⟩ | ⟨hl2, u', e, hu', hz⟩⟩ := H F lr x hF hlr
      · exact ⟨c', e1, by rw [b]; exact hcl,
          by rw [e, a]; exact .body (K false _ (.label .labLit (.val ev) hl (.inr hg))) hs,
          by rw [e]; exact sz_plug _ (by simp only [sz]; omega)⟩
      · exact ⟨c', e1, hl2, by rw [e]; exact .frame hE K hs hcl hp hl hg hu',
          by rw [e]; exact sz_plug _ (by simp only [sz]; omega)⟩

/-! ## Configurations -/

/-- A well-typed low configuration. -/
def LowSt (T : Label → LTy) (ell : Label) (B N : Nat) (c : LIOCfg) : Prop :=
  labelLeDec c.lcur ell = true ∧ ∃ τ, HT T ell B N false none Ctx.nil c.term τ

/-- A configuration inside an outermost high block `E[comp l1 l3 l2 u]`:
    `u` is a block stack at some bound `p ⊑ l2 ⊑ lclr` with `sz u < k`,
    the context is low-typed and the saved label `l1` is low. -/
def HighSt (T : Label → LTy) (ell : Label) (B N : Nat) (k : Nat) (c : LIOCfg) : Prop :=
  ∃ E l1 l3 l2 p u τ, c.term = plug E (.comp l1 l3 l2 u) ∧ E.ok = true ∧
    Fr T ell B N l2 p (.lio (T l2)) c.lcur u ∧ groundTy (T l2) = true ∧
    (∀ f w, HT T ell B N f none Ctx.nil w (.lio (.labeled (T l2) l2)) →
      HT T ell B N f none Ctx.nil (plug E w) τ) ∧
    labelLeDec p l2 = true ∧ labelLeDec l2 c.lclr = true ∧ labelLeDec l1 ell = true ∧ sz u < k

/-- The invariant of every configuration of a run. -/
def St (T : Label → LTy) (ell : Label) (B N : Nat) (c : LIOCfg) : Prop :=
  LowSt T ell B N c ∨ HighSt T ell B N N c

theorem HighSt.mono {k k' : Nat} {c : LIOCfg} (h : HighSt T ell B N k c) (hk : k ≤ k') :
    HighSt T ell B N k' c := by
  obtain ⟨E, l1, l3, l2, p, u, τ, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  exact ⟨E, l1, l3, l2, p, u, τ, a1, a2, a3, a4, a5, a6, a7, a8, by omega⟩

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
      rcases redex_pres hF hr hl hs with
        ⟨h1, h2⟩ | ⟨l, p, t2, e1, e2, e3, rfl, hb, hg, hz, a, hpl, b⟩
      · exact .inl ⟨h2, τ, K false _ h1⟩
      · refine .inr ⟨E, c.lcur, c.lclr, l, p, t2, τ, ?_, findRedex_ok hf, .body hb ?_, hg, K,
          hpl, ?_, hl, hz⟩
        · show plug E c'.term = _; rw [e1]
        · show labelLeDec c'.lcur p = true; rw [e2]; exact a
        · show labelLeDec l c'.lclr = true; rw [e3]; exact b

/-- **A step inside a high block** returns to the saved low label or
    stays inside with a smaller body. -/
theorem high_step {F : NI.Oracle} (hF : OracleTy F) {k : Nat} {c : LIOCfg}
    (h : HighSt T ell B N k c) :
    LowSt T ell B N (NI.step ell F c) ∨ HighSt T ell B N (k - 1) (NI.step ell F c) := by
  obtain ⟨E, l1, l3, l2, p, u, τ, ht, hok, hfr, hg, K, hp, hclr, hl1, hk⟩ := h
  obtain ⟨E', r, hf, H⟩ := frame_step (s := l1) (c := l3) (fr_step hfr hp) hok hp hg
  obtain ⟨c', e1, hc'⟩ := H F c.lclr c.term hF hclr
  have e1' : NI.redexStep ell F c r = some c' := e1
  have hs : NI.step ell F c = ⟨c'.lcur, c'.lclr, plug E' c'.term⟩ := by
    simp only [NI.step, ht, hf, e1']
  rw [hs]
  rcases hc' with ⟨v, ev, a, -, rfl, e⟩ | ⟨hl2, u', e, hu', hz⟩
  · exact .inl ⟨by rw [a]; exact hl1, τ,
      by rw [e]; exact K false _ (.label .labLit (.val ev) rfl (.inl rfl))⟩
  · exact .inr ⟨E, l1, l3, l2, p, u', τ, e, hok, hu', hg, K, hp, hl2, hl1, by omega⟩

theorem step_st {F : NI.Oracle} (hF : OracleTy F) {c : LIOCfg} (h : St T ell B N c) :
    St T ell B N (NI.step ell F c) := by
  rcases h with h | h
  · exact low_step hF h
  · exact (high_step hF h).imp id fun h' => h'.mono (by omega)

theorem iter_st {F : NI.Oracle} (hF : OracleTy F) : ∀ (i : Nat) {c : LIOCfg}, St T ell B N c →
    St T ell B N (NI.iter ell F i c)
  | 0, _, h => h
  | i + 1, _, h => iter_st hF i (step_st hF h)

/-- **Return to low within the measure**: from a high block whose body
    has size `< k ≤ fuel`, the run reaches a low label. -/
theorem run_high {F : NI.Oracle} (hF : OracleTy F) : ∀ (fuel k : Nat) {c : LIOCfg},
    HighSt T ell B N k c → k ≤ fuel → k ≤ N →
    labelLeDec (NI.run ell F fuel c).lcur ell = true ∧ St T ell B N (NI.run ell F fuel c)
  | 0, k, c, h, hk, _ => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a9⟩ := h
      omega
  | fuel + 1, k, c, h, hk, hN => by
      simp only [NI.run]
      split
      · exact ⟨‹_›, .inr (h.mono hN)⟩
      · rcases high_step hF h with h' | h'
        · rw [NI.run_low _ h'.1]; exact ⟨h'.1, .inl h'⟩
        · exact run_high hF fuel (k - 1) h' (by omega) (by omega)

/-- The invariant of a low step of the game (one step, then run until
    low): the result is low-labeled and satisfies `St`. -/
theorem lowstep_st {F : NI.Oracle} (hF : OracleTy F) {fuel : Nat} (hN : N ≤ fuel) {c : LIOCfg}
    (h : St T ell B N c) :
    labelLeDec (NI.run ell F fuel (NI.step ell F c)).lcur ell = true ∧
      St T ell B N (NI.run ell F fuel (NI.step ell F c)) := by
  have key : ∀ k, k ≤ N →
      LowSt T ell B N (NI.step ell F c) ∨ HighSt T ell B N k (NI.step ell F c) →
      labelLeDec (NI.run ell F fuel (NI.step ell F c)).lcur ell = true ∧
        St T ell B N (NI.run ell F fuel (NI.step ell F c)) := by
    intro k hk h'
    rcases h' with h' | h'
    · rw [NI.run_low _ h'.1]; exact ⟨h'.1, .inl h'⟩
    · exact run_high hF fuel k h' (by omega) hk
  rcases h with h | h
  · exact key N (Nat.le_refl _) (low_step hF h)
  · exact key (N - 1) (by omega) (high_step hF h)

/-- Every configuration of a run is typed (with the ghost rule). -/
theorem typed_of_st {c : LIOCfg} (h : St T ell B N c) :
    ∃ τ, HTy true none Ctx.nil c.term τ := by
  rcases h with ⟨-, τ, ht⟩ | ⟨E, l1, l3, l2, p, u, τ, ht, -, hu, hg, K, -⟩
  · exact ⟨τ, mono ht⟩
  · exact ⟨τ, by rw [ht]; exact K true _ (.compH rfl hu.typed hg)⟩

theorem st_flatStore {c : LIOCfg} (h : St T ell B N c) : FlatStore ell B c := by
  intro E k v l hf _
  obtain ⟨τ, ht⟩ := typed_of_st h
  rw [← findRedex_plug hf] at ht
  obtain ⟨m, Γ, σ, hr⟩ := plug_any ht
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
  obtain ⟨m, Γ, σ, hr⟩ := plug_any ht
  cases hr with
  | fetch h1 hk h2 ha => cases h1 with | val e1 => subst e1; rw [flat_vty]; exact hk

/-- **Typed returns.**  Whenever a configuration of a run has the form
    `E[comp l1 l3 l2 (done w)]` (for any context `E`, at any nesting
    depth), `w` is a ground value of the type `T l2` that the block
    label determines. -/
theorem st_ret {c : LIOCfg} (h : St T ell B N c) {E : ECtx} {l1 l3 l2 : Label} {w : Term}
    (e : c.term = plug E (.comp l1 l3 l2 (.done w))) : ∃ v, w = .val v ∧ vty v = T l2 := by
  obtain ⟨τ, ht⟩ := typed_of_st h
  rw [e] at ht
  obtain ⟨m, Γ, σ, hr⟩ := plug_any ht
  cases hr with
  | compL _ h hg => cases h with | done hv hw => exact canon_val hv hw hg
  | compH _ h hg => cases h with | done hv hw => exact canon_val hv hw hg

/-- **Typed configurations are `Good`** for every `fuel ≥ N`. -/
theorem good_of_st {fuel : Nat} (hN : N ≤ fuel) {a0 a1 : LIOCfg}
    (h0 : St T ell B N a0) (h1 : St T ell B N a1) : Good ell fuel B a0 a1 := by
  have reach : ∀ c0 c1, Reach ell fuel a0 a1 c0 c1 → St T ell B N c0 ∧ St T ell B N c1 := by
    intro c0 c1 h
    induction h with
    | init => exact ⟨h0, h1⟩
    | step _ F0 F1 t0 t1 _ ih => exact ⟨(lowstep_st t0 hN ih.1).2, (lowstep_st t1 hN ih.2).2⟩
  refine ⟨fun c0 c1 hr F0 F1 t0 t1 _ => ?_⟩
  obtain ⟨w0, w1⟩ := reach c0 c1 hr
  refine ⟨?_, (lowstep_st t0 hN w0).1, (lowstep_st t1 hN w1).1,
    st_flatStore w0, st_flatStore w1, fun i _ => st_flatFetch (iter_st t0 i w0),
    fun i _ => st_flatFetch (iter_st t1 i w1)⟩
  intro i j E E' l1 l3 l2 x0 x1 _ _ _ e0 e1
  obtain ⟨v0, rfl, r0⟩ := st_ret (iter_st t0 i w0) e0
  obtain ⟨v1, rfl, r1⟩ := st_ret (iter_st t1 j w1) e1
  exact ⟨v0, v1, rfl, rfl, valType_of_vty (r0.trans r1.symm)⟩

end

/-! ## The checker -/

/-- Annotations for the checker: the result type `T l` and the label
    bound `pc l ⊑ l` of the high blocks labelled `l`, and the parameter
    type `arg t` of a free-standing `λ. t` (a `bind` continuation takes
    its parameter type from the bound computation). -/
structure Ann where
  T : Label → LTy
  pc : Label → Label := id
  arg : Term → LTy := fun _ => .unit

/-- **Type inference** in mode `m`.  A `toLabeled` body is checked in
    low mode (from low code) and, failing that, as a high block. -/
def infer (A : Ann) (ell : Label) (B N : Nat) : Mode → List (Option LTy) → Term → Option LTy
  | _, _, .val v => some (vty v)
  | _, Γ, .var n => (Γ[n]?).getD none
  | _, _, .labLit l => some (.lbl l)
  | m, Γ, .lam t =>
      if m.isNone || dataTy (A.arg t) || decide (occ 0 t ≤ 1) then
        (infer A ell B N m (some (A.arg t) :: Γ) t).map (.fn (A.arg t))
      else none
  | m, Γ, .app t1 t2 =>
      match infer A ell B N m Γ t1, infer A ell B N m Γ t2 with
      | some (.fn a b), some a' => if a = a' then some b else none
      | _, _ => none
  | m, Γ, .ret t =>
      if m.isNone || isValue t || isVar t then (infer A ell B N m Γ t).map .lio else none
  | m, Γ, .bind t1 (.lam t2) =>
      match infer A ell B N m Γ t1 with
      | some (.lio a) =>
          if m.isNone || dataTy a || decide (occ 0 t2 ≤ 1) then
            match infer A ell B N m (some a :: Γ) t2 with
            | some (.lio b) => some (.lio b)
            | _ => none
          else none
      | _ => none
  | m, Γ, .if_ t1 t2 t3 =>
      match infer A ell B N m Γ t1, infer A ell B N m Γ t2, infer A ell B N m Γ t3 with
      | some .bool, some a, some b => if a = b then some a else none
      | _, _, _ => none
  | m, Γ, .label t1 t2 =>
      match infer A ell B N m Γ t1, infer A ell B N m Γ t2 with
      | some (.lbl l), some a =>
          if m.inb l && (m.isNone || groundTy a) then some (.lio (.labeled a l)) else none
      | _, _ => none
  | m, Γ, .labelOf t =>
      match infer A ell B N m Γ t with
      | some (.labeled _ l) => some (.lio (.lbl l))
      | _ => none
  | m, Γ, .unlabel t =>
      match infer A ell B N m Γ t with
      | some (.labeled a l) => if labelLeDec l (m.pc ell) then some (.lio a) else none
      | _ => none
  | m, Γ, .lowerClearance t =>
      match m, infer A ell B N m Γ t with
      | none, some (.lbl _) => some (.lio .unit)
      | _, _ => none
  | m, Γ, .toLabeled t1 t2 =>
      match infer A ell B N m Γ t1 with
      | some (.lbl l) =>
          if groundTy (A.T l) = true ∧
              ((m = none ∧ infer A ell B N none Γ t2 = some (.lio (A.T l))) ∨
               (infer A ell B N (some (A.pc l, m.clr l)) (Γ.map dat) t2 = some (.lio (A.T l)) ∧
                enter ell m l (A.pc l) = true ∧ (m = none → sz t2 < N))) then
            some (.lio (.labeled (A.T l) l))
          else none
      | _ => none
  | m, Γ, .store t1 t2 =>
      match m, infer A ell B N m Γ t1, infer A ell B N m Γ t2 with
      | none, some k, some (.labeled a l) =>
          if flatTy k && flatTy a && decide (l.I.length + l.C.length ≤ B) then some (.lio .unit)
          else none
      | _, _, _ => none
  | m, Γ, .fetch t1 t2 =>
      match infer A ell B N m Γ t1, infer A ell B N m Γ t2 with
      | some k, some (.labeled a l) =>
          if flatTy k && baseTy a && (m.isNone || impDec ell.A l.A) then
            some (.lio (.labeled a l))
          else none
      | _, _ => none
  | m, Γ, .joinOp t1 t2 =>
      match infer A ell B N m Γ t1, infer A ell B N m Γ t2 with
      | some (.lbl l1), some (.lbl l2) => some (.lbl (labelJoin l1 l2))
      | _, _ => none
  | m, Γ, .meetOp t1 t2 =>
      match infer A ell B N m Γ t1, infer A ell B N m Γ t2 with
      | some (.lbl l1), some (.lbl l2) => some (.lbl (labelMeet l1 l2))
      | _, _ => none
  | _, _, _ => none

/-- **The checker on programs**: `t = λx. body` has no `comp` node, and
    `body` checks in low mode, with `x : τ`, at a computation type; high
    block bodies entered from low code have size `< N`. -/
def WT (A : Ann) (ell : Label) (B N : Nat) (τ : LTy) : Term → Bool
  | .lam b => decide (compTriples b = []) && match infer A ell B N none [some τ] b with
      | some (.lio _) => true
      | _ => false
  | _ => false

section
variable {A : Ann} {ell : Label} {B N : Nat}

theorem modeOr {m : Mode} {b c : Bool} (h : (m.isNone || b || c) = true) :
    m = none ∨ b = true ∨ c = true := by
  cases m <;> simp_all

private def Q (A : Ann) (ell : Label) (B N : Nat) (t : Term) : Prop :=
  ∀ m Γ τ, infer A ell B N m Γ t = some τ → HT A.T ell B N false m (Ctx.ofList Γ) t τ

set_option hygiene false
/-- Unfold the checker on a successful run `h` and discard the failing branches. -/
local macro "chk" : tactic =>
  `(tactic| (refine ⟨fun m Γ τ h => ?_, fun _ e => by cases e⟩; simp only [infer] at h
             repeat' (split at h <;> try (cases h; done))))
set_option hygiene true

theorem infer_sound_aux (t : Term) : Q A ell B N t ∧ ∀ b, t = .lam b → Q A ell B N b := by
  induction t with
  | lam b ih =>
      refine ⟨fun m Γ τ h => ?_, fun b' e => by cases e; exact ih.1⟩
      simp only [infer] at h
      split at h <;> try (cases h; done)
      simp only [Option.map_eq_some'] at h
      obtain ⟨b', hb, rfl⟩ := h
      have a1 := ih.1 _ _ _ hb
      rw [Ctx.ofList_cons] at a1
      exact .lam ((modeOr ‹_›).imp id (Or.imp id of_decide_eq_true)) a1
  | val v => chk; cases h; exact .val rfl
  | var n => chk; exact .var h
  | labLit l => chk; cases h; exact .labLit
  | app t1 t2 ih1 ih2 =>
      chk; cases h; rename_i e2 he e1; subst he
      exact .app (ih1.1 _ _ _ e1) (ih2.1 _ _ _ e2)
  | ret t ih =>
      chk; simp only [Option.map_eq_some'] at h
      obtain ⟨a, ha, rfl⟩ := h
      exact .ret (modeOr ‹_›) (ih.1 _ _ _ ha)
  | bind t1 t2 ih1 ih2 =>
      refine ⟨fun m Γ τ h => ?_, fun _ e => by cases e⟩
      cases t2 <;> simp only [infer] at h <;> try (cases h; done)
      rename_i b
      repeat' (split at h <;> try (cases h; done))
      cases h
      have a2 := ih2.2 b rfl _ _ _ ‹_›
      rw [Ctx.ofList_cons] at a2
      exact .bind (ih1.1 _ _ _ ‹_›) (.lam ((modeOr ‹_›).imp id (Or.imp id of_decide_eq_true)) a2)
  | if_ t1 t2 t3 ih1 ih2 ih3 =>
      chk; cases h; rename_i e; subst e
      exact .if_ (ih1.1 _ _ _ ‹_›) (ih2.1 _ _ _ ‹_›) (ih3.1 _ _ _ ‹_›)
  | label t1 t2 ih1 ih2 =>
      chk; cases h; rename_i hg; simp only [Bool.and_eq_true] at hg
      exact .label (ih1.1 _ _ _ ‹_›) (ih2.1 _ _ _ ‹_›) hg.1 (by cases m <;> simp_all)
  | labelOf t ih => chk; cases h; exact .labelOf (ih.1 _ _ _ ‹_›)
  | unlabel t ih => chk; cases h; exact .unlabel (ih.1 _ _ _ ‹_›) ‹_›
  | lowerClearance t ih => chk; cases h; exact .lowerClearance (ih.1 _ _ _ ‹_›)
  | toLabeled t1 t2 ih1 ih2 =>
      chk; cases h; rename_i hg
      rcases hg.2 with ⟨rfl, h2⟩ | ⟨h2, he, hN⟩
      · exact .toLabeledL (ih1.1 _ _ _ ‹_›) (ih2.1 _ _ _ h2) hg.1
      · have a2 := ih2.1 _ _ _ h2
        rw [← Ctx.data_ofList] at a2
        exact .toLabeledH (ih1.1 _ _ _ ‹_›) a2 hg.1 he hN
  | store t1 t2 ih1 ih2 =>
      chk; cases h; rename_i hg; simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      exact .store (ih1.1 _ _ _ ‹_›) hg.1.1 (ih2.1 _ _ _ ‹_›) hg.1.2 hg.2
  | fetch t1 t2 ih1 ih2 =>
      chk; cases h; rename_i hg; simp only [Bool.and_eq_true] at hg
      exact .fetch (ih1.1 _ _ _ ‹_›) hg.1.1 (ih2.1 _ _ _ ‹_›) hg.1.2 (by cases m <;> simp_all)
  | joinOp t1 t2 ih1 ih2 => chk; cases h; exact .joinOp (ih1.1 _ _ _ ‹_›) (ih2.1 _ _ _ ‹_›)
  | meetOp t1 t2 ih1 ih2 => chk; cases h; exact .meetOp (ih1.1 _ _ _ ‹_›) (ih2.1 _ _ _ ‹_›)
  | _ => exact ⟨fun m Γ τ h => by simp [infer] at h, fun _ e => by cases e⟩

/-- **Soundness of the checker.** -/
theorem infer_sound {m : Mode} {Γ : List (Option LTy)} {t : Term} {τ : LTy}
    (h : infer A ell B N m Γ t = some τ) : HT A.T ell B N false m (Ctx.ofList Γ) t τ :=
  (infer_sound_aux t).1 m Γ τ h

/-- A checked program is a closed low-mode function from its input type
    and has no `comp` nodes. -/
theorem WT_sound {τ : LTy} {t : Term} (h : WT A ell B N τ t = true) :
    (∃ σ, HT A.T ell B N false none Ctx.nil t (.fn τ σ)) ∧ compTriples t = [] := by
  cases t with
  | lam b =>
      simp only [WT, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hc, h⟩ := h
      split at h <;> try (cases h; done)
      have := infer_sound ‹_›
      rw [Ctx.ofList_cons] at this
      exact ⟨⟨_, .lam (.inl rfl) this⟩, hc⟩
  | _ => simp [WT] at h

end

/-- **Checked programs are `Good`** for every `fuel ≥ N`, where `N`
    bounds the size of the high block bodies (`N = blk t` always
    suffices for the size checks; `N = 0` if no block needs high mode).
    If `t` checks against the types of both inputs and the starting
    label is below `ℓ`, the two initial configurations of the CTA game
    satisfy the semantic hypothesis of `Sim.cta_le_cca`: block results
    are typed (`NI.RetTyped`), every low step returns to low within
    `fuel`, and store/fetch redexes are flat. -/
theorem good_of_typed (A : Ann) (ell : Label) (fuel B N : Nat) (lc lr : Label)
    (t : Term) (v0 v1 : Val) (l0 l1 : Label) (hlc : labelLeDec lc ell = true) (hN : N ≤ fuel)
    (h0 : WT A ell B N (.labeled (vty v0) l0) t = true)
    (h1 : WT A ell B N (.labeled (vty v1) l1) t = true) :
    Good ell fuel B ⟨lc, lr, .app t (.val (.labeled v0 l0))⟩
      ⟨lc, lr, .app t (.val (.labeled v1 l1))⟩ := by
  obtain ⟨σ0, t0⟩ := (WT_sound h0).1
  obtain ⟨σ1, t1⟩ := (WT_sound h1).1
  exact good_of_st hN (.inl ⟨hlc, σ0, .app t0 (.val rfl)⟩) (.inl ⟨hlc, σ1, .app t1 (.val rfl)⟩)

/-! ## The headline with a syntactic program hypothesis -/

/-- `Start(P0 ++ P')` is below the adversary's authority `ℓ = authorityOf(P0)`
    as soon as the adversary holds some private key. -/
theorem start_low {PK SK : Type} (P0 P' : Keystore PK SK) (hne : privPrins P0 ≠ []) :
    labelLeDec (startLabel (P0 ++ P')) (authorityLabel P0) = true := by
  rw [labelLeDec_iff]
  have hmax : imp (maxFormula (P0 ++ P')) (maxFormula P0) := fun v hv =>
    (evalCNF_max P0 v).mpr fun p hp => (evalCNF_max (P0 ++ P') v).mp hv p (by
      simp only [privPrins, List.filter_append, List.map_append]
      exact List.mem_append_left _ hp)
  refine ⟨fun v hv => ?_, hmax, hmax⟩
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hne
  have hd : p ∈ domPrins (P0 ++ P') := by
    simp only [domPrins, List.map_append]
    exact List.mem_append_left _ (privPrins_sub_dom P0 hp)
  show evalCNF v [domPrins (P0 ++ P')] = true
  simp only [evalCNF, List.all_cons, List.all_nil, Bool.and_true, evalClause, List.any_eq_true]
  exact ⟨p, hd, (evalCNF_max P0 v).mp hv p hp⟩

variable {Msg Sig PKe SKe PKs SKs : Type}

/-- **The syntactic hypothesis on a choice** `(t, v0, v1, S, G)`: the
    inputs are low-equivalent; for some annotations and some bound
    `N ≤ fuel` on the high block bodies, `t` passes the checker `WT` at
    the type of either input; and the strategy writes labels of at most
    `B` confidentiality categories.  Unlike `Sim.ChoiceOK` it does not
    mention the semantics or the keystore. -/
def ChoiceTyped {PK SK : Type} (ell : Label) (B fuel : Nat) (ch : Choice Msg PK SK) : Prop :=
  lowEquivC ell ch.2.1 ch.2.2.1 ∧
  (∃ (A : Ann) (N : Nat), N ≤ fuel ∧
    WT A ell B N (.labeled (vty ch.2.1.1) ch.2.1.2) ch.1 = true ∧
    WT A ell B N (.labeled (vty ch.2.2.1.1) ch.2.2.1.2) ch.1 = true) ∧
  (∀ keys h ext, ext ∈ (ch.2.2.2.1 keys h).map Prod.fst →
    ∀ m l vk, Interaction.putBits m l vk ∈ ext → l.C.length ≤ B)

/-- A typed choice is admissible (`Sim.ChoiceOK`) for every keystore
    whose start label is below `ℓ`. -/
theorem choiceOK_of_typed {PK SK : Type} {ell : Label} {B fuel : Nat}
    (P : Keystore PK SK) {ch : Choice Msg PK SK} (h : ChoiceTyped ell B fuel ch)
    (hP : labelLeDec (startLabel P) ell = true) : ChoiceOK ell fuel B P ch := by
  obtain ⟨h1, ⟨A, N, hf, w0, w1⟩, h4⟩ := h
  exact ⟨h1, (WT_sound w0).2, good_of_typed A ell fuel B N _ _ _ _ _ _ _ hP hf w0 w1, h4⟩

/-- **Theorem 5.3, reduction form, for typed programs.**  As
    `Sim.cta_le_cca`, with the semantic `ChoiceOK`/`Good` replaced by the
    syntactic `ChoiceTyped`; the adversary controls at least one
    principal (`P0 ≠ []`). -/
theorem cta_le_cca_typed [DecidableEq Msg] [Inhabited Msg]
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
        ChoiceTyped (authorityLabel P0) B fuel ch)
    (hlenE : EncLenReg ce) (hlenP : PayLenReg ce codec) :
    ctaAdv (pairCS ce sg) codec P0 A ps j fuel n ≤
      Frac.mul ⟨(j * B + 1) * (j * qLow fuel B + 1), 1, Nat.one_pos⟩
        (ccaAdvantage ce (cStar ce (j * B + 1)
          (fun pks => toC (simProg ce sg codec P0 A ps j fuel B n) pks 0 (j * qLow fuel B + 1))
          (Nat.succ_pos _) (Nat.succ_pos _) n) n) := by
  have hne : privPrins P0 ≠ [] := by
    cases P0 with
    | nil => exact absurd rfl hP0
    | cons e P => simp [privPrins, List.filter_cons, hpriv e (List.mem_cons_self _ _)]
  have hok := fun P' hP' ch hch => choiceOK_of_typed _ (hA P' hP' ch hch) (start_low P0 P' hne)
  exact cta_le_cca ce sg codec P0 A ps j fuel B n hG hE hS hcorr hdisj hpriv hok hlenE
    fun P' hP' ch hch => choiceLen_of_payLenReg (hok P' hP' ch hch) hlenP

/-! ## Instances: one checked program per construct -/

namespace Demo
open Store.Regress (lh ld ld2 kk k2 prog)

/-- The observer of the instances: the adversary principal `a`. -/
def la : Label := ⟨[["a"]], [["a"]], [["a"]]⟩

/-- Block results are booleans, blocks run at their own label. -/
def AB : Ann := { T := fun _ => .bool }

/-- `λb. if b then ret false else ret true`. -/
def neg : Term := .lam (.if_ (.var 0) (.ret (.val (.bool false))) (.ret (.val (.bool true))))

/-- `λx. toLabeled {p} body >>= λy. store k y`: run `body` (on the
    secret input `x`) in a block at the secret's label, store the result. -/
def blockStore (l : Label) (body : Term) : Term :=
  .lam (.bind (.toLabeled (.labLit l) body) (.lam (.store (.val kk) (.var 0))))

/-- Negate the secret bit inside a `toLabeled` block, store the result. -/
def progH : Term := blockStore lh (.bind (.unlabel (.var 0)) neg)

/-- (a) Nested blocks: the inner block negates the bit, the outer block
    unlabels the inner result and returns it. -/
def progNest : Term :=
  blockStore lh (.bind (.toLabeled (.labLit lh) (.bind (.unlabel (.var 0)) neg))
    (.lam (.bind (.unlabel (.var 0)) (.lam (.ret (.var 0))))))

/-- `{p ∧ q}`: above the secret's label. -/
def lhq : Label := ⟨[["p"], ["q"]], [["a"], ["p"]], [["a"], ["p"]]⟩

/-- Blocks labelled `ℓ ⊔ {p ∧ q}` run at the lower bound `ℓ ⊔ {p}`. -/
def APc : Ann :=
  { T := fun _ => .bool
    pc := fun l => if l = labelJoin la lhq then labelJoin la lh else l }

/-- (a) Nested blocks at different labels: an outer block labelled
    `ℓ ⊔ {p ∧ q}`, whose own label stays below `ℓ ⊔ {p}`, runs an inner
    block labelled `ℓ ⊔ {p}` and unlabels its result. -/
def progNest2 : Term :=
  .lam (.bind (.toLabeled (.labLit (labelJoin la lhq))
    (.bind (.toLabeled (.labLit (labelJoin la lh)) (.bind (.unlabel (.var 0)) neg))
      (.lam (.bind (.unlabel (.var 0)) (.lam (.ret (.var 0)))))))
    (.lam (.ret (.var 0))))

/-- (b) `label` inside a block: label the negated bit, then unlabel it. -/
def progLabel : Term :=
  blockStore lh (.bind (.unlabel (.var 0)) (.lam (.bind
    (.label (.labLit lh) (.if_ (.var 0) (.val (.bool false)) (.val (.bool true))))
    (.lam (.unlabel (.var 0))))))

/-- (c) Higher-order code inside a block: `(λf. f b) (λc. …)`. -/
def progHO : Term :=
  blockStore lh (.bind (.unlabel (.var 0)) (.lam (.app (.lam (.app (.var 0) (.var 1))) neg)))

/-- Parameter types for `progHO`: `f : bool → LIO bool`, `c : bool`. -/
def AHO : Ann :=
  { T := fun _ => .bool
    arg := fun t => match t with | .app _ _ => .fn .bool (.lio .bool) | _ => .bool }

/-- `{p}` with availability `a`, so that a fetch with a default at this
    label passes its guard. -/
def lb : Label := ⟨[["p"]], [["a"], ["p"]], [["a"]]⟩

/-- (d) `fetch` inside a block: return the secret bit or `false`,
    depending on a fetched bit. -/
def progFetch : Term :=
  blockStore lb (.bind (.unlabel (.var 0)) (.lam (.bind
    (.fetch (.val kk) (.val (.labeled (.bool false) lb)))
    (.lam (.bind (.unlabel (.var 0))
      (.lam (.if_ (.var 0) (.ret (.var 2)) (.ret (.val (.bool false))))))))))

/-- The `Store.Regress` program (store the input at `k`; fetch `k` with
    a default at the low label `ld`; unlabel; relabel at `ld2`; store at
    `k2`) passes the checker at the type of a secret bit `⟨b : {p}⟩`,
    with `N = 0`: it has no high block. -/
theorem prog_WT : WT AB la 3 0 (.labeled .bool lh) (prog ld) = true := by decide

/-- The checker rejects the variant that would unlabel the secret input
    directly. -/
theorem leaky_not_WT :
    WT AB la 3 100 (.labeled .bool lh)
      (.lam (.bind (.unlabel (.var 0)) (.lam (.bind (.label (.labLit ld2) (.var 0))
        (.lam (.store (.val k2) (.var 0))))))) = false := by decide

/-- The fuel bound of `progH`. -/
theorem progH_blk : blk progH = 18 := by decide

theorem progH_WT : WT AB la 3 (blk progH) (.labeled .bool lh) progH = true := by decide
theorem progNest_WT : WT AB la 3 (blk progNest) (.labeled .bool lh) progNest = true := by decide
set_option maxRecDepth 100000 in
theorem progNest2_WT : WT APc la 3 (blk progNest2) (.labeled .bool lh) progNest2 = true := by
  decide
theorem progLabel_WT : WT AB la 3 (blk progLabel) (.labeled .bool lh) progLabel = true := by decide
theorem progHO_WT : WT AHO la 3 (blk progHO) (.labeled .bool lh) progHO = true := by decide
theorem progFetch_WT : WT AB la 3 (blk progFetch) (.labeled .bool lh) progFetch = true := by decide

/-- With `N = 0` (no high block allowed) `progH` is rejected: its block
    unlabels the secret. -/
theorem progH_not_WT0 : WT AB la 3 0 (.labeled .bool lh) progH = false := by decide

/-- A `store` inside a secret-dependent block is rejected: at a high
    label its guard `lcur ⊑ ℓ` fails and the block would never return. -/
theorem storeInBlock_not_WT :
    WT AB la 3 100 (.labeled .bool lh) (blockStore lh (.bind (.unlabel (.var 0))
      (.lam (.bind (.store (.val kk) (.var 1)) (.lam (.ret (.val (.bool true)))))))) = false := by
  decide

/-- A nested block at a label that is not above the outer bound is
    rejected: after the `unlabel` its entry guard `lcur ⊑ l` would fail. -/
theorem nestBelow_not_WT :
    WT AB la 3 100 (.labeled .bool lh) (blockStore lh (.bind (.unlabel (.var 0))
      (.lam (.bind (.toLabeled (.labLit ld) (.ret (.val (.bool true))))
        (.lam (.ret (.val (.bool true)))))))) = false := by
  decide

/-- A function parameter used twice inside a block is rejected (the
    measure `sz` could grow). -/
theorem dup_not_WT :
    WT AHO la 3 100 (.labeled .bool lh) (blockStore lh (.bind (.unlabel (.var 0))
      (.lam (.app (.lam (.bind (.app (.var 0) (.var 1)) (.lam (.app (.var 1) (.var 0))))) neg)))) =
      false := by
  decide

/-- The run of a demo program on the secret `true`, from the game's
    initial labels (`Start`/`Clr` of the keystore `{a, p}`). -/
def run (t : Term) (i : Nat) : LIOCfg :=
  NI.iter la (fun _ v _ => v) i
    ⟨⟨[["a", "p"]], [["a"], ["p"]], [["a"], ["p"]]⟩, ⟨[["a"], ["p"]], [["a", "p"]], [["a", "p"]]⟩,
      .app t (.val (.labeled (.bool true) lh))⟩

set_option maxRecDepth 100000 in
/-- `progH` really leaves the low state: the current label is above
    `ℓ = la` after 3 steps (inside the block), low again after 9, the
    store redex carries the negated bit at `{p}`, and the run ends in
    `done ()`. -/
theorem progH_runs :
    labelLeDec (run progH 3).lcur la = false ∧ labelLeDec (run progH 9).lcur la = true ∧
    (run progH 13).term = .store (.val kk) (.val (.labeled (.bool false) lh)) ∧
    (run progH 15).term = .done (.val .unit) := by
  decide

set_option maxRecDepth 100000 in
/-- `progNest` goes high inside the inner block (step 4), is low again
    when the inner block has returned into the outer one (step 10), high
    again when the outer block unlabels the inner result (step 15), low
    after the outer block (step 20), and ends in `done ()`. -/
theorem progNest_runs :
    labelLeDec (run progNest 4).lcur la = false ∧ labelLeDec (run progNest 10).lcur la = true ∧
    labelLeDec (run progNest 15).lcur la = false ∧ labelLeDec (run progNest 20).lcur la = true ∧
    (run progNest 26).term = .done (.val .unit) := by
  decide

/-- The adversary choosing `t` on the secret bits `false`/`true` at
    `{p}`, with an arbitrary strategy and guesser. -/
def bitAdv {Msg PK SK : Type} (t : Term) (S : List (Clause × SK) → Strategy Msg PK)
    (G : List (Clause × SK) → Hist Msg PK → Dist Bool) : Adversary Msg PK SK :=
  fun _ => Dist.pure (t, (.bool false, lh), (.bool true, lh), S, G)

section
variable [DecidableEq Msg] [Inhabited Msg]
  (ce : Cryptosystem Msg Msg Sig PKe SKe) (sg : Cryptosystem Msg Msg Sig PKs SKs)
  (codec : Codec Msg Sig) (pka : PKe × PKs) (ska : SKe × SKs)
  (S : List (Clause × (SKe × SKs)) → Strategy Msg (PKe × PKs))
  (G : List (Clause × (SKe × SKs)) → Hist Msg (PKe × PKs) → Dist Bool) (j fuel n : Nat)
  (hG : Dist.totalWeight (ce.gen n) ≈ Frac.one)
  (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
  (hS : ∀ sk m, Dist.totalWeight (sg.sign sk m) ≈ Frac.one)
  (hcorr : ∀ pk sk, (pk, sk) ∈ (ce.gen n).map Prod.fst → ∀ m c,
    c ∈ (ce.enc pk m).map Prod.fst → ce.dec sk c = m)
  (hSB : ∀ keys h ext, ext ∈ (S keys h).map Prod.fst →
    ∀ m l vk, Interaction.putBits m l vk ∈ ext → l.C.length ≤ 3)
  (hlenE : EncLenReg ce) (hlenP : PayLenReg ce codec)

/-- **The headline bound for any program that checks at the type of a
    secret bit**, from the type checker alone, for every `fuel ≥ N`
    (with `prog_WT`: the store/fetch/unlabel/relabel/store program, for
    every fuel). -/
theorem bit_le_cca (t : Term) (A : Ann) (N : Nat) (hN : N ≤ fuel)
    (hW : WT A la 3 N (.labeled .bool lh) t = true) :
    ctaAdv (pairCS ce sg) codec [("a", (pka, some ska))] (bitAdv t S G) ["p"] j fuel n ≤
      Frac.mul ⟨(j * 3 + 1) * (j * qLow fuel 3 + 1), 1, Nat.one_pos⟩
        (ccaAdvantage ce (cStar ce (j * 3 + 1)
          (fun pks => toC (simProg ce sg codec [("a", (pka, some ska))] (bitAdv t S G) ["p"]
            j fuel 3 n) pks 0 (j * qLow fuel 3 + 1))
          (Nat.succ_pos _) (Nat.succ_pos _) n) n) := by
  refine cta_le_cca_typed ce sg codec _ _ _ j fuel 3 n hG hE hS hcorr (by simp [domPrins])
    (by simp) (by simp) ?_ hlenE hlenP
  intro P' _ ch hch
  have := mem_pure hch; subst this
  refine ⟨⟨rfl, rfl, fun hc => ?_⟩, ⟨A, N, hN, hW, hW⟩, hSB⟩
  exfalso
  have := hc (fun p => p == "a")
    (by simp [authorityLabel, maxFormula, privPrins, evalCNF, evalClause])
  simp [lh, evalCNF, evalClause] at this

/-- The bound for `progH`, which computes on the secret inside a
    `toLabeled` block, for every `fuel ≥ 18 = blk progH`. -/
theorem high_le_cca (hfuel : 18 ≤ fuel) :
    ctaAdv (pairCS ce sg) codec [("a", (pka, some ska))] (bitAdv progH S G) ["p"] j fuel n ≤
      Frac.mul ⟨(j * 3 + 1) * (j * qLow fuel 3 + 1), 1, Nat.one_pos⟩
        (ccaAdvantage ce (cStar ce (j * 3 + 1)
          (fun pks => toC (simProg ce sg codec [("a", (pka, some ska))] (bitAdv progH S G)
            ["p"] j fuel 3 n) pks 0 (j * qLow fuel 3 + 1))
          (Nat.succ_pos _) (Nat.succ_pos _) n) n) :=
  bit_le_cca ce sg codec pka ska S G j fuel n hG hE hS hcorr hSB hlenE hlenP _ AB _
    (by rw [progH_blk]; exact hfuel) progH_WT

end

end Demo

end Typing

#print axioms Typing.high_progress
#print axioms Typing.good_of_typed
#print axioms Typing.cta_le_cca_typed
#print axioms Typing.Demo.progNest_WT
#print axioms Typing.Demo.high_le_cca
