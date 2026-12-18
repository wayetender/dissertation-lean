import Headline

/-! # A syntactic type system implying `Sim.Good` (Layer 5)

`Sim.Good`, the program hypothesis of `Sim.cta_le_cca`, is semantic.
This file gives a syntactic judgment that implies it.

* `LTy`: simple types whose `labeled` and `lbl` (singleton label) types
  carry *literal* labels.
* `HasTy ℓ B Γ t τ`: a simply-typed discipline for the whole term
  language except `getLabel`/`getClearance` (general `lam`/`app`, `fix`,
  `if`, `toLabeled`, ...), with three security side conditions:
  - `unlabel` only at a label `l ⊑ ℓ` (the *secret-oblivious* fragment);
  - `store k ⟨v : l⟩`: flat key and payload types, `|I(l)|+|C(l)| ≤ B`;
  - `fetch k ⟨vd : l⟩`: flat key type, default of base type
    (`unit`/`bool`/`str`: the only types a `valType`-respecting fetch
    oracle preserves).
* `infer`: a `Bool`-valued checker (`WT`) for the straight-line fragment
  (binders only as `bind t (λ. t')` continuations and the top `λ`),
  sound for `HasTy` (`infer_sound`).
* `good_of_typed`: well-typed programs are `Good` for *every* fuel.
* `cta_le_cca_typed`: the headline with `ChoiceTyped` instead of
  `ChoiceOK`; `Demo.leak_le_cca`: the store/fetch/unlabel/relabel/store
  program of `Store.Regress` on a secret bit, checked by `decide`.

**What the fragment excludes.**  A well-typed program never raises its
current label above `ℓ`: it may store, pass around, re-store and take
`labelOf` of secret labeled values, but may not `unlabel` them (not even
inside `toLabeled`).  Hence there are no high excursions, `RetTyped` and
return-to-low hold trivially, and the fuel bound is `f(t) = 0` (no
termination argument is needed, so even `fix` is allowed in `HasTy`).
Typing secret-dependent `toLabeled` blocks needs a flow-sensitive label
discipline plus termination and is left open. -/

namespace Typing
open OP Sim Store CCA

/-! ## Types -/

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

theorem flat_vty (v : Val) : NI.flat v = flatTy (vty v) := by
  induction v <;> simp_all [NI.flat, flatTy, vty]

theorem vty_base {τ : LTy} {v w : Val} (hb : baseTy τ = true) (hv : vty v = τ)
    (hw : valType w = valType v) : vty w = τ := by
  subst hv
  cases v <;> simp [vty, baseTy] at hb <;> cases w <;> simp_all [vty, valType]

/-- Typing contexts (de Bruijn). -/
abbrev Ctx := Nat → Option LTy

def Ctx.nil : Ctx := fun _ => none
def Ctx.cons (a : LTy) (Γ : Ctx) : Ctx
  | 0 => some a
  | n + 1 => Γ n
def Ctx.ofList (L : List LTy) : Ctx := fun n => L[n]?

theorem Ctx.ofList_cons (a : LTy) (L : List LTy) :
    Ctx.ofList (a :: L) = Ctx.cons a (Ctx.ofList L) := by
  funext n; cases n <;> simp [Ctx.ofList, Ctx.cons]

/-- **The typing judgment** `Γ ⊢ t : τ` for observer label `ℓ` and
    category bound `B`. -/
inductive HasTy (ell : Label) (B : Nat) : Ctx → Term → LTy → Prop
  | val {Γ v τ} (h : vty v = τ) : HasTy ell B Γ (.val v) τ
  | var {Γ n τ} (h : Γ n = some τ) : HasTy ell B Γ (.var n) τ
  | lam {Γ t a b} (h : HasTy ell B (Ctx.cons a Γ) t b) : HasTy ell B Γ (.lam t) (.fn a b)
  | app {Γ t1 t2 a b} (h1 : HasTy ell B Γ t1 (.fn a b)) (h2 : HasTy ell B Γ t2 a) :
      HasTy ell B Γ (.app t1 t2) b
  | fix {Γ t a} (h : HasTy ell B Γ t (.fn a a)) : HasTy ell B Γ (.fix t) a
  | if_ {Γ t1 t2 t3 a} (h1 : HasTy ell B Γ t1 .bool) (h2 : HasTy ell B Γ t2 a)
      (h3 : HasTy ell B Γ t3 a) : HasTy ell B Γ (.if_ t1 t2 t3) a
  | ret {Γ t a} (h : HasTy ell B Γ t a) : HasTy ell B Γ (.ret t) (.lio a)
  | done {Γ t a} (h : HasTy ell B Γ t a) : HasTy ell B Γ (.done t) (.lio a)
  | bind {Γ t1 t2 a b} (h1 : HasTy ell B Γ t1 (.lio a)) (h2 : HasTy ell B Γ t2 (.fn a (.lio b))) :
      HasTy ell B Γ (.bind t1 t2) (.lio b)
  | labLit {Γ l} : HasTy ell B Γ (.labLit l) (.lbl l)
  | label {Γ t1 t2 a l} (h1 : HasTy ell B Γ t1 (.lbl l)) (h2 : HasTy ell B Γ t2 a) :
      HasTy ell B Γ (.label t1 t2) (.lio (.labeled a l))
  | labelOf {Γ t a l} (h : HasTy ell B Γ t (.labeled a l)) :
      HasTy ell B Γ (.labelOf t) (.lio (.lbl l))
  | unlabel {Γ t a l} (h : HasTy ell B Γ t (.labeled a l)) (hl : labelLeDec l ell = true) :
      HasTy ell B Γ (.unlabel t) (.lio a)
  | lowerClearance {Γ t l} (h : HasTy ell B Γ t (.lbl l)) :
      HasTy ell B Γ (.lowerClearance t) (.lio .unit)
  | toLabeled {Γ t1 t2 a l} (h1 : HasTy ell B Γ t1 (.lbl l)) (h2 : HasTy ell B Γ t2 (.lio a)) :
      HasTy ell B Γ (.toLabeled t1 t2) (.lio (.labeled a l))
  | comp {Γ t a l1 l3 l2} (hl : labelLeDec l1 ell = true) (h : HasTy ell B Γ t (.lio a)) :
      HasTy ell B Γ (.comp l1 l3 l2 t) (.lio (.labeled a l2))
  | store {Γ t1 t2 k a l} (h1 : HasTy ell B Γ t1 k) (hk : flatTy k = true)
      (h2 : HasTy ell B Γ t2 (.labeled a l)) (ha : flatTy a = true)
      (hB : l.I.length + l.C.length ≤ B) : HasTy ell B Γ (.store t1 t2) (.lio .unit)
  | fetch {Γ t1 t2 k a l} (h1 : HasTy ell B Γ t1 k) (hk : flatTy k = true)
      (h2 : HasTy ell B Γ t2 (.labeled a l)) (ha : baseTy a = true) :
      HasTy ell B Γ (.fetch t1 t2) (.lio (.labeled a l))
  | joinOp {Γ t1 t2 l1 l2} (h1 : HasTy ell B Γ t1 (.lbl l1)) (h2 : HasTy ell B Γ t2 (.lbl l2)) :
      HasTy ell B Γ (.joinOp t1 t2) (.lbl (labelJoin l1 l2))
  | meetOp {Γ t1 t2 l1 l2} (h1 : HasTy ell B Γ t1 (.lbl l1)) (h2 : HasTy ell B Γ t2 (.lbl l2)) :
      HasTy ell B Γ (.meetOp t1 t2) (.lbl (labelMeet l1 l2))

variable {ell : Label} {B : Nat}

/-! ## Weakening and substitution -/

theorem shift_ty {Γ : Ctx} {t : Term} {τ : LTy} (h : HasTy ell B Γ t τ) :
    ∀ (Γ' : Ctx) (c : Nat), (∀ n, Γ' (if n < c then n else n + 1) = Γ n) →
      HasTy ell B Γ' (Term.shift c t) τ := by
  induction h with
  | var h =>
      rename_i Γ n τ
      intro Γ' c hc
      have := hc n
      simp only [Term.shift]
      split <;> rename_i hn <;> simp only [hn, if_true, if_false] at this <;>
        exact .var (this.trans h)
  | lam _ ih =>
      intro Γ' c hc
      refine .lam (ih _ (c + 1) fun n => ?_)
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
  | fix _ i => intro _ _ hc; exact .fix (i _ _ hc)
  | if_ _ _ _ i1 i2 i3 => intro _ _ hc; exact .if_ (i1 _ _ hc) (i2 _ _ hc) (i3 _ _ hc)
  | ret _ i => intro _ _ hc; exact .ret (i _ _ hc)
  | done _ i => intro _ _ hc; exact .done (i _ _ hc)
  | bind _ _ i1 i2 => intro _ _ hc; exact .bind (i1 _ _ hc) (i2 _ _ hc)
  | label _ _ i1 i2 => intro _ _ hc; exact .label (i1 _ _ hc) (i2 _ _ hc)
  | labelOf _ i => intro _ _ hc; exact .labelOf (i _ _ hc)
  | unlabel _ hl i => intro _ _ hc; exact .unlabel (i _ _ hc) hl
  | lowerClearance _ i => intro _ _ hc; exact .lowerClearance (i _ _ hc)
  | toLabeled _ _ i1 i2 => intro _ _ hc; exact .toLabeled (i1 _ _ hc) (i2 _ _ hc)
  | comp hl _ i => intro _ _ hc; exact .comp hl (i _ _ hc)
  | store _ hk _ ha hB i1 i2 => intro _ _ hc; exact .store (i1 _ _ hc) hk (i2 _ _ hc) ha hB
  | fetch _ hk _ ha i1 i2 => intro _ _ hc; exact .fetch (i1 _ _ hc) hk (i2 _ _ hc) ha
  | joinOp _ _ i1 i2 => intro _ _ hc; exact .joinOp (i1 _ _ hc) (i2 _ _ hc)
  | meetOp _ _ i1 i2 => intro _ _ hc; exact .meetOp (i1 _ _ hc) (i2 _ _ hc)

theorem subst_ty {Γ : Ctx} {t : Term} {τ σ : LTy} (h : HasTy ell B Γ t τ) :
    ∀ (Γ' : Ctx) (n : Nat) (s : Term),
      (∀ m, Γ m = if m = n then some σ else if m > n then Γ' (m - 1) else Γ' m) →
      HasTy ell B Γ' s σ → HasTy ell B Γ' (Term.subst t n s) τ := by
  induction h with
  | var h =>
      rename_i Γ m τ
      intro Γ' n s hc hs
      have := hc m
      simp only [Term.subst]
      split
      · rename_i e
        rw [if_pos e, h] at this
        cases this; exact hs
      · rename_i e
        rw [if_neg e] at this
        split <;> rename_i hn
        · rw [if_pos hn] at this; exact .var (this ▸ h)
        · rw [if_neg hn] at this; exact .var (this ▸ h)
  | lam _ ih =>
      intro Γ' n s hc hs
      refine .lam (ih _ (n + 1) _ (fun m => ?_) (shift_ty hs _ 0 fun n => by rw [if_neg (by omega)]; rfl))
      cases m with
      | zero => simp [Ctx.cons]
      | succ m =>
          have := hc m
          show _ = (if m + 1 = _ then _ else if m + 1 > _ then _ else _)
          by_cases e : m = n
          · rw [if_pos (by omega)]; rw [if_pos e] at this; exact this
          · rw [if_neg (by omega)]; rw [if_neg e] at this
            by_cases hn : m > n
            · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
              rw [if_pos (by omega)]; rw [if_pos hn] at this; exact this
            · rw [if_neg (by omega)]; rw [if_neg hn] at this; exact this
  | val h => intro _ _ _ _ _; exact .val h
  | labLit => intro _ _ _ _ _; exact .labLit
  | app _ _ i1 i2 => intro _ _ _ hc hs; exact .app (i1 _ _ _ hc hs) (i2 _ _ _ hc hs)
  | fix _ i => intro _ _ _ hc hs; exact .fix (i _ _ _ hc hs)
  | if_ _ _ _ i1 i2 i3 =>
      intro _ _ _ hc hs; exact .if_ (i1 _ _ _ hc hs) (i2 _ _ _ hc hs) (i3 _ _ _ hc hs)
  | ret _ i => intro _ _ _ hc hs; exact .ret (i _ _ _ hc hs)
  | done _ i => intro _ _ _ hc hs; exact .done (i _ _ _ hc hs)
  | bind _ _ i1 i2 => intro _ _ _ hc hs; exact .bind (i1 _ _ _ hc hs) (i2 _ _ _ hc hs)
  | label _ _ i1 i2 => intro _ _ _ hc hs; exact .label (i1 _ _ _ hc hs) (i2 _ _ _ hc hs)
  | labelOf _ i => intro _ _ _ hc hs; exact .labelOf (i _ _ _ hc hs)
  | unlabel _ hl i => intro _ _ _ hc hs; exact .unlabel (i _ _ _ hc hs) hl
  | lowerClearance _ i => intro _ _ _ hc hs; exact .lowerClearance (i _ _ _ hc hs)
  | toLabeled _ _ i1 i2 => intro _ _ _ hc hs; exact .toLabeled (i1 _ _ _ hc hs) (i2 _ _ _ hc hs)
  | comp hl _ i => intro _ _ _ hc hs; exact .comp hl (i _ _ _ hc hs)
  | store _ hk _ ha hB i1 i2 =>
      intro _ _ _ hc hs; exact .store (i1 _ _ _ hc hs) hk (i2 _ _ _ hc hs) ha hB
  | fetch _ hk _ ha i1 i2 =>
      intro _ _ _ hc hs; exact .fetch (i1 _ _ _ hc hs) hk (i2 _ _ _ hc hs) ha
  | joinOp _ _ i1 i2 => intro _ _ _ hc hs; exact .joinOp (i1 _ _ _ hc hs) (i2 _ _ _ hc hs)
  | meetOp _ _ i1 i2 => intro _ _ _ hc hs; exact .meetOp (i1 _ _ _ hc hs) (i2 _ _ _ hc hs)

/-- Substituting a closed argument for variable 0. -/
theorem subst0_ty {t s : Term} {a b : LTy} (h : HasTy ell B (Ctx.cons a Ctx.nil) t b)
    (hs : HasTy ell B Ctx.nil s a) : HasTy ell B Ctx.nil (Term.subst t 0 s) b :=
  subst_ty h _ 0 s (fun m => by cases m <;> simp [Ctx.cons, Ctx.nil]) hs

/-- Typing decomposes along evaluation contexts. -/
theorem plug_ty {Γ : Ctx} {E : ECtx} {r : Term} {τ : LTy} (h : HasTy ell B Γ (plug E r) τ) :
    ∃ σ, HasTy ell B Γ r σ ∧ ∀ r', HasTy ell B Γ r' σ → HasTy ell B Γ (plug E r') τ := by
  induction E generalizing τ with
  | hole => exact ⟨τ, h, fun _ h' => h'⟩
  | _ =>
      rename_i ih
      simp only [plug] at h ⊢
      cases h <;> obtain ⟨σ, hr, f⟩ := ih ‹_› <;>
        exact ⟨σ, hr, fun r' h' => by constructor <;> first | exact f r' h' | assumption⟩

/-! ## Preservation -/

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

/-- The join of two labels below `ℓ` is below `ℓ`. -/
theorem low_join {a l ell : Label} (ha : labelLeDec a ell = true) (hl : labelLeDec l ell = true) :
    labelLeDec (labelJoin a l) ell = true := by
  rw [labelLeDec_iff] at *
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨l1, l2, l3⟩ := hl
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · show evalCNF v (cand a.C l.C) = true
    rw [evalCNF_cand, a1 v hv, l1 v hv]; rfl
  · exact (evalCNF_cor_elim v hv).elim (a2 v) (l2 v)
  · exact (evalCNF_cor_elim v hv).elim (a3 v) (l3 v)

/-- **Preservation for redexes**: a well-typed redex in a low
    configuration steps to a term of the same type, in a low
    configuration. -/
theorem redex_pres {F : NI.Oracle} (hF : OracleTy F) {c c' : LIOCfg} {r : Term} {σ : LTy}
    (hr : HasTy ell B Ctx.nil r σ) (hc : labelLeDec c.lcur ell = true)
    (h : NI.redexStep ell F c r = some c') :
    HasTy ell B Ctx.nil c'.term σ ∧ labelLeDec c'.lcur ell = true := by
  unfold NI.redexStep at h
  split at h
  · split at h <;> simp at h
    subst h; cases hr; exact ⟨.ret (.val rfl), hc⟩
  · split at h <;> simp at h
    subst h
    cases hr with
    | fetch h1 hk h2 ha =>
        cases h2 with
        | val e =>
            simp only [vty, LTy.labeled.injEq] at e
            obtain ⟨e1, rfl⟩ := e
            exact ⟨.ret (.val (by simp only [vty, vty_base ha e1 (hF _ _ _)])), hc⟩
  · cases hp : pureStep ell c r with
    | none => simp [hp] at h
    | some p =>
        simp [hp] at h; subst h
        unfold pureStep at hp
        split at hp <;> (try split at hp) <;> simp at hp <;> obtain ⟨rfl, -⟩ := hp <;>
          refine ⟨?_, ?_⟩ <;> (try exact hc)
        · cases hr with | app h1 h2 => cases h1 with | lam hb => exact subst0_ty hb h2
        · cases hr with | fix h => cases h with | lam hb => exact subst0_ty hb (.fix (.lam hb))
        · cases hr with | if_ _ h2 _ => exact h2
        · cases hr with | if_ _ _ h3 => exact h3
        · cases hr with | ret h => exact .done h
        · cases hr with | bind h1 h2 => cases h1 with | done h => exact .app h2 h
        · cases hr with
          | label h1 h2 => cases h1; cases h2 with | val e => exact .ret (.val (by simp [vty, e]))
        · cases hr with
          | labelOf h =>
              cases h with
              | val e => simp only [vty, LTy.labeled.injEq] at e; obtain ⟨-, rfl⟩ := e; exact .ret .labLit
        · cases hr with
          | unlabel h hl =>
              cases h with | val e => simp only [vty, LTy.labeled.injEq] at e; exact .ret (.val e.1)
        · cases hr with
          | unlabel h hl =>
              cases h with
              | val e =>
                  simp only [vty, LTy.labeled.injEq] at e; obtain ⟨-, rfl⟩ := e; exact low_join hc hl
        · cases hr
        · cases hr
        · cases hr with | lowerClearance h => exact .ret (.val rfl)
        · cases hr with | joinOp h1 h2 => cases h1; cases h2; exact .labLit
        · cases hr with | meetOp h1 h2 => cases h1; cases h2; exact .labLit
        · cases hr with | toLabeled h1 h2 => cases h1; exact .comp hc h2
        · cases hr with | comp hl h => cases h with | done h => exact .label .labLit h
        · cases hr with | comp hl h => exact hl

/-! ## Well-typed configurations are `Good` -/

/-- A well-typed low configuration. -/
def WTC (ell : Label) (B : Nat) (c : LIOCfg) : Prop :=
  labelLeDec c.lcur ell = true ∧ ∃ τ, HasTy ell B Ctx.nil c.term τ

theorem step_wtc {F : NI.Oracle} (hF : OracleTy F) {c : LIOCfg} (h : WTC ell B c) :
    WTC ell B (NI.step ell F c) := by
  unfold NI.step
  split
  · exact h
  · rename_i E r hf
    split
    · exact h
    · rename_i c' hs
      obtain ⟨hl, τ, ht⟩ := h
      rw [← findRedex_plug hf] at ht
      obtain ⟨σ, hr, f⟩ := plug_ty ht
      obtain ⟨h1, h2⟩ := redex_pres hF hr hl hs
      exact ⟨h2, τ, f _ h1⟩

theorem iter_wtc {F : NI.Oracle} (hF : OracleTy F) : ∀ (i : Nat) {c : LIOCfg}, WTC ell B c →
    WTC ell B (NI.iter ell F i c)
  | 0, _, h => h
  | i + 1, _, h => iter_wtc hF i (step_wtc hF h)

theorem run_wtc {F : NI.Oracle} (hF : OracleTy F) : ∀ (n : Nat) {c : LIOCfg}, WTC ell B c →
    WTC ell B (NI.run ell F n c)
  | 0, _, h => h
  | n + 1, c, h => by
      simp only [NI.run]
      split
      · exact h
      · exact run_wtc hF n (step_wtc hF h)

theorem wtc_flatStore {c : LIOCfg} (h : WTC ell B c) : FlatStore ell B c := by
  intro E k v l hf _
  obtain ⟨-, τ, ht⟩ := h
  rw [← findRedex_plug hf] at ht
  obtain ⟨σ, hr, -⟩ := plug_ty ht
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

theorem wtc_flatFetch {c : LIOCfg} (h : WTC ell B c) : FlatFetch c := by
  intro E k vd ld hf
  obtain ⟨-, τ, ht⟩ := h
  rw [← findRedex_plug hf] at ht
  obtain ⟨σ, hr, -⟩ := plug_ty ht
  cases hr with
  | fetch h1 hk h2 ha => cases h1 with | val e1 => subst e1; rw [flat_vty]; exact hk

/-- **Well-typed low configurations are `Good`**, for every fuel: they
    never leave the low state, so typed returns and return-to-low are
    immediate, and store/fetch redexes are flat by typing. -/
theorem good_of_wtc (fuel : Nat) {a0 a1 : LIOCfg} (h0 : WTC ell B a0) (h1 : WTC ell B a1) :
    Good ell fuel B a0 a1 := by
  have reach : ∀ c0 c1, Reach ell fuel a0 a1 c0 c1 → WTC ell B c0 ∧ WTC ell B c1 := by
    intro c0 c1 h
    induction h with
    | init => exact ⟨h0, h1⟩
    | step _ F0 F1 t0 t1 _ ih =>
        exact ⟨run_wtc t0 fuel (step_wtc t0 ih.1), run_wtc t1 fuel (step_wtc t1 ih.2)⟩
  refine ⟨fun c0 c1 hr F0 F1 t0 t1 _ => ?_⟩
  obtain ⟨w0, w1⟩ := reach c0 c1 hr
  refine ⟨?_, (run_wtc t0 fuel (step_wtc t0 w0)).1, (run_wtc t1 fuel (step_wtc t1 w1)).1,
    wtc_flatStore w0, wtc_flatStore w1, fun i _ => wtc_flatFetch (iter_wtc t0 i w0),
    fun i _ => wtc_flatFetch (iter_wtc t1 i w1)⟩
  intro i j E E' l1 l3 l2 x0 x1 _ hh _ _ _
  have := hh.not_low
  rw [(iter_wtc t0 i w0).1] at this
  cases this

/-! ## The checker -/

/-- **Type inference** for the straight-line fragment: binders occur
    only as `bind t (λ. t')` continuations.  No `app`, `fix`, `comp`,
    `done`, `getLabel`, `getClearance`. -/
def infer (ell : Label) (B : Nat) : List LTy → Term → Option LTy
  | _, .val v => some (vty v)
  | Γ, .var n => Γ[n]?
  | _, .labLit l => some (.lbl l)
  | Γ, .ret t => (infer ell B Γ t).map .lio
  | Γ, .bind t1 (.lam t2) =>
      match infer ell B Γ t1 with
      | some (.lio a) =>
          match infer ell B (a :: Γ) t2 with
          | some (.lio b) => some (.lio b)
          | _ => none
      | _ => none
  | Γ, .if_ t1 t2 t3 =>
      match infer ell B Γ t1, infer ell B Γ t2, infer ell B Γ t3 with
      | some .bool, some a, some b => if a = b then some a else none
      | _, _, _ => none
  | Γ, .label t1 t2 =>
      match infer ell B Γ t1, infer ell B Γ t2 with
      | some (.lbl l), some a => some (.lio (.labeled a l))
      | _, _ => none
  | Γ, .labelOf t =>
      match infer ell B Γ t with
      | some (.labeled _ l) => some (.lio (.lbl l))
      | _ => none
  | Γ, .unlabel t =>
      match infer ell B Γ t with
      | some (.labeled a l) => if labelLeDec l ell then some (.lio a) else none
      | _ => none
  | Γ, .lowerClearance t =>
      match infer ell B Γ t with
      | some (.lbl _) => some (.lio .unit)
      | _ => none
  | Γ, .toLabeled t1 t2 =>
      match infer ell B Γ t1, infer ell B Γ t2 with
      | some (.lbl l), some (.lio a) => some (.lio (.labeled a l))
      | _, _ => none
  | Γ, .store t1 t2 =>
      match infer ell B Γ t1, infer ell B Γ t2 with
      | some k, some (.labeled a l) =>
          if flatTy k && flatTy a && decide (l.I.length + l.C.length ≤ B) then some (.lio .unit)
          else none
      | _, _ => none
  | Γ, .fetch t1 t2 =>
      match infer ell B Γ t1, infer ell B Γ t2 with
      | some k, some (.labeled a l) =>
          if flatTy k && baseTy a then some (.lio (.labeled a l)) else none
      | _, _ => none
  | Γ, .joinOp t1 t2 =>
      match infer ell B Γ t1, infer ell B Γ t2 with
      | some (.lbl l1), some (.lbl l2) => some (.lbl (labelJoin l1 l2))
      | _, _ => none
  | Γ, .meetOp t1 t2 =>
      match infer ell B Γ t1, infer ell B Γ t2 with
      | some (.lbl l1), some (.lbl l2) => some (.lbl (labelMeet l1 l2))
      | _, _ => none
  | _, _ => none

/-- **The syntactic judgment on programs**: `t = λx. body` and `body`
    checks, with `x : τ` (the type of the labeled input), at some
    computation type. -/
def WT (ell : Label) (B : Nat) (τ : LTy) : Term → Bool
  | .lam b => match infer ell B [τ] b with
      | some (.lio _) => true
      | _ => false
  | _ => false

private def Q (ell : Label) (B : Nat) (t : Term) : Prop :=
  ∀ Γ τ, infer ell B Γ t = some τ → HasTy ell B (Ctx.ofList Γ) t τ ∧ compTriples t = []

theorem infer_sound_aux (t : Term) : Q ell B t ∧ ∀ b, t = .lam b → Q ell B b := by
  induction t with
  | lam b ih => exact ⟨fun Γ τ h => by simp [infer] at h, fun b' e => by cases e; exact ih.1⟩
  | val v => exact ⟨fun Γ τ h => by simp [infer] at h; exact ⟨.val h, rfl⟩, fun _ e => by cases e⟩
  | var n => exact ⟨fun Γ τ h => by simp [infer] at h; exact ⟨.var h, rfl⟩, fun _ e => by cases e⟩
  | labLit l =>
      exact ⟨fun Γ τ h => by simp [infer] at h; subst h; exact ⟨.labLit, rfl⟩, fun _ e => by cases e⟩
  | ret t ih =>
      refine ⟨fun Γ τ h => ?_, fun _ e => by cases e⟩
      simp only [infer, Option.map_eq_some'] at h
      obtain ⟨a, ha, rfl⟩ := h
      exact ⟨.ret (ih.1 _ _ ha).1, (ih.1 _ _ ha).2⟩
  | bind t1 t2 ih1 ih2 =>
      refine ⟨fun Γ τ h => ?_, fun _ e => by cases e⟩
      cases t2 <;> simp only [infer] at h <;> try (cases h; done)
      rename_i b
      split at h <;> try (cases h; done)
      split at h <;> cases h
      have a1 := ih1.1 _ _ ‹_›
      have a2 := ih2.2 b rfl _ _ ‹_›
      rw [Ctx.ofList_cons] at a2
      exact ⟨.bind a1.1 (.lam a2.1), by simp [compTriples, a1.2, a2.2]⟩
  | if_ t1 t2 t3 ih1 ih2 ih3 =>
      refine ⟨fun Γ τ h => ?_, fun _ e => by cases e⟩
      simp only [infer] at h
      split at h <;> try (cases h; done)
      split at h <;> cases h
      rename_i e; subst e
      have a1 := ih1.1 _ _ ‹_›
      have a2 := ih2.1 _ _ ‹_›
      have a3 := ih3.1 _ _ ‹_›
      exact ⟨.if_ a1.1 a2.1 a3.1, by simp [compTriples, a1.2, a2.2, a3.2]⟩
  | label t1 t2 ih1 ih2 =>
      refine ⟨fun Γ τ h => ?_, fun _ e => by cases e⟩
      simp only [infer] at h
      split at h <;> cases h
      have a1 := ih1.1 _ _ ‹_›
      have a2 := ih2.1 _ _ ‹_›
      exact ⟨.label a1.1 a2.1, by simp [compTriples, a1.2, a2.2]⟩
  | labelOf t ih =>
      refine ⟨fun Γ τ h => ?_, fun _ e => by cases e⟩
      simp only [infer] at h
      split at h <;> cases h
      have a1 := ih.1 _ _ ‹_›
      exact ⟨.labelOf a1.1, a1.2⟩
  | unlabel t ih =>
      refine ⟨fun Γ τ h => ?_, fun _ e => by cases e⟩
      simp only [infer] at h
      split at h <;> try (cases h; done)
      split at h <;> cases h
      have a1 := ih.1 _ _ ‹_›
      exact ⟨.unlabel a1.1 ‹_›, a1.2⟩
  | lowerClearance t ih =>
      refine ⟨fun Γ τ h => ?_, fun _ e => by cases e⟩
      simp only [infer] at h
      split at h <;> cases h
      have a1 := ih.1 _ _ ‹_›
      exact ⟨.lowerClearance a1.1, a1.2⟩
  | toLabeled t1 t2 ih1 ih2 =>
      refine ⟨fun Γ τ h => ?_, fun _ e => by cases e⟩
      simp only [infer] at h
      split at h <;> cases h
      have a1 := ih1.1 _ _ ‹_›
      have a2 := ih2.1 _ _ ‹_›
      exact ⟨.toLabeled a1.1 a2.1, by simp [compTriples, a1.2, a2.2]⟩
  | store t1 t2 ih1 ih2 =>
      refine ⟨fun Γ τ h => ?_, fun _ e => by cases e⟩
      simp only [infer] at h
      split at h <;> try (cases h; done)
      split at h <;> cases h
      rename_i hg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      have a1 := ih1.1 _ _ ‹_›
      have a2 := ih2.1 _ _ ‹_›
      exact ⟨.store a1.1 hg.1.1 a2.1 hg.1.2 hg.2, by simp [compTriples, a1.2, a2.2]⟩
  | fetch t1 t2 ih1 ih2 =>
      refine ⟨fun Γ τ h => ?_, fun _ e => by cases e⟩
      simp only [infer] at h
      split at h <;> try (cases h; done)
      split at h <;> cases h
      rename_i hg
      simp only [Bool.and_eq_true] at hg
      have a1 := ih1.1 _ _ ‹_›
      have a2 := ih2.1 _ _ ‹_›
      exact ⟨.fetch a1.1 hg.1 a2.1 hg.2, by simp [compTriples, a1.2, a2.2]⟩
  | joinOp t1 t2 ih1 ih2 =>
      refine ⟨fun Γ τ h => ?_, fun _ e => by cases e⟩
      simp only [infer] at h
      split at h <;> cases h
      have a1 := ih1.1 _ _ ‹_›
      have a2 := ih2.1 _ _ ‹_›
      exact ⟨.joinOp a1.1 a2.1, by simp [compTriples, a1.2, a2.2]⟩
  | meetOp t1 t2 ih1 ih2 =>
      refine ⟨fun Γ τ h => ?_, fun _ e => by cases e⟩
      simp only [infer] at h
      split at h <;> cases h
      have a1 := ih1.1 _ _ ‹_›
      have a2 := ih2.1 _ _ ‹_›
      exact ⟨.meetOp a1.1 a2.1, by simp [compTriples, a1.2, a2.2]⟩
  | _ => exact ⟨fun Γ τ h => by simp [infer] at h, fun _ e => by cases e⟩

/-- **Soundness of the checker.** -/
theorem infer_sound {Γ : List LTy} {t : Term} {τ : LTy} (h : infer ell B Γ t = some τ) :
    HasTy ell B (Ctx.ofList Γ) t τ := ((infer_sound_aux t).1 Γ τ h).1

/-- A checked program is a closed function from its input type and has
    no `comp` nodes. -/
theorem WT_sound {τ : LTy} {t : Term} (h : WT ell B τ t = true) :
    (∃ σ, HasTy ell B Ctx.nil t (.fn τ σ)) ∧ compTriples t = [] := by
  cases t with
  | lam b =>
      simp only [WT] at h
      split at h <;> try (cases h; done)
      rename_i a hb
      have := (infer_sound_aux b).1 _ _ hb
      rw [Ctx.ofList_cons] at this
      exact ⟨⟨_, .lam this.1⟩, this.2⟩
  | _ => simp [WT] at h

/-- **Well-typed programs are `Good`** (for every fuel: `f(t) = 0`).
    If `t` checks against the types of both inputs and the starting
    label is below `ℓ`, the two initial configurations of the CTA game
    satisfy the semantic hypothesis of `Sim.cta_le_cca`. -/
theorem good_of_typed (ell : Label) (fuel B : Nat) (lc lr : Label) (t : Term) (v0 v1 : Val)
    (l0 l1 : Label) (hlc : labelLeDec lc ell = true)
    (h0 : WT ell B (.labeled (vty v0) l0) t = true)
    (h1 : WT ell B (.labeled (vty v1) l1) t = true) :
    Good ell fuel B ⟨lc, lr, .app t (.val (.labeled v0 l0))⟩
      ⟨lc, lr, .app t (.val (.labeled v1 l1))⟩ := by
  obtain ⟨σ0, t0⟩ := (WT_sound h0).1
  obtain ⟨σ1, t1⟩ := (WT_sound h1).1
  exact good_of_wtc fuel ⟨hlc, σ0, .app t0 (.val rfl)⟩ ⟨hlc, σ1, .app t1 (.val rfl)⟩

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
    inputs are low-equivalent, the program `t` passes the checker `WT`
    at the type of either input, and the strategy writes labels of at
    most `B` confidentiality categories.  Unlike `Sim.ChoiceOK` it does
    not mention the semantics, the keystore or the fuel. -/
def ChoiceTyped {PK SK : Type} (ell : Label) (B : Nat) (ch : Choice Msg PK SK) : Prop :=
  lowEquivC ell ch.2.1 ch.2.2.1 ∧
  WT ell B (.labeled (vty ch.2.1.1) ch.2.1.2) ch.1 = true ∧
  WT ell B (.labeled (vty ch.2.2.1.1) ch.2.2.1.2) ch.1 = true ∧
  (∀ keys h ext, ext ∈ (ch.2.2.2.1 keys h).map Prod.fst →
    ∀ m l vk, Interaction.putBits m l vk ∈ ext → l.C.length ≤ B)

/-- A typed choice is admissible (`Sim.ChoiceOK`) for every fuel and
    every keystore whose start label is below `ℓ`. -/
theorem choiceOK_of_typed {PK SK : Type} {ell : Label} {B : Nat} (fuel : Nat)
    (P : Keystore PK SK) {ch : Choice Msg PK SK} (h : ChoiceTyped ell B ch)
    (hP : labelLeDec (startLabel P) ell = true) : ChoiceOK ell fuel B P ch :=
  ⟨h.1, (WT_sound h.2.1).2, good_of_typed ell fuel B _ _ _ _ _ _ _ hP h.2.1 h.2.2.1, h.2.2.2⟩

/-- **Theorem 5.3, reduction form, for typed programs.**  As
    `Sim.cta_le_cca`, with the semantic `ChoiceOK`/`Good` replaced by the
    syntactic `ChoiceTyped`; the adversary controls at least one
    principal (`P0 ≠ []`).  Holds for every fuel. -/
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
        ChoiceTyped (authorityLabel P0) B ch) :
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
    choiceOK_of_typed fuel _ (hA P' hP' ch hch) (start_low P0 P' hne)

/-! ## A concrete instance: store; fetch; unlabel; relabel; store -/

namespace Demo
open Store.Regress (lh ld ld2 kk k2 prog)

/-- The observer of the instance: the adversary principal `a`. -/
def la : Label := ⟨[["a"]], [["a"]], [["a"]]⟩

/-- The `Store.Regress` program (store the input at `k`; fetch `k` with
    a default at the low label `ld`; unlabel; relabel at `ld2`; store at
    `k2`) passes the checker at the type of a secret bit `⟨b : {p}⟩`. -/
theorem prog_WT : WT la 3 (.labeled .bool lh) (prog ld) = true := by decide

/-- The checker rejects the variant that would unlabel the secret input
    directly. -/
theorem leaky_not_WT :
    WT la 3 (.labeled .bool lh)
      (.lam (.bind (.unlabel (.var 0)) (.lam (.bind (.label (.labLit ld2) (.var 0))
        (.lam (.store (.val k2) (.var 0))))))) = false := by decide

/-- The adversary of `Store.Regress.attacker` with an arbitrary
    strategy and guesser: secret bits `false`/`true` at `{p}`. -/
def leakAdv {Msg PK SK : Type} (S : List (Clause × SK) → Strategy Msg PK)
    (G : List (Clause × SK) → Hist Msg PK → Dist Bool) : Adversary Msg PK SK :=
  fun _ => Dist.pure (prog ld, (.bool false, lh), (.bool true, lh), S, G)

/-- **The headline bound for the store/fetch/unlabel/relabel/store
    program on a secret bit**, obtained from the type checker alone. -/
theorem leak_le_cca [DecidableEq Msg] [Inhabited Msg]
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
      ∀ m l vk, Interaction.putBits m l vk ∈ ext → l.C.length ≤ 3) :
    ctaAdv (pairCS ce sg) codec [("a", (pka, some ska))] (leakAdv S G) ["p"] j fuel n ≤
      Frac.mul ⟨(j * 3 + 1) * (j * qLow fuel 3 + 1), 1, Nat.one_pos⟩
        (ccaAdvantage ce (cStar ce (j * 3 + 1)
          (fun pks => toC (simProg ce sg codec [("a", (pka, some ska))] (leakAdv S G) ["p"]
            j fuel 3 n) pks 0 (j * qLow fuel 3 + 1))
          (Nat.succ_pos _) (Nat.succ_pos _) n) n) := by
  refine cta_le_cca_typed ce sg codec _ _ _ j fuel 3 n hG hE hS hcorr (by simp [domPrins])
    (by simp) (by simp) ?_
  intro P' _ ch hch
  have := mem_pure hch; subst this
  refine ⟨⟨rfl, rfl, fun hc => ?_⟩, prog_WT, prog_WT, hSB⟩
  exfalso
  have := hc (fun p => p == "a")
    (by simp [authorityLabel, maxFormula, privPrins, evalCNF, evalClause])
  simp [lh, evalCNF, evalClause] at this

end Demo

end Typing

#print axioms Typing.good_of_typed
#print axioms Typing.cta_le_cca_typed
#print axioms Typing.Demo.prog_WT
#print axioms Typing.Demo.leak_le_cca
