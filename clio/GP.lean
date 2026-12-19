import Prog
import EUF

/-! # Programs over an abstract key module (`GP`)

The store semantics of `Store.lean` is written once, as an interaction
tree `GP Q R α` over the queries `Q` of a *key module* (answers of type
`R q`).  A game is such a tree together with a handler for the queries:

* `GP.run h t s`: the semantics for a stateful handler
  `h : (q : Q) → σ → Dist (R q × σ)`;
* `GP.toProg h t`, `GP.toSP h t`: the tree with every query replaced by
  a program over the LR-CCA oracles (`OP.Prog`) or the signing oracle
  (`EUF.SP`): this is how reductions are obtained from the semantics;
* `run_rel`, `toProg_rel`, `toSP_rel`: *same tree, related handlers*:
  if the handlers are coupled query by query (preserving a relation on
  their states), so are the runs.  A reduction's simulation proof is
  therefore a statement about its handler only;
* `Sub`: sub-probability (acceptance probabilities at most one), closed
  under `bind` and `run`;
* `toProg_QB`: a handler that pays for each of its oracle queries from
  a budget kept in its state makes at most that many queries. -/

/-- Interaction trees over queries `Q` with answers `R q`. -/
inductive GP (Q : Type) (R : Q → Type) (α : Type) : Type 1 where
  | ret : α → GP Q R α
  | samp {β : Type} : Dist β → (β → GP Q R α) → GP Q R α
  | ask (q : Q) : (R q → GP Q R α) → GP Q R α

namespace GP
open OP EUF

variable {Q : Type} {R : Q → Type} {α β σ σ' τ : Type}

/-- Sequential composition. -/
def bind : GP Q R α → (α → GP Q R β) → GP Q R β
  | .ret a, f => f a
  | .samp d k, f => .samp d fun x => (k x).bind f
  | .ask q k, f => .ask q fun r => (k r).bind f

@[simp] theorem ret_bind (a : α) (f : α → GP Q R β) : (GP.ret a).bind f = f a := rfl
@[simp] theorem samp_bind {γ : Type} (d : Dist γ) (k : γ → GP Q R α) (f : α → GP Q R β) :
    (GP.samp d k).bind f = .samp d fun x => (k x).bind f := rfl
@[simp] theorem ask_bind (q : Q) (k : R q → GP Q R α) (f : α → GP Q R β) :
    (GP.ask q k).bind f = .ask q fun r => (k r).bind f := rfl

/-- A stateful handler: the answer to a query and the new state. -/
abbrev Handler (Q : Type) (R : Q → Type) (σ : Type) := (q : Q) → σ → Dist (R q × σ)

/-- Run a tree against a handler. -/
def run (h : Handler Q R σ) : GP Q R α → σ → Dist (α × σ)
  | .ret a, s => Dist.pure (a, s)
  | .samp d k, s => Dist.bind d fun x => run h (k x) s
  | .ask q k, s => Dist.bind (h q s) fun r => run h (k r.1) r.2

theorem run_bind (h : Handler Q R σ) (p : GP Q R α) (f : α → GP Q R β) : ∀ s,
    run h (p.bind f) s = Dist.bind (run h p s) fun r => run h (f r.1) r.2 := by
  induction p with
  | ret a => intro s; simp only [bind, run, Dist.bind_pure_left_dist]
  | samp d k ih => intro s; simp only [bind, run, Dist.bind_assoc]; congr 1; funext x; exact ih x s
  | ask q k ih =>
      intro s; simp only [bind, run, Dist.bind_assoc]; congr 1; funext r; exact ih _ _

/-- **Same tree, related handlers.**  If two handlers are coupled on
    every query, with equal answers and `I`-related states, then so are
    the two runs of any tree. -/
theorem run_rel {h : Handler Q R σ} {h' : Handler Q R σ'} (I : σ → σ' → Prop)
    (hq : ∀ q s s', I s s' → Rel (fun x y => x.1 = y.1 ∧ I x.2 y.2) (h q s) (h' q s')) :
    ∀ (t : GP Q R α) s s', I s s' →
      Rel (fun x y => x.1 = y.1 ∧ I x.2 y.2) (run h t s) (run h' t s') := by
  intro t
  induction t with
  | ret a => intro s s' hI; exact Rel.pure ⟨rfl, hI⟩
  | samp d k ih => intro s s' hI; exact Rel.same d fun x _ => ih x s s' hI
  | ask q k ih =>
      intro s s' hI
      refine Rel.bind (hq q s s' hI) fun x y hxy => ?_
      obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
      obtain ⟨e, hI'⟩ := hxy
      simp only at e hI'; subst e
      exact ih _ _ _ hI'

/-! ## Into `OP.Prog` (LR-CCA oracles) -/

section ToProg
variable {PKe SKe Msg Sig : Type}

/-- Replace every query by a program over the LR-CCA oracles (with a
    handler state `τ`). -/
def toProg (h : (q : Q) → τ → Prog PKe Msg (R q × τ)) : GP Q R α → τ → Prog PKe Msg (α × τ)
  | .ret a, t => .ret (a, t)
  | .samp d k, t => .samp d fun x => toProg h (k x) t
  | .ask q k, t => (h q t).bind fun r => toProg h (k r.1) r.2

/-- **Same tree, handler in `Prog`.**  If the lazy semantics of the
    `Prog` handler is coupled with a `Dist` handler on every query, so
    are the compiled tree and the run. -/
theorem toProg_rel [DecidableEq Msg] (ce : Cryptosystem Msg Msg Sig PKe SKe) (n : Nat) (b : Bool)
    {h : (q : Q) → τ → Prog PKe Msg (R q × τ)} {h' : Handler Q R σ}
    (J : τ × Keys PKe SKe × List (Nat × Msg) → σ → Prop)
    (hq : ∀ q t keys L s, J (t, keys, L) s →
      Rel (fun x y => x.1.1 = y.1 ∧ J (x.1.2, x.2) y.2) (runL ce n b (h q t) keys L) (h' q s)) :
    ∀ (p : GP Q R α) t keys L s, J (t, keys, L) s →
      Rel (fun x y => x.1.1 = y.1 ∧ J (x.1.2, x.2) y.2)
        (runL ce n b (toProg h p t) keys L) (run h' p s) := by
  intro p
  induction p with
  | ret a => intro t keys L s hJ; exact Rel.pure ⟨rfl, hJ⟩
  | samp d k ih => intro t keys L s hJ; exact Rel.same d fun x _ => ih x t keys L s hJ
  | ask q k ih =>
      intro t keys L s hJ
      simp only [toProg, runL_bind, run]
      refine Rel.bind (hq q t keys L s hJ) fun x y hxy => ?_
      obtain ⟨⟨x1, x2⟩, x3, x4⟩ := x; obtain ⟨y1, y2⟩ := y
      obtain ⟨e, hJ'⟩ := hxy
      simp only at e hJ'; subst e
      exact ih _ _ _ _ _ hJ'

/-- `PB φ p b`: on every path, the number of oracle queries of `p` plus
    the potential `φ` of the returned state is at most `b`. -/
inductive PB (φ : τ → Nat) : Prog PKe Msg (α × τ) → Nat → Prop
  | ret (a : α) (t : τ) (b : Nat) (h : φ t ≤ b) : PB φ (.ret (a, t)) b
  | samp {γ : Type} {d : Dist γ} {k : γ → Prog PKe Msg (α × τ)} {b : Nat}
      (h : ∀ x, PB φ (k x) b) : PB φ (.samp d k) b
  | key {k : Nat → PKe → Prog PKe Msg (α × τ)} {b : Nat} (h : ∀ i pk, PB φ (k i pk) b) :
      PB φ (.key k) b
  | lr {j : Nat} {m0 m1 : Msg} {k : Msg → Prog PKe Msg (α × τ)} {b : Nat}
      (h : ∀ c, PB φ (k c) b) : PB φ (.lr j m0 m1 k) (b + 1)
  | dec {j : Nat} {c : Msg} {k : Option Msg → Prog PKe Msg (α × τ)} {b : Nat}
      (h : ∀ r, PB φ (k r) b) : PB φ (.dec j c k) (b + 1)

theorem PB.bind_QB {φ : τ → Nat} {p : Prog PKe Msg (α × τ)} {b : Nat} (h : PB φ p b)
    {f : α × τ → Prog PKe Msg β} (hf : ∀ a t, Prog.QB (f (a, t)) (φ t)) :
    Prog.QB (p.bind f) b := by
  induction h with
  | ret a t b h => exact (hf a t).mono h
  | samp _ ih => exact .samp fun x => ih x
  | key _ ih => exact .key fun i pk => ih i pk
  | lr _ ih => exact .lr fun c => ih c
  | dec _ ih => exact .dec fun r => ih r

/-- **Budgeted handlers.**  If every call of the handler pays for its
    oracle queries from the potential of its state, the compiled tree
    makes at most `φ t` queries. -/
theorem toProg_QB {h : (q : Q) → τ → Prog PKe Msg (R q × τ)} (φ : τ → Nat)
    (hq : ∀ q t, PB φ (h q t) (φ t)) :
    ∀ (p : GP Q R α) t, Prog.QB (toProg h p t) (φ t) := by
  intro p
  induction p with
  | ret a => intro t; exact .ret _ _
  | samp d k ih => intro t; exact .samp fun x => ih x t
  | ask q k ih => intro t; exact (hq q t).bind_QB fun a t' => ih a t'

/-- A handler that requests no keys compiles to a tree that requests none. -/
theorem toProg_KB {h : (q : Q) → τ → Prog PKe Msg (R q × τ)} (hq : ∀ q t, Prog.KB (h q t) 0) :
    ∀ (p : GP Q R α) t, Prog.KB (toProg h p t) 0 := by
  intro p
  induction p with
  | ret a => intro t; exact .ret _ _
  | samp d k ih => intro t; exact .samp fun x => ih x t
  | ask q k ih => intro t; exact (hq q t).bind (K' := 0) fun r => ih r.1 r.2

end ToProg

/-! ## Into `EUF.SP` (signing oracle) -/

section ToSP
variable {Msg Sig PKs SKs Cipher : Type}

/-- Replace every query by a program over the signing oracle. -/
def toSP (h : (q : Q) → τ → SP PKs Msg Sig (R q × τ)) : GP Q R α → τ → SP PKs Msg Sig (α × τ)
  | .ret a, t => .ret (a, t)
  | .samp d k, t => .samp d fun x => toSP h (k x) t
  | .ask q k, t => (h q t).bind fun r => toSP h (k r.1) r.2

/-- **Same tree, handler in `SP`.** -/
theorem toSP_rel (sg : Cryptosystem Msg Cipher Sig PKs SKs) (n : Nat)
    {h : (q : Q) → τ → SP PKs Msg Sig (R q × τ)} {h' : Handler Q R σ}
    (J : τ × (Option (PKs × SKs) × List Msg) → σ → Prop)
    (hq : ∀ q t st s, J (t, st) s →
      Rel (fun x y => x.1.1 = y.1 ∧ J (x.1.2, x.2) y.2) (lrun sg n (h q t) st) (h' q s)) :
    ∀ (p : GP Q R α) t st s, J (t, st) s →
      Rel (fun x y => x.1.1 = y.1 ∧ J (x.1.2, x.2) y.2)
        (lrun sg n (toSP h p t) st) (run h' p s) := by
  intro p
  induction p with
  | ret a => intro t st s hJ; exact Rel.pure ⟨rfl, hJ⟩
  | samp d k ih => intro t st s hJ; exact Rel.same d fun x _ => ih x t st s hJ
  | ask q k ih =>
      intro t st s hJ
      simp only [toSP, lrun_bind, run]
      refine Rel.bind (hq q t st s hJ) fun x y hxy => ?_
      obtain ⟨⟨x1, x2⟩, x3⟩ := x; obtain ⟨y1, y2⟩ := y
      obtain ⟨e, hJ'⟩ := hxy
      simp only at e hJ'; subst e
      exact ih _ _ _ _ hJ'

end ToSP

/-! ## Probability helpers -/

/-- Probability of a bind is sub-additive in the continuation. -/
theorem prob_bind_le_add {d : Dist α} {f g1 g2 : α → Dist β} {p : β → Bool}
    (h : ∀ a ∈ d.map Prod.fst,
      Dist.prob (f a) p ≤ Frac.add (Dist.prob (g1 a) p) (Dist.prob (g2 a) p)) :
    Dist.prob (Dist.bind d f) p ≤
      Frac.add (Dist.prob (Dist.bind d g1) p) (Dist.prob (Dist.bind d g2) p) := by
  have hsum : Frac.sum (d.map fun (a, w) => Frac.mul w (Dist.prob (f a) p)) ≤
      Frac.sum (d.map fun (a, w) => Frac.add (Frac.mul w (Dist.prob (g1 a) p))
        (Frac.mul w (Dist.prob (g2 a) p))) := by
    apply Frac.sum_le_sum
    intro (a, w) ha
    exact Frac.le_trans (Frac.mul_le_mul_left (h a (List.mem_map_of_mem Prod.fst ha)))
      (Frac.le_of_equiv (Frac.mul_add_equiv _ _ _))
  have hd := Frac.sum_add_distrib d (fun (aw : α × Frac) => Frac.mul aw.2 (Dist.prob (g1 aw.1) p))
    (fun aw => Frac.mul aw.2 (Dist.prob (g2 aw.1) p))
  refine Frac.le_trans (Frac.le_of_equiv (Dist.prob_bind d f p)) (Frac.le_trans hsum ?_)
  refine Frac.le_trans (Frac.le_of_equiv (Frac.equiv_of_eq hd)) ?_
  exact Frac.le_of_equiv (Frac.add_congr (Frac.equiv_symm (Dist.prob_bind d g1 p))
    (Frac.equiv_symm (Dist.prob_bind d g2 p)))

theorem _root_.OP.Rel.nil {R : α → β → Prop} : Rel R ([] : Dist α) ([] : Dist β) :=
  fun _ _ _ => Frac.equiv_refl _

/-- A distribution is coupled with itself on its support. -/
theorem _root_.OP.Rel.refl (D : Dist α) : Rel (fun x y => x = y ∧ y ∈ D.map Prod.fst) D D :=
  fun _ _ hFG => Dist.prob_bind_congr fun x hx => hFG x x ⟨rfl, hx⟩

/-- From a coupling to an inequality.  (For the continuation-based `Rel`
    this needs the left outcome to be determined by the right one.)  If
    `D`, `D'` are coupled by `R` and the continuation `K` is bounded by
    `K1 + K2` on related outcomes, then so are the binds. -/
theorem _root_.OP.Rel.le_add {R : α → β → Prop} {D : Dist α} {D' : Dist β} (h : Rel R D D')
    (φ : β → α) (hφ : ∀ x y, R x y → x = φ y)
    {K : α → Dist Bool} {K1 K2 : β → Dist Bool}
    (hK : ∀ x y, R x y → Dist.prob (K x) (fun b => b) ≤
      Frac.add (Dist.prob (K1 y) (fun b => b)) (Dist.prob (K2 y) (fun b => b))) :
    Dist.prob (Dist.bind D K) (fun b => b) ≤
      Frac.add (Dist.prob (Dist.bind D' K1) (fun b => b))
        (Dist.prob (Dist.bind D' K2) (fun b => b)) := by
  let G : β → Dist Bool := fun y =>
    @ite _ (R (φ y) y) (Classical.propDecidable _) (K (φ y)) []
  have h1 := h K G (fun x y hxy => by
    have := hφ x y hxy; subst this; simp only [G, if_pos hxy]; exact Frac.equiv_refl _)
  refine Frac.le_trans (Frac.le_of_equiv h1) (prob_bind_le_add fun y _ => ?_)
  by_cases hy : R (φ y) y
  · simp only [G, if_pos hy]; exact hK _ _ hy
  · simp only [G, if_neg hy]; exact Frac.zero_le _

/-- The mixed form: a bound for the right run by the left run plus a
    second term on the right run. -/
theorem _root_.OP.Rel.le_add' {R : α → β → Prop} {D : Dist α} {D' : Dist β} (h : Rel R D D')
    (φ : β → α) (hφ : ∀ x y, R x y → x = φ y)
    {K : α → Dist Bool} {K' K2 : β → Dist Bool}
    (hK : ∀ x y, R x y → Dist.prob (K' y) (fun b => b) ≤
      Frac.add (Dist.prob (K x) (fun b => b)) (Dist.prob (K2 y) (fun b => b))) :
    Dist.prob (Dist.bind D' K') (fun b => b) ≤
      Frac.add (Dist.prob (Dist.bind D K) (fun b => b))
        (Dist.prob (Dist.bind D' K2) (fun b => b)) := by
  let G : β → Dist Bool := fun y =>
    @ite _ (R (φ y) y) (Classical.propDecidable _) (K (φ y)) (K' y)
  have h1 := h K G (fun x y hxy => by
    have := hφ x y hxy; subst this; simp only [G, if_pos hxy]; exact Frac.equiv_refl _)
  refine Frac.le_trans (prob_bind_le_add (g1 := G) (g2 := K2) fun y _ => ?_)
    (Frac.add_le_add (Frac.le_of_equiv (Frac.equiv_symm h1)) (Frac.le_refl _))
  by_cases hy : R (φ y) y
  · simp only [G, if_pos hy]; exact hK _ _ hy
  · simp only [G, if_neg hy]; exact Frac.le_add_left

theorem run_ask (h : Handler Q R σ) (q : Q) (k : R q → GP Q R α) (s : σ) :
    run h (.ask q k) s = Dist.bind (h q s) fun r => run h (k r.1) r.2 := rfl

theorem run_samp {γ : Type} (h : Handler Q R σ) (d : Dist γ) (k : γ → GP Q R α) (s : σ) :
    run h (.samp d k) s = Dist.bind d fun x => run h (k x) s := rfl

theorem run_ret (h : Handler Q R σ) (a : α) (s : σ) : run h (.ret a : GP Q R α) s = Dist.pure (a, s) :=
  rfl

/-! ## Sub-probability -/

/-- `Sub D`: every Boolean continuation with acceptance probabilities
    at most one has acceptance probability at most one after `D`. -/
def Sub (D : Dist α) : Prop :=
  ∀ F : α → Dist Bool, (∀ x, x ∈ D.map Prod.fst → Dist.prob (F x) (fun b => b) ≤ Frac.one) →
    Dist.prob (Dist.bind D F) (fun b => b) ≤ Frac.one

theorem Sub.pure (a : α) : Sub (Dist.pure a) := fun F hF => by
  rw [Dist.bind_pure_left_dist]; exact hF a (by simp [Dist.pure])

theorem Sub.bind {D : Dist α} {K : α → Dist β} (h : Sub D)
    (hK : ∀ x, x ∈ D.map Prod.fst → Sub (K x)) : Sub (Dist.bind D K) := fun F hF => by
  rw [Dist.bind_assoc]
  exact h _ fun x hx => hK x hx F fun y hy => hF y ((mem_bind_fst _ _ _).mpr ⟨x, hx, hy⟩)

theorem prob_pure_le_one (b : Bool) : Dist.prob (Dist.pure b) (fun b => b) ≤ Frac.one := by
  cases b
  · exact Frac.zero_le _
  · exact Frac.le_refl _

/-- A distribution of total weight one is a sub-probability. -/
theorem Sub.of_weight {D : Dist α} (h : Dist.totalWeight D ≈ Frac.one) : Sub D := fun F hF => by
  refine Frac.le_trans (Dist.prob_bind_le (g := fun _ => Dist.pure true) fun x hx => ?_)
    (Frac.le_of_equiv (Dist.prob_bind_const h))
  exact hF x hx

theorem Sub.nil : Sub ([] : Dist α) := fun _ _ => Frac.zero_le _

/-- The acceptance probability of any Boolean event after a
    sub-probability is at most one. -/
theorem Sub.prob_le {D : Dist α} (h : Sub D) (p : α → Bool) : Dist.prob D p ≤ Frac.one := by
  rw [← Dist.prob_bind_pure]
  exact h _ fun x _ => prob_pure_le_one _

/-- All samplings of a tree are sub-probabilities. -/
inductive SubT : GP Q R α → Prop
  | ret (a : α) : SubT (.ret a)
  | samp {γ : Type} {d : Dist γ} {k : γ → GP Q R α} (hd : Sub d) (h : ∀ x, SubT (k x)) :
      SubT (.samp d k)
  | ask {q : Q} {k : R q → GP Q R α} (h : ∀ r, SubT (k r)) : SubT (.ask q k)

theorem SubT.bind {p : GP Q R α} (h : SubT p) {f : α → GP Q R β} (hf : ∀ a, SubT (f a)) :
    SubT (p.bind f) := by
  induction h with
  | ret a => exact hf a
  | samp hd _ ih => exact .samp hd fun x => ih x
  | ask _ ih => exact .ask fun r => ih r

/-- A sub-probability tree run against a sub-probability handler is a
    sub-probability. -/
theorem SubT.run {h : Handler Q R σ} (hh : ∀ q s, Sub (h q s)) {p : GP Q R α} (hp : SubT p) :
    ∀ s, Sub (run h p s) := by
  induction hp with
  | ret a => intro s; exact Sub.pure _
  | samp hd _ ih => intro s; exact hd.bind fun x _ => ih x s
  | ask _ ih => intro s; exact (hh _ s).bind fun r _ => ih r.1 r.2

end GP
