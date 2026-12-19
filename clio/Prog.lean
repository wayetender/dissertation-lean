import CCA

/-! # Oracle programs for the multi-key LR-CCA game

A convenient front end to `CCA.CProg`:

* `Prog`: interaction trees over four operations — sample from a
  distribution, request a *fresh challenge key* (its index and public
  key), a left-right encryption query and a decryption query.  `Prog`
  is a monad (`Prog.bind`), so simulators are written as ordinary
  monadic code without query-budget bookkeeping.
* `runL`: the *lazy* semantics with challenge bit `b`: a key request
  samples `gen` on the spot; a left-right query encrypts the left or
  right plaintext according to `b`, and aborts (for both `b`) if the
  two plaintexts differ in length; a decryption of a ciphertext
  returned by a left-right query (for that key) is refused.
* `toC`: compilation to a `CCA.CProg` over a pool of `K` pregenerated
  public keys and a query budget `q`.
* `KB p K`, `QB p q`: `p` requests at most `K` keys / makes at most `q`
  queries on every path (structural, closed under `bind`).
* `Prog.adv_le`: for `KB p K` and `QB p q`, the distance between
  `runL false p` and `runL true p` is at most `K * q` times the
  IND-CCA2 advantage of the explicit adversary `cStar … (toC p …)`.
* `DProg`: deterministic programs making only decryption queries, with
  a pure evaluator `DProg.eval`.
* `Rel`: a relational lifting ("coupling up to continuation") used to
  compare a simulator with the experiment it simulates. -/

namespace OP
open CCA

variable {PKe SKe Msg Sig : Type}

/-- Oracle programs. -/
inductive Prog (PKe Msg : Type) (α : Type) : Type 1 where
  | ret : α → Prog PKe Msg α
  | samp {β : Type} : Dist β → (β → Prog PKe Msg α) → Prog PKe Msg α
  | key : (Nat → PKe → Prog PKe Msg α) → Prog PKe Msg α
  | lr : Nat → Msg → Msg → (Msg → Prog PKe Msg α) → Prog PKe Msg α
  | dec : Nat → Msg → (Option Msg → Prog PKe Msg α) → Prog PKe Msg α

namespace Prog

variable {α β : Type}

/-- Sequential composition. -/
def bind : Prog PKe Msg α → (α → Prog PKe Msg β) → Prog PKe Msg β
  | .ret a, f => f a
  | .samp d k, f => .samp d fun x => (k x).bind f
  | .key k, f => .key fun i pk => (k i pk).bind f
  | .lr j m0 m1 k, f => .lr j m0 m1 fun c => (k c).bind f
  | .dec j c k, f => .dec j c fun r => (k r).bind f

@[simp] theorem ret_bind (a : α) (f : α → Prog PKe Msg β) : (Prog.ret a).bind f = f a := rfl
@[simp] theorem samp_bind {γ : Type} (d : Dist γ) (k : γ → Prog PKe Msg α)
    (f : α → Prog PKe Msg β) : (Prog.samp d k).bind f = .samp d fun x => (k x).bind f := rfl

/-- `p` requests at most `K` fresh keys on every path. -/
inductive KB : Prog PKe Msg α → Nat → Prop
  | ret (a : α) (K : Nat) : KB (.ret a) K
  | samp {γ : Type} {d : Dist γ} {k : γ → Prog PKe Msg α} {K : Nat} (h : ∀ x, KB (k x) K) :
      KB (.samp d k) K
  | key {k : Nat → PKe → Prog PKe Msg α} {K : Nat} (h : ∀ i pk, KB (k i pk) K) :
      KB (.key k) (K + 1)
  | lr {j : Nat} {m0 m1 : Msg} {k : Msg → Prog PKe Msg α} {K : Nat} (h : ∀ c, KB (k c) K) :
      KB (.lr j m0 m1 k) K
  | dec {j : Nat} {c : Msg} {k : Option Msg → Prog PKe Msg α} {K : Nat} (h : ∀ r, KB (k r) K) :
      KB (.dec j c k) K

/-- `p` makes at most `q` oracle queries on every path. -/
inductive QB : Prog PKe Msg α → Nat → Prop
  | ret (a : α) (q : Nat) : QB (.ret a) q
  | samp {γ : Type} {d : Dist γ} {k : γ → Prog PKe Msg α} {q : Nat} (h : ∀ x, QB (k x) q) :
      QB (.samp d k) q
  | key {k : Nat → PKe → Prog PKe Msg α} {q : Nat} (h : ∀ i pk, QB (k i pk) q) :
      QB (.key k) q
  | lr {j : Nat} {m0 m1 : Msg} {k : Msg → Prog PKe Msg α} {q : Nat} (h : ∀ c, QB (k c) q) :
      QB (.lr j m0 m1 k) (q + 1)
  | dec {j : Nat} {c : Msg} {k : Option Msg → Prog PKe Msg α} {q : Nat} (h : ∀ r, QB (k r) q) :
      QB (.dec j c k) (q + 1)

theorem KB.mono {p : Prog PKe Msg α} {K : Nat} (h : KB p K) : ∀ {K'}, K ≤ K' → KB p K' := by
  induction h with
  | ret a K => intro K' _; exact .ret a K'
  | samp _ ih => intro K' hk; exact .samp fun x => ih x hk
  | key _ ih =>
      intro K' hk
      obtain ⟨m, rfl⟩ : ∃ m, K' = m + 1 := ⟨K' - 1, by omega⟩
      exact .key fun i pk => ih i pk (by omega)
  | lr _ ih => intro K' hk; exact .lr fun c => ih c hk
  | dec _ ih => intro K' hk; exact .dec fun r => ih r hk

theorem QB.mono {p : Prog PKe Msg α} {q : Nat} (h : QB p q) : ∀ {q'}, q ≤ q' → QB p q' := by
  induction h with
  | ret a q => intro q' _; exact .ret a q'
  | samp _ ih => intro q' hk; exact .samp fun x => ih x hk
  | key _ ih => intro q' hk; exact .key fun i pk => ih i pk hk
  | lr _ ih =>
      intro q' hk
      obtain ⟨m, rfl⟩ : ∃ m, q' = m + 1 := ⟨q' - 1, by omega⟩
      exact .lr fun c => ih c (by omega)
  | dec _ ih =>
      intro q' hk
      obtain ⟨m, rfl⟩ : ∃ m, q' = m + 1 := ⟨q' - 1, by omega⟩
      exact .dec fun r => ih r (by omega)

theorem KB.bind {p : Prog PKe Msg α} {K : Nat} (h : KB p K) {f : α → Prog PKe Msg β} {K' : Nat}
    (hf : ∀ a, KB (f a) K') : KB (p.bind f) (K + K') := by
  induction h with
  | ret a K => exact (hf a).mono (by omega)
  | samp _ ih => exact .samp fun x => ih x
  | key _ ih =>
      rename_i K0 _
      have e : K0 + 1 + K' = (K0 + K') + 1 := by omega
      rw [e]; exact .key fun i pk => ih i pk
  | lr _ ih => exact .lr fun c => ih c
  | dec _ ih => exact .dec fun r => ih r

theorem QB.bind {p : Prog PKe Msg α} {q : Nat} (h : QB p q) {f : α → Prog PKe Msg β} {q' : Nat}
    (hf : ∀ a, QB (f a) q') : QB (p.bind f) (q + q') := by
  induction h with
  | ret a q => exact (hf a).mono (by omega)
  | samp _ ih => exact .samp fun x => ih x
  | key _ ih => exact .key fun i pk => ih i pk
  | lr _ ih =>
      rename_i q0 _
      have e : q0 + 1 + q' = (q0 + q') + 1 := by omega
      rw [e]; exact .lr fun c => ih c
  | dec _ ih =>
      rename_i q0 _
      have e : q0 + 1 + q' = (q0 + q') + 1 := by omega
      rw [e]; exact .dec fun r => ih r

end Prog

section Sem
variable [DecidableEq Msg] (ce : Cryptosystem Msg Msg Sig PKe SKe) (n : Nat) (b : Bool)
variable {α β : Type}

/-- The state of the lazy semantics: the challenge keys generated so
    far and the `(key, ciphertext)` pairs returned by left-right queries. -/
abbrev Keys (PKe SKe : Type) := List (PKe × Option SKe)

/-- The decryption oracle of the game: refused on recorded pairs. -/
def decQ (keys : Keys PKe SKe) (L : List (Nat × Msg)) (j : Nat) (c : Msg) : Option Msg :=
  if (j, c) ∈ L then none else decO ce keys j c

/-- **Lazy semantics** with challenge bit `b`. -/
def runL : Prog PKe Msg α → Keys PKe SKe → List (Nat × Msg) →
    Dist (α × Keys PKe SKe × List (Nat × Msg))
  | .ret a, keys, L => Dist.pure (a, keys, L)
  | .samp d k, keys, L => Dist.bind d fun x => runL (k x) keys L
  | .key k, keys, L => Dist.bind (ce.gen n) fun kp =>
      runL (k keys.length kp.1) (keys ++ [(kp.1, some kp.2)]) L
  | .lr j m0 m1 k, keys, L =>
      if ce.len m0 = ce.len m1 then
        Dist.bind (encO ce keys j (if b then m1 else m0)) fun c => runL (k c) keys ((j, c) :: L)
      else []
  | .dec j c k, keys, L => runL (k (decQ ce keys L j c)) keys L

theorem runL_bind (p : Prog PKe Msg α) (f : α → Prog PKe Msg β) :
    ∀ (keys : Keys PKe SKe) (L : List (Nat × Msg)),
      runL ce n b (p.bind f) keys L =
        Dist.bind (runL ce n b p keys L) fun r => runL ce n b (f r.1) r.2.1 r.2.2 := by
  induction p with
  | ret a => intro keys L; simp only [Prog.bind, runL, Dist.bind_pure_left_dist]
  | samp d k ih =>
      intro keys L; simp only [Prog.bind, runL, Dist.bind_assoc]
      congr 1; funext x; exact ih x keys L
  | key k ih =>
      intro keys L; simp only [Prog.bind, runL, Dist.bind_assoc]
      congr 1; funext x; exact ih _ _ _ L
  | lr j m0 m1 k ih =>
      intro keys L; simp only [Prog.bind, runL]
      split
      · rw [Dist.bind_assoc]; congr 1; funext x; exact ih x keys _
      · rfl
  | dec j c k ih => intro keys L; simp only [Prog.bind, runL]; exact ih _ keys L

/-- The `CProg` that returns `a`. -/
def cret (a : α) : (q : Nat) → CProg Msg Msg α q
  | 0 => a
  | _ + 1 => Sum.inl a

/-- Compile to a `CProg` over the public-key pool `pks`, of which the
    first `idx` have been handed out, with query budget `q`.  Running
    out of keys or budget, or a left-right query to a key not yet
    handed out, aborts (empty distribution). -/
def toC : Prog PKe Msg α → List PKe → Nat → (q : Nat) → Dist (CProg Msg Msg α q)
  | .ret a, _, _, q => Dist.pure (cret a q)
  | .samp d k, pks, idx, q => Dist.bind d fun x => toC (k x) pks idx q
  | .key k, pks, idx, q =>
      match pks[idx]? with
      | some pk => toC (k idx pk) pks (idx + 1) q
      | none => []
  | .lr j m0 m1 k, pks, idx, q =>
      if j < idx then
        match q with
        | 0 => []
        | q + 1 => Dist.pure (Sum.inr (Sum.inl (j, m0, m1, fun c => toC (k c) pks idx q)))
      else []
  | .dec j c k, pks, idx, q =>
      if j < idx then
        match q with
        | 0 => []
        | q + 1 => Dist.pure (Sum.inr (Sum.inr (j, c, fun r => toC (k r) pks idx q)))
      else toC (k none) pks idx q

/-- **Pool semantics**: like `runL`, but key requests are served from
    the pregenerated list `keys`, of which `idx` are in use. -/
def runP (keys : Keys PKe SKe) : Prog PKe Msg α → Nat → List (Nat × Msg) → Dist α
  | .ret a, _, _ => Dist.pure a
  | .samp d k, idx, L => Dist.bind d fun x => runP keys (k x) idx L
  | .key k, idx, L =>
      match keys[idx]? with
      | some kp => runP keys (k idx kp.1) (idx + 1) L
      | none => []
  | .lr j m0 m1 k, idx, L =>
      if j < idx ∧ ce.len m0 = ce.len m1 then
        Dist.bind (encO ce keys j (if b then m1 else m0)) fun c => runP keys (k c) idx ((j, c) :: L)
      else []
  | .dec j c k, idx, L =>
      if j < idx then runP keys (k (decQ ce keys L j c)) idx L else runP keys (k none) idx L

theorem crun_ret (len : Msg → Nat) (E : Nat → Msg → Dist Msg) (D : Nat → Msg → Option Msg) (T : Nat) (a : α) :
    ∀ (q i : Nat) (L : List (Nat × Msg)), crun len E D T q i L (cret a q) = Dist.pure a
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

/-- Compiling and running in the all-left hybrid `(0, 0)` (for
    `b = false`) or the all-right hybrid `(K, 0)` (for `b = true`) is
    the pool semantics. -/
theorem toC_run (keys : Keys PKe SKe) (T : Nat)
    (hT : ∀ j, j < keys.length → ((j < T ∨ (j = T ∧ 0 < 0)) ↔ b = true)) :
    ∀ (p : Prog PKe Msg α) (idx q : Nat) (L : List (Nat × Msg)), idx ≤ keys.length →
      Prog.QB p q →
      Dist.bind (toC p (keys.map Prod.fst) idx q) (crun ce.len (encO ce keys) (decO ce keys) T q 0 L) =
        runP ce b keys p idx L := by
  intro p
  induction p with
  | ret a =>
      intro idx q L _ _
      simp only [toC, runP, Dist.bind_pure_left_dist, crun_ret]
  | samp d k ih =>
      intro idx q L hi hq
      cases hq with
      | samp h =>
        simp only [toC, runP, Dist.bind_assoc]
        congr 1; funext x; exact ih x idx q L hi (h x)
  | key k ih =>
      intro idx q L hi hq
      cases hq with
      | key h =>
        simp only [toC, runP, List.getElem?_map]
        cases hk : keys[idx]? with
        | none => rfl
        | some kp =>
            have hlt : idx < keys.length := by
              rcases Nat.lt_or_ge idx keys.length with h' | h'
              · exact h'
              · rw [List.getElem?_eq_none h'] at hk; cases hk
            exact ih idx kp.1 (idx + 1) q L hlt (h _ _)
  | lr j m0 m1 k ih =>
      intro idx q L hi hq
      cases hq with
      | lr h =>
        rename_i q0
        simp only [toC, runP]
        by_cases hj : j < idx
        · rw [if_pos hj, Dist.bind_pure_left_dist]
          by_cases hl : ce.len m0 = ce.len m1
          case neg => rw [crun_lr_ne _ _ _ _ _ _ _ _ _ _ _ hl, if_neg (fun h => hl h.2)]
          rw [if_pos ⟨hj, hl⟩, crun_lr _ _ _ _ _ _ _ _ _ _ _ hl]
          have e1 : (if j < T ∨ (j = T ∧ 0 < 0) then m1 else m0) = (if b then m1 else m0) := by
            have := hT j (by omega)
            cases b
            · rw [if_neg (fun h => by simpa using this.mp h)]; rfl
            · rw [if_pos (this.mpr rfl)]; rfl
          have e2 : (if j = T then 0 - 1 else 0) = 0 := by split <;> rfl
          rw [e1, e2]
          congr 1; funext c; exact ih c idx q0 _ hi (h c)
        · rw [if_neg hj, if_neg (fun h => hj h.1)]; rfl
  | dec j c k ih =>
      intro idx q L hi hq
      cases hq with
      | dec h =>
        rename_i q0
        simp only [toC, runP]
        by_cases hj : j < idx
        · rw [if_pos hj, if_pos hj, Dist.bind_pure_left_dist, crun_dec]
          exact ih _ idx q0 L hi (h _)
        · rw [if_neg hj, if_neg hj]
          exact ih none idx (q0 + 1) L hi ((h none).mono (Nat.le_succ _))

theorem weight_genKeys (hG : Dist.totalWeight (ce.gen n) ≈ Frac.one) :
    ∀ K, Dist.totalWeight (genKeys ce n K) ≈ Frac.one
  | 0 => Frac.equiv_refl _
  | K + 1 => Dist.totalWeight_bind_eq_one hG fun _ _ =>
      Dist.totalWeight_bind_eq_one (weight_genKeys hG K) fun _ _ => Frac.equiv_refl _

theorem encO_append_lt (post : Keys PKe SKe) : ∀ (pre : Keys PKe SKe) (j : Nat) (m : Msg),
    j < pre.length → encO ce (pre ++ post) j m = encO ce pre j m
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: pre, j + 1, m, h => encO_append_lt post pre j m (Nat.lt_of_succ_lt_succ h)

theorem decO_append_lt (post : Keys PKe SKe) : ∀ (pre : Keys PKe SKe) (j : Nat) (c : Msg),
    j < pre.length → decO ce (pre ++ post) j c = decO ce pre j c
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: pre, j + 1, c, h => decO_append_lt post pre j c (Nat.lt_of_succ_lt_succ h)

theorem encO_ge : ∀ (pre : Keys PKe SKe) (j : Nat) (m : Msg), pre.length ≤ j → encO ce pre j m = []
  | [], _, _, _ => rfl
  | _ :: _, 0, _, h => absurd h (by simp)
  | _ :: pre, j + 1, m, h => encO_ge pre j m (Nat.le_of_succ_le_succ h)

theorem decO_ge : ∀ (pre : Keys PKe SKe) (j : Nat) (c : Msg), pre.length ≤ j → decO ce pre j c = none
  | [], _, _, _ => rfl
  | _ :: _, 0, _, h => absurd h (by simp)
  | _ :: pre, j + 1, c, h => decO_ge pre j c (Nat.le_of_succ_le_succ h)

theorem prob_nil_bind {γ : Type} (F : γ → Dist Bool) :
    Dist.bind ([] : Dist γ) F = [] := rfl

/-- **Eager versus lazy key generation.**  Pregenerating `m` further
    keys (at least as many as `p` requests) and serving requests from
    the pool gives the same outcome probabilities as generating each
    key when it is requested. -/
theorem runP_runL (hG : Dist.totalWeight (ce.gen n) ≈ Frac.one) (F : α → Dist Bool) :
    ∀ (p : Prog PKe Msg α) (m : Nat), Prog.KB p m → ∀ (pre : Keys PKe SKe) (L : List (Nat × Msg)),
      Dist.prob (Dist.bind (genKeys ce n m) fun post =>
          Dist.bind (runP ce b (pre ++ post) p pre.length L) F) (fun x => x) ≈
        Dist.prob (Dist.bind (runL ce n b p pre L) fun r => F r.1) (fun x => x) := by
  intro p
  induction p with
  | ret a =>
      intro m _ pre L
      simp only [runP, runL, Dist.bind_pure_left_dist]
      exact Dist.prob_bind_const (weight_genKeys ce n hG m)
  | samp d k ih =>
      intro m hk pre L
      cases hk with
      | samp h =>
        simp only [runP, runL, Dist.bind_assoc]
        refine Frac.equiv_trans (prob_bind_comm2216 _ _ _) ?_
        exact Dist.prob_bind_congr fun x _ => ih x m (h x) pre L
  | key k ih =>
      intro m hk pre L
      cases hk with
      | key h =>
        rename_i m0
        show Dist.prob (Dist.bind (Dist.bind (ce.gen n) fun kp =>
            Dist.bind (genKeys ce n m0) fun l => Dist.pure ((kp.1, some kp.2) :: l)) _) _ ≈ _
        simp only [runL, Dist.bind_assoc, Dist.bind_pure_left_dist]
        refine Dist.prob_bind_congr fun kp _ => ?_
        have e : ∀ post : Keys PKe SKe,
            runP ce b (pre ++ (kp.1, some kp.2) :: post) (Prog.key k) pre.length L =
              runP ce b ((pre ++ [(kp.1, some kp.2)]) ++ post) (k pre.length kp.1)
                (pre ++ [(kp.1, some kp.2)]).length L := by
          intro post
          simp only [runP, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, List.append_assoc, List.singleton_append,
            List.length_append, List.length_singleton]
        simp only [e]
        exact ih _ _ m0 (h _ _) _ L
  | lr j m0 m1 k ih =>
      intro m hk pre L
      cases hk with
      | lr h =>
        simp only [runP, runL]
        by_cases hl : ce.len m0 = ce.len m1
        case neg =>
          simp only [if_neg hl, if_neg (fun h : j < pre.length ∧ _ => hl h.2), prob_nil_bind]
          exact Dist.prob_bind_const (weight_genKeys ce n hG m)
        by_cases hj : j < pre.length
        · simp only [if_pos hl, if_pos (And.intro hj hl), encO_append_lt ce _ pre j _ hj,
            Dist.bind_assoc]
          refine Frac.equiv_trans (prob_bind_comm2216 _ _ _) ?_
          exact Dist.prob_bind_congr fun c _ => ih c m (h c) pre _
        · simp only [if_pos hl, if_neg (fun h : j < pre.length ∧ _ => hj h.1),
            encO_ge ce pre j _ (by omega), prob_nil_bind]
          exact Dist.prob_bind_const (weight_genKeys ce n hG m)
  | dec j c k ih =>
      intro m hk pre L
      cases hk with
      | dec h =>
        simp only [runP, runL]
        by_cases hj : j < pre.length
        · have e : ∀ post : Keys PKe SKe, decQ ce (pre ++ post) L j c = decQ ce pre L j c := by
            intro post; simp only [decQ, decO_append_lt ce _ pre j c hj]
          simp only [if_pos hj, e]
          exact ih _ m (h _) pre L
        · have e : decQ ce pre L j c = none := by
            simp only [decQ, decO_ge ce pre j c (by omega)]; split <;> rfl
          simp only [if_neg hj, e]
          exact ih _ m (h _) pre L

/-- The compiled program's experiment in hybrid `(0,0)` / `(K,0)` has
    the outcome probabilities of the lazy semantics with `b = false` /
    `b = true`. -/
theorem prob_cexp_toC (hG : Dist.totalWeight (ce.gen n) ≈ Frac.one) (p : Prog PKe Msg Bool)
    (K q : Nat) (hK : Prog.KB p K) (hq : Prog.QB p q) :
    Dist.prob (cexp ce K (fun pks => toC p pks 0 q) n (if b then K else 0) 0) (fun x => x) ≈
      Dist.prob (Dist.bind (runL ce n b p [] []) fun r => Dist.pure r.1) (fun x => x) := by
  have h := runP_runL ce n b hG Dist.pure p K hK [] []
  refine Frac.equiv_trans ?_ h
  unfold cexp
  refine prob_genKeys_congr ce n _ K _ _ fun keys hl => ?_
  have hT : ∀ j, j < keys.length → ((j < (if b then K else 0) ∨ (j = (if b then K else 0) ∧ 0 < 0)) ↔
      b = true) := by
    intro j hj
    cases b <;> simp <;> omega
  rw [toC_run ce b keys _ hT p 0 q [] (Nat.zero_le _) hq, Dist.bind_pure_right]
  exact Frac.equiv_refl _

/-- **LR-CCA bound for oracle programs.**  If `p` requests at most `K`
    keys and makes at most `q` queries, the distance between its lazy
    semantics with `b = false` and with `b = true` is at most `K * q`
    times the IND-CCA2 advantage of the explicit adversary
    `cStar ce K (toC p · 0 q)`. -/
theorem Prog.adv_le [Inhabited Msg] (hG : Dist.totalWeight (ce.gen n) ≈ Frac.one)
    (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one) (p : Prog PKe Msg Bool)
    (K q : Nat) (hK : Prog.KB p K) (hq : Prog.QB p q) (hK0 : 0 < K) (hq0 : 0 < q) :
    Frac.absDiff
        (Dist.prob (Dist.bind (runL ce n false p [] []) fun r => Dist.pure r.1) (fun x => x))
        (Dist.prob (Dist.bind (runL ce n true p [] []) fun r => Dist.pure r.1) (fun x => x)) ≤
      Frac.mul ⟨K * q, 1, Nat.one_pos⟩
        (ccaAdvantage ce (cStar ce K (fun pks => toC p pks 0 q) hK0 hq0 n) n) := by
  have h0 := prob_cexp_toC ce n false hG p K q hK hq
  have h1 := prob_cexp_toC ce n true hG p K q hK hq
  refine Frac.le_trans (Frac.le_of_equiv (Frac.absDiff_congr (Frac.equiv_symm h0)
    (Frac.equiv_symm h1))) ?_
  exact cadv_le_mul_cStar ce hE K _ hK0 hq0 n

end Sem

/-! ## Deterministic programs (decryption queries only) -/

/-- A deterministic program making only decryption queries. -/
inductive DProg (Msg : Type) (α : Type) : Type where
  | ret : α → DProg Msg α
  | dec : Nat → Msg → (Option Msg → DProg Msg α) → DProg Msg α

namespace DProg
variable {α β : Type}

def bind : DProg Msg α → (α → DProg Msg β) → DProg Msg β
  | .ret a, f => f a
  | .dec j c k, f => .dec j c fun r => (k r).bind f

/-- Evaluate against a decryption oracle. -/
def eval (dq : Nat → Msg → Option Msg) : DProg Msg α → α
  | .ret a => a
  | .dec j c k => eval dq (k (dq j c))

/-- Embed into `Prog`. -/
def lift : DProg Msg α → Prog PKe Msg α
  | .ret a => .ret a
  | .dec j c k => .dec j c fun r => (k r).lift

@[simp] theorem eval_ret (dq : Nat → Msg → Option Msg) (a : α) :
    eval dq (DProg.ret a : DProg Msg α) = a := rfl

@[simp] theorem eval_bind (dq : Nat → Msg → Option Msg) (p : DProg Msg α) (f : α → DProg Msg β) :
    eval dq (p.bind f) = eval dq (f (eval dq p)) := by
  induction p with
  | ret a => rfl
  | dec j c k ih => exact ih _

/-- At most `q` queries on every path. -/
inductive DB : DProg Msg α → Nat → Prop
  | ret (a : α) (q : Nat) : DB (.ret a) q
  | dec {j : Nat} {c : Msg} {k : Option Msg → DProg Msg α} {q : Nat} (h : ∀ r, DB (k r) q) :
      DB (.dec j c k) (q + 1)

theorem DB.mono {p : DProg Msg α} {q : Nat} (h : DB p q) : ∀ {q'}, q ≤ q' → DB p q' := by
  induction h with
  | ret a q => intro q' _; exact .ret a q'
  | dec _ ih =>
      intro q' hk
      obtain ⟨m, rfl⟩ : ∃ m, q' = m + 1 := ⟨q' - 1, by omega⟩
      exact .dec fun r => ih r (by omega)

theorem DB.bind {p : DProg Msg α} {q : Nat} (h : DB p q) {f : α → DProg Msg β} {q' : Nat}
    (hf : ∀ a, DB (f a) q') : DB (p.bind f) (q + q') := by
  induction h with
  | ret a q => exact (hf a).mono (by omega)
  | dec _ ih =>
      rename_i q0 _
      have e : q0 + 1 + q' = (q0 + q') + 1 := by omega
      rw [e]; exact .dec fun r => ih r

theorem DB.lift_QB {p : DProg Msg α} {q : Nat} (h : DB p q) :
    Prog.QB (p.lift : Prog PKe Msg α) q := by
  induction h with
  | ret a q => exact .ret a q
  | dec _ ih => exact .dec fun r => ih r

theorem lift_KB (p : DProg Msg α) : Prog.KB (p.lift : Prog PKe Msg α) 0 := by
  induction p with
  | ret a => exact .ret a 0
  | dec j c k ih => exact .dec fun r => ih r

theorem runL_lift [DecidableEq Msg] (ce : Cryptosystem Msg Msg Sig PKe SKe) (n : Nat) (b : Bool)
    (p : DProg Msg α) (keys : Keys PKe SKe) (L : List (Nat × Msg)) :
    runL ce n b (p.lift : Prog PKe Msg α) keys L = Dist.pure (eval (decQ ce keys L) p, keys, L) := by
  induction p with
  | ret a => rfl
  | dec j c k ih => exact ih _

end DProg

/-! ## Relational lifting -/

/-- `Rel R D D'`: the distributions `D` and `D'` are coupled by `R` up
    to continuation — any two Boolean continuations that agree (in
    acceptance probability) on `R`-related outcomes agree after `D`
    and `D'`. -/
def Rel {α β : Type} (R : α → β → Prop) (D : Dist α) (D' : Dist β) : Prop :=
  ∀ (F : α → Dist Bool) (G : β → Dist Bool),
    (∀ x y, R x y → Dist.prob (F x) (fun b => b) ≈ Dist.prob (G y) (fun b => b)) →
    Dist.prob (Dist.bind D F) (fun b => b) ≈ Dist.prob (Dist.bind D' G) (fun b => b)

namespace Rel
variable {α β α' β' γ : Type}

theorem pure {R : α → β → Prop} {x : α} {y : β} (h : R x y) :
    Rel R (Dist.pure x) (Dist.pure y) := fun F G hFG => by
  rw [Dist.bind_pure_left_dist, Dist.bind_pure_left_dist]; exact hFG x y h

theorem bind {R : α → β → Prop} {R' : α' → β' → Prop} {D : Dist α} {D' : Dist β}
    {K : α → Dist α'} {K' : β → Dist β'} (h : Rel R D D')
    (hK : ∀ x y, R x y → Rel R' (K x) (K' y)) : Rel R' (Dist.bind D K) (Dist.bind D' K') :=
  fun F G hFG => by
    rw [Dist.bind_assoc, Dist.bind_assoc]
    exact h _ _ fun x y hxy => hK x y hxy F G hFG

/-- Both sides sample from the same distribution. -/
theorem same {R : α → β → Prop} (d : Dist γ) {K : γ → Dist α} {K' : γ → Dist β}
    (h : ∀ x, x ∈ d.map Prod.fst → Rel R (K x) (K' x)) : Rel R (Dist.bind d K) (Dist.bind d K') :=
  fun F G hFG => by
    rw [Dist.bind_assoc, Dist.bind_assoc]
    exact Dist.prob_bind_congr fun x hx => h x hx F G hFG

/-- The left side makes an extra sample (of total weight one). -/
theorem dropL {R : α → β → Prop} {d : Dist γ} (hd : Dist.totalWeight d ≈ Frac.one)
    {K : γ → Dist α} {D' : Dist β} (h : ∀ x, x ∈ d.map Prod.fst → Rel R (K x) D') :
    Rel R (Dist.bind d K) D' := fun F G hFG => by
  rw [Dist.bind_assoc]
  exact Frac.equiv_trans (Dist.prob_bind_congr fun x hx => h x hx F G hFG)
    (Dist.prob_bind_const hd)

theorem mono {R R' : α → β → Prop} {D : Dist α} {D' : Dist β} (h : Rel R D D')
    (hR : ∀ x y, R x y → R' x y) : Rel R' D D' := fun F G hFG =>
  h F G fun x y hxy => hFG x y (hR x y hxy)

/-- The left side is the image of the right side. -/
theorem map {R : α → β → Prop} {D' : Dist β} {f : β → α}
    (h : ∀ y, y ∈ D'.map Prod.fst → R (f y) y) :
    Rel R (Dist.bind D' fun y => Dist.pure (f y)) D' := fun F G hFG => by
  rw [Dist.bind_assoc]
  exact Dist.prob_bind_congr fun y hy => by
    rw [Dist.bind_pure_left_dist]; exact hFG _ _ (h y hy)

/-- Conclusion: related Boolean outcomes that are equal. -/
theorem prob_eq {D D' : Dist Bool} (h : Rel (fun x y => x = y) D D') :
    Dist.prob D (fun b => b) ≈ Dist.prob D' (fun b => b) := by
  have := h Dist.pure Dist.pure fun x y hxy => by rw [hxy]; exact Frac.equiv_refl _
  rwa [Dist.bind_pure_right, Dist.bind_pure_right] at this

end Rel

/-- A distribution is coupled with itself by equality. -/
theorem Rel_refl {α : Type} (D : Dist α) : Rel (fun x y => x = y) D D := fun F G hFG =>
  Dist.prob_bind_congr fun x _ => hFG x x rfl

/-- The only outcome of a point distribution. -/
theorem mem_pure {α : Type} {x a : α} (h : x ∈ (Dist.pure a).map Prod.fst) : x = a := by
  simpa [Dist.pure] using h

end OP
