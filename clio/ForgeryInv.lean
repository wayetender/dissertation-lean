import ForgeryWrap
import Good

/-! # Theorem 5.4: what the ideal run signs and wraps

Tree-level facts about the leveraged-forgery run against the ideal key
module with `K` fake wrappings, for a fixed handle `is < K`, stated as
*support triples* (`GP.Tri`: every outcome of a run satisfies a
postcondition) for a monitored key module `hM`:

* `hM`: the ideal key module, recording the messages signed with the
  key behind handle `is` and a flag `bad`, set when the key behind
  `is`, of a protected category with member `p`, is wrapped for real;
* `lfTree_tri`: on every outcome of the two phases, `bad` is not set
  (the key is wrapped once, for `p`, when it is created, and one of
  the `K` fake wrappings is left then), and every recorded message is
  the encoding of a payload of the ghost log, under a clause of the
  key's category; the ghost log of phase 2 only has clauses with a
  member in `P0` (`GoodI`), for phase-2 terms without `comp` nodes. -/

namespace GP

variable {Q : Type} {R : Q → Type} {α β σ : Type}

/-- A support triple: every outcome of running `t` against `h` from
    the state `s` satisfies `Post`. -/
def Tri (h : Handler Q R σ) (t : GP Q R α) (s : σ) (Post : α → σ → Prop) : Prop :=
  ∀ y, y ∈ (run h t s).map Prod.fst → Post y.1 y.2

theorem Tri.ret {h : Handler Q R σ} {a : α} {s : σ} {Post : α → σ → Prop} (hp : Post a s) :
    Tri h (.ret a) s Post := fun y hy => by
  have : y = (a, s) := by simpa [run, Dist.pure] using hy
  subst this; exact hp

theorem Tri.samp {γ : Type} {h : Handler Q R σ} {d : Dist γ} {k : γ → GP Q R α} {s : σ}
    {Post : α → σ → Prop} (hk : ∀ x, x ∈ d.map Prod.fst → Tri h (k x) s Post) :
    Tri h (.samp d k) s Post := fun y hy => by
  obtain ⟨x, hx, hy⟩ := (mem_bind_fst _ _ _).mp hy
  exact hk x hx y hy

theorem Tri.ask {h : Handler Q R σ} {q : Q} {k : R q → GP Q R α} {s : σ} {Post : α → σ → Prop}
    (hk : ∀ r, r ∈ (h q s).map Prod.fst → Tri h (k r.1) r.2 Post) :
    Tri h (.ask q k) s Post := fun y hy => by
  obtain ⟨r, hr, hy⟩ := (mem_bind_fst _ _ _).mp hy
  exact hk r hr y hy

theorem Tri.bind {h : Handler Q R σ} {p : GP Q R α} {f : α → GP Q R β} {s : σ}
    {P1 : α → σ → Prop} {Post : β → σ → Prop} (hp : Tri h p s P1)
    (hf : ∀ a s', P1 a s' → Tri h (f a) s' Post) : Tri h (p.bind f) s Post := fun y hy => by
  rw [run_bind] at hy
  obtain ⟨r, hr, hy⟩ := (mem_bind_fst _ _ _).mp hy
  exact hf r.1 r.2 (hp r hr) y hy

theorem Tri.mono {h : Handler Q R σ} {t : GP Q R α} {s : σ} {P1 Post : α → σ → Prop}
    (hp : Tri h t s P1) (hi : ∀ a s', P1 a s' → Post a s') : Tri h t s Post :=
  fun y hy => hi _ _ (hp y hy)

end GP

namespace Forgery
open Store OP GP

variable {Msg Sig PK SK : Type}

/-! ## The integrity invariant of phase 2 -/

/-- The integrity invariant of phase 2. -/
def GoodI (v : Principal → Bool) (c : LIOCfg) : Prop :=
  evalCNF v c.lcur.I = true ∧ ∀ x ∈ compTriples c.term, evalCNF v x.1.I = true

theorem triples_plug_sub (P : Label × Label × Label → Prop) (E : ECtx) (t : Term)
    (h : ∀ x ∈ compTriples (plug E t), P x) : ∀ x ∈ compTriples t, P x := by
  induction E <;> simp_all [plug, compTriples, List.mem_append, or_imp, forall_and]

theorem triples_plug_repl (P : Label × Label × Label → Prop) (E : ECtx) (t t' : Term)
    (h : ∀ x ∈ compTriples (plug E t), P x) (h' : ∀ x ∈ compTriples t', P x) :
    ∀ x ∈ compTriples (plug E t'), P x := by
  induction E <;> simp_all [plug, compTriples, List.mem_append, or_imp, forall_and]

theorem pureStep_good {v : Principal → Bool} {ell : Label} {c c' : LIOCfg} {r : Term} {α : Event}
    (hl : evalCNF v c.lcur.I = true) (hr : ∀ x ∈ compTriples r, evalCNF v x.1.I = true)
    (h : pureStep ell c r = some (c', α)) :
    evalCNF v c'.lcur.I = true ∧ ∀ x ∈ compTriples c'.term, evalCNF v x.1.I = true := by
  unfold pureStep at h
  split at h <;> (try split at h) <;> cases h <;>
    simp_all [compTriples, List.mem_append, or_imp, forall_and]

  · intro x hx
    rcases compTriples_subst_mem _ _ _ x hx with h | h
    · exact hr.1 x h
    · exact hr.2 x h
  · intro x hx
    rcases compTriples_subst_mem _ _ _ x hx with h | h
    · exact hr x h
    · exact hr x (by simpa [compTriples] using h)
  · exact imp_or_left _ _ v hl

/-- `Start(P0)` satisfies the invariant for the valuation "is a
    principal of `P0`", for a term without `comp` nodes. -/
theorem start_good (P0 : Keystore PK SK) (lclr : Label) {t : Term} (ht : compTriples t = []) :
    GoodI (fun q => decide (q ∈ domPrins P0)) ⟨startLabel P0, lclr, t⟩ := by
  refine ⟨?_, by simp [ht]⟩
  exact (Sim.evalCNF_max P0 _).mpr fun q hq => by simpa using Sim.privPrins_sub_dom P0 hq

/-- Every clause of the ghost log is true under `v`. -/
def Unp (v : Principal → Bool) (L : GLog) : Prop := ∀ e ∈ L, evalClause v e.1 = true

/-- `GoodI` (the integrity of the current label and of the labels saved
    in `comp` nodes holds under `v`) is preserved by the next action; a
    firing store has a label whose integrity holds under `v`. -/
theorem nextAction_good {v : Principal → Bool} (ell : Label) {c : LIOCfg} (h : GoodI v c) :
    match nextAction ell c with
    | .cfg c' => GoodI v c'
    | .store E _ _ l =>
        GoodI v ⟨c.lcur, c.lclr, plug E (.ret (.val .unit))⟩ ∧ evalCNF v l.I = true
    | .fetch E _ _ ld => ∀ w, GoodI v ⟨c.lcur, c.lclr, plug E (.ret (.val (.labeled w ld)))⟩ := by
  unfold nextAction
  cases hf : findRedex c.term with
  | none => exact h
  | some pr =>
      obtain ⟨E, r⟩ := pr
      have hp := findRedex_plug hf
      have hall : ∀ x ∈ compTriples (plug E r), evalCNF v x.1.I = true := by rw [hp]; exact h.2
      have hr := triples_plug_sub _ E r hall
      simp only
      split
      · rename_i heq
        split at heq
        · split at heq <;> cases heq
          exact h
        · split at heq <;> cases heq
          exact h
        · split at heq
          · rename_i c'' hq
            cases heq
            have hc' := pureStep_good h.1 hr hq
            exact ⟨hc'.1, triples_plug_repl _ E r _ hall hc'.2⟩
          · cases heq; exact h
      · rename_i heq
        split at heq
        · split at heq
          · rename_i hg
            cases heq
            simp only [Bool.and_eq_true] at hg
            exact ⟨⟨h.1, triples_plug_repl _ E _ _ hall (by simp [compTriples])⟩,
              ((labelLeDec_iff _ _).mp hg.2).2.1 v h.1⟩
          · cases heq
        · split at heq <;> cases heq
        · split at heq <;> cases heq
      · rename_i heq
        split at heq
        · split at heq <;> cases heq
        · split at heq
          · cases heq
            exact fun w => ⟨h.1, triples_plug_repl _ E _ _ hall (by simp [compTriples])⟩
          · cases heq
        · split at heq <;> cases heq

theorem stepLogA_unp {v : Principal → Bool} (ell : Label) (rc : Cfg Msg Sig PK)
    (h : GoodI v rc.cfg) : Unp v (stepLogA ell rc) := by
  have hg := nextAction_good ell h
  intro e he
  unfold stepLogA at he
  split at he
  · rename_i heq
    rw [heq] at hg
    obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp he
    have := hg.2
    simp only [evalCNF, List.all_eq_true] at this
    exact this cl hcl
  · cases he

/-- A step taken above `ℓ` signs nothing. -/
theorem stepLogA_high (ell : Label) (rc : Cfg Msg Sig PK)
    (h : labelLeDec rc.cfg.lcur ell = false) : stepLogA ell rc = [] := by
  unfold stepLogA
  split
  · rename_i heq
    unfold nextAction at heq
    split at heq
    · cases heq
    · split at heq
      · split at heq
        · rename_i hg; simp [h] at hg
        · cases heq
      · split at heq <;> cases heq
      · split at heq <;> cases heq
  · rfl

/-! ## The monitored ideal key module -/

section Mon
variable [DecidableEq Msg] (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK)
  (codec : Codec Msg Sig) (n : Nat) (P0 P' : Keystore PK SK) (m0 : Msg) (p : Principal)
  (is K : Nat)

/-- The categories under whose keys a forgery wins: protected, with
    member `p`. -/
def good (P0 : Keystore PK SK) (p : Principal) (cl : Clause) : Bool :=
  protectedCat (domPrins P0) cl && cl.contains p

/-- State of the monitored key module: the ideal state, the messages
    signed with the key behind `is`, and the flag `bad`. -/
abbrev MS (Msg PK SK : Type) := IState Msg PK SK × List Msg × Bool

/-- The message a query has signed with the key behind `is`. -/
def recC (is : Nat) : KQ Msg Sig PK → List Msg
  | .csign i m => if i = is then [m] else []
  | _ => []

/-- A bad query: a real wrapping of the key behind `is`, of a good
    category. -/
def isBad (P0 P' : Keystore PK SK) (p : Principal) (is : Nat) :
    KQ Msg Sig PK → IState Msg PK SK → Bool
  | .wrap i q, s => decide (i = is) &&
      (match s.1[i]?, (P0 ++ P').lookup q with
        | some e, some _ => good P0 p e.1 &&
            !(protectedCat (domPrins P0) e.1 && !(domPrins P0).contains q && decide (0 < s.2.2))
        | _, _ => false)
  | _, _ => false

/-- **The monitored ideal key module.** -/
def hM : Handler (KQ Msg Sig PK) (KR Msg Sig PK) (MS Msg PK SK) := fun q ms =>
  Dist.bind (hIdeal cs kc n P0 P' m0 q ms.1) fun r =>
    Dist.pure (r.1, (r.2, ms.2.1 ++ recC is q, ms.2.2 || isBad P0 P' p is q ms.1))

variable {cs kc n P0 P' m0 p is}

theorem hM_mem {q : KQ Msg Sig PK} {ms : MS Msg PK SK}
    {y : KR Msg Sig PK q × MS Msg PK SK} (hy : y ∈ (hM cs kc n P0 P' m0 p is q ms).map Prod.fst) :
    ∃ r, r ∈ (hIdeal cs kc n P0 P' m0 q ms.1).map Prod.fst ∧
      y = (r.1, (r.2, ms.2.1 ++ recC is q, ms.2.2 || isBad P0 P' p is q ms.1)) := by
  obtain ⟨r, hr, hy⟩ := (mem_bind_fst _ _ _).mp hy
  exact ⟨r, hr, mem_pure hy⟩

theorem hIdeal_cgen_mem {cl : Clause} {s : IState Msg PK SK} {r : (PK × Nat) × IState Msg PK SK}
    (hr : r ∈ (hIdeal cs kc n P0 P' m0 (.cgen cl) s).map Prod.fst) :
    ∃ k : PK × SK, r = ((k.1, s.1.length), (s.1 ++ [(cl, k)], s.2)) := by
  simp only [hIdeal] at hr
  obtain ⟨k, -, hr⟩ := (mem_bind_fst _ _ _).mp hr
  exact ⟨k, mem_pure hr⟩

theorem hIdeal_wrap_mem {i : Nat} {q : Principal} {s : IState Msg PK SK}
    {r : Option Msg × IState Msg PK SK}
    (hr : r ∈ (hIdeal cs kc n P0 P' m0 (.wrap i q) s).map Prod.fst) :
    r.2 = s ∨ (r.2 = (s.1, s.2.1, s.2.2 - 1) ∧ ∃ e, s.1[i]? = some e ∧
      (protectedCat (domPrins P0) e.1 && !(domPrins P0).contains q && decide (0 < s.2.2)) = true) := by
  simp only [hIdeal] at hr
  split at hr
  · rename_i e pe he _
    split at hr
    · rename_i hc
      obtain ⟨c, -, hr⟩ := (mem_bind_fst _ _ _).mp hr
      rw [mem_pure hr]; exact Or.inr ⟨rfl, e, he, hc⟩
    · obtain ⟨c, -, hr⟩ := (mem_bind_fst _ _ _).mp hr
      rw [mem_pure hr]; exact Or.inl rfl
  · rw [mem_pure hr]; exact Or.inl rfl

theorem hIdeal_psign_mem {q : Principal} {m : Msg} {s : IState Msg PK SK}
    {r : Option Sig × IState Msg PK SK}
    (hr : r ∈ (hIdeal cs kc n P0 P' m0 (.psign q m) s).map Prod.fst) :
    r.2.1 = s.1 ∧ r.2.2.2 = s.2.2 := by
  simp only [hIdeal] at hr
  split at hr
  · obtain ⟨c, -, hr⟩ := (mem_bind_fst _ _ _).mp hr
    rw [mem_pure hr]; exact ⟨rfl, rfl⟩
  · rw [mem_pure hr]; exact ⟨rfl, rfl⟩

theorem hIdeal_csign_mem {i : Nat} {m : Msg} {s : IState Msg PK SK} {r : Sig × IState Msg PK SK}
    (hr : r ∈ (hIdeal cs kc n P0 P' m0 (.csign i m) s).map Prod.fst) :
    r.2 = s ∧ ∃ e, s.1[i]? = some e := by
  simp only [hIdeal] at hr
  split at hr
  · rename_i e he
    obtain ⟨c, -, hr⟩ := (mem_bind_fst _ _ _).mp hr
    rw [mem_pure hr]; exact ⟨rfl, e, he⟩
  · cases hr

theorem hM_cdec_mem {ms : MS Msg PK SK} {y : (Nat → Msg → Msg) × MS Msg PK SK}
    (hy : y ∈ (hM cs kc n P0 P' m0 p is (KQ.cdec : KQ Msg Sig PK) ms).map Prod.fst) : y.2 = ms := by
  obtain ⟨r0, hr0, rfl⟩ := hM_mem (q := (KQ.cdec : KQ Msg Sig PK)) hy
  simp only [hIdeal] at hr0
  rw [mem_pure hr0]
  simp [recC, isBad]

theorem hM_chk_mem {h : Hist Msg Sig PK} {ms : MS Msg PK SK} {y : Bool × MS Msg PK SK}
    (hy : y ∈ (hM cs kc n P0 P' m0 p is (KQ.chk h : KQ Msg Sig PK) ms).map Prod.fst) : y.2 = ms := by
  obtain ⟨r0, hr0, rfl⟩ := hM_mem (q := (KQ.chk h : KQ Msg Sig PK)) hy
  simp only [hIdeal] at hr0
  rw [mem_pure hr0]
  simp [recC, isBad]

/-! ## The invariants -/

/-- Logged entries point to table entries of their category. -/
def LogT (kc : KCodec Msg PK SK) (log : Store.Log Msg) (T : Tbl PK SK) : Prop :=
  ∀ e ∈ log, ∃ c pk ws te, e.1 = kc.encCK (c, pk, ws) ∧ T[e.2]? = some te ∧ te.1 = c

theorem LogT.mono {log : Store.Log Msg} {T : Tbl PK SK} (h : LogT kc log T) (T2 : Tbl PK SK) :
    LogT kc log (T ++ T2) := fun e he => by
  obtain ⟨c, pk, ws, te, h1, h2, h3⟩ := h e he
  exact ⟨c, pk, ws, te, h1, getElem?_append_some h2, h3⟩

/-- The state invariant: the log points into the table, `bad` is not
    set, and a fake wrapping is left for every key still to be created
    among the first `K`. -/
@[reducible] def SInv (kc : KCodec Msg PK SK) (K : Nat) (log : Store.Log Msg) (ms : MS Msg PK SK) : Prop :=
  LogT kc log ms.1.1 ∧ ms.2.2 = false ∧ K ≤ ms.1.2.2 + ms.1.1.length

/-- The messages recorded since `C0` are encodings of payloads of the
    ghost log `L`, under clauses of the category of the key behind `is`. -/
def Link (codec : Codec Msg Sig) (is : Nat) (T : Tbl PK SK) (C0 C : List Msg) (L : GLog) : Prop :=
  ∀ m ∈ C, m ∈ C0 ∨ ∃ cl x te, (cl, x) ∈ L ∧ m = codec.encode x ∧ T[is]? = some te ∧
    catEq cl te.1 = true

/-- All recorded messages are linked to the ghost log. -/
def SigOK (codec : Codec Msg Sig) (is : Nat) (L : GLog) (ms : MS Msg PK SK) : Prop :=
  Link codec is ms.1.1 [] ms.2.1 L

theorem catEq_refl (c : Clause) : catEq c c = true := catEq_iff.mpr fun _ => Iff.rfl

end Mon

/-! ## The triples -/

section Triples
variable [DecidableEq Msg] {cs : Cryptosystem Msg Msg Sig PK SK} {kc : KCodec Msg PK SK}
  (codec : Codec Msg Sig) {n : Nat} {P0 : Keystore PK SK} {pe : PK × Option SK} {m0 : Msg}
  {p : Principal} {is K : Nat}

local notation "Pp" => [(p, pe)]
local notation "hMon" => hM cs kc n P0 [(p, pe)] m0 p is
local notation "pv1" => pubView (P0 ++ [(p, pe)])
local notation "ksI" => ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ [(p, pe)]))

theorem lookup_p (hp : p ∉ domPrins P0) : (P0 ++ Pp).lookup p = some pe := by
  rw [lookup_append_not_dom fun e he h => hp (by rw [← h]; exact List.mem_map_of_mem Prod.fst he)]
  simp [List.lookup]

/-- A protected category has at most the member `p` with a key. -/
theorem members_prot (cl : Clause) (hc : protectedCat (domPrins P0) cl = true) :
    members pv1 cl = [] ∨ members pv1 cl = [p] := by
  have h0 : (pubView P0).filter (fun e => cl.contains e.1) = [] := by
    refine List.filter_eq_nil.mpr fun e he hc' => ?_
    simp only [pubView, List.mem_map] at he
    obtain ⟨e0, he0, rfl⟩ := he
    simp only [protectedCat, List.all_eq_true] at hc
    have := hc e0.1 (by simpa using hc')
    have h2 : e0.1 ∈ domPrins P0 := List.mem_map_of_mem Prod.fst he0
    simp [h2] at this
  have hpv : pv1 = pubView P0 ++ [(p, (pe.1, pe.2.isSome))] := by simp [pubView]
  rw [hpv]
  simp only [members, List.filter_append, h0, List.nil_append, List.filter_cons, List.filter_nil]
  cases cl.contains p
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem wrapAll_unprot (ms : MS Msg PK SK) (i : Nat) (te : Clause × (PK × SK))
    (hi : ms.1.1[i]? = some te) (hc : protectedCat (domPrins P0) te.1 = false) :
    ∀ ps : List Principal, Tri hMon (wrapAll i ps) ms (fun _ ms' => ms' = ms)
  | [] => Tri.ret rfl
  | q :: rest => by
      refine Tri.ask fun r hr => Tri.bind (P1 := fun _ ms' => ms' = ms) ?_ fun _ _ h => Tri.ret h
      obtain ⟨r0, hr0, rfl⟩ := hM_mem hr
      have e1 : r0.2 = ms.1 := by
        rcases hIdeal_wrap_mem hr0 with h | ⟨-, e, he, hcond⟩
        · exact h
        · rw [hi] at he; cases he
          simp [hc] at hcond
      have e2 : isBad P0 Pp p is (.wrap (Msg := Msg) (Sig := Sig) (PK := PK) i q) ms.1 = false := by
        simp only [isBad, hi]
        cases (P0 ++ Pp).lookup q <;> simp [good, hc]
      have e3 : (r0.1, (r0.2, ms.2.1 ++ recC is (.wrap (Msg := Msg) (Sig := Sig) (PK := PK) i q),
          ms.2.2 || isBad P0 Pp p is (.wrap (Msg := Msg) (Sig := Sig) (PK := PK) i q) ms.1)).2 = ms := by
        simp only [e1, e2, recC, List.append_nil, Bool.or_false]
      rw [e3]
      exact wrapAll_unprot ms i te hi hc rest

theorem wrapAll_tri (hp : p ∉ domPrins P0) (ms : MS Msg PK SK) (i : Nat)
    (te : Clause × (PK × SK)) (hi : ms.1.1[i]? = some te) (hb : ms.2.2 = false)
    (hbud : i = is → good P0 p te.1 = true → 0 < ms.1.2.2) (ps : List Principal)
    (hps : protectedCat (domPrins P0) te.1 = true → ps = [] ∨ ps = [p]) :
    Tri hMon (wrapAll i ps) ms (fun _ ms' => ms'.1.1 = ms.1.1 ∧ ms'.2.1 = ms.2.1 ∧
      ms'.2.2 = false ∧ ms.1.2.2 ≤ ms'.1.2.2 + 1) := by
  cases hc : protectedCat (domPrins P0) te.1 with
  | false =>
      exact (wrapAll_unprot ms i te hi hc ps).mono fun _ ms' h => by
        subst h; exact ⟨rfl, rfl, hb, Nat.le_succ _⟩
  | true =>
      rcases hps hc with rfl | rfl
      · exact Tri.ret ⟨rfl, rfl, hb, Nat.le_succ _⟩
      · refine Tri.ask fun r hr => Tri.ret ?_
        obtain ⟨r0, hr0, rfl⟩ := hM_mem hr
        have hpc : (domPrins P0).contains p = false := by simpa using hp
        have e2 : isBad P0 Pp p is (.wrap (Msg := Msg) (Sig := Sig) (PK := PK) i p) ms.1 = false := by
          simp only [isBad, hi, lookup_p hp, hc, hpc, Bool.not_false, Bool.true_and]
          by_cases h1 : i = is
          · cases hg : good P0 p te.1 with
            | false => simp
            | true => simp [hbud h1 hg]
          · simp [h1]
        have e3 : (ms.2.2 ||
            isBad P0 Pp p is (.wrap (Msg := Msg) (Sig := Sig) (PK := PK) i p) ms.1) = false := by
          rw [hb, e2]; rfl
        rcases hIdeal_wrap_mem hr0 with h | ⟨h, -⟩
        · exact ⟨by rw [h], by simp [recC], e3, by rw [h]; exact Nat.le_succ _⟩
        · exact ⟨by rw [h], by simp [recC], e3, by rw [h]; show ms.1.2.2 ≤ ms.1.2.2 - 1 + 1; omega⟩

theorem createCK_tri (hp : p ∉ domPrins P0) (hK : is < K) (ms : MS Msg PK SK)
    (hb : ms.2.2 = false) (hbud : K ≤ ms.1.2.2 + ms.1.1.length) (cl : Clause) :
    Tri hMon (createCK kc pv1 cl) ms (fun r ms' => ∃ k : PK × SK,
      ms'.1.1 = ms.1.1 ++ [(cl, k)] ∧ r.2.1 = ms.1.1.length ∧ ms'.2.1 = ms.2.1 ∧
      ms'.2.2 = false ∧ K ≤ ms'.1.2.2 + ms'.1.1.length) := by
  unfold createCK
  refine Tri.ask fun r hr => ?_
  obtain ⟨r0, hr0, rfl⟩ := hM_mem hr
  obtain ⟨k, rfl⟩ := hIdeal_cgen_mem hr0
  simp only [recC, isBad, List.append_nil, Bool.or_false, hb]
  refine Tri.bind (wrapAll_tri hp ((ms.1.1 ++ [(cl, k)], ms.1.2), ms.2.1, false) ms.1.1.length
    (cl, k) (getElem?_length_append _ _) rfl (fun h _ => by show 0 < ms.1.2.2; omega) _
    (members_prot cl)) fun ws ms1 h1 => ?_
  obtain ⟨t1, t2, t3, t4⟩ := h1
  simp only at t1 t2 t4
  have fin : ∃ k : PK × SK, ms1.1.1 = ms.1.1 ++ [(cl, k)] ∧ ms1.2.1 = ms.2.1 ∧ ms1.2.2 = false ∧
      K ≤ ms1.1.2.2 + ms1.1.1.length := ⟨k, t1, t2, t3, by rw [t1]; simp; omega⟩
  split
  · refine Tri.ask fun r hr => Tri.ret ?_
    obtain ⟨r0, hr0, rfl⟩ := hM_mem hr
    obtain ⟨e1, e2⟩ := hIdeal_psign_mem hr0
    obtain ⟨k, f1, f2, f3, f4⟩ := fin
    exact ⟨k, by rw [e1]; exact f1, rfl, by simpa [recC] using f2, by simpa [isBad] using f3,
      by rw [e1, e2]; exact f4⟩
  · obtain ⟨k, f1, f2, f3, f4⟩ := fin
    exact Tri.ret ⟨k, f1, rfl, f2, f3, f4⟩

/-- The token is not the handle `is`, or `is` holds a key of the
    category of one of the clauses. -/
def TokOK (is : Nat) (cls : List Clause) (T : Tbl PK SK) (t : Tok PK SK) : Prop :=
  t.2 = .inr is → ∃ cl ∈ cls, ∃ te, T[is]? = some te ∧ catEq cl te.1 = true

theorem initCK_tri (hp : p ∉ domPrins P0) (hK : is < K) (ms : MS Msg PK SK)
    (log : Store.Log Msg) (h : Hist Msg Sig PK) (hI : SInv kc K log ms) (cl : Clause) :
    Tri hMon (initCK ksI kc pv1 log h cl) ms (fun r ms' => SInv kc K r.2.1 ms' ∧
      (∃ T2, ms'.1.1 = ms.1.1 ++ T2) ∧ ms'.2.1 = ms.2.1 ∧ TokOK is [cl] ms'.1.1 r.1) := by
  unfold initCK
  split
  · rename_i t ht
    refine Tri.ret ⟨hI, ⟨[], by simp⟩, rfl, fun ht2 => ?_⟩
    have ht' : fetchIdeal cs kc (domPrins P0) P0 pv1 log h cl = some t := ht
    cases hpc : protectedCat (domPrins P0) cl with
    | true =>
        obtain ⟨c, pk, ws, e, hcat, he, he1, rfl, -⟩ := fetchIdeal_prot hpc ht'
        obtain ⟨c', pk', ws', te, h1, h2, h3⟩ := hI.1 e he
        have hinj := kc.encCK_inj _ _ (h1.symm.trans he1)
        simp only [Prod.mk.injEq] at hinj
        have e2 : e.2 = is := by simpa using ht2
        rw [e2] at h2
        exact ⟨cl, List.mem_cons_self _ _, te, h2, by rw [h3, hinj.1]; exact hcat⟩
    | false =>
        simp only [fetchIdeal, hpc, Bool.false_eq_true, if_false] at ht'
        obtain ⟨sk, hsk⟩ := fetchWith_inl cs kc ht'
        rw [hsk] at ht2; cases ht2
  · refine Tri.bind (createCK_tri hp hK ms hI.2.1 hI.2.2 cl) fun r ms1 h1 => Tri.ret ?_
    obtain ⟨k, t1, t2, t3, t4, t5⟩ := h1
    refine ⟨⟨fun e he => ?_, t4, t5⟩, ⟨_, t1⟩, t3, fun _ => ?_⟩
    · rcases List.mem_append.mp he with he | he
      · rw [t1]; exact (hI.1.mono _) e he
      · have : e = (kc.encCK (cl, r.1, r.2.2.1), r.2.1) := by simpa using he
        subst this
        exact ⟨cl, r.1, r.2.2.1, (cl, k), rfl, by rw [t1, t2]; exact getElem?_length_append _ _, rfl⟩
    · have ht2 : r.2.1 = is := by rename_i h2; simpa using h2
      exact ⟨cl, List.mem_cons_self _ _, (cl, k),
        by rw [t1, ← ht2, t2]; exact getElem?_length_append _ _, catEq_refl _⟩

theorem TokOK.mono {cls cls' : List Clause} {T : Tbl PK SK} {t : Tok PK SK}
    (h : TokOK is cls T t) (hs : ∀ c ∈ cls, c ∈ cls') (T2 : Tbl PK SK) :
    TokOK is cls' (T ++ T2) t := fun ht => by
  obtain ⟨cl, hcl, te, h1, h2⟩ := h ht
  exact ⟨cl, hs cl hcl, te, getElem?_append_some h1, h2⟩

theorem initCKs_tri (hp : p ∉ domPrins P0) (hK : is < K) : ∀ (cls : List Clause)
    (ms : MS Msg PK SK) (log : Store.Log Msg) (h : Hist Msg Sig PK), SInv kc K log ms →
    Tri hMon (initCKs ksI kc pv1 log h cls) ms (fun r ms' => SInv kc K r.2.1 ms' ∧
      (∃ T2, ms'.1.1 = ms.1.1 ++ T2) ∧ ms'.2.1 = ms.2.1 ∧ ∀ t ∈ r.1, TokOK is cls ms'.1.1 t)
  | [], _, _, _, hI => Tri.ret ⟨hI, ⟨[], by simp⟩, rfl, fun _ ht => by cases ht⟩
  | cl :: rest, ms, log, h, hI => by
      unfold initCKs
      refine Tri.bind (initCK_tri hp hK ms log h hI cl) fun r ms1 h1 =>
        Tri.bind (initCKs_tri hp hK rest ms1 _ _ h1.1) fun r2 ms2 h2 => Tri.ret ?_
      obtain ⟨-, ⟨T1, e1⟩, c1, k1⟩ := h1
      obtain ⟨i2, ⟨T2, e2⟩, c2, k2⟩ := h2
      refine ⟨i2, ⟨T1 ++ T2, by rw [e2, e1, List.append_assoc]⟩, c2.trans c1, fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · rw [e2]; exact k1.mono (fun c hc => by
          rw [List.mem_singleton.mp hc]; exact List.mem_cons_self _ _) _
      · have := (k2 t ht).mono (fun c hc => List.mem_cons_of_mem cl hc) []
        simpa using this

theorem signT_tri (m : Msg) : ∀ (ts : List (Tok PK SK)) (ms : MS Msg PK SK),
    Tri hMon (signT cs ts m) ms (fun _ ms' => ms'.1 = ms.1 ∧ ms'.2.2 = ms.2.2 ∧
      ∀ m' ∈ ms'.2.1, m' ∈ ms.2.1 ∨ (m' = m ∧ ∃ t ∈ ts, t.2 = .inr is))
  | [], ms => Tri.ret ⟨rfl, rfl, fun _ h => Or.inl h⟩
  | t :: rest, ms => by
      unfold signT
      refine Tri.bind (P1 := fun _ ms1 => ms1.1 = ms.1 ∧ ms1.2.2 = ms.2.2 ∧
        ∀ m' ∈ ms1.2.1, m' ∈ ms.2.1 ∨ (m' = m ∧ t.2 = .inr is)) ?_ fun s ms1 h1 =>
        Tri.bind (signT_tri m rest ms1) fun ss ms2 h2 => Tri.ret ?_
      · obtain ⟨pk, tk⟩ := t
        cases tk with
        | inl sk => exact Tri.samp fun s _ => Tri.ret ⟨rfl, rfl, fun _ h => Or.inl h⟩
        | inr i =>
            refine Tri.ask fun r hr => Tri.ret ?_
            obtain ⟨r0, hr0, rfl⟩ := hM_mem hr
            obtain ⟨e1, -⟩ := hIdeal_csign_mem hr0
            refine ⟨e1, by simp [isBad], fun m' hm' => ?_⟩
            simp only [recC, List.mem_append] at hm'
            rcases hm' with h | h
            · exact Or.inl h
            · by_cases hi : i = is
              · simp only [hi, if_true, List.mem_singleton] at h
                exact Or.inr ⟨h, by rw [hi]⟩
              · simp [hi] at h
      · obtain ⟨a1, a2, a3⟩ := h1
        obtain ⟨b1, b2, b3⟩ := h2
        refine ⟨b1.trans a1, b2.trans a2, fun m' hm' => ?_⟩
        rcases b3 m' hm' with h | ⟨h, t', ht', h'⟩
        · rcases a3 m' h with h | ⟨h, h'⟩
          · exact Or.inl h
          · exact Or.inr ⟨h, t, List.mem_cons_self _ _, h'⟩
        · exact Or.inr ⟨h, t', List.mem_cons_of_mem _ ht', h'⟩

theorem encT_tri : ∀ (ts : List (Tok PK SK)) (m : Msg) (ms : MS Msg PK SK),
    Tri hMon (encT cs ts m) ms (fun _ ms' => ms' = ms)
  | [], _, _ => Tri.ret rfl
  | _ :: rest, _, ms => Tri.samp fun c _ => encT_tri rest c ms

theorem serialize_tri (hp : p ∉ domPrins P0) (hK : is < K) (ms : MS Msg PK SK)
    (log : Store.Log Msg) (h : Hist Msg Sig PK) (hI : SInv kc K log ms) (l : Label)
    (x : Val × Val × Nat) :
    Tri hMon (Store.serialize ksI cs kc codec pv1 log h l x) ms (fun r ms' => SInv kc K r.2.1 ms' ∧
      (∃ T2, ms'.1.1 = ms.1.1 ++ T2) ∧
      Link codec is ms'.1.1 ms.2.1 ms'.2.1 (l.I.map fun cl => (cl, x))) := by
  unfold Store.serialize
  refine Tri.bind (initCKs_tri hp hK l.I ms log h hI) fun r1 ms1 h1 =>
    Tri.bind (signT_tri (codec.encode x) r1.1 ms1) fun sigs ms2 h2 =>
    Tri.bind (initCKs_tri hp hK l.C ms2 r1.2.1 _ (by unfold SInv; rw [h2.1, h2.2.1]; exact h1.1 : SInv kc K r1.2.1 ms2))
      fun r2 ms3 h3 => Tri.bind (encT_tri r2.1 _ ms3) fun c ms4 h4 => Tri.ret ?_
  subst h4
  obtain ⟨-, ⟨T1, e1⟩, c1, k1⟩ := h1
  obtain ⟨a1, -, a3⟩ := h2
  obtain ⟨i3, ⟨T3, e3⟩, c3, -⟩ := h3
  refine ⟨i3, ⟨T1 ++ T3, by rw [e3, a1, e1, List.append_assoc]⟩, fun m hm => ?_⟩
  rw [c3] at hm
  rcases a3 m hm with h | ⟨h, t, ht, ht2⟩
  · exact Or.inl (c1 ▸ h)
  · obtain ⟨cl, hcl, te, g1, g2⟩ := k1 t ht ht2
    refine Or.inr ⟨cl, x, te, List.mem_map.mpr ⟨cl, hcl, rfl⟩, h, ?_, g2⟩
    rw [e3, a1]; exact getElem?_append_some g1

theorem realStep_tri (hp : p ∉ domPrins P0) (hK : is < K) (ell : Label) (rc : Cfg Msg Sig PK)
    (ms : MS Msg PK SK) (hI : SInv kc K rc.log ms) :
    Tri hMon (realStep ksI cs kc codec pv1 ell rc) ms (fun rc' ms' => SInv kc K rc'.log ms' ∧
      (∃ T2, ms'.1.1 = ms.1.1 ++ T2) ∧ Link codec is ms'.1.1 ms.2.1 ms'.2.1 (stepLogA ell rc) ∧
      ∀ v, GoodI v rc.cfg → GoodI v rc'.cfg) := by
  unfold realStep
  split
  · rename_i c heq
    refine Tri.ret ⟨hI, ⟨[], by simp⟩, fun m hm => Or.inl hm, fun v hg => ?_⟩
    have := nextAction_good ell hg
    rw [heq] at this; exact this
  · rename_i E k v l heq
    refine Tri.bind (serialize_tri codec hp hK ms rc.log rc.hist hI l (v, k, rc.versions k + 1))
      fun r ms1 h1 => Tri.ret ⟨h1.1, h1.2.1, ?_, fun v' hg => ?_⟩
    · have : stepLogA ell rc = l.I.map fun cl => (cl, (v, k, rc.versions k + 1)) := by
        simp only [stepLogA, heq]
      rw [this]; exact h1.2.2
    · have := nextAction_good ell hg
      rw [heq] at this; exact this.1
  · rename_i E k vd ld heq
    refine Tri.ask fun r hr => ?_
    rw [hM_cdec_mem hr]
    refine Tri.ret ⟨hI, ⟨[], by simp⟩, fun m hm => Or.inl hm, fun v' hg => ?_⟩
    have := nextAction_good ell hg
    rw [heq] at this; exact this _

theorem runUntilLow_tri (hp : p ∉ domPrins P0) (hK : is < K) (ell : Label) : ∀ (fuel : Nat)
    (rc : Cfg Msg Sig PK) (ms : MS Msg PK SK), SInv kc K rc.log ms →
    Tri hMon (runUntilLow ksI cs kc codec pv1 ell fuel rc) ms (fun rc' ms' =>
      SInv kc K rc'.log ms' ∧ (∃ T2, ms'.1.1 = ms.1.1 ++ T2) ∧ (∀ m ∈ ms'.2.1, m ∈ ms.2.1) ∧
      ∀ v, GoodI v rc.cfg → GoodI v rc'.cfg)
  | 0, _, _, hI => Tri.ret ⟨hI, ⟨[], by simp⟩, fun _ h => h, fun _ h => h⟩
  | fuel + 1, rc, ms, hI => by
      unfold Store.runUntilLow
      split
      · exact Tri.ret ⟨hI, ⟨[], by simp⟩, fun _ h => h, fun _ h => h⟩
      · rename_i hlow
        refine Tri.bind (realStep_tri codec hp hK ell rc ms hI) fun rc1 ms1 h1 =>
          (runUntilLow_tri hp hK ell fuel rc1 ms1 h1.1).mono fun rc2 ms2 h2 => ?_
        obtain ⟨-, ⟨T1, e1⟩, a3, a4⟩ := h1
        obtain ⟨b1, ⟨T2, e2⟩, b3, b4⟩ := h2
        refine ⟨b1, ⟨T1 ++ T2, by rw [e2, e1, List.append_assoc]⟩, fun m hm => ?_,
          fun v hg => b4 v (a4 v hg)⟩
        rcases a3 m (b3 m hm) with h | ⟨cl, x, te, hx, -⟩
        · exact h
        · rw [stepLogA_high ell rc (by simpa using hlow)] at hx; cases hx

theorem Link.mono {T : Tbl PK SK} {C0 C : List Msg} {L : GLog} (h : Link codec is T C0 C L)
    (T2 : Tbl PK SK) : Link codec is (T ++ T2) C0 C L := fun m hm => by
  rcases h m hm with h | ⟨cl, x, te, h1, h2, h3, h4⟩
  · exact Or.inl h
  · exact Or.inr ⟨cl, x, te, h1, h2, getElem?_append_some h3, h4⟩

theorem lowStep_tri (hp : p ∉ domPrins P0) (hK : is < K) (ell : Label)
    (S : Strategy Msg Sig PK) (fuel : Nat) (rc : Cfg Msg Sig PK) (ms : MS Msg PK SK)
    (hI : SInv kc K rc.log ms) :
    Tri hMon (lowStep ksI cs kc codec pv1 ell S fuel rc) ms (fun rc' ms' =>
      SInv kc K rc'.log ms' ∧ (∃ T2, ms'.1.1 = ms.1.1 ++ T2) ∧
      Link codec is ms'.1.1 ms.2.1 ms'.2.1 (stepLogA ell rc) ∧
      ∀ v, GoodI v rc.cfg → GoodI v rc'.cfg) := by
  unfold lowStep
  split
  · exact Tri.ret ⟨hI, ⟨[], by simp⟩, fun m hm => Or.inl hm, fun _ h => h⟩
  · refine Tri.samp fun ext _ => ?_
    simp only [ksIdeal, ask_bind, ret_bind]
    refine Tri.ask fun r hr => ?_
    rw [hM_chk_mem hr]
    split
    · refine Tri.bind (realStep_tri codec hp hK ell { rc with hist := rc.hist ++ ext } ms hI)
        fun rc1 ms1 h1 => (runUntilLow_tri codec hp hK ell fuel rc1 ms1 h1.1).mono
          fun rc2 ms2 h2 => ?_
      obtain ⟨-, ⟨T1, e1⟩, a3, a4⟩ := h1
      obtain ⟨b1, ⟨T2, e2⟩, b3, b4⟩ := h2
      refine ⟨b1, ⟨T1 ++ T2, by rw [e2, e1, List.append_assoc]⟩, fun m hm => ?_,
        fun v hg => b4 v (a4 v hg)⟩
      rw [e2]
      exact (Link.mono codec a3 T2) m (b3 m hm)
    · exact Tri.ret ⟨hI, ⟨[], by simp⟩, fun m hm => Or.inl hm, fun _ h => h⟩

theorem stepJL_tri (hp : p ∉ domPrins P0) (hK : is < K) (ell : Label)
    (S : Strategy Msg Sig PK) (fuel : Nat) : ∀ (j : Nat) (y : Cfg Msg Sig PK × GLog)
    (ms : MS Msg PK SK), SInv kc K y.1.log ms → SigOK codec is y.2 ms →
    Tri hMon (stepJL ksI cs kc codec pv1 ell S fuel j y) ms (fun y' ms' =>
      SInv kc K y'.1.log ms' ∧ SigOK codec is y'.2 ms' ∧
      ∃ Δ, y'.2 = y.2 ++ Δ ∧ ∀ v, GoodI v y.1.cfg → Unp v Δ)
  | 0, _, _, hI, hS => Tri.ret ⟨hI, hS, [], by simp, fun _ _ _ h => by cases h⟩
  | j + 1, y, ms, hI, hS => by
      unfold stepJL
      refine Tri.bind (lowStep_tri codec hp hK ell S fuel y.1 ms hI) fun rc ms1 h1 =>
        (stepJL_tri hp hK ell S fuel j (rc, y.2 ++ stepLogA ell y.1) ms1 h1.1 ?_).mono
          fun y' ms2 h2 => ?_
      · obtain ⟨-, ⟨T1, e1⟩, a3, -⟩ := h1
        intro m hm
        rcases a3 m hm with h | ⟨cl, x, te, hx, hm', ht, hc⟩
        · rcases hS m h with h | ⟨cl, x, te, hx, hm', ht, hc⟩
          · cases h
          · exact Or.inr ⟨cl, x, te, List.mem_append_left _ hx, hm',
              by rw [e1]; exact getElem?_append_some ht, hc⟩
        · exact Or.inr ⟨cl, x, te, List.mem_append_right _ hx, hm', ht, hc⟩
      · obtain ⟨b1, b2, Δ, e, b4⟩ := h2
        refine ⟨b1, b2, stepLogA ell y.1 ++ Δ, by rw [e, List.append_assoc], fun v hg e' he' => ?_⟩
        rcases List.mem_append.mp he' with h | h
        · exact stepLogA_unp ell y.1 hg e' h
        · exact b4 v (h1.2.2.2 v hg) e' h

/-- The postcondition of the two phases: `bad` is not set, the
    recorded messages are linked to the final ghost log, and the ghost
    log of phase 2 only has clauses with a member in `P0`. -/
@[reducible] def LFPost (codec : Codec Msg Sig) (P0 : Keystore PK SK) (is : Nat) (y : Out Msg Sig PK)
    (ms : MS Msg PK SK) : Prop :=
  ms.2.2 = false ∧ SigOK codec is y.2.2 ms ∧
    ∃ Δ, y.2.2 = y.1.2 ++ Δ ∧ Unp (fun q => decide (q ∈ domPrins P0)) Δ

theorem lfPhase2_tri (hp : p ∉ domPrins P0) (hK : is < K) (a : LFChoice Msg Sig PK SK)
    (j' fuel : Nat)
    (hA : ∀ h a', a' ∈ (a.2.2 (advSKs P0) h).map Prod.fst → compTriples a'.1 = [])
    (y1 : Cfg Msg Sig PK × GLog) (ms : MS Msg PK SK) (hI : SInv kc K y1.1.log ms)
    (hS : SigOK codec is y1.2 ms) :
    Tri hMon (lfPhase2 ksI cs kc codec pv1 P0 [(p, pe)] a j' fuel y1) ms
      (LFPost codec P0 is) := by
  unfold lfPhase2
  split
  · exact Tri.ret ⟨hI.2.1, hS, [], by simp, fun _ h => by cases h⟩
  · refine Tri.samp fun a' ha' => Tri.bind (stepJL_tri codec hp hK _ _ fuel j' _ ms hI hS)
      fun y2 ms2 h2 => Tri.ret ?_
    obtain ⟨b1, b2, Δ, e, b4⟩ := h2
    exact ⟨b1.2.1, b2, Δ, e, b4 _ (start_good P0 _ (hA _ a' ha'))⟩

/-- **The two phases against the monitored key module** with at least
    `K` fake wrappings, for a handle `is < K`. -/
theorem lfTree_tri (hp : p ∉ domPrins P0) (hK : is < K) (a : LFChoice Msg Sig PK SK)
    (j j' fuel : Nat)
    (hA : ∀ h a', a' ∈ (a.2.2 (advSKs P0) h).map Prod.fst → compTriples a'.1 = [])
    (b : Nat) (hb : K ≤ b) :
    Tri hMon (lfTree ksI cs kc codec pv1 P0 [(p, pe)] a j j' fuel) (([], [], b), [], false)
      (LFPost codec P0 is) := by
  unfold lfTree
  have h0 : SInv kc K ([] : Store.Log Msg) ((([], [], b), [], false) : MS Msg PK SK) :=
    ⟨fun _ h => (by cases h), rfl, by simpa using hb⟩
  exact Tri.bind (stepJL_tri codec hp hK _ _ fuel j _ _ h0 (fun _ h => by cases h))
    fun y1 ms1 h1 => lfPhase2_tri codec hp hK a j' fuel hA y1 ms1 h1.1 h1.2.1

/-- What the postcondition gives: every message signed with the key
    behind `is`, of a protected category, encodes a payload signed
    under that category in phase 1. -/
theorem sig_logged {y : Out Msg Sig PK} {ms : MS Msg PK SK} (h : LFPost codec P0 is y ms)
    {te : Clause × (PK × SK)} (ht : ms.1.1[is]? = some te)
    (hg : protectedCat (domPrins P0) te.1 = true) :
    ∀ m ∈ ms.2.1, ∃ x, m = codec.encode x ∧ x ∈ logOf te.1 y.1.2 := by
  obtain ⟨-, hS, Δ, he, hU⟩ := h
  intro m hm
  rcases hS m hm with h | ⟨cl, x, te', hx, hm', ht', hc⟩
  · cases h
  · rw [ht] at ht'; cases ht'
    refine ⟨x, hm', ?_⟩
    rw [he] at hx
    rcases List.mem_append.mp hx with h | h
    · exact mem_logOf h hc
    · exfalso
      have := hU _ h
      simp only [evalClause, List.any_eq_true, decide_eq_true_eq] at this
      obtain ⟨q, hq, hq0⟩ := this
      simp only [protectedCat, List.all_eq_true] at hg
      have := hg q ((catEq_iff.mp hc q).mp hq)
      simp [hq0] at this

end Triples

end Forgery

#print axioms Forgery.lfTree_tri
