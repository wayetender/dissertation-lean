import NI

/-! # The hypothesis on programs, and steps against a fetch oracle

The reduction of Theorem 5.3 runs the adversary's program on both
inputs.  `Sim.Good` is what it needs of the program, stated over the
oracle semantics of `NI.lean` (`NI.step ell F`: one step, fetches
answered by the oracle `F`) and therefore independently of the store:

* `Reach`: the pairs of configurations reachable by low steps against
  type-respecting, `≈ℓ`-agreeing fetch oracles;
* `Good`: at every reachable pair, returns from high blocks are typed,
  the next low step is back at a low label within `fuel` steps, stores
  are flat with at most `B` categories and fetches have flat keys;
* `StoreLen` / `PayLenReg`: the two payloads of corresponding secret
  stores serialise to equal lengths (the `|m0| = |m1|` side condition
  of the IND-CCA2 game); `EncLenReg`: encryption preserves equality of
  lengths;
* `step_congr`, `run_congr`, `step_store`, `store_redex_back`: a step
  consults the oracle only at a fetch redex.

`Typing.lean` derives `Good` from a type checker. -/

namespace Sim

variable {Msg Sig PKe SKe : Type}

/-! ## Keystore labels -/

theorem privPrins_sub_dom {PK SK : Type} (P0 : Keystore PK SK) {p : Principal}
    (h : p ∈ privPrins P0) : p ∈ domPrins P0 := by
  simp only [privPrins, domPrins, List.mem_map, List.mem_filter] at h ⊢
  obtain ⟨e, ⟨he, -⟩, rfl⟩ := h
  exact ⟨e, he, rfl⟩

theorem evalCNF_max {PK SK : Type} (P0 : Keystore PK SK) (v : Principal → Bool) :
    evalCNF v (maxFormula P0) = true ↔ ∀ p ∈ privPrins P0, v p = true := by
  simp [evalCNF, maxFormula, evalClause, List.all_eq_true]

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

/-! ## Hypotheses on programs -/

/-- A fetch oracle respects types: it reads a value of the default's type. -/
def OracleTy (F : NI.Oracle) : Prop := ∀ k vd ld, valType (F k vd ld) = valType vd

/-- Pairs of configurations reachable from `(a0, a1)` by low steps
    (one step, then run until low within `fuel`) against arbitrary
    type-respecting fetch oracles that agree up to `≈ℓ`. -/
inductive Reach (ell : Label) (fuel : Nat) (a0 a1 : LIOCfg) : LIOCfg → LIOCfg → Prop
  | init : Reach ell fuel a0 a1 a0 a1
  | step {c0 c1 : LIOCfg} (h : Reach ell fuel a0 a1 c0 c1) (F0 F1 : NI.Oracle)
      (t0 : OracleTy F0) (t1 : OracleTy F1) (e : NI.OracleEq ell F0 F1) :
      Reach ell fuel a0 a1 (NI.run ell F0 fuel (NI.step ell F0 c0))
        (NI.run ell F1 fuel (NI.step ell F1 c1))

/-- A store redex that passes its guard has a flat key, a flat payload
    and a label with at most `B` categories. -/
def FlatStore (ell : Label) (B : Nat) (c : LIOCfg) : Prop :=
  ∀ E k v l, findRedex c.term = some (E, .store (.val k) (.val (.labeled v l))) →
    (labelLeDec c.lcur ell && labelLeDec c.lcur l) = true →
    NI.flat k = true ∧ NI.flat v = true ∧ l.I.length + l.C.length ≤ B

/-- A fetch redex has a flat key. -/
def FlatFetch (c : LIOCfg) : Prop :=
  ∀ E k vd ld, findRedex c.term = some (E, .fetch (.val k) (.val (.labeled vd ld))) →
    NI.flat k = true

/-- **The hypothesis on the program** started in `a0` / `a1`: at every
    reachable pair of configurations and for all type-respecting,
    `≈ℓ`-agreeing fetch oracles,
    * returns from high `toLabeled` blocks are typed (`NI.RetTyped`:
      the paper's typing);
    * the next low step returns to a low label within `fuel` (the
      paper's termination assumption);
    * stores have flat keys and payloads and labels of at most `B`
      categories, and fetches have flat keys (Clio's ground-value
      typing of the store). -/
structure Good (ell : Label) (fuel B : Nat) (a0 a1 : LIOCfg) : Prop where
  h : ∀ c0 c1, Reach ell fuel a0 a1 c0 c1 → ∀ F0 F1 : NI.Oracle, OracleTy F0 → OracleTy F1 →
    NI.OracleEq ell F0 F1 →
      NI.RetTyped ell F0 F1 c0 c1 ∧
      labelLeDec (NI.run ell F0 fuel (NI.step ell F0 c0)).lcur ell = true ∧
      labelLeDec (NI.run ell F1 fuel (NI.step ell F1 c1)).lcur ell = true ∧
      FlatStore ell B c0 ∧ FlatStore ell B c1 ∧
      (∀ i, i ≤ fuel → FlatFetch (NI.iter ell F0 i c0)) ∧
      (∀ i, i ≤ fuel → FlatFetch (NI.iter ell F1 i c1))

/-! ## Lengths -/

/-- **Length-regular encryption**: under one public key, plaintexts of
    equal length have ciphertexts of equal length.  A payload may be
    encrypted under unprotected (adversary-readable) categories before
    the first protected one, so the left-right query of the reduction
    is on two such ciphertexts. -/
def EncLenReg (ce : Cryptosystem Msg Msg Sig PKe SKe) : Prop :=
  ∀ pk m0 m1 c0 c1, ce.len m0 = ce.len m1 → c0 ∈ (ce.enc pk m0).map Prod.fst →
    c1 ∈ (ce.enc pk m1).map Prod.fst → ce.len c0 = ce.len c1

/-- **Equal lengths of secret payloads** (the `|m0| = |m1|` side
    condition of the IND-CCA2 game, transported to the CTA game): at
    every reachable, low-equivalent pair of configurations about to
    store under the same key at a label `l` whose confidentiality does
    not flow to `ℓ`, the two payloads serialise (encode and bundle with
    equally many signatures) to messages of equal length. -/
def StoreLen {PKe SKe : Type} (ce : Cryptosystem Msg Msg Sig PKe SKe) (codec : Codec Msg Sig)
    (ell : Label) (fuel : Nat) (a0 a1 : LIOCfg) : Prop :=
  ∀ c0 c1, Reach ell fuel a0 a1 c0 c1 → NI.CfgEq ell c0 c1 → ∀ E0 E1 k v0 v1 l,
    findRedex c0.term = some (E0, .store (.val k) (.val (.labeled v0 l))) →
    findRedex c1.term = some (E1, .store (.val k) (.val (.labeled v1 l))) →
    (labelLeDec c0.lcur ell && labelLeDec c0.lcur l) = true → ¬ confLe l.C ell.C →
    ∀ (ver : Nat) (s0 s1 : List Sig), s0.length = s1.length →
      ce.len (codec.bundle (codec.encode (v0, k, ver)) s0) =
        ce.len (codec.bundle (codec.encode (v1, k, ver)) s1)

/-- **Length-regular payload encoding** (the dissertation's implicit
    assumption, Thm. 12 proof: "values being stored have the same type
    and are ground values, so serialized values have the same message
    lengths"): flat values of the same `valType`, with the same key and
    version and equally many signatures, serialise to equal lengths. -/
def PayLenReg {PKe SKe : Type} (ce : Cryptosystem Msg Msg Sig PKe SKe) (codec : Codec Msg Sig) :
    Prop :=
  ∀ (v0 v1 k : Val) (ver : Nat) (s0 s1 : List Sig), valType v0 = valType v1 →
    NI.flat v0 = true → NI.flat v1 = true → s0.length = s1.length →
      ce.len (codec.bundle (codec.encode (v0, k, ver)) s0) =
        ce.len (codec.bundle (codec.encode (v1, k, ver)) s1)

/-- For `Good` programs, a length-regular payload encoding gives
    `StoreLen`: corresponding payloads are flat and of the same type. -/
theorem storeLen_of_payLenReg {PKe SKe : Type} {ce : Cryptosystem Msg Msg Sig PKe SKe}
    {codec : Codec Msg Sig} {ell : Label} {fuel B : Nat} {a0 a1 : LIOCfg}
    (hgood : Good ell fuel B a0 a1) (h : PayLenReg ce codec) : StoreLen ce codec ell fuel a0 a1 := by
  intro c0 c1 hreach heq E0 E1 k v0 v1 l hf0 hf1 hg0 _ ver s0 s1 hs
  obtain ⟨-, -, -, fs0, fs1, -, -⟩ := hgood.h c0 c1 hreach (fun _ vd _ => vd) (fun _ vd _ => vd)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ hv => hv)
  obtain ⟨E1', k', v1', hf1', -, -, -, hty, -, -, hgg⟩ := NI.store_redex_agree heq hf0
  rw [hf1] at hf1'
  cases hf1'
  exact h v0 v1 k ver s0 s1 hty (fs0 E0 k v0 l hf0 hg0).2.1
    (fs1 E1 k v1 l hf1 (by rw [← hgg]; exact hg0)).2.1 hs

/-! ## Redex shapes and deterministic steps -/

/-- The store redex of a term, if it is at one. -/
def storeRedex? (t : Term) : Option (ECtx × Val × Val × Label) :=
  match findRedex t with
  | some (E, .store (.val k) (.val (.labeled v l))) => some (E, k, v, l)
  | _ => none

/-- The fetch redex of a term, if it is at one. -/
def fetchRedex? (t : Term) : Option (ECtx × Val × Val × Label) :=
  match findRedex t with
  | some (E, .fetch (.val k) (.val (.labeled vd ld))) => some (E, k, vd, ld)
  | _ => none

theorem storeRedex?_iff {t : Term} {E : ECtx} {k v : Val} {l : Label} :
    storeRedex? t = some (E, k, v, l) ↔
      findRedex t = some (E, .store (.val k) (.val (.labeled v l))) := by
  unfold storeRedex?
  constructor
  · intro h
    split at h
    · rename_i hf
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact hf
    · cases h
  · intro h; rw [h]

theorem fetchRedex?_iff {t : Term} {E : ECtx} {k v : Val} {l : Label} :
    fetchRedex? t = some (E, k, v, l) ↔
      findRedex t = some (E, .fetch (.val k) (.val (.labeled v l))) := by
  unfold fetchRedex?
  constructor
  · intro h
    split at h
    · rename_i hf
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact hf
    · cases h
  · intro h; rw [h]

theorem redexStep_congr (ell : Label) {F G : NI.Oracle} (c : LIOCfg) (r : Term)
    (h : ∀ k vd ld, r = .fetch (.val k) (.val (.labeled vd ld)) → F k vd ld = G k vd ld) :
    NI.redexStep ell F c r = NI.redexStep ell G c r := by
  unfold NI.redexStep
  split
  · rfl
  · rename_i k vd ld
    rw [h k vd ld rfl]
  · rfl

/-- A step consults the oracle only at a fetch redex. -/
theorem step_congr (ell : Label) {F G : NI.Oracle} {c : LIOCfg}
    (h : ∀ E k vd ld, findRedex c.term = some (E, .fetch (.val k) (.val (.labeled vd ld))) →
      F k vd ld = G k vd ld) : NI.step ell F c = NI.step ell G c := by
  unfold NI.step
  cases hf : findRedex c.term with
  | none => rfl
  | some p =>
      obtain ⟨E, r⟩ := p
      simp only
      rw [redexStep_congr ell c r fun k vd ld hr => h E k vd ld (by rw [hf, hr])]

theorem run_congr (ell : Label) {F G : NI.Oracle} : ∀ (f : Nat) (c : LIOCfg),
    (∀ i, i < f → ∀ E k vd ld, findRedex (NI.iter ell F i c).term =
        some (E, .fetch (.val k) (.val (.labeled vd ld))) → F k vd ld = G k vd ld) →
    NI.run ell F f c = NI.run ell G f c
  | 0, _, _ => rfl
  | f + 1, c, h => by
      have hs : NI.step ell F c = NI.step ell G c := step_congr ell (h 0 (Nat.succ_pos _))
      simp only [NI.run]
      rw [← hs, run_congr ell f (NI.step ell F c) fun i hi => h (i + 1) (Nat.succ_lt_succ hi)]

/-- A store redex passing its guard steps to `()`, whatever the oracle. -/
theorem step_store (ell : Label) (F : NI.Oracle) {c : LIOCfg} {E : ECtx} {k v : Val} {l : Label}
    (hf : findRedex c.term = some (E, .store (.val k) (.val (.labeled v l))))
    (hg : (labelLeDec c.lcur ell && labelLeDec c.lcur l) = true) :
    NI.step ell F c = ⟨c.lcur, c.lclr, plug E (.ret (.val .unit))⟩ := by
  simp only [NI.step, hf, NI.redexStep, hg, if_true]

/-- If the second of two low-equivalent configurations is at a store
    redex, so is the first (with the same label). -/
theorem store_redex_back {ell : Label} {c0 c1 : LIOCfg} (h : NI.CfgEq ell c0 c1) {E' : ECtx}
    {k' v' : Val} {l : Label}
    (hf : findRedex c1.term = some (E', .store (.val k') (.val (.labeled v' l)))) :
    ∃ E k v, findRedex c0.term = some (E, .store (.val k) (.val (.labeled v l))) := by
  rcases h.term with ht | hp
  · have ha := findRedex_agree ht
    rw [hf] at ha
    generalize findRedex c0.term = f0 at ha
    cases ha with
    | some hE hr =>
        obtain ⟨k, v, rfl, -, -⟩ := termLowEquivC_store_inv (termLowEquivC_symm hr)
        exact ⟨_, k, v, rfl⟩
  · generalize c1.term = t1 at hf hp
    generalize c0.term = t0 at hp
    cases hp with
    | mk hE0 hok hok0 hl0 hty0 =>
        rename_i E0 E0' l2 v0 v0'
        rw [findRedex_plug_redex (r := .label (.labLit l2) (.val v0')) rfl hok0] at hf
        simp at hf

/-- Low-equivalent values are both flat or both not. -/
theorem flat_lowEquiv {ell : Label} {v v' : Val} (h : valLowEquivC ell v v') :
    NI.flat v = NI.flat v' := by
  induction h <;> simp_all [NI.flat]

end Sim
