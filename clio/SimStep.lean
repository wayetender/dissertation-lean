import SimProof

/-! # One low step of the simulator (Layer 4b, part 3)

`Good` is the hypothesis on the adversary's program (typing,
termination, ground stores); `StRel` the invariant relating the
simulator state to the real configuration of world `b`; `sLow_rel`
shows that one low step of the simulator is coupled with one
`Store.lowStep` and preserves the invariant. -/

namespace Sim
open OP Store CCA

variable {Msg Sig PKe SKe PKs SKs : Type}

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

section Det
variable [DecidableEq Msg] (ce : Cryptosystem Msg Msg Sig PKe SKe)
  (sg : Cryptosystem Msg Msg Sig PKs SKs) (codec : Codec Msg Sig) (ell : Label) (B : Nat)

/-- The fetch oracle of one side of the simulator, as a function. -/
def sOracle (dq : Nat → Msg → Option Msg) (s : SSt Msg PKe SKe PKs SKs) (side : Bool) :
    NI.Oracle :=
  fun k vd ld => DProg.eval dq (sFetch ce sg codec B s side k vd ld)

theorem sStepD_eval (dq : Nat → Msg → Option Msg) (s : SSt Msg PKe SKe PKs SKs) (side : Bool)
    (c : LIOCfg) :
    DProg.eval dq (sStepD ce sg codec ell B s side c) =
      NI.step ell (sOracle ce sg codec B dq s side) c := by
  unfold sStepD
  cases hfr : fetchRedex? c.term with
  | none =>
      simp only [DProg.eval_ret]
      exact step_congr ell fun E k vd ld hf => by
        rw [fetchRedex?_iff.mpr hf] at hfr; cases hfr
  | some p =>
      obtain ⟨E, k, vd, ld⟩ := p
      have hf := fetchRedex?_iff.mp hfr
      simp only [NI.step, hf, NI.redexStep]
      split
      · simp only [DProg.eval_bind, DProg.eval_ret, sOracle]
      · simp only [DProg.eval_ret]

theorem sRunD_eval (dq : Nat → Msg → Option Msg) (s : SSt Msg PKe SKe PKs SKs) (side : Bool) :
    ∀ (f : Nat) (c : LIOCfg), DProg.eval dq (sRunD ce sg codec ell B s side f c) =
      NI.run ell (sOracle ce sg codec B dq s side) f c
  | 0, _ => rfl
  | f + 1, c => by
      simp only [sRunD, NI.run]
      split
      · rfl
      · simp only [DProg.eval_bind, sStepD_eval, sRunD_eval dq s side f]

end Det

/-! ## The real step, deterministically -/

theorem realStep_eq {PK SK : Type} (cs : Cryptosystem Msg Msg Sig PK SK) (codec : Codec Msg Sig)
    (n : Nat) (ell : Label) (rc : Cfg Msg PK SK)
    (hns : ∀ E k v l, findRedex rc.cfg.term = some (E, .store (.val k) (.val (.labeled v l))) →
      (labelLeDec rc.cfg.lcur ell && labelLeDec rc.cfg.lcur l) = false) :
    realStep cs codec n ell rc =
      Dist.pure { rc with cfg := NI.step ell (fetchVal cs codec rc) rc.cfg } := by
  unfold realStep NI.step
  cases hf : findRedex rc.cfg.term with
  | none => rfl
  | some p =>
      obtain ⟨E, r⟩ := p
      simp only
      split
      · rename_i k v l
        simp [NI.redexStep, hns E k v l hf]
      · split <;> simp [NI.redexStep, *]
      · rename_i h1 h2
        have e : NI.redexStep ell (fetchVal cs codec rc) rc.cfg r =
            (pureStep ell rc.cfg r).map (·.1) := by
          unfold NI.redexStep; split <;> simp_all
        rw [e]
        cases hp : pureStep ell rc.cfg r with
        | none => simp
        | some p =>
            obtain ⟨c', α⟩ := p
            have := NI.pureStep_skip hp; subst this
            simp

theorem runUntilLow_eq {PK SK : Type} (cs : Cryptosystem Msg Msg Sig PK SK) (codec : Codec Msg Sig)
    (n : Nat) (ell : Label) : ∀ (fuel : Nat) (rc : Cfg Msg PK SK),
    Store.runUntilLow cs codec n ell fuel rc =
      Dist.pure { rc with cfg := NI.run ell (fetchVal cs codec rc) fuel rc.cfg }
  | 0, _ => rfl
  | fuel + 1, rc => by
      unfold Store.runUntilLow
      by_cases hl : labelLeDec rc.cfg.lcur ell = true
      · simp [NI.run, hl]
      · rw [if_neg hl, realStep_eq cs codec n ell rc (fun E k v l _ => by simp [hl]),
          Dist.bind_pure_left_dist, runUntilLow_eq cs codec n ell fuel]
        simp only [NI.run, if_neg hl]
        rfl

theorem storeOf_mem {PK : Type} (vk : Val) (c : Msg) (l : Label) : ∀ (h : Hist Msg PK)
    (acc : Option (Msg × Label)),
    h.foldl (fun acc i => match i with
      | .putBits b l k => if k = vk then some (b, l) else acc
      | _ => acc) acc = some (c, l) →
    acc = some (c, l) ∨ Interaction.putBits c l vk ∈ h
  | [], acc, h => Or.inl h
  | i :: rest, acc, h => by
      simp only [List.foldl_cons] at h
      rcases storeOf_mem vk c l rest _ h with h' | h'
      · cases i with
        | skip => exact Or.inl h'
        | putCK _ _ => exact Or.inl h'
        | putBits b0 l0 k0 =>
            simp only at h'
            split at h'
            · rename_i hk
              simp only [Option.some.injEq, Prod.mk.injEq] at h'
              obtain ⟨rfl, rfl⟩ := h'
              subst hk
              exact Or.inr (List.mem_cons_self _ _)
            · exact Or.inl h'
      · exact Or.inr (List.mem_cons_of_mem _ h')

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

/-! ## The invariant and one low step -/

section Low
variable [DecidableEq Msg] (ce : Cryptosystem Msg Msg Sig PKe SKe)
  (sg : Cryptosystem Msg Msg Sig PKs SKs) (codec : Codec Msg Sig) (n : Nat) (ell : Label)
  (adv : List Principal) (B : Nat) (b : Bool)

/-- **The simulation invariant** for world `b`: the real configuration
    is the side-`b` projection of the simulator state; the table and
    keys are correct; the two sides are low-equivalent, well-formed and
    reachable; stored labels are within the bound. -/
structure StRel (a0 a1 : LIOCfg) (fuel : Nat)
    (x : SSt Msg PKe SKe PKs SKs × Keys PKe SKe × List (Nat × Msg))
    (rc : Cfg Msg (PKe × PKs) (SKe × SKs)) : Prop where
  cfg : rc.cfg = if b then x.1.c1 else x.1.c0
  hist : rc.hist = x.1.hist
  vers : rc.versions = x.1.versions
  sck : x.1.sck = simCK adv rc.ck
  keys : x.2.1 = chalKeys adv rc.ck
  L : x.2.2 = x.1.tab.map (·.1)
  gen : KeysGen ce n rc.ck
  tab : TabOK ce b (chalKeys adv rc.ck) x.1.tab
  eq : NI.CfgEq ell x.1.c0 x.1.c1
  sp0 : NI.spineOK ell x.1.c0.term
  sp1 : NI.spineOK ell x.1.c1.term
  reach : Reach ell fuel a0 a1 x.1.c0 x.1.c1
  histB : ∀ m l vk, Interaction.putBits m l vk ∈ x.1.hist → l.C.length ≤ B

/-- The relation after the first step of a low step from `(c0, c1)`. -/
def MidR (c0 c1 : LIOCfg) (x : SSt Msg PKe SKe PKs SKs × Keys PKe SKe × List (Nat × Msg))
    (mid : Cfg Msg (PKe × PKs) (SKe × SKs)) : Prop :=
  mid.hist = x.1.hist ∧ mid.versions = x.1.versions ∧ x.1.sck = simCK adv mid.ck ∧
  x.2.1 = chalKeys adv mid.ck ∧ x.2.2 = x.1.tab.map (·.1) ∧ KeysGen ce n mid.ck ∧
  TabOK ce b (chalKeys adv mid.ck) x.1.tab ∧
  (∀ m l vk, Interaction.putBits m l vk ∈ x.1.hist → l.C.length ≤ B) ∧
  x.1.c0 = NI.step ell (sOracle ce sg codec B (decQ ce x.2.1 x.2.2) x.1 false) c0 ∧
  x.1.c1 = NI.step ell (sOracle ce sg codec B (decQ ce x.2.1 x.2.2) x.1 true) c1 ∧
  mid.cfg = NI.step ell (fetchVal (pairCS ce sg) codec mid) (if b then c1 else c0)

theorem runBoth_eval (fuel : Nat) (dq : Nat → Msg → Option Msg) (s : SSt Msg PKe SKe PKs SKs) :
    DProg.eval dq (runBoth ce sg codec ell B fuel s) =
      { s with c0 := NI.run ell (sOracle ce sg codec B dq s false) fuel s.c0,
               c1 := NI.run ell (sOracle ce sg codec B dq s true) fuel s.c1 } := by
  simp only [runBoth, DProg.eval_bind, DProg.eval_ret, sRunD_eval]

theorem stepBoth_eval (dq : Nat → Msg → Option Msg) (s : SSt Msg PKe SKe PKs SKs) :
    DProg.eval dq (stepBoth ce sg codec ell B s) =
      { s with c0 := NI.step ell (sOracle ce sg codec B dq s false) s.c0,
               c1 := NI.step ell (sOracle ce sg codec B dq s true) s.c1 } := by
  simp only [stepBoth, DProg.eval_bind, DProg.eval_ret, sStepD_eval]

/-- **Closing a low step.**  After the first step, running both sides
    until low re-establishes the invariant: the two sides are again
    low-equivalent (`NI.lowStep_equiv`, with `OracleEq` discharged by
    `sim_oracleEq`), and side `b` is the real run. -/
theorem close_step (a0 a1 : LIOCfg) (fuel : Nat) (hgood : Good ell fuel B a0 a1)
    (hlow : ∀ l : Label, confLe l.C ell.C → ∀ cl ∈ l.C, protectedCat adv cl = false)
    {c0 c1 : LIOCfg} (heq : NI.CfgEq ell c0 c1) (sp0 : NI.spineOK ell c0.term)
    (sp1 : NI.spineOK ell c1.term) (hreach : Reach ell fuel a0 a1 c0 c1)
    (x : SSt Msg PKe SKe PKs SKs × Keys PKe SKe × List (Nat × Msg))
    (mid : Cfg Msg (PKe × PKs) (SKe × SKs)) (hm : MidR ce sg codec n ell adv B b c0 c1 x mid) :
    StRel ce n ell adv B b a0 a1 fuel
      (DProg.eval (decQ ce x.2.1 x.2.2) (runBoth ce sg codec ell B fuel x.1), x.2.1, x.2.2)
      { mid with cfg := NI.run ell (fetchVal (pairCS ce sg) codec mid) fuel mid.cfg } := by
  obtain ⟨⟨d0, d1, hist, vers, sck, T⟩, keys, L⟩ := x
  obtain ⟨mcfg, mhist, mvers, mck⟩ := mid
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11⟩ := hm
  simp only at m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11
  subst m1 m2 m3 m4 m5
  generalize hF0 : sOracle ce sg codec B (decQ ce (chalKeys adv mck) (T.map (·.1)))
    ⟨d0, d1, mhist, mvers, simCK adv mck, T⟩ false = F0 at m9
  generalize hF1 : sOracle ce sg codec B (decQ ce (chalKeys adv mck) (T.map (·.1)))
    ⟨d0, d1, mhist, mvers, simCK adv mck, T⟩ true = F1 at m10
  have t0 : OracleTy F0 := by
    rw [← hF0]; exact fun k vd ld => sFetch_ty ce sg codec B _ _ _ k vd ld
  have t1 : OracleTy F1 := by
    rw [← hF1]; exact fun k vd ld => sFetch_ty ce sg codec B _ _ _ k vd ld
  have e01 : NI.OracleEq ell F0 F1 := by
    rw [← hF0, ← hF1]
    exact sim_oracleEq ce sg codec adv ell B hlow (decQ ce (chalKeys adv mck) (T.map (·.1)))
      ⟨d0, d1, mhist, mvers, simCK adv mck, T⟩ mck rfl
  obtain ⟨hT, term0, term1, -, -, ff0, ff1⟩ := hgood.h c0 c1 hreach F0 F1 t0 t1 e01
  obtain ⟨ce', s0', s1'⟩ := NI.lowStep_equiv e01 hT heq sp0 sp1 term0 term1
  have hr := Reach.step hreach F0 F1 t0 t1 e01
  rw [← m9, ← m10] at ce' hr
  rw [← m9] at s0'
  rw [← m10] at s1'
  -- side `b` agrees with the real fetch on flat keys
  have agree : ∀ k vd ld, NI.flat k = true →
      (if b then F1 else F0) k vd ld =
        fetchVal (pairCS ce sg) codec ⟨mcfg, mhist, mvers, mck⟩ k vd ld := by
    intro k vd ld hk
    have := sFetch_eq ce sg codec adv b B ⟨d0, d1, mhist, mvers, simCK adv mck, T⟩ mck rfl m7 k vd ld hk
      fun c l hst => m8 c l k (by
        rcases storeOf_mem k c l mhist none hst with h | h
        · cases h
        · exact h)
    rw [← hF0, ← hF1]
    cases b <;> exact this
  generalize fetchVal (pairCS ce sg) codec ⟨mcfg, mhist, mvers, mck⟩ = FV at agree m11 ⊢
  have key : ∀ (c : LIOCfg), (∀ i, i ≤ fuel → FlatFetch (NI.iter ell (if b then F1 else F0) i c)) →
      NI.run ell FV fuel (NI.step ell FV c) =
        NI.run ell (if b then F1 else F0) fuel (NI.step ell (if b then F1 else F0) c) := by
    intro c hff
    have hs : NI.step ell (if b then F1 else F0) c = NI.step ell FV c :=
      step_congr ell fun E k vd ld hf => agree k vd ld (hff 0 (Nat.zero_le _) E k vd ld hf)
    rw [← hs]
    exact (run_congr ell fuel _ fun i hi E k vd ld hf =>
      agree k vd ld (hff (i + 1) hi E k vd ld hf)).symm
  rw [runBoth_eval]
  dsimp only
  rw [hF0, hF1]
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, m6, m7, ce', s0', s1', hr, m8⟩
  show NI.run ell FV fuel mcfg = if b then NI.run ell F1 fuel d1 else NI.run ell F0 fuel d0
  rw [m11]
  cases b
  · show NI.run ell FV fuel (NI.step ell FV c0) = NI.run ell F0 fuel d0
    rw [m9]; exact key c0 ff0
  · show NI.run ell FV fuel (NI.step ell FV c1) = NI.run ell F1 fuel d1
    rw [m10]; exact key c1 ff1

/-- **The first step of a low step**: a store (coupled through
    `serialize_rel`), or one deterministic step of each side. -/
theorem first_rel (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hlenE : EncLenReg ce) (hS : ∀ sk m, Dist.totalWeight (sg.sign sk m) ≈ Frac.one)
    (hcorr : ∀ pk sk, (pk, sk) ∈ (ce.gen n).map Prod.fst → ∀ m c,
      c ∈ (ce.enc pk m).map Prod.fst → ce.dec sk c = m)
    (hhigh : ∀ l : Label, ¬ confLe l.C ell.C → ∃ cl ∈ l.C, protectedCat adv cl = true)
    (a0 a1 : LIOCfg) (fuel : Nat) (hgood : Good ell fuel B a0 a1)
    (hlenS : StoreLen ce codec ell fuel a0 a1)
    (c0 c1 : LIOCfg) (hist : Hist Msg (PKe × PKs)) (vers : Val → Nat)
    (ck : CK (PKe × PKs) (SKe × SKs)) (T : Tab Msg)
    (heq : NI.CfgEq ell c0 c1) (hreach : Reach ell fuel a0 a1 c0 c1) (hgen : KeysGen ce n ck)
    (htab : TabOK ce b (chalKeys adv ck) T)
    (hB : ∀ m l vk, Interaction.putBits m l vk ∈ hist → l.C.length ≤ B) :
    Rel (MidR ce sg codec n ell adv B b c0 c1)
      (runL ce n b (sFirst ce sg codec n ell adv B ⟨c0, c1, hist, vers, simCK adv ck, T⟩)
        (chalKeys adv ck) (T.map (·.1)))
      (realStep (pairCS ce sg) codec n ell ⟨if b then c1 else c0, hist, vers, ck⟩) := by
  have triv : OracleTy (fun _ vd _ => vd) := fun _ _ _ => rfl
  have trivE : NI.OracleEq ell (fun _ vd _ => vd) (fun _ vd _ => vd) := fun _ _ _ _ _ _ hv => hv
  obtain ⟨-, -, -, fs0, -, -, -⟩ := hgood.h c0 c1 hreach _ _ triv triv trivE
  by_cases hst : ∃ E0 k v0 l, findRedex c0.term = some (E0, .store (.val k) (.val (.labeled v0 l))) ∧
      (labelLeDec c0.lcur ell && labelLeDec c0.lcur l) = true
  · obtain ⟨E0, k, v0, l, hf0, hg0⟩ := hst
    obtain ⟨fk, fv, hsz⟩ := fs0 E0 k v0 l hf0 hg0
    obtain ⟨E1, k', v1, hf1, -, -, hkk, -, -, hvv, hgg⟩ := NI.store_redex_agree heq hf0
    have := hkk fk; subst this
    have hg1 : (labelLeDec c1.lcur ell && labelLeDec c1.lcur l) = true := by rw [← hgg]; exact hg0
    have hsF : sFirst ce sg codec n ell adv B ⟨c0, c1, hist, vers, simCK adv ck, T⟩ =
        (sSerialize ce sg codec n adv (simCK adv ck) T l (v0, k, vers k + 1)
            (v1, k, vers k + 1)).bind fun r =>
          .ret { c0 := ⟨c0.lcur, c0.lclr, plug E0 (.ret (.val .unit))⟩,
                 c1 := ⟨c1.lcur, c1.lclr, plug E1 (.ret (.val .unit))⟩,
                 hist := hist ++ r.2.2.1 ++ [.putBits r.1 l k],
                 versions := fun k' => if k' = k then vers k + 1 else vers k',
                 sck := r.2.1, tab := r.2.2.2 } := by
      simp only [sFirst, storeRedex?_iff.mpr hf0, storeRedex?_iff.mpr hf1]
      rw [if_pos ⟨hg0, hsz⟩]; rfl
    have hreal : realStep (pairCS ce sg) codec n ell ⟨if b then c1 else c0, hist, vers, ck⟩ =
        Dist.bind (Store.serialize (pairCS ce sg) codec n ck l
            (if b then (v1, k, vers k + 1) else (v0, k, vers k + 1))) fun r =>
          Dist.pure { cfg := ⟨(if b then c1 else c0).lcur, (if b then c1 else c0).lclr,
                        plug (if b then E1 else E0) (.ret (.val .unit))⟩,
                      hist := hist ++ r.2.2 ++ [.putBits r.1 l k],
                      versions := fun k' => if k' = k then vers k + 1 else vers k',
                      ck := r.2.1 } := by
      cases b
      · exact NI.realStep_store (pairCS ce sg) codec n ell ⟨c0, hist, vers, ck⟩ hf0 hg0
      · exact NI.realStep_store (pairCS ce sg) codec n ell ⟨c1, hist, vers, ck⟩ hf1 hg1
    rw [hsF, hreal, runL_bind]
    have hx : (v0, k, vers k + 1) = (v1, k, vers k + 1) ∨
        ∃ cl ∈ l.C, protectedCat adv cl = true := by
      by_cases hC : confLe l.C ell.C
      · left; rw [hvv hC fv]
      · right; exact hhigh l hC
    have hlenB : (v0, k, vers k + 1) ≠ (v1, k, vers k + 1) → ∀ s0 s1 : List Sig,
        s0.length = s1.length → ce.len (codec.bundle (codec.encode (v0, k, vers k + 1)) s0) =
          ce.len (codec.bundle (codec.encode (v1, k, vers k + 1)) s1) := fun hne s0 s1 hs =>
      hlenS c0 c1 hreach heq E0 E1 k v0 v1 l hf0 hf1 hg0
        (fun hC => hne (by rw [hvv hC fv])) _ s0 s1 hs
    refine Rel.bind (serialize_rel ce sg codec n adv b hE hlenE hS hcorr ck T l _ _ hgen htab hx
      hlenB) fun x y hxy => ?_
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hxy
    show Rel _ (Dist.pure _) (Dist.pure _)
    refine Rel.pure ⟨?_, rfl, a2, a4, a5, a6, a7, ?_, ?_, ?_, ?_⟩
    · show hist ++ y.2.2 ++ [Interaction.putBits y.1 l k] =
        hist ++ x.1.2.2.1 ++ [Interaction.putBits x.1.1 l k]
      rw [a1, a3]
    · intro m l' vk hm
      have hm' : Interaction.putBits m l' vk ∈
          hist ++ x.1.2.2.1 ++ [Interaction.putBits x.1.1 l k] := hm
      rcases List.mem_append.mp hm' with hm' | hm'
      · rcases List.mem_append.mp hm' with hm' | hm'
        · exact hB m l' vk hm'
        · rw [a3] at hm'; exact absurd hm' (a8 m l' vk)
      · simp only [List.mem_singleton, Interaction.putBits.injEq] at hm'
        obtain ⟨-, rfl, -⟩ := hm'
        omega
    · exact (step_store ell _ hf0 hg0).symm
    · exact (step_store ell _ hf1 hg1).symm
    · cases b
      · exact (step_store ell _ hf0 hg0).symm
      · exact (step_store ell _ hf1 hg1).symm
  · have hns0 : ∀ E k v l, findRedex c0.term = some (E, .store (.val k) (.val (.labeled v l))) →
        (labelLeDec c0.lcur ell && labelLeDec c0.lcur l) = false := fun E k v l hf => by
      cases hg : (labelLeDec c0.lcur ell && labelLeDec c0.lcur l) with
      | false => rfl
      | true => exact absurd ⟨E, k, v, l, hf, hg⟩ hst
    have hns1 : ∀ E k v l, findRedex c1.term = some (E, .store (.val k) (.val (.labeled v l))) →
        (labelLeDec c1.lcur ell && labelLeDec c1.lcur l) = false := by
      intro E k v l hf
      obtain ⟨E0, k0, v0, hf0⟩ := store_redex_back heq hf
      obtain ⟨E1, k', v1, hf1, -, -, -, -, -, -, hgg⟩ := NI.store_redex_agree heq hf0
      rw [← hgg]; exact hns0 E0 k0 v0 l hf0
    have hsF : sFirst ce sg codec n ell adv B ⟨c0, c1, hist, vers, simCK adv ck, T⟩ =
        (stepBoth ce sg codec ell B ⟨c0, c1, hist, vers, simCK adv ck, T⟩).lift := by
      unfold sFirst
      split
      · rename_i E0 k v0 l hs
        have hf0 := storeRedex?_iff.mp hs
        rw [if_neg (fun h => by
          have h1 := h.1
          rw [hns0 E0 k v0 l hf0] at h1; cases h1)]
      · rfl
    have hreal : realStep (pairCS ce sg) codec n ell ⟨if b then c1 else c0, hist, vers, ck⟩ = _ :=
      realStep_eq (pairCS ce sg) codec n ell ⟨if b then c1 else c0, hist, vers, ck⟩ (by
        cases b
        · exact hns0
        · exact hns1)
    rw [hsF, DProg.runL_lift, stepBoth_eval, hreal]
    refine Rel.pure ⟨rfl, rfl, rfl, rfl, rfl, hgen, htab, hB, rfl, rfl, ?_⟩
    cases b <;> rfl

/-- **One low step.**  The simulator's low step is coupled with
    `Store.lowStep` and preserves the invariant. -/
theorem sLow_rel (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hlenE : EncLenReg ce) (hS : ∀ sk m, Dist.totalWeight (sg.sign sk m) ≈ Frac.one)
    (hcorr : ∀ pk sk, (pk, sk) ∈ (ce.gen n).map Prod.fst → ∀ m c,
      c ∈ (ce.enc pk m).map Prod.fst → ce.dec sk c = m)
    (hlow : ∀ l : Label, confLe l.C ell.C → ∀ cl ∈ l.C, protectedCat adv cl = false)
    (hhigh : ∀ l : Label, ¬ confLe l.C ell.C → ∃ cl ∈ l.C, protectedCat adv cl = true)
    (a0 a1 : LIOCfg) (fuel : Nat) (hgood : Good ell fuel B a0 a1)
    (hlenS : StoreLen ce codec ell fuel a0 a1)
    (S : List (Clause × (SKe × SKs)) → Strategy Msg (PKe × PKs))
    (hSB : ∀ keys h ext, ext ∈ (S keys h).map Prod.fst →
      ∀ m l vk, Interaction.putBits m l vk ∈ ext → l.C.length ≤ B)
    (x : SSt Msg PKe SKe PKs SKs × Keys PKe SKe × List (Nat × Msg))
    (rc : Cfg Msg (PKe × PKs) (SKe × SKs)) (hx : StRel ce n ell adv B b a0 a1 fuel x rc) :
    Rel (StRel ce n ell adv B b a0 a1 fuel)
      (runL ce n b (sLow ce sg codec n ell adv B S fuel x.1) x.2.1 x.2.2)
      (lowStep (pairCS ce sg) codec n ell adv S fuel rc) := by
  obtain ⟨⟨c0, c1, hist, vers, sck, T⟩, keys, L⟩ := x
  obtain ⟨cfg, rhist, rvers, ck⟩ := rc
  obtain ⟨hcfg, hhist, hvers, hsck, hkeys, hL, hgen, htab, heq, sp0, sp1, hreach, hB⟩ := hx
  simp only at hcfg hhist hvers hsck hkeys hL hgen htab heq sp0 sp1 hreach hB
  subst hcfg hhist hvers hsck hkeys hL
  unfold sLow lowStep
  simp only [runL]
  rw [show sAdvKeys (simCK adv ck) = advKeys adv ck from sAdvKeys_simCK adv ck 0]
  refine Rel.same _ fun ext hext => ?_
  have hB' : ∀ m l vk, Interaction.putBits m l vk ∈ rhist ++ ext → l.C.length ≤ B := by
    intro m l vk hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hB m l vk hm
    · exact hSB _ _ ext hext m l vk hm
  rw [runL_bind]
  have hrun : Store.runUntilLow (pairCS ce sg) codec n ell fuel = fun mid =>
      Dist.pure { mid with cfg := NI.run ell (fetchVal (pairCS ce sg) codec mid) fuel mid.cfg } :=
    funext (runUntilLow_eq (pairCS ce sg) codec n ell fuel)
  rw [hrun]
  refine Rel.bind (first_rel ce sg codec n ell adv B b hE hlenE hS hcorr hhigh a0 a1 fuel hgood hlenS c0 c1
    (rhist ++ ext) rvers ck T heq hreach hgen htab hB') fun x mid hm => ?_
  rw [DProg.runL_lift]
  exact Rel.pure (close_step ce sg codec n ell adv B b a0 a1 fuel hgood hlow heq sp0 sp1 hreach x mid hm)

/-- **`j` low steps.** -/
theorem sStepJ_rel (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hlenE : EncLenReg ce) (hS : ∀ sk m, Dist.totalWeight (sg.sign sk m) ≈ Frac.one)
    (hcorr : ∀ pk sk, (pk, sk) ∈ (ce.gen n).map Prod.fst → ∀ m c,
      c ∈ (ce.enc pk m).map Prod.fst → ce.dec sk c = m)
    (hlow : ∀ l : Label, confLe l.C ell.C → ∀ cl ∈ l.C, protectedCat adv cl = false)
    (hhigh : ∀ l : Label, ¬ confLe l.C ell.C → ∃ cl ∈ l.C, protectedCat adv cl = true)
    (a0 a1 : LIOCfg) (fuel : Nat) (hgood : Good ell fuel B a0 a1)
    (hlenS : StoreLen ce codec ell fuel a0 a1)
    (S : List (Clause × (SKe × SKs)) → Strategy Msg (PKe × PKs))
    (hSB : ∀ keys h ext, ext ∈ (S keys h).map Prod.fst →
      ∀ m l vk, Interaction.putBits m l vk ∈ ext → l.C.length ≤ B) :
    ∀ (j : Nat) (x : SSt Msg PKe SKe PKs SKs × Keys PKe SKe × List (Nat × Msg))
      (rc : Cfg Msg (PKe × PKs) (SKe × SKs)), StRel ce n ell adv B b a0 a1 fuel x rc →
      Rel (StRel ce n ell adv B b a0 a1 fuel)
        (runL ce n b (sStepJ ce sg codec n ell adv B S fuel j x.1) x.2.1 x.2.2)
        (stepJ (pairCS ce sg) codec n ell adv S fuel j rc)
  | 0, x, rc, hx => Rel.pure hx
  | j + 1, x, rc, hx => by
      simp only [sStepJ, stepJ, runL_bind]
      exact Rel.bind (sLow_rel ce sg codec n ell adv B b hE hlenE hS hcorr hlow hhigh a0 a1 fuel
        hgood hlenS S hSB x rc hx) fun x' rc' hx' =>
          sStepJ_rel hE hlenE hS hcorr hlow hhigh a0 a1 fuel hgood hlenS S hSB j x' rc' hx'

end Low

end Sim
