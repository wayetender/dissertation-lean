import KSimProof

/-! # One low step of the simulator `simK`

`KRel` is the invariant relating the simulator state (with its lazy
LR-CCA state) to the configuration and key-module state of the ideal
experiment of world `b`; `kLow_rel` shows that one low step of the
simulator is coupled with one `lowStep` against the ideal key module
and preserves the invariant, spending at most `B * |P'|` of the ideal
module's budget of fake wrappings; `kStepJ_rel` iterates.

* `realStep_store`, `run_realStep`, `run_runUntilLow`: against the
  ideal key module, a step that is not a store is the deterministic
  `NI.step` with the oracle `fetchVal`;
* `FlatDef`, `GoodD`: fetch defaults are flat.  (The type check of
  `fetch` is structural in this model, so the simulator answers a
  fetch with a non-flat default by the default; see `kFetch`.)
* `k_close`, `kFirst_rel`: the two halves of a low step, as in
  `SimStep.lean`; the lock-step noninterference argument
  (`NI.lowStep_equiv`), `Sim.Good`, `Sim.Reach` and `Sim.StoreLen` are
  reused unchanged. -/

namespace KStore
open OP GP CCA

variable {Msg Sig PKe SKe PKs SKs : Type}

/-! ## A step against the ideal key module, deterministically -/

section RealStep
variable {PK SK : Type} [DecidableEq Msg] (ks : KS Msg Sig PK SK)
  (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK) (codec : Codec Msg Sig)
  (pv : PubView PK) (n : Nat) (P0 P' : Keystore PK SK) (m0 : Msg) (ell : Label)

/-- A store redex passing its guard serializes `(v, k, version)`. -/
theorem realStep_store {rc : Cfg Msg Sig PK} {E : ECtx} {k v : Val} {l : Label}
    (hf : findRedex rc.cfg.term = some (E, .store (.val k) (.val (.labeled v l))))
    (hg : (labelLeDec rc.cfg.lcur ell && labelLeDec rc.cfg.lcur l) = true) :
    realStep ks cs kc codec pv ell rc =
      (serialize ks cs kc codec pv rc.log rc.hist l (v, k, rc.versions k + 1)).bind fun r =>
        .ret { cfg := ⟨rc.cfg.lcur, rc.cfg.lclr, plug E (.ret (.val .unit))⟩,
               hist := rc.hist ++ r.2.2 ++ [.putBits r.1 l k],
               versions := fun k' => if k' = k then rc.versions k + 1 else rc.versions k',
               log := r.2.1, frozen := rc.frozen } := by
  simp only [realStep, nextAction, hf, hg]

/-- `nextAction` and `NI.step` agree. -/
theorem nextAction_step (c : LIOCfg) :
    (∀ c', nextAction ell c = .cfg c' → ∀ F, NI.step ell F c = c') ∧
    (∀ E k v l, nextAction ell c = .store E k v l →
      findRedex c.term = some (E, .store (.val k) (.val (.labeled v l))) ∧
      (labelLeDec c.lcur ell && labelLeDec c.lcur l) = true) ∧
    (∀ E k vd ld, nextAction ell c = .fetch E k vd ld → ∀ F, NI.step ell F c =
      ⟨c.lcur, c.lclr, plug E (.ret (.val (.labeled (F k vd ld) ld)))⟩) := by
  unfold nextAction NI.step
  cases hf : findRedex c.term with
  | none =>
      exact ⟨fun c' h _ => (by cases h; rfl), fun _ _ _ _ h => (by cases h),
        fun _ _ _ _ h => by cases h⟩
  | some p =>
      obtain ⟨E, r⟩ := p
      simp only
      split
      · rename_i k v l
        split
        · rename_i hg
          exact ⟨fun c' h => (by cases h), fun _ _ _ _ h => (by cases h; exact ⟨rfl, hg⟩),
            fun _ _ _ _ h => by cases h⟩
        · rename_i hg
          exact ⟨fun c' h F => (by cases h; simp [NI.redexStep, hg]), fun _ _ _ _ h => (by cases h),
            fun _ _ _ _ h => by cases h⟩
      · rename_i k vd ld
        split
        · rename_i hg
          exact ⟨fun c' h => (by cases h), fun _ _ _ _ h => (by cases h),
            fun _ _ _ _ h F => by cases h; simp [NI.redexStep, hg]⟩
        · rename_i hg
          exact ⟨fun c' h F => (by cases h; simp [NI.redexStep, hg]), fun _ _ _ _ h => (by cases h),
            fun _ _ _ _ h => by cases h⟩
      · rename_i h1 h2
        have e : ∀ F, NI.redexStep ell F c r = (pureStep ell c r).map (·.1) := by
          intro F; unfold NI.redexStep; split <;> simp_all
        simp only [e]
        cases hp : pureStep ell c r with
        | none =>
            exact ⟨fun c' h _ => (by cases h; rfl), fun _ _ _ _ h => (by cases h),
              fun _ _ _ _ h => by cases h⟩
        | some p =>
            obtain ⟨c', α⟩ := p
            have := NI.pureStep_skip hp; subst this
            exact ⟨fun c' h _ => (by cases h; rfl), fun _ _ _ _ h => (by cases h),
              fun _ _ _ _ h => by cases h⟩

/-- A step that is not a store, against the ideal key module, is
    `NI.step` with the oracle `fetchVal`. -/
theorem run_realStep (rc : Cfg Msg Sig PK) (st : IState Msg PK SK)
    (hns : ∀ E k v l, findRedex rc.cfg.term = some (E, .store (.val k) (.val (.labeled v l))) →
      (labelLeDec rc.cfg.lcur ell && labelLeDec rc.cfg.lcur l) = false) :
    run (hIdeal cs kc n P0 P' m0) (realStep ks cs kc codec pv ell rc) st =
      Dist.pure ({ rc with cfg := NI.step ell (fetchVal ks cs codec (tblDec cs st.1) rc) rc.cfg },
        st) := by
  obtain ⟨h1, h2, h3⟩ := nextAction_step ell rc.cfg
  unfold realStep
  cases ha : nextAction ell rc.cfg with
  | cfg c => rw [h1 c ha]; rfl
  | store E k v l =>
      obtain ⟨hf, hg⟩ := h2 E k v l ha
      rw [hns E k v l hf] at hg; cases hg
  | fetch E k vd ld =>
      simp only [run_ask, run_ret, hIdeal, Dist.bind_pure_left_dist]
      rw [h3 E k vd ld ha]

/-- Running until low, against the ideal key module, is `NI.run`. -/
theorem run_runUntilLow : ∀ (fuel : Nat) (rc : Cfg Msg Sig PK) (st : IState Msg PK SK),
    run (hIdeal cs kc n P0 P' m0) (runUntilLow ks cs kc codec pv ell fuel rc) st =
      Dist.pure
        ({ rc with cfg := NI.run ell (fetchVal ks cs codec (tblDec cs st.1) rc) fuel rc.cfg }, st)
  | 0, _, _ => rfl
  | fuel + 1, rc, st => by
      unfold runUntilLow
      by_cases hl : labelLeDec rc.cfg.lcur ell = true
      · simp [NI.run, hl, run_ret]
      · rw [if_neg hl, run_bind, run_realStep ks cs kc codec pv n P0 P' m0 ell rc st
          (fun E k v l _ => by simp [hl]), Dist.bind_pure_left_dist,
          run_runUntilLow fuel]
        simp only [NI.run, if_neg hl]
        rfl

end RealStep

theorem storeOf_mem {PK : Type} (vk : Val) (c : Msg) (l : Label) : ∀ (h : Hist Msg Sig PK)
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
        | putCK _ _ _ _ => exact Or.inl h'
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

/-! ## Flat fetch defaults -/

/-- A fetch redex has a flat default. -/
def FlatDef (c : LIOCfg) : Prop :=
  ∀ E k vd ld, findRedex c.term = some (E, .fetch (.val k) (.val (.labeled vd ld))) →
    NI.flat vd = true

/-- **Flat fetch defaults** along every run from `a0` / `a1` (Clio's
    ground-value typing of `fetch`; with `Sim.Good`, the hypothesis on
    the program in this model): at every reachable pair of
    configurations and for all type-respecting, `≈ℓ`-agreeing fetch
    oracles, every fetch redex of the next low step has a flat default. -/
structure GoodD (ell : Label) (fuel : Nat) (a0 a1 : LIOCfg) : Prop where
  h : ∀ c0 c1, Sim.Reach ell fuel a0 a1 c0 c1 → ∀ F0 F1 : NI.Oracle, Sim.OracleTy F0 →
    Sim.OracleTy F1 → NI.OracleEq ell F0 F1 →
      (∀ i, i ≤ fuel → FlatDef (NI.iter ell F0 i c0)) ∧
      (∀ i, i ≤ fuel → FlatDef (NI.iter ell F1 i c1))

/-! ## The invariant and one low step -/

section Low
variable [DecidableEq Msg] [Inhabited SKe] [Inhabited SKs] (ce : Cryptosystem Msg Msg Sig PKe SKe)
  (sg : Cryptosystem Msg Msg Sig PKs SKs) (kc : KCodec Msg (PKe × PKs) (SKe × SKs))
  (codec : Codec Msg Sig) (n : Nat) (P0 P' : Keystore (PKe × PKs) (SKe × SKs)) (m0 : Msg)
  (ell : Label) (B : Nat) (b : Bool)

/-- The fetch oracle of one side of the simulator, as a function. -/
def kOracle (dq : Nat → Msg → Option Msg) (s : KSt Msg Sig PKe SKe PKs SKs) (side : Bool) :
    NI.Oracle :=
  fun k vd ld => DProg.eval dq (kFetch ce sg kc codec P0 P' B s side k vd ld)

theorem kStepBoth_eval (dq : Nat → Msg → Option Msg) (s : KSt Msg Sig PKe SKe PKs SKs) :
    DProg.eval dq (kStepBoth ce sg kc codec P0 P' ell B s) =
      { s with c0 := NI.step ell (kOracle ce sg kc codec P0 P' B dq s false) s.c0,
               c1 := NI.step ell (kOracle ce sg kc codec P0 P' B dq s true) s.c1 } := by
  simp only [kStepBoth, DProg.eval_bind, DProg.eval_ret, gStepD_eval]; rfl

theorem kRunBoth_eval (fuel : Nat) (dq : Nat → Msg → Option Msg)
    (s : KSt Msg Sig PKe SKe PKs SKs) :
    DProg.eval dq (kRunBoth ce sg kc codec P0 P' ell B fuel s) =
      { s with c0 := NI.run ell (kOracle ce sg kc codec P0 P' B dq s false) fuel s.c0,
               c1 := NI.run ell (kOracle ce sg kc codec P0 P' B dq s true) fuel s.c1 } := by
  simp only [kRunBoth, DProg.eval_bind, DProg.eval_ret, gRunD_eval]; rfl

/-- **The simulation invariant** for world `b`: the ideal configuration
    is the side-`b` projection of the simulator state; key table,
    signed messages, log and LR table are correct; the two sides are
    low-equivalent, well-formed and reachable; stored labels are within
    the bound; and at least `W` fake wrappings remain. -/
structure KRel (a0 a1 : LIOCfg) (fuel W : Nat)
    (x : KSt Msg Sig PKe SKe PKs SKs × Keys PKe SKe × List (Nat × Msg))
    (y : Cfg Msg Sig (PKe × PKs) × IState Msg (PKe × PKs) (SKe × SKs)) : Prop where
  cfg : y.1.cfg = if b then x.1.c1 else x.1.c0
  hist : y.1.hist = x.1.hist
  vers : y.1.versions = x.1.versions
  log : y.1.log = x.1.log
  frozen : y.1.frozen = x.1.frozen
  mod : MRel ce n P0 (x.1.sck, x.1.signed) x.2.1 y.2
  L : x.2.2 = x.1.tab.map (·.1)
  tab : Sim.TabOK ce b (Sim.chalKeys (domPrins P0) y.2.1) x.1.tab
  logOK : LogOK kc y.2.1 y.1.log
  eq : NI.CfgEq ell x.1.c0 x.1.c1
  sp0 : NI.spineOK ell x.1.c0.term
  sp1 : NI.spineOK ell x.1.c1.term
  reach : Sim.Reach ell fuel a0 a1 x.1.c0 x.1.c1
  histB : ∀ m l vk, Interaction.putBits m l vk ∈ y.1.hist → l.C.length ≤ B
  budget : W ≤ y.2.2.2

/-- The relation after the first step of a low step from `(c0, c1)`. -/
def KMid (c0 c1 : LIOCfg) (W : Nat)
    (x : KSt Msg Sig PKe SKe PKs SKs × Keys PKe SKe × List (Nat × Msg))
    (y : Cfg Msg Sig (PKe × PKs) × IState Msg (PKe × PKs) (SKe × SKs)) : Prop :=
  y.1.hist = x.1.hist ∧ y.1.versions = x.1.versions ∧ y.1.log = x.1.log ∧
  y.1.frozen = x.1.frozen ∧ MRel ce n P0 (x.1.sck, x.1.signed) x.2.1 y.2 ∧
  x.2.2 = x.1.tab.map (·.1) ∧ Sim.TabOK ce b (Sim.chalKeys (domPrins P0) y.2.1) x.1.tab ∧
  LogOK kc y.2.1 y.1.log ∧
  (∀ m l vk, Interaction.putBits m l vk ∈ y.1.hist → l.C.length ≤ B) ∧ W ≤ y.2.2.2 ∧
  x.1.c0 = NI.step ell (kOracle ce sg kc codec P0 P' B (decQ ce x.2.1 x.2.2) x.1 false) c0 ∧
  x.1.c1 = NI.step ell (kOracle ce sg kc codec P0 P' B (decQ ce x.2.1 x.2.2) x.1 true) c1 ∧
  y.1.cfg = NI.step ell (fetchVal (ksI ce sg kc P0 P') (pairCS ce sg) codec
    (tblDec (pairCS ce sg) y.2.1) y.1) (if b then c1 else c0)

/-- **Closing a low step.**  After the first step, running both sides
    until low re-establishes the invariant. -/
theorem k_close (a0 a1 : LIOCfg) (fuel : Nat) (hgood : Sim.Good ell fuel B a0 a1)
    (hgd : GoodD ell fuel a0 a1)
    (hlow : ∀ l : Label, confLe l.C ell.C → ∀ cl ∈ l.C, protectedCat (domPrins P0) cl = false)
    {c0 c1 : LIOCfg} (heq : NI.CfgEq ell c0 c1) (sp0 : NI.spineOK ell c0.term)
    (sp1 : NI.spineOK ell c1.term) (hreach : Sim.Reach ell fuel a0 a1 c0 c1) (W : Nat)
    (x : KSt Msg Sig PKe SKe PKs SKs × Keys PKe SKe × List (Nat × Msg))
    (y : Cfg Msg Sig (PKe × PKs) × IState Msg (PKe × PKs) (SKe × SKs))
    (hm : KMid ce sg kc codec n P0 P' ell B b c0 c1 W x y) :
    KRel ce kc n P0 ell B b a0 a1 fuel W
      (DProg.eval (decQ ce x.2.1 x.2.2) (kRunBoth ce sg kc codec P0 P' ell B fuel x.1), x.2.1, x.2.2)
      ({ y.1 with cfg := NI.run ell (fetchVal (ksI ce sg kc P0 P') (pairCS ce sg) codec
          (tblDec (pairCS ce sg) y.2.1) y.1) fuel y.1.cfg }, y.2) := by
  obtain ⟨⟨d0, d1, xh, xv, xl, xf, sck, signed, T⟩, keys, L⟩ := x
  obtain ⟨⟨mcfg, hist, vers, log, frz⟩, st⟩ := y
  obtain ⟨m1, m2, m3, m4, hM, m5, m7, hLog, m8, hW, m9, m10, m11⟩ := hm
  simp only at m1 m2 m3 m4 hM m5 m7 hLog m8 hW m9 m10 m11
  subst m1 m2 m3 m4 m5
  have hsck : sck = Sim.simCK (domPrins P0) st.1 := hM.sck
  have hkeys : keys = Sim.chalKeys (domPrins P0) st.1 := hM.keys
  generalize hF0 : kOracle ce sg kc codec P0 P' B (decQ ce keys (T.map (·.1)))
    ⟨d0, d1, hist, vers, log, frz, sck, signed, T⟩ false = F0 at m9
  generalize hF1 : kOracle ce sg kc codec P0 P' B (decQ ce keys (T.map (·.1)))
    ⟨d0, d1, hist, vers, log, frz, sck, signed, T⟩ true = F1 at m10
  have t0 : Sim.OracleTy F0 := by
    rw [← hF0]; exact fun k vd ld => kFetch_ty ce sg kc codec P0 P' B _ _ _ k vd ld
  have t1 : Sim.OracleTy F1 := by
    rw [← hF1]; exact fun k vd ld => kFetch_ty ce sg kc codec P0 P' B _ _ _ k vd ld
  have e01 : NI.OracleEq ell F0 F1 := by
    rw [← hF0, ← hF1]
    exact k_oracleEq ce sg kc codec P0 P' ell B hlow (decQ ce keys (T.map (·.1)))
      ⟨d0, d1, hist, vers, log, frz, sck, signed, T⟩ st.1 hsck hLog
  obtain ⟨hT, term0, term1, -, -, ff0, ff1⟩ := hgood.h c0 c1 hreach F0 F1 t0 t1 e01
  obtain ⟨fd0, fd1⟩ := hgd.h c0 c1 hreach F0 F1 t0 t1 e01
  obtain ⟨ce', s0', s1'⟩ := NI.lowStep_equiv e01 hT heq sp0 sp1 term0 term1
  have hr := Sim.Reach.step hreach F0 F1 t0 t1 e01
  rw [← m9, ← m10] at ce' hr
  rw [← m9] at s0'
  rw [← m10] at s1'
  -- side `b` agrees with the ideal fetch on flat keys and defaults
  have agree : ∀ k vd ld, NI.flat k = true → NI.flat vd = true →
      (if b then F1 else F0) k vd ld =
        fetchVal (ksI ce sg kc P0 P') (pairCS ce sg) codec (tblDec (pairCS ce sg) st.1)
          ⟨mcfg, hist, vers, log, frz⟩ k vd ld := by
    intro k vd ld hk hvd
    have := kFetch_eq ce sg kc codec P0 P' b B ⟨d0, d1, hist, vers, log, frz, sck, signed, T⟩ st.1
      hsck hLog m7 k vd ld hk hvd (fun c l hst => m8 c l k (by
        rcases storeOf_mem k c l hist none hst with h | h
        · cases h
        · exact h)) mcfg
    rw [← hF0, ← hF1, ← this, hkeys]
    cases b <;> rfl
  generalize fetchVal (ksI ce sg kc P0 P') (pairCS ce sg) codec (tblDec (pairCS ce sg) st.1)
    ⟨mcfg, hist, vers, log, frz⟩ = FV at agree m11 ⊢
  have key : ∀ (c : LIOCfg),
      (∀ i, i ≤ fuel → Sim.FlatFetch (NI.iter ell (if b then F1 else F0) i c)) →
      (∀ i, i ≤ fuel → FlatDef (NI.iter ell (if b then F1 else F0) i c)) →
      NI.run ell FV fuel (NI.step ell FV c) =
        NI.run ell (if b then F1 else F0) fuel (NI.step ell (if b then F1 else F0) c) := by
    intro c hff hfd
    have hs : NI.step ell (if b then F1 else F0) c = NI.step ell FV c :=
      Sim.step_congr ell fun E k vd ld hf =>
        agree k vd ld (hff 0 (Nat.zero_le _) E k vd ld hf) (hfd 0 (Nat.zero_le _) E k vd ld hf)
    rw [← hs]
    exact (Sim.run_congr ell fuel _ fun i hi E k vd ld hf =>
      agree k vd ld (hff (i + 1) hi E k vd ld hf) (hfd (i + 1) hi E k vd ld hf)).symm
  rw [kRunBoth_eval]
  dsimp only
  rw [hF0, hF1]
  refine ⟨?_, rfl, rfl, rfl, rfl, hM, rfl, m7, hLog, ce', s0', s1', hr, m8, hW⟩
  show NI.run ell FV fuel mcfg = if b then NI.run ell F1 fuel d1 else NI.run ell F0 fuel d0
  rw [m11]
  cases b
  · show NI.run ell FV fuel (NI.step ell FV c0) = NI.run ell F0 fuel d0
    rw [m9]; exact key c0 ff0 fd0
  · show NI.run ell FV fuel (NI.step ell FV c1) = NI.run ell F1 fuel d1
    rw [m10]; exact key c1 ff1 fd1

/-- **The first step of a low step**: a store (coupled through
    `kSerialize_rel`, spending at most `B * |P'|` fake wrappings), or
    one deterministic step of each side. -/
theorem kFirst_rel (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hlenE : Sim.EncLenReg ce) (hS : ∀ sk m, Dist.totalWeight (sg.sign sk m) ≈ Frac.one)
    (hcorr : ∀ pk sk, (pk, sk) ∈ (ce.gen n).map Prod.fst → ∀ m c,
      c ∈ (ce.enc pk m).map Prod.fst → ce.dec sk c = m)
    (hhigh : ∀ l : Label, ¬ confLe l.C ell.C →
      ∃ cl ∈ l.C, protectedCat (domPrins P0) cl = true)
    (a0 a1 : LIOCfg) (fuel : Nat) (hgood : Sim.Good ell fuel B a0 a1)
    (hlenS : Sim.StoreLen ce codec ell fuel a0 a1)
    (c0 c1 : LIOCfg) (hist : Hist Msg Sig (PKe × PKs)) (vers : Val → Nat) (log : Log Msg)
    (frz : Bool) (sck : Sim.SCK PKe SKe PKs SKs) (signed : List Msg) (T : Sim.Tab Msg)
    (keys : Keys PKe SKe) (st : IState Msg (PKe × PKs) (SKe × SKs)) (W : Nat)
    (heq : NI.CfgEq ell c0 c1) (hreach : Sim.Reach ell fuel a0 a1 c0 c1)
    (hM : MRel ce n P0 (sck, signed) keys st) (hLog : LogOK kc st.1 log)
    (htab : Sim.TabOK ce b (Sim.chalKeys (domPrins P0) st.1) T)
    (hB : ∀ m l vk, Interaction.putBits m l vk ∈ hist → l.C.length ≤ B)
    (hW : W + B * P'.length ≤ st.2.2) :
    Rel (KMid ce sg kc codec n P0 P' ell B b c0 c1 W)
      (runL ce n b (kFirst ce sg kc codec n P0 P' m0 ell B
        ⟨c0, c1, hist, vers, log, frz, sck, signed, T⟩) keys (T.map (·.1)))
      (run (hIdeal (pairCS ce sg) kc n P0 P' m0)
        (realStep (ksI ce sg kc P0 P') (pairCS ce sg) kc codec (pubView (P0 ++ P')) ell
          ⟨if b then c1 else c0, hist, vers, log, frz⟩) st) := by
  have triv : Sim.OracleTy (fun _ vd _ => vd) := fun _ _ _ => rfl
  have trivE : NI.OracleEq ell (fun _ vd _ => vd) (fun _ vd _ => vd) := fun _ _ _ _ _ _ hv => hv
  obtain ⟨-, -, -, fs0, -, -, -⟩ := hgood.h c0 c1 hreach _ _ triv triv trivE
  by_cases hst : ∃ E0 k v0 l,
      findRedex c0.term = some (E0, .store (.val k) (.val (.labeled v0 l))) ∧
      (labelLeDec c0.lcur ell && labelLeDec c0.lcur l) = true
  · obtain ⟨E0, k, v0, l, hf0, hg0⟩ := hst
    obtain ⟨fk, fv, hsz⟩ := fs0 E0 k v0 l hf0 hg0
    obtain ⟨E1, k', v1, hf1, -, -, hkk, -, -, hvv, hgg⟩ := NI.store_redex_agree heq hf0
    have := hkk fk; subst this
    have hg1 : (labelLeDec c1.lcur ell && labelLeDec c1.lcur l) = true := by rw [← hgg]; exact hg0
    have hsF : kFirst ce sg kc codec n P0 P' m0 ell B
          ⟨c0, c1, hist, vers, log, frz, sck, signed, T⟩ =
        (kSerialize ce sg kc codec n P0 P' m0 (sck, signed) T log hist l (v0, k, vers k + 1)
            (v1, k, vers k + 1)).bind fun r =>
          .ret { c0 := ⟨c0.lcur, c0.lclr, plug E0 (.ret (.val .unit))⟩,
                 c1 := ⟨c1.lcur, c1.lclr, plug E1 (.ret (.val .unit))⟩,
                 hist := hist ++ r.1.2.2 ++ [.putBits r.1.1 l k],
                 versions := fun k' => if k' = k then vers k + 1 else vers k',
                 log := r.1.2.1, frozen := frz, sck := r.2.1.1, signed := r.2.1.2,
                 tab := r.2.2 } := by
      simp only [kFirst, Sim.storeRedex?_iff.mpr hf0, Sim.storeRedex?_iff.mpr hf1]
      rw [if_pos ⟨hg0, hsz⟩]; rfl
    have hreal : realStep (ksI ce sg kc P0 P') (pairCS ce sg) kc codec (pubView (P0 ++ P')) ell
          ⟨if b then c1 else c0, hist, vers, log, frz⟩ =
        (serialize (ksI ce sg kc P0 P') (pairCS ce sg) kc codec (pubView (P0 ++ P')) log hist l
            (if b then (v1, k, vers k + 1) else (v0, k, vers k + 1))).bind fun r =>
          .ret { cfg := ⟨(if b then c1 else c0).lcur, (if b then c1 else c0).lclr,
                        plug (if b then E1 else E0) (.ret (.val .unit))⟩,
                 hist := hist ++ r.2.2 ++ [.putBits r.1 l k],
                 versions := fun k' => if k' = k then vers k + 1 else vers k',
                 log := r.2.1, frozen := frz } := by
      cases b
      · exact realStep_store _ _ kc codec _ ell (rc := ⟨c0, hist, vers, log, frz⟩) hf0 hg0
      · exact realStep_store _ _ kc codec _ ell (rc := ⟨c1, hist, vers, log, frz⟩) hf1 hg1
    rw [hsF, hreal, runL_bind, run_bind]
    have hx : (v0, k, vers k + 1) = (v1, k, vers k + 1) ∨
        ∃ cl ∈ l.C, protectedCat (domPrins P0) cl = true := by
      by_cases hC : confLe l.C ell.C
      · left; rw [hvv hC fv]
      · right; exact hhigh l hC
    have hlenB : (v0, k, vers k + 1) ≠ (v1, k, vers k + 1) → ∀ s0 s1 : List Sig,
        s0.length = s1.length → ce.len (codec.bundle (codec.encode (v0, k, vers k + 1)) s0) =
          ce.len (codec.bundle (codec.encode (v1, k, vers k + 1)) s1) := fun hne s0 s1 hs =>
      hlenS c0 c1 hreach heq E0 E1 k v0 v1 l hf0 hf1 hg0
        (fun hC => hne (by rw [hvv hC fv])) _ s0 s1 hs
    have hmul : (l.I.length + l.C.length) * P'.length ≤ B * P'.length :=
      Nat.mul_le_mul_right _ hsz
    refine Rel.bind (kSerialize_rel ce sg kc codec n P0 P' m0 b hE hlenE hS hcorr T hist l _ _ hM
      hLog htab (by omega) hx hlenB) fun x y hxy => ?_
    obtain ⟨⟨⟨xc, xlog, xext⟩, xmd, xtab⟩, xkeys, xL⟩ := x
    obtain ⟨⟨yc, ylog, yext⟩, yst⟩ := y
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hxy
    simp only [Prod.mk.injEq] at a1 a2 a3 a4 a5 a6 a7
    obtain ⟨rfl, rfl, rfl⟩ := a1
    simp only [runL, run_ret]
    refine Rel.pure ⟨rfl, rfl, rfl, rfl, a2, a3, a4, a5, ?_, (by show W ≤ yst.2.2; omega), ?_, ?_, ?_⟩
    · intro m l' vk hm
      have hm' : Interaction.putBits m l' vk ∈ hist ++ xext ++ [Interaction.putBits xc l k] := hm
      rcases List.mem_append.mp hm' with hm' | hm'
      · rcases List.mem_append.mp hm' with hm' | hm'
        · exact hB m l' vk hm'
        · exact absurd hm' (a7 m l' vk)
      · simp only [List.mem_singleton, Interaction.putBits.injEq] at hm'
        obtain ⟨-, rfl, -⟩ := hm'
        omega
    · exact (Sim.step_store ell _ hf0 hg0).symm
    · exact (Sim.step_store ell _ hf1 hg1).symm
    · cases b
      · exact (Sim.step_store ell _ hf0 hg0).symm
      · exact (Sim.step_store ell _ hf1 hg1).symm
  · have hns0 : ∀ E k v l, findRedex c0.term = some (E, .store (.val k) (.val (.labeled v l))) →
        (labelLeDec c0.lcur ell && labelLeDec c0.lcur l) = false := fun E k v l hf => by
      cases hg : (labelLeDec c0.lcur ell && labelLeDec c0.lcur l) with
      | false => rfl
      | true => exact absurd ⟨E, k, v, l, hf, hg⟩ hst
    have hns1 : ∀ E k v l, findRedex c1.term = some (E, .store (.val k) (.val (.labeled v l))) →
        (labelLeDec c1.lcur ell && labelLeDec c1.lcur l) = false := by
      intro E k v l hf
      obtain ⟨E0, k0, v0, hf0⟩ := Sim.store_redex_back heq hf
      obtain ⟨E1, k', v1, -, -, -, -, -, -, -, hgg⟩ := NI.store_redex_agree heq hf0
      rw [← hgg]; exact hns0 E0 k0 v0 l hf0
    have hsF : kFirst ce sg kc codec n P0 P' m0 ell B
          ⟨c0, c1, hist, vers, log, frz, sck, signed, T⟩ =
        (kStepBoth ce sg kc codec P0 P' ell B
          ⟨c0, c1, hist, vers, log, frz, sck, signed, T⟩).lift := by
      unfold kFirst
      split
      · rename_i E0 k v0 l hs
        have hf0 := Sim.storeRedex?_iff.mp hs
        rw [if_neg (fun h => by
          have h1 := h.1
          rw [hns0 E0 k v0 l hf0] at h1; cases h1)]
      · rfl
    rw [hsF, DProg.runL_lift, kStepBoth_eval,
      run_realStep _ _ kc codec _ n P0 P' m0 ell _ st (by
        cases b
        · exact hns0
        · exact hns1)]
    refine Rel.pure ⟨rfl, rfl, rfl, rfl, hM, rfl, htab, hLog, hB,
      Nat.le_trans (Nat.le_add_right _ _) hW, rfl, rfl, ?_⟩
    cases b <;> rfl

/-- **One low step.**  The simulator's low step is coupled with
    `lowStep` against the ideal key module and preserves the invariant,
    spending at most `B * |P'|` fake wrappings. -/
theorem kLow_rel (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hlenE : Sim.EncLenReg ce) (hS : ∀ sk m, Dist.totalWeight (sg.sign sk m) ≈ Frac.one)
    (hcorr : ∀ pk sk, (pk, sk) ∈ (ce.gen n).map Prod.fst → ∀ m c,
      c ∈ (ce.enc pk m).map Prod.fst → ce.dec sk c = m)
    (hlow : ∀ l : Label, confLe l.C ell.C → ∀ cl ∈ l.C, protectedCat (domPrins P0) cl = false)
    (hhigh : ∀ l : Label, ¬ confLe l.C ell.C →
      ∃ cl ∈ l.C, protectedCat (domPrins P0) cl = true)
    (a0 a1 : LIOCfg) (fuel : Nat) (hgood : Sim.Good ell fuel B a0 a1)
    (hgd : GoodD ell fuel a0 a1) (hlenS : Sim.StoreLen ce codec ell fuel a0 a1)
    (S : Strategy Msg Sig (PKe × PKs))
    (hSB : ∀ h ext, ext ∈ (S h).map Prod.fst →
      ∀ m l vk, Interaction.putBits m l vk ∈ ext → l.C.length ≤ B) (W : Nat)
    (x : KSt Msg Sig PKe SKe PKs SKs × Keys PKe SKe × List (Nat × Msg))
    (y : Cfg Msg Sig (PKe × PKs) × IState Msg (PKe × PKs) (SKe × SKs))
    (hx : KRel ce kc n P0 ell B b a0 a1 fuel (W + B * P'.length) x y) :
    Rel (KRel ce kc n P0 ell B b a0 a1 fuel W)
      (runL ce n b (kLow ce sg kc codec n P0 P' m0 ell B S fuel x.1) x.2.1 x.2.2)
      (run (hIdeal (pairCS ce sg) kc n P0 P' m0)
        (lowStep (ksI ce sg kc P0 P') (pairCS ce sg) kc codec (pubView (P0 ++ P')) ell S fuel
          y.1) y.2) := by
  obtain ⟨⟨c0, c1, xh, xv, xl, xf, sck, signed, T⟩, keys, L⟩ := x
  obtain ⟨⟨cfg, hist, vers, log, frz⟩, st⟩ := y
  obtain ⟨hcfg, hhist, hvers, hlog, hfrz, hM, hL, htab, hLog, heq, sp0, sp1, hreach, hB, hW⟩ := hx
  simp only at hcfg hhist hvers hlog hfrz hM hL htab hLog heq sp0 sp1 hreach hB hW
  subst hcfg hhist hvers hlog hfrz hL
  unfold kLow lowStep
  cases frz with
  | true =>
      simp only [if_true, runL, run_ret]
      exact Rel.pure ⟨rfl, rfl, rfl, rfl, rfl, hM, rfl, htab, hLog, heq, sp0, sp1, hreach, hB,
        Nat.le_trans (Nat.le_add_right _ _) hW⟩
  | false =>
      have hsig : signed = st.2.1 := hM.signed
      subst hsig
      simp only [Bool.false_eq_true, if_false, runL, run_samp]
      refine Rel.same _ fun ext hext => ?_
      rw [show (ksI ce sg kc P0 P').ok (hist ++ ext) = .ask (.chk (hist ++ ext)) .ret from rfl]
      simp only [GP.ask_bind, GP.ret_bind, run_ask, hIdeal, Dist.bind_pure_left_dist]
      have hB' : ∀ m l vk, Interaction.putBits m l vk ∈ hist ++ ext → l.C.length ≤ B := by
        intro m l vk hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hB m l vk hm
        · exact hSB _ ext hext m l vk hm
      cases (hist ++ ext).any
          (forged (pairCS ce sg) kc (domPrins P0) (pubView (P0 ++ P')) st.2.1) with
      | true =>
          simp only [if_true, Bool.not_true, Bool.false_eq_true, if_false, runL, run_ret]
          exact Rel.pure ⟨rfl, rfl, rfl, rfl, rfl, hM, rfl, htab, hLog, heq, sp0, sp1, hreach, hB',
            Nat.le_trans (Nat.le_add_right _ _) hW⟩
      | false =>
          simp only [Bool.false_eq_true, if_false, Bool.not_false, if_true]
          rw [runL_bind, run_bind]
          refine Rel.bind (kFirst_rel ce sg kc codec n P0 P' m0 ell B b hE hlenE hS hcorr hhigh
            a0 a1 fuel hgood hlenS c0 c1 (hist ++ ext) vers log false sck st.2.1 T keys st W heq
            hreach hM hLog htab hB' hW) fun x mid hm => ?_
          rw [DProg.runL_lift, run_runUntilLow]
          exact Rel.pure (k_close ce sg kc codec n P0 P' ell B b a0 a1 fuel hgood hgd hlow heq
            sp0 sp1 hreach W x mid hm)

/-- **`j` low steps**, with a budget of `j * (B * |P'|)` fake wrappings. -/
theorem kStepJ_rel (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hlenE : Sim.EncLenReg ce) (hS : ∀ sk m, Dist.totalWeight (sg.sign sk m) ≈ Frac.one)
    (hcorr : ∀ pk sk, (pk, sk) ∈ (ce.gen n).map Prod.fst → ∀ m c,
      c ∈ (ce.enc pk m).map Prod.fst → ce.dec sk c = m)
    (hlow : ∀ l : Label, confLe l.C ell.C → ∀ cl ∈ l.C, protectedCat (domPrins P0) cl = false)
    (hhigh : ∀ l : Label, ¬ confLe l.C ell.C →
      ∃ cl ∈ l.C, protectedCat (domPrins P0) cl = true)
    (a0 a1 : LIOCfg) (fuel : Nat) (hgood : Sim.Good ell fuel B a0 a1)
    (hgd : GoodD ell fuel a0 a1) (hlenS : Sim.StoreLen ce codec ell fuel a0 a1)
    (S : Strategy Msg Sig (PKe × PKs))
    (hSB : ∀ h ext, ext ∈ (S h).map Prod.fst →
      ∀ m l vk, Interaction.putBits m l vk ∈ ext → l.C.length ≤ B) :
    ∀ (j : Nat) (x : KSt Msg Sig PKe SKe PKs SKs × Keys PKe SKe × List (Nat × Msg))
      (y : Cfg Msg Sig (PKe × PKs) × IState Msg (PKe × PKs) (SKe × SKs)),
      KRel ce kc n P0 ell B b a0 a1 fuel (j * (B * P'.length)) x y →
      Rel (KRel ce kc n P0 ell B b a0 a1 fuel 0)
        (runL ce n b (kStepJ ce sg kc codec n P0 P' m0 ell B S fuel j x.1) x.2.1 x.2.2)
        (run (hIdeal (pairCS ce sg) kc n P0 P' m0)
          (stepJ (ksI ce sg kc P0 P') (pairCS ce sg) kc codec (pubView (P0 ++ P')) ell S fuel j
            y.1) y.2)
  | 0, x, y, hx => Rel.pure (by rw [Nat.zero_mul] at hx; exact hx)
  | j + 1, x, y, hx => by
      simp only [kStepJ, stepJ, runL_bind, run_bind]
      rw [Nat.succ_mul] at hx
      exact Rel.bind (kLow_rel ce sg kc codec n P0 P' m0 ell B b hE hlenE hS hcorr hlow hhigh a0 a1
        fuel hgood hgd hlenS S hSB _ x y hx) fun x' y' hx' =>
          kStepJ_rel hE hlenE hS hcorr hlow hhigh a0 a1 fuel hgood hgd hlenS S hSB j x' y' hx'

end Low

end KStore
