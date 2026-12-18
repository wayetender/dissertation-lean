import Forgery

/-! # Theorem 5.4: phase 2 never signs under the target category, the
    reduction `lf_le_euf`, and the full statement `lfP_le_euf` /
    `leveraged_forgery` (integrity clauses `{p}` and `{}`) -/

namespace Forgery
open Store OP Sim EUF

variable {Msg Sig PKe SKe PKs SKs : Type}

/-! ## Phase 2 never signs under the target category

`GoodI v c`: under the valuation `v`, the integrity of the current label
of `c`, and of every label saved in a `comp` node of its term, holds.
Steps preserve it (the current label only weakens by joins and returns
to saved labels), and a store with `lcur ⊑ l` then has `I(l)` true under
`v`, so no integrity clause of `l` consists of `v`-false principals. -/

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

theorem step_good {v : Principal → Bool} (ell : Label) (F : NI.Oracle) {c : LIOCfg}
    (h : GoodI v c) : GoodI v (NI.step ell F c) := by
  unfold NI.step
  cases hf : findRedex c.term with
  | none => exact h
  | some p =>
      obtain ⟨E, r⟩ := p
      have hp := findRedex_plug hf
      have hall : ∀ x ∈ compTriples (plug E r), evalCNF v x.1.I = true := by rw [hp]; exact h.2
      have hr := triples_plug_sub _ E r hall
      simp only
      cases hs : NI.redexStep ell F c r with
      | none => exact h
      | some c' =>
          have hc' : evalCNF v c'.lcur.I = true ∧
              ∀ x ∈ compTriples c'.term, evalCNF v x.1.I = true := by
            unfold NI.redexStep at hs
            split at hs
            · split at hs
              · cases hs; exact ⟨h.1, by simp [compTriples]⟩
              · cases hs
            · split at hs
              · cases hs; exact ⟨h.1, by simp [compTriples]⟩
              · cases hs
            · cases hq : pureStep ell c r with
              | none => simp [hq] at hs
              | some q =>
                  obtain ⟨c'', α⟩ := q
                  simp only [hq, Option.map, Option.some.injEq] at hs
                  subst hs
                  exact pureStep_good h.1 hr hq
          exact ⟨hc'.1, triples_plug_repl _ E r _ hall hc'.2⟩

theorem run_good {v : Principal → Bool} (ell : Label) (F : NI.Oracle) :
    ∀ (fuel : Nat) {c : LIOCfg}, GoodI v c → GoodI v (NI.run ell F fuel c)
  | 0, _, h => h
  | fuel + 1, c, h => by
      simp only [NI.run]
      split
      · exact h
      · exact run_good ell F fuel (step_good ell F h)

section Phase2
variable {PK SK : Type} (cs : Cryptosystem Msg Msg Sig PK SK) (codec : Codec Msg Sig) (n : Nat)
  (ell : Label) (adv : List Principal) (tc : Clause)

/-- Under `GoodI`, with every member of `tc` false under `v`, the next
    step signs nothing under the `tc` key. -/
theorem stepLog_nil {v : Principal → Bool} (hv : ∀ q ∈ tc, v q = false) (rc : Cfg Msg PK SK)
    (h : GoodI v rc.cfg) : stepLog tc ell rc = [] := by
  unfold stepLog
  cases hf : storeFire ell rc.cfg with
  | none => rfl
  | some r =>
      obtain ⟨E, k, w, l⟩ := r
      obtain ⟨-, hg⟩ := storeFire_some hf
      simp only [Bool.and_eq_true] at hg
      have hI : evalCNF v l.I = true := ((labelLeDec_iff _ _).mp hg.2).2.1 v h.1
      simp only [sigLog, List.map_eq_nil, List.filter_eq_nil]
      intro cl hcl hc
      simp only [evalCNF, List.all_eq_true] at hI
      have := hI cl hcl
      simp only [evalClause, List.any_eq_true] at this
      obtain ⟨q, hq, hvq⟩ := this
      rw [hv q ((catEq_iff.mp hc q).mp hq)] at hvq
      cases hvq

theorem lowStepL_good {v : Principal → Bool} (hv : ∀ q ∈ tc, v q = false)
    (S : List (Clause × SK) → Strategy Msg PK) (fuel : Nat)
    (y y' : Cfg Msg PK SK × Log) (hg : GoodI v y.1.cfg)
    (hy : y' ∈ (lowStepL cs codec n ell adv S fuel y).map Prod.fst) :
    logOf tc y'.2 = logOf tc y.2 ∧ GoodI v y'.1.cfg := by
  unfold lowStepL at hy
  rw [mem_bind_fst] at hy
  obtain ⟨ext, -, hy⟩ := hy
  rw [mem_bind_fst] at hy
  obtain ⟨rc2, h2, hy⟩ := hy
  rw [mem_bind_fst] at hy
  obtain ⟨rc3, h3, hy⟩ := hy
  have := mem_pure hy; subst this
  have e2 := (NI.realStep_cfg cs codec n ell _ rc2 h2).1
  have e3 := (NI.runUntilLow_cfg cs codec n ell fuel rc2 rc3 h3).1
  refine ⟨?_, ?_⟩
  · show logOf tc (y.2 ++ stepLogA ell { y.1 with hist := y.1.hist ++ ext }) = logOf tc y.2
    rw [logOf_append, logOf_stepLogA,
      stepLog_nil ell tc hv { y.1 with hist := y.1.hist ++ ext } hg, List.append_nil]
  · simp only
    rw [e3]
    apply run_good
    rw [e2]
    exact step_good ell _ hg

theorem stepJL_good {v : Principal → Bool} (hv : ∀ q ∈ tc, v q = false)
    (S : List (Clause × SK) → Strategy Msg PK) (fuel : Nat) :
    ∀ (j : Nat) (y y' : Cfg Msg PK SK × Log), GoodI v y.1.cfg →
      y' ∈ (stepJL cs codec n ell adv S fuel j y).map Prod.fst → logOf tc y'.2 = logOf tc y.2
  | 0, y, y', _, hy => by
      simp only [stepJL] at hy; rw [mem_pure hy]
  | j + 1, y, y', hg, hy => by
      simp only [stepJL] at hy
      rw [mem_bind_fst] at hy
      obtain ⟨y1, h1, hy⟩ := hy
      obtain ⟨e, hg1⟩ := lowStepL_good cs codec n ell adv tc hv S fuel y y1 hg h1
      rw [stepJL_good hv S fuel j y1 y' hg1 hy, e]

/-- `Start(P0)` satisfies the invariant for the valuation "is a
    principal of `P0`", for a term without `comp` nodes. -/
theorem start_good (P0 : Keystore PK SK) (lclr : Label) {t : Term} (ht : compTriples t = []) :
    GoodI (fun q => decide (q ∈ domPrins P0)) ⟨startLabel P0, lclr, t⟩ := by
  refine ⟨?_, by simp [ht]⟩
  exact (evalCNF_max P0 _).mpr fun q hq => by simpa using privPrins_sub_dom P0 hq

/-- **Phase 2 never signs under the target category**: on every outcome
    of the experiment the `tc` part of the ghost log after phase 2
    equals that after phase 1, provided no member of `tc` is a principal
    of `P0` and the phase-2 term has no `comp` node.  (For `tc = []` the
    first hypothesis is vacuous: the integrity of the current label is
    satisfiable, so it never implies an empty clause.) -/
theorem lfRun_noSign (P0 : Keystore PK SK) (A : LFAdversary Msg PK SK) (p : Principal)
    (j j' fuel : Nat) (htc : ∀ q ∈ tc, q ∉ domPrins P0)
    (hA : ∀ pubs a, a ∈ (A pubs).map Prod.fst → ∀ keys h a', a' ∈ (a.2.2 keys h).map Prod.fst →
      compTriples a'.1 = [])
    (y : (Cfg Msg PK SK × Log) × (Cfg Msg PK SK × Log))
    (hy : y ∈ (lfRun cs codec n P0 A p j j' fuel).map Prod.fst) :
    logOf tc y.2.2 = logOf tc y.1.2 := by
  unfold lfRun at hy
  rw [mem_bind_fst] at hy
  obtain ⟨P', -, hy⟩ := hy
  rw [mem_bind_fst] at hy
  obtain ⟨a, ha, hy⟩ := hy
  rw [mem_bind_fst] at hy
  obtain ⟨y1, -, hy⟩ := hy
  rw [mem_bind_fst] at hy
  obtain ⟨a', ha', hy⟩ := hy
  rw [mem_bind_fst] at hy
  obtain ⟨y2, h2, hy⟩ := hy
  have := mem_pure hy; subst this
  have := stepJL_good cs codec n _ _ tc (v := fun q => decide (q ∈ domPrins P0))
    (fun q hq => by simpa using htc q hq) _ fuel j'
    ({ y1.1 with cfg := ⟨startLabel P0, clearanceLabel (P0 ++ P'), a'.1⟩ }, y1.2) y2
    (start_good P0 _ (hA _ a ha _ _ a' ha')) h2
  exact this

end Phase2

/-! ## A win of the experiment is a forgery of the reduction -/

theorem openEntry_some {PK SK : Type} (cs : Cryptosystem Msg Msg Sig PK SK) (codec : Codec Msg Sig)
    {ck : CK PK SK} {c : Msg} {l : Label} {r : Msg × List Sig × Payload}
    (h : openEntry cs codec ck c l = some r) :
    ∃ iks, fetchCKs ck l.I = some iks ∧ verifyLayers cs iks r.1 r.2.1 = true ∧
      codec.decode r.1 = some r.2.2 := by
  unfold openEntry at h
  cases h1 : fetchCKs ck l.C <;> cases h2 : fetchCKs ck l.I <;> simp only [h1, h2] at h <;>
    try cases h
  rename_i cks iks
  cases hu : codec.unbundle (decLayers cs cks c) with
  | none => simp [hu] at h
  | some ms =>
      obtain ⟨m', sigs'⟩ := ms
      cases hd : codec.decode m' with
      | none => simp [hu, hd] at h
      | some x' =>
          by_cases hv : verifyLayers cs iks m' sigs' = true <;> simp [hu, hd, hv] at h
          subst h
          exact ⟨iks, rfl, hv, hd⟩

theorem fetchCKs_mem {PK SK : Type} {ck : CK PK SK} : ∀ {cls : List Clause} {ks : List (PK × SK)},
    fetchCKs ck cls = some ks → ∀ cl ∈ cls, ∃ k, ckLookup ck cl = some k ∧ k ∈ ks
  | [], _, _, cl, hcl => by cases hcl
  | c0 :: rest, ks, h, cl, hcl => by
      simp only [fetchCKs] at h
      cases h1 : ckLookup ck c0 <;> cases h2 : fetchCKs ck rest <;> simp [h1, h2] at h
      subst h
      rcases List.mem_cons.mp hcl with rfl | hcl
      · exact ⟨_, h1, List.mem_cons_self _ _⟩
      · obtain ⟨k, hk, hm⟩ := fetchCKs_mem h2 cl hcl
        exact ⟨k, hk, List.mem_cons_of_mem _ hm⟩

theorem verifyLayers_mem {PK SK : Type} (cs : Cryptosystem Msg Msg Sig PK SK) (m : Msg) :
    ∀ (ks : List (PK × SK)) (sigs : List Sig), verifyLayers cs ks m sigs = true →
      ∀ k ∈ ks, ∃ s ∈ sigs, cs.verify k.1 m s = true
  | [], _, _, k, hk => by cases hk
  | _ :: _, [], h, _, _ => by simp [verifyLayers] at h
  | k0 :: ks, s :: sigs, h, k, hk => by
      obtain ⟨pk0, sk0⟩ := k0
      simp only [verifyLayers, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨s, List.mem_cons_self _ _, h.1⟩
      · obtain ⟨s', hs', hv⟩ := verifyLayers_mem cs m ks sigs h.2 k hk
        exact ⟨s', List.mem_cons_of_mem _ hs', hv⟩

theorem find?_isSome_of_mem {α : Type} (p : α → Bool) : ∀ {l : List α} {a : α}, a ∈ l →
    p a = true → ∃ b, l.find? p = some b ∧ p b = true
  | x :: l, a, ha, hp => by
      simp only [List.find?_cons]
      cases hx : p x with
      | true => exact ⟨x, rfl, hx⟩
      | false =>
          rcases List.mem_cons.mp ha with rfl | ha
          · rw [hx] at hp; cases hp
          · exact find?_isSome_of_mem p ha hp

theorem findSome?_of_mem {α β : Type} (f : α → Option β) : ∀ {l : List α} {a : α} {b : β},
    a ∈ l → f a = some b → ∃ a' b', a' ∈ l ∧ f a' = some b' ∧ l.findSome? f = some b'
  | x :: l, a, b, ha, hf => by
      simp only [List.findSome?_cons]
      cases hx : f x with
      | some b' => exact ⟨x, b', List.mem_cons_self _ _, hx, rfl⟩
      | none =>
          rcases List.mem_cons.mp ha with rfl | ha
          · rw [hx] at hf; cases hf
          · obtain ⟨a', b', h1, h2, h3⟩ := findSome?_of_mem f ha hf
            exact ⟨a', b', List.mem_cons_of_mem _ h1, h2, h3⟩

section Final
variable [DecidableEq Msg] (ce : Cryptosystem Msg Msg Sig PKe SKe)
  (sg : Cryptosystem Msg Msg Sig PKs SKs) (codec : Codec Msg Sig) (n : Nat) (tc : Clause)

/-- Whatever `forgeAt` outputs verifies under the `tc` verification key
    and decodes to a payload outside `L`. -/
theorem forgeAt_sound (ck : CK (PKe × PKs) (SKe × SKs)) (L : List Payload)
    (i : Interaction Msg (PKe × PKs)) {m : Msg} {s : Sig} {k : (PKe × PKs) × (SKe × SKs)}
    (hk : ckLookup ck tc = some k)
    (h : forgeAt ce sg codec tc (blankCK tc ck) L i = some (m, s)) :
    sg.verify k.1.2 m s = true ∧ ∃ x, codec.decode m = some x ∧ x ∉ L := by
  cases i with
  | skip => cases h
  | putCK cl pk => cases h
  | putBits c l vk =>
      simp only [forgeAt, openEntry_blank, ckLookup_blank, hk, Option.map] at h
      split at h
      · cases ho : openEntry (pairCS ce sg) codec ck c l with
        | none => simp [ho] at h
        | some r =>
            simp only [ho] at h
            split at h
            · cases h
            · rename_i hL
              cases hfd : r.2.1.find? (sg.verify (blankK (catEq tc tc) k).1.2 r.1) with
              | none => simp [hfd] at h
              | some s' =>
                  simp only [hfd, Option.map, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  obtain ⟨_, -, -, hd⟩ := openEntry_some _ _ ho
                  exact ⟨List.find?_some hfd, _, hd, hL⟩
      · cases h

/-- A forged entry yields a forgery. -/
theorem forgeAt_complete (ck : CK (PKe × PKs) (SKe × SKs)) (L : List Payload)
    (i : Interaction Msg (PKe × PKs))
    (hw : forgedEntry (pairCS ce sg) codec tc ck L i = true) :
    ∃ k b, ckLookup ck tc = some k ∧ forgeAt ce sg codec tc (blankCK tc ck) L i = some b := by
  cases i with
  | skip => cases hw
  | putCK cl pk => cases hw
  | putBits c l vk =>
      simp only [forgedEntry, Bool.and_eq_true, List.any_eq_true] at hw
      obtain ⟨⟨cl, hcl, hc⟩, hrest⟩ := hw
      cases ho : openEntry (pairCS ce sg) codec ck c l with
      | none => simp [ho] at hrest
      | some r =>
          simp only [ho, decide_eq_true_eq] at hrest
          obtain ⟨iks, hf, hv, -⟩ := openEntry_some _ _ ho
          obtain ⟨k, hlk, hkm⟩ := fetchCKs_mem hf cl hcl
          have hk : ckLookup ck tc = some k := by rw [← ckLookup_congr ck hc]; exact hlk
          obtain ⟨s, hs, hvs⟩ := verifyLayers_mem _ _ _ _ hv k hkm
          obtain ⟨s', hfd, -⟩ := find?_isSome_of_mem (sg.verify k.1.2 r.1) hs hvs
          refine ⟨k, (r.1, s'), hk, ?_⟩
          have hany : l.I.any (catEq · tc) = true := List.any_eq_true.mpr ⟨cl, hcl, hc⟩
          simp only [forgeAt, hany, if_true, openEntry_blank, ho, ckLookup_blank, hk, Option.map,
            hrest, if_false]
          show Option.map _ (r.2.1.find? (sg.verify k.1.2 r.1)) = _
          rw [hfd]; rfl

/-- **A win is a forgery.**  If the experiment's outcome `y` is a win
    and phase 2 signed nothing under `tc`, the forgery extracted by
    `lfB` wins the EUF-CMA game for the `tc` signing key. -/
theorem win_forge
    (y : (Cfg Msg (PKe × PKs) (SKe × SKs) × Log) × (Cfg Msg (PKe × PKs) (SKe × SKs) × Log))
    (hL : logOf tc y.2.2 = logOf tc y.1.2) (hw : lfWin (pairCS ce sg) codec tc y = true) :
    ∃ k, stOf tc y.2.1.ck = some k ∧
      eufWin sg k.1 (y.2.1.hist.findSome?
          (forgeAt ce sg codec tc (blankCK tc y.2.1.ck) (logOf tc y.2.2)))
        ((logOf tc y.2.2).map codec.encode) = true := by
  simp only [lfWin, List.any_eq_true] at hw
  obtain ⟨i, hi, hw⟩ := hw
  rw [← hL] at hw
  obtain ⟨k, b, hk, hb⟩ := forgeAt_complete ce sg codec tc _ _ i hw
  obtain ⟨i', b', -, hb', hfs⟩ := findSome?_of_mem _ hi hb
  obtain ⟨m, s⟩ := b'
  obtain ⟨hver, x, hd, hx⟩ := forgeAt_sound ce sg codec tc _ _ i' hk hb'
  refine ⟨(k.1.2, k.2.2), by simp [stOf, hk], ?_⟩
  rw [hfs]
  simp only [eufWin, hver, Bool.true_and, decide_eq_true_eq, List.mem_map, not_exists, not_and]
  intro x' hx' he
  rw [← he, codec.decode_encode] at hd
  cases hd
  exact hx hx'

/-- **Theorem 5.4, reduction form.**  For every category `tc` none of
    whose members is a principal of `P0` (for the theorem: `tc = [p]`,
    `p ∉ P0`), and every adversary whose phase-2 terms contain no `comp`
    node, the probability of winning the corrected leveraged-forgery
    experiment is at most the EUF-CMA advantage (against the signature
    scheme `sg`) of the explicit adversary `lfB`.  No assumption on the
    schemes is needed. -/
theorem lf_le_euf (P0 : Keystore (PKe × PKs) (SKe × SKs))
    (A : LFAdversary Msg (PKe × PKs) (SKe × SKs)) (p : Principal) (j j' fuel : Nat)
    (htc : ∀ q ∈ tc, q ∉ domPrins P0)
    (hA : ∀ pubs a, a ∈ (A pubs).map Prod.fst → ∀ keys h a', a' ∈ (a.2.2 keys h).map Prod.fst →
      compTriples a'.1 = []) :
    lfAdv (pairCS ce sg) codec n tc P0 A p j j' fuel ≤
      eufAdv sg n (lfB ce sg codec n tc P0 A p j j' fuel) := by
  have hprot : protectedCat (domPrins P0) tc = true := by
    simp only [protectedCat, List.all_eq_true]
    intro q hq
    have := htc q hq
    simpa using this
  have h2 : Dist.prob (Dist.bind (lfRun (pairCS ce sg) codec n P0 A p j j' fuel)
        fun y => Dist.pure (lfWin (pairCS ce sg) codec tc y)) (fun b => b) ≤
      Dist.prob (Dist.bind (lfRun (pairCS ce sg) codec n P0 A p j j' fuel) fun y =>
        fin sg n (fun out k Q => Dist.pure (eufWin sg k.1 out Q))
          (y.2.1.hist.findSome? (forgeAt ce sg codec tc (blankCK tc y.2.1.ck) (logOf tc y.2.2)),
            (stOf tc y.2.1.ck, (logOf tc y.2.2).map codec.encode))) (fun b => b) := by
    refine Dist.prob_bind_le fun y hy => ?_
    cases hw : lfWin (pairCS ce sg) codec tc y with
    | false => exact Frac.zero_le _
    | true =>
        obtain ⟨k, hst, hwin⟩ := win_forge ce sg codec tc y
          (lfRun_noSign _ codec n tc P0 A p j j' fuel htc hA y hy) hw
        simp only [fin, hst, hwin]
        exact Frac.le_refl _
  have h3 := lfB_rel ce sg codec n tc P0 hprot A p j j' fuel
    (fin sg n fun out k Q => Dist.pure (eufWin sg k.1 out Q))
    (fun y => fin sg n (fun out k Q => Dist.pure (eufWin sg k.1 out Q))
      (y.2.1.hist.findSome? (forgeAt ce sg codec tc (blankCK tc y.2.1.ck) (logOf tc y.2.2)),
        (stOf tc y.2.1.ck, (logOf tc y.2.2).map codec.encode)))
    (fun x y h => by rw [h]; exact Frac.equiv_refl _)
  have h4 := eufAdv_lazy sg n (lfB ce sg codec n tc P0 A p j j' fuel)
  unfold lfAdv
  rw [← Dist.prob_bind_pure]
  exact Frac.le_trans h2 (Frac.le_of_equiv
    (Frac.equiv_trans (Frac.equiv_symm h3) (Frac.equiv_symm h4)))

/-- **Theorem 5.4, asymptotic form.**  If the explicit EUF-CMA adversary
    `lfB` has negligible advantage against `sg`, the adversary wins the
    corrected leveraged-forgery experiment with negligible probability. -/
theorem lf_negligible (P0 : Keystore (PKe × PKs) (SKe × SKs))
    (A : Nat → LFAdversary Msg (PKe × PKs) (SKe × SKs)) (p : Principal) (j j' fuel : Nat → Nat)
    (htc : ∀ q ∈ tc, q ∉ domPrins P0)
    (hA : ∀ n pubs a, a ∈ (A n pubs).map Prod.fst → ∀ keys h a',
      a' ∈ (a.2.2 keys h).map Prod.fst → compTriples a'.1 = [])
    (hneg : Negligible fun n =>
      eufAdv sg n (lfB ce sg codec n tc P0 (A n) p (j n) (j' n) (fuel n))) :
    Negligible fun n => lfAdv (pairCS ce sg) codec n tc P0 (A n) p (j n) (j' n) (fuel n) :=
  negligible_mono
    (fun n => lf_le_euf ce sg codec n tc P0 (A n) p (j n) (j' n) (fuel n) htc (hA n)) hneg

/-! ## The full statement: integrity clauses `⊆ {p}` -/

/-- A clause `⊆ {p}` is the category `{p}` or the empty category. -/
theorem sub_single {cl : Clause} {p : Principal} (h : cl.all (· == p) = true) :
    catEq cl [p] = true ∨ catEq cl [] = true := by
  simp only [List.all_eq_true, beq_iff_eq] at h
  cases cl with
  | nil => exact .inr rfl
  | cons q r =>
      refine .inl (catEq_iff.mpr fun x => ⟨fun hx => by simp [h x hx], fun hx => ?_⟩)
      rw [List.mem_singleton.mp hx, ← h q (List.mem_cons_self _ _)]; exact List.mem_cons_self _ _

theorem logOf_congr {α : Type} {a b : Clause} (h : catEq a b = true) (L : List (Clause × α)) :
    logOf a L = logOf b L := by
  unfold logOf; congr 2; funext e; exact catEq_right _ h

/-- A win of the full experiment is a win for the category `{p}` or for
    the empty category. -/
theorem lfWinP_or {PK SK : Type} (cs : Cryptosystem Msg Msg Sig PK SK) (codec : Codec Msg Sig)
    (p : Principal) (y : (Cfg Msg PK SK × Log) × (Cfg Msg PK SK × Log))
    (h : lfWinP cs codec p y = true) :
    (lfWin cs codec [p] y || lfWin cs codec [] y) = true := by
  simp only [lfWinP, List.any_eq_true] at h
  obtain ⟨i, hi, h⟩ := h
  cases i with
  | skip => cases h
  | putCK cl pk => cases h
  | putBits c l vk =>
      simp only [List.any_eq_true, Bool.and_eq_true] at h
      obtain ⟨cl, hcl, hsub, ho⟩ := h
      have key : ∀ tc, catEq cl tc = true → lfWin cs codec tc y = true := fun tc hc =>
        List.any_eq_true.mpr ⟨_, hi, by
          simp only [forgedEntry, Bool.and_eq_true, List.any_eq_true]
          exact ⟨⟨cl, hcl, hc⟩, by rw [← logOf_congr hc]; exact ho⟩⟩
      rcases sub_single hsub with hc | hc <;> simp [key _ hc]

/-- Union bound. -/
theorem prob_or_le {α : Type} (f g : α → Bool) : ∀ d : Dist α,
    Dist.prob d (fun a => f a || g a) ≤ Frac.add (Dist.prob d f) (Dist.prob d g)
  | [] => Frac.le_refl _
  | (a, w) :: d => by
      have ih := prob_or_le f g d
      have hl : Dist.prob d g ≤ Frac.add w (Dist.prob d g) := by
        rw [Frac.add_comm]; exact Frac.le_add_left
      simp only [Dist.prob_cons]
      cases f a <;> cases g a <;> simp only [Bool.or_self, Bool.or_true, Bool.or_false, if_true,
        Bool.false_eq_true, if_false]
      · exact ih
      · rw [Frac.add_comm (Dist.prob d f), Frac.add_assoc, Frac.add_comm (Dist.prob d g)]
        exact Frac.add_le_add (Frac.le_refl _) ih
      · rw [Frac.add_assoc]; exact Frac.add_le_add (Frac.le_refl _) ih
      · rw [Frac.add_assoc]
        exact Frac.add_le_add (Frac.le_refl _)
          (Frac.le_trans ih (Frac.add_le_add (Frac.le_refl _) hl))

theorem prob_mono {α : Type} {d : Dist α} {f g : α → Bool}
    (h : ∀ a ∈ d.map Prod.fst, f a = true → g a = true) : Dist.prob d f ≤ Dist.prob d g := by
  rw [← Dist.prob_bind_pure, ← Dist.prob_bind_pure (q := g)]
  refine Dist.prob_bind_le fun a ha => ?_
  cases hf : f a with
  | false => exact Frac.zero_le _
  | true => rw [h a ha hf]; exact Frac.le_refl _

/-- **Theorem 5.4, reduction form, full statement.**  For a principal
    `p ∉ P0` and every adversary whose phase-2 terms contain no `comp`
    node: the probability that the final history holds a valid entry
    with an integrity clause `cl ⊆ {p}` (that is, `I(l) ⊑ p`) whose
    payload was not signed under `cl`'s category key in phase 1 is at
    most the sum of the EUF-CMA advantages of the two explicit forgers
    `lfB` for the categories `{p}` and `{}`. -/
theorem lfP_le_euf (P0 : Keystore (PKe × PKs) (SKe × SKs))
    (A : LFAdversary Msg (PKe × PKs) (SKe × SKs)) (p : Principal) (j j' fuel : Nat)
    (hp : p ∉ domPrins P0)
    (hA : ∀ pubs a, a ∈ (A pubs).map Prod.fst → ∀ keys h a', a' ∈ (a.2.2 keys h).map Prod.fst →
      compTriples a'.1 = []) :
    lfAdvP (pairCS ce sg) codec n P0 A p j j' fuel ≤
      Frac.add (eufAdv sg n (lfB ce sg codec n [p] P0 A p j j' fuel))
        (eufAdv sg n (lfB ce sg codec n [] P0 A p j j' fuel)) :=
  Frac.le_trans (prob_mono fun y _ => lfWinP_or _ codec p y)
    (Frac.le_trans (prob_or_le _ _ _)
      (Frac.add_le_add
        (lf_le_euf ce sg codec n [p] P0 A p j j' fuel
          (fun q hq => by rw [List.mem_singleton.mp hq]; exact hp) hA)
        (lf_le_euf ce sg codec n [] P0 A p j j' fuel (fun _ hq => nomatch hq) hA)))

/-- Negligible functions are closed under addition. -/
theorem negligible_add {f g : Nat → Frac} (hf : Negligible f) (hg : Negligible g) :
    Negligible fun n => Frac.add (f n) (g n) := by
  intro c
  obtain ⟨N1, h1⟩ := hf (c + 1)
  obtain ⟨N2, h2⟩ := hg (c + 1)
  refine ⟨N1 + N2 + 1, fun n hn => ?_⟩
  have a1 : (f n).num * (n + 1) ^ (c + 1) < 1 * (f n).den := h1 n (by omega)
  have a2 : (g n).num * (n + 1) ^ (c + 1) < 1 * (g n).den := h2 n (by omega)
  show ((f n).num * (g n).den + (g n).num * (f n).den) * (n + 1) ^ c < 1 * ((f n).den * (g n).den)
  have two : ∀ x : Nat, x * (n + 1) ^ c * 2 ≤ x * (n + 1) ^ (c + 1) := fun x => by
    rw [Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  have b1 := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt (two _) a1) (g n).den_pos
  have b2 := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt (two _) a2) (f n).den_pos
  rw [Nat.add_mul, Nat.one_mul]
  have e1 : (f n).num * (n + 1) ^ c * 2 * (g n).den = (f n).num * (g n).den * (n + 1) ^ c * 2 := by
    ac_rfl
  have e2 : (g n).num * (n + 1) ^ c * 2 * (f n).den = (g n).num * (f n).den * (n + 1) ^ c * 2 := by
    ac_rfl
  have e3 : 1 * (g n).den * (f n).den = (f n).den * (g n).den := by ac_rfl
  rw [e1] at b1; rw [e2, e3] at b2; rw [Nat.one_mul] at b1
  omega

/-- EUF-CMA security of `sg` against a class `C` of (non-uniform)
    adversary families: every family in `C` has negligible advantage.
    (`C` stands for "polynomial time"; it is a parameter, so nothing
    here quantifies over cost models or over all adversaries.) -/
def EUFSecureFor (C : (Nat → SP PKs Msg Sig (Option (Msg × Sig))) → Prop) : Prop :=
  ∀ B, C B → Negligible fun n => eufAdv sg n (B n)

/-- **Theorem 5.4.**  For a principal `p ∉ P0`: if `sg` is EUF-CMA
    secure against a class containing the two reductions `lfB` (for the
    categories `{p}` and `{}`), then a valid entry whose label `l` has
    `I(l) ⊑ p` (an integrity clause `⊆ {p}`) and whose payload was never
    signed under that clause's key in phase 1 appears with negligible
    probability. -/
theorem leveraged_forgery (C : (Nat → SP PKs Msg Sig (Option (Msg × Sig))) → Prop)
    (hsec : EUFSecureFor sg C) (P0 : Keystore (PKe × PKs) (SKe × SKs))
    (A : Nat → LFAdversary Msg (PKe × PKs) (SKe × SKs)) (p : Principal) (j j' fuel : Nat → Nat)
    (hp : p ∉ domPrins P0)
    (hA : ∀ n pubs a, a ∈ (A n pubs).map Prod.fst → ∀ keys h a',
      a' ∈ (a.2.2 keys h).map Prod.fst → compTriples a'.1 = [])
    (hC : C fun n => lfB ce sg codec n [p] P0 (A n) p (j n) (j' n) (fuel n))
    (hC0 : C fun n => lfB ce sg codec n [] P0 (A n) p (j n) (j' n) (fuel n)) :
    Negligible fun n => lfAdvP (pairCS ce sg) codec n P0 (A n) p (j n) (j' n) (fuel n) :=
  negligible_mono
    (fun n => lfP_le_euf ce sg codec n P0 (A n) p (j n) (j' n) (fuel n) hp (hA n))
    (negligible_add (hsec _ hC) (hsec _ hC0))

end Final

end Forgery

#print axioms Forgery.lfB_rel
#print axioms Forgery.lfRun_noSign
#print axioms Forgery.lf_le_euf
#print axioms Forgery.lf_negligible
#print axioms Forgery.lfP_le_euf
#print axioms Forgery.leveraged_forgery
