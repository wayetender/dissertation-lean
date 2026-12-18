import SimStep

/-! # Theorem 5.3 in reduction form (Layer 4b, headline)

`cta_le_cca`: for the rebuilt store of `Store.lean` instantiated with
an encryption scheme `ce` and a signature scheme `sg` (`Sim.pairCS`),
the CTA advantage of an adversary `A` is at most `K * q` times the
IND-CCA2 advantage (against `ce`) of one explicit adversary — the
hybrid reduction `CCA.cStar` applied to the compiled simulator
`Sim.simProg` — where `K = j * B + 1` bounds the protected categories
and `q = j * qLow fuel B + 1` the oracle queries.

`cta_negligible` is the asymptotic corollary.

Hypotheses (none quantifies over adversaries other than `A`, and none
mentions security):
* `ce.gen`, `ce.enc`, `sg.sign` have total weight one; `ce` decrypts
  its own ciphertexts correctly;
* the honest principals `ps` are fresh and the adversary holds the
  private key of every principal of `P0` (so that "confidentiality
  below `ℓ`" and "readable with the adversary's category keys" agree);
* every choice of `A` is `ChoiceOK`: low-equivalent inputs
  (`Adversary.valid`), a `comp`-free program satisfying `Sim.Good`
  (typed returns, termination within `fuel`, ground stores), and a
  strategy that writes labels of at most `B` categories. -/

namespace Sim
open OP Store CCA

variable {Msg Sig PKe SKe PKs SKs : Type}

/-! ## Protected categories and confidentiality -/

theorem privPrins_sub_dom {PK SK : Type} (P0 : Keystore PK SK) {p : Principal}
    (h : p ∈ privPrins P0) : p ∈ domPrins P0 := by
  simp only [privPrins, domPrins, List.mem_map, List.mem_filter] at h ⊢
  obtain ⟨e, ⟨he, -⟩, rfl⟩ := h
  exact ⟨e, he, rfl⟩

theorem evalCNF_max {PK SK : Type} (P0 : Keystore PK SK) (v : Principal → Bool) :
    evalCNF v (maxFormula P0) = true ↔ ∀ p ∈ privPrins P0, v p = true := by
  simp [evalCNF, maxFormula, evalClause, List.all_eq_true]

/-- Every category of a confidentiality-low label has an adversary member. -/
theorem low_unprotected {PK SK : Type} (P0 : Keystore PK SK) (ps : List Principal)
    (hdisj : ∀ p ∈ ps, p ∉ domPrins P0) (l : Label)
    (h : confLe l.C (authorityLabel P0).C) :
    ∀ cl ∈ l.C, protectedCat ((domPrins P0).filter (!ps.contains ·)) cl = false := by
  intro cl hcl
  have h1 := h (fun p => decide (p ∈ privPrins P0))
    ((evalCNF_max P0 _).mpr fun p hp => by simpa using hp)
  simp only [evalCNF, List.all_eq_true] at h1
  have h2 := h1 cl hcl
  simp only [evalClause, List.any_eq_true, decide_eq_true_eq] at h2
  obtain ⟨p, hp, hpp⟩ := h2
  cases hpc : protectedCat ((domPrins P0).filter (!ps.contains ·)) cl with
  | false => rfl
  | true =>
      simp only [protectedCat, List.all_eq_true] at hpc
      have := hpc p hp
      have hd := privPrins_sub_dom P0 hpp
      have hnp : ¬ p ∈ ps := fun hps => hdisj p hps hd
      simp [List.mem_filter, hd, hnp] at this

/-- A confidentiality-high label has a protected category. -/
theorem high_protected {PK SK : Type} (P0 : Keystore PK SK) (ps : List Principal)
    (hpriv : ∀ e ∈ P0, e.2.2.isSome = true) (l : Label)
    (h : ¬ confLe l.C (authorityLabel P0).C) :
    ∃ cl ∈ l.C, protectedCat ((domPrins P0).filter (!ps.contains ·)) cl = true := by
  apply Classical.byContradiction
  intro hno
  apply h
  intro v hv
  have hv' := (evalCNF_max P0 v).mp hv
  simp only [evalCNF, List.all_eq_true]
  intro cl hcl
  have hnp : ¬ protectedCat ((domPrins P0).filter (!ps.contains ·)) cl = true :=
    fun hp => hno ⟨cl, hcl, hp⟩
  have hex : ∃ p, p ∈ cl ∧ p ∈ (domPrins P0).filter (!ps.contains ·) :=
    Classical.byContradiction fun hne => hnp (by
      simp only [protectedCat, List.all_eq_true]
      intro p hp
      cases hc : ((domPrins P0).filter (!ps.contains ·)).contains p with
      | false => rfl
      | true => exact absurd ⟨p, hp, by simpa using hc⟩ hne)
  obtain ⟨p, hp, hmem⟩ := hex
  have hd : p ∈ domPrins P0 := (List.mem_filter.mp hmem).1
  have hpp : p ∈ privPrins P0 := by
    simp only [domPrins, List.mem_map] at hd
    obtain ⟨e, he, rfl⟩ := hd
    simp only [privPrins, List.mem_map, List.mem_filter]
    exact ⟨e, ⟨he, hpriv e he⟩, rfl⟩
  simp only [evalClause, List.any_eq_true]
  exact ⟨p, hp, hv' p hpp⟩

/-! ## The hypothesis on the adversary's choices -/

/-- A choice `(t, v0, v1, S, G)` of the adversary is admissible for the
    keystore `P`: the inputs are low-equivalent (Def. 5.2), the program
    has no `comp` nodes and is `Good` from both initial configurations,
    and the strategy writes labels of at most `B` confidentiality
    categories. -/
def ChoiceOK {PK SK : Type} (ell : Label) (fuel B : Nat) (P : Keystore PK SK)
    (ch : Choice Msg PK SK) : Prop :=
  lowEquivC ell ch.2.1 ch.2.2.1 ∧ compTriples ch.1 = [] ∧
  Good ell fuel B
    ⟨startLabel P, clearanceLabel P, .app ch.1 (.val (.labeled ch.2.1.1 ch.2.1.2))⟩
    ⟨startLabel P, clearanceLabel P, .app ch.1 (.val (.labeled ch.2.2.1.1 ch.2.2.1.2))⟩ ∧
  (∀ keys h ext, ext ∈ (ch.2.2.2.1 keys h).map Prod.fst →
    ∀ m l vk, Interaction.putBits m l vk ∈ ext → l.C.length ≤ B)

/-- The equal-length condition on a choice: `StoreLen` from its two
    initial configurations.  The CTA analogue of `|m0| = |m1|` in the
    IND-CCA2 game; implied by a length-regular payload encoding
    (`choiceLen_of_payLenReg`). -/
def ChoiceLen {PKe SKe PK SK : Type} (ce : Cryptosystem Msg Msg Sig PKe SKe) (codec : Codec Msg Sig)
    (ell : Label) (fuel : Nat) (P : Keystore PK SK) (ch : Choice Msg PK SK) : Prop :=
  StoreLen ce codec ell fuel
    ⟨startLabel P, clearanceLabel P, .app ch.1 (.val (.labeled ch.2.1.1 ch.2.1.2))⟩
    ⟨startLabel P, clearanceLabel P, .app ch.1 (.val (.labeled ch.2.2.1.1 ch.2.2.1.2))⟩

theorem choiceLen_of_payLenReg {PKe SKe PK SK : Type} {ce : Cryptosystem Msg Msg Sig PKe SKe}
    {codec : Codec Msg Sig} {ell : Label} {fuel B : Nat} {P : Keystore PK SK}
    {ch : Choice Msg PK SK} (h : ChoiceOK ell fuel B P ch) (hp : PayLenReg ce codec) :
    ChoiceLen ce codec ell fuel P ch := storeLen_of_payLenReg h.2.2.1 hp

theorem Rel_refl {α : Type} (D : Dist α) : Rel (fun x y => x = y) D D := fun F G hFG =>
  Dist.prob_bind_congr fun x _ => hFG x x rfl

section Main
variable [DecidableEq Msg] (ce : Cryptosystem Msg Msg Sig PKe SKe)
  (sg : Cryptosystem Msg Msg Sig PKs SKs) (codec : Codec Msg Sig)

/-- **Perfect simulation.**  With challenge bit `b`, the simulator
    (under its lazy LR-CCA semantics) outputs the guess of the CTA
    experiment `IND_b`. -/
theorem sim_exp (P0 : Keystore (PKe × PKs) (SKe × SKs))
    (A : Adversary Msg (PKe × PKs) (SKe × SKs)) (ps : List Principal) (j fuel B n : Nat)
    (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hS : ∀ sk m, Dist.totalWeight (sg.sign sk m) ≈ Frac.one)
    (hcorr : ∀ pk sk, (pk, sk) ∈ (ce.gen n).map Prod.fst → ∀ m c,
      c ∈ (ce.enc pk m).map Prod.fst → ce.dec sk c = m)
    (hdisj : ∀ p ∈ ps, p ∉ domPrins P0) (hpriv : ∀ e ∈ P0, e.2.2.isSome = true)
    (hA : ∀ P', P' ∈ (genKeystoreOf (pairCS ce sg) ps n).map Prod.fst →
      ∀ ch, ch ∈ (A ((P0 ++ P').map fun e => e.2.1)).map Prod.fst →
        ChoiceOK (authorityLabel P0) fuel B (P0 ++ P') ch)
    (hlenE : EncLenReg ce)
    (hlen : ∀ P', P' ∈ (genKeystoreOf (pairCS ce sg) ps n).map Prod.fst →
      ∀ ch, ch ∈ (A ((P0 ++ P').map fun e => e.2.1)).map Prod.fst →
        ChoiceLen ce codec (authorityLabel P0) fuel (P0 ++ P') ch)
    (b : Bool) :
    Dist.prob (Dist.bind (runL ce n b (simProg ce sg codec P0 A ps j fuel B n) [] [])
        fun r => Dist.pure r.1) (fun x => x) ≈
      Dist.prob (ctaExp (pairCS ce sg) codec P0 A ps j fuel n b) (fun x => x) := by
  apply Rel.prob_eq
  unfold simProg ctaExp
  simp only [runL, Dist.bind_assoc]
  refine Rel.same _ fun P' hP' => Rel.same _ fun ch hch => ?_
  obtain ⟨hv, hct, hgood, hSB⟩ := hA P' hP' ch hch
  have hlenS := hlen P' hP' ch hch
  obtain ⟨t, v0, v1, S, G⟩ := ch
  simp only [ChoiceLen] at hv hct hgood hSB hlenS ⊢
  rw [runL_bind, Dist.bind_assoc]
  have hsp : ∀ v : Val × Label, NI.spineOK (authorityLabel P0)
      (Term.app t (.val (.labeled v.1 v.2))) := fun v =>
    NI.spineOK_of_noComp (by simp [compTriples, hct])
  refine Rel.bind (sStepJ_rel ce sg codec n (authorityLabel P0) _ B b hE hlenE hS hcorr
    (low_unprotected P0 ps hdisj) (high_protected P0 ps hpriv) _ _ fuel hgood hlenS S hSB j
    (_, [], []) _ ?_) fun x rc hx => ?_
  · refine ⟨?_, rfl, rfl, rfl, rfl, rfl, ?_, ?_, NI.init_cfgEq hv, hsp v0, hsp v1, .init, ?_⟩
    · cases b <;> rfl
    · intro e he; cases he
    · intro e he; cases he
    · intro m l vk hm; cases hm
  · simp only [runL, Dist.bind_assoc, Dist.bind_pure_left_dist]
    rw [hx.sck, ← hx.hist, show sAdvKeys (simCK _ rc.ck) = advKeys _ rc.ck from
      sAdvKeys_simCK _ rc.ck 0]
    have := Rel_refl (G (advKeys ((domPrins P0).filter (!ps.contains ·)) rc.ck) rc.hist)
    rw [← Dist.bind_pure_right (G (advKeys ((domPrins P0).filter (!ps.contains ·)) rc.ck) rc.hist)]
      at this
    rw [Dist.bind_pure_right] at this
    refine Rel.mono ?_ (fun x y h => h)
    have h2 : Rel (fun x y => x = y)
        (Dist.bind (G (advKeys ((domPrins P0).filter (!ps.contains ·)) rc.ck) rc.hist) Dist.pure)
        (G (advKeys ((domPrins P0).filter (!ps.contains ·)) rc.ck) rc.hist) := by
      rw [Dist.bind_pure_right]; exact this
    exact h2

/-- **Theorem 5.3, reduction form.**  The CTA advantage of `A` against
    the store over `pairCS ce sg` is at most `K * q` times the IND-CCA2
    advantage, against `ce`, of the explicit adversary obtained by
    compiling the simulator and applying the multi-key hybrid `cStar`. -/
theorem cta_le_cca [Inhabited Msg] (P0 : Keystore (PKe × PKs) (SKe × SKs))
    (A : Adversary Msg (PKe × PKs) (SKe × SKs)) (ps : List Principal) (j fuel B n : Nat)
    (hG : Dist.totalWeight (ce.gen n) ≈ Frac.one)
    (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hS : ∀ sk m, Dist.totalWeight (sg.sign sk m) ≈ Frac.one)
    (hcorr : ∀ pk sk, (pk, sk) ∈ (ce.gen n).map Prod.fst → ∀ m c,
      c ∈ (ce.enc pk m).map Prod.fst → ce.dec sk c = m)
    (hdisj : ∀ p ∈ ps, p ∉ domPrins P0) (hpriv : ∀ e ∈ P0, e.2.2.isSome = true)
    (hA : ∀ P', P' ∈ (genKeystoreOf (pairCS ce sg) ps n).map Prod.fst →
      ∀ ch, ch ∈ (A ((P0 ++ P').map fun e => e.2.1)).map Prod.fst →
        ChoiceOK (authorityLabel P0) fuel B (P0 ++ P') ch)
    (hlenE : EncLenReg ce)
    (hlen : ∀ P', P' ∈ (genKeystoreOf (pairCS ce sg) ps n).map Prod.fst →
      ∀ ch, ch ∈ (A ((P0 ++ P').map fun e => e.2.1)).map Prod.fst →
        ChoiceLen ce codec (authorityLabel P0) fuel (P0 ++ P') ch) :
    ctaAdv (pairCS ce sg) codec P0 A ps j fuel n ≤
      Frac.mul ⟨(j * B + 1) * (j * qLow fuel B + 1), 1, Nat.one_pos⟩
        (ccaAdvantage ce (cStar ce (j * B + 1)
          (fun pks => toC (simProg ce sg codec P0 A ps j fuel B n) pks 0 (j * qLow fuel B + 1))
          (Nat.succ_pos _) (Nat.succ_pos _) n) n) := by
  have h0 := sim_exp ce sg codec P0 A ps j fuel B n hE hS hcorr hdisj hpriv hA hlenE hlen false
  have h1 := sim_exp ce sg codec P0 A ps j fuel B n hE hS hcorr hdisj hpriv hA hlenE hlen true
  refine Frac.le_trans (Frac.le_of_equiv (Frac.absDiff_congr (Frac.equiv_symm h0)
    (Frac.equiv_symm h1))) ?_
  exact Prog.adv_le ce n hG hE _ _ _
    ((simProg_KB ce sg codec P0 A ps j fuel B n).mono (Nat.le_succ _))
    ((simProg_QB ce sg codec P0 A ps j fuel B n).mono (Nat.le_succ _))
    (Nat.succ_pos _) (Nat.succ_pos _)

/-- **Theorem 5.3, asymptotic form.**  For polynomially bounded numbers
    of low steps `j n`, fuel and label sizes, if the explicit IND-CCA2
    adversary has negligible advantage against `ce`, then the CTA
    advantage is negligible. -/
theorem cta_negligible [Inhabited Msg] (P0 : Keystore (PKe × PKs) (SKe × SKs))
    (A : Nat → Adversary Msg (PKe × PKs) (SKe × SKs)) (ps : List Principal)
    (j fuel B : Nat → Nat) (dK dq : Nat)
    (hKpoly : ∀ n, j n * B n + 1 ≤ (n + 1) ^ dK)
    (hqpoly : ∀ n, j n * qLow (fuel n) (B n) + 1 ≤ (n + 1) ^ dq)
    (hG : ∀ n, Dist.totalWeight (ce.gen n) ≈ Frac.one)
    (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hS : ∀ sk m, Dist.totalWeight (sg.sign sk m) ≈ Frac.one)
    (hcorr : ∀ n pk sk, (pk, sk) ∈ (ce.gen n).map Prod.fst → ∀ m c,
      c ∈ (ce.enc pk m).map Prod.fst → ce.dec sk c = m)
    (hdisj : ∀ p ∈ ps, p ∉ domPrins P0) (hpriv : ∀ e ∈ P0, e.2.2.isSome = true)
    (hA : ∀ n P', P' ∈ (genKeystoreOf (pairCS ce sg) ps n).map Prod.fst →
      ∀ ch, ch ∈ (A n ((P0 ++ P').map fun e => e.2.1)).map Prod.fst →
        ChoiceOK (authorityLabel P0) (fuel n) (B n) (P0 ++ P') ch)
    (hlenE : EncLenReg ce)
    (hlen : ∀ n P', P' ∈ (genKeystoreOf (pairCS ce sg) ps n).map Prod.fst →
      ∀ ch, ch ∈ (A n ((P0 ++ P').map fun e => e.2.1)).map Prod.fst →
        ChoiceLen ce codec (authorityLabel P0) (fuel n) (P0 ++ P') ch)
    (hneg : Negligible fun n => ccaAdvantage ce (cStar ce (j n * B n + 1)
      (fun pks => toC (simProg ce sg codec P0 (A n) ps (j n) (fuel n) (B n) n) pks 0
        (j n * qLow (fuel n) (B n) + 1)) (Nat.succ_pos _) (Nat.succ_pos _) n) n) :
    Negligible fun n => ctaAdv (pairCS ce sg) codec P0 (A n) ps (j n) (fuel n) n :=
  negligible_mono (fun n => Frac.le_trans
      (cta_le_cca ce sg codec P0 (A n) ps (j n) (fuel n) (B n) n (hG n) hE hS (hcorr n) hdisj hpriv
        (hA n) hlenE (hlen n))
      (Frac.mul_nat_le (by rw [Nat.pow_add]; exact Nat.mul_le_mul (hKpoly n) (hqpoly n)) _))
    (negligible_mul_poly (dK + dq) hneg)

end Main

end Sim

#print axioms Sim.cta_le_cca
#print axioms Sim.cta_negligible
