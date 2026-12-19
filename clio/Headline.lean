import SimStep
import Typing

/-! # Theorem 5.3 (CTA security), in reduction form

The last hop and the headline.

* `ideal_le_cca`: the two ideal experiments `ctaIdeal … Q0 false/true`
  (protected category keys by handle, forged entries freeze the run,
  every wrapping of a protected key is fake) differ by at most `K · q`
  times the IND-CCA2 advantage, against `ce`, of the explicit adversary
  obtained from the two-sided simulator `simK` by the multi-key hybrid
  `cStar`, where `K = j·B + 1` and `q = j·qLow fuel B + 1`.  The budget
  `Q0 ≥ j·(B·|ps|)` of fake wrappings is never exhausted: a low step
  creates at most `B` category keys, each wrapped for at most `|ps|`
  honest principals.
* `cta_le_cca`: with `cta_le_fake` (`Wrap.lean`), the CTA advantage is
  at most that, plus the EUF-CMA advantages of the forgers for the
  honest principals, plus the IND-CCA2 advantages of the two wrap
  adversaries.  `cta_negligible` is the asymptotic form.
* `cta_le_cca_typed`: the program hypothesis from the type checker of
  `Typing.lean` (`ChoiceTyped`); the length hypothesis from a
  length-regular payload encoding (`Sim.PayLenReg`).

Hypotheses on the adversary's choices (`ChoiceOK`): low-equivalent
inputs, no `comp` node, `Sim.Good` (typed returns, termination within
`fuel`, flat stores of at most `B` categories, flat fetch keys), flat
fetch defaults (`GoodD`: the type check of `fetch` is structural),
and a strategy that writes labels of at most `B`
confidentiality categories. -/

namespace Store
open OP GP CCA

variable {Msg Sig PKe SKe PKs SKs : Type}

/-! ## Protected categories and confidentiality -/

theorem filter_nil_contains (l : List Principal) :
    l.filter (fun p => !([] : List Principal).contains p) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.filter_cons, ih]

/-- Every category of a confidentiality-low label has an adversary member. -/
theorem low_unprotected {PK SK : Type} (P0 : Keystore PK SK) (l : Label)
    (h : confLe l.C (authorityLabel P0).C) :
    ∀ cl ∈ l.C, protectedCat (domPrins P0) cl = false := by
  have := Sim.low_unprotected P0 [] (fun _ h => by cases h) l h
  rw [filter_nil_contains] at this
  exact this

/-- A confidentiality-high label has a protected category. -/
theorem high_protected {PK SK : Type} (P0 : Keystore PK SK)
    (hpriv : ∀ e ∈ P0, e.2.2.isSome = true) (l : Label)
    (h : ¬ confLe l.C (authorityLabel P0).C) :
    ∃ cl ∈ l.C, protectedCat (domPrins P0) cl = true := by
  have := Sim.high_protected P0 [] hpriv l h
  rw [filter_nil_contains] at this
  exact this

/-- Correctness of the pair scheme from correctness of `ce`. -/
theorem pairCS_corr (ce : Cryptosystem Msg Msg Sig PKe SKe) (sg : Cryptosystem Msg Msg Sig PKs SKs)
    (n : Nat) (hcorr : ∀ pk sk, (pk, sk) ∈ (ce.gen n).map Prod.fst → ∀ m c,
      c ∈ (ce.enc pk m).map Prod.fst → ce.dec sk c = m) :
    ∀ pk sk, (pk, sk) ∈ ((pairCS ce sg).gen n).map Prod.fst → ∀ m c,
      c ∈ ((pairCS ce sg).enc pk m).map Prod.fst → (pairCS ce sg).dec sk c = m := by
  intro pk sk hk m c hc
  simp only [pairCS] at hk
  obtain ⟨e, he, hk⟩ := (mem_bind_fst _ _ _).mp hk
  obtain ⟨s, -, hk⟩ := (mem_bind_fst _ _ _).mp hk
  have hk' : (pk, sk) = ((e.1, s.1), (e.2, s.2)) := by simpa [Dist.pure] using hk
  simp only [Prod.mk.injEq] at hk'
  obtain ⟨rfl, rfl⟩ := hk'
  exact hcorr e.1 e.2 he m c hc

/-! ## The hypothesis on the adversary's choices -/

/-- A choice `(t, v0, v1, S, G)` of the adversary is admissible for the
    keystore `P`: the inputs are low-equivalent (Def. 5.2), the program
    has no `comp` node, is `Sim.Good` from both initial configurations
    and fetches with flat defaults (`GoodD`), and the strategy writes
    labels of at most `B` confidentiality categories. -/
def ChoiceOK {PK SK : Type} (ell : Label) (fuel B : Nat) (P : Keystore PK SK)
    (ch : Choice Msg Sig PK SK) : Prop :=
  lowEquivC ell ch.2.1 ch.2.2.1 ∧ compTriples ch.1 = [] ∧
  Sim.Good ell fuel B
    ⟨startLabel P, clearanceLabel P, .app ch.1 (.val (.labeled ch.2.1.1 ch.2.1.2))⟩
    ⟨startLabel P, clearanceLabel P, .app ch.1 (.val (.labeled ch.2.2.1.1 ch.2.2.1.2))⟩ ∧
  GoodD ell fuel
    ⟨startLabel P, clearanceLabel P, .app ch.1 (.val (.labeled ch.2.1.1 ch.2.1.2))⟩
    ⟨startLabel P, clearanceLabel P, .app ch.1 (.val (.labeled ch.2.2.1.1 ch.2.2.1.2))⟩ ∧
  (∀ keys h ext, ext ∈ (ch.2.2.2.1 keys h).map Prod.fst →
    ∀ m l vk, Interaction.putBits m l vk ∈ ext → l.C.length ≤ B)

/-- The equal-length condition on a choice: `Sim.StoreLen` from its two
    initial configurations (the CTA analogue of `|m0| = |m1|`). -/
def ChoiceLen {PKe SKe PK SK : Type} (ce : Cryptosystem Msg Msg Sig PKe SKe) (codec : Codec Msg Sig)
    (ell : Label) (fuel : Nat) (P : Keystore PK SK) (ch : Choice Msg Sig PK SK) : Prop :=
  Sim.StoreLen ce codec ell fuel
    ⟨startLabel P, clearanceLabel P, .app ch.1 (.val (.labeled ch.2.1.1 ch.2.1.2))⟩
    ⟨startLabel P, clearanceLabel P, .app ch.1 (.val (.labeled ch.2.2.1.1 ch.2.2.1.2))⟩

theorem choiceLen_of_payLenReg {PKe SKe PK SK : Type} {ce : Cryptosystem Msg Msg Sig PKe SKe}
    {codec : Codec Msg Sig} {ell : Label} {fuel B : Nat} {P : Keystore PK SK}
    {ch : Choice Msg Sig PK SK} (h : ChoiceOK ell fuel B P ch) (hp : Sim.PayLenReg ce codec) :
    ChoiceLen ce codec ell fuel P ch := Sim.storeLen_of_payLenReg h.2.2.1 hp

section Main
variable [DecidableEq Msg] [Inhabited SKe] [Inhabited SKs] (ce : Cryptosystem Msg Msg Sig PKe SKe)
  (sg : Cryptosystem Msg Msg Sig PKs SKs) (kc : KCodec Msg (PKe × PKs) (SKe × SKs))
  (codec : Codec Msg Sig)

/-- **Perfect simulation.**  With challenge bit `b`, the simulator
    `simK` (under its lazy LR-CCA semantics) outputs the guess of the
    ideal CTA experiment of world `b`, provided the budget `Q0` of fake
    wrappings is at least `j * (B * |ps|)`. -/
theorem simK_exp (P0 : Keystore (PKe × PKs) (SKe × SKs))
    (A : Adversary Msg Sig (PKe × PKs) (SKe × SKs)) (ps : List Principal) (j fuel B n : Nat)
    (m0 : Msg) (Q0 : Nat) (hQ : j * (B * ps.length) ≤ Q0)
    (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hS : ∀ sk m, Dist.totalWeight (sg.sign sk m) ≈ Frac.one)
    (hcorr : ∀ pk sk, (pk, sk) ∈ (ce.gen n).map Prod.fst → ∀ m c,
      c ∈ (ce.enc pk m).map Prod.fst → ce.dec sk c = m)
    (hpriv : ∀ e ∈ P0, e.2.2.isSome = true)
    (hA : ∀ P', P' ∈ (genKeystoreOf (pairCS ce sg) ps n).map Prod.fst →
      ∀ ch, ch ∈ (A ((P0 ++ P').map fun e => e.2.1)).map Prod.fst →
        ChoiceOK (authorityLabel P0) fuel B (P0 ++ P') ch)
    (hlenE : Sim.EncLenReg ce)
    (hlen : ∀ P', P' ∈ (genKeystoreOf (pairCS ce sg) ps n).map Prod.fst →
      ∀ ch, ch ∈ (A ((P0 ++ P').map fun e => e.2.1)).map Prod.fst →
        ChoiceLen ce codec (authorityLabel P0) fuel (P0 ++ P') ch)
    (b : Bool) :
    Dist.prob (Dist.bind (runL ce n b (simK ce sg kc codec P0 A ps j fuel B n m0) [] [])
        fun r => Dist.pure r.1) (fun x => x) ≈
      Dist.prob (ctaIdeal (pairCS ce sg) kc codec P0 A ps j fuel n m0 Q0 b) (fun x => x) := by
  apply Rel.prob_eq
  unfold simK ctaIdeal ctaIdealWith
  simp only [runL, Dist.bind_assoc]
  refine Rel.same _ fun P' hP' => Rel.same _ fun ch hch => ?_
  obtain ⟨hv, hct, hgood, hgd, hSB⟩ := hA P' hP' ch hch
  have hlenS := hlen P' hP' ch hch
  have hPl : P'.length = ps.length := by
    rw [← (genKeystoreOf_spec (pairCS ce sg) n ps P' hP').1, List.length_map]
  obtain ⟨t, v0, v1, S, G⟩ := ch
  simp only [ChoiceLen] at hv hct hgood hgd hSB hlenS ⊢
  rw [runL_bind, Dist.bind_assoc]
  have hsp : ∀ v : Val × Label, NI.spineOK (authorityLabel P0)
      (Term.app t (.val (.labeled v.1 v.2))) := fun v =>
    NI.spineOK_of_noComp (by simp [compTriples, hct])
  refine Rel.bind (kStepJ_rel ce sg kc codec n P0 P' m0 (authorityLabel P0) B b hE hlenE hS hcorr
    (low_unprotected P0) (high_protected P0 hpriv) _ _ fuel hgood hgd hlenS (S (advSKs P0))
    (hSB _) j (_, [], []) (_, ([], [], Q0)) ?_) fun x y hx => ?_
  · refine ⟨?_, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, ?_⟩, rfl, ?_, ?_, NI.init_cfgEq hv, hsp v0,
      hsp v1, .init, ?_, ?_⟩
    · cases b <;> rfl
    · intro e he; cases he
    · intro e he; cases he
    · intro e he; cases he
    · intro m l vk hm; cases hm
    · show j * (B * P'.length) ≤ Q0
      rw [hPl]; exact hQ
  · simp only [runL, Dist.bind_assoc, Dist.bind_pure_left_dist]
    rw [Dist.bind_pure_right, ← hx.hist]
    exact Rel_refl _

/-- **The last hop of Theorem 5.3.**  The advantage in the ideal
    experiment with `Q0 ≥ j * (B * |ps|)` fake wrappings is at most
    `K * q` times the IND-CCA2 advantage, against `ce`, of the explicit
    adversary obtained by compiling the simulator `simK` and applying
    the multi-key hybrid `cStar`. -/
theorem ideal_le_cca [Inhabited Msg] (P0 : Keystore (PKe × PKs) (SKe × SKs))
    (A : Adversary Msg Sig (PKe × PKs) (SKe × SKs)) (ps : List Principal) (j fuel B n : Nat)
    (m0 : Msg) (Q0 : Nat) (hQ : j * (B * ps.length) ≤ Q0)
    (hG : Dist.totalWeight (ce.gen n) ≈ Frac.one)
    (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hS : ∀ sk m, Dist.totalWeight (sg.sign sk m) ≈ Frac.one)
    (hcorr : ∀ pk sk, (pk, sk) ∈ (ce.gen n).map Prod.fst → ∀ m c,
      c ∈ (ce.enc pk m).map Prod.fst → ce.dec sk c = m)
    (hpriv : ∀ e ∈ P0, e.2.2.isSome = true)
    (hA : ∀ P', P' ∈ (genKeystoreOf (pairCS ce sg) ps n).map Prod.fst →
      ∀ ch, ch ∈ (A ((P0 ++ P').map fun e => e.2.1)).map Prod.fst →
        ChoiceOK (authorityLabel P0) fuel B (P0 ++ P') ch)
    (hlenE : Sim.EncLenReg ce)
    (hlen : ∀ P', P' ∈ (genKeystoreOf (pairCS ce sg) ps n).map Prod.fst →
      ∀ ch, ch ∈ (A ((P0 ++ P').map fun e => e.2.1)).map Prod.fst →
        ChoiceLen ce codec (authorityLabel P0) fuel (P0 ++ P') ch) :
    Frac.absDiff (Dist.prob (ctaIdeal (pairCS ce sg) kc codec P0 A ps j fuel n m0 Q0 false) id)
        (Dist.prob (ctaIdeal (pairCS ce sg) kc codec P0 A ps j fuel n m0 Q0 true) id) ≤
      Frac.mul ⟨(j * B + 1) * (j * Sim.qLow fuel B + 1), 1, Nat.one_pos⟩
        (ccaAdvantage ce (cStar ce (j * B + 1)
          (fun pks => toC (simK ce sg kc codec P0 A ps j fuel B n m0) pks 0
            (j * Sim.qLow fuel B + 1))
          (Nat.succ_pos _) (Nat.succ_pos _) n) n) := by
  have h0 := simK_exp ce sg kc codec P0 A ps j fuel B n m0 Q0 hQ hE hS hcorr hpriv hA hlenE hlen
    false
  have h1 := simK_exp ce sg kc codec P0 A ps j fuel B n m0 Q0 hQ hE hS hcorr hpriv hA hlenE hlen
    true
  refine Frac.le_trans (Frac.le_of_equiv (Frac.absDiff_congr (Frac.equiv_symm h0)
    (Frac.equiv_symm h1))) ?_
  exact Prog.adv_le ce n hG hE _ _ _
    ((simK_KB ce sg kc codec P0 A ps j fuel B n m0).mono (Nat.le_succ _))
    ((simK_QB ce sg kc codec P0 A ps j fuel B n m0).mono (Nat.le_succ _))
    (Nat.succ_pos _) (Nat.succ_pos _)

/-- The sum of the bounds of `cta_le_cca`, for the security parameter
    `n`: the IND-CCA2 advantage of the simulator (data), the EUF-CMA
    advantages of the forgers (category-key entries) and the IND-CCA2
    advantages of the wrap adversaries (wrapped category keys). -/
def ctaBound [Inhabited Msg] (P0 : Keystore (PKe × PKs) (SKe × SKs))
    (A : Adversary Msg Sig (PKe × PKs) (SKe × SKs)) (ps : List Principal) (j fuel B n : Nat)
    (m0 : Msg) : Frac :=
  Frac.add
    (Frac.mul ⟨(j * B + 1) * (j * Sim.qLow fuel B + 1), 1, Nat.one_pos⟩
      (ccaAdvantage ce (cStar ce (j * B + 1)
        (fun pks => toC (simK ce sg kc codec P0 A ps j fuel B n m0) pks 0
          (j * Sim.qLow fuel B + 1))
        (Nat.succ_pos _) (Nat.succ_pos _) n) n))
    (Frac.add
      (Frac.add
        (Frac.sum ((List.range ps.length).map fun i =>
          EUF.eufAdv sg n (forgerAt ce sg kc codec n (P0 := P0) m0 A j fuel ps i false)))
        (Frac.sum ((List.range ps.length).map fun i =>
          EUF.eufAdv sg n (forgerAt ce sg kc codec n (P0 := P0) m0 A j fuel ps i true))))
      (Frac.add
        (Frac.mul ⟨(ps.length + 1) * (j * (B * ps.length) + 1), 1, Nat.one_pos⟩
          (ccaAdvantage ce (cStar ce (ps.length + 1)
            (fun pks => toC (wrapAdv ce sg kc codec n P0 m0 A ps j fuel (j * (B * ps.length)) false)
              pks 0 (j * (B * ps.length) + 1))
            (Nat.succ_pos _) (Nat.succ_pos _) n) n))
        (Frac.mul ⟨(ps.length + 1) * (j * (B * ps.length) + 1), 1, Nat.one_pos⟩
          (ccaAdvantage ce (cStar ce (ps.length + 1)
            (fun pks => toC (wrapAdv ce sg kc codec n P0 m0 A ps j fuel (j * (B * ps.length)) true)
              pks 0 (j * (B * ps.length) + 1))
            (Nat.succ_pos _) (Nat.succ_pos _) n) n))))

/-- **Theorem 5.3 (CTA security), reduction form.**  The CTA advantage of `A` against the store of
    `Store.lean` over `pairCS ce sg` is at most `ctaBound`:

    * `(j·B+1)·(j·qLow fuel B+1)` times the IND-CCA2 advantage, against
      `ce`, of the explicit adversary built from the simulator `simK`
      (the stored data);
    * plus the EUF-CMA advantages, against `sg`, of the explicit forgers
      for the honest principals (adversary-written category-key entries);
    * plus `(|ps|+1)·(j·B·|ps|+1)` times the IND-CCA2 advantages,
      against `ce`, of the two explicit wrap adversaries (the wrapped
      category private keys). -/
theorem cta_le_cca [Inhabited Msg] (P0 : Keystore (PKe × PKs) (SKe × SKs))
    (A : Adversary Msg Sig (PKe × PKs) (SKe × SKs)) (ps : List Principal) (j fuel B n : Nat)
    (m0 : Msg)
    (hG : Dist.totalWeight (ce.gen n) ≈ Frac.one)
    (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hS : ∀ sk m, Dist.totalWeight (sg.sign sk m) ≈ Frac.one)
    (hcorr : ∀ pk sk, (pk, sk) ∈ (ce.gen n).map Prod.fst → ∀ m c,
      c ∈ (ce.enc pk m).map Prod.fst → ce.dec sk c = m)
    (hlenK : ∀ sk, ce.len (kc.encSK sk) = ce.len m0)
    (hdisj : ∀ p ∈ ps, p ∉ domPrins P0) (hdist : Distinct ps)
    (hpriv : ∀ e ∈ P0, e.2.2.isSome = true) (hcs : CSSub (pairCS ce sg)) (hAS : A.Sub P0)
    (hA : ∀ P', P' ∈ (genKeystoreOf (pairCS ce sg) ps n).map Prod.fst →
      ∀ ch, ch ∈ (A ((P0 ++ P').map fun e => e.2.1)).map Prod.fst →
        ChoiceOK (authorityLabel P0) fuel B (P0 ++ P') ch)
    (hlenE : Sim.EncLenReg ce)
    (hlen : ∀ P', P' ∈ (genKeystoreOf (pairCS ce sg) ps n).map Prod.fst →
      ∀ ch, ch ∈ (A ((P0 ++ P').map fun e => e.2.1)).map Prod.fst →
        ChoiceLen ce codec (authorityLabel P0) fuel (P0 ++ P') ch) :
    ctaAdv (pairCS ce sg) kc codec P0 A ps j fuel n ≤
      ctaBound ce sg kc codec P0 A ps j fuel B n m0 :=
  Frac.le_trans
    (cta_le_fake ce sg kc codec n m0 A ps j fuel (j * (B * ps.length)) hG hE
      (pairCS_corr ce sg n hcorr) hlenK hdisj hdist hpriv hcs hAS)
    (Frac.add_le_add
      (ideal_le_cca ce sg kc codec P0 A ps j fuel B n m0 _ (Nat.le_refl _) hG hE hS hcorr hpriv hA
        hlenE hlen)
      (Frac.le_refl _))

end Main

/-! ## Asymptotic form -/

theorem negligible_sum {ι : Type} (f : ι → Nat → Frac) : ∀ (L : List ι),
    (∀ i ∈ L, Negligible (f i)) → Negligible fun n => Frac.sum (L.map fun i => f i n)
  | [], _ => negligible_zero
  | i :: L, h => negligible_add (h i (List.mem_cons_self _ _))
      (negligible_sum f L fun i' hi' => h i' (List.mem_cons_of_mem _ hi'))

section Asym
variable [DecidableEq Msg] [Inhabited SKe] [Inhabited SKs] [Inhabited Msg]
  (ce : Cryptosystem Msg Msg Sig PKe SKe) (sg : Cryptosystem Msg Msg Sig PKs SKs)
  (kc : KCodec Msg (PKe × PKs) (SKe × SKs)) (codec : Codec Msg Sig)

/-- **Theorem 5.3 (CTA security), asymptotic form.**  For polynomially bounded numbers of low steps,
    fuel and label sizes: if the explicit IND-CCA2 adversaries (the
    simulator and the two wrap adversaries) have negligible advantage
    against `ce` and the explicit forgers have negligible EUF-CMA
    advantage against `sg`, then the CTA advantage is negligible. -/
theorem cta_negligible (P0 : Keystore (PKe × PKs) (SKe × SKs))
    (A : Nat → Adversary Msg Sig (PKe × PKs) (SKe × SKs)) (ps : List Principal)
    (j fuel B : Nat → Nat) (m0 : Msg) (dK dq dw : Nat)
    (hKpoly : ∀ n, j n * B n + 1 ≤ (n + 1) ^ dK)
    (hqpoly : ∀ n, j n * Sim.qLow (fuel n) (B n) + 1 ≤ (n + 1) ^ dq)
    (hwpoly : ∀ n, (ps.length + 1) * (j n * (B n * ps.length) + 1) ≤ (n + 1) ^ dw)
    (hG : ∀ n, Dist.totalWeight (ce.gen n) ≈ Frac.one)
    (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hS : ∀ sk m, Dist.totalWeight (sg.sign sk m) ≈ Frac.one)
    (hcorr : ∀ n pk sk, (pk, sk) ∈ (ce.gen n).map Prod.fst → ∀ m c,
      c ∈ (ce.enc pk m).map Prod.fst → ce.dec sk c = m)
    (hlenK : ∀ sk, ce.len (kc.encSK sk) = ce.len m0)
    (hdisj : ∀ p ∈ ps, p ∉ domPrins P0) (hdist : Distinct ps)
    (hpriv : ∀ e ∈ P0, e.2.2.isSome = true) (hcs : CSSub (pairCS ce sg))
    (hAS : ∀ n, (A n).Sub P0)
    (hA : ∀ n P', P' ∈ (genKeystoreOf (pairCS ce sg) ps n).map Prod.fst →
      ∀ ch, ch ∈ (A n ((P0 ++ P').map fun e => e.2.1)).map Prod.fst →
        ChoiceOK (authorityLabel P0) (fuel n) (B n) (P0 ++ P') ch)
    (hlenE : Sim.EncLenReg ce)
    (hlen : ∀ n P', P' ∈ (genKeystoreOf (pairCS ce sg) ps n).map Prod.fst →
      ∀ ch, ch ∈ (A n ((P0 ++ P').map fun e => e.2.1)).map Prod.fst →
        ChoiceLen ce codec (authorityLabel P0) (fuel n) (P0 ++ P') ch)
    (hneg : Negligible fun n => ccaAdvantage ce (cStar ce (j n * B n + 1)
      (fun pks => toC (simK ce sg kc codec P0 (A n) ps (j n) (fuel n) (B n) n m0) pks 0
        (j n * Sim.qLow (fuel n) (B n) + 1)) (Nat.succ_pos _) (Nat.succ_pos _) n) n)
    (hnegW : ∀ b', Negligible fun n => ccaAdvantage ce (cStar ce (ps.length + 1)
      (fun pks => toC (wrapAdv ce sg kc codec n P0 m0 (A n) ps (j n) (fuel n)
        (j n * (B n * ps.length)) b') pks 0 (j n * (B n * ps.length) + 1))
      (Nat.succ_pos _) (Nat.succ_pos _) n) n)
    (hnegF : ∀ i b', Negligible fun n =>
      EUF.eufAdv sg n (forgerAt ce sg kc codec n (P0 := P0) m0 (A n) (j n) (fuel n) ps i b')) :
    Negligible fun n => ctaAdv (pairCS ce sg) kc codec P0 (A n) ps (j n) (fuel n) n := by
  have hg := negligible_add (negligible_mul_poly (dK + dq) hneg)
    (negligible_add
      (negligible_add
        (negligible_sum (fun i n => EUF.eufAdv sg n
          (forgerAt ce sg kc codec n (P0 := P0) m0 (A n) (j n) (fuel n) ps i false)) (List.range ps.length)
          fun i _ => hnegF i false)
        (negligible_sum (fun i n => EUF.eufAdv sg n
          (forgerAt ce sg kc codec n (P0 := P0) m0 (A n) (j n) (fuel n) ps i true)) (List.range ps.length)
          fun i _ => hnegF i true))
      (negligible_add (negligible_mul_poly dw (hnegW false))
        (negligible_mul_poly dw (hnegW true))))
  exact negligible_mono (fun n => Frac.le_trans
    (cta_le_cca ce sg kc codec P0 (A n) ps (j n) (fuel n) (B n) n m0 (hG n) hE hS (hcorr n) hlenK
      hdisj hdist hpriv hcs (hAS n) (hA n) hlenE (hlen n))
    (Frac.add_le_add
      (Frac.mul_nat_le (by rw [Nat.pow_add]; exact Nat.mul_le_mul (hKpoly n) (hqpoly n)) _)
      (Frac.add_le_add (Frac.le_refl _)
        (Frac.add_le_add (Frac.mul_nat_le (hwpoly n) _) (Frac.mul_nat_le (hwpoly n) _))))) hg

end Asym

end Store

/-! ## The program hypothesis from the type checker -/

namespace Typing
open OP Sim Store

section
variable {T : Label → LTy} {ell : Label} {B N : Nat}

theorem flat_of_base {τ : LTy} (h : baseTy τ = true) : flatTy τ = true := by
  cases τ <;> simp_all [baseTy, flatTy]

/-- A typed fetch redex has a default of base type. -/
theorem st_flatDef {c : LIOCfg} (h : St T ell B N c) : FlatDef c := by
  intro E k vd ld hf
  obtain ⟨τ, ht⟩ := typed_of_st h
  rw [← findRedex_plug hf] at ht
  obtain ⟨m, Γ, σ, hr⟩ := plug_any ht
  cases hr with
  | fetch h1 hk h2 ha =>
      cases h2 with
      | val e2 =>
          simp only [vty, LTy.labeled.injEq] at e2
          obtain ⟨rfl, rfl⟩ := e2
          rw [flat_vty]; exact flat_of_base ha

theorem goodD_of_st {fuel : Nat} (hN : N ≤ fuel) {a0 a1 : LIOCfg}
    (h0 : St T ell B N a0) (h1 : St T ell B N a1) : GoodD ell fuel a0 a1 := by
  have reach : ∀ c0 c1, Reach ell fuel a0 a1 c0 c1 → St T ell B N c0 ∧ St T ell B N c1 := by
    intro c0 c1 h
    induction h with
    | init => exact ⟨h0, h1⟩
    | step _ F0 F1 t0 t1 _ ih => exact ⟨(lowstep_st t0 hN ih.1).2, (lowstep_st t1 hN ih.2).2⟩
  refine ⟨fun c0 c1 hr F0 F1 t0 t1 _ => ?_⟩
  obtain ⟨w0, w1⟩ := reach c0 c1 hr
  exact ⟨fun i _ => st_flatDef (iter_st t0 i w0), fun i _ => st_flatDef (iter_st t1 i w1)⟩

end

/-- **Checked programs fetch with flat defaults** (`fetch` defaults
    have base type). -/
theorem goodD_of_typed (A : Ann) (ell : Label) (fuel B N : Nat) (lc lr : Label)
    (t : Term) (v0 v1 : Val) (l0 l1 : Label) (hlc : labelLeDec lc ell = true) (hN : N ≤ fuel)
    (h0 : WT A ell B N (.labeled (vty v0) l0) t = true)
    (h1 : WT A ell B N (.labeled (vty v1) l1) t = true) :
    GoodD ell fuel ⟨lc, lr, .app t (.val (.labeled v0 l0))⟩
      ⟨lc, lr, .app t (.val (.labeled v1 l1))⟩ := by
  obtain ⟨σ0, t0⟩ := (WT_sound h0).1
  obtain ⟨σ1, t1⟩ := (WT_sound h1).1
  exact goodD_of_st hN (.inl ⟨hlc, σ0, .app t0 (.val rfl)⟩) (.inl ⟨hlc, σ1, .app t1 (.val rfl)⟩)

end Typing

namespace Store
open OP GP CCA

variable {Msg Sig PKe SKe PKs SKs : Type}

/-- **The syntactic hypothesis on a choice** `(t, v0, v1, S, G)`: the
    inputs are low-equivalent; for some annotations and some bound
    `N ≤ fuel` on the high block bodies, `t` passes the checker
    `Typing.WT` at the type of either input; and the strategy writes
    labels of at most `B` confidentiality categories. -/
def ChoiceTyped {PK SK : Type} (ell : Label) (B fuel : Nat) (ch : Choice Msg Sig PK SK) : Prop :=
  lowEquivC ell ch.2.1 ch.2.2.1 ∧
  (∃ (A : Typing.Ann) (N : Nat), N ≤ fuel ∧
    Typing.WT A ell B N (.labeled (Typing.vty ch.2.1.1) ch.2.1.2) ch.1 = true ∧
    Typing.WT A ell B N (.labeled (Typing.vty ch.2.2.1.1) ch.2.2.1.2) ch.1 = true) ∧
  (∀ keys h ext, ext ∈ (ch.2.2.2.1 keys h).map Prod.fst →
    ∀ m l vk, Interaction.putBits m l vk ∈ ext → l.C.length ≤ B)

/-- A typed choice is admissible (`ChoiceOK`) for every keystore whose
    start label is below `ℓ`. -/
theorem choiceOK_of_typed {PK SK : Type} {ell : Label} {B fuel : Nat}
    (P : Keystore PK SK) {ch : Choice Msg Sig PK SK} (h : ChoiceTyped ell B fuel ch)
    (hP : labelLeDec (startLabel P) ell = true) : ChoiceOK ell fuel B P ch := by
  obtain ⟨h1, ⟨A, N, hf, w0, w1⟩, h4⟩ := h
  exact ⟨h1, (Typing.WT_sound w0).2, Typing.good_of_typed A ell fuel B N _ _ _ _ _ _ _ hP hf w0 w1,
    Typing.goodD_of_typed A ell fuel B N _ _ _ _ _ _ _ hP hf w0 w1, h4⟩

/-- **Theorem 5.3 for typed programs.**  As `cta_le_cca`, with the semantic hypotheses
    `ChoiceOK` / `ChoiceLen` replaced by the type checker
    (`ChoiceTyped`) and a length-regular payload encoding
    (`Sim.PayLenReg`); the adversary controls at least one principal. -/
theorem cta_le_cca_typed [DecidableEq Msg] [Inhabited SKe] [Inhabited SKs] [Inhabited Msg]
    (ce : Cryptosystem Msg Msg Sig PKe SKe) (sg : Cryptosystem Msg Msg Sig PKs SKs)
    (kc : KCodec Msg (PKe × PKs) (SKe × SKs)) (codec : Codec Msg Sig)
    (P0 : Keystore (PKe × PKs) (SKe × SKs))
    (A : Adversary Msg Sig (PKe × PKs) (SKe × SKs)) (ps : List Principal) (j fuel B n : Nat)
    (m0 : Msg)
    (hG : Dist.totalWeight (ce.gen n) ≈ Frac.one)
    (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hS : ∀ sk m, Dist.totalWeight (sg.sign sk m) ≈ Frac.one)
    (hcorr : ∀ pk sk, (pk, sk) ∈ (ce.gen n).map Prod.fst → ∀ m c,
      c ∈ (ce.enc pk m).map Prod.fst → ce.dec sk c = m)
    (hlenK : ∀ sk, ce.len (kc.encSK sk) = ce.len m0)
    (hdisj : ∀ p ∈ ps, p ∉ domPrins P0) (hdist : Distinct ps)
    (hpriv : ∀ e ∈ P0, e.2.2.isSome = true) (hP0 : P0 ≠ [])
    (hcs : CSSub (pairCS ce sg)) (hAS : A.Sub P0)
    (hA : ∀ P', P' ∈ (genKeystoreOf (pairCS ce sg) ps n).map Prod.fst →
      ∀ ch, ch ∈ (A ((P0 ++ P').map fun e => e.2.1)).map Prod.fst →
        ChoiceTyped (authorityLabel P0) B fuel ch)
    (hlenE : Sim.EncLenReg ce) (hlenP : Sim.PayLenReg ce codec) :
    ctaAdv (pairCS ce sg) kc codec P0 A ps j fuel n ≤
      ctaBound ce sg kc codec P0 A ps j fuel B n m0 := by
  have hne : privPrins P0 ≠ [] := by
    cases P0 with
    | nil => exact absurd rfl hP0
    | cons e P => simp [privPrins, List.filter_cons, hpriv e (List.mem_cons_self _ _)]
  have hok := fun P' hP' ch hch =>
    choiceOK_of_typed _ (hA P' hP' ch hch) (Sim.start_low P0 P' hne)
  exact cta_le_cca ce sg kc codec P0 A ps j fuel B n m0 hG hE hS hcorr hlenK hdisj hdist hpriv hcs
    hAS hok hlenE fun P' hP' ch hch => choiceLen_of_payLenReg (hok P' hP' ch hch) hlenP

/-! ## Instances: programs checked at the type of a secret bit -/

namespace Demo
open Regress (lh)

/-- The adversary choosing `t` on the secret bits `false`/`true` at
    `{p}`, with an arbitrary strategy and guesser. -/
def bitAdv {PK SK : Type} (t : Term) (S : List (Principal × SK) → Strategy Msg Sig PK)
    (G : List (Principal × SK) → Hist Msg Sig PK → Dist Bool) : Adversary Msg Sig PK SK :=
  fun _ => Dist.pure (t, (.bool false, lh), (.bool true, lh), S, G)

section
variable [DecidableEq Msg] [Inhabited SKe] [Inhabited SKs] [Inhabited Msg]
  (ce : Cryptosystem Msg Msg Sig PKe SKe) (sg : Cryptosystem Msg Msg Sig PKs SKs)
  (kc : KCodec Msg (PKe × PKs) (SKe × SKs)) (codec : Codec Msg Sig)
  (pka : PKe × PKs) (ska : SKe × SKs)
  (S : List (Principal × (SKe × SKs)) → Strategy Msg Sig (PKe × PKs))
  (G : List (Principal × (SKe × SKs)) → Hist Msg Sig (PKe × PKs) → Dist Bool) (j fuel n : Nat)
  (m0 : Msg)
  (hG : Dist.totalWeight (ce.gen n) ≈ Frac.one)
  (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
  (hS : ∀ sk m, Dist.totalWeight (sg.sign sk m) ≈ Frac.one)
  (hcorr : ∀ pk sk, (pk, sk) ∈ (ce.gen n).map Prod.fst → ∀ m c,
    c ∈ (ce.enc pk m).map Prod.fst → ce.dec sk c = m)
  (hlenK : ∀ sk, ce.len (kc.encSK sk) = ce.len m0)
  (hcs : CSSub (pairCS ce sg))
  (hSsub : ∀ keys h, Sub (S keys h))
  (hG1 : ∀ keys h, Dist.prob (G keys h) (fun b => b) ≤ Frac.one)
  (hSB : ∀ keys h ext, ext ∈ (S keys h).map Prod.fst →
    ∀ m l vk, Interaction.putBits m l vk ∈ ext → l.C.length ≤ 3)
  (hlenE : Sim.EncLenReg ce) (hlenP : Sim.PayLenReg ce codec)

/-- **The headline bound for any program that checks at the type of a
    secret bit**, from the type checker alone, for every `fuel ≥ N`
    (with `Typing.Demo.prog_WT`: the store/fetch/unlabel/relabel/store
    program, for every fuel).  The adversary holds the principal `a`;
    the secret is readable by the honest principal `p` only. -/
theorem bit_le_cca (t : Term) (A : Typing.Ann) (N : Nat) (hN : N ≤ fuel)
    (hW : Typing.WT A Typing.Demo.la 3 N (.labeled .bool lh) t = true) :
    ctaAdv (pairCS ce sg) kc codec [("a", (pka, some ska))] (bitAdv t S G) ["p"] j fuel n ≤
      ctaBound ce sg kc codec [("a", (pka, some ska))] (bitAdv t S G) ["p"] j fuel 3 n m0 := by
  refine cta_le_cca_typed ce sg kc codec _ _ _ j fuel 3 n m0 hG hE hS hcorr hlenK
    (by simp [domPrins]) ⟨fun h => (by cases h), trivial⟩ (by simp) (by simp) hcs ?_ ?_ hlenE hlenP
  · intro pubs ch hch
    rw [mem_pure hch]
    exact ⟨fun h => hSsub _ h, fun h => hG1 _ h⟩
  · intro P' _ ch hch
    have := mem_pure hch; subst this
    refine ⟨⟨rfl, rfl, fun hc => ?_⟩, ⟨A, N, hN, hW, hW⟩, hSB⟩
    exfalso
    have := hc (fun p => p == "a")
      (by simp [authorityLabel, maxFormula, privPrins, evalCNF, evalClause])
    simp [lh, evalCNF, evalClause] at this

/-- The bound for `Typing.Demo.progH`, which computes on the secret
    inside a `toLabeled` block, for every `fuel ≥ 18 = blk progH`. -/
theorem high_le_cca (hfuel : 18 ≤ fuel) :
    ctaAdv (pairCS ce sg) kc codec [("a", (pka, some ska))] (bitAdv Typing.Demo.progH S G) ["p"]
        j fuel n ≤
      ctaBound ce sg kc codec [("a", (pka, some ska))] (bitAdv Typing.Demo.progH S G) ["p"]
        j fuel 3 n m0 :=
  bit_le_cca ce sg kc codec pka ska S G j fuel n m0 hG hE hS hcorr hlenK hcs hSsub hG1 hSB hlenE
    hlenP _ Typing.Demo.AB _ (by rw [Typing.Demo.progH_blk]; exact hfuel) Typing.Demo.progH_WT

end

end Demo

end Store

#print axioms Store.Demo.high_le_cca
#print axioms Store.ideal_le_cca
#print axioms Store.cta_le_cca
#print axioms Store.cta_negligible
#print axioms Store.cta_le_cca_typed
