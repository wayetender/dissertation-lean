import KForgery

/-! # Theorem 5.4 over `KStore`: forged category-key entries

The second term of the first hop (`KForgery.lf_le_ideal`): the ideal
run of the leveraged-forgery experiment ends with a *forged
category-key entry* in the store, i.e. an entry for a protected
category whose signature verifies under the key of the honest principal
`p` although its content was never signed with `p`'s principal key.

* `lfTree_congr`: the two phases depend on the honest keystore only
  through its public view.
* `lfF`: the explicit forger against `p`'s **principal signing key**.
  It generates `p`'s encryption key pair, embeds the challenge
  verification key as `p`'s, runs the ideal experiment (the same tree,
  `GP.toSP`) against `KStore.hF` (the ideal key module with `p`'s
  signatures taken from the signing oracle), and outputs the first
  entry of the final store forged under `p`'s key.
* `forged_le_lfF`: `Pr[forged entry] ≤ eufAdv sg (lfF …)`. -/

namespace KForgery
open KStore OP GP EUF

variable {Msg Sig PKe SKe PKs SKs : Type}

/-! ## The honest keystore enters through its public view only -/

theorem domPrins_pv {PK SK : Type} (P : Keystore PK SK) :
    domPrins P = (pubView P).map (·.1) := by
  simp [domPrins, pubView, List.map_map]

theorem privPrins_pv {PK SK : Type} : ∀ P : Keystore PK SK,
    privPrins P = ((pubView P).filter (·.2.2)).map (·.1)
  | [] => rfl
  | e :: P => by
      have ih := privPrins_pv P
      simp only [privPrins, pubView] at ih ⊢
      simp only [List.map_cons, List.filter_cons]
      cases e.2.2.isSome <;> simp [ih]

theorem labels_pv {PK SK : Type} {P Q : Keystore PK SK} (h : pubView P = pubView Q) :
    startLabel P = startLabel Q ∧ clearanceLabel P = clearanceLabel Q := by
  simp only [startLabel, clearanceLabel, minFormula, maxFormula, domPrins_pv, privPrins_pv, h,
    and_self]

/-- The two phases depend on the honest keystore only through the
    public view of `P0 ++ P'`. -/
theorem lfTree_congr {PK SK : Type} (ks : KS Msg Sig PK SK) (cs : Cryptosystem Msg Msg Sig PK SK)
    (kc : KCodec Msg PK SK) (codec : Codec Msg Sig) (pv : PubView PK) (P0 : Keystore PK SK)
    {P1 P2 : Keystore PK SK} (h : pubView (P0 ++ P1) = pubView (P0 ++ P2))
    (a : LFChoice Msg Sig PK SK) (j j' fuel : Nat) :
    lfTree ks cs kc codec pv P0 P1 a j j' fuel = lfTree ks cs kc codec pv P0 P2 a j j' fuel := by
  obtain ⟨h1, h2⟩ := labels_pv h
  have e : lfPhase2 ks cs kc codec pv P0 P1 a j' fuel = lfPhase2 ks cs kc codec pv P0 P2 a j' fuel := by
    funext y1; simp only [lfPhase2, h2]
  simp only [lfTree, h1, h2, e]

/-! ## The ideal experiment as one distribution -/

section Joint
variable {PK SK : Type} [DecidableEq Msg] (cs : Cryptosystem Msg Msg Sig PK SK)
  (kc : KCodec Msg PK SK) (codec : Codec Msg Sig) (n : Nat) (P0 : Keystore PK SK)
  (A : LFAdversary Msg Sig PK SK) (p : Principal) (j j' fuel : Nat) (m0 : Msg)

/-- The two phases under the ideal policy, as a tree. -/
def idealLF (P' : Keystore PK SK) (a : LFChoice Msg Sig PK SK) : KM Msg Sig PK (Out Msg Sig PK) :=
  lfTree (ksIdeal cs kc (domPrins P0) P0 (pubView (P0 ++ P'))) cs kc codec (pubView (P0 ++ P'))
    P0 P' a j j' fuel

/-- The ideal experiment (with `cnt` fake wrappings) as one distribution
    of the honest keystore, the choice and the outcome. -/
def lfIdealJoint (cnt : Nat) :
    Dist (Keystore PK SK × LFChoice Msg Sig PK SK × (Out Msg Sig PK × IState Msg PK SK)) :=
  Dist.bind (genKeystoreOf cs [p] n) fun P' =>
    Dist.bind (A ((P0 ++ P').map fun e => e.2.1)) fun a =>
      Dist.bind (GP.run (hIdeal cs kc n P0 P' m0) (idealLF cs kc codec P0 j j' fuel P' a)
        ([], [], cnt)) fun r => Dist.pure (P', a, r)

theorem lfIdealWith_joint (cnt : Nat)
    (F : Keystore PK SK → Out Msg Sig PK × IState Msg PK SK → Dist Bool) :
    lfIdealWith cs kc codec n P0 A p j j' fuel m0 cnt F =
      Dist.bind (lfIdealJoint cs kc codec n P0 A p j j' fuel m0 cnt) fun x => F x.1 x.2.2 := by
  simp only [lfIdealWith, lfIdealJoint, idealLF, Dist.bind_assoc, Dist.bind_pure_left_dist]

end Joint

/-! ## The forger against `p`'s principal signing key -/

section PForger
variable [DecidableEq Msg] [Inhabited SKs] (ce : Cryptosystem Msg Msg Sig PKe SKe)
  (sg : Cryptosystem Msg Msg Sig PKs SKs) (kc : KCodec Msg (PKe × PKs) (SKe × SKs))
  (codec : Codec Msg Sig) (n : Nat) (P0 : Keystore (PKe × PKs) (SKe × SKs)) (m0 : Msg)
  (A : LFAdversary Msg Sig (PKe × PKs) (SKe × SKs)) (p : Principal) (j j' fuel : Nat)

/-- The honest keystore of the experiment: the single principal `p`. -/
theorem gen_single : genKeystoreOf (pairCS ce sg) [p] n =
    Dist.bind (ce.gen n) fun ke => Dist.bind (sg.gen n) fun k => Dist.pure (mkP [] p ke k []) := by
  simp only [genKeystoreOf, pairCS, Dist.bind_assoc, Dist.bind_pure_left_dist, mkP, List.nil_append]

/-- The forger before its output is extracted: `p`'s encryption keys,
    the challenge verification key as `p`'s, the ideal experiment
    against `hF`. -/
def lfFPre : SP PKs Msg Sig ((PKe × SKe) × PKs × LFChoice Msg Sig (PKe × PKs) (SKe × SKs) ×
    (Out Msg Sig (PKe × PKs) × IState Msg (PKe × PKs) (SKe × SKs))) :=
  .samp (ce.gen n) fun ke => .key fun pks =>
    .samp (A ((P0 ++ mkP [] p ke (pks, default) []).map
        fun e : Principal × ((PKe × PKs) × Option (SKe × SKs)) => e.2.1)) fun a =>
      (toSP (hF ce sg kc n P0 m0 (mkP [] p ke (pks, default) []) p)
        (idealLF (pairCS ce sg) kc codec P0 j j' fuel (mkP [] p ke (pks, default) []) a)
        ([], [], 0)).bind fun r => .ret (ke, pks, a, r)

/-- **The forger against `p`'s principal signing key**: the first
    category-key entry of the final store that is forged under `p`'s
    key. -/
def lfF : SP PKs Msg Sig (Option (Msg × Sig)) :=
  (lfFPre ce sg kc codec n P0 m0 A p j j' fuel).bind fun z =>
    .ret (extract sg kc P0 p (z.1.1, z.2.1) (z.2.2.2.1.2.1, z.2.2.2.2))

/-- The coupling of the ideal experiment with the forger's run. -/
def PRel (p : Principal)
    (x : Keystore (PKe × PKs) (SKe × SKs) × LFChoice Msg Sig (PKe × PKs) (SKe × SKs) ×
      (Out Msg Sig (PKe × PKs) × IState Msg (PKe × PKs) (SKe × SKs)))
    (y : ((PKe × SKe) × PKs × LFChoice Msg Sig (PKe × PKs) (SKe × SKs) ×
      (Out Msg Sig (PKe × PKs) × IState Msg (PKe × PKs) (SKe × SKs))) ×
      (Option (PKs × SKs) × List Msg)) : Prop :=
  ∃ ke k a r Qg, y = ((ke, k.1, a, r), (some k, Qg)) ∧ x = (mkP [] p ke k [], a, r) ∧
    ∀ m ∈ Qg, m ∈ r.2.2.1

/-- The ideal outcome determined by an outcome of the forger. -/
def pphi (p : Principal)
    (y : ((PKe × SKe) × PKs × LFChoice Msg Sig (PKe × PKs) (SKe × SKs) ×
      (Out Msg Sig (PKe × PKs) × IState Msg (PKe × PKs) (SKe × SKs))) ×
      (Option (PKs × SKs) × List Msg)) :
    Keystore (PKe × PKs) (SKe × SKs) × LFChoice Msg Sig (PKe × PKs) (SKe × SKs) ×
      (Out Msg Sig (PKe × PKs) × IState Msg (PKe × PKs) (SKe × SKs)) :=
  match y.2.1 with
  | some k => (mkP [] p y.1.1 k [], y.1.2.2.1, y.1.2.2.2)
  | none => ([], y.1.2.2.1, y.1.2.2.2)

theorem pv_dummy (ke : PKe × SKe) (k : PKs × SKs) :
    pubView (P0 ++ mkP [] p ke (k.1, default) []) = pubView (P0 ++ mkP [] p ke k []) := by
  simp [pubView, mkP]

variable {P0}

theorem lfF_rel (hp0 : p ∉ domPrins P0) :
    Rel (PRel p) (lfIdealJoint (pairCS ce sg) kc codec n P0 A p j j' fuel m0 0)
      (lrun sg n (lfFPre ce sg kc codec n P0 m0 A p j j' fuel) (none, [])) := by
  simp only [lfIdealJoint, gen_single, lfFPre, lrun, lrun_bind, Dist.bind_assoc,
    Dist.bind_pure_left_dist]
  refine Rel.same _ fun ke _ => Rel.same _ fun k _ => ?_
  have hpub : ((P0 ++ mkP [] p ke (k.1, default) []).map
      fun e : Principal × ((PKe × PKs) × Option (SKe × SKs)) => e.2.1) =
      (P0 ++ mkP [] p ke k []).map fun e => e.2.1 := by simp [mkP]
  rw [hpub]
  refine Rel.same _ fun a _ => ?_
  have htree : idealLF (pairCS ce sg) kc codec P0 j j' fuel (mkP [] p ke (k.1, default) []) a =
      idealLF (pairCS ce sg) kc codec P0 j j' fuel (mkP [] p ke k []) a := by
    simp only [idealLF, pv_dummy]
    exact lfTree_congr _ _ _ _ _ _ (pv_dummy P0 p ke k) _ _ _ _
  rw [htree]
  refine Rel.bind (Rel.symm' (toSP_rel sg n (FJ k)
    (fun q t st s hJ => hF_rel ce sg kc n m0 ke k hp0 (fun _ h => by cases h) q t st s hJ)
    (idealLF (pairCS ce sg) kc codec P0 j j' fuel (mkP [] p ke k []) a) ([], [], 0) (some k, [])
    ([], [], 0) ⟨rfl, rfl, fun _ h => by cases h⟩)) fun x y hxy => ?_
  obtain ⟨⟨y1, y2⟩, yk, Qg⟩ := y
  obtain ⟨e1, e2, e3, e4⟩ := hxy
  simp only at e1 e2 e3 e4
  subst e2 e3
  obtain ⟨x1, x2⟩ := x
  simp only at e1; subst e1
  exact Rel.pure ⟨ke, k, a, _, Qg, rfl, rfl, e4⟩

/-- **Forged category-key entries reduce to EUF-CMA** against `p`'s
    principal signing key: in the ideal leveraged-forgery experiment,
    the probability that the store ends with a forged category-key
    entry is at most the EUF-CMA advantage of `lfF`. -/
theorem forged_le_lfF (hp0 : p ∉ domPrins P0) :
    Dist.prob (lfIdealWith (pairCS ce sg) kc codec n P0 A p j j' fuel m0 0 fun P' r =>
        Dist.pure (hasForged (pairCS ce sg) kc P0 P' (r.1.2.1, r.2))) (fun b => b) ≤
      eufAdv sg n (lfF ce sg kc codec n P0 m0 A p j j' fuel) := by
  refine Frac.le_trans ?_ (Frac.le_of_equiv (Frac.equiv_symm (eufAdv_lazy sg n _)))
  rw [lfIdealWith_joint]
  unfold lfF
  rw [lrun_bind, Dist.bind_assoc]
  refine Rel.le (lfF_rel ce sg kc codec n m0 A p j j' fuel hp0) (pphi p)
    (fun x y hxy => ?_) fun x y hxy => ?_
  · obtain ⟨ke, k, a, r, Qg, rfl, rfl, -⟩ := hxy; rfl
  · obtain ⟨ke, k, a, r, Qg, rfl, rfl, hQ⟩ := hxy
    simp only [lrun, Dist.bind_pure_left_dist, fin]
    cases hf : hasForged (pairCS ce sg) kc P0 (mkP [] p ke k []) (r.1.2.1, r.2) with
    | false => exact Frac.zero_le _
    | true =>
        obtain ⟨i, hi, hfi⟩ := forged_some ce sg kc
          (mkP [] p ke k [], (⟨.val .unit, (.unit, ⟨[], [], []⟩), (.unit, ⟨[], [], []⟩),
            fun _ _ => [], fun _ _ => []⟩ : Choice Msg Sig (PKe × PKs) (SKe × SKs)),
            (r.1.2.1, r.2)) hf
        have hi0 : i = 0 := by simp [mkP] at hi; omega
        subst hi0
        simp only [forgedAt, mkP, List.nil_append, List.getElem?_cons_zero] at hfi
        cases hex : extract sg kc P0 p (ke.1, k.1) (r.1.2.1, r.2) with
        | none => rw [hex] at hfi; cases hfi
        | some ms =>
            obtain ⟨m, s⟩ := ms
            obtain ⟨it, -, ha⟩ := findSome?_some hex
            have hwin : eufWin sg k.1 (some (m, s)) Qg = true := by
              cases it with
              | skip => cases ha
              | putBits _ _ _ => cases ha
              | putCK c pk ws sg' =>
                  cases sg' with
                  | none => cases ha
                  | some s' =>
                      simp only [forgedFor] at ha
                      split at ha
                      · rename_i hc
                        cases ha
                        simp only [Bool.and_eq_true, Bool.not_eq_true',
                          decide_eq_false_iff_not] at hc
                        simp only [eufWin, hc.1.2, Bool.true_and, decide_eq_true_eq]
                        exact fun h => hc.2 (hQ _ h)
                      · cases ha
            rw [hwin]; exact Frac.le_refl _

end PForger

end KForgery

#print axioms KForgery.forged_le_lfF
