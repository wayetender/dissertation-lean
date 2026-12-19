import Cost
import Headline
import ForgeryThm
import Example

/-! # Theorems 5.3 and 5.4 from security against a class

The reduction-form theorems (`Store.cta_le_cca`,
`Forgery.lfK_le_euf_cca`) bound the Clio adversary's advantage by the
advantages of explicit adversaries.  Here those adversaries are
packaged as families indexed by the security parameter, and the
theorems are restated with a security assumption on the schemes
instead of hypotheses about the specific adversaries.

* The families.  `simFam`, `wrapFam`: the IND-CCA2 adversaries of
  Theorem 5.3, making `simQ` and `wrapQ` decryption queries;
  `forgeFam`: the uniform mixture (`Cost.mixF`) of the forgers
  `forgerAt i`.  `lfWrapFam`, `catFam`, `lfFam`: the same for
  Theorem 5.4.
* Class-relative forms (`ctaBound_negligible_for`,
  `lfBound_negligible_for`): for any classes of adversary families
  that contain these families, security of `ce` and `sg` against the
  classes makes the bounds negligible.  A reader with a notion of
  efficient family instantiates the classes and owes the membership of
  the six families, which is read off their definitions.
* Query-class forms, with no hypothesis about a specific adversary:
  `cta_secure`, `cta_secure_typed` (Theorem 5.3) and `lfK_secure`,
  `lfP_secure` (Theorem 5.4) from `Cost.CCASecure ce` and
  `Cost.EUFSecure sg`.  The reductions stay in the class because their
  query bounds are polynomial: `poly_simQ`, `poly_wrapQ`, and
  `K n + 1` for Theorem 5.4; the loss factors are polynomial
  (`poly_simLoss`, `poly_wrapLoss`).  The number of honest principals
  and, in Theorem 5.4, the number `K n` of category keys may grow
  polynomially: `Cost.sum_le_mixF` turns the sums of forger advantages
  into single advantages.

What is charged is the number of decryption queries.  Signing queries
of the forgers are not bounded (the forgers run the whole experiment,
and no bound on its signing requests is proved), so the EUF-CMA
assumption is `Cost.EUFSecure`, over all forgers.  Local computation
is not charged anywhere.  The query-class assumptions are statistical
and, for schemes that are correct, degenerate
(`Cost.len_inj_of_ccaSecure`, `Cost.not_eufSecureQ`): under the
hypotheses of `cta_secure` all private keys are equal
(`cta_secure_degenerate`).  The query-class forms record that the
asymptotic argument composes; the content for real schemes is in the
reduction-form theorems and the class-relative forms.

`Ex`: a scheme that meets both notions (`null_secure`) and one that
meets neither (`sym_not_ccaSecure`, `sym_not_eufSecureQ`). -/

namespace Cost
open Store Forgery OP EUF CCA

variable {Msg Sig PKe SKe PKs SKs : Type}

/-! ## Query bounds and loss factors -/

/-- Decryption queries of the simulator adversary of Theorem 5.3. -/
def simQ (j fuel B : Nat → Nat) (n : Nat) : Nat := j n * Sim.qLow (fuel n) (B n) + 1

/-- Decryption queries of the wrap adversaries of Theorem 5.3. -/
def wrapQ (j B : Nat → Nat) (ps : Nat → List Principal) (n : Nat) : Nat :=
  j n * (B n * (ps n).length) + 1

section Poly
variable {j fuel B : Nat → Nat} {ps : Nat → List Principal}

theorem poly_simQ (hj : PolyBounded j) (hfuel : PolyBounded fuel) (hB : PolyBounded B) :
    PolyBounded (simQ j fuel B) :=
  (hj.mul (((PolyBounded.const 2).mul hB).add ((PolyBounded.const 2).mul (hfuel.mul hB)))).add
    (PolyBounded.const 1)

theorem poly_wrapQ (hj : PolyBounded j) (hB : PolyBounded B)
    (hps : PolyBounded fun n => (ps n).length) : PolyBounded (wrapQ j B ps) :=
  (hj.mul (hB.mul hps)).add (PolyBounded.const 1)

theorem poly_simLoss (hj : PolyBounded j) (hfuel : PolyBounded fuel) (hB : PolyBounded B) :
    PolyBounded fun n => (j n * B n + 1) * (j n * Sim.qLow (fuel n) (B n) + 1) :=
  ((hj.mul hB).add (PolyBounded.const 1)).mul (poly_simQ hj hfuel hB)

theorem poly_wrapLoss (hj : PolyBounded j) (hB : PolyBounded B)
    (hps : PolyBounded fun n => (ps n).length) :
    PolyBounded fun n => ((ps n).length + 1) * (j n * (B n * (ps n).length) + 1) :=
  (hps.add (PolyBounded.const 1)).mul (poly_wrapQ hj hB hps)

end Poly

section Thm
variable [DecidableEq Msg] [Inhabited SKe] [Inhabited SKs] [Inhabited Msg]
  (ce : Cryptosystem Msg Msg Sig PKe SKe) (sg : Cryptosystem Msg Msg Sig PKs SKs)
  (kc : KCodec Msg (PKe × PKs) (SKe × SKs)) (codec : Codec Msg Sig)
  (P0 : Keystore (PKe × PKs) (SKe × SKs))

/-! ## Theorem 5.3 -/

section CTA
variable (A : Nat → Adversary Msg Sig (PKe × PKs) (SKe × SKs)) (ps : Nat → List Principal)
  (j fuel B : Nat → Nat) (m0 : Msg)

/-- The simulator adversaries of Theorem 5.3, as a family. -/
def simFam (n : Nat) : CCAAdversary Msg Msg PKe (simQ j fuel B n) (simQ j fuel B n) :=
  cStar ce (j n * B n + 1)
    (fun pks => toC (simK ce sg kc codec P0 (A n) (ps n) (j n) (fuel n) (B n) n m0) pks 0
      (j n * Sim.qLow (fuel n) (B n) + 1)) (Nat.succ_pos _) (Nat.succ_pos _) n

/-- The wrap adversaries of Theorem 5.3, as a family. -/
def wrapFam (b' : Bool) (n : Nat) : CCAAdversary Msg Msg PKe (wrapQ j B ps n) (wrapQ j B ps n) :=
  cStar ce ((ps n).length + 1)
    (fun pks => toC (wrapAdv ce sg kc codec n P0 m0 (A n) (ps n) (j n) (fuel n)
      (j n * (B n * (ps n).length)) b') pks 0 (j n * (B n * (ps n).length) + 1))
    (Nat.succ_pos _) (Nat.succ_pos _) n

/-- The forgers of Theorem 5.3 for the honest principals, mixed
    uniformly, as a family. -/
def forgeFam (b' : Bool) (n : Nat) : SP PKs Msg Sig (Option (Msg × Sig)) :=
  mixF (ps n).length
    (fun i => forgerAt ce sg kc codec n (P0 := P0) m0 (A n) (j n) (fuel n) (ps n) i b') none

/-- **The bound of Theorem 5.3 is negligible, relative to a class.**
    If `ce` and `sg` are secure against classes that contain the
    simulator, wrap and forger families, and the parameters are
    polynomially bounded, then `ctaBound` is negligible. -/
theorem ctaBound_negligible_for
    (Cc : (q : Nat → Nat) → ((n : Nat) → CCAAdversary Msg Msg PKe (q n) (q n)) → Prop)
    (Ce : (Nat → SP PKs Msg Sig (Option (Msg × Sig))) → Prop)
    (hce : CCASecureFor Cc ce) (hsg : EUFSecureFor Ce sg)
    (hj : PolyBounded j) (hfuel : PolyBounded fuel) (hB : PolyBounded B)
    (hps : PolyBounded fun n => (ps n).length)
    (hsim : Cc _ (simFam ce sg kc codec P0 A ps j fuel B m0))
    (hwrap : ∀ b', Cc _ (wrapFam ce sg kc codec P0 A ps j fuel B m0 b'))
    (hforge : ∀ b', Ce (forgeFam ce sg kc codec P0 A ps j fuel m0 b')) :
    Negligible fun n => ctaBound ce sg kc codec P0 (A n) (ps n) (j n) (fuel n) (B n) n m0 := by
  have hg := negligible_add
    (negligible_mul_bounded (poly_simLoss hj hfuel hB) (hce _ _ hsim))
    (negligible_add
      (negligible_add (negligible_mul_bounded hps (hsg _ (hforge false)))
        (negligible_mul_bounded hps (hsg _ (hforge true))))
      (negligible_add (negligible_mul_bounded (poly_wrapLoss hj hB hps) (hce _ _ (hwrap false)))
        (negligible_mul_bounded (poly_wrapLoss hj hB hps) (hce _ _ (hwrap true)))))
  refine negligible_mono (fun n => ?_) hg
  unfold ctaBound
  exact Frac.add_le_add (Frac.le_refl _) (Frac.add_le_add
    (Frac.add_le_add (sum_le_mixF sg n _ _) (sum_le_mixF sg n _ _)) (Frac.le_refl _))

/-- **The bound of Theorem 5.3 is negligible** for query-secure
    schemes and polynomially bounded parameters. -/
theorem ctaBound_negligible (hce : CCASecure ce) (hsg : EUFSecure sg)
    (hj : PolyBounded j) (hfuel : PolyBounded fuel) (hB : PolyBounded B)
    (hps : PolyBounded fun n => (ps n).length) :
    Negligible fun n => ctaBound ce sg kc codec P0 (A n) (ps n) (j n) (fuel n) (B n) n m0 :=
  ctaBound_negligible_for ce sg kc codec P0 A ps j fuel B m0 _ _ hce hsg hj hfuel hB hps
    (poly_simQ hj hfuel hB) (fun _ => poly_wrapQ hj hB hps) fun _ => trivial

/-- **Theorem 5.3 (CTA security) from security of the schemes.**  If `ce` is
    `CCASecure` and `sg` is `EUFSecure`, then for polynomially bounded
    numbers of low steps, fuel, label sizes and honest principals the
    CTA advantage of every adversary family is negligible.  The
    remaining hypotheses are those of `Store.cta_le_cca`. -/
theorem cta_secure (hce : CCASecure ce) (hsg : EUFSecure sg)
    (hj : PolyBounded j) (hfuel : PolyBounded fuel) (hB : PolyBounded B)
    (hps : PolyBounded fun n => (ps n).length)
    (hG : ∀ n, Dist.totalWeight (ce.gen n) ≈ Frac.one)
    (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hS : ∀ sk m, Dist.totalWeight (sg.sign sk m) ≈ Frac.one)
    (hcorr : ∀ n pk sk, (pk, sk) ∈ (ce.gen n).map Prod.fst → ∀ m c,
      c ∈ (ce.enc pk m).map Prod.fst → ce.dec sk c = m)
    (hlenK : ∀ sk, ce.len (kc.encSK sk) = ce.len m0)
    (hdisj : ∀ n, ∀ p ∈ ps n, p ∉ domPrins P0) (hdist : ∀ n, Distinct (ps n))
    (hpriv : ∀ e ∈ P0, e.2.2.isSome = true) (hcs : CSSub (pairCS ce sg))
    (hAS : ∀ n, (A n).Sub P0)
    (hA : ∀ n P', P' ∈ (genKeystoreOf (pairCS ce sg) (ps n) n).map Prod.fst →
      ∀ ch, ch ∈ (A n ((P0 ++ P').map fun e => e.2.1)).map Prod.fst →
        ChoiceOK (authorityLabel P0) (fuel n) (B n) (P0 ++ P') ch)
    (hlenE : Sim.EncLenReg ce)
    (hlen : ∀ n P', P' ∈ (genKeystoreOf (pairCS ce sg) (ps n) n).map Prod.fst →
      ∀ ch, ch ∈ (A n ((P0 ++ P').map fun e => e.2.1)).map Prod.fst →
        ChoiceLen ce codec (authorityLabel P0) (fuel n) (P0 ++ P') ch) :
    Negligible fun n => ctaAdv (pairCS ce sg) kc codec P0 (A n) (ps n) (j n) (fuel n) n :=
  negligible_mono (fun n => cta_le_cca ce sg kc codec P0 (A n) (ps n) (j n) (fuel n) (B n) n m0
      (hG n) hE hS (hcorr n) hlenK (hdisj n) (hdist n) hpriv hcs (hAS n) (hA n) hlenE (hlen n))
    (ctaBound_negligible ce sg kc codec P0 A ps j fuel B m0 hce hsg hj hfuel hB hps)

/-- **Theorem 5.3 from security of the schemes, typed form**: the
    program condition is the type checker and the length condition a
    length-regular codec, as in `Store.cta_le_cca_typed`. -/
theorem cta_secure_typed (hce : CCASecure ce) (hsg : EUFSecure sg)
    (hj : PolyBounded j) (hfuel : PolyBounded fuel) (hB : PolyBounded B)
    (hps : PolyBounded fun n => (ps n).length)
    (hG : ∀ n, Dist.totalWeight (ce.gen n) ≈ Frac.one)
    (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hS : ∀ sk m, Dist.totalWeight (sg.sign sk m) ≈ Frac.one)
    (hcorr : ∀ n pk sk, (pk, sk) ∈ (ce.gen n).map Prod.fst → ∀ m c,
      c ∈ (ce.enc pk m).map Prod.fst → ce.dec sk c = m)
    (hlenK : ∀ sk, ce.len (kc.encSK sk) = ce.len m0)
    (hdisj : ∀ n, ∀ p ∈ ps n, p ∉ domPrins P0) (hdist : ∀ n, Distinct (ps n))
    (hpriv : ∀ e ∈ P0, e.2.2.isSome = true) (hP0 : P0 ≠ [])
    (hcs : CSSub (pairCS ce sg)) (hAS : ∀ n, (A n).Sub P0)
    (hA : ∀ n P', P' ∈ (genKeystoreOf (pairCS ce sg) (ps n) n).map Prod.fst →
      ∀ ch, ch ∈ (A n ((P0 ++ P').map fun e => e.2.1)).map Prod.fst →
        ChoiceTyped (authorityLabel P0) (B n) (fuel n) ch)
    (hlenE : Sim.EncLenReg ce) (hlenP : Sim.PayLenReg ce codec) :
    Negligible fun n => ctaAdv (pairCS ce sg) kc codec P0 (A n) (ps n) (j n) (fuel n) n :=
  negligible_mono (fun n => cta_le_cca_typed ce sg kc codec P0 (A n) (ps n) (j n) (fuel n) (B n) n
      m0 (hG n) hE hS (hcorr n) hlenK (hdisj n) (hdist n) hpriv hP0 hcs (hAS n) (hA n) hlenE hlenP)
    (ctaBound_negligible ce sg kc codec P0 A ps j fuel B m0 hce hsg hj hfuel hB hps)

/-- **The query-class assumption is degenerate under the hypotheses of
    `cta_secure`.**  A correct `CCASecure` scheme has an injective
    length function, and encoded private keys have one length, so all
    private keys are equal. -/
theorem cta_secure_degenerate (hce : CCASecure ce)
    (hG : ∀ n, Dist.totalWeight (ce.gen n) ≈ Frac.one)
    (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hcorr : ∀ n pk sk, (pk, sk) ∈ (ce.gen n).map Prod.fst → ∀ m c,
      c ∈ (ce.enc pk m).map Prod.fst → ce.dec sk c = m)
    (hlenK : ∀ sk, ce.len (kc.encSK sk) = ce.len m0) (sk sk' : SKe × SKs) : sk = sk' := by
  have h := len_inj_of_ccaSecure ce hce hG hE hcorr _ _ ((hlenK sk).trans (hlenK sk').symm)
  have h' := kc.decSK_encSK sk
  rw [h, kc.decSK_encSK] at h'
  exact (Option.some.inj h').symm

end CTA

/-! ## Theorem 5.4 -/

section LF
variable (A : Nat → LFAdversary Msg Sig (PKe × PKs) (SKe × SKs)) (p : Principal)
  (j j' fuel K : Nat → Nat) (m0 : Msg)

/-- The wrap adversaries of Theorem 5.4, as a family. -/
def lfWrapFam (n : Nat) : CCAAdversary Msg Msg PKe (K n + 1) (K n + 1) :=
  cStar ce 2
    (fun pks => toC (lfWrapAdv ce sg kc codec n P0 m0 (A n) p (j n) (j' n) (fuel n) (K n)) pks 0
      (K n + 1)) (Nat.succ_pos _) (Nat.succ_pos _) n

/-- The forgers against the first `K n` category signing keys, mixed
    uniformly, as a family. -/
def catFam (n : Nat) : SP PKs Msg Sig (Option (Msg × Sig)) :=
  mixF (K n) (fun i => catF ce sg kc codec n P0 m0 (A n) p (j n) (j' n) (fuel n) i (K n)) none

/-- The forgers against `p`'s principal signing key, as a family. -/
def lfFam (n : Nat) : SP PKs Msg Sig (Option (Msg × Sig)) :=
  lfF ce sg kc codec n P0 m0 (A n) p (j n) (j' n) (fuel n)

/-- **The bound of Theorem 5.4 is negligible, relative to a class**
    that contains the wrap and forger families, for a polynomially
    bounded number `K n` of category keys. -/
theorem lfBound_negligible_for
    (Cc : (q : Nat → Nat) → ((n : Nat) → CCAAdversary Msg Msg PKe (q n) (q n)) → Prop)
    (Ce : (Nat → SP PKs Msg Sig (Option (Msg × Sig))) → Prop)
    (hce : CCASecureFor Cc ce) (hsg : EUFSecureFor Ce sg) (hK : PolyBounded K)
    (hwrap : Cc _ (lfWrapFam ce sg kc codec P0 A p j j' fuel K m0))
    (hcat : Ce (catFam ce sg kc codec P0 A p j j' fuel K m0))
    (hlf : Ce (lfFam ce sg kc codec P0 A p j j' fuel m0)) :
    Negligible fun n =>
      lfBound ce sg kc codec n P0 m0 (A n) p (j n) (j' n) (fuel n) (K n) := by
  have hg := negligible_add
    (negligible_add (negligible_mul_bounded hK (hsg _ hcat)) (hsg _ hlf))
    (negligible_mul_bounded ((PolyBounded.const 2).mul (hK.add (PolyBounded.const 1)))
      (hce _ _ hwrap))
  refine negligible_mono (fun n => ?_) hg
  unfold lfBound
  exact Frac.add_le_add (Frac.add_le_add (sum_le_mixF sg n _ _) (Frac.le_refl _)) (Frac.le_refl _)

/-- **Theorem 5.4 (leveraged forgery) from security of the schemes.**
    If `ce` is `CCASecure` and `sg` is `EUFSecure`, the probability of
    a forgery while at most `K n` category keys are created is
    negligible, for polynomially bounded `K`.  The remaining hypotheses
    are those of `Forgery.lfK_le_euf_cca`; the numbers of steps and the
    fuel are not restricted. -/
theorem lfK_secure (hce : CCASecure ce) (hsg : EUFSecure sg) (hK : PolyBounded K)
    (hG : ∀ n, Dist.totalWeight (ce.gen n) ≈ Frac.one)
    (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hcorr : ∀ n pk sk, (pk, sk) ∈ ((pairCS ce sg).gen n).map Prod.fst → ∀ m c,
      c ∈ ((pairCS ce sg).enc pk m).map Prod.fst → (pairCS ce sg).dec sk c = m)
    (hlen : ∀ sk, ce.len (kc.encSK sk) = ce.len m0)
    (hp : p ∉ domPrins P0) (hpriv : ∀ e ∈ P0, e.2.2.isSome = true)
    (hcs : CSSub (pairCS ce sg)) (hA : ∀ n, (A n).Sub P0)
    (hA2 : ∀ n, LFAdversary.CompFree P0 (A n)) :
    Negligible fun n =>
      lfAdvK (pairCS ce sg) kc codec n P0 (A n) p (j n) (j' n) (fuel n) (K n) :=
  negligible_mono (fun n => lfK_le_euf_cca ce sg kc codec n P0 m0 (A n) p (j n) (j' n) (fuel n)
      (K n) (hG n) hE (hcorr n) hlen hp hpriv hcs (hA n) (hA2 n))
    (lfBound_negligible_for ce sg kc codec P0 A p j j' fuel K m0 _ _ hce hsg hK
      (hK.add (PolyBounded.const 1)) trivial trivial)

/-- **Theorem 5.4 for the full winning probability**, when the
    experiment never creates more than `K n` category keys. -/
theorem lfP_secure (hce : CCASecure ce) (hsg : EUFSecure sg) (hK : PolyBounded K)
    (hG : ∀ n, Dist.totalWeight (ce.gen n) ≈ Frac.one)
    (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hcorr : ∀ n pk sk, (pk, sk) ∈ ((pairCS ce sg).gen n).map Prod.fst → ∀ m c,
      c ∈ ((pairCS ce sg).enc pk m).map Prod.fst → (pairCS ce sg).dec sk c = m)
    (hlen : ∀ sk, ce.len (kc.encSK sk) = ce.len m0)
    (hp : p ∉ domPrins P0) (hpriv : ∀ e ∈ P0, e.2.2.isSome = true)
    (hcs : CSSub (pairCS ce sg)) (hA : ∀ n, (A n).Sub P0)
    (hA2 : ∀ n, LFAdversary.CompFree P0 (A n))
    (hkeys : ∀ n r,
      r ∈ (lfRun (pairCS ce sg) kc codec n P0 (A n) p (j n) (j' n) (fuel n)).map Prod.fst →
        r.2.2.length ≤ K n) :
    Negligible fun n => lfAdvP (pairCS ce sg) kc codec n P0 (A n) p (j n) (j' n) (fuel n) :=
  negligible_mono (fun n => lfP_le_of_keys ce sg kc codec n P0 m0 (A n) p (j n) (j' n) (fuel n)
      (K n) (hG n) hE (hcorr n) hlen hp hpriv hcs (hA n) (hA2 n) (hkeys n))
    (lfBound_negligible_for ce sg kc codec P0 A p j j' fuel K m0 _ _ hce hsg hK
      (hK.add (PolyBounded.const 1)) trivial trivial)

end LF

end Thm

/-! ## Witnesses -/

namespace Ex
open Store.Regress Store.Example

/-- A scheme that meets both notions: the identity "encryption" on
    `Nat` with length `id`, and a signature scheme that never verifies.
    It is correct as an encryption scheme; it is `CCASecure` only
    because the length of a message determines the message. -/
def nullCS : Cryptosystem Nat Nat Unit Unit Unit where
  gen := fun _ => Dist.pure ((), ())
  enc := fun _ m => Dist.pure m
  dec := fun _ c => c
  sign := fun _ _ => Dist.pure ()
  verify := fun _ _ _ => false
  len := id

/-- **The notions are satisfiable.** -/
theorem null_secure : CCASecure nullCS ∧ EUFSecure nullCS :=
  ⟨ccaSecure_of_len_inj nullCS _ fun _ _ h => h, eufSecure_of_no_verify nullCS _ fun _ _ _ => rfl⟩

/-- **`CCASecure` is not true of every scheme**: the symbolic scheme of
    `Sym.lean` is correct and has distinct messages of equal length. -/
theorem sym_not_ccaSecure : ¬ CCASecure symCS := fun h =>
  SM.noConfusion (len_inj_of_ccaSecure symCS h weight_gen (fun _ _ => weight_pure _) sym_corr_ce
    .junk (.key 0) rfl)

/-- **`EUFSecureQ` is not true of every scheme**: in the symbolic
    scheme a verification key is its own signature. -/
theorem sym_not_eufSecureQ : ¬ EUFSecureQ symCS :=
  not_eufSecureQ symCS weight_gen fun _ pk _ _ => ⟨.junk, pk, by simp [symCS]⟩

end Ex

end Cost

#print axioms Cost.ctaBound_negligible_for
#print axioms Cost.cta_secure
#print axioms Cost.cta_secure_typed
#print axioms Cost.cta_secure_degenerate
#print axioms Cost.lfBound_negligible_for
#print axioms Cost.lfK_secure
#print axioms Cost.lfP_secure
#print axioms Cost.Ex.null_secure
#print axioms Cost.Ex.sym_not_ccaSecure
#print axioms Cost.Ex.sym_not_eufSecureQ
