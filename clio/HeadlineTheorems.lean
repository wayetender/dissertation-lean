import CTAGame

/-!
# The two headline theorems

This is the short entry point to the Clio formalisation.  It hoists
the two headline theorems of Chapter 5 of Lucas Waye's dissertation
*Composable Enhancements for Gradual Assurances* (Harvard, June 2017),
based on the CCS 2017 Clio paper, out of the million-line
`CTAGame.lean` so that the statements can be read and analysed on
their own.  Everything below is either a `#check` of a definition in
`CTAGame.lean` or a restatement proved by an existing theorem there.
No new proof content is introduced in this file.

Snapshot: 2026-12-15, merged through §1304 of the work order in
`CTAGame.lean` (1,035,130 lines).  Section numbers §N are this
project's work order, not dissertation sections.  The full section
table is in `SECTIONS.md`; status and checking instructions are in
`README.md`.

## Honest status, in one paragraph

The paper's Theorems 5.3 and 5.4 are **not** proved here in their
original unrestricted form.  The original game-sketch statements
(`ctaSecurityTheorem`, `leveragedForgeryTheorem` below) are retained
as `Prop`-valued definitions; as formalised in the original sketch
the model was too thin to support them, which is a finding about the
sketch, not about the paper.  What is proved is a corrected,
conditional, polynomial-time form of Theorem 5.3
(`cta_secure_of_pptM_corrected`, §102, bundle §103) and conditional
forms of Theorem 5.4 whose remaining content is the counted item 7
below.  Across both headlines there are currently **7 outstanding
counted hypotheses**: named conditions that the frontier assembly
still carries and that the primitive guards (CPA/EUF security,
correctness, codec length, disciplines, arising genuineness) have
not been shown to supply.  They are listed with exact Lean names in
the last section of this file.  Only headline-theorem hypotheses are
counted; paper lemmas were proof scaffolding and do not keep an item
counted.
-/

/-! ## Theorem 5.3 (CTA Security): the original statement

Paper statement: if the cryptosystem Π is CPA-secure, then Clio
using Π is CTA-secure.  The adversary chooses a term and two
low-equivalent values; from the observable trace of the run it
guesses which value ran, and its advantage must be negligible.

In Lean the statement is the definition `ctaSecurityTheorem`:
`CPA_secure cs → CTA_secure M`.  It is stated, not proved, and the
unrestricted form is not recovered anywhere in `CTAGame.lean`. -/

#check @CTA_secure
#check @CPA_secure
#check @ctaSecurityTheorem

/-! ## Theorem 5.3: the corrected form that is proved

The proved form works over the concrete LIO model
`lioModel cs codec`, with real polynomial-time adversaries in the
`CostModelM` framework (§§92–100: budget plus stipulated efficiency;
there is no computational-cryptography framework in core Lean, so
one was built here).  It assumes the hypothesis bundle
`CTAPptHypothesesM` — ppt adversary, uniform bound hypotheses,
IK-CPA security, ppt CPA security, sampled-wrapper faithfulness and
support bounds, `CodecLength`, `CryptoCorrect`,
`GenuineCategoryKeys`, wrapper alignment, polynomial hybrid count,
and total-weight conditions — plus the layer-hybrid bridge
`LayerHybridBridgeM` and generation total weight one.  The
restated bundle `CTAPptHypothesesM2` (§103) packages the bridge and
the generation-weight condition as conjuncts. -/

#check @CTAPptHypothesesM
#check @CTAPptHypothesesM2
#check @CTA_secure_of_pptM
#check @LayerHybridBridgeM
#check @CPA_secure_pptM
#check @IKCPA_secureM
#check @CodecLength
#check @CryptoCorrect

/-- Theorem 5.3, corrected conditional ppt form, as proved in §102
    (`cta_secure_of_pptM_corrected`). -/
theorem headline53_corrected
    {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (hM : CTAPptHypothesesM cs codec)
    (hBridgeM : LayerHybridBridgeM cs codec)
    (hWgen : ∀ n : Nat, Dist.totalWeight (cs.gen n) ≈ Frac.one) :
    CTA_secure (lioModel cs codec) :=
  cta_secure_of_pptM_corrected cs codec hM hBridgeM hWgen

/-- Theorem 5.3 from the restated bundle, as proved in §103
    (`cta_secure_of_pptM_of_bundleM2`).  Note the conclusion is the
    implication `CTA_secure_of_pptM cs codec`, i.e.
    `CTAPptHypothesesM cs codec → CTA_secure (lioModel cs codec)`. -/
theorem headline53_bundleM2
    {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (hM2 : CTAPptHypothesesM2 cs codec) :
    CTA_secure_of_pptM cs codec :=
  cta_secure_of_pptM_of_bundleM2 cs codec hM2

/-! ## Theorem 5.4 (Leveraged Forgery): the original statement

Paper statement: if Π is EUF-CMA-secure, then in the two-phase
leveraged-forgery game — a high-integrity first phase, then a
low-integrity second phase that sees the first phase's trace — the
adversary's chance of producing a fresh high-integrity value is
negligible.

In Lean the statement is the definition `leveragedForgeryTheorem`:
`EUF_CMA_secure cs → LF_secure M`.  It is stated, not proved, in
this unrestricted form. -/

#check @leveragedForgeryExperiment
#check @LF_secure
#check @EUF_CMA_secure
#check @leveragedForgeryTheorem
#check @EUF_secure_pptM

/-! ## Theorem 5.4: the conditional forms that are proved

The proved consumers take the counted item 7, `LFMixed1135`, as a
hypothesis.  In plain language `LFMixed1135` says: there is a
negligible slack such that the diagonal EUF advantage of the
sampled LF wrapper is negligible, the replay-win probability is
negligible, and eventually either every positive-weight generated
key pair satisfies the constancy/support/coverage conditions and
the simulation win is bounded by the verifying win, or the whole
experiment's total weight is at most the negligible slack.

Two consumers are merged.  `lfHeadline1420` additionally assumes
freshness, `P0.lookup p = none`.  `consumer1458` deletes freshness
at the price of the slack simulation route
`LFSimLeSlackRoute1458`: the genuine win is at most the simulated
win plus a negligible slack, at constancy entries.

Per Lucas's decision of 2026-12-15, the headline is being restated
to carry correctness plus nonempty signing support in place of
freshness (that is how the count went 9 → 8); at this snapshot the
restatement sections (§§1460/1465) are delivered but not yet merged
into `CTAGame.lean`, so they are not referenced here. -/

#check @LFMixed1135
#check @LFSimLeSlackRoute1458

/-- Theorem 5.4, conditional form with freshness, as proved in
    §1420 (`lfHeadline1420`): counted item 7 plus
    `P0.lookup p = none` give a negligible genuine-win
    probability. -/
theorem headline54_mixed_fresh
    {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : LFAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (p : Principal) (j j' : Nat)
    (h : LFMixed1135 cs codec A P0 p j j')
    (hfresh : P0.lookup p = none) :
    Negligible fun n =>
      Dist.prob
        (leveragedForgeryExperiment
          (lioModelPk539 cs codec) P0 A p j j' n)
        (fun b => b) :=
  lfHeadline1420 cs codec A P0 p j j' h hfresh

/-- Theorem 5.4, conditional form with freshness deleted at slack
    price, as proved in §1458 (`consumer1458`): counted item 7 plus
    the slack simulation route give a negligible genuine-win
    probability. -/
theorem headline54_mixed_slackRoute
    {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : LFAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (p : Principal) (j j' : Nat)
    (h : LFMixed1135 cs codec A P0 p j j')
    (hroute : LFSimLeSlackRoute1458 cs codec A P0 p j j') :
    Negligible fun n =>
      Dist.prob
        (leveragedForgeryExperiment
          (lioModelPk539 cs codec) P0 A p j j' n)
        (fun b => b) :=
  consumer1458 cs codec A P0 p j j' h hroute

/-! ## The 7 outstanding counted hypotheses

These are the named conditions the frontier assembly still carries.
Item 1 is the probB6/read-gap boundary content, item 2 the read
wrapper, item 3 read alignment, item 4 the unified size discipline
carried in the headline by Lucas's decision of 2026-12-14, item 5
the version remainder, item 6 uniformity/ppt assembly, and item 7
the LF mixed form above.  LF freshness is retired: correctness plus
nonempty signing support are carried in the LF headline instead
(see the note above; restatement delivered, merge pending).

1. **Boundary-gap negligibility carry.**  The first boundary gap
   (counted only when there are at least two hybrids) plus the
   last-gap residual are jointly negligible.  Per Lucas's decision
   of 2026-12-15 this is carried as one hypothesis, replacing the
   former items 1+4 (read-gap-last,
   `ReadGapLastOnlyDiscGapCpaCorrectTWBoundArising1048`, and
   ratio/missing-mass, `RatioMissingMassBoundArising1055`): a
   union/relocation of the owed boundary content, not a clean
   discharge.  The formal name is `BoundaryCarry1485` and the
   consumer is `consumer1485` (guards + negligible CPA sum +
   bridge + polynomial bound + this carry give negligible
   advantage, using neither former item); §1485 is delivered but
   not yet merged into `CTAGame.lean`, so below the carry is
   spelled out exactly with merged definitions
   (`hybridGap`, `hybridCount`).  It is equivalent to
   `GapZeroNegligible` together with residual negligibility.
2. **Read-wrapper version missing mass.**
   `ReadVersionMissingMass1063` — the read wrapper's
   version-missing mass is negligible: reads whose version does
   not match contribute negligibly.
3. **Read-run alignment.**
   `ReadRunsArisingBound1052` — under the uniform bound
   hypotheses, arising read runs align (the read-side analogue of
   run alignment).
4. **Unified absolute size discipline.**
   `AbsoluteTraceAndClauseSize1024` — output trace length and
   clause count are polynomially bounded.  No cost model here
   charges output trace length, label size or value types, so
   this is carried in the headline as one discipline.
5. **Version missing mass.**
   `VersionMissingMass1061` — the sampled wrapper's
   version-missing mass is negligible (the put-side version
   remainder).
6. **Uniformity/ppt assembly.**
   `SkeletonDeterministicBoundArising1056` /
   `UniformityArising1057` — two faces of one counted item: at
   genuinely arising instances the read skeleton is deterministic
   enough, and the uniformity data assemble, for the ppt
   consumer.
7. **LF mixed form.** `LFMixed1135` — see Theorem 5.4 above.

The definitions below merely package the seven at one CTA
adversary/keystore/principals/step-count and one LF
adversary/principal/step-counts, so the list can be `#check`ed and
analysed as a single proposition.  It is **not** claimed that this
package alone implies either headline: the proved consumers above
also spend bundle/guard hypotheses, and discharging or bypassing
these seven from the primitive guards is exactly the open work. -/

#check @GapZeroNegligible
#check @ReadVersionMissingMass1063
#check @ReadRunsArisingBound1052
#check @AbsoluteTraceAndClauseSize1024
#check @VersionMissingMass1061
#check @SkeletonDeterministicBoundArising1056
#check @UniformityArising1057
#check @LFMixed1135

/-- Counted item 1, the boundary-gap negligibility carry, spelled
    out with merged definitions: the first boundary gap (when
    `2 ≤ hybridCount`) plus the last gap
    (`hybridGap` at index `hybridCount - 1`) are jointly
    negligible.  Formal name in the delivered, not-yet-merged
    §1485: `BoundaryCarry1485`. -/
def BoundaryGapCarry
    {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j : Nat) : Prop :=
  Negligible fun n => Frac.add
    (if 2 ≤ hybridCount cs codec A P0 ps j n then
      hybridGap cs codec A P0 ps j n 0
    else Frac.zero)
    (hybridGap cs codec A P0 ps j n
      (hybridCount cs codec A P0 ps j n - 1))

/-- The 7 outstanding counted hypotheses, packaged.  Items 1–6 at
    the CTA adversary `A`, keystore `P0`, principals `ps` and step
    count `j`; item 7 at the LF adversary `A'`, the same keystore,
    principal `p` and step counts `j`, `j'`.  Packaging only: no
    supply or headline implication is claimed. -/
def CountedSeven
    {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (A' : LFAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) (p : Principal) (j j' : Nat) : Prop :=
  BoundaryGapCarry cs codec A P0 ps j ∧
  ReadVersionMissingMass1063 cs codec A P0 ps j ∧
  ReadRunsArisingBound1052 cs codec A P0 ps j ∧
  AbsoluteTraceAndClauseSize1024 cs codec A P0 ps j ∧
  VersionMissingMass1061 cs codec A P0 ps j ∧
  SkeletonDeterministicBoundArising1056 cs codec A P0 ps j ∧
  UniformityArising1057 cs codec A P0 ps j ∧
  LFMixed1135 cs codec A' P0 p j j'

#check @BoundaryGapCarry
#check @CountedSeven
#print axioms headline53_corrected
#print axioms headline53_bundleM2
#print axioms headline54_mixed_fresh
#print axioms headline54_mixed_slackRoute
