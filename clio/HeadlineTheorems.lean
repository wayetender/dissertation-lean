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

Snapshot: 2026-12-16, merged through §1714 in delivery order in
`CTAGame.lean` (1,307,305 lines).  Section numbers §N are this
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
forms of Theorem 5.4.  Per Lucas's decision of 2026-12-15 the LF
headline carries the scheme weight discipline (`SchemeTot1491`:
encryption, signing and generation each have total weight at most
1), which supplies the former LF mixed item; that item is retired.
Per Lucas's decision of 2026-12-16 the headline also carries
former item 3 in its natural form: arising read runs align
(`ReadRunsArisingBound1052`).  That retires it by carry, not by
discharge (count 6 → 5).  Per Lucas's decision of 2026-12-17
the headline also carries former items 2 and 6 in their natural
execution-level forms (§2213): version-mismatched reads
contribute only negligible CPA advantage, uniformly over the
read index (`NaturalRead2213`), and version-mismatched sampled
puts contribute only negligible sampled-wrapper advantage
(`NaturalSampled2213`).  That retires both by carry, not by
discharge (count 5 → 3); discharge attempts continue later.
Per Lucas's decision of 2026-12-17 the headline also carries
former item 5, unified size, and former item 7, uniformity, in
their natural forms (§1735, exactness §2214): arising trace
length and readable clause count are polynomially bounded
(`SizeNatural1735`), and at genuinely arising instances the
read skeleton is deterministic enough and the uniformity data
assemble, one guard with both faces (`UniformityNatural1735`).
That retires both by carry, not by discharge (count 3 → 1);
discharge attempts continue later.  The boundary item was then
kept counted: it is the strongest remaining ask, close to the
conclusion itself.
Per Lucas's decision of 2026-12-17 the Lemma 8 package also
carries the natural clock (`CarriedClock2271` = `NaturalClock2263`,
§2271): an arising program family's high excursions return
within a polynomial clock.  It is carried alongside items
2/3/5/6/7, not counted outstanding and not discharged; the
count then stayed 1 (boundary).  Why it is mild: the dissertation's
model already includes polynomial-time termination, and no cost
model here charges excursion steps — typing, size, the adopted
strategy slot and valid-append discipline provably do not supply
it (§§2253–2263, typed `fix`-loop / first-order stuckness), so
carrying the clock makes the paper's implicit ppt-termination
assumption explicit rather than adding a cryptographic
assumption.  Consumers derive ppt return from it below.
Per Lucas's decision of 2026-12-17 the Lemma 8 package also
carries both natural disciplines of §2283 (§2285):
valid-append (`CarriedValidAppend2285` =
`NaturalValidAppend2283`, the strategy appends valid
interactions sampled independently of the history) and the
signature discipline (`CarriedSign2285` = `NaturalSign2283`,
signatures of low-equivalent payloads at a label are sampled
from one common distribution).  Carried alongside the natural
clock and items 2/3/5/6/7, not counted outstanding and not
discharged; the count then stayed 1 (boundary).  Why they are
mild:
valid-append is the paper adversary's interaction discipline
stated at the kernel, inhabited (identity) and not implied by
kernel form; the signature discipline is strictly weaker than
message-independence, free without integrity categories, and
not a CPA corollary (§2228 leak scheme).  Consumers derive
genuine indistinguishability preservation and the
common-signature `serialize` factorization from them below.
Per Lucas's decision of 2026-12-17 the Lemma 8 package also
carries the natural skeleton discipline (§2293,
`CarriedSkeleton2293`): at boundary-related pairs, low-step
successors have equal skeleton readout distributions — the
adversary-visible readable history, secret puts erased,
preserved in distribution.  The two-keystore relation is
corrected to boundary form (`RelBoundary2293`, boundary
invariant plus equal public keys, genuine interactions and
equal skeleton readout), replacing `Rel2289`'s configuration
low-equivalence clause, which post-reset successors do not
satisfy; no post-reset low-equivalence hypothesis is carried.
The carried discipline, stated over the corrected relation,
implies the priced `NaturalSkeleton2292` (= `SkeletonPres2290`)
and is implied by readable preservation over the corrected
relation, so it is exactly the distribution-level clause.
Carried alongside the natural clock, the valid-append and
signature disciplines and items 2/3/5/6/7, not counted
outstanding and not discharged; the count then stayed 1
(boundary).
Why it is mild: it is the readable clause of the appendix
invariant, distributional as in the paper's probabilistic
Lemma 8, demanding nothing supportwise; derivation is blocked
at schedule level.  Consumers derive preservation of the
corrected relation from it below.
Per Lucas's decision of 2026-12-17 the Lemma 8 package also
carries the natural presentation discipline (§2310,
`CarriedPresentation2310` = `NaturalCarry2309`): some coin,
schedules and clause list present the arising runs at coupling
level with support public dependence — one common appendage
coin bound once per sample, arising histories coupled to the
coin-appended arising-puts template with negligible equality
bad mass, and guesser, coin, contexts and plaintext schedules
depending on the arising sample only through the category
public keys, at uniform slot count with pointwise equal
plaintext lengths over gen-distributed category keys.  The
boundary item is thereby retired **by carry, not by
discharge**: the outstanding counted count goes **1 → 0**, and
every former counted item is now carried in natural form.
Why it is mild: it is an execution-level presentation
discipline about the runs that actually arise, in the paper's
probabilistic form (negligible coupling failure, not exact list
equality; equal lengths the paper's clause at schedule level),
saying the adversary-visible presentation smuggles no
secret-key or secret-choice dependence into guesser or
schedule.  Derivation is blocked at the priced points
(coin-flip guesser, schedule mismatch, coin witness), and
restricting the adversary to factorized guessers would exclude
a paper-shaped polynomial-time adversary and narrow the
headline inside the dissertation's model.  Consumers derive
the boundary carry from CPA plus the carried presentation
below.  Discharge attempts for every carry continue later; no
carry is a proof from the primitive guards.
Across both headlines
there are currently **0 outstanding counted hypotheses**: every
former counted item is carried in natural form by Lucas's
decisions — scheme weight (§1491), item 3 read-run alignment,
items 2 and 6, item 5 size, item 7 uniformity, and the Lemma 8
package's natural clock, valid-append, signature, skeleton and
presentation disciplines — none discharged, all listed with
exact Lean names in this file.  Only headline-theorem
hypotheses are counted; paper lemmas were proof scaffolding
and do not keep an item counted.
-/

/-! ## Divergence from the dissertation appendix simulation

The dissertation's Lemma 8 simulation invariant is configuration
low equivalence, equal version maps, and valid interaction
distributions, preserved across inner steps and low steps under the
same polynomial-time strategy; it allows negligible-probability
failure and different unreadable-fetch rules.  This Lean headline
model diverged from that foundation: adversary choices are not yet
restricted to the dissertation's well-typed term/values, the
strategy is an arbitrary distribution transformer rather than a
ppt adversary constrained by indistinguishability, and carried
read-run alignment is exact support alignment, stronger than the
appendix's probabilistic invariant.  Hence secret-dependent
branching/deviation is permitted by construction here and several
consequences of the simulation appear as named hypotheses.  The
count is now 0, by carry not discharge (the presentation
of arising runs is the last carry, §2310).  The pivot is to
connect the existing
low-equivalence/alignment machinery to typed choices, ppt strategy
discipline, and probabilistic alignment, then recheck which
outstanding hypotheses become consequences.  See `README.md`. -/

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

The merged consumers below take the former counted LF mixed form,
`LFMixed1135`, as a hypothesis.  It is no longer counted: per
Lucas's decision of 2026-12-15 the scheme weight discipline
`SchemeTot1491` (encryption/signing/generation total weight ≤ 1)
is carried in the LF headline, and §1491
(`headline1491_of_scheme`, delivered, merge pending) supplies the
headline from it, retiring the mixed item (count 7 → 6).

Why this assumption is mild: `SchemeTot1491` only says
encryption, signing, and key generation are proper
subdistributions — total weight at most 1.  Real schemes have
total weight exactly 1; allowing ≤ 1 even permits failure mass.
The counterexamples that forced the issue needed encryption
weight 2 per label clause, compounding to `2^k` over `k`
clauses, which no actual randomized algorithm does: the model's
explicit `Frac` weights otherwise allow amplification artifacts
that a probability distribution cannot exhibit.  The formal
caveat is that the discipline was not in the headline before, so
the statement is stronger than it was; but if the paper's model
implicitly treats these operations as distributions, carrying it
is faithful rather than a new cryptographic assumption.

In plain language `LFMixed1135` says: there is a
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
    §1420 (`lfHeadline1420`): the former LF mixed form plus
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
    price, as proved in §1458 (`consumer1458`): the former LF mixed form plus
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

/-! ## The 0 outstanding counted hypotheses (all carried)

This is the named condition the frontier assembly still carries:
the boundary-gap carry.  It is kept counted deliberately: of the
remaining items it was the strongest ask, close to the conclusion
itself (guards hold and it still fails at a witness, §2214), not
a mild discipline.  Former item 5, unified size, and former
item 7, uniformity, are retired by Lucas's decision of
2026-12-17 to carry them in the headline in their natural forms
(§1735, exactness §2214): `SizeNatural1735` (arising trace
length and readable clause count are polynomially bounded) and
`UniformityNatural1735` (at genuinely arising instances, the
read skeleton is deterministic enough and the uniformity data
assemble — one guard, both faces, counted once).  The headline
carries the natural statements; the counted forms consumers
spend are derived from them below (`sizeNatural_iff1735`,
`uniformityNatural_iff1735`: exactly the counted strength, so
carrying changes accounting, not statement strength).  Why
these are mild: a polynomial-time execution produces a
polynomial-length trace with polynomially many readable
clauses — no cost model here charges output trace length, label
size or value types together, so the discipline is stated
directly, in the same family as the carried scheme weight
discipline; and uniformity is only demanded at instances that
genuinely arise, vacuous elsewhere — per-index bounds provably
do not assemble into it and the ppt predicate as formalised is
only bounded output, so the assembled guard is genuinely
assumed, not derived.  Former item 3, read-run
alignment (`ReadRunsArisingBound1052`), is retired by Lucas's
decision of 2026-12-16 to carry it in the headline in its natural
form: arising read runs align.  Former items 2 and 6 are retired
by Lucas's decision of 2026-12-17 to carry them in the headline
in their natural execution-level forms (§2213):
`NaturalRead2213` (version-mismatched reads contribute only
negligible CPA advantage, uniformly over the read index) and
`NaturalSampled2213` (version-mismatched sampled puts contribute
only negligible sampled-wrapper advantage).  The headline carries
the natural statements; the counted forms consumers spend are
derived from them below (`naturalRead_iff2213`,
`naturalSampled_iff2213`: exactly the counted strength, so
carrying changes accounting, not statement strength).
Carrying is a statement decision, not a discharge; discharge
attempts continue later.  Why these are mild: uniformity over
the arising reads and sampled puts is a modeling assumption
about version discipline — reads and puts whose version does
not match the current version map should not be usable to gain
advantage, at any arising index, not just each index
separately.  It is not proved from CPA security: per-index
negligibility, which simulation/CPA reasoning delivers, does
not imply the uniform bound (§2213 spike witness).  Honest
caveat: inhabitation is so far exhibited only at the
degenerate empty-encryption scheme; proper-scheme inhabitation
remains open.  Why it is mild: the read runs arising
in the two executions being compared line up, so corresponding
hybrid steps talk about corresponding reads.  That is a modeling
assumption about adversary/program read structure, not proved
from CPA security; without it hybrid steps need not correspond,
and the counterexamples are misaligned read structures, not
cryptographic breaks.  The former LF mixed item is
retired by the carried scheme weight discipline `SchemeTot1491`
(see Theorem 5.4 above).  LF freshness is retired: correctness plus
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
Former item 5, unified absolute size discipline
(`AbsoluteTraceAndClauseSize1024`: output trace length and
clause count polynomially bounded), is carried in natural form
`SizeNatural1735`.  Former item 7, uniformity/ppt assembly
(`SkeletonDeterministicBoundArising1056` /
`UniformityArising1057`, two faces of one counted item), is
carried in natural form `UniformityNatural1735`, one arising
guard supplying both faces.
The definitions below merely package the one outstanding item,
together with the
carried former items 2, 3, 5, 6 and 7 in natural form, at one CTA
adversary/keystore/principals/step-count, so the list can be
`#check`ed and
analysed as a single proposition.  It is **not** claimed that this
package alone implies either headline: the proved consumers above
also spend bundle/guard hypotheses, and discharging or bypassing
the boundary carry from the primitive guards is exactly the
open work. -/

#check @GapZeroNegligible
#check @NaturalRead2213
#check @ReadRunsArisingBound1052
#check @SizeNatural1735
#check @NaturalSampled2213
#check @UniformityNatural1735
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

/-- The counted form of former item 2, derived from the
    carried natural assumption: version-mismatched reads
    contribute only negligible CPA advantage, uniformly over
    the read index. -/
theorem readVersionMissingMass_of_natural
    {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j : Nat)
    (h : NaturalRead2213 cs codec A P0 ps j) :
    ReadVersionMissingMass1063 cs codec A P0 ps j :=
  (naturalRead_iff2213 cs codec A P0 ps j).mp h

/-- The counted form of former item 6, derived from the
    carried natural assumption: version-mismatched sampled
    puts contribute only negligible sampled-wrapper
    advantage. -/
theorem versionMissingMass_of_natural
    {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j : Nat)
    (h : NaturalSampled2213 cs codec A P0 ps j) :
    VersionMissingMass1061 cs codec A P0 ps j :=
  (naturalSampled_iff2213 cs codec A P0 ps j).mp h

/-- The counted form of former item 5, derived from the
    carried natural assumption: arising trace length and
    readable clause count are polynomially bounded
    (§1735, exactness §2214 `size_exact2214`). -/
theorem absoluteSize_of_natural
    {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j : Nat)
    (h : SizeNatural1735 cs codec A P0 ps j) :
    AbsoluteTraceAndClauseSize1024 cs codec A P0 ps j :=
  (sizeNatural_iff1735 cs codec A P0 ps j).mp h

/-- The counted faces of former item 7, derived from the
    carried natural assumption: one arising guard, both
    faces (§1735, exactness §2214
    `uniformity_exact2214`). -/
theorem uniformityFaces_of_natural
    {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j : Nat)
    (h : UniformityNatural1735 cs codec A P0 ps j) :
    SkeletonDeterministicBoundArising1056 cs codec A P0 ps j ∧
      UniformityArising1057 cs codec A P0 ps j :=
  (uniformityNatural_iff1735 cs codec A P0 ps j).mp h

/-- The formerly 1 outstanding counted hypothesis (the
    boundary-gap
    carry), packaged with the carried former items 2, 3, 5, 6
    and 7 in natural form, at the CTA adversary `A`, keystore
    `P0`, principals `ps` and step count `j`.  Per Lucas's
    decision of 2026-12-16, former item 3 is carried in its
    natural form, `ReadRunsArisingBound1052 cs codec A P0 ps j`
    (arising read runs align); count 6 → 5 by carry.  Per
    Lucas's decision of 2026-12-17, former items 2 and 6 are
    carried in their natural execution-level forms,
    `NaturalRead2213` and `NaturalSampled2213` (§2213); count
    5 → 3 by carry.  Per Lucas's decision of 2026-12-17, former
    item 5 (unified size) and former item 7 (uniformity) are
    carried in their natural forms, `SizeNatural1735` and
    `UniformityNatural1735` (§1735, exactness §2214); count
    3 → 1 by carry, not discharge.  The boundary carry is kept
    counted then: strongest remaining ask, close to the
    conclusion; retired by the carried presentation §2310,
    count 1 → 0 by carry (see `CountedZero2310` below).
    The former LF mixed item is retired by the carried scheme
    weight discipline `SchemeTot1491`.  Packaging only: no
    supply or headline implication is claimed. -/
def CountedOne
    {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j : Nat) : Prop :=
  BoundaryGapCarry cs codec A P0 ps j ∧
  NaturalRead2213 cs codec A P0 ps j ∧
  ReadRunsArisingBound1052 cs codec A P0 ps j ∧
  SizeNatural1735 cs codec A P0 ps j ∧
  NaturalSampled2213 cs codec A P0 ps j ∧
  UniformityNatural1735 cs codec A P0 ps j


/-! ## Paper-shaped restriction: adopted strategy slot

Per Lucas's decision of 2026-12-17, following the global audit
(§§2233/2234), the paper-shaped / restricted headline's strategy
slot adopts the repaired coverage plus kernel form, at the
strategy slot only: `StrategySlot2237` (§2237) packages kernel
form (`KernelStrategy2217`, the §2210 per-sampled-history kernel),
the faithful ppt kernel charging output support per sampled
history (`PptKernel2230`, §2230), and input-charged coverage
(`CoveredInput2233`, §2233).  The slot is exactly the ppt-kernel
clause (`strategySlot_iff_pptKernel2237`), so the adoption adds
no strength beyond the repair.  Old ppt implies the slot for
kernels (`strategySlot_of_old2237`); the identity strategy is
admitted and covered under no old cost model, so the slot
strictly enlarges the strategy class to the honest
non-annihilating kernels; the deviating strategy stays excluded
by the kernel form, not the coverage charge.  The CPA, EUF and
guesser slots are unchanged: `SupportsCoveredM` never occurs in
`CPA_secure_pptM` / `EUF_secure_pptM`, and the guesser's
polynomial output bound needs no input-support charge.  Price:
the slot's output bound is input-relative, so polynomial output
needs polynomial input support — the carried item-5 size
discipline (`SizeNatural1735`) is load-bearing where old
coverage silently paid a uniform bound.  This is a model-repair
adoption at one slot, not a discharge; the unrestricted headline
quantifier and the count (1, boundary) are unchanged. -/

#check @StrategySlot2237
#check @PaperShapedAdopted2237
#check @strategySlot_of_old2237
#check @transport_strategySlot2237

/-- The identity strategy is admitted by the adopted slot
    (§2237). -/
theorem headline_strategySlot_id :
    StrategySlot2237 stratId2230 :=
  strategySlot_id2237

/-- The deviating strategy is excluded by the adopted slot
    (§2237). -/
theorem headline_deviating_not_strategySlot :
    ¬ StrategySlot2237 deviatingStrategy1745 :=
  deviating_not_strategySlot2237

#print axioms headline_strategySlot_id
#print axioms headline_deviating_not_strategySlot

/-! ## Carried natural clock (termination)

Per Lucas's decision of 2026-12-17, following §2263's pricing,
the headline / Lemma 8 package carries the natural clock
hypothesis `CarriedClock2271` (§2271, = `NaturalClock2263` =
`PolyClock2261`): this arising program family's high excursions
return within a polynomial clock charged per high real step on
the reachable set, under the strategy.  It is carried alongside
the natural carries for former items 2, 3, 5, 6 and 7, and is
**not** counted outstanding and not discharged: the outstanding
counted count stays **1**, the boundary carry alone.  It is
parametrized by an arising family and strategy (`rc0`, `S`), the
Lemma 8 side of the headline, so it sits beside `CountedOne`
rather than inside it; `CountedOne` is unchanged.

Why this assumption is mild: the dissertation's model already
includes polynomial-time termination — a ppt program's high
excursions return within a polynomial clock.  No cost model here
charges excursion steps, and typing, the carried size discipline,
the adopted strategy slot and valid-append discipline provably do
not supply termination (§§2253–2263: typed `fix`-loop and
first-order stuck families, no strategy rescues either).
Carrying the clock makes the paper's implicit ppt-termination
assumption explicit, in the same family as the carried size and
scheme-weight disciplines — a modeling assumption about what
polynomial-time means, not a cryptographic assumption.  The
alternative, restricting headline programs to first-order plus no
reachable stuckness, would narrow the headline well inside the
dissertation's program class; the clock is exhibited on that
fragment (`carriedClock_of_firstOrder2271`), so the carry is
inhabited there, not vacuous.  What consumers spend is derived
from the carried form: ppt return (`PptReturn2256`, negligible
non-return mass at polynomial fuel) and reachable-stuckness
exclusion.  Discharge attempts continue later; boundary
untouched. -/

#check @CarriedClock2271
#check @carriedClock_iff_linked2271
#check @carriedClock_of_firstOrder2271

/-- Ppt return derived from the carried natural clock
    (§2271): negligible non-return mass at polynomial
    fuel. -/
theorem headline_pptReturn_of_carriedClock
    {Msg Signature PubKey PrivKey : Type}
    {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
    {codec : Codec Msg Signature}
    {P : Keystore PubKey PrivKey} {ell : Label}
    {Sig : Val → Ty} {Γ : List Ty} {τ : Ty}
    {S : Dist (List (RealInt Msg)) →
      Dist (List (RealInt Msg))}
    {rc0 rc1 : Nat → RealCfg Msg PubKey PrivKey}
    (hClock : CarriedClock2271 cs codec ell S rc0) :
    PptReturn2256 cs codec P ell Sig Γ τ S rc0 rc1 :=
  pptReturn_of_carriedClock2271 hClock

#print axioms headline_pptReturn_of_carriedClock

/-! ## Carried natural valid-append and signature disciplines

Per Lucas's decision of 2026-12-17, following §2283's pricing,
the headline / Lemma 8 package also carries both natural
disciplines of §2283 (§2285): `CarriedValidAppend2285`
(= `NaturalValidAppend2283`, the strategy kernel appends valid
interactions sampled independently of the history) and
`CarriedSign2285` (= `NaturalSign2283`, signatures of
low-equivalent payloads at a label are sampled from one common
distribution).  They are carried alongside the natural clock
and the natural carries for former items 2, 3, 5, 6 and 7, and
are **not** counted outstanding and not discharged: the
outstanding counted count stays **1**, the boundary carry
alone.  They are parametrized by scheme, keystore and label
(and the strategy kernel, for valid-append), the Lemma 8 side
of the headline, so they sit beside `CountedOne` rather than
inside it; `CountedOne` is unchanged.

Why these assumptions are mild: valid-append is the paper
adversary's interaction discipline stated at the kernel — one
history-independent appendage distribution serves both runs,
so the extended slots are common context in distribution and
need no CPA pricing.  It is inhabited (identity kernel) and
not implied by kernel form (§2281's branching kernel is a
kernel strategy with no common appendage), so carrying it is
a modeling assumption about the adversary, not a
cryptographic one.  The signature discipline is strictly
weaker than message-independence — signing may depend on
public payload components — and free when no integrity
categories arise; it says exactly that signatures do not leak
the secret part of a low-equivalent payload, the integrity
analogue of the confidentiality CPA already prices, and
§2228's leak scheme shows CPA security alone does not supply
it.  The alternative, restricting to integrity-free labels
and a valid-append strategy slot, would narrow the headline
inside the dissertation's model; both carries are inhabited
on the restricted fragment, so they are not vacuous.  What
consumers spend is derived from the carried forms: genuine
history indistinguishability preserved under the carried
valid-append kernel, and the common-signature `serialize`
factorization under the carried signature discipline.
Discharge attempts continue later; boundary untouched. -/

#check @CarriedValidAppend2285
#check @CarriedSign2285
#check @carriedValidAppend_id2285
#check @carriedSign_of_noIntegrity2285

/-- Genuine history indistinguishability preserved under the
    carried valid-append kernel (§2285), given a genuine
    appendage distribution; no CPA pricing spent. -/
theorem headline_indist_of_carriedValidAppend
    {Msg Signature PubKey PrivKey : Type}
    {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
    {codec : Codec Msg Signature}
    {P : Keystore PubKey PrivKey} {ell : Label}
    {K : List (RealInt Msg) →
      Dist (List (RealInt Msg))}
    (hK : CarriedValidAppend2285 cs codec P ell K)
    {D0 D1 : Nat → Dist (List (RealInt Msg))}
    (h : IndistHistGenuine2277 D0 D1)
    (hGen : ∀ DA : Dist (List (RealInt Msg)),
      (∀ R, K R = distMap (fun A => R ++ A) DA) →
      Dist.totalWeight DA ≤ Frac.one) :
    IndistHistGenuine2277
      (fun n => Dist.bind (D0 n) K)
      (fun n => Dist.bind (D1 n) K) :=
  indist_of_carriedValidAppend2285 hK h hGen

/-- Common-signature `serialize` factorization derived from
    the carried signature discipline (§2285): serializations
    of low-equivalent payloads bind one common signature
    distribution with their encryptions. -/
theorem headline_serialize_of_carriedSign
    {Msg Signature PubKey PrivKey : Type}
    {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
    {codec : Codec Msg Signature}
    {P : Keystore PubKey PrivKey} {ell : Label}
    (hSign : CarriedSign2285 cs codec P ell)
    {l : Label} {v0 v1 : Val} {k : Val} {n : Nat}
    (hLow : valLowEquivC ell
      (.labeled v0 l) (.labeled v1 l)) :
    ∃ DS : Dist (List Signature),
      serialize cs codec P l v0 k n =
          Dist.bind DS (fun sigs =>
            encForLabel cs P l
              (codec.bundle (codec.encode (v0, k, n))
                sigs)) ∧
        serialize cs codec P l v1 k n =
          Dist.bind DS (fun sigs =>
            encForLabel cs P l
              (codec.bundle (codec.encode (v1, k, n))
                sigs)) :=
  serialize_of_carriedSign2285 hSign hLow

#print axioms headline_indist_of_carriedValidAppend
#print axioms headline_serialize_of_carriedSign

/-! ## Carried natural skeleton discipline, boundary relation

Per Lucas's decision of 2026-12-17, following §2292's pricing,
the headline / Lemma 8 package also carries the natural
skeleton discipline (§2293, `CarriedSkeleton2293`), and the
two-keystore relation is corrected to boundary form
(`RelBoundary2293`): the boundary invariant
(`BoundaryTwoKey2291`, aligned or post-reset) at each side's
own keystore, plus equal public keys, genuine interactions and
equal skeleton readout.  This replaces `Rel2289`'s
configuration low-equivalence clause — the one component
neither boundary form supplies at a post-reset successor
(`boundary_not_cfgLow2292`) — and no post-reset
low-equivalence hypothesis (`PostResetLow2292`) is carried:
post-reset is a genuine arising shape of the invariant,
strictly weaker than low equivalence, and preservation lands
there.  `Rel2289` embeds in the corrected relation (the
aligned constructor).  The carried discipline says
boundary-related pairs' low-step successors have equal
skeleton readout distributions; it is stated over the
corrected relation because successors can be post-reset, so a
clause quantified only over `Rel2289` pairs could not be spent
at the next step.  It implies the priced form
`NaturalSkeleton2292` (= `SkeletonPres2290`) and is implied by
readable preservation over the corrected relation, so the
carry is exactly the distribution-level clause, strictly
weaker than supportwise readable agreement plus weight shape
(§2292).  It is carried alongside the natural clock, the
valid-append and signature disciplines and the natural carries
for former items 2, 3, 5, 6 and 7, and is **not** counted
outstanding and not discharged: the outstanding counted count
stays **1**, the boundary carry alone.  It is parametrized by
scheme, label and strategy kernel, the Lemma 8 side of the
headline, so it sits beside `CountedOne` rather than inside
it; `CountedOne` is unchanged.

Why this assumption is mild: it is the readable clause of the
appendix invariant — readable encryptions agreeing — stated in
distribution, as in the paper's probabilistic Lemma 8, and
demands nothing supportwise about individual arising
histories, which no consumer spends.  Derivation from
put-history agreement is blocked already at schedule level
(`schedule_not_readable2288`), and schedule alignment plus
genuineness do not give skeleton equality (readable puts with
distinct ciphertexts), so carrying it is a modeling assumption
about readable serialization, in the same family as the
carried signature discipline, not a cryptographic one.  The
alternative, restricting to labels whose readable puts are
deterministic, would narrow the headline inside the
dissertation's model.  What consumers spend is derived from
the carried form: preservation of the corrected relation from
the package/run-invariant supply, appendage weight and the
carried skeleton discipline, with no post-reset hypothesis.
Discharge attempts continue later; boundary untouched. -/

#check @CarriedSkeleton2293
#check @RelBoundary2293
#check @relBoundary_of_rel2289_2293
#check @naturalSkeleton_of_carried2293
#check @carriedSkeleton_of_readable2293

/-- Preservation of the corrected boundary-form relation
    derived from the carried skeleton discipline (§2293),
    given the package/run-invariant supply and appendage
    weight; no post-reset low-equivalence hypothesis. -/
theorem headline_presBoundary_of_carriedSkeleton
    {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
    {codec : Codec Msg Signature}
    {dummy : Msg} {ell : Label}
    {K : List (RealInt Msg) →
      Dist (List (RealInt Msg))}
    {Sig : Val → Ty} {Γ : List Ty} {τ : Ty}
    (hSupply : TwoKeySupplyBoundary2293 (cs := cs)
      (codec := codec) dummy ell K Sig Γ τ)
    (hW : AppendageWeight2292 K)
    (hSkel : CarriedSkeleton2293 (cs := cs)
      (codec := codec) dummy ell K) :
    TwoKeyPresBoundary2293 (cs := cs)
      (codec := codec) dummy ell K :=
  twoKeyPresBoundary_of_supply2293 hSupply hW hSkel

#print axioms headline_presBoundary_of_carriedSkeleton

#check @BoundaryGapCarry
#check @CountedOne
#print axioms CountedOne
#print axioms absoluteSize_of_natural
#print axioms uniformityFaces_of_natural
#print axioms readVersionMissingMass_of_natural
#print axioms versionMissingMass_of_natural
#print axioms headline53_corrected
#print axioms headline53_bundleM2
#print axioms headline54_mixed_fresh
#print axioms headline54_mixed_slackRoute

/-! ## Carried natural presentation discipline; count 0

Per Lucas's decision of 2026-12-17 (17:23 EST), following
§2309's pricing, the Lemma 8 package also carries the natural
presentation discipline (§2310, `CarriedPresentation2310` =
`NaturalCarry2309`): some coin, schedules and clause list
present the arising runs at coupling level with support public
dependence.  The boundary item — the last counted hypothesis —
is retired **by carry, not by discharge**: outstanding counted
count **1 → 0**.  `CountedZero2310` packages the carried former
items 2, 3, 5, 6 and 7 with the carried presentation; the
clock, valid-append, signature and skeleton carries sit beside
it at their own parameters.  Why it is mild: an execution-level
presentation discipline about the runs that actually arise, in
the paper's probabilistic form — negligible coupling failure
rather than exact list equality, uniform slot count and
pointwise equal plaintext lengths the paper's equal-length
clause at schedule level, guesser/coin/contexts/schedules
depending on the sample only through category public keys over
gen-distributed category keys.  Derivation is blocked at the
priced points (coin-flip guesser §2305/§2309, schedule
mismatch, coin witness); restricting the adversary would
exclude a paper-shaped polynomial-time adversary and narrow
the headline inside the dissertation's model, and restriction
alone buys neither coupling realization nor factorization nor
gen-distributed keys.  What consumers spend is derived from
CPA plus the carry below.  Discharge attempts continue later. -/

#check @CarriedPresentation2310
#check @CountedZero2310
#check @boundary_of_carriedPresentation2310

/-- The boundary carry derived from CPA plus the carried
    natural presentation discipline (§2310): derivation from
    the carry, not discharge of the presentation. -/
theorem headline_boundary_of_carriedPresentation
    {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
    {codec : Codec Msg Signature}
    (dummy : Msg)
    (hCPA : CPA_secure cs)
    (hcs : SchemeGenuine2279 cs)
    (hEncEq : ∀ (pk : PubKey) (m : Msg),
      Dist.totalWeight (cs.enc pk m) ≈ Frac.one)
    (hGenEq : ∀ n,
      Dist.totalWeight (cs.gen n) ≈ Frac.one)
    {A : CTAAdversary (lioModel cs codec)}
    {P0 : Keystore PubKey PrivKey}
    {ps : List String} {j : Nat}
    (hX : ∀ n, Dist.totalWeight
      (ArisingCommon2297 (cs := cs)
        (codec := codec) A P0 ps n) ≈ Frac.one)
    (hCarry : CarriedPresentation2310 (cs := cs)
      (codec := codec) A P0 ps j) :
    BoundaryCarry1485 cs codec A P0 ps j :=
  boundary_of_carriedPresentation2310 dummy hCPA hcs
    hEncEq hGenEq hX hCarry

#print axioms headline_boundary_of_carriedPresentation
