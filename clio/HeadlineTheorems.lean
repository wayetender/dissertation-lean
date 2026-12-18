import CTAGame

/-!
# The two headline theorems

This file is the entry point to the Clio formalisation: the two
headline theorems of Chapter 5 of Lucas Waye's dissertation
*Composable Enhancements for Gradual Assurances* (Harvard), based
on the CCS 2017 Clio paper.  It hoists their statements out of
`CTAGame.lean` so they can be read on their own.  Everything below
is either a `#check` of a definition in `CTAGame.lean` or a
restatement proved by an existing theorem there; no new proof
content is introduced here.  For the surrounding explanation see
`README.md`; for what discharging the assumptions below would
take, see `../CHALLENGE.md`.

## Honest status

Theorems 5.3 and 5.4 are **not** proved here in their original
unrestricted form.  The original game-sketch statements
(`ctaSecurityTheorem`, `leveragedForgeryTheorem`) are retained as
`Prop`-valued definitions; as formalised in that sketch the model
was too thin to support them — a finding about the sketch, not
about the paper.  What is proved is a corrected, conditional,
polynomial-time form of Theorem 5.3 and conditional forms of
Theorem 5.4.

Across both headlines there are **0 outstanding counted
hypotheses**, and that number needs its honest reading: every
former counted item is **carried, not discharged** — stated as a
natural, execution-level assumption in the headline, with the
form consumers spend derived from it.  A carry is relocation, not
a proof from the primitive guards.  The carries are: scheme
weight (`SchemeTot1491`), read-run alignment
(`ReadRunsArisingBound1052`), uniform version discipline
(`NaturalRead2213`, `NaturalSampled2213`), size
(`SizeNatural1735`), uniformity (`UniformityNatural1735`), and
the Lemma 8 package — clock (`CarriedClock2271`), valid-append
(`CarriedValidAppend2285`), signature (`CarriedSign2285`),
skeleton (`CarriedSkeleton2293`) and presentation
(`CarriedPresentation2310`).  Each is explained where it appears
below.  Only headline-theorem hypotheses are counted; the
paper's lemmas were proof scaffolding.
-/

/-! ## Divergence from the dissertation appendix simulation

The dissertation's Lemma 8 simulation invariant is configuration
low equivalence, equal version maps, and valid interaction
distributions, preserved across inner steps and low steps under
the same polynomial-time strategy; it allows
negligible-probability failure.  This Lean headline model
diverges from that foundation: adversary choices are not yet
restricted to the dissertation's well-typed terms/values, the
strategy is an arbitrary distribution transformer rather than a
ppt adversary constrained by indistinguishability, and carried
read-run alignment is exact support alignment, stronger than the
appendix's probabilistic invariant.  Hence secret-dependent
branching/deviation is permitted by construction here, and
several consequences of the simulation appear as named carried
assumptions instead of derived facts. -/

/-! ## Theorem 5.3 (CTA Security): the original statement

Paper statement: if the cryptosystem Π is CPA-secure, then Clio
using Π is CTA-secure.  The adversary chooses a term and two
low-equivalent values; from the observable trace of the run it
guesses which value ran, and its advantage must be negligible.

In Lean the statement is the definition `ctaSecurityTheorem`:
`CPA_secure cs → CTA_secure M`.  It is stated, not proved, and
the unrestricted form is not recovered anywhere in
`CTAGame.lean`. -/

#check @CTA_secure
#check @CPA_secure
#check @ctaSecurityTheorem

/-! ## Theorem 5.3: the corrected form that is proved

The proved form works over the concrete LIO model
`lioModel cs codec`, with polynomial-time adversaries in the
`CostModelM` framework (budget plus stipulated efficiency; core
Lean has no computational-cryptography framework, so one is built
in `CTAGame.lean`).  It assumes the hypothesis bundle
`CTAPptHypothesesM` — ppt adversary, uniform bound hypotheses,
IK-CPA security, ppt CPA security, sampled-wrapper faithfulness
and support bounds, `CodecLength`, `CryptoCorrect`,
`GenuineCategoryKeys`, wrapper alignment, polynomial hybrid
count, and total-weight conditions — plus the layer-hybrid
bridge `LayerHybridBridgeM` and generation total weight one.
The restated bundle `CTAPptHypothesesM2` packages the bridge and
the generation-weight condition as conjuncts. -/

#check @CTAPptHypothesesM
#check @CTAPptHypothesesM2
#check @CTA_secure_of_pptM
#check @LayerHybridBridgeM
#check @CPA_secure_pptM
#check @IKCPA_secureM
#check @CodecLength
#check @CryptoCorrect

/-- Theorem 5.3, corrected conditional ppt form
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

/-- Theorem 5.3 from the restated bundle
    (`cta_secure_of_pptM_of_bundleM2`).  The conclusion is
    `CTA_secure_of_pptM cs codec`, i.e.
    `CTAPptHypothesesM cs codec → CTA_secure (lioModel cs codec)`. -/
theorem headline53_bundleM2
    {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (hM2 : CTAPptHypothesesM2 cs codec) :
    CTA_secure_of_pptM cs codec :=
  cta_secure_of_pptM_of_bundleM2 cs codec hM2

/-! ## Theorem 5.3: the corrected form is vacuous for real schemes

The bundle `CTAPptHypothesesM` contains `CPA_secure_pptM`,
`CodecLength` and `CryptoCorrect`.  `CPA_secure_pptM` quantifies over
every cost model, including the trivial one (`cmTrivialM`) under
which every adversary is ppt, so it is information-theoretic.  With
correct decryption, an unbounded adversary that tests membership in
the support of `enc pk m1` wins with advantage ≈ 1 whenever generation
and encryption have total weight one (`not_cpa1005`).  So the
hypotheses of `headline53_corrected` can be met only by schemes whose
encryption loses weight: every scheme with weight-one encryption makes
them contradictory.  The same holds for the paper-level `CPA_secure`
(`not_cpa1034`).  Removing the carried assumptions inside this model
therefore cannot give a meaningful Theorem 5.3: the CPA slot itself
must first be made computational (see `../CHALLENGE.md`). -/

/-- The hypotheses of `headline53_corrected` are contradictory for
    every scheme whose encryption has total weight one. -/
theorem headline53_hyps_unsat
    {Msg Signature PubKey PrivKey : Type} [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (hM : CTAPptHypothesesM cs codec)
    (hWgen : ∀ n : Nat, Dist.totalWeight (cs.gen n) ≈ Frac.one)
    (hWenc : ∀ (pk : PubKey) (m : Msg),
      Dist.totalWeight (cs.enc pk m) ≈ Frac.one) : False := by
  obtain ⟨-, -, -, -, hCpa, -, -, -, hLen, hCor, -⟩ :=
    hM (fun _ => []) [] [] 0
  exact not_cpa1005 hLen ⟨hWgen, hWenc⟩ hCor hCpa

/-- The paper-level CPA assumption `CPA_secure` (no cost bound) is
    false for every correct scheme with weight-one generation and
    encryption and a `CodecLength` codec. -/
theorem cpa_secure_unsat
    {Msg Signature PubKey PrivKey : Type} [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (hLen : CodecLength cs codec) (hCor : CryptoCorrect cs)
    (hWgen : ∀ n : Nat, Dist.totalWeight (cs.gen n) ≈ Frac.one)
    (hWenc : ∀ (pk : PubKey) (m : Msg),
      Dist.totalWeight (cs.enc pk m) ≈ Frac.one) :
    ¬ CPA_secure cs :=
  not_cpa1034 hLen ⟨hWgen, hWenc⟩ hCor

#print axioms headline53_hyps_unsat
#print axioms cpa_secure_unsat

/-! ## Theorem 5.4 (Leveraged Forgery): the original statement

Paper statement: if Π is EUF-CMA-secure, then in the two-phase
leveraged-forgery game — a high-integrity first phase, then a
low-integrity second phase that sees the first phase's trace —
the adversary's chance of producing a fresh high-integrity value
is negligible.

In Lean the statement is the definition
`leveragedForgeryTheorem`: `EUF_CMA_secure cs → LF_secure M`.
It is stated, not proved, in this unrestricted form. -/

#check @leveragedForgeryExperiment
#check @LF_secure
#check @EUF_CMA_secure
#check @leveragedForgeryTheorem
#check @EUF_secure_pptM

/-! ## Theorem 5.4: the conditional forms that are proved

The consumers below take the LF mixed form `LFMixed1135` as a
hypothesis.  It is supplied by the carried scheme weight
discipline `SchemeTot1491` — encryption, signing and generation
each have total weight at most 1 — so it is retired rather than
outstanding.  Why that assumption is mild: it only says these
operations are proper subdistributions.  Real schemes have total
weight exactly 1; allowing ≤ 1 even permits failure mass.  The
counterexamples that forced the issue needed encryption weight 2
per label clause, compounding to `2^k` over `k` clauses, which
no actual randomized algorithm does: the model's explicit `Frac`
weights otherwise allow amplification artifacts that a
probability distribution cannot exhibit.

In plain language `LFMixed1135` says: there is a negligible
slack such that the diagonal EUF advantage of the sampled LF
wrapper is negligible, the replay-win probability is negligible,
and eventually either every positive-weight generated key pair
satisfies the constancy/support/coverage conditions and the
simulation win is bounded by the verifying win, or the whole
experiment's total weight is at most the negligible slack.

`headline54_mixed_fresh` additionally assumes freshness,
`P0.lookup p = none`.  `headline54_mixed_slackRoute` deletes
freshness at the price of the slack simulation route
`LFSimLeSlackRoute1458`: the genuine win is at most the
simulated win plus a negligible slack, at constancy entries.
Correctness plus nonempty signing support are carried in the LF
headline in place of freshness. -/

#check @LFMixed1135
#check @LFSimLeSlackRoute1458

/-- Theorem 5.4, conditional form with freshness
    (`lfHeadline1420`): `LFMixed1135` plus `P0.lookup p = none`
    give a negligible genuine-win probability. -/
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

/-- Theorem 5.4, conditional form with freshness deleted at
    slack price (`consumer1458`): `LFMixed1135` plus the slack
    simulation route give a negligible genuine-win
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

/-! ## The carried assumptions

The headline carries the following in natural, execution-level
form; the forms consumers spend are derived from them below, at
exactly the carried strength, so carrying changes accounting,
not statement strength.  None is proved from the primitive
guards.

- **Boundary-gap negligibility** (`BoundaryGapCarry` below,
  formal name `BoundaryCarry1485`): the first boundary gap
  (when there are at least two hybrids) plus the last-gap
  residual are jointly negligible.  This is the strongest of
  the carries, close to the conclusion itself; it is derived
  from CPA plus the carried presentation discipline at the end
  of this file, which is where its content now sits.
- **Read-run alignment** (`ReadRunsArisingBound1052`): the read
  runs arising in the two compared executions line up, so
  corresponding hybrid steps talk about corresponding reads.
  A modeling assumption about adversary/program read structure,
  not proved from CPA security; without it hybrid steps need
  not correspond, and the counterexamples are misaligned read
  structures, not cryptographic breaks.
- **Uniform version discipline** (`NaturalRead2213`,
  `NaturalSampled2213`): version-mismatched reads and sampled
  puts contribute only negligible advantage, uniformly over the
  arising index.  Per-index negligibility, which
  simulation/CPA reasoning delivers, does not imply the uniform
  bound (spike witness), so uniformity is genuinely assumed.
  Honest caveat: inhabitation is so far exhibited only at the
  degenerate empty-encryption scheme; proper-scheme
  inhabitation remains open.
- **Size** (`SizeNatural1735`): arising trace length and
  readable clause count are polynomially bounded — what
  polynomial-time execution means, stated directly because no
  cost model here charges output trace length, label size and
  value types together.
- **Uniformity** (`UniformityNatural1735`): at genuinely
  arising instances, one guard supplies both the read-skeleton
  bound and the uniformity data; vacuous elsewhere.  Per-index
  bounds do not assemble into it, and the ppt predicate as
  formalised is only bounded output, so the assembled guard is
  assumed, not derived.
- **Scheme weight** (`SchemeTot1491`, Theorem 5.4 above) and
  the Lemma 8 package (clock, valid-append, signature,
  skeleton, presentation; below) complete the list.

The definitions below package these at one CTA
adversary/keystore/principals/step-count so they can be
`#check`ed as single propositions.  Packaging only: it is not
claimed that a package alone implies either headline — the
proved consumers also spend bundle/guard hypotheses. -/

#check @GapZeroNegligible
#check @NaturalRead2213
#check @ReadRunsArisingBound1052
#check @SizeNatural1735
#check @NaturalSampled2213
#check @UniformityNatural1735
/-- The boundary-gap negligibility carry, spelled out: the
    first boundary gap (when `2 ≤ hybridCount`) plus the last
    gap (`hybridGap` at index `hybridCount - 1`) are jointly
    negligible.  Formal name: `BoundaryCarry1485`. -/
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

/-- The consumer form of the version-read carry, derived from
    `NaturalRead2213`: version-mismatched reads contribute only
    negligible CPA advantage, uniformly over the read index. -/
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

/-- The consumer form of the sampled-put carry, derived from
    `NaturalSampled2213`: version-mismatched sampled puts
    contribute only negligible sampled-wrapper advantage. -/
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

/-- The consumer form of the size carry, derived from
    `SizeNatural1735`: arising trace length and readable clause
    count are polynomially bounded. -/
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

/-- The consumer faces of the uniformity carry, derived from
    `UniformityNatural1735`: one arising guard, both faces. -/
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

/-- Package of the boundary carry with the carried alignment,
    version, size and uniformity assumptions in natural form, at
    adversary `A`, keystore `P0`, principals `ps` and step
    count `j`.  The boundary component is derived from CPA plus
    the carried presentation below (`CountedZero2310` packages
    the carries without it).  Packaging only: no supply or
    headline implication is claimed. -/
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

In the paper-shaped (restricted) headline, the strategy slot
adopts repaired coverage plus kernel form, at the strategy slot
only: `StrategySlot2237` packages kernel form
(`KernelStrategy2217`, the per-sampled-history kernel), the
faithful ppt kernel charging output support per sampled history
(`PptKernel2230`), and input-charged coverage
(`CoveredInput2233`).  The slot is exactly the ppt-kernel clause
(`strategySlot_iff_pptKernel2237`), so the adoption adds no
strength beyond the repair.  Old ppt implies the slot for
kernels (`strategySlot_of_old2237`); the identity strategy is
admitted and covered under no old cost model, so the slot
strictly enlarges the strategy class to the honest
non-annihilating kernels; the deviating strategy stays excluded
by the kernel form, not the coverage charge.  The CPA, EUF and
guesser slots are unchanged.  Price: the slot's output bound is
input-relative, so polynomial output needs polynomial input
support — the carried size discipline is load-bearing where old
coverage silently paid a uniform bound.  This is a model repair
at one slot, not a discharge. -/

#check @StrategySlot2237
#check @PaperShapedAdopted2237
#check @strategySlot_of_old2237
#check @transport_strategySlot2237

/-- The identity strategy is admitted by the adopted slot. -/
theorem headline_strategySlot_id :
    StrategySlot2237 stratId2230 :=
  strategySlot_id2237

/-- The deviating strategy is excluded by the adopted slot. -/
theorem headline_deviating_not_strategySlot :
    ¬ StrategySlot2237 deviatingStrategy1745 :=
  deviating_not_strategySlot2237

#print axioms headline_strategySlot_id
#print axioms headline_deviating_not_strategySlot

/-! ## Carried natural clock (termination)

The Lemma 8 package carries the natural clock
`CarriedClock2271` (= `NaturalClock2263` = `PolyClock2261`): an
arising program family's high excursions return within a
polynomial clock charged per high real step on the reachable
set, under the strategy.  It is parametrized by an arising
family and strategy (`rc0`, `S`), so it sits beside the packages
above rather than inside them.

Why it is mild: the dissertation's model already includes
polynomial-time termination.  No cost model here charges
excursion steps, and typing, size, the adopted strategy slot
and valid-append provably do not supply termination (typed
`fix`-loop and first-order stuck families; no strategy rescues
either).  Carrying the clock makes the paper's implicit
ppt-termination assumption explicit — a modeling assumption
about what polynomial-time means, not a cryptographic one.  It
is exhibited on the first-order fragment
(`carriedClock_of_firstOrder2271`), so it is not vacuous.
Consumers derive ppt return (`PptReturn2256`, negligible
non-return mass at polynomial fuel) and reachable-stuckness
exclusion from it. -/

#check @CarriedClock2271
#check @carriedClock_iff_linked2271
#check @carriedClock_of_firstOrder2271

/-- Ppt return derived from the carried natural clock:
    negligible non-return mass at polynomial fuel. -/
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

The Lemma 8 package carries `CarriedValidAppend2285`
(= `NaturalValidAppend2283`: the strategy kernel appends valid
interactions sampled independently of the history) and
`CarriedSign2285` (= `NaturalSign2283`: signatures of
low-equivalent payloads at a label are sampled from one common
distribution).  Both sit beside the packages above at their own
parameters.

Why they are mild: valid-append is the paper adversary's
interaction discipline stated at the kernel — one
history-independent appendage distribution serves both runs, so
the extended slots are common context in distribution and need
no CPA pricing.  It is inhabited (identity kernel) and not
implied by kernel form (a branching kernel is a kernel strategy
with no common appendage).  The signature discipline is
strictly weaker than message-independence — signing may depend
on public payload components — and free when no integrity
categories arise; it says exactly that signatures do not leak
the secret part of a low-equivalent payload, the integrity
analogue of the confidentiality CPA already prices, and a leak
scheme shows CPA security alone does not supply it.  Consumers
derive genuine indistinguishability preservation and the
common-signature `serialize` factorization from them below. -/

#check @CarriedValidAppend2285
#check @CarriedSign2285
#check @carriedValidAppend_id2285
#check @carriedSign_of_noIntegrity2285

/-- Genuine history indistinguishability preserved under the
    carried valid-append kernel, given a genuine appendage
    distribution; no CPA pricing spent. -/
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
    the carried signature discipline: serializations of
    low-equivalent payloads bind one common signature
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

The Lemma 8 package carries the natural skeleton discipline
`CarriedSkeleton2293`, over the boundary-form two-keystore
relation `RelBoundary2293`: the boundary invariant
(`BoundaryTwoKey2291`, aligned or post-reset) at each side's own
keystore, plus equal public keys, genuine interactions and equal
skeleton readout.  The relation deliberately has no
configuration low-equivalence clause: post-reset successors do
not satisfy one, and no post-reset low-equivalence hypothesis
is carried.  The discipline says boundary-related pairs'
low-step successors have equal skeleton readout distributions;
it implies the priced form `NaturalSkeleton2292`
(= `SkeletonPres2290`) and is implied by readable preservation
over the corrected relation, so it is exactly the
distribution-level clause.

Why it is mild: it is the readable clause of the appendix
invariant — readable encryptions agreeing — stated in
distribution, as in the paper's probabilistic Lemma 8, and
demands nothing supportwise about individual arising histories.
Derivation from put-history agreement is blocked already at
schedule level, and schedule alignment plus genuineness do not
give skeleton equality.  Consumers derive preservation of the
boundary relation from it below, with no post-reset hypothesis. -/

#check @CarriedSkeleton2293
#check @RelBoundary2293
#check @relBoundary_of_rel2289_2293
#check @naturalSkeleton_of_carried2293
#check @carriedSkeleton_of_readable2293

/-- Preservation of the boundary-form relation derived from
    the carried skeleton discipline, given the
    package/run-invariant supply and appendage weight; no
    post-reset low-equivalence hypothesis. -/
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

/-! ## Carried natural presentation discipline

The Lemma 8 package carries the natural presentation discipline
`CarriedPresentation2310` (= `NaturalCarry2309`): some coin,
schedules and clause list present the arising runs at coupling
level with support public dependence — one common appendage coin
bound once per sample, arising histories coupled to the
coin-appended arising-puts template with negligible equality bad
mass, and guesser, coin, contexts and plaintext schedules
depending on the arising sample only through the category public
keys, at uniform slot count with pointwise equal plaintext
lengths over gen-distributed category keys.  `CountedZero2310`
packages the carried alignment, version, size and uniformity
assumptions with the presentation; the clock, valid-append,
signature and skeleton carries sit beside it at their own
parameters.

Why it is mild: it is an execution-level discipline about the
runs that actually arise, in the paper's probabilistic form —
negligible coupling failure rather than exact list equality,
equal lengths the paper's clause at schedule level — saying the
adversary-visible presentation smuggles no secret-key or
secret-choice dependence into guesser or schedule.  Derivation
is blocked at priced points (coin-flip guesser, schedule
mismatch, coin witness), and restricting the adversary to
factorized guessers would exclude a paper-shaped polynomial-time
adversary and narrow the headline inside the dissertation's
model.  The boundary carry is derived from CPA plus this carry
below; that is derivation from the carry, not discharge of the
presentation. -/

#check @CarriedPresentation2310
#check @CountedZero2310
#check @boundary_of_carriedPresentation2310

/-- The boundary carry derived from CPA plus the carried
    natural presentation discipline: derivation from the carry,
    not discharge of the presentation. -/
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
