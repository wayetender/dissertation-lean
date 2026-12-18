# Challenges: discharging the mild assumptions

This file is for a reader who has seen the headline statements in
[`clio/HeadlineTheorems.lean`](clio/HeadlineTheorems.lean) and the
summary in [`clio/README.md`](clio/README.md), and wants to know
what would make the formalisation stronger. It lists the
assumptions the two headline theorems currently carry, why each
one is there, what blocks deriving it today, and what a genuine
discharge would look like.

The short version: there are **0 outstanding counted hypotheses**,
and that number is honest only with its qualifier — every former
counted item was retired **by carry, not by discharge**. A carry
states a natural, execution-level discipline in the headline and
derives the exact form the proof consumes from it. That is
relocation, not a proof from the primitive guards (CPA/EUF
security, typing, correctness, and the model definitions). The
challenges below are the discharge problems that remain.

## Read this first: the CPA slot makes Theorem 5.3 vacuous

`headline53_hyps_unsat` (in `clio/HeadlineTheorems.lean`) proves
that the hypotheses of `headline53_corrected` are contradictory for
every scheme whose key generation and encryption have total weight
one. The reason is the CPA slot: `CPA_secure_pptM` ranges over all
cost models, including the trivial one, so it is information-theoretic,
and an unbounded adversary that tests support membership breaks any
correct weight-one scheme (`not_cpa1005`). The paper-level
`CPA_secure` fails the same way (`cpa_secure_unsat`).

Consequences for the list below:

- Challenge 1 (scheme weight) cannot be discharged by folding
  weight one into `Cryptosystem`: that would make the corrected
  Theorem 5.3 provably vacuous for every scheme in scope.
- The "faithful CPA" item under "Adjacent open work" is not
  adjacent: it is the prerequisite. Until CPA security is stated
  against a genuinely bounded adversary class (or as an explicit
  reduction bound, ctaAdv(A) ≤ Σ cpaAdv(Bᵢ(A)) with each Bᵢ built
  from A), discharging any other carry does not yield a meaningful
  Theorem 5.3.

## What counts as a discharge

For each carried assumption, any of these would count:

1. **Derivation.** Prove the carried statement from the primitive
   guards plus the other, strictly more basic model facts — for
   example from CPA security, label typing, scheme correctness,
   and a faithful polynomial-time adversary model.
2. **Consumer bypass.** Rework the consuming proof so it no
   longer needs the assumption, or needs only a form that is
   already derivable.
3. **Faithful restriction, honestly labelled.** Restrict the
   headline adversary/program class to the dissertation's class
   (well-typed choices, polynomial-time strategy, probabilistic
   alignment) and prove the assumption there — provided the
   restriction is presented as a statement change, not smuggled
   in as a discharge of the unrestricted headline.

These do **not** count: renaming or unioning hypotheses,
repackaging the exact consumer form under a natural-sounding
name, proving the assumption only at a degenerate instance
(empty encryption, constant scheme, identity strategy) and
claiming the general case, or exhibiting the assumption by
recording the arising data itself (a "presentation" whose common
datum secretly encodes the secret-dependent run is bookkeeping,
not a presentation).

## Why these challenges arose at all

None of the carries is a suspected gap in the paper. They are
artifacts of formalising a computational-cryptography argument in
a setting that did not already contain one:

- **No computational-cryptography framework.** Core Lean has no
  PPT adversary model, no game or negligibility library. The
  framework here — exact rational weights (`Frac`), explicit
  distributions (`Dist`), negligibility, a budget-plus-efficiency
  ppt model — was built inside the development. Every place the
  paper says "polynomial-time" or "negligible" and moves on, the
  formalisation must either build the corresponding machinery or
  state the consequence it needs. Several carries are exactly
  those consequences, stated directly.
- **Explicit weights.** Because distributions carry explicit
  rational weights, the model initially allowed operations of
  total weight greater than 1 — amplification artifacts no
  randomized algorithm exhibits. Counterexamples exploited this
  until the weight discipline was made explicit.
- **Untyped adversary choices.** In the dissertation the
  adversary's term and values are well typed. In the headline
  model here, choices are largely untyped data, so facts the
  paper gets from typing (ground keys, label discipline,
  fetch-type agreement) must be recovered case by case or
  assumed.
- **Arbitrary strategy.** The paper's adversary is a
  polynomial-time strategy applied identically to both runs,
  constrained by indistinguishability. The headline model here
  began with an arbitrary transformer on whole interaction
  distributions, which can inspect histories and branch on
  secret-dependent structure — behaviour the appendix invariant
  rules out by construction. Consequences of the simulation
  therefore appear as named assumptions.
- **Exact versus probabilistic alignment.** The appendix
  simulation (Lemma 8, Preservation of Low Equivalence) allows
  negligible-probability failure. Parts of this development
  demand exact support alignment instead, which is stronger than
  the paper and sometimes false where the probabilistic form is
  true.
- **Quantifier order.** Several obstructions are pure
  quantifier-order facts: a bound at each index separately does
  not give a bound uniform over a growing family of indices; a
  discipline checked run-by-run does not give one object serving
  both runs; indistinguishability at a fixed keystore is not
  supplied by CPA, which averages over key generation. The paper
  glides over these because its adversary is a single
  polynomial-time machine; the formalisation must price them.

## How this diverges from the paper, and why

The dissertation's proof rests on a simulation invariant
(Appendix C.2.2, Lemma 8): configuration low equivalence, equal
version maps, and valid interaction distributions — secret
encryptions of equal-length plaintexts, readable encryptions
agreeing, a category-key split — preserved step by step under
the same polynomial-time strategy, with negligible failure
allowed and the adversary's choices well typed. Lemma 7 turns
CPA security into indistinguishability of the valid families;
Lemma 8 preserves the invariant.

This development built the game and hybrid accounting first,
against a thinner model, and only later wired the appendix
invariant in. The divergences that matter for the challenges:

| Paper | Here | Consequence |
|---|---|---|
| Well-typed term and values | Largely untyped choices | Typing consequences become hypotheses or case work |
| PPT strategy, same both runs | Arbitrary distribution transformer, later kernel form at the strategy slot (`StrategySlot2237`) | Secret-dependent branching must be excluded by discipline |
| Probabilistic alignment, negligible failure | Exact support alignment in places | Stronger-than-paper carries; some exact forms refuted |
| Implicit ppt termination and size bounds | No cost model charges trace length, label size, value types, and excursion steps together | Size and clock stated as carries |
| Signatures inside the valid-interaction invariant | CPA says nothing about signature leakage | Signature discipline carried separately |
| Adversary is one machine; uniformity is automatic | Bounds proved per index / per sample | Uniformity over arising indices and samples is a real gap |

The ongoing direction is to close the model gap — typed choices,
ppt strategy discipline, probabilistic alignment — and then
recheck which carries become consequences of the invariant.
Where a carry is exactly a clause of the appendix invariant
stated in distribution, that is the intended discharge route.

## The challenges, carry by carry

### 1. Scheme weight (`SchemeTot1491`)

**Carried:** encryption, signing, and key generation are proper
subdistributions, total weight at most 1.

**Why it is mild:** real schemes have total weight exactly 1;
the bound even permits failure mass. The counterexamples that
forced it needed encryption weight 2 per label clause,
compounding to `2^k` over `k` clauses.

**Obstruction:** none mathematical — this is a modelling
artifact of explicit weights. It is carried because the
headline statement previously lacked it, so adding it changed
the statement.

**Discharge route:** fold properness into the definition of a
cryptosystem in the model, so every scheme in scope satisfies
it by construction, and recheck that no consumer was silently
spending improper weight. Success means the hypothesis
disappears from the headline because the type enforces it.

### 2. Read-run alignment (`ReadRunsArisingBound1052`)

**Carried:** the read runs that actually arise in the two
compared executions line up, so corresponding hybrid steps talk
about corresponding reads.

**Why it is mild:** it is a statement about read structure in
arising executions, not a cryptographic assumption; the
counterexamples are misaligned read structures, not breaks.

**Obstruction:** as stated it is exact support alignment,
stronger than the appendix's negligible-failure simulation.
Supportwise alignment is weight-blind: two runs can align on
supports while their weights differ enough to give advantage
exactly 1/2, with no template representation. So the exact form
cannot be derived from CPA plus support preservation; the
probabilistic form is the paper's actual content.

**Discharge route:** replace exact alignment with the
probabilistic Lemma 8 coupling — arising runs coupled with
negligible bad mass — derived from the simulation invariant
under typed choices and a ppt strategy, and rewire the hybrid
consumer to spend bad mass instead of support equality.

### 3. Version discipline, uniformly (`NaturalRead2213`, `NaturalSampled2213`)

**Carried:** version-mismatched reads and sampled puts
contribute only negligible advantage, uniformly over the arising
index.

**Why it is mild:** version discipline is the replay-protection
mechanism; mismatched-version material should be unusable at
any arising index, not just each index separately.

**Obstruction:** per-index negligibility — what CPA and
simulation reasoning deliver — does not imply the uniform bound.
A spike family (advantage concentrated at a moving index) is
negligible at every fixed index and non-negligible uniformly.
Inhabitation is so far exhibited only at a degenerate
empty-encryption scheme; a proper-scheme instance is open.

**Discharge route:** either bound the number of arising indices
by a constant (then per-index plus finiteness uniformizes — but
finite program text alone does not supply a constant count), or
prove the bound directly in uniform form from the invariant,
with the index quantified inside the negligible bound. A
proper-scheme inhabitation exhibit is a worthwhile partial
result either way.

### 4. Size (`SizeNatural1735`)

**Carried:** arising trace length and readable clause count are
polynomially bounded.

**Why it is mild:** it is what polynomial-time execution means,
stated directly because no cost model here charges trace
length, label size, and value types together.

**Obstruction:** preservation alone does not keep a run inside
a polynomial budget; a per-step increment bound plus an initial
bound does, and those increments are not currently charged by
any cost model. The adopted strategy slot's output bound is
input-relative, so this carry is load-bearing where older
coverage silently paid a uniform bound.

**Discharge route:** a faithful cost model that charges output
trace length and clause count (and label/value size) to the
adversary/program budget, with the size bound derived from the
budget. The derivation obligations are known: invariant
preservation plus per-step increments give the polynomial
budget; preservation by itself exits the budget.

### 5. Uniformity (`UniformityNatural1735`)

**Carried:** at genuinely arising instances, one guard supplies
both the read-skeleton bound and the uniformity data; vacuous
elsewhere.

**Why it is mild:** it is demanded only where instances
genuinely arise, and it packages two faces of one guard rather
than assuming two independent facts.

**Obstruction:** per-index bounds provably do not assemble into
it, and the ppt predicate as formalised is only bounded output,
so the assembled guard is genuinely assumed. This is the same
quantifier-order gap as the version discipline, at the level of
the whole hybrid assembly.

**Discharge route:** a faithful ppt model in which one machine
produces all indices — uniformity then comes from the machine,
not from assembling per-index bounds — or a direct uniform
assembly proof over arising instances with the guard derived
from typing plus the invariant.

### 6. Clock (`CarriedClock2271`)

**Carried:** an arising program family's high excursions return
within a polynomial clock.

**Why it is mild:** the dissertation's model already includes
polynomial-time termination; the carry makes that implicit
assumption explicit. It is exhibited on the first-order
fragment, where a structural weight decreases at every non-stuck
step.

**Obstruction:** typing, size, the strategy slot, and
valid-append provably do not supply termination: a typed
`fix`-loop self-loops at a high label, first-order programs can
reach stuck high configurations, and no strategy rescues either
(the strategy rewrites histories, not the program). Fuel is not
a clock, and aborting an excursion is not the semantics.

**Discharge route:** charge excursion steps in the cost model
so ppt programs carry a linked polynomial measure by
construction, or restrict headline programs to a fragment with
a structural measure plus no reachable stuckness — the latter
narrows the program class well inside the dissertation's, so
the cost-model route is the faithful one.

### 7. Valid append (`CarriedValidAppend2285`)

**Carried:** the strategy appends valid interactions sampled
independently of the history; one history-independent appendage
distribution serves both runs.

**Why it is mild:** it is the paper adversary's interaction
discipline stated at the kernel, inhabited by the identity
strategy, and it makes extended slots common context in
distribution with no CPA pricing.

**Obstruction:** kernel form alone does not imply it — a
branching kernel is a kernel strategy with no common appendage.
Quantifier order is the crux: checked run-by-run, an appendage
can hardcode the secret choice and satisfy acceptance at each
fixed choice with advantage exactly 1; one common appendage
distribution chosen before the secret choice excludes that
witness. Validity by acceptance (the entry deserializes) is
weaker than validity by provenance (the entry is an honest
serialization of a strategy-chosen value): decryption of junk
ciphertexts is unconstrained by CPA, so an acceptance-form
adversary can in principle fetch secret-dependent material.

**Discharge route:** derive the discipline from a faithful ppt
adversary model — one machine, chosen before the secret bit,
appending interactions it generated itself (provenance form) —
or prove the consumers only ever spend the one-kernel-across-
the-pair form, where the common-distribution content is already
paid by the quantifier order.

### 8. Signatures (`CarriedSign2285`)

**Carried:** signatures of low-equivalent payloads at a label
come from one common distribution; signatures do not leak the
secret part of a payload.

**Why it is mild:** strictly weaker than message-independence
(signing may depend on public payload components), free without
integrity categories, and exactly the integrity analogue of
what CPA prices for confidentiality.

**Obstruction:** CPA security alone does not supply it: there
is a CPA-secure scheme whose signatures leak the secret payload
component, defeating even genuine tests. Integrity layers are
simply not priced by a confidentiality assumption.

**Discharge route:** price integrity layers from an EUF-style
assumption in the CTA headline (a statement change to weigh
against the paper, where the invariant's valid-interaction
clause covers signatures), or derive common signatures from the
invariant's readable-agreement clause once that clause is wired
into the headline model. Common signatures, once available,
return the full supply; the gap is exactly the leak scheme.

### 9. Skeleton (`CarriedSkeleton2293`)

**Carried:** at boundary-related pairs, low-step successors
have equal distributions of the adversary-visible readable
history, secret puts erased.

**Why it is mild:** it is the readable clause of the appendix
invariant, distributional as in the paper, demanding nothing
supportwise about individual histories.

**Obstruction:** derivation from put-history agreement is
blocked at schedule level, and schedule alignment plus
genuineness do not give skeleton equality — readable puts with
distinct ciphertexts, and weight-split appendages, separate the
notions. Readable preservation is strictly stronger than the
carried distribution-level clause, and supportwise agreement
plus weight shape is stronger still; the carry is exactly the
distribution-level content.

**Discharge route:** the appendix invariant itself: readable
encryptions agreeing is a clause of valid interaction
distributions, preserved by Lemma 8. Wiring typed choices and
the invariant into the headline model should supply skeleton
preservation as a consequence rather than a discipline.

### 10. Presentation, and the boundary (`CarriedPresentation2310`, `BoundaryCarry1485`)

**Carried:** the arising runs admit a coupling-level
presentation — one common appendage coin bound once per sample,
histories coupled to the coin-appended template with negligible
failure, and guesser, contexts, and plaintext schedules
depending on the sample only through the category public keys,
at uniform slot count with pointwise equal plaintext lengths.
From CPA plus this presentation, the boundary item
(first/last hybrid gap negligibility, `BoundaryCarry1485`) is
derived; the presentation itself is not derived.

**Why it is mild:** it is an execution-level discipline about
runs that actually arise, in the paper's probabilistic form —
negligible coupling failure rather than exact list equality,
equal lengths the paper's clause at schedule level. It says the
adversary-visible presentation smuggles no secret-key or
secret-choice dependence into guesser or schedule.

**Obstruction:** each component is priced and sharp. Exact
schedule realization is refuted (a coin appendage makes arising
history and arising-puts support disagree). Public dependence
for the guesser is not derivable in general: a coin-flip
guesser adversary has both guessers on the arising support at
the same public keys. Uniform lengths fail for mismatched
schedules on nonempty support. And the presentation must not
be exhibited by recording: a common datum that encodes the
secret-dependent run satisfies the letter and none of the
content. Restricting the adversary to factorized guessers would
exclude a paper-shaped polynomial-time adversary, and
restriction alone buys neither coupling realization nor
factorization nor gen-distributed keys.

**Discharge route:** this is distributional Lemma 8. The supply
side is done — CPA gives indistinguishability for genuine
tests, multi-category layered supply, and joint
(guesser, history) supply; couplings assemble the boundary
from the presentation. What remains is exhibiting the
presentation for arising runs from typing plus the other
carries: schedule commonness from the low view, plaintext
equal-length from the skeleton readout, public dependence from
a table-backed invariant (every history entry a program put or
a provenance appendage with known plaintext, so fetch returns
known values by correctness and nothing secret-dependent enters
the schedule). The provenance form of valid-append (challenge
7) is the hinge: under acceptance-form validity, junk-decryption
leakage blocks the table invariant.

## Adjacent open work

- **Faithful CPA.** The CPA slot still runs through a cost model
  whose trivial instance makes formalised CPA security
  information-theoretic over all families. A faithful repair —
  fixed cost model, budgeted guesser — changes the meaning of
  the assumption and is a separate decision, not a discharge.
  The strategy slot has already been repaired this way
  (`StrategySlot2237`: kernel form, input-charged coverage,
  identity admitted, secret-branching excluded); the CPA, EUF,
  and guesser slots have not.
- **Proper-scheme inhabitation.** Several carries are exhibited
  only at degenerate instances (empty encryption, constant
  scheme, identity strategy). Exhibiting them at an honest,
  correct, CPA-secure scheme with nonempty supports would show
  the carries are not vacuous where it matters.
- **Off-diagonal supply.** Correctness, both-high hypotheses,
  and fetch bridges at two keystores remain headline/typing
  supply; correctness is not a CPA corollary (a constant scheme
  is CPA-secure and incorrect), and fetch bridges are not
  supplied by CPA either.
- **Paper-shaped headline.** Assembling the restricted headline
  (typed choices, adopted strategy slot, supply, preservation)
  end to end, and reporting its fruitfulness honestly as a
  restriction, is the cleanest test of whether the appendix
  foundation discharges the carries in the paper's own model.

## How to attack these

The highest-leverage single move is closing the model gap:
typed adversary choices, a faithful ppt strategy (one machine,
provenance appendages, charged excursion steps and output size),
and probabilistic alignment throughout. Challenges 2, 4, 5, 6,
7, 9, and 10 are all, in different vocabulary, consequences of
the appendix invariant in that model; challenges 3 and 8 need
additionally the uniform-quantifier and integrity pricing
respectively; challenge 1 is definitional hygiene.

Until then, the honest statement of the result is the one in
the README: both headlines proved in corrected conditional
form, 0 outstanding counted hypotheses, every former item
carried in natural form, none discharged. A discharge of any
single carry — derivation, bypass, or faithful restriction
honestly labelled — is a genuine strengthening, and this file
is the list to work from.
