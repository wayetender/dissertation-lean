# Challenge packet: Clio headline theorems (Theorems 5.3 and 5.4)

## The challenge

Repository: `github.com/wayetender/dissertation-lean` — a Lean 4 formalisation of
Lucas Waye's Harvard PhD dissertation *Composable Enhancements for Gradual
Assurances* (2017), specifically the Clio chapter (cryptographically secure
information-flow control on key-value stores; CCS 2017).

Two reference points:

- **Base commit `8825766`** (2026-11-30): `clio/Clio.lean`, 927 lines. This is
  the deterministic core only — DC-label lattice, keystores, the floor
  invariant (Lemma B.9, corrected reading; the literal syntactic reading is
  *disproved* there), the deterministic core of Theorem 5.4
  (`no_forged_store`), abstract crypto round trip. The headline theorems
  (5.3 CTA security, 5.4 leveraged forgery) are explicitly **not formalised**
  at this commit: no computational games, no ppt adversaries, no negligible
  advantage. Starting here means building the game layer yourself.
- **Current pushed snapshot `2fa948d`** (through §922; local work continues
  past it): `clio/CTAGame.lean`, ~790,000 lines. The games, adversary model,
  and reductions are built; both headline theorems are assembled
  *conditionally*, with exactly **14 counted outstanding hypotheses** (listed
  in §4 below; only hypotheses of the two headline theorems count — paper
  lemmas were proof scaffolding and are not counted).

**What success looks like**, in increasing order:

1. Discharge one or more of the 14 counted hypotheses in their stated form
   (or in a strictly weaker form, with the weakening proved strict or at
   least shown to still feed the headline consumer).
2. Prove either headline theorem in the exact form quoted in §2 below,
   from hypotheses that are standard cryptographic assumptions
   (CPA / IK-CPA / EUF-CMA security, crypto correctness) plus explicitly
   listed side conditions — nothing else smuggled in.
3. A genuine counterexample to a counted hypothesis or to a headline
   statement as formalised, with the exact point of failure identified.
   This counts as success; several earlier statement forms turned out false
   (see §5).

**How to report results:** give (a) the exact statement you proved or
refuted, verbatim, with any difference from §2 flagged explicitly;
(b) the full list of hypotheses/axioms it depends on (`#print axioms`
output); (c) self-contained Lean code that compiles under the ground rules
in §6, or a precise proof sketch identifying the one step you could not
formalise; (d) which counted item(s) it discharges, if any. A proof that
quietly assumes a counted hypothesis, or that proves a weaker/different
statement without flagging the change, does not count.

## 1. Brief

Clio extends LIO-style information-flow control with an untrusted key-value
store: labeled values are encrypted per confidentiality category and signed
per integrity category, serialized with version numbers against replay, and
decrypted/verified on fetch. Theorem 5.3 (CTA security) says an adversary
who supplies a program and two low-equivalent labeled values cannot tell
which value was run, except negligibly. Theorem 5.4 (leveraged forgery)
says an adversary who does not hold principal `p`'s private key cannot
leverage the store into producing a fresh value whose integrity implies
`p`, except negligibly, assuming EUF-CMA security of the signature scheme.

Fresh eyes are welcome — a different proof route is fine. But the target
statements are the ones in §2, in the model sketched in §3. If your route
needs different statements, say exactly how they differ and why yours are
the right ones.

## 2. Headline statements (verbatim, current frontier form)

Provenance: `clio/CTAGame.lean` at local head past `2fa948d`. Section
numbers (§549, §600, §602, …) are work-order numbers in the file, not
dissertation sections. The per-parameter frontier forms below are what the
14 counted hypotheses feed; the original uniform forms are
`CTA_secure_of_pptM` (§100, line 61539: `CTAPptHypothesesM cs codec →
CTA_secure (lioModel cs codec)`, proved in §102 from a restated bundle) and
`LF_secure` / `leveragedForgeryTheorem` (lines 1156–1167:
`EUF_CMA_secure cs → LF_secure M`). Unrestricted `CTA_secure` from standard
assumptions alone is **not** recovered; the conditional frontier below is
the honest current state.

### 2.1 Theorem 5.3 — CTA security, frontier form (§549/§600)

```lean
def CTA_secure549 {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey) (ps : List String) (j : Nat) :
    Prop :=
  (∀ (pubs : List PubKey) (c : CTAChoice (lioModel cs codec)),
    c ∈ (A pubs).map Prod.fst →
    CTAChoice.valid (lioModel cs codec)
      ((lioModel cs codec).authorityOf P0) c) →
  CompIndist (fun n => ctaExperiment (lioModel cs codec) P0 A ps j n false)
    (fun n => ctaExperiment (lioModel cs codec) P0 A ps j n true)
```
(CTAGame.lean lines 257386–257398.)

This is proved from the two-conjunct §600 bundle
`CTAPptHypothesesM2_600 := AdvNeg600 ∧ TW600` by
`cta_secure549_of_bundleM2_600` (line 280907), where:

```lean
def AdvNeg600 {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey) (ps : List String) (j : Nat) :
    Prop :=
  Valid599 cs codec A P0 →
  Negligible (fun n => ctaAdvantage (lioModel cs codec) P0 A ps j n)

def TW600 {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey) (ps : List String) (j : Nat) :
    Prop :=
  ∃ N0 : Nat, ∀ n : Nat, N0 ≤ n →
    Dist.totalWeight (ctaExperiment (lioModel cs codec) P0 A ps j n false) ≈ Frac.one ∧
    Dist.totalWeight (ctaExperiment (lioModel cs codec) P0 A ps j n true) ≈ Frac.one
```
(lines 280834–280855; `Valid599` is the choice-validity antecedent of
`CTA_secure549`, named at line 280556.)

Plain English: fix a cryptosystem, codec, adversary `A`, initial keystore
`P0`, protected principals `ps`, and step count `j`. If every choice `A`
can return is valid (the two labeled values are low-equivalent w.r.t.
`P0`'s authority), then the two experiments — run `A`'s program with value
0 vs. value 1 for `j` steps in the real LIO/store semantics, hand the
observed trace to `A`'s distinguisher — are computationally
indistinguishable in the security parameter `n`. The counted content lives
inside supplying `AdvNeg600` (advantage negligibility, via the hybrid/CPA
reduction) and `TW600` (the experiments are eventually proper
distributions); the assembly from those two is proved.

### 2.2 Theorem 5.4 — Leveraged forgery, frontier form (§602)

```lean
def LFBound602 {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : LFAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (p : Principal) (j j' : Nat) : Prop :=
  P0.lookup p = none →
    (Negligible fun n => Frac.add
      (eufAdvantage cs (lfWrapperSampled cs codec A P0 j j' n p) n)
      (Dist.prob (lfReplayExperimentGen cs codec A P0 p j j' n)
        (fun b => b))) ∧
    (∃ N : Nat, ∀ n : Nat, N ≤ n →
      Dist.prob (leveragedForgeryExperiment (lioModelPk539 cs codec)
          P0 A p j j' n) (fun b => b) ≤
        Frac.add
          (eufAdvantage cs (lfWrapperSampled cs codec A P0 j j' n p) n)
          (Dist.prob (lfReplayExperimentGen cs codec A P0 p j j' n)
            (fun b => b)))
```
(lines 283274–283291), and the headline consumer, proved:

```lean
theorem lfSecureFresh602_at {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : LFAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (p : Principal) (j j' : Nat)
    (h : LFBound602 cs codec A P0 p j j')
    (hfresh : P0.lookup p = none) :
    Negligible fun n =>
      Dist.prob (leveragedForgeryExperiment (lioModelPk539 cs codec)
        P0 A p j j' n) (fun b => b)
```
(line 283329; proof by eventual monotonicity from `LFBound602`.)

Plain English: if `p` is fresh (no entry in the initial keystore `P0` —
this freshness condition is itself one of the 14 counted items, and the
headline is *false* without it), then the probability that the adversary
wins the leveraged-forgery game is negligible. The win probability is
bounded by an EUF-CMA wrapper advantage plus a replay-experiment
probability, and that sum is negligible. The counted content lives inside
supplying `LFBound602` (via the §598 package, whose coverage conjunct
carries the strategy-discipline item below).

## 3. Key definitions (compact)

- **Probabilities** are exact rationals (`Frac`, carrying `0 < den`);
  `Dist α` is a finite weighted list of outcomes. `Dist.prob d P` is the
  total weight of outcomes satisfying `P`; `Dist.totalWeight` must be
  `≈ Frac.one` for a proper distribution (this is a real obligation, not
  automatic — junk weights were an early obstruction, fixed 2026-11-30).
- **Negligible** (line 843): `∀ c, ∃ N, ∀ n ≥ N, f n < 1/(n+1)^c`.
- **CompIndist** (line 855): for every distinguisher `D : Bool → Dist Bool`,
  the advantage `|Pr[D(X_n)=1] − Pr[D(Y_n)=1]|` is negligible. Note: the
  paper quantifies over non-uniform ppt distinguishers; here the
  quantifier ranges over *all* distinguishers in the model, and ppt-ness
  is carried on the adversary side (below). Flag it if your route changes
  this.
- **Adversary model — budget-based ppt.** There is no machine model.
  A cost model assigns each adversary/strategy/distinguisher a budget
  function of `n`; ppt means the budget is polynomially bounded
  (`PPTDegree d`) and supports are covered (`SupportsCoveredM`). E.g.
  (line 61489):
  ```lean
  def PptCTAAdversaryM … (A : CTAAdversary (lioModel cs codec)) : Prop :=
    ∃ (cm : CostModelM) (d : Nat),
      PPTDegree d (fun n => cm.budget A n) ∧
      (∀ (pubs : List PubKey) (c : CTAChoice (lioModel cs codec)),
        c ∈ (A pubs).map Prod.fst →
          PPTDegree d (fun n => cm.budget c.2.2.2.1 n) ∧
          PPTDegree d (fun n => cm.budget c.2.2.2.2 n) ∧
          SupportsCoveredM cm c.2.2.2.1 ∧ SupportsCoveredM cm c.2.2.2.2) ∧
      SupportsCoveredM cm A
  ```
  Warning, learned the hard way: an existential cost model makes ppt-ness
  vacuous in the trivial-model direction; the content is in the
  fixed-faithful-model conjuncts of the bundles. A faithful cost model is
  exhibited (`costModelM_faithful_inhabited`). Standard assumptions are
  stated in the same style: `CPA_secure_pptM`, `IKCPA_secureM`,
  `EUF_CMA_secure` — uniform negligible advantage over ppt adversaries.
- **CTA experiment** (line 1000): generate fresh keys for `ps` at parameter
  `n`, combine with `P0`, let `A` see the public keys and return a choice
  `(t, v0, v1, S, A2)` (program, two labeled values, store strategy,
  distinguisher), run `t` applied to `v_b` for `j` steps under strategy
  `S`, feed the observed trace to `A2`. Validity of the choice
  (low-equivalence of `v0`, `v1`) is a side condition on the theorem, not
  checked inside the experiment.
- **Leveraged-forgery experiment** (line 1134): generate a fresh key for
  `p`, adversary runs a program for `j` steps (high run), then a second
  program for `j'` steps starting from `Start(P0)` (low run); adversary
  wins iff the low trace contains a fresh high-integrity value (label
  integrity implying `p`) not present in the high trace
  (`freshHighValue`).
- **The model** `lioModel cs codec` is the concrete LIO term language with
  real store semantics (step function, version map, fetch replay/missing
  cases); `lioModelPk539` is its pk-only corrected variant used on the LF
  side. Labels are DC-label triples ⟨C, I, A⟩ as in the base commit.

## 4. The 14 counted outstanding hypotheses

Current frontier forms (each has been repeatedly restricted to exactly
what its headline consumer uses; the name's number is the section that
introduced that form). One line each: what it assumes / why it's open.

CTA side (feeding `AdvNeg600` / `TW600`):

1. `UniformityEvSepGuard915` — eventual choice-support skeleton constancy,
   separate write/read skeletons, count-guarded. Open: uniform strategy
   support is a genuine stipulation; no supply route known.
2. `CodecLength928` — serialized-message length control at arising
   instances (encryption/signing length charges). Open: codec length is
   primitive scheme supply.
3. `VersionEqSameEvArisingTypedAt929` — version equality at same-label/
   same-key hybrid positions (the `AlignedPut` remainder), eventual,
   arising, typed, at the consumer's signature. Open: alignment of the
   two hybrid runs' puts is not proved in general.
4. `SerializeTypeInjTypedEvAdv925` — serialize type-injectivity at typed
   witnesses, eventual, adversary-reached sampled keystores (also feeds
   `AlignedPut`). Open: injectivity is codec supply, false for some
   codecs.
5. `ReadVersionEqSameEvArisingInj922` — read-side version equality (the
   read-wrapper remainder), eventual/arising/injectivity-guarded. Open:
   same alignment problem on the read side.
6. `ReadRunsAlignedEvConstGap927` — read runs stay aligned eventually,
   guarded by gap-constancy antecedents. Open: read-gap alignment supply.
7. `ReadGapLastOnly917` — last-read-gap bound at parameters with ≥2
   readable positions. Open: gap bound supply.
8. `RatioEvAt926` — read re-keying zero-ratio bound, eventual, exact
   consumed form. Open: re-keying error supply.
9. `ClauseFixedOrReadDisc930` — clause-length bound (fixed exponent or
   few readable positions), guarded by no-zero-clause-put discipline.
   Open: clause bound is scheme/label supply.
10. `TraceOrReadDisc933` — traces are polynomially short or have few
    readable positions, at disciplined adversaries, eventually. Open:
    trace-length supply; the polynomial trace bound is the exact
    remaining trace stipulation.
11. `AdvStrategyWeightSerValidCount923` — telescope strategy weight:
    eventual, serialize-good generated keystores, valid choices,
    positive hybrid count. Open: primitive scheme weight supply.
12. `CryptoWeightMsgEvAdvCountValid935` — telescope enc/sign weight:
    eventual, sign-reachable bundles, adversary-reached generated
    keystores, positive count, valid choices. Open: primitive scheme
    weight supply.

LF side (feeding `LFBound602`):

13. `StrategyReachStorePBoundarySupp931` — LF strategy discipline:
    boundary nonemptiness at store redexes whose label can mention `p`,
    at supported keystores inside coverage. Open: strategy supply; not
    outright true.
14. Freshness `P0.lookup p = none` — `p` has no entry in the initial
    keystore. Open: cannot be removed; the LF headline is false at
    non-fresh `p` (witness proved). Supplying the bound at fresh
    parameters is the remaining work.

## 5. Known dead ends — do not retry as stated

Each of these was proved false, vacuous, or superseded; retrying the
literal form wastes the attempt:

- Lemma B.9 floor invariant under the *syntactic* strict order (false;
  counterexample in base commit). Use the logical-equivalence reading.
- `Start(P) ⊑ Clr(P)` without a private-key side condition (false).
- Unrestricted `CTA_secure` from the §100 bundle as originally stated;
  naive run alignment (false: a high labeled key can differ across
  low-equivalent runs); one-step both-high low-equivalence preservation
  (false even well-typed; two-step reset+label form is the true one).
- Exact-zero `probB6`; ∀-form `hGot`; §200 trichotomy; `appL` standalone /
  Corrected2-strength forms; `AlignedPut` in its §265 form; the five bind
  conditions (§268); `NoRestoreStored` (§272); `NoSecondLeave` (§274);
  corrected restore/second-leave (§311); `MigIdx` (retired §261);
  `Corrected8`–`Corrected12` (superseded/vacuous); `Corrected3` (false,
  §350); `TraceCovered345` (impossible as stated, §348);
  `LFVerifyResolves` as stated (false; p-free-integrity correction
  proved, integrity-mentions-`p` case is the counted content).
- Swap chains are load-bearing in the current proof; no direct-proof
  shortcut has been found. Sanitizing-wrapper route is dead.
- Codec converses (`DecImpliesEncAt817`, `CodecDecodeEncodeUnbundled824`,
  `VerifyImpliesSignedEncoded828`, `CodecUnbundleEncVerifying831`) feed
  only the `NoForgedStore` endpoint, not the headlines — retired from the
  count Dec 14; don't spend effort there unless aiming at that endpoint.

## 6. Ground rules

- **Import-free Lean 4.10.0 core only.** No Mathlib, no Lake, no module
  split, single file. (Lucas's standing decision; it shapes what proof
  routes are available — e.g. no probability library, rationals and
  distributions are hand-rolled.)
- **No `sorry`.** `#print axioms` on every headline claim must show only
  `propext`, `Classical.choice`, `Quot.sound` (or fewer).
- **Statements must match §2**, or every difference flagged explicitly
  with justification. Quietly assuming a counted hypothesis, weakening
  validity/freshness, or restricting the adversary class without flagging
  it invalidates the result.
- False statements should be proved false with counterexamples rather
  than forced; a refutation of a counted item is a welcome result.
- Section numbers are work-order numbers, not dissertation sections;
  anchor claims to theorem names.
