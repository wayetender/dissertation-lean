# PROMPT — a formalization challenge (self-contained; everything you need is in this document)

You are being given a formalization challenge. This document is
self-contained: do not assume access to any repository. It contains the
exact current statements of the two headline theorems from my PhD
dissertation (Theorem 5.3, CTA Security, and Theorem 5.4, Leveraged
Forgery, from *Composable Enhancements for Gradual Assurances*, Harvard
2017, Clio chapter / CCS 2017), the definitions needed to parse them, the
14 outstanding hypotheses the current formalization still assumes, and a
list of known false forms and dead ends. (Provenance only: the work lives
at github.com/wayetender/dissertation-lean; line numbers below refer to
`clio/CTAGame.lean` there. You do not need it.)

Your task: discharge as many of the 14 counted hypotheses (§4) as you
can, prove either headline theorem (§2) outright, or refute a counted
hypothesis / headline statement with a genuine counterexample. All three
count as success; see the success tiers in §1.

Ground rules:
- Lean 4.10.0, import-free Lean core only — no Mathlib, no Lake, single
  file. Rationals and distributions are hand-rolled (see §3).
- No `sorry`, no new axioms. `#print axioms` on your final theorems must
  show only `propext`, `Classical.choice`, `Quot.sound` (or fewer).
- The theorem statements in §2 are the target. If you change a statement,
  say so explicitly and explain why; a proof of a weaker or different
  statement does not count as solving the challenge.
- A proof that quietly assumes one of the counted hypotheses, or an
  equivalent of one, does not count as discharging it.
- The known false forms in §5 have explicit counterexamples; do not retry
  them as stated.
- Fresh eyes are welcome: a different proof route, or rebuilding the game
  layer from the deterministic core described in §3, is fine — but the
  target statements must match §2 or every difference must be flagged.

Report back with: (a) the exact statement you proved or refuted, verbatim,
with any difference from §2 flagged explicitly; (b) which counted
item(s) it discharges, if any; (c) the complete Lean code, or a precise
proof sketch identifying the one step you could not formalise; (d) the
`#print axioms` output. If you get stuck, report the precise point where
you got stuck and what additional assumption would unblock you — that is
also a useful result.

---

## 1. Brief and success tiers

Clio extends LIO-style information-flow control with an untrusted key-value
store: labeled values are encrypted per confidentiality category and signed
per integrity category, serialized with version numbers against replay, and
decrypted/verified on fetch. Theorem 5.3 (CTA security) says an adversary
who supplies a program and two low-equivalent labeled values cannot tell
which value was run, except negligibly. Theorem 5.4 (leveraged forgery)
says an adversary who does not hold principal `p`'s private key cannot
leverage the store into producing a fresh value whose integrity implies
`p`, except negligibly, assuming EUF-CMA security of the signature scheme.

Current state: the games, adversary model, and reductions are built; both
headline theorems are assembled *conditionally*, with exactly **14 counted
outstanding hypotheses** (§4; only hypotheses of the two headline theorems
count — paper lemmas were proof scaffolding and are not counted).
Unrestricted `CTA_secure` from standard assumptions alone is **not**
recovered; the conditional frontier in §2 is the honest current state.

What success looks like, in increasing order:

1. Discharge one or more of the 14 counted hypotheses in their stated form
   (or in a strictly weaker form, with the weakening proved strict or at
   least shown to still feed the headline consumer).
2. Prove either headline theorem in the exact form quoted in §2, from
   hypotheses that are standard cryptographic assumptions (CPA / IK-CPA /
   EUF-CMA security, crypto correctness) plus explicitly listed side
   conditions — nothing else smuggled in.
3. A genuine counterexample to a counted hypothesis or to a headline
   statement as formalised, with the exact point of failure identified.
   Several earlier statement forms turned out false (see §5).

## 2. Headline statements (verbatim, current frontier form)

Section numbers (§549, §600, §602, etc.) are work-order numbers in the file,
not dissertation sections. The per-parameter frontier forms below are what
the 14 counted hypotheses feed.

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
`cta_secure549_of_bundleM2_600`, where:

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
```

```lean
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

```lean
def Valid599 {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey) : Prop :=
  ∀ (pubs : List PubKey) (c : CTAChoice (lioModel cs codec)),
    c ∈ (A pubs).map Prod.fst →
    CTAChoice.valid (lioModel cs codec)
      ((lioModel cs codec).authorityOf P0) c
```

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
(CTAGame.lean lines 283274–283291.)

and the headline consumer, proved (proof by eventual monotonicity from
`LFBound602`; statement verbatim, proof omitted):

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
(CTAGame.lean lines 283329–283338; signature only.)

Plain English: if `p` is fresh (no entry in the initial keystore `P0` —
hypothesis 14 in §4, and the headline is *false* without it), then the
probability that the adversary wins the leveraged-forgery game is
negligible. The win probability is bounded by an EUF-CMA wrapper advantage
plus a replay-experiment probability, and that sum is negligible. The
counted content lives inside supplying `LFBound602`.

## 3. Definitions

All Lean blocks in this section are verbatim from CTAGame.lean unless
marked "plain English". Deeper primitives of the concrete semantics
(the step function, store/fetch rules, version map) are described in
plain English at the end of the section; everything named in §2 and §4
is defined verbatim here or in §3.6.

### 3.1 Probabilities: `Frac`, `Dist`, `Negligible`, `CompIndist`

Probabilities are exact rationals. `Frac` is a numerator/denominator pair
carrying `0 < den`; `Frac.one`, `Frac.add`, `≤`, `<`, and `≈` (equality of
rationals, cross-multiplied) are the obvious operations (plain English:
hand-rolled, no quotient type).

```lean
structure Frac where
  num : Nat
  den : Nat
  den_pos : 0 < den
  deriving DecidableEq, Repr
```

```lean
abbrev Dist (α : Type) : Type := List (α × Frac)
```

```lean
def Negligible (f : Nat → Frac) : Prop :=
  ∀ c : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → f n < Frac.invSuccPow n c
```

```lean
def CompIndist (X Y : Nat → Dist Bool) : Prop :=
  ∀ D : Bool → Dist Bool,
    Negligible fun n => Frac.absDiff
      (Dist.prob (Dist.bind (X n) D) (fun b => b))
      (Dist.prob (Dist.bind (Y n) D) (fun b => b))
```

Plain English: `Dist α` is a finite weighted list of outcomes.
`Dist.prob d P` is the total weight of outcomes satisfying `P`;
`Dist.totalWeight d` is the sum of all weights and must be `≈ Frac.one`
for a proper distribution — a real obligation, not automatic (junk
weights were an early obstruction). `Negligible f` means
`∀ c, ∃ N, ∀ n ≥ N, f n < 1/(n+1)^c`. `CompIndist X Y` means: for every
distinguisher `D : Bool → Dist Bool`, the advantage
`|Pr[D(X_n)=1] − Pr[D(Y_n)=1]|` is negligible. Note: the paper quantifies
over non-uniform ppt distinguishers; here the quantifier ranges over
*all* distinguishers in the model, and ppt-ness is carried on the
adversary side (§3.5). Flag it if your route changes this.

### 3.2 Cryptosystem and codec

```lean
structure Cryptosystem (Msg Cipher Signature PubKey PrivKey : Type) where
  gen : Nat → Dist (PubKey × PrivKey)
  enc : PubKey → Msg → Dist Cipher
  dec : PrivKey → Cipher → Msg
  sign : PrivKey → Msg → Dist Signature
  verify : PubKey → Msg → Signature → Bool
  len : Msg → Nat
```

```lean
structure Codec (Msg Signature : Type) where
  encode : Val × Val × Nat → Msg
  decode : Msg → Option (Val × Val × Nat)
  decode_encode : ∀ x, decode (encode x) = some x
  bundle : Msg → List Signature → Msg
  unbundle : Msg → Option (Msg × List Signature)
  -- Only the encoded-message case is needed: `serialize` bundles only
  -- encoded payloads, and `bundle` need not preserve an arbitrary `m`.
  unbundle_bundle : ∀ x ss, unbundle (bundle (encode x) ss) = some (encode x, ss)
```

```lean
def serialize {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey) (l : Label)
    (v : Val) (k : Val) (n : Nat) : Dist Msg :=
  Dist.bind (signForLabel cs P l (codec.encode (v, k, n))) fun sigs =>
    encForLabel cs P l (codec.bundle (codec.encode (v, k, n)) sigs)
```

```lean
def deserialize {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey) (l : Label)
    (c : Msg) (k : Val) (n : Nat) : Option (Val × Label) :=
  match codec.unbundle (decForLabel cs P l c) with
  | none => none
  | some (m, sigs) =>
      match codec.decode m with
      | none => none
      | some (v, k', n') =>
          if k' = k then
            if n ≤ n' then
              if verifyForLabel cs P l m sigs = true then some (v, l)
              else none
            else none
          else none
```

Plain English: `cs.enc`/`cs.dec`/`cs.sign`/`cs.verify` are the scheme
operations (distributions over ciphertexts/signatures, key generation
`cs.keygen`); `cs.len` is a length function. A `Codec` bundles/unbundles
serialized messages (`codec.encode`, `codec.bundle`, `codec.unbundle`,
`codec.decode`); `serialize` encrypts per confidentiality category and
signs per integrity category, with a version number against replay;
`deserialize` is the inverse check on fetch.

### 3.3 Labels, formulas, keystores (deterministic core)

```lean
abbrev Principal := String
```

```lean
abbrev Clause := List Principal
```

```lean
abbrev CNF := List Clause
```

```lean
def evalClause (v : Principal → Bool) (cl : Clause) : Bool := cl.any v
```

```lean
def evalCNF (v : Principal → Bool) (F : CNF) : Bool := F.all (evalClause v)
```

```lean
def imp (F G : CNF) : Prop := ∀ v, evalCNF v F = true → evalCNF v G = true
```

```lean
def cand (F G : CNF) : CNF := F ++ G
```

```lean
def cor (F G : CNF) : CNF := F.bind fun cl => G.map fun dl => cl ++ dl
```

```lean
structure Label where
  C : CNF
  I : CNF
  A : CNF
  deriving DecidableEq, Repr
```

```lean
def confLe (C C' : CNF) : Prop := imp C' C
```

```lean
def intLe (I I' : CNF) : Prop := imp I I'
```

```lean
def availLe (A A' : CNF) : Prop := imp A A'
```

```lean
def labelLe (l l' : Label) : Prop :=
  confLe l.C l'.C ∧ intLe l.I l'.I ∧ availLe l.A l'.A
```

```lean
def labelJoin (l l' : Label) : Label :=
  ⟨cand l.C l'.C, cor l.I l'.I, cor l.A l'.A⟩
```

```lean
def labelMeet (l l' : Label) : Label :=
  ⟨cor l.C l'.C, cand l.I l'.I, cand l.A l'.A⟩
```

```lean
abbrev Keystore (PubKey PrivKey : Type) :=
  List (Principal × (PubKey × Option PrivKey))
```

```lean
def domPrins {PubKey PrivKey : Type} (P : Keystore PubKey PrivKey) :
    List Principal := P.map Prod.fst
```

```lean
def privPrins {PubKey PrivKey : Type} (P : Keystore PubKey PrivKey) :
    List Principal :=
  (P.filter (fun e => e.2.2.isSome)).map Prod.fst
```

Plain English: principals are strings; a clause is a disjunction of
principals, a CNF formula a conjunction of clauses; `imp F G` is semantic
implication (every assignment satisfying `F` satisfies `G`); `cand` is
conjunction (list append), `cor` disjunction (pairwise clause union).
Labels are DC-label triples ⟨C, I, A⟩ (confidentiality, integrity,
availability); `labelLe` is can-flow-to, `labelJoin`/`labelMeet` are
lub/glb. A `Keystore` is an association list from principals to optional
public/private key pairs; `P.lookup p` is list lookup. `Start(P)` /
`Clr(P)` (plain English): the starting label and clearance derived from
the keystore's min/max formulas over principals with/without private
keys; `authorityOf` in the concrete model is `authorityLabel`, the label
of what the keystore's holder is cleared to see. Known correction:
Lemma B.9 (starting label is a floor) holds only under the
logical-equivalence reading of the strict order, and
`Start(P) ⊑ Clr(P)` needs a private-key side condition (see §5).

### 3.4 The model interface and the games

```lean
structure ClioModel (Msg Cipher Signature PubKey PrivKey : Type)
    (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) where
  Label : Type
  Term : Type
  LabeledValue : Type
  Strategy : Type
  Trace : Type
  Keystore : Type
  genKeystore : List String → Nat → Dist Keystore
  combine : Keystore → Keystore → Keystore
  pub : Keystore → List PubKey
  authorityOf : Keystore → Label
  startLabel : Keystore → Label
  lowEquiv : Label → LabeledValue → LabeledValue → Prop
  applyTerm : Term → LabeledValue → Term
  step : Keystore → Label → Label → Term → Strategy → Nat → Dist (Dist Trace)
  freshHighValue : Keystore → String → Trace → Trace → Bool

/-! ### Part 5 — The CTA game (Definition 5.2) -/
```

```lean
abbrev CTAChoice {cs : Cryptosystem Msg Cipher Signature PubKey PrivKey} (M : ClioModel Msg Cipher Signature PubKey PrivKey cs) :=
  M.Term × M.LabeledValue × M.LabeledValue × M.Strategy × (M.Trace → Dist Bool)
```

```lean
def CTAChoice.valid {cs : Cryptosystem Msg Cipher Signature PubKey PrivKey} (M : ClioModel Msg Cipher Signature PubKey PrivKey cs) (ell : M.Label) (c : CTAChoice M) : Prop :=
  M.lowEquiv ell c.2.1 c.2.2.1
```

```lean
abbrev CTAAdversary {cs : Cryptosystem Msg Cipher Signature PubKey PrivKey} (M : ClioModel Msg Cipher Signature PubKey PrivKey cs) :=
  List PubKey → Dist (CTAChoice M)
```

```lean
abbrev LFAdversary {cs : Cryptosystem Msg Cipher Signature PubKey PrivKey} (M : ClioModel Msg Cipher Signature PubKey PrivKey cs) :=
  List PubKey → Dist (M.Term × M.Strategy × (M.Trace → Dist (M.Term × M.Strategy)))
```

```lean
def ctaExperiment {cs : Cryptosystem Msg Cipher Signature PubKey PrivKey} (M : ClioModel Msg Cipher Signature PubKey PrivKey cs) (P0 : M.Keystore)
    (A : CTAAdversary M) (ps : List String) (j n : Nat) (b : Bool) : Dist Bool := do
  let P' ← M.genKeystore ps n
  let P := M.combine P0 P'
  let (t, v0, v1, S, A2) ← A (M.pub P)
  let Rdist ← M.step P (M.startLabel P) (M.authorityOf P0)
    (M.applyTerm t (if b then v1 else v0)) S j
  let R ← Rdist
  A2 R
```

```lean
def ctaAdvantage {cs : Cryptosystem Msg Cipher Signature PubKey PrivKey} (M : ClioModel Msg Cipher Signature PubKey PrivKey cs) (P0 : M.Keystore)
    (A : CTAAdversary M) (ps : List String) (j : Nat) (n : Nat) : Frac :=
  Frac.absDiff
    (Dist.prob (ctaExperiment M P0 A ps j n false) (fun b => b))
    (Dist.prob (ctaExperiment M P0 A ps j n true) (fun b => b))
```

```lean
def leveragedForgeryExperiment {cs : Cryptosystem Msg Cipher Signature PubKey PrivKey} (M : ClioModel Msg Cipher Signature PubKey PrivKey cs)
    (P0 : M.Keystore) (A : LFAdversary M) (p : String) (j j' n : Nat) : Dist Bool := do
  let P' ← M.genKeystore [p] n
  let P := M.combine P0 P'
  let (t, S, A2) ← A (M.pub P)
  let Rdist ← M.step P (M.startLabel P) (M.authorityOf P0) t S j
  let R ← Rdist
  let (t', S') ← A2 R
  let R'dist ← M.step P (M.startLabel P0) (M.authorityOf P0) t' S' j'
  let R' ← R'dist
  pure (M.freshHighValue P p R R')
```

```lean
def EUF_CMA_secure (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) : Prop :=
  ∀ A : EUFAdversary Msg Signature PubKey,
    Negligible fun n => Dist.prob (eufExperiment cs A n) (fun b => b)

/-! ### Part 8 — The leveraged-forgery game (Theorem 5.4) -/
```

```lean
def eufAdvantage {Msg Signature PubKey PrivKey : Type} [DecidableEq Msg]
    (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey)
    (A : EUFAdversary Msg Signature PubKey) (n : Nat) : Frac :=
  Dist.prob (eufExperiment cs A n) (fun b => b)

/-! ##### §15.2 — The CTA trace distribution and the hybrid count -/
```

```lean
def lfWrapperSampled {Msg Signature PubKey PrivKey : Type} [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : LFAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (j j' n : Nat) (p : Principal) :
    EUFAdversary Msg Signature PubKey :=
  fun pk oracle => do
    let (inters, _R, inters', q) ← lfPrefix cs codec A P0 p j j' n pk oracle
    let Psim := P0 ++ [(p, (pk, none))]
    let trL ← inters'
    match extractForgeryGo cs codec Psim p pk q trL with
    | some (m, σ) => pure (m, σ, q)
    | none =>
        let trH ← inters
        match extractForgeryGo cs codec Psim p pk q trH with
        | some (m, σ) => pure (m, σ, q)
        | none => do
            let dummy := codec.encode (Val.unit, Val.unit, 0)
            let σ ← oracle dummy
            pure (dummy, σ, [dummy])

/-! ### §44.1 — The sampled link

    The probabilistic redo of §37.3: the sampled wrapper finds a
    forgery with the probability that a sampled trace contains
    one, and a winning no-replay trace always contains one. -/
```

```lean
def lfReplayExperimentGen {Msg Signature PubKey PrivKey : Type} [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : LFAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (p : Principal) (j j' n : Nat) : Dist Bool :=
  Dist.bind (cs.gen n) (fun (pk, sk) =>
    lfReplayExperiment cs codec A P0 p j j' n pk (cs.sign sk))
```

Plain English: a `ClioModel` packages the language (terms, labeled
values, store strategies, traces) and semantics (`step`: run a term for
`j` steps under a store strategy, producing a distribution over
distributions over observed traces — the inner distribution is the
store/adversary interaction). The CTA experiment: generate fresh keys for
`ps` at parameter `n`, combine with `P0`, let `A` see the public keys and
return a choice `(t, v0, v1, S, A2)` (program, two labeled values, store
strategy, distinguisher), run `t` applied to `v_b` for `j` steps under
strategy `S`, feed the observed trace to `A2`. Choice validity
(low-equivalence of `v0`, `v1` w.r.t. the authority label) is a side
condition on the theorem, not checked inside the experiment. The
leveraged-forgery experiment: generate a fresh key for `p`, adversary
runs a program for `j` steps (high run), then a second program for `j'`
steps starting from `Start(P0)` (low run); adversary wins iff the low
trace contains a fresh high-integrity value (label integrity implying
`p`) not present in the high trace (`freshHighValue` field of the model).

### 3.5 The concrete model and the ppt adversary model

```lean
inductive Val where
  | unit : Val
  | bool : Bool → Val
  | str : String → Val
  | pair : Val → Val → Val
  | labeled : Val → Label → Val
  deriving DecidableEq, Repr
```

```lean
inductive Term where
  | var : Nat → Term
  | lam : Term → Term
  | app : Term → Term → Term
  | fix : Term → Term
  | if_ : Term → Term → Term → Term
  | ret : Term → Term
  | done : Term → Term
  | bind : Term → Term → Term
  | label : Term → Term → Term
  | labelOf : Term → Term
  | unlabel : Term → Term
  | getLabel : Term
  | getClearance : Term
  | lowerClearance : Term → Term
  | toLabeled : Term → Term → Term
  | comp : Label → Label → Label → Term → Term
  | store : Term → Term → Term
  | fetch : Term → Term → Term
  | labLit : Label → Term
  | joinOp : Term → Term → Term
  | meetOp : Term → Term → Term
  | val : Val → Term
  deriving DecidableEq, Repr
```

```lean
inductive Ty where
  | unit : Ty
  | bool : Ty
  | str : Ty
  | pair : Ty → Ty → Ty
  | labeled : Ty → Ty
  | label : Ty
  | fn : Ty → Ty → Ty
  | lio : Ty → Ty
  deriving DecidableEq, Repr
```

```lean
inductive RealInt (Msg : Type) where
  | skip : RealInt Msg
  | putBits : Msg → Label → Val → RealInt Msg
  deriving DecidableEq, Repr
```

```lean
def lowEquivC (ell : Label) (x y : Val × Label) : Prop :=
  x.2 = y.2 ∧ valType x.1 = valType y.1 ∧
  (confLe x.2.C ell.C → x.1 = y.1)
```

```lean
def lioModel {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) :
    ClioModel Msg Msg Signature PubKey PrivKey cs where
  Label := Label
  Term := Term
  LabeledValue := Val × Label
  Strategy := Dist (List (RealInt Msg)) → Dist (List (RealInt Msg))
  Trace := List (RealInt Msg)
  Keystore := Keystore PubKey PrivKey
  genKeystore := genKeystoreOf cs
  combine := fun P1 P2 => P1 ++ P2
  pub := fun P => P.map fun (_, (pk, _)) => pk
  authorityOf := authorityLabel
  startLabel := startLabel
  lowEquiv := lowEquivC
  applyTerm := fun t (v, l) => Term.app t (.val (.labeled v l))
  step := fun P lcur0 ell t S j => stepP cs codec P ell lcur0 t S j
  freshHighValue := fun P p R R' => hasFreshHighValue cs codec P p R R'

/-! #### §12.8 — A toy instance that actually steps

The toy cryptosystem over `String` cannot serve as the message type for
the LIO model: the codec must encode `(Val × Val × Nat)` into `Msg`,
and parsing that back out of a `String` would need a real parser.
Instead the toy message type is a small inductive: a plain payload or
a bundled (payload, signatures) pair. Encryption and signing are the
identity, so `CryptoCorrect` holds trivially — the point here is the
semantics, not the cryptography.
-/
```

```lean
def lioModelPk539 {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) :
    ClioModel Msg Msg Signature PubKey PrivKey cs where
  Label := Label
  Term := Term
  LabeledValue := Val × Label
  Strategy := Dist (List (RealInt Msg)) → Dist (List (RealInt Msg))
  Trace := List (RealInt Msg)
  Keystore := Keystore PubKey PrivKey
  genKeystore := genKeystoreOf cs
  combine := fun P1 P2 => P1 ++ P2
  pub := fun P => P.map fun (_, (pk, _)) => pk
  authorityOf := authorityLabel
  startLabel := startLabel
  lowEquiv := lowEquivC
  applyTerm := fun t (v, l) => Term.app t (.val (.labeled v l))
  step := fun P lcur0 ell t S j => stepP cs codec P ell lcur0 t S j
  freshHighValue := fun P p R R' => hasFreshHighValuePk539 cs codec P p R R'
```

Plain English: `lioModel cs codec` is the concrete LIO term language with
real store semantics: labeled values are `Val × Label`; the store
strategy is a function from distributions over interaction lists
(`RealInt Msg`: store puts/gets with serialized messages) to
distributions over interaction lists; `step` executes the term with
current label/clearance, `store` serializes via §3.2 into the untrusted
store, `fetch` deserializes and checks version numbers (replay/missing
cases modelled). `lioModelPk539` is its pk-only corrected variant used
on the LF side. The full step function is several hundred lines and is
the one piece given here only in plain English; if your route needs its
exact form, say so and it can be supplied — or rebuild it from the
paper's Fig. 6–7 semantics and flag any difference.

Adversary model — budget-based ppt. There is no machine model. A cost
model assigns each adversary/strategy/distinguisher a budget function of
`n`; ppt means the budget is polynomially bounded and supports are
covered:

```lean
def PPTDegree (d : Nat) (B : Nat → Budget) : Prop :=
  ∃ N : Nat, ∀ n : Nat, N ≤ n → B n ≤ polyBudget d n
```

```lean
structure CostModelM where
  budget : {In Out : Type} → (In → Dist Out) → Nat → Budget
  accounts : {In Out : Type} → (In → Dist Out) → Prop
  accounts_pure : ∀ {In Out : Type} (x : Out),
    accounts (fun _ : In => Dist.pure x)
  accounts_bind : ∀ {In Mid Out : Type} (f : In → Dist Mid) (g : Mid → Dist Out),
    accounts f → accounts g → accounts (fun a => Dist.bind (f a) g)
  budget_pure : ∀ {In Out : Type} (x : Out) (n : Nat),
    budget (fun _ : In => Dist.pure x) n ≤ ⟨0, 0, 1, 0, 0⟩
  budget_bind : ∀ {In Mid Out : Type} (f : In → Dist Mid) (g : Mid → Dist Out)
      (n : Nat), accounts f → accounts g →
    budget (fun a => Dist.bind (f a) g) n ≤
      budget f n + (budget g n +
        ⟨0, 0, (budget f n).outSupport * (budget g n).outSupport, 0,
          (budget f n).outSupport * (budget g n).outSupport⟩)
  budget_support : ∀ {In Out : Type} (f : In → Dist Out) (a : In) (n : Nat),
    accounts f → (f a).length ≤ (budget f n).outSupport
  budget_crypto : ∀ {X : Type} (c : Unit → Dist X) (n : Nat),
    accounts c → (∀ x : X, c () ≠ Dist.pure x) →
    (c ()).length ≤ (budget c n).cryptoCalls
```

```lean
def SupportsCoveredM (cm : CostModelM) {In Out : Type} (f : In → Dist Out) : Prop :=
  ∀ (a : In) (n : Nat), (f a).length ≤ (cm.budget f n).outSupport
```

```lean
def PptCTAAdversaryM {Msg Signature PubKey PrivKey : Type} [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec)) : Prop :=
  ∃ (cm : CostModelM) (d : Nat),
    PPTDegree d (fun n => cm.budget A n) ∧
    (∀ (pubs : List PubKey) (c : CTAChoice (lioModel cs codec)),
      c ∈ (A pubs).map Prod.fst →
        PPTDegree d (fun n => cm.budget c.2.2.2.1 n) ∧
        PPTDegree d (fun n => cm.budget c.2.2.2.2 n) ∧
        SupportsCoveredM cm c.2.2.2.1 ∧ SupportsCoveredM cm c.2.2.2.2) ∧
    SupportsCoveredM cm A

/-! ### §100.2 The corrected bundle and the corrected final theorem -/
```

```lean
def CPA_secure_pptM {Msg Cipher Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) : Prop :=
  ∀ (cm : CostModelM) (d c : Nat), ∃ N : Nat,
    ∀ (F : Nat → CPAAdversary Msg Cipher PubKey), PptCPAFamilyM cm d F →
      (∀ (n : Nat) (pk : PubKey) (m0 m1 : Msg) (A2 : Cipher → Dist Bool),
        (m0, m1, A2) ∈ (F n pk).map Prod.fst → cs.len m0 = cs.len m1) →
      ∀ n : Nat, N ≤ n → cpaAdvantage cs (F n) n < Frac.invSuccPow n c
```

```lean
def IKCPA_secureM {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey) : Prop :=
  ∀ (cm : CostModelM) (d c : Nat), ∃ N : Nat,
    ∀ (A : IkcpaAdversary PubKey Msg Msg),
      PptIkcpaAdversaryDegreeM cm d A → ∀ n : Nat, N ≤ n →
        ikcpaAdvantage2 (ikcpaGen cs) cs.enc A n < Frac.invSuccPow n c
```

Warning, learned the hard way: an existential cost model makes ppt-ness
vacuous in the trivial-model direction; the content is in the
fixed-faithful-model conjuncts of the bundles. A faithful cost model is
exhibited in the file. Standard assumptions are stated in the same
style: uniform negligible advantage over ppt adversaries.

### 3.6 Definitions the 14 hypotheses rest on

Verbatim, so that every name in §4 parses:

```lean
def ChoiceSupport849 {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n : Nat)
    (skel : List (Label × Val)) : Prop :=
  ∀ (P' : Keystore PubKey PrivKey),
    P' ∈ ((lioModel cs codec).genKeystore ps n).map Prod.fst →
    ∀ (t : Term) (v0 v1 : Val × Label)
      (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg)))
      (A2 : List (RealInt Msg) → Dist Bool),
      (t, v0, v1, S, A2) ∈
        (A ((lioModel cs codec).pub (P0 ++ P'))).map Prod.fst →
      ∀ D0 : Dist (List (RealInt Msg)),
        D0 ∈ ((lioModel cs codec).step (P0 ++ P')
          ((lioModel cs codec).startLabel (P0 ++ P'))
          ((lioModel cs codec).authorityOf P0)
          ((lioModel cs codec).applyTerm t v0) S j).map Prod.fst →
        ∀ R0 ∈ D0.map Prod.fst,
          traceSkel ((lioModel cs codec).authorityOf P0) R0 = skel
```

```lean
def ReadChoiceSupport849 {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n : Nat)
    (skel : List (Label × Val)) : Prop :=
  ∀ (P' : Keystore PubKey PrivKey),
    P' ∈ ((lioModel cs codec).genKeystore ps n).map Prod.fst →
    ∀ (t : Term) (v0 v1 : Val × Label)
      (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg)))
      (A2 : List (RealInt Msg) → Dist Bool),
      (t, v0, v1, S, A2) ∈
        (A ((lioModel cs codec).pub (P0 ++ P'))).map Prod.fst →
      ∀ D0 : Dist (List (RealInt Msg)),
        D0 ∈ ((lioModel cs codec).step (P0 ++ P')
          ((lioModel cs codec).startLabel (P0 ++ P'))
          ((lioModel cs codec).authorityOf P0)
          ((lioModel cs codec).applyTerm t v0) S j).map Prod.fst →
        ∀ R0 ∈ D0.map Prod.fst,
          readTraceSkel R0 = skel
```

```lean
def SupportsAt595 {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (P : Keystore PubKey PrivKey) : Prop :=
  ∀ (pk : PubKey) (sk : PrivKey),
    (∃ q, P.lookup q = some (pk, some sk)) →
    (∀ m, EncReach595 cs codec P m →
      (cs.enc pk m).map Prod.fst ≠ []) ∧
    (∀ (v k : Val) (n : Nat), 1 ≤ n →
      (cs.sign sk (codec.encode (v, k, n))).map Prod.fst ≠ [])
```

```lean
def VersionEqSame881 {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey)
    (ell : Label) (R0 R1 : List (RealInt Msg)) (i : Nat) : Prop :=
  ∀ (p layer : Nat) (l0 l1 : Label) (k0 k1 : Val) (c0 c1 : Msg),
    nthHybridPosition cs P ell R0 i = some (p, layer, l0, k0, c0) →
    nthHybridPosition cs P ell R1 i = some (p, layer, l1, k1, c1) →
    l0 = l1 → k0 = k1 →
    ∃ (n : Nat) (v0 v1 : Val),
      c0 ∈ (serialize cs codec P l0 v0 k0 n).map Prod.fst ∧
      c1 ∈ (serialize cs codec P l1 v1 k1 n).map Prod.fst
```

```lean
def ReadVersionEqSame882 {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey)
    (R0 R1 : List (RealInt Msg)) (i : Nat) : Prop :=
  ∀ (p layer : Nat) (l0 l1 : Label) (k0 k1 : Val) (c0 c1 : Msg),
    nthReadPosition cs P R0 i = some (p, layer, l0, k0, c0) →
    nthReadPosition cs P R1 i = some (p, layer, l1, k1, c1) →
    l0 = l1 → k0 = k1 →
    ∃ (n : Nat) (v0 v1 : Val),
      c0 ∈ (serialize cs codec P l0 v0 k0 n).map Prod.fst ∧
      c1 ∈ (serialize cs codec P l1 v1 k1 n).map Prod.fst
```

```lean
def SerializeTypeInjTyped895
    {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (P : Keystore PubKey PrivKey)
    (Sig : Val → Ty) : Prop :=
  ∀ (l : Label) (v w : Val) (k : Val)
    (n n' : Nat) (c : Msg),
    valTy w = Sig k →
    c ∈ (serialize cs codec P l w k n).map
      Prod.fst →
    c ∈ (serialize cs codec P l v k n').map
      Prod.fst →
    valTy v = valTy w
```

```lean
def RealPutsTyped {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey)
    (Sig : Val → Ty) (R : List (RealInt Msg)) : Prop :=
  ∀ c l k, .putBits c l k ∈ R →
    ∃ w n', c ∈ (serialize cs codec P l w k n').map Prod.fst ∧
      valTy w = Sig k
```

```lean
def SerializeLabelInj {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey) : Prop :=
  ∀ (l ld : Label) (v w : Val) (k : Val) (n n' : Nat) (c : Msg),
    c ∈ (serialize cs codec P l w k n).map Prod.fst →
    c ∈ (serialize cs codec P ld v k n').map Prod.fst → v = w
```

```lean
def ReadPutIndexConst {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n i p : Nat) : Prop :=
  ∀ (P' : Keystore PubKey PrivKey),
    P' ∈ ((lioModel cs codec).genKeystore ps n).map Prod.fst →
    ∀ (t : Term) (v0 v1 : Val × Label)
      (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg)))
      (A2 : List (RealInt Msg) → Dist Bool),
    (t, v0, v1, S, A2) ∈
      (A ((lioModel cs codec).pub (P0 ++ P'))).map Prod.fst →
    ∀ (D0 : Dist (List (RealInt Msg))),
    D0 ∈ ((lioModel cs codec).step (P0 ++ P')
      ((lioModel cs codec).startLabel (P0 ++ P'))
      ((lioModel cs codec).authorityOf P0)
      ((lioModel cs codec).applyTerm t v0) S j).map Prod.fst →
    ∀ (R0 : List (RealInt Msg)), R0 ∈ D0.map Prod.fst →
    readPutIndexOf cs (P0 ++ P') R0 i = some p
```

```lean
def ReadRunsAligned {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n : Nat) : Prop :=
  ∀ (P' : Keystore PubKey PrivKey),
    P' ∈ ((lioModel cs codec).genKeystore ps n).map Prod.fst →
    ∀ (t : Term) (v0 v1 : Val × Label)
      (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg)))
      (A2 : List (RealInt Msg) → Dist Bool),
    (t, v0, v1, S, A2) ∈ (A ((lioModel cs codec).pub (P0 ++ P'))).map Prod.fst →
    ∀ (D0 D1 : Dist (List (RealInt Msg))),
    D0 ∈ ((lioModel cs codec).step (P0 ++ P')
      ((lioModel cs codec).startLabel (P0 ++ P'))
      ((lioModel cs codec).authorityOf P0)
      ((lioModel cs codec).applyTerm t v0) S j).map Prod.fst →
    D1 ∈ ((lioModel cs codec).step (P0 ++ P')
      ((lioModel cs codec).startLabel (P0 ++ P'))
      ((lioModel cs codec).authorityOf P0)
      ((lioModel cs codec).applyTerm t v1) S j).map Prod.fst →
    ReadTracesAligned D0 D1
```

```lean
def ReadGapConstInRange {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n : Nat) : Prop :=
  ∀ i, 1 ≤ i → i + 1 < readCount cs codec A P0 ps j n →
    ∃ p, ReadPutIndexConst cs codec A P0 ps j n i p ∧
      (ReadPutIndexConst cs codec A P0 ps j n (i + 1) p ∨
       ReadPutIndexConst cs codec A P0 ps j n (i + 1) (p + 1))
```

```lean
def RatioAt926
    {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j N : Nat) : Prop :=
  ∀ (n : Nat), N ≤ n → ∀ (b : Bool),
    ReadPutIndexConst cs codec A P0 ps
      j n 0 0 →
    ReadRunsAligned cs codec A P0 ps
      j n →
    Dist.prob (readSpliceGuessDistB cs
        codec A P0 ps j n 0 b)
        (fun b => b) ≈
      Dist.prob
        (readBoundaryGuessDist cs codec
          A P0 ps j n
          (0 + if b then 1 else 0))
        (fun b => b)
```

```lean
def ClauseFixedOrRead921 {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j : Nat) : Prop :=
  TraceOrRead899 cs codec A P0 ps j →
    ClauseFixed909 cs codec A P0 ps j
```

```lean
def NoZeroClausePut489 {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j : Nat) : Prop :=
  ∀ (n : Nat) (b : Bool) (Rd : Dist (List (RealInt Msg))),
    Rd ∈ (ctaTraceDist (lioModel cs codec) P0 A ps j n b).map Prod.fst →
    ∀ R ∈ Rd.map Prod.fst, ∀ (l : Label) (k : Val) (c : Msg),
      (l, k, c) ∈ readPuts R → 1 ≤ l.C.length
```

```lean
def TraceOrRead899 {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j : Nat) : Prop :=
  ∃ d N : Nat, ∀ (n : Nat), N ≤ n →
    ∀ (b : Bool) (Rd : Dist (List (RealInt Msg))),
    Rd ∈ (ctaTraceDist (lioModel cs codec) P0 A ps
      j n b).map Prod.fst →
    ∀ R ∈ Rd.map Prod.fst,
      R.length ≤ (n + 1) ^ d ∨
        readPositions R ≤ (n + 1) ^ d
```

```lean
inductive EncMsg902 {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey) :
    Msg → Prop where
  | bundle (x : Val × Val × Nat) (cls : List Clause)
      (sigs : List Signature)
      (hsigs : sigs ∈ (signLayers cs (catKeys P cls)
        (codec.encode x)).map Prod.fst) :
      EncMsg902 cs codec P (codec.bundle (codec.encode x) sigs)
  | step {pk : PubKey} {sk : PrivKey} {m c : Msg}
      (hkey : ∃ cl, catKey P cl = some (pk, sk))
      (hm : EncMsg902 cs codec P m)
      (hc : c ∈ (cs.enc pk m).map Prod.fst) :
      EncMsg902 cs codec P c
```

```lean
def StrategyWeight294 {Msg : Type}
    (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg))) :
    Prop :=
  ∀ d : Dist (List (RealInt Msg)),
    Dist.totalWeight d ≈ Frac.one →
    Dist.totalWeight (S d) ≈ Frac.one
```

```lean
def StrategySerializeOnly270 {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg))) :
    Prop :=
  ∀ (d : Dist (List (RealInt Msg))) (R : List (RealInt Msg)),
    R ∈ (S d).map Prod.fst →
    ∀ (c : Msg) (l : Label) (k : Val),
      RealInt.putBits c l k ∈ R →
      (∃ R0 : List (RealInt Msg), R0 ∈ d.map Prod.fst ∧
        RealInt.putBits c l k ∈ R0) ∨
      ∀ P : Keystore PubKey PrivKey, ∃ (v : Val) (n : Nat),
        c ∈ (serialize cs codec P l v k n).map Prod.fst
```

```lean
def SerializeWeightAtKeystore826
    {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey) :
    Prop :=
  ∀ (l : Label) (v k : Val) (n : Nat),
    Dist.totalWeight (serialize cs codec P l v k n) ≈ Frac.one
```

```lean
def StrategyReachStorePBoundary919
    {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (ell : Label) (lcur0 : Label)
    (Q : Keystore PubKey PrivKey) (t : Term)
    (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg)))
    (J : Nat) (p : Principal) : Prop :=
  ∀ (j' : Nat), j' ≤ J →
    ∀ (rc : RealCfg Msg PubKey PrivKey),
      rc ∈ (stepPGo cs codec ell S 1024 j' (Dist.pure
        { cfg := ⟨lcur0, clearanceLabel Q, t⟩,
          inters := Dist.pure [], versions := fun _ => 0,
          keystore := Q })).map Prod.fst →
      (∃ (E : ECtx) (k v : Val) (l1 : Label),
          findRedex rc.cfg.term =
            some (E, .store (.val k) (.val (.labeled v l1))) ∧
          (labelLeDec rc.cfg.lcur ell &&
            labelLeDec rc.cfg.lcur l1) = true ∧
          ∃ cl ∈ l1.C, p ∈ cl) →
      (S rc.inters).map Prod.fst ≠ []
```

## 4. The 14 counted outstanding hypotheses (full verbatim statements)

Each has been repeatedly restricted to exactly what its headline consumer
uses; the number in the name is the work-order section that introduced
that form. Hypotheses 1–12 feed the CTA side (`AdvNeg600`/`TW600`);
13–14 feed the LF side (`LFBound602`).

### Hypothesis 1: `UniformityEvSepGuard915`

```lean
def UniformityEvSepGuard915
    {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j : Nat) : Prop :=
  ∃ (N : Nat) (skelW skelR : Nat → List (Label × Val)),
    ∀ n : Nat, N ≤ n →
      (2 < hybridCount cs codec A P0 ps j n →
        ChoiceSupport849 cs codec A P0 ps j n (skelW n)) ∧
      (2 < readCount cs codec A P0 ps j n →
        ReadChoiceSupport849 cs codec A P0 ps j n (skelR n))
```
(CTAGame.lean lines 792751–792763.)

Plain English: eventual choice-support skeleton constancy, separate write/read skeletons, count-guarded. Open: uniform strategy support is a genuine stipulation; no supply route known.
### Hypothesis 2: `CodecLength928`

```lean
def CodecLength928
    {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) : Prop :=
  (∀ (n : Nat) (P' : Keystore PubKey PrivKey),
    P' ∈ (genKeystoreOf cs ps n).map
      Prod.fst →
    ∀ (l : Label) (pk : PubKey)
      (sk : PrivKey),
      (pk, sk) ∈ catKeys (P0 ++ P') l.C →
      ∀ (m0 m1 : Msg),
        cs.len m0 = cs.len m1 →
        ∀ c0 ∈ (cs.enc pk m0).map Prod.fst,
        ∀ c1 ∈ (cs.enc pk m1).map Prod.fst,
          cs.len c0 = cs.len c1) ∧
  (∀ (n : Nat) (P' : Keystore PubKey PrivKey),
    P' ∈ (genKeystoreOf cs ps n).map
      Prod.fst →
    ∀ (l : Label) (v0 v1 k : Val) (n' : Nat),
      valType v0 = valType v1 →
      ∀ ss0 ∈ (signLayers cs
          (catKeys (P0 ++ P') l.I)
          (codec.encode (v0, k, n'))).map
        Prod.fst,
      ∀ ss1 ∈ (signLayers cs
          (catKeys (P0 ++ P') l.I)
          (codec.encode (v1, k, n'))).map
        Prod.fst,
        cs.len (codec.bundle
            (codec.encode (v0, k, n')) ss0) =
          cs.len (codec.bundle
            (codec.encode (v1, k, n')) ss1))
```
(CTAGame.lean lines 794076–794110.)

Plain English: serialized-message length control at arising instances (encryption/signing length charges). Open: codec length is primitive scheme supply.
### Hypothesis 3: `VersionEqSameEvArisingTypedAt929`

```lean
def VersionEqSameEvArisingTypedAt929
    {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j : Nat)
    (Sig : Val → Ty) : Prop :=
  ∃ N : Nat, ∀ (n : Nat), N ≤ n →
    ∀ (i : Nat) (P' : Keystore PubKey PrivKey),
      P' ∈ (genKeystoreOf cs ps n).map Prod.fst →
      ∀ (t : Term) (v0 v1 : Val × Label)
        (S : Dist (List (RealInt Msg)) →
          Dist (List (RealInt Msg)))
        (A2c : List (RealInt Msg) → Dist Bool),
        (t, v0, v1, S, A2c) ∈
          (A ((lioModel cs codec).pub
            (P0 ++ P'))).map Prod.fst →
        ∀ (D0 D1 : Dist (List (RealInt Msg))),
          D0 ∈ ((lioModel cs codec).step
            (P0 ++ P')
            ((lioModel cs codec).startLabel
              (P0 ++ P'))
            ((lioModel cs codec).authorityOf P0)
            ((lioModel cs codec).applyTerm t v0)
            S j).map Prod.fst →
          D1 ∈ ((lioModel cs codec).step
            (P0 ++ P')
            ((lioModel cs codec).startLabel
              (P0 ++ P'))
            ((lioModel cs codec).authorityOf P0)
            ((lioModel cs codec).applyTerm t v1)
            S j).map Prod.fst →
          ∀ (R0 R1 : List (RealInt Msg)),
            R0 ∈ D0.map Prod.fst →
            R1 ∈ D1.map Prod.fst →
            RealPutsTyped cs codec (P0 ++ P')
              Sig R0 →
            RealPutsTyped cs codec (P0 ++ P')
              Sig R1 →
            VersionEqSame881 cs codec (P0 ++ P')
              ((lioModel cs codec).authorityOf P0)
              R0 R1 i
```
(CTAGame.lean lines 794654–794698.)

Plain English: version equality at same-label/same-key hybrid positions (the `AlignedPut` remainder), eventual, arising, typed, at the consumer's signature. Open: alignment of the two hybrid runs' puts is not proved in general.
### Hypothesis 4: `SerializeTypeInjTypedEvAdv925`

```lean
def SerializeTypeInjTypedEvAdv925
    {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String)
    (Sig : Val → Ty) : Prop :=
  ∃ N : Nat, ∀ n : Nat, N ≤ n →
    ∀ P' : Keystore PubKey PrivKey,
      P' ∈ (genKeystoreOf cs ps n).map
        Prod.fst →
      (∃ (t : Term) (v0 v1 : Val × Label)
        (S : Dist (List (RealInt Msg)) →
          Dist (List (RealInt Msg)))
        (A2c : List (RealInt Msg) →
          Dist Bool),
        (t, v0, v1, S, A2c) ∈
          (A ((lioModel cs codec).pub
            (P0 ++ P'))).map Prod.fst) →
      SerializeTypeInjTyped895 cs codec
        (P0 ++ P') Sig
```
(CTAGame.lean lines 793564–793586.)

Plain English: serialize type-injectivity at typed witnesses, eventual, adversary-reached sampled keystores (also feeds `AlignedPut`). Open: injectivity is codec supply, false for some codecs.
### Hypothesis 5: `ReadVersionEqSameEvArisingInj922`

```lean
def ReadVersionEqSameEvArisingInj922
    {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j : Nat) : Prop :=
  ∃ N : Nat, ∀ (n : Nat), N ≤ n →
    ∀ (i : Nat) (P' : Keystore PubKey PrivKey),
      P' ∈ (genKeystoreOf cs ps n).map Prod.fst →
      ∀ (t : Term) (v0 v1 : Val × Label)
        (S : Dist (List (RealInt Msg)) →
          Dist (List (RealInt Msg)))
        (A2c : List (RealInt Msg) → Dist Bool),
      (t, v0, v1, S, A2c) ∈
        (A ((lioModel cs codec).pub (P0 ++ P'))).map
          Prod.fst →
      StrategySerializeOnly270 cs codec S →
      ∀ (D0 D1 : Dist (List (RealInt Msg))),
      D0 ∈ ((lioModel cs codec).step (P0 ++ P')
        ((lioModel cs codec).startLabel (P0 ++ P'))
        ((lioModel cs codec).authorityOf P0)
        ((lioModel cs codec).applyTerm t v0) S j).map
          Prod.fst →
      D1 ∈ ((lioModel cs codec).step (P0 ++ P')
        ((lioModel cs codec).startLabel (P0 ++ P'))
        ((lioModel cs codec).authorityOf P0)
        ((lioModel cs codec).applyTerm t v1) S j).map
          Prod.fst →
      ∀ (R0 R1 : List (RealInt Msg)),
      R0 ∈ D0.map Prod.fst →
      R1 ∈ D1.map Prod.fst →
      SerializeLabelInj cs codec (P0 ++ P') →
      ReadVersionEqSame882 cs codec (P0 ++ P')
        R0 R1 i
```
(CTAGame.lean lines 793066–793102.)

Plain English: read-side version equality (the read-wrapper remainder), eventual/arising/injectivity-guarded. Open: same alignment problem on the read side.
### Hypothesis 6: `ReadRunsAlignedEvConstGap927`

```lean
def ReadRunsAlignedEvConstGap927
    {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j : Nat) : Prop :=
  ∃ N : Nat, ∀ n : Nat, N ≤ n →
    ReadGapConstInRange cs codec A P0 ps j n →
    ((∃ i p : Nat, 1 ≤ i ∧
        i + 1 < readCount cs codec A P0 ps j n ∧
        ReadPutIndexConst cs codec A P0 ps j n i p) ∨
      (2 ≤ readCount cs codec A P0 ps j n ∧
        (ReadPutIndexConst cs codec A P0 ps j n 1 0 ∨
          ReadPutIndexConst cs codec A P0 ps j n 1 1))) →
    ReadRunsAligned cs codec A P0 ps j n

#print axioms ReadRunsAlignedEvConstGap927
```
(CTAGame.lean lines 793769–793786.)

Plain English: read runs stay aligned eventually, guarded by gap-constancy antecedents. Open: read-gap alignment supply.
### Hypothesis 7: `ReadGapLastOnly917`

```lean
def ReadGapLastOnly917 {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j : Nat) : Prop :=
  ∃ N : Nat, ∀ n : Nat, N ≤ n →
    2 ≤ readCount cs codec A P0 ps j n →
    readGap cs codec A P0 ps j n
        (readCount cs codec A P0 ps j n - 1) ≤
      cpaAdvantage cs (readWrapperB cs codec A P0 ps j n
        (readCount cs codec A P0 ps j n - 1)) n
```
(CTAGame.lean lines 790044–790056.)

Plain English: last-read-gap bound at parameters with ≥2 readable positions. Open: gap bound supply.
### Hypothesis 8: `RatioEvAt926`

```lean
def RatioEvAt926
    {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j : Nat) : Prop :=
  ∃ N : Nat, RatioAt926 cs codec A P0
    ps j N
```
(CTAGame.lean lines 795453–795462.)

Plain English: read re-keying zero-ratio bound, eventual, exact consumed form. Open: re-keying error supply.
### Hypothesis 9: `ClauseFixedOrReadDisc930`

```lean
def ClauseFixedOrReadDisc930
    {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j : Nat) : Prop :=
  NoZeroClausePut489 cs codec A P0 ps j →
    ClauseFixedOrRead921 cs codec A P0 ps j
```
(CTAGame.lean lines 795095–795105.)

Plain English: clause-length bound (fixed exponent or few readable positions), guarded by no-zero-clause-put discipline. Open: clause bound is scheme/label supply.
### Hypothesis 10: `TraceOrReadDisc933`

```lean
def TraceOrReadDisc933
    {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j : Nat) : Prop :=
  NoZeroClausePut489 cs codec A P0 ps j →
    TraceOrRead899 cs codec A P0 ps j
```
(CTAGame.lean lines 796537–796547.)

Plain English: traces are polynomially short or have few readable positions, at disciplined adversaries, eventually. Open: trace-length supply; the polynomial trace bound is the exact remaining trace stipulation.
### Hypothesis 11: `AdvStrategyWeightSerValidCount923`

```lean
def AdvStrategyWeightSerValidCount923
    {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j : Nat) : Prop :=
  ∃ N : Nat, ∀ (n : Nat), N ≤ n →
    1 ≤ hybridCount cs codec A P0 ps j n →
    ∀ (P' : Keystore PubKey PrivKey),
      P' ∈ ((lioModel cs codec).genKeystore ps n).map Prod.fst →
      SerializeWeightAtKeystore826 cs codec
        ((lioModel cs codec).combine P0 P') →
      ∀ (t : (lioModel cs codec).Term)
        (v0 v1 : (lioModel cs codec).LabeledValue)
        (S : (lioModel cs codec).Strategy)
        (A2 : List (RealInt Msg) → Dist Bool),
        (t, v0, v1, S, A2) ∈
          (A ((lioModel cs codec).pub
            ((lioModel cs codec).combine P0 P'))).map Prod.fst →
        CTAChoice.valid (lioModel cs codec)
          ((lioModel cs codec).authorityOf P0)
          (t, v0, v1, S, A2) →
        StrategyWeight294 S
```
(CTAGame.lean lines 792150–792173.)

Plain English: telescope strategy weight: eventual, serialize-good generated keystores, valid choices, positive hybrid count. Open: primitive scheme weight supply.
### Hypothesis 12: `CryptoWeightMsgEvAdvCountValid935`

```lean
def CryptoWeightMsgEvAdvCountValid935
    {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j : Nat) : Prop :=
  ∃ N : Nat, ∀ (n : Nat), N ≤ n →
    1 ≤ hybridCount cs codec A P0 ps j n →
    ∀ (P' : Keystore PubKey PrivKey),
      P' ∈ ((lioModel cs codec).genKeystore ps n).map Prod.fst →
      ∀ (t : (lioModel cs codec).Term)
        (v0 v1 : (lioModel cs codec).LabeledValue)
        (S : (lioModel cs codec).Strategy)
        (A2 : List (RealInt Msg) → Dist Bool),
        (t, v0, v1, S, A2) ∈
          (A ((lioModel cs codec).pub
            ((lioModel cs codec).combine P0 P'))).map Prod.fst →
        CTAChoice.valid (lioModel cs codec)
          ((lioModel cs codec).authorityOf P0)
          (t, v0, v1, S, A2) →
        (∀ (pk : PubKey) (sk : PrivKey) (m : Msg),
          (∃ cl, catKey (P0 ++ P') cl = some (pk, sk)) →
          EncMsg902 cs codec (P0 ++ P') m →
          Dist.totalWeight (cs.enc pk m) ≈ Frac.one) ∧
        (∀ (pk : PubKey) (sk : PrivKey) (x : Val × Val × Nat),
          (∃ cl, catKey (P0 ++ P') cl = some (pk, sk)) →
          Dist.totalWeight (cs.sign sk (codec.encode x))
            ≈ Frac.one)
```
(CTAGame.lean lines 797237–797265.)

Plain English: telescope enc/sign weight: eventual, sign-reachable bundles, adversary-reached generated keystores, positive count, valid choices. Open: primitive scheme weight supply. NOTE: this §935 form is from the current local file, past the pushed §922 snapshot; the pushed tree has its predecessor `CryptoWeightMsgEvAdvCount924`. This packet uses the current local form.
### Hypothesis 13: `StrategyReachStorePBoundarySupp931`

```lean
def StrategyReachStorePBoundarySupp931
    {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (ell : Label) (lcur0 : Label)
    (Q : Keystore PubKey PrivKey) (t : Term)
    (S : Dist (List (RealInt Msg)) →
      Dist (List (RealInt Msg)))
    (J : Nat) (p : Principal) : Prop :=
  SupportsAt595 cs codec Q →
    StrategyReachStorePBoundary919 cs codec
      ell lcur0 Q t S J p
```
(CTAGame.lean lines 796863–796875.)

Plain English: LF strategy discipline: boundary nonemptiness at store redexes whose label can mention `p`, at supported keystores inside coverage. Open: strategy supply; not outright true.
### Hypothesis 14: freshness `P0.lookup p = none`

This one is not a named definition; it is the antecedent in `LFBound602`
(§2.2 above): principal `p` has no entry in the initial keystore `P0`
(`Keystore` is an association list; `lookup` is list lookup by principal
name). Plain English: `p` is fresh. Open: it cannot be removed — the LF
headline is false at non-fresh `p` (witness proved in the file).
Supplying the bound at fresh parameters is the remaining work.

## 5. Known dead ends — do not retry as stated

Each of these was proved false, vacuous, or superseded; retrying the
literal form wastes the attempt:

- Lemma B.9 floor invariant under the *syntactic* strict order (false;
  explicit counterexample known). Use the logical-equivalence reading.
- `Start(P) ⊑ Clr(P)` without a private-key side condition (false).
- Unrestricted `CTA_secure` from the original uniform bundle as first
  stated; naive run alignment (false: a high labeled key can differ
  across low-equivalent runs); one-step both-high low-equivalence
  preservation (false even well-typed; two-step reset+label form is the
  true one).
- Exact-zero `probB6`; ∀-form `hGot`; the §200 trichotomy; `appL`
  standalone / Corrected2-strength forms; `AlignedPut` in its §265 form;
  the five bind conditions (§268); `NoRestoreStored` (§272);
  `NoSecondLeave` (§274); corrected restore/second-leave (§311);
  `MigIdx` (retired §261); `Corrected8`–`Corrected12`
  (superseded/vacuous); `Corrected3` (false, §350); `TraceCovered345`
  (impossible as stated, §348); `LFVerifyResolves` as stated (false;
  p-free-integrity correction proved, integrity-mentions-`p` case is the
  counted content).
- Swap chains are load-bearing in the current proof; no direct-proof
  shortcut has been found. Sanitizing-wrapper route is dead.
- Codec converses (`DecImpliesEncAt817`, `CodecDecodeEncodeUnbundled824`,
  `VerifyImpliesSignedEncoded828`, `CodecUnbundleEncVerifying831`) feed
  only the `NoForgedStore` endpoint, not the headlines — retired from the
  count; don't spend effort there unless aiming at that endpoint.

## 6. Ground rules (restated)

Import-free Lean 4.10.0 core only (no Mathlib/Lake/module split); no
`sorry`; `#print axioms` shows only `propext`, `Classical.choice`,
`Quot.sound` or fewer; statements must match §2 or every difference be
flagged; quietly assuming a counted hypothesis invalidates the result;
false statements should be refuted with counterexamples; anchor claims
to theorem names, not section numbers.
