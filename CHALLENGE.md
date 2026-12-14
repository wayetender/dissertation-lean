# Revised packet (v2) — follow-up to your reply

This is the revised packet promised in my previous message. It supersedes
the first packet wherever they differ; where they agree, this is now the
single reference for exact statements and definitions, so you do not need
to cross-check against the earlier paste. Still no repository access
assumed. (Provenance only: github.com/wayetender/dissertation-lean, line
numbers refer to `clio/CTAGame.lean` there.)

What changed in response to your reply: every uncounted side condition is
now listed in one place (§2.3); your equal-weights weakening is an
explicit sub-challenge with the exact statement to prove (§2.4); and the
operational definitions you asked for are quoted verbatim in §3.7, and
§3.8 adds the `Frac` order/equivalence instances, `Frac.invSuccPow`,
and the citable `Negligible`/`absDiff`/`Dist.prob` lemma statements for
target (a), with the few remaining described-not-quoted items flagged
honestly in §3. The
count is still 14; nothing below re-litigates the points already settled
in my previous message.

Continue from where you left off. Targets, in order:
(a) Formalise the equal-weights consumer variant (§2.4): CompIndist from
    AdvNeg600 + eventual equal total weights + Valid599. A
    negligible-|w0 - w1| version also counts if stated explicitly.
(b) Attack the stepP hypotheses (1, 3, 5-10 in §4) now that the
    operational definitions are included.
(c) For hypothesis 13, characterise the weakest strategy condition that
    suffices for the LF consumer; do not try to prove it as stated.
Discharging any other counted hypothesis, proving a headline outright, or
a genuine counterexample still counts as before (success tiers, §1).

Ground rules unchanged: Lean 4.10.0, import-free core only (no
Mathlib/Lake, single file); no `sorry`, no new axioms, `#print axioms`
shows only `propext`, `Classical.choice`, `Quot.sound` or fewer; target
statements are §2/§4 verbatim, any change flagged explicitly; quietly
assuming a counted hypothesis (or an equivalent) does not discharge it;
§5 forms have counterexamples, do not retry as stated. A different proof
route is still welcome provided the target statements match or every
difference is flagged.

Report back as before: (a) exact statement proved/refuted, verbatim,
differences flagged; (b) which counted item(s) it discharges, if any;
(c) complete Lean code, or a precise sketch naming the one unformalised
step; (d) `#print axioms` output, or an honest statement that you could
not compile. If stuck, the precise sticking point and what assumption
would unblock you is a useful result.

---

## 1. Recap and success tiers

(Recap of the first packet, compressed.) Clio: labeled values encrypted per confidentiality category, signed per integrity category, versioned against replay, in an untrusted key-value store. Theorem 5.3: an adversary supplying a program and two low-equivalent values cannot tell which was run, except negligibly. Theorem 5.4: an adversary without `p`'s private key cannot leverage the store into a fresh value whose integrity implies `p`, except negligibly (EUF-CMA).

Current state: games, adversary model, and reductions are built; both headlines are assembled *conditionally* with exactly **14 counted hypotheses** (§4; headline hypotheses only — paper lemmas were scaffolding). Unrestricted `CTA_secure` from standard assumptions alone is **not** recovered.

What success looks like, in increasing order:

1. Discharge one or more of the 14 counted hypotheses in their stated form
   (or in a strictly weaker form, with the weakening proved strict or at
   least shown to still feed the headline consumer).
2. Prove either headline theorem in the exact form quoted in §2, from
   hypotheses that are standard cryptographic assumptions (CPA / IK-CPA /
   EUF-CMA security, crypto correctness) plus explicitly listed side
   conditions — nothing else smuggled in.
1b. The equal-weights sub-challenge (§2.4): formalise the consumer
   variant replacing `TW600` by eventual equal total weights. This is
   smaller than discharging a counted hypothesis and counts as success
   on its own.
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
(lines 257386–257398)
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

Plain English: if every choice `A` returns is valid (low-equivalent values w.r.t. `P0`'s authority), the two experiments (run `A`'s program with value 0 vs 1, hand the trace to `A`'s distinguisher) are indistinguishable in `n`. Counted content: supplying `AdvNeg600` and `TW600`; assembly is proved.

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
(lines 283274–283291)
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
(lines 283329–283338; signature only)
Plain English: if `p` is fresh (no entry in the initial keystore `P0` —
hypothesis 14 in §4, and the headline is *false* without it), then the
probability that the adversary wins the leveraged-forgery game is
negligible. The win probability is bounded by an EUF-CMA wrapper advantage
plus a replay-experiment probability, and that sum is negligible. The
counted content lives inside supplying `LFBound602`.


### 2.3 Uncounted side conditions — the complete list

The 14 counted hypotheses (§4) are not the only assumptions in play.
Everything else the frontier assembly uses is listed here, in one place.
None of these is counted, for the reason given; a proof that needs
anything beyond this list plus §4 must flag it as a new assumption.

*Properness (total weight ≈ 1).* `Dist` weights are arbitrary rationals,
so properness is never automatic. Supplying `TW600` as stated needs,
beyond counted hypotheses 11–12 (which cover only the step-weight part,
guarded by `1 ≤ hybridCount` and valid choices):
  (i) eventual properness of key generation,
      `totalWeight (genKeystoreOf cs ps n) ≈ 1` for large `n`;
  (ii) adversary properness, `∀ pubs, totalWeight (A pubs) ≈ 1`;
  (iii) guess properness, `∀ R, totalWeight (A2 R) ≈ 1` for the
      distinguisher `A2` in each choice `A` returns.
These three are named essential in the file (§604 `tw604_of_components`,
§608 `tw608_of_primitives`: "none in the bundles, each essential").
`TW600` quantifies over *all* `A` with no properness guard, and indeed
fails at the empty adversary `A := fun _ => []` (§601 `tw601_not_empty`;
the empty adversary is even ppt, §612 `ppt612_adv601_not_supply`), while
`Valid599` (choice-validity only) holds there vacuously and
`CTA_secure549`/`AdvNeg600` hold. Hypotheses 1, 3–12 are vacuous or
guarded-false at the empty adversary (`hybridCount = readCount = 0`);
hypothesis 2 is scheme-only (below). The equal-weights variant (§2.4)
is designed to make (i)–(iii) unnecessary.

*Scheme well-formedness (counted, but side conditions in substance).* Hypotheses 2 and 12 are scheme/codec properties: 12 follows from global enc/sign properness `CryptoWeight294` (§3.7); 2 is length regularity, not implied by CPA (random padding). They stay counted under the headline-hypotheses rule — reclassifying is relabelling, not discharge. Note the asymmetry: enc/sign properness is counted (12), gen/adversary/guess properness is not.

*Standard assumptions.* CPA/IK-CPA, EUF-CMA, and crypto correctness (decrypt-inverts-encrypt, verify-accepts-signatures at genuine key pairs) are assumed as usual (§3.4–3.5), not counted. `Cryptosystem` carries no properness/length fields.

*Validity/freshness.* `Valid599` is an antecedent, not counted. Freshness is counted (14; headline false without it). Hypothesis 13, even `SupportsAt595`-guarded, fails at `J = 0`, `Q = []`, `S := fun _ => []` (§919) — strategy discipline, not a theorem.

*Adversary model.* Budget-based ppt, existential cost model (§3.5, vacuous in the trivial direction); `CompIndist` over all distinguishers (§3.1); `Start(P) ⊑ Clr(P)` needs a private key (§5); step fuel 1024 is not in the paper (§3.7).

### 2.4 Sub-challenge: the equal-weights consumer variant

`TW600` is stronger than the consumer needs. The current consumer (`compIndist600_of_conjuncts` via `Dist.absDiff_prob_bind_le`) assumes both weights `≈ 1`, but with `p_X = Pr[X = true]`, `w_X = totalWeight X`: `Pr[bind X D = true] ≈ p_X·Pr[D true] + (w_X − p_X)·Pr[D false]` (`Dist.prob_bind_bool`, `Dist.prob_not_add`), so the difference is bounded by constants times `|p_false − p_true|` and `|w_false − w_true|`; `negligible_mul_const`/`negligible_add` absorb constants. Eventual equal weights suffice — strictly weaker (holds at the empty adversary), eliminating §2.3 (i)–(iii) from this route. No equal-weights lemma exists in the file yet:

```lean
-- PROPOSED (not in the file): the equal-weights replacement for TW600.
def EW600 {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey) (ps : List String) (j : Nat) :
    Prop :=
  ∃ N0 : Nat, ∀ n : Nat, N0 ≤ n →
    Dist.totalWeight (ctaExperiment (lioModel cs codec) P0 A ps j n false) ≈
      Dist.totalWeight (ctaExperiment (lioModel cs codec) P0 A ps j n true)
```

```lean
-- PROPOSED (not in the file): the consumer variant to prove.
-- A negligible-|w_false - w_true| hypothesis in place of EW600 also
-- counts, if you state it explicitly.
theorem compIndist600_of_advNeg_ew600
    {Msg Signature PubKey PrivKey : Type} [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey) (ps : List String) (j : Nat)
    (hAdv : AdvNeg600 cs codec A P0 ps j)
    (hEW : EW600 cs codec A P0 ps j)
    (hvalid : Valid599 cs codec A P0) :
    CompIndist (fun n => ctaExperiment (lioModel cs codec) P0 A ps j n false)
      (fun n => ctaExperiment (lioModel cs codec) P0 A ps j n true)
```

(Statement to prove, shown without proof.) Supplying `EW600` from the counted hypotheses is a further step; the consumer variant alone counts (tier 1b).

## 3. Definitions

Lean blocks are verbatim unless marked "plain English" or "PROPOSED"; in §3.8, lemma statements are verbatim with proofs omitted (cite by name). §3.7 (v2) quotes the operational definitions and step semantics; §3.8 quotes the `Frac` order/equivalence instances and `Frac.invSuccPow`. Still described, not quoted: `findRedexInner`, `Term.subst`/`Term.shift` (de Bruijn), `ECtx`/`plug`/`isRedex`, `decLayers`/`verifyLayers` and label wrappers, `Start`/`Clr` derivation beyond §3.7, and §3.6 dependencies. Name any missing exact form precisely in your report.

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

Plain English: `Dist.prob d P` is the weight of outcomes satisfying `P`; `totalWeight` must be `≈ 1` for a proper distribution (a real obligation). `Negligible f`: eventually below every `1/(n+1)^c`. `CompIndist` quantifies over *all* distinguishers `D`, not only ppt ones; ppt-ness is on the adversary side (§3.5).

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

Plain English: `serialize` signs per integrity category then encrypts per confidentiality category, with a version number; `deserialize` is the inverse check on fetch.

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

Plain English: `imp` is semantic implication; `cand`/`cor` are conjunction/disjunction of CNF formulas; labels are ⟨C, I, A⟩ triples, `labelLe` is can-flow-to. `P.lookup p` is association-list lookup. Lemma B.9 holds only under the logical-equivalence reading; `Start(P) ⊑ Clr(P)` needs a private-key side condition (§5).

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

Plain English: CTA experiment: generate keys for `ps`, `A` sees public keys and returns `(t, v0, v1, S, A2)`, run `t` on `v_b` for `j` steps under strategy `S`, feed trace to `A2`. Validity is a side condition, not checked inside. LF experiment: high run from `Start(P)`, low run from `Start(P0)`; win iff the low trace has a fresh high-integrity value implying `p`.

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

Plain English: `lioModel` is the concrete model (`step := stepP`, §3.7); `lioModelPk539` is its public-key variant for the LF headline.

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


### 3.7 Operational definitions (added in v2, verbatim)

`Frac` operations (inside `namespace Frac` in the file; `Frac.zero` and
`Frac.one` are `⟨0, 1, _⟩` and `⟨1, 1, _⟩`):

```lean
def add (a b : Frac) : Frac :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : Frac) : Frac :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : Frac) : Frac :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def absDiff (a b : Frac) : Frac :=
  if a.num * b.den ≤ b.num * a.den then sub b a else sub a b
```
(CTAGame.lean lines 294–295, 298–299, 303–304, 307–308.)


`Dist` operations (inside `namespace Dist`; `Dist α` is `List (α × Frac)`):

```lean
def pure (a : α) : Dist α := [(a, Frac.one)]

def bind (d : Dist α) (f : α → Dist β) : Dist β :=
  List.bind d fun (a, w) => List.map (fun (b, w') => (b, Frac.mul w w')) (f a)


def prob (d : Dist α) (p : α → Bool) : Frac :=
  (List.filter (fun (a, _) => p a) d).foldr (fun (_, w) acc => Frac.add w acc) Frac.zero

def totalWeight (d : Dist α) : Frac :=
  d.foldr (fun (_, w) acc => Frac.add w acc) Frac.zero

```
(CTAGame.lean lines 682, 686–688, 692–693, 698–700.)


Category keys and layered crypto:

```lean
def catKey {PubKey PrivKey : Type} (P : Keystore PubKey PrivKey)
    (cl : Clause) : Option (PubKey × PrivKey) :=
  match cl with
  | [] => none
  | p :: rest =>
      match P.lookup p with
      | some (pk, some sk) => some (pk, sk)
      | _ => catKey P rest

def catKeys {PubKey PrivKey : Type} (P : Keystore PubKey PrivKey)
    (cls : List Clause) : List (PubKey × PrivKey) :=
  cls.filterMap (catKey P)

def encLayers {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey) :
    List (PubKey × PrivKey) → Msg → Dist Msg
  | [], m => Dist.pure m
  | (pk, _sk) :: rest, m => Dist.bind (cs.enc pk m) (encLayers cs rest)

def signLayers {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey) :
    List (PubKey × PrivKey) → Msg → Dist (List Signature)
  | [], _m => Dist.pure []
  | (_pk, sk) :: rest, m =>
      Dist.bind (cs.sign sk m) fun s =>
        Dist.bind (signLayers cs rest m) fun ss =>
          Dist.pure (s :: ss)

def encForLabel {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey) (l : Label) : Msg → Dist Msg :=
  encLayers cs (catKeys P l.C)

def signForLabel {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey) (l : Label) : Msg → Dist (List Signature) :=
  signLayers cs (catKeys P l.I)
```
(CTAGame.lean lines 2648–2655, 2659–2661, 2688–2692, 2763–2770, 2817–2820, 2827–2830.)

`decLayers`/`verifyLayers`/`decForLabel`/`verifyForLabel` are the obvious inverses: decrypt layers in reverse order with the private keys; verify a signature list against the integrity keys, `true` on the empty list, `false` if signatures run out (described, not quoted).


Global weight conditions referenced in §2.3:

```lean
def CryptoWeight294 {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey) : Prop :=
  (∀ (pk : PubKey) (m : Msg),
    Dist.totalWeight (cs.enc pk m) ≈ Frac.one) ∧
  (∀ (sk : PrivKey) (m : Msg),
    Dist.totalWeight (cs.sign sk m) ≈ Frac.one)
```
(lines 142244–142249)
(`StrategyWeight294` is already quoted in §3.6.)


Hybrid/read counts and positions:

```lean
def hybridCount {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n : Nat) : Nat :=
  max (maxHybridPositions ((lioModel cs codec).authorityOf P0)
        (ctaTraceDist (lioModel cs codec) P0 A ps j n false))
    (maxHybridPositions ((lioModel cs codec).authorityOf P0)
        (ctaTraceDist (lioModel cs codec) P0 A ps j n true))

def readCount {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n : Nat) : Nat :=
  max (maxReadPositions (ctaTraceDist (lioModel cs codec) P0 A ps j n false))
    (maxReadPositions (ctaTraceDist (lioModel cs codec) P0 A ps j n true))

def nthHybridPosition {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey) (ell : Label) (R : List (RealInt Msg))
    (i : Nat) : Option (Nat × Nat × Label × Val × Msg) :=
  nthHybridPositionGo cs P (secretPuts ell R) i

def readPutIndexOf {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey) (R : List (RealInt Msg))
    (i : Nat) : Option Nat :=
  putIndexOfGo cs P (readPuts R) i
```
(CTAGame.lean lines 6820–6828, 39211–39217, 6917–6921, 41929–41933.)

(`nthHybridPositionGo`, under `nthHybridPosition`, walks the secret puts counting layers per put; `readPutIndexOf` mirrors it over readable puts via `putIndexOfGo` — described, not quoted.)


LF prefix and replay experiment:

```lean
def lfPrefix {Msg Signature PubKey PrivKey : Type} [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : LFAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (p : Principal) (j j' n : Nat) (pk : PubKey)
    (oracle : Msg → Dist Signature) :
    Dist (Dist (List (RealInt Msg)) × List (RealInt Msg) ×
      Dist (List (RealInt Msg)) × List Msg) := do
  let M := lioModel cs codec
  let P' ← M.genKeystore [p] n
  let P := M.combine P0 P'
  let Psim := P0 ++ [(p, (pk, none))]
  let (t, S, A2) ← A (M.pub Psim)
  let (inters, queriedH) ← stepPI cs codec oracle p Psim
    (M.authorityOf P0) (M.startLabel P) t S j
  let R ← inters
  let (t', S') ← A2 R
  let (inters', queriedL) ← stepPI cs codec oracle p Psim
    (M.authorityOf P0) (M.startLabel P0) t' S' j'
  pure (inters, R, inters', queriedH ++ queriedL)

def lfReplayExperiment {Msg Signature PubKey PrivKey : Type} [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : LFAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (p : Principal) (j j' n : Nat) (pk : PubKey)
    (oracle : Msg → Dist Signature) : Dist Bool :=
  distMap (fun (w, nr) => w && !nr) (lfOutcomeDist cs codec A P0 p j j' n pk oracle)
```
(CTAGame.lean lines 26023–26042, 26112–26118.)


Step semantics. Configurations and contexts first (`Term` is in §3.5;
`Term.subst`/`Term.shift` are standard de Bruijn operations, described
not quoted; `findRedexInner` is the structural recursion that descends
into subterms when the whole term is not itself a redex, returning the
evaluation context and redex — described not quoted):

```lean
def isValue : Term → Bool
  | .val _ => true
  | .lam _ => true
  | .labLit _ => true
  | .done _ => true
  | _ => false

structure LIOCfg where
  lcur : Label
  lclr : Label
  term : Term

inductive Event where
  | skip : Event
  | put : Val → Label → Val → Event
  | got : Val → Label → Val → Event
  | nothing : Val → Event
  deriving DecidableEq, Repr

def clearanceLabel {PubKey PrivKey : Type}
    (P : Keystore PubKey PrivKey) : Label :=
  ⟨maxFormula P, minFormula P, minFormula P⟩

def impDec (F G : CNF) : Bool :=
  (allAssigns (impDecPrins F G)).all fun assign =>
    (!evalCNF (valOf (impDecPrins F G) assign) F) ||
    evalCNF (valOf (impDecPrins F G) assign) G

def labelLeDec (l l' : Label) : Bool :=
  impDec l'.C l.C && impDec l.I l'.I && impDec l.A l'.A

structure RealCfg (Msg PubKey PrivKey : Type) where
  cfg : LIOCfg
  inters : Dist (List (RealInt Msg))
  versions : Val → Nat
  keystore : Keystore PubKey PrivKey

def distMap {α β : Type} (f : α → β) (d : Dist α) : Dist β :=
  d.map fun (a, w) => (f a, w)

def realStoreOf {Msg : Type} (inters : List (RealInt Msg)) :
    Val → Option (Msg × Label) :=
  inters.foldl (fun σ i =>
    match i with
    | .skip => σ
    | .putBits c l k => realUpdate σ k (c, l)) (fun _ => none)
```
(CTAGame.lean lines 1857–1862, 2089–2092, 2097–2102, 1737–1739, 3029–3032, 3063–3064, 3110–3114, 3118–3119, 3128–3133.)

`ECtx` (evaluation contexts, described not quoted): `hole`, and one constructor per evaluation position — `appL/appR`, `ifC`, `bindL`, `labelL/labelR`, `labelOfC`, `unlabelC`, `lowerClearanceC`, `toLabeledL`, `compC` (carrying the three labels), `storeL/storeR`, `fetchL/fetchR`, `joinL/joinR`, `meetL/meetR` — each wrapping a sub-context and the sibling subterms. `plug E t` rebuilds the term with `t` in the hole, constructor by constructor in the obvious way. `isRedex` recognises exactly the redex shapes `pureStep`/`realStepFn` handle: beta (value argument), `fix` of a lambda, `if` on a boolean value, `ret` of a value, `bind` of `done`, `label`/`labelOf`/`unlabel`/`lowerClearance`/`joinOp`/`meetOp` on literal labels/values, `getLabel`, `getClearance`, `toLabeled` on a literal label, `comp` of `done`, and `store`/`fetch` on value key and labeled value; `false` otherwise.


The step functions themselves:

```lean
def findRedex (t : Term) : Option (ECtx × Term) :=
  if isRedex t then some (.hole, t) else findRedexInner t

def pureStep (_ell : Label) (c : LIOCfg) (r : Term) : Option (LIOCfg × Event) :=

def realStepFn {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (ell : Label)
    (rc : RealCfg Msg PubKey PrivKey) : Dist (RealCfg Msg PubKey PrivKey) :=
  match findRedex rc.cfg.term with
  | none => Dist.pure rc
  | some (E, r) =>
      match r with
      | .store (.val k) (.val (.labeled v l1)) =>
          if labelLeDec rc.cfg.lcur ell && labelLeDec rc.cfg.lcur l1 then
            let n := rc.versions k + 1
            Dist.bind (serialize cs codec rc.keystore l1 v k n) fun c =>
              Dist.pure
                { cfg := ⟨rc.cfg.lcur, rc.cfg.lclr,
                    plug E (.ret (.val .unit))⟩,
                  inters := distMap (fun R => R ++ [.putBits c l1 k]) rc.inters,
                  versions := fun k' => if k' = k then n else rc.versions k',
                  keystore := rc.keystore }
          else Dist.pure rc
      | .fetch (.val k) (.val (.labeled vd ld)) =>
          if impDec ell.A ld.A then
            Dist.bind rc.inters fun R =>
              let σ := realStoreOf R
              match σ k with
              | none =>
                  Dist.pure { rc with cfg :=
                    ⟨rc.cfg.lcur, rc.cfg.lclr, plug E (.ret (.val (.labeled vd ld)))⟩ }
              | some (c, _l) =>
                  match deserialize cs codec rc.keystore ld c k (rc.versions k) with
                  | none =>
                      Dist.pure { rc with cfg :=
                        ⟨rc.cfg.lcur, rc.cfg.lclr, plug E (.ret (.val (.labeled vd ld)))⟩ }
                  | some (v, l') =>
                      if labelLeDec l' ld then
                        Dist.pure { rc with cfg :=
                          ⟨rc.cfg.lcur, rc.cfg.lclr, plug E (.ret (.val (.labeled v l')))⟩ }
                      else
                        Dist.pure { rc with cfg :=
                          ⟨rc.cfg.lcur, rc.cfg.lclr, plug E (.ret (.val (.labeled vd ld)))⟩ }
          else Dist.pure rc
      | _ =>
          match pureStep ell rc.cfg r with
          | some (c', .skip) =>
              Dist.pure { rc with cfg := ⟨c'.lcur, c'.lclr, plug E c'.term⟩ }
          | _ => Dist.pure rc

def runUntilLow {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (ell : Label) :
    Nat → RealCfg Msg PubKey PrivKey → Dist (RealCfg Msg PubKey PrivKey)
  | 0, rc => Dist.pure rc
  | fuel + 1, rc =>
      if labelLeDec rc.cfg.lcur ell then Dist.pure rc
      else Dist.bind (realStepFn cs codec ell rc) (runUntilLow cs codec ell fuel)

def lowStepFn {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (ell : Label)
    (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg)))
    (fuel : Nat) (rc : RealCfg Msg PubKey PrivKey) :
    Dist (RealCfg Msg PubKey PrivKey) :=
  Dist.bind (realStepFn cs codec ell { rc with inters := S rc.inters })
    (runUntilLow cs codec ell fuel)

def stepPGo {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (ell : Label)
    (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg)))
    (fuel : Nat) : Nat → Dist (RealCfg Msg PubKey PrivKey) →
      Dist (RealCfg Msg PubKey PrivKey)
  | 0, d => d
  | j' + 1, d => stepPGo cs codec ell S fuel j' (Dist.bind d (lowStepFn cs codec ell S fuel))

def stepP {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey)
    (ell : Label) (lcur0 : Label) (t : Term)
    (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg))) (j : Nat) :
    Dist (Dist (List (RealInt Msg))) :=
  let init : RealCfg Msg PubKey PrivKey :=
    { cfg := ⟨lcur0, clearanceLabel P, t⟩,
      inters := Dist.pure [],
      versions := fun _ => 0,
      keystore := P }
  distMap (fun rc => rc.inters) (stepPGo cs codec ell S 1024 j (Dist.pure init))
```
(CTAGame.lean lines 3231–3232, 3240, 3286–3330, 3337–3344, 3348–3355, 3358–3365, 3373–3384.)

`pureStep ell c r` (signature above; body described, not quoted) is the standard LIO pure-step function: beta/fix/if/ret/bind reductions, `label`/`unlabel`/`lowerClearance`/`toLabeled`/`comp` with `labelLeDec` premise checks (joining the current label on `unlabel`, restoring saved labels on `comp` completion), `labelOf`/`getLabel`/`getClearance`/`joinOp`/`meetOp`; `none` for non-pure redexes (store/fetch, handled in `realStepFn`) or failed premises; every successful pure step emits `.skip`.


### 3.8 Equal-weights toolkit: `Frac` order/equivalence and citable lemmas (added for target (a))

The definitions you asked for, verbatim. `Frac.absDiff`/`Frac.mul`/`Frac.add`/`Frac.sub` and `Dist.prob`/`Dist.bind`/`Dist.totalWeight` are already verbatim in §3.7; `ctaAdvantage` is verbatim in §3.4. The remaining pieces (inside `namespace Frac` in the file):

```lean
def invSuccPow (n c : Nat) : Frac :=
  ⟨1, (n + 1) ^ c, Nat.pos_pow_of_pos c (Nat.succ_pos n)⟩

instance : LT Frac where
  lt a b := a.num * b.den < b.num * a.den

instance : HasEquiv Frac where
  Equiv a b := a.num * b.den = b.num * a.den

instance : LE Frac where
  le a b := a.num * b.den ≤ b.num * a.den
```

(CTAGame.lean lines 290–291, 311–312, 344–345, 449–450. So `a < b` iff `a.num * b.den < b.num * a.den`, `a ≤ b` iff `a.num * b.den ≤ b.num * a.den`, `a ≈ b` iff `a.num * b.den = b.num * a.den`, and `Frac.invSuccPow n c = 1/(n+1)^c`.)

Existing lemmas you may cite by name — statements verbatim, proofs omitted. First batch inside `namespace Frac` (so cite as e.g. `Frac.equiv_trans`, `Frac.add_congr`, `Frac.absDiff_triangle`):

```lean
theorem equiv_refl (a : Frac) : a ≈ a := rfl

theorem equiv_symm {a b : Frac} (h : a ≈ b) : b ≈ a := h.symm

theorem equiv_of_eq {a b : Frac} (h : a = b) : a ≈ b := by

theorem equiv_trans {a b c : Frac} (hab : a ≈ b) (hbc : b ≈ c) : a ≈ c := by

theorem add_congr {a a' b b' : Frac} (ha : a ≈ a') (hb : b ≈ b') :
    add a b ≈ add a' b' := by

theorem mul_congr {a a' b b' : Frac} (ha : a ≈ a') (hb : b ≈ b') :
    mul a b ≈ mul a' b' := by

theorem mul_add_equiv (w a b : Frac) :
    mul w (add a b) ≈ add (mul w a) (mul w b) := by

theorem mul_zero_equiv (w : Frac) : mul w zero ≈ zero := by

theorem absDiff_comm (a b : Frac) : absDiff a b = absDiff b a := by

theorem le_refl (a : Frac) : a ≤ a := Nat.le_refl _

theorem le_of_lt {a b : Frac} (h : a < b) : a ≤ b := Nat.le_of_lt h

theorem le_trans {a b c : Frac} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by

theorem lt_of_le_of_lt {a b c : Frac} (hab : a ≤ b) (hbc : b < c) :
    a < c := by

theorem lt_of_lt_of_le {a b c : Frac} (hab : a < b) (hbc : b ≤ c) :
    a < c := by

theorem add_lt_add {a b c d : Frac} (h1 : a < b) (h2 : c < d) :
    add a c < add b d := by

theorem absDiff_triangle (a b c : Frac) :
    absDiff a c ≤ add (absDiff a b) (absDiff b c) := by
```

(CTAGame.lean lines 347, 349, 351, 355, 366–367, 382–383, 392–393, 400, 405, 452, 454, 467, 478–479, 492–493, 507–508, 624–625.)

Second batch, already fully qualified in the file:

```lean
theorem Frac.mul_comm (a b : Frac) : Frac.mul a b = Frac.mul b a := by

theorem Frac.add_le_add {a b c d : Frac} (hab : a ≤ b) (hcd : c ≤ d) :
    Frac.add a c ≤ Frac.add b d := by

theorem Frac.le_of_equiv {a b : Frac} (h : a ≈ b) : a ≤ b := Nat.le_of_eq h

theorem Frac.equiv_of_le_le {a b : Frac} (h1 : a ≤ b) (h2 : b ≤ a) :
    a ≈ b := Nat.le_antisymm h1 h2

theorem Frac.absDiff_self_equiv_zero (a : Frac) :
    Frac.absDiff a a ≈ Frac.zero := by

theorem Frac.absDiff_self_le_zero (a : Frac) :
    Frac.absDiff a a ≤ Frac.zero :=

theorem Frac.absDiff_congr_right {a b b' : Frac} (h : b ≈ b') :
    Frac.absDiff a b ≈ Frac.absDiff a b' := by

theorem Frac.zero_le_absDiff (a b : Frac) : Frac.zero ≤ Frac.absDiff a b := by

theorem Frac.absDiff_congr {a a' b b' : Frac} (ha : a ≈ a') (hb : b ≈ b') :
    Frac.absDiff a b ≈ Frac.absDiff a' b' := by

theorem Frac.mul_le_mul_left {w a b : Frac} (h : a ≤ b) :
    Frac.mul w a ≤ Frac.mul w b := by

theorem Frac.mul_le_mul_right {w a b : Frac} (h : a ≤ b) :
    Frac.mul a w ≤ Frac.mul b w := by

theorem Frac.absDiff_le_iff {a b c : Frac} :
    Frac.absDiff a b ≤ c ↔ a ≤ Frac.add b c ∧ b ≤ Frac.add a c := by

theorem Frac.add_mul_equiv (a b w : Frac) :
    Frac.mul (Frac.add a b) w ≈ Frac.add (Frac.mul a w) (Frac.mul b w) := by

theorem Frac.absDiff_add_mul_le {p q r s a b0 : Frac}
    (hpr : Frac.add p r ≈ Frac.one) (hqs : Frac.add q s ≈ Frac.one)
    (h : p ≤ q) :
    Frac.absDiff (Frac.add (Frac.mul p a) (Frac.mul r b0))
        (Frac.add (Frac.mul q a) (Frac.mul s b0)) ≤
      Frac.mul (Frac.add a b0) (Frac.absDiff p q) := by
```

(CTAGame.lean lines 8383, 8393–8394, 8421, 8424–8425, 8428–8429, 8438–8439, 8445–8446, 9581, 21196–21197, 23149–23150, 23159–23160, 23337–23338, 23421–23422, 23454–23459. Note `Frac.absDiff_add_mul_le` is the existing triangle-style bound, but it assumes both weight-splits `≈ 1`; your route needs the version without that, which is the new work.)

`Negligible` closure, citable by name:

```lean
theorem negligible_mono {f g : Nat → Frac} (h : ∀ n, f n ≤ g n)
    (hg : Negligible g) : Negligible f := by

theorem negligible_add {f g : Nat → Frac} (hf : Negligible f)
    (hg : Negligible g) :
    Negligible fun n => Frac.add (f n) (g n) := by

theorem negligible_zero : Negligible fun _ : Nat => Frac.zero := by

theorem negligible_mul_const {f : Nat → Frac} {C : Frac} (hf : Negligible f) :
    Negligible fun n => Frac.mul C (f n) := by

theorem negligible_mono_eventual571 {f g : Nat → Frac}
    (h : ∃ N : Nat, ∀ n : Nat, N ≤ n → f n ≤ g n)
    (hg : Negligible g) : Negligible f := by
```

(CTAGame.lean lines 864–865, 874–876, 1326, 23289–23290, 265581–265583. In particular `negligible_mul_const` is exactly your scaling lemma: constant factor `C`, threshold `max N C.num`, using `c+1` to absorb it — reuse it rather than reproving.)

`Dist` probability lemmas, citable by name:

```lean
theorem Dist.prob_le_totalWeight (l : Dist α) (p : α → Bool) :
    Dist.prob l p ≤ Dist.totalWeight l := by

theorem Dist.prob_not_add (l : Dist Bool) :
    Frac.add (Dist.prob l (fun b => b)) (Dist.prob l (fun b => !b)) ≈
      Dist.totalWeight l := by

theorem Dist.prob_bind_bool (X : Dist Bool) (D : Bool → Dist Bool) (p : Bool → Bool) :
    Dist.prob (Dist.bind X D) p ≈
      Frac.add (Frac.mul (Dist.prob X (fun b => b)) (Dist.prob (D true) p))
        (Frac.mul (Dist.prob X (fun b => !b)) (Dist.prob (D false) p)) := by

theorem Dist.absDiff_prob_bind_le (X Y : Dist Bool) (D : Bool → Dist Bool)
    (hX : Dist.totalWeight X ≈ Frac.one) (hY : Dist.totalWeight Y ≈ Frac.one) :
    Frac.absDiff (Dist.prob (Dist.bind X D) (fun b => b))
        (Dist.prob (Dist.bind Y D) (fun b => b)) ≤
      Frac.mul (Frac.add (Dist.prob (D true) (fun b => b))
          (Dist.prob (D false) (fun b => b)))
        (Frac.absDiff (Dist.prob X (fun b => b)) (Dist.prob Y (fun b => b))) := by
```

(CTAGame.lean lines 23553–23554, 23560–23562, 23595–23598, 23657–23663. `Dist.prob_bind_bool` is your step 1 already proved, in the `q_X` form: false-mass `Dist.prob X (fun b => !b)`, no truncated subtraction. `Dist.prob_not_add` is your step 2. `Dist.absDiff_prob_bind_le` is the existing consumer bound whose `≈ 1` hypotheses your version drops.)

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
(lines 792751–792763)
Eventual choice-support skeleton constancy, count-guarded. Open: genuine stipulation.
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
(lines 794076–794110)
Plain English: serialized-message length control at arising instances (encryption/signing length charges). Open: codec length is primitive scheme supply. This is a scheme well-formedness side condition in substance (see §2.3): it does not follow from CPA security — randomly padded ciphertexts violate the first conjunct — but it stays counted under the headline-hypotheses rule.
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
(lines 794654–794698)
Version equality at same-label/same-key hybrid positions (`AlignedPut` remainder). Open: hybrid-run put alignment.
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
(lines 793564–793586)
Serialize type-injectivity at typed witnesses. Open: codec supply, false for some codecs.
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
(lines 793066–793102)
Read-side version equality. Open: same alignment problem, read side.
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
(lines 793769–793786)
Read runs stay aligned eventually. Open: read-gap alignment.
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
(lines 790044–790056)
Last-read-gap bound. Open: gap bound supply.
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
(lines 795453–795462)
Read re-keying zero-ratio bound. Open: re-keying error supply.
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
(lines 795095–795105)
Clause-length bound. Open: scheme/label supply.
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
(lines 796537–796547)
Polynomial trace bound or few readable positions. Open: trace-length supply.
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
(lines 792150–792173)
Telescope strategy weight. Open: primitive weight supply.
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
(lines 797237–797265)
Plain English: telescope enc/sign weight: eventual, sign-reachable bundles, adversary-reached generated keystores, positive count, valid choices. Open: primitive scheme weight supply. Scheme side condition in substance (see §2.3): it follows in one step from global enc/sign properness `CryptoWeight294` (§3.7); it stays counted under the headline-hypotheses rule. NOTE: this §935 form is from the current local file, past the pushed §922 snapshot; the pushed tree has its predecessor `CryptoWeightMsgEvAdvCount924`. This packet uses the current local form.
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
(lines 796863–796875)
Plain English: LF strategy discipline: boundary nonemptiness at store redexes whose label can mention `p`, at supported keystores inside coverage. Open: strategy supply; not outright true — it fails at `J = 0`, `Q = []`, `S := fun _ => []` with the initial configuration already a guarded store redex (§919 `not_boundary919`; the §931 supports-guarded form fails at the same witness, `SupportsAt595` being vacuous at `Q = []`). A useful result here is characterising the weakest strategy condition that suffices, not proving it as stated.
### Hypothesis 14: freshness `P0.lookup p = none`

This one is not a named definition; it is the antecedent in `LFBound602`
(§2.2 above): principal `p` has no entry in the initial keystore `P0`
(`Keystore` is an association list; `lookup` is list lookup by principal
name). Plain English: `p` is fresh. Open: it cannot be removed — the LF
headline is false at non-fresh `p` (witness proved in the file).
Supplying the bound at fresh parameters is the remaining work.

## 5. Known dead ends — do not retry as stated

Each was proved false, vacuous, or superseded: Lemma B.9 under the
syntactic strict order; `Start(P) ⊑ Clr(P)` without a private-key side
condition; unrestricted `CTA_secure` as first stated; naive run
alignment; one-step both-high preservation (two-step reset+label is the
true form); exact-zero `probB6`; ∀-form `hGot`; §200 trichotomy; `appL`
standalone/Corrected2; `AlignedPut` §265; the five bind conditions
(§268); `NoRestoreStored` (§272); `NoSecondLeave` (§274) and corrected
forms (§311); `MigIdx` (retired §261); `Corrected3` (false, §350),
`Corrected8`–`Corrected12` (superseded/vacuous); `TraceCovered345`
(impossible, §348); `LFVerifyResolves` as stated. Swap chains are
load-bearing; sanitizing-wrapper route is dead. Codec converses feed
only the `NoForgedStore` endpoint, not the headlines. `TW600` for
arbitrary adversaries is false (empty adversary, §601; essentiality
witnesses §604–§612) — the equal-weights weakening (§2.4) is the open
route. Hypothesis 13 as a theorem is false at `J = 0` (§919); it is
strategy discipline.

## 6. Ground rules

Import-free Lean 4.10.0 core only (no Mathlib/Lake/module split); no
`sorry`; `#print axioms` shows only `propext`, `Classical.choice`,
`Quot.sound` or fewer; statements must match §2 or every difference be
flagged; quietly assuming a counted hypothesis invalidates the result;
false statements should be refuted with counterexamples; anchor claims
to theorem names, not section numbers.
