# Clio in Lean 4

A formalisation in Lean 4 of Chapter 4 of Lucas Waye's PhD
dissertation, *Composable Enhancements for Gradual Assurances*
(Harvard, June 2017), based on:

> Waye, Buiras, Arden, Russo & Chong, "Cryptographically Secure
> Information Flow Control on Key-Value Stores", Proc. ACM CCS
> 2017, pp. 1893–1907. DOI 10.1145/3133956.3134036,
> arXiv:1708.08895. https://lucaswaye.com/papers/clio-ccs17.pdf

Clio is an information-flow control system extending LIO with a
key-value store. Programs run with a current label and a
clearance; `store` puts a labeled value in an untrusted store and
`fetch` reads one back. Clio transparently maps security labels
to cryptographic keys: data is encrypted per confidentiality
category and signed per integrity category (category keys,
§4.1), serialized with its key and a version number to prevent
replay, and decrypted/verified on fetch. Labels are DC labels
extended with an availability component: triples ⟨C, I, A⟩
(App. A.1). The store has a level ℓ describing how trusted it
is; the adversary may read, write and corrupt store entries
subject to ℓ.

## What is formalised

In `Clio.lean` (Lean 4.10, core Lean only — no Mathlib, no
`Set`):

| Paper statement | Lean theorem |
|---|---|
| CNF formulas, semantic implication (§2, App. A.1) | `evalCNF_cand`, `evalCNF_cor`, `evalCNF_eq_true`, `evalCNF_eq_false`, `imp_refl`, `imp_trans`, `imp_cand_intro`, `imp_cor_elim` |
| Label lattice ⟨C, I, A⟩ (App. A.1) | `labelJoin_lub`, `labelMeet_glb`, `labelLe_join_left`, `labelLe_join_right`, `labelMeet_le_left`, `labelMeet_le_right`, `labelBot_le`, `labelLe_top`, `labelLe_refl`, `labelLe_trans`, `trustLe_refl` |
| Keystores: min(P), max(P), Start(P), Clr(P), authorityOf(P) (App. A.8) | `hasPriv_iff`, `evalCNF_maxFormula`, `max_imp_min`, `start_le_clearance`, `start_not_le_clearance_of_no_priv` |
| Label-level step relation (§3, Fig. 4, App. A.4/A.6) | `Step`, `Reach`, `startConfig` |
| Floor invariant, preserved by every step | `inv_start`, `inv_step`, `inv_reachable`, `floor_reachable` |
| **Lemma B.9 — Starting Label is a Floor (App. B.4), semantic reading** | `starting_label_floor` |
| **Lemma B.9, literal reading — see Notes on the statements** | `starting_label_floor_syn_false` |
| **Thm 5.4 / B.11 — Leveraged Forgery, deterministic core (App. B.5)** | `no_forged_store`, `max_not_imp_outside` |
| Abstract crypto; layered enc/dec, concatenated signatures (§4.1, App. A.7) | `decFor_encFor`, `verifyFor_signFor`, `deserialize_serialize`, `toyCrypto` |
| LIO semantics as the step function (§3, §4, App. A.4–A.8; `CTAGame.lean` Part 12) | `LIOStep`, `LIOReach`, `lio_inv_step`, `lio_inv_reachable`, `IdealStep`, `inv_idealStep`, `deserialize_serialize` (sketch version), `labelLeDec_iff`, `realStepFn`, `runUntilLow`, `lowStepFn`, `stepP`, `lioModel`, `pureStep_sound`, `findRedex_ok`, `findRedex_plug`, `toyRealStore`, `toyRealStoreNested`, `lioToyCryptoCorrect` |

Formulas are modelled concretely as CNF (`Principal := String`,
a clause is `List Principal`, a formula is `List Clause`),
with semantic implication; `∧` is list append, `∨` is the
pairwise union of clauses, `⊤ = []`, `⊥ = [[]]`. This matches
App. A.1 ("formulas of principals in conjunctive normal form")
and is what makes the atom lemma `max_not_imp_outside`
provable: a conjunction of distinct principals does not imply
a principal outside it (witness assignment: exactly the
private-key principals true).

Terms are abstracted away in `Clio.lean` Part 4, which models
only the label effects of the LIO/store rules. The step relation
is a sound abstraction of the paper's rules in the label
dimension — every rule's label premises and label effects are
reproduced exactly (unlabel joins, toLabeled/reset restores a
previously held label, store requires `lcur ⊑ l1` and `lcur ⊑ ℓ`,
adversary put requires `I(ℓ) ⊑I I(l1)`) — but it does not model
evaluation of terms. The store level is ℓ = authorityOf(P0), as
in the paper's CTA game setup (§5: "ℓ = authorityOf(P0)").

In `CTAGame.lean` Part 12 the term language is concrete: a
de Bruijn term language (`Term`, `Val`, evaluation contexts
`ECtx`) with the paper's small-step rules as the inductive
`LIOStep` (β, fix, if, return/bind, label, labelOf, unlabel,
getLabel, getClearance, lowerClearance, join/meet,
toLabeled/reset, store, fetch-valid/invalid, congruence), the
ideal store layer (`IdealStep`, `IdealInv`), serialization
through the sketch's `Cryptosystem` with a `Codec`
(`serialize`/`deserialize`, `deserialize_serialize`), and the
real layer (`RealCfg`, `realStepFn`, `runUntilLow`, `lowStepFn`,
`stepP` = `step^ℓ_P`), wired into a concrete `ClioModel`
(`lioModel`) on which the CTA game now runs. See "The LIO
semantics as the step function" below for the rules table,
the deviations, and what is still open.

Cryptographic correctness is carried by a `Crypto` structure's
fields (decryption inverts encryption, signatures verify, a
signature that verifies under a key was made with that key),
never by Lean `axiom`s; `toyCrypto` shows the structure is
satisfiable.

## The main theorems are not (yet) proved

Be clear about the scope: the headline results of this chapter —
**Theorem 5.3 (CTA Security)** and the full **Theorem 5.4 / B.11
(Leveraged Forgery)** — are *not* proved here. They are the point
of the chapter, and what is formalised here is the deterministic
core they rest on, not the theorems themselves. And the status is
now stronger than "not proved": the feasibility audit (see "Proof
status" below) shows the theorems *as stated in `CTAGame.lean`*
are false in this framework, with an explicit counterexample —
so there is no proof of them to find here, and the work stops at
the audit rather than forcing one. That is a finding about the
Lean sketch, not about the paper: the paper's theorems are about
the real Clio semantics, and the sketch abstracts away exactly the
content their proofs use.

The reason is a real limitation of the tool, not a shortcut. Both
theorems are statements about computational cryptographic games:
a non-uniform probabilistic polynomial-time adversary interacting
with the store, distributions over interaction sequences, and
security up to a negligible function — CPA security of the
encryption scheme and existential unforgeability of the
signatures under chosen-message attack. Core Lean 4 has no
probability theory at all: no distributions, no way to say "an
event happens with negligible probability", no model of a PPT
adversary, and no library for the standard game-hopping /
reduction arguments those proofs use. Mathlib has some measure
theory, but nothing like a computational-cryptography framework,
and this project deliberately stays in core Lean. Building that
framework — distributions and negligible functions, a notion of
adversary, and the reduction from a CTA win to a CPA/EUF-CMA
win — would be a project of its own, at least as large as the
rest of the dissertation formalisation put together.

What *is* proved here is the deterministic language-level core
those theorems rest on: the floor invariant (the starting label
stays below the current label in every reachable configuration),
the store-label bound, and the no-forged-store step (an adversary
who lacks p's private key cannot produce a store entry whose
integrity implies p). The remaining cryptographic step — that
such a signature cannot be forged except with negligible
probability — is stated as the explicit `verify_key` field of
the `Crypto` structure, not as a theorem. So the gap is exactly
one step, but it is the cryptographic step, and it is the whole
content of Theorems 5.3 and 5.4.

One thing has changed since that paragraph was first written: the
games themselves are now *defined*, in `CTAGame.lean` (see "The CTA
game, sketched in Lean" below). Defining the game is not proving the
theorem — the definitions state what CTA security *means*, and the
proofs are still missing — but the statement is now precise Lean
instead of prose.

## The CTA game, sketched in Lean

`CTAGame.lean` is definitions only — there is not a single `theorem`
in it — and it exists to make Theorem 5.3 legible: what the game is,
what the adversary can do, and what the proof has to show. Read it
alongside paper §5.

**The setup.** A cryptosystem Π = (Gen, Enc, Dec, Sign, Verify)
(`Cryptosystem`) and a security parameter `n`. The challenger
generates fresh keys for the principals Clio is protecting, `P′ ←
Gen(p̃, 1^n)`, and combines them with a fixed keystore the adversary
already partly knows, `P = P0 ⊎ P′` (`ClioModel.genKeystore`,
`combine`). The store level is fixed to `ℓ = authorityOf(P0)` — the
adversary is that trusted, and no more.

**What the adversary does.** The adversary receives *all* public
keys, `pub(P)`, and returns a program `t`, two inputs `v0` and `v1`,
and a strategy `S` (`CTAAdversary`, `CTAChoice`). The two inputs must
be low-equivalent, `v0 =Cℓ v1` — they may differ only on secret
values — which is the game's way of saying "the adversary picks the
secret, but fairly". The strategy `S` is how the adversary interferes
with the store *while the program runs*: it sees store interactions
and issues new ones adaptively. There is no separate decryption
oracle, as there would be in a CCA game — the store itself, driven
through `S`, is the oracle.

**The run and the guess.** The challenger runs `(t v_b)` for `j` low
steps under store level `ℓ` with strategy `S` (`ClioModel.step`,
mirroring the paper's `step^ℓ_P`), where `b ∈ {0, 1}` is the hidden
bit choosing which input runs. The adversary then receives the full
trace `R_b` of store interactions — including its own — and its
continuation `A2` guesses the bit (`ctaExperiment`).

**Winning and advantage.** The adversary wins if it guesses right.
CTA security (Def. 5.2, `CTA_secure`) says the two experiments are
computationally indistinguishable, `{IND_0} ≈ {IND_1}`: for every
distinguisher, the difference in winning probability is negligible
in `n` (`CompIndist`, `Negligible`, `ctaAdvantage`). In other words,
despite choosing the program, knowing some keys, and actively
interfering with the store throughout, the adversary learns nothing
efficiently extractable about which secret input ran.

**What the proof has to do (Theorem 5.3).** The theorem,
`ctaSecurityTheorem`, states that CPA security of Π implies CTA
security — stated, not proved. The paper's proof has three steps,
and the sketch is organised so you can see where each one lives:
Step 1 is about the *interactions relation* ≍ — a syntactic
condition on distributions of interaction traces under which CPA
security already gives indistinguishability, proved by a hybrid
argument like multi-message CPA security; Step 2 is preservation of
low equivalence under the low-step relation, which is where the
deterministic core in `Clio.lean` (the floor invariant,
`starting_label_floor`, the store-label bound behind
`no_forged_store`) does its work; Step 3 is indistinguishability of
the step metafunction itself. The two reduction targets are sketched
in the same style: the CPA game (`cpaExperiment`, `CPA_secure`,
Def. 5.1) and the EUF-CMA game for the signatures
(`eufExperiment`, `EUF_CMA_secure`, §5.2), plus the leveraged-forgery
game and Theorem 5.4 (`leveragedForgeryExperiment`,
`leveragedForgeryTheorem`).

**What the sketch abstracts.** Distributions are finite lists of
(outcome, weight) pairs with explicit-fraction weights — the PMF
do-notation pattern from cryptolib, without Mathlib (this toolchain
has no `Rat`, so weights are an explicit `Frac` type). The adversary
is an arbitrary probabilistic program: polynomial time is *not*
modelled, so the security definitions quantify over all adversaries,
not just ppt ones — stronger than the paper, and flagged in the
file. The run and the store used to be an oracle in the model
(`ClioModel.step` was an arbitrary function); Part 12 now provides
the concrete semantics as `lioModel` (see "The LIO semantics as
the step function" below), so the game can run on the real runtime
instead of an oracle — but the theorems in Parts 5–9 still quantify
over *all* models, so they remain false as stated (Part 11), and a
restated theorem for `lioModel` is the next step. Well-typedness of
the adversary's terms is not modelled. See the file header for the
full list, and for what a proof would need: a PPT adversary model,
and the game-hopping argument itself (the probability
representation was fixed 2026-11-30 — see "Proof status").

## The LIO semantics as the step function

`CTAGame.lean` Part 12 replaces the oracle `ClioModel.step` with
the actual LIO / Clio semantics of the paper (§3, Fig. 3–7;
App. A.4–A.8) and builds a concrete model, `lioModel`, on which
the CTA game runs. The audit's first obstruction — `step` an
arbitrary function with no connection to the cryptosystem — is
addressed for this model; the probability representation has
since been fixed too (2026-11-30 — see "Proof status" below),
and the remaining open obstruction is the unmodelled ppt
adversary. The abstract theorems remain false as stated
(see "Proof status" below).

**The term language** (`Term`, `Val`, `ECtx`). De Bruijn terms:
`var`, `lam`, `app`, `fix`, `if_`, monadic `ret`/`done`/`bind`,
`label`, `labelOf`, `unlabel`, `getLabel`, `getClearance`,
`lowerClearance`, `toLabeled`, the compartment form `comp`
(saved current label, saved clearance, target label, inner
term), `store`, `fetch`, label literals `labLit`, `joinOp`/
`meetOp`, and `val`. Values are `unit`, `bool`, `str`, `pair`,
and `labeled` values. The term-level label-comparison operator
`l₁ ⊑ l₂` of App. A.4 is omitted (with semantic implication it
is not computable as stated; the join/meet operators, which are
computable list operations, are included). Evaluation contexts
follow App. A.4; `toLabeled` has only the first-arg context, so
its second argument never steps before the rule fires.

**The step rules** (`LIOStep`, §12.3; `IdealStep`, §12.4;
`realStepFn`, §12.7). The configuration is `⟨lcur, lclr, t⟩`
(no history field — the invariant's history clause is about
the saved labels in the term). The rules:

| Rule (paper) | Lean |
|---|---|
| β, fix, if-true/false, return, bind (Fig. 3, App. A.4) | `LIOStep.beta`, `.fix`, `.ifTrue`, `.ifFalse`, `.retStep`, `.bind` |
| label (premises `lcur ⊑ l₁`, `l₁ ⊑ lclr`) | `LIOStep.label` |
| labelOf, getLabel, getClearance | `LIOStep.labelOf`, `.getLabel`, `.getClearance` |
| unlabel (join, premise `lcur ⊔ l ⊑ lclr`) | `LIOStep.unlabel` |
| lowerClearance | `LIOStep.lowerClearance` |
| label join/meet on literals | `LIOStep.labelJoinOp`, `.labelMeetOp` |
| toLabeled / reset (compartment, restores saved labels) | `LIOStep.toLabeled`, `.reset` |
| store (premises `lcur ⊑ ℓ`, `lcur ⊑ l₁`; event `put`) | `LIOStep.store`; ideal `IdealStep.store`; real `realStepFn` (serializes, appends `putBits`, bumps the version) |
| fetch-valid (premise `A(ℓ) ⊑ A(ld)`, `l ⊑ ld`; event `got`) | `LIOStep.fetchValid`; ideal `IdealStep.fetchValid`; real `realStepFn` (decrypts, verifies, checks key + version) |
| fetch-invalid, missing (event `nothing`) | `LIOStep.fetchInvalidNothing`; ideal `IdealStep.fetchInvalidNothing`; real `realStepFn` (returns the default) |
| fetch-invalid, label (event `got`, returns default) | `LIOStep.fetchInvalidLabel`; ideal `IdealStep.fetchInvalidLabel`; real `realStepFn` (returns the default) |
| congruence (inner step under a well-formed context) | `LIOStep.ctx` (requires `E.ok = true`) |
| adversary put (premise `I(ℓ) ⊑I I(l₁)`) | `advValid`, `applyAdv` (§12.4) |
| low step ↷ (apply strategy, one step, run until low) | `lowStepFn`; `stepP` is `step^ℓ_P` (j low steps) |

Probabilistic rules: key generation (`cs.gen`) and encryption /
signing (`cs.enc` / `cs.sign` return distributions); everything
else in the semantics is deterministic. `step^ℓ_P` returns a
distribution over interaction distributions — the shape the
sketch's `step` already had — with the initial configuration
`⟨Start(P), Clr(P) | t⟩`, the empty interaction history, and all
versions at 0.

**Serialization** (§12.5). Category keys are identified with a
member principal's key pair from the keystore (`catKey` /
`catKeys`; the paper's lazy `create_ck`/`fetch_ck` machinery is
abstracted away). Encryption is layered per confidentiality
category (`encLayers` / `decLayers`, first key innermost) and
signatures are concatenated per integrity category
(`signLayers` / `verifyLayers`), with
`decLayers_encLayers` and `verifyLayers_signLayers` proved.
A `Codec` carries serialization of values into `Msg`
(`encode`/`decode`) and signature bundling
(`bundle`/`unbundle`); `serialize` signs the encoded payload
(value, key, version), bundles, and encrypts;
`deserialize` decrypts, unbundles, decodes, checks the
embedded key, the version (≥ last seen), and the signatures,
returning `none` on any failure; `deserialize_serialize` is
the round trip. The layer is stated for cryptosystems with
`Cipher = Msg` (layered encryption needs to encrypt a
ciphertext again — the paper's encryption is
bitstring-to-bitstring). `CryptoCorrect` (dec ∘ enc = id,
verify ∘ sign = true) is a predicate, not a structure field:
adding a field would break the audit's `emptyCryptosystem` /
`constCryptosystem`.

**Decidable implication** (§12.6). `imp` / `labelLe` quantify
over all valuations, so they are not decidable in general —
but a CNF only depends on the valuation at its own principals,
so implication is decidable by checking every assignment over
the finitely many principals in the two formulas
(`impDec`, `impDec_sound`, `impDec_complete`, `labelLeDec`,
`labelLeDec_iff`). The real-step function uses the decidable
versions for its premise checks.

**The model wiring** (`lioModel`, §12.7). `Label` is the concrete
DC-label triple, `Term` is `Term`, `LabeledValue` is `Val × Label`,
`Strategy` is a distribution transformer on interaction histories,
`Trace` is `List (RealInt Msg)`, `Keystore` is the key-pair
keystore. `genKeystore` folds `cs.gen` over the principals;
`combine` appends; `pub` lists the public keys; `authorityOf`
/ `startLabel` are the concrete functions; `lowEquiv` is App.
A.5's `=Cℓ` (same label; equal values when the confidentiality
is below ℓ's, equal types otherwise); `applyTerm` applies the
program to the labeled input; `step` is `stepP`; `freshHighValue`
checks whether the adversary's trace contains a valid high value
for `p` that the earlier trace does not, where validity is by
deserialization (`valuesOf`, version floor 0 — replay protection
via the version map is not tracked there).

**Sanity properties proved.** `pureStep_sound`: every step the
pure-step function takes is a `LIOStep`. `findRedex_ok` /
`findRedex_plug`: the redex search returns a well-formed
context that really decomposes the term. The floor invariant
is preserved by every pure step (`lio_inv_step`) and every
reachable configuration (`lio_inv_reachable`); the ideal layer
preserves its invariant (`inv_idealStep`, `inv_highSteps`,
`inv_lowStep`). The model is inhabited and computes: a store
step (`toyStoreStep`, `toyIdealStore`, `toyIdealFetch`), a real
store step computed by `rfl` (`toyRealStore`), a nested store
under a `bind` found and stepped (`toyRealStoreNested`), and a
correct toy cryptosystem (`lioToyCryptoCorrect`).

**What is still abstract or open.** `realStepFn_sound` — each
real step's outcome reachable by `LIOReach` — is now proved
(§13.1 of `CTAGame.lean`), case by case over the pure, store,
and fetch branches, through `lioReach_of_redex_step`,
`lioReach_store`, `lioReach_fetchValid` /
`lioReach_fetchNothing` / `lioReach_fetchInvalidLabel`, and
`lioReach_pureStep`. Low-equivalence preservation (Lemma B.6)
is now proved for the low clause (§13.2): `lowEquiv_step` — two
configurations with equal labels and low-equivalent terms,
stepping with low-equivalent events, step to low-equivalent
configurations — via the canonical step decomposition
(`step_decomp`), the plug inversion (`plug_inv`), and the
direct-rule lock-step lemma (`directStep_lowEquiv`). The
both-high clause does *not* lock-step-preserve for arbitrary
terms: `reset` restores saved labels the reset premise does not
constrain, so a both-high configuration whose `.comp` term
carries low saved labels steps to a low configuration
(`reset_breaks_bothHigh`); the corrected both-high statement,
excluding resets, is proved as `lowEquiv_step_bothHigh` (via
`directStep_bothHigh`). The probability representation was
fixed 2026-11-30 (see "Proof status"); the ppt restriction
is still open. Two
deviations from the paper: a stuck
configuration self-loops in `realStepFn` instead of returning
the empty distribution, and `runUntilLow` / `stepP` carry a
fuel bound of 1024 per low step — the paper assumes programs
always take `j` low steps and gives no such bound. One bug
found and fixed while proving the redex lemmas: the first
`findRedexInner` descended into subterms but never checked
whether a subterm was itself a redex, so nested redexes were
never found — it now checks `isRedex` at each descent point,
pinned by `toyRealStoreNested`.

**Preliminary assessment: can the reduction go through on this
model?** The model is now rich enough to *state* the reduction's
key lemmas — the semantics is concrete, traces contain only
serialized ciphertexts, the floor invariant holds for the
concrete semantics, and `CryptoCorrect` is expressible as a
predicate. What is still missing before the reduction itself:
(1) the real layer's invariant preservation (the ideal-layer
analogue is proved; `realStepFn_sound` now connects each real
step to `LIOReach`), (2) the ≍ relation and its hybrid argument
(Step 1) and step-metafunction indistinguishability (Step 3),
which need the probability machinery — Lemma B.6, Step 2's
deterministic core, is now proved for the low clause, with the
both-high clause corrected as above — and (3) the still-open
audit obstruction: a ppt adversary model, without which the
security definitions remain vacuous for real schemes (the
probability representation was fixed 2026-11-30 — see "Proof
status"). So: the first obstruction and the probability
representation are addressed, the deterministic core is now
in place, but the reduction itself is still several substantial
pieces away.

## Proof status: the theorems are false as stated (audit)

The sketch was an attempt to prove Theorems 5.3 and 5.4, and the
attempt ended in an audit, not a proof: the statements as defined
in `CTAGame.lean` are **false**, proved in Part 11 of that file
with no `sorry` and no extra assumptions (axioms `[propext]` only).
The paper's theorems are not impugned — they are about the real
Clio semantics, where `step` is the actual LIO/store semantics.
What is false is the sketch's formal statement of them, because
the sketch abstracts away exactly the content their proofs use.

**The counterexample** (`ctaSecurityTheorem_false`,
`leveragedForgeryTheorem_false`): a cryptosystem and a model over
it for which the hypothesis holds and the conclusion fails.
- `emptyCryptosystem` never generates keys, so the CPA and EUF-CMA
  experiments are the empty distribution, their advantages are the
  zero weight, and `CPA_secure` / `EUF_CMA_secure` hold — vacuously
  (`cpa_secure_empty`, `euf_cma_secure_empty`).
- `hostileModel`'s `step` returns the applied term itself as the
  interaction trace, its `lowEquiv` is trivially true, and its
  `freshHighValue` is always true — so the leaking adversary guesses
  the hidden bit perfectly and the forging adversary always
  "forges", both with advantage the constant weight `1`
  (`not_cta_secure_hostile`, `not_lf_secure_hostile`).

**Why the structural-reduction intuition fails.** The paper's proof
works because `step` is the real semantics: traces contain only
serialized, encrypted and signed bitstrings, low equivalence is
preserved by stepping, and the ≍ relation (Step 1) and the
step-metafunction indistinguishability (Step 3) are facts about
that semantics. In the sketch `ClioModel.step` is an arbitrary
function with no connection to the cryptosystem at all — it need
not encrypt, sign, or preserve anything. The model is too thin to
carry the reduction: the theorem's content was abstracted away
together with the semantics. No proof can exist until the model
says what `step` does.

**A second, independent obstruction: the probability representation
— FIXED 2026-11-30.** The original `Frac` admitted junk weights
with `den = 0`, and `⟨0, 0⟩` is `<` nothing, so `CompIndist` was
not even reflexive — a distribution could fail to be
indistinguishable from itself (`compIndist_not_refl`, now
removed). Consequence at the time: `CPA_secure` was unsatisfiable
for every scheme with non-empty key generation, proved for the
constant scheme (`not_cpa_secure_const`, now removed) — the one
scheme that *should* be CPA secure, since its ciphertext carries
no information at all. A junk-weight adversary made the advantage
the junk weight `⟨0, 0⟩`, which is negligible for no `c`. So the
hypothesis of Theorem 5.3 was unsatisfiable for non-degenerate
schemes even before the model-thinness issue. The two obstructions
were independent: fixing the fractions made constant encryption
CPA secure, but the leaking model still refutes the implication,
and constraining the model would not have fixed the fractions.

The fix (Parts 1–3 of `CTAGame.lean`): `Frac` is now a structure
carrying `0 < den` in the field `den_pos`, so a junk weight is
unrepresentable, not merely avoided; rational equality is the
cross-multiplication relation `≈`, and weight identities (total
weight of a distribution, distributivity, probability of a bind)
are stated up to `≈`; `Negligible` is bounded by `1 / (n+1)^c`
(`Frac.invSuccPow`), the `+1` keeping the denominator positive
at `n = 0`. `CompIndist` is now reflexive, symmetric, and
transitive (`compIndist_refl`, `compIndist_symm`,
`compIndist_trans`) — an equivalence relation on families of
distributions over `Bool`. Transitivity is the part that needs
real work: a triangle inequality for `absDiff`
(`Frac.absDiff_triangle`, proved by clearing denominators to the
integer triangle inequality) plus negligibility closed under
pointwise `≤` and under addition (`negligible_mono`,
`negligible_add`, via `Frac.add_invSuccPow_self_le` — two copies
of `1/(n+1)^(c+1)` fit under `1/(n+1)^c` once `n ≥ 1`). `bind`
preserves total weight 1 up to `≈`
(`Dist.totalWeight_bind_eq_one`); probability of a bind is proved
(`Dist.prob_bind`); and the constant scheme IS CPA secure
(`cpa_secure_const` — its encryption is constant, so the two
experiments are the same distribution and reflexivity closes it).
The two removed theorems were artifacts of the broken
representation and are false under the fix.

**A third point: the all-adversaries quantification is load-bearing
— the ppt strengthening, and the brute-force adversary.**
The sketch quantifies security over *all* adversaries (ppt is not
modelled), and that strengthening is load-bearing, not incidental.
Why: distributions are finite lists, so key generation has finite
support — the keyspace is finite. An adversary in the model is a
Lean function, so an unbounded adversary can enumerate every
possible key, try each until a decryption succeeds, and recover
the hidden bit. So `CPA_secure` over all adversaries is
unsatisfiable for every real scheme.

The shape of the damage: this does not make the implication
false, it makes it vacuous — if no real scheme satisfies the
hypothesis, "CPA-secure implies CTA-secure" holds for no
interesting reason. (The audit proved the leaking-model
obstruction as a theorem; the junk-`Frac` obstruction was
likewise proved as a theorem at the time, but has since been
fixed — see above; this one is flagged as an argument, not a
proved refutation.)

The way out, for when the theorem is restated for `lioModel`:
concrete bounds instead of the asymptotic statement — for every
adversary A, A's CTA advantage is at most the CPA advantage of an
explicitly constructed wrapper adversary B(A) plus the EUF-CMA
advantage of C(A). That is meaningful for all adversaries
including unbounded ones because it is structural, and the ppt
part becomes the observation that B and C just run A plus a bit
of extra work, so they are efficient whenever A is. This is
roughly how the Lean crypto frameworks handle it. The current
"secure implies secure" shape cannot survive the strengthening
and will need that restatement.

Note also that `Cryptosystem` has no correctness field (no
`dec ∘ enc = id`), so "a correct scheme" is not even expressible
in the sketch.

**What would have to change**, in order: (a) a sound probability
representation — **DONE 2026-11-30**: `Frac` now carries `0 < den`
in the type, weight identities are stated up to the
cross-multiplication relation `≈`, distributions carry a proved
total-weight-1 invariant for `pure`/`bind`, and `CompIndist`
reflexivity/symmetry/transitivity plus the probability-of-a-bind
lemma are proved (`compIndist_refl`, `compIndist_symm`,
`compIndist_trans`, `Dist.totalWeight_bind_eq_one`,
`Dist.prob_bind`); (b) a
model that says what `step` does — **now addressed for the
concrete model**: Part 12 provides the real LIO/store semantics
as `lioModel`, with `step = stepP`, traces built only from
`serialize` outputs, and the floor invariant proved for the
concrete semantics. The key lemmas *for* that semantics are now
proved in §13: `realStepFn_sound` and Lemma B.6
(low-equivalence preservation, low clause; both-high clause
corrected — see above). §14 adds real-layer invariant
preservation: `RealInv` (floor invariant on the configuration,
plus every `putBits` label in every history has integrity
implied by `max(P0)`) is preserved by one real step
(`realInv_realStepFn`), by running until low again
(`realInv_runUntilLow`), and by `j` low steps
(`realInv_stepPGo`, `realInv_stepP`) — the last two under a
validity hypothesis on the strategy (`StrategyValid`: the
strategy must preserve the history property, since an arbitrary
`S` could append a `putBits` with any label; the paper's
adversary interactions are likewise validity-constrained).
What is NOT claimed is any invariant about *deserialized*
values — for a general cryptosystem `deserialize` can return
arbitrary values, which is exactly EUF-CMA security, a
hypothesis of the reduction, not a theorem about `realStepFn`.
The restatement itself is now done (§15, 2026-11-30 — see below);
what remains under this heading is the hybrid argument (Step 1 —
the ≍ relation and the hybrid distributions are now defined in
§17, 2026-11-30; the telescoping fact is now proved in the
`q ≥ 1` form in §18, 2026-11-30, and the adjacent-gap fact is
still stated, not proved) and the step-metafunction
indistinguishability (Step 3); (c) a ppt adversary model, so the
quantifier matches the paper's — without it, any repaired
implication is vacuous for real schemes. Only once all three are
in place can the game-hopping argument itself be built.

**Update 2026-11-30: the main theorem restated for `lioModel`
(§15 of `CTAGame.lean`).** The target is now precise. `ctaBound_lio`
(stated, NOT proved) says: for every CTA adversary `A` against the
concrete model `lioModel` whose choices are low-equivalent, at
security parameter `n`,

    Adv_CTA(A) ≤ Σ_{i<q} Adv_CPA(B_i(A)) + Adv_EUF(C),

where `q = hybridCount` is the maximum number of (put, layer)
hybrid positions over the support of either trace distribution
(one hybrid step per encryption *layer* of each secret store,
because `serialize` layers encryption per confidentiality category),
`B_i(A)` is the CPA wrapper of §15.3, and the EUF term is the sum
over the protected principals `p ∈ ps` of the exhibited wrapper's
advantage `Adv_EUF(C(A, p))` (`eufWrapper`, §16.5; `ctaBound_lio`
is now defined in §16.6, the `∃ C` weakening gone — see below).
The paper states no numeric bound for Thm 5.3; this is the
quantitative form of its three-step proof, with the EUF term making
Step 3's "trace probabilities equal with all but negligible
probability" explicit (the forgery event is the only way the two
runs' trace probabilities can differ, given low equivalence).

The CPA wrapper **is defined** (`cpaWrapper`, §15.3), as a real
function: a trace-splice hybrid reduction. It generates a simulated
keystore at parameter `n`, runs `A` on its public keys, runs the
program twice (once per input) under `A`'s strategy, decrypts the
`i`-th secret encryption's two candidate plaintexts from the two
traces (possible because every key of the simulated keystore is
known to the wrapper — the challenge key is never embedded; the
challenge ciphertext is spliced into the hybrid trace by the
continuation, which re-encrypts it under the outer layers and runs
`A`'s guess). If the two runs misalign at position `i` it falls back
to a trivial adversary. The bound's truth relies on alignment
(Step 2: low-equivalent runs store the same keys and labels) and on
the wrapper's two messages having equal length. Both are now
addressed in §19 (2026-11-30; see below): alignment holds only
conditionally (the naive statement is false — a high labeled key
can differ across low-equivalent runs), and the length property is
the named hypothesis `CodecLength`, from which the wrapper's two
messages provably have equal length (`cpaWrapper_msgs_equalLength`).

The EUF wrapper **is now defined** (`eufWrapper`, §16.5,
2026-11-30): §16 closes all three §15.4 gaps. (1) The EUF game now
carries the challenge public key (`EUFAdversary` is
`PubKey → (Msg → Dist Signature) → Dist …`, `eufExperiment` passes
`pk`); the audit's `euf_cma_secure_empty` survives unchanged and
the refutations still prove. (2) The instrumented store layer
(§16.1–16.3) routes one principal's signing through an external
oracle (`catKeyP`, `serializeOracle`, `realStepFnI` / `stepPI`),
with one-step agreement (`realStepFnI_agree`) and whole-run
agreement (`stepPI_agree`, axioms `[propext, Quot.sound]`) when the
oracle is the keystore's own signing. (3) The oracle query log
origin-tags the program's signed messages (§16.3–16.4);
`extractForgery` scans traces for a `putBits` whose `p`-category
signature verifies under `pk` on a message never queried, and
`extractForgery_sound` (axioms `[propext]`) proves whatever it
returns satisfies the EUF win condition. The wrapper embeds the
challenge key as `p`'s entry (no private key) in a simulated
keystore, runs the program twice (once per input) under the
instrumented step, scans both traces, and returns the first forgery
found (or a deliberately losing answer). The asymmetry with `B`
remains instructive: a CPA challenge is a *ciphertext* (data,
spliceable into a trace), while an EUF challenge is a *key* (it
must be embedded in the signing machinery). `EUFWrapperFamily`
lost its `PubKey` parameter (the game now supplies `pk`), and the
bound's EUF term is now the explicit sum over `p ∈ ps` of the
exhibited wrapper's advantage — `ctaBound_lio` is defined in
§16.6, and the `∃ C` weakening is gone.

Two more honest caveats, both in the file. The wrappers take `n`
as an explicit parameter (families indexed by `n` — the CPA
adversary type carries no `n`, and the paper's adversaries are
non-uniform families anyway), so the step from the bound to the
asymptotic `CTA_secure` needs *diagonal* negligibility, which does
not follow from `CPA_secure` — controlling the diagonal is exactly
the ppt/uniformity hypothesis, still open. And §15.2 proves one
small lemma along the way: every trace in the support of either
CTA trace distribution has at most `hybridCount` hybrid positions
(`hybridPositions_le_hybridCount`, axioms `[propext, Quot.sound]`).

Still open after §16: the adjacent-hybrid gap bound (Step 1) —
§17 (2026-11-30) defines the ≍ relation (`hybridAdjacent`) and the
hybrid distributions `H_i` (`hybridTraceDist`, with `H_0` the `v0`
trace distribution by definition), and states the two facts the
argument needs. One of them is now proved: the telescoping bound
(`hybridTelescope_pos`, §18, 2026-11-30, axioms
`[propext, Quot.sound]`) says the CTA advantage is at most the sum
of the adjacent-hybrid gaps, in the exact form that plugs into
`ctaBound_lio`'s CPA sum — but only for `q = hybridCount ≥ 1`,
and under two weight hypotheses (the `v0` step distribution has
total weight `≈ 1`, and each of its outcomes — a trace
distribution — has total weight `≈ 1`). The proof is the
endpoint identity (`hybridGuessDist_last_prob`: at index `q` the
hybrid guess distribution is the `v1` experiment's, because every
hybrid position is out of range there — `nthHybridPosition_none_of_le`,
`hybridTrace_of_none`, `hybridStepDist_prob`, `hybridGuess_inner_prob`)
plus the triangle-inequality chain over the gaps
(`Frac.absDiff_chain_le_sum`). The `q = 0` case is NOT covered — and §22 (2026-12-01) shows it
cannot be covered in the exact form: the exact statement (the two
experiments agree exactly when there are no secret puts) is FALSE,
proved by a counterexample (`probB6_exact_false`, `[propext,
Quot.sound]`), so the telescope as stated is false at `q = 0`
(`hybridTelescope_false_toy`, `[propext, Quot.sound]`). What the
paper needs there is the negligible form (advantage negligible given
CPA security), stated (`probB6_negligible`) and NOT proved — its
proof is the main reduction (Lemma B.5 + Step 3), not a standalone
lemma. The weight hypotheses are the formal
counterpart of the paper's standing assumption that the games are
over genuine distributions: `Dist` does not enforce total weight 1,
and discharging them needs weight-preservation hypotheses on the
cryptosystem's algorithms and on the strategy `S`, which the
framework does not currently state. The other fact, the
adjacent-hybrid gap bound (`hybridGap_le_cpa`: gap ≤ Adv_CPA(B_i(A))),
is still stated, not proved — but the three obstructions §18 named
for it are now closed in §19 (2026-11-30), each as a proved theorem
where the framework allows it and as a precisely-scoped named
hypothesis where it does not. (1) Run alignment: the naive
statement ("the two runs store the same sequence of keys and
labels") is FALSE, and the counterexample is proved
(`runAlignment_counterexample`, axioms `[propext, Quot.sound]`):
a store key may be a high labeled string, whose contents can
differ across low-equivalent runs while only the type must agree —
so the paper's Step 2 key-equality claim rests on typing, which
the framework does not model. The conditional form is stated
exactly (`runAlignment`, a `def`: validity + ground-string keys +
skeleton-preserving strategy). Its lock-step induction is now
half built (§20, 2026-11-30): the piece §19.1 named as missing —
`findRedex` agreement on low-equivalent terms — is proved
(`findRedex_agree`, `[propext]`, via `isRedex_agree`, no axioms),
and the single-step alignment from a low configuration is proved
(`realStep_align_low`, `[propext, Classical.choice, Quot.sound]`),
by dispatching on the agreed redex shape into a store case
(`realStep_align_store`, `[propext, Quot.sound]`: key agreement via
`StepKeysAgree`, skeleton and store history extended by `serialize`
outcomes at the same version), a fetch case (`realStep_align_fetch`,
`[propext, Quot.sound]`: store-history and deserialize agreement via
`deserialize_agree_of_PutHistAgree`, `[propext, Quot.sound]`), and a
pure case (`realStep_align_pure`, `[propext, Classical.choice,
Quot.sound]`, via `lowEquiv_step`). Both hypotheses an earlier
version of the dispatch carried explicitly are now closed
(2026-12-01), and neither appears in `realStep_align_low`'s
statement any more. The pure-steps agreement is proved
(`pureStep_skip_agree`, `[propext, Quot.sound]`): a redex-shape
case analysis on the low-equivalence derivation, with the
conditional shapes factored into `pureStep_*` lemmas (app/lam and
ret via `termLowEquivC_isValue`; label/unlabel/lowerClearance/
toLabeled/comp via the equal labels and configuration labels;
if/bool by casing on the boolean). The fetch-key fact is closed
in its conditional form (`fetchKeys_agree_of_stepKeys`, `[propext,
Quot.sound]`): under `availLe ell.A ld.A` the two runs' fetch LIO
steps are both `.got`, and `StepKeysAgree` forces the keys equal
and ground; the dispatch now splits the fetch case on
`impDec ell.A ld.A` — false means both real steps are no-ops, so
no key equality is needed. The standalone claim (a fetch key is
always a ground string) is FALSE in general: under
`impDec = false` nothing constrains the key, and low equivalence
permits high labeled keys, as in `runAlignment_counterexample` —
so only the conditional form is a theorem. The step over `stepPGo`
is now done (§27, 2026-12-01): the full induction is proved in
conditional form (`runAlignment_cond`, `[propext, Classical.choice,
Quot.sound]`), over the `j` low steps with a two-form invariant
between them (`BoundaryAlign`): aligned, or post-reset waiting on
the pending `label` step. Low steps align lock-step
(`realStep_align_low`); a first step that raises the current label
runs a high excursion, aligned via the both-high clause
(`lowStep_aligned`, `[propext, Classical.choice, Quot.sound]`);
a pending `label` step either fires (landing aligned) or is stuck
on the compartment ordering (staying post-reset)
(`lowStep_postReset`, `[propext, Classical.choice, Quot.sound]`);
the invariant is preserved by any number of low steps
(`stepPGo_boundaryAlign`, `[propext, Classical.choice,
Quot.sound]`), via the `stepPGo` support lemmas
(`stepPGo_mem_bind`, `stepPGo_mem`, `[propext]`). The induction
also proves `PathClean` preservation under real steps and
excursions (`frStep_preserves_pathClean`,
`highFRExcursion_preserves_pathClean`, `[propext]`), the
`realStepFn` outcome bridge (`realStepFn_outcome`, `[propext]`),
and `runUntilLow` excursion extraction
(`runUntilLow_high_excursion`, `[propext, Classical.choice,
Quot.sound]`). The typing discipline `WellTyped`
(minimal: ground-string store/fetch keys, compartment ordering
`l1 ⊑ l2 ⊑ l3`) is preserved by `LIOStep` (`WellTyped_step`,
`[propext]`) and hence by `LIOReach` (`WellTyped_reach`,
`[propext]`), and every high excursion ends in a `reset`
(`highSteps_last_step`, `[propext, Quot.sound]`: only `reset`
lowers the current label, `lcur_lower_only_reset`, `[propext,
Quot.sound]`). The one-step both-high statement is FALSE even
for well-typed terms satisfying the ordering
(`reset_breaks_bothHigh_wellTyped`, `[propext, Quot.sound]`):
the old counterexample's compartment violated the ordering, the
new one's satisfies it (`p ⊑ p∧q ⊑ p∧q`), so typing alone
cannot repair the one-step lemma — the post-reset terms are
compared by the componentwise `termLowEquivC.label`, which has
no high-label exception. The true statement is two-step
(`reset_label_lowEquiv`, no axioms): the reset's target `l2` is
high (`reset_target_high`, no axioms: the reset premise with
high `lcur` forces high `l2`), so after the following `label`
step — which fires by the compartment invariant
(`WellTyped_comp_inv`) — the two runs' labeled values at `l2`
are low-equivalent iff the value types agree. §24.4 (2026-12-01)
formalises the provenance of the reset's saved labels. A
compartment-entries history over `LIOReach` (`CompEntry`,
`StepEntriesD`, `CompHist`, `compHist_of_reach`, `[propext]`)
records every `toLabeled` creation with the labels saved at
creation and whether creation ran at a low current label; every
compartment triple in a reachable term was either in the starting
term or was created along the run (`compHist_covers`,
`[propext]`), and a reset redex with a low saved current label,
whose triple was not in the starting term, was created during a
low phase (`resetSaved_createdLow`, `[propext, Quot.sound]`).
The extraction is stated over `DirectStep`, not `LIOStep`: the
`LIOStep` version's `ctx` constructor puts `plug E t` in its
indices, and `cases` on a derivation for a non-`ctx` step then
fails (dependent elimination cannot solve
`.toLabeled ... = plug E t` — satisfiable with `E = .hole`, so
not refutable); over `DirectStep` there is no context
constructor, so `cases` discharges mismatches by no-confusion,
and the history stores each step's direct step explicitly via
`step_decomp` (`stepEntriesD_total` and
`stepEntriesD_functional`, no axioms). Low-equivalent terms have
equal compartment-triple lists
(`compTriples_of_termLowEquivC`, `[propext]`), every triple in a
well-typed term satisfies the ordering (`compTriples_ordered`,
`[propext]`), and a step at a high current label preserves
low-triple membership (`lowCompTriples_step_of_high`, `[propext,
Quot.sound]`; ideal-step form `lowCompTriples_idealStep`,
`[propext, Quot.sound]`), so the final reset of a high excursion
draws its triple from the excursion-start term's low triples
(`resetTriple_of_highSteps`, `[propext, Quot.sound]`), and two
excursions from low-equivalent terms draw from the SAME pool
(`resetTriple_sharedPool`, `[propext, Quot.sound]`) — but they
need not reset the same compartment: two different low-created
compartments can share a triple, and high control flow can steer
the runs into different compartments. That same-entry claim is
now proved (§25, 2026-12-01). The stack discipline
(`descent_lowPath`, `[propext, Classical.choice, Quot.sound]`)
says a findRedex-driven step at a path-clean term either preserves
the low compartment path (and stays path-clean), or was a low
reset (its triple is the last element of the old low path), or
leaves a term with no redex — with the second case generalised so
a *high* reset is covered too (the old redex has no low triples,
not necessarily no triples). From it, one step at a high current
label (`stack_oneStep`, `[propext, Classical.choice,
Quot.sound]`) either preserves the low path, or is a low reset,
or gets stuck; a step from high to low is necessarily a low reset
(`frStep_high_to_low_is_reset`, `[propext, Quot.sound]`); so a
high excursion ends by resetting the compartment whose triple is
the last element of its (preserved) low path
(`highFRExcursion_reset`, `[propext, Classical.choice,
Quot.sound]`), and two excursions from starts with equal low
paths reset the *same* compartment and restore the same saved
labels (`sameEntry_highFR`, `[propext, Classical.choice,
Quot.sound]`). For context agreement, the low-frame form is
proved (`ctxAgree_lowFrames`, `[propext, Classical.choice,
Quot.sound]`): the final reset contexts agree on their
low-filtered compartment frames, via `highFRExcursion_reset_ctx`
(`[propext, Classical.choice, Quot.sound]`); and same-depth
prefixes of low-equivalent composed contexts are low-equivalent
(`ctxLowEquivC_prefix`, `[propext, Quot.sound]`). The full
`ctxLowEquivC` form of the final reset contexts
(`ctxAgree_highFR`, `[propext, Classical.choice, Quot.sound]`)
is now proved too (§26, 2026-12-01): the context-tracking form
of the stack discipline. The route: split a redex context at its
innermost low compartment frame (`splitAtLastLow`; the split
preserves `ctxLowEquivC` on the outer parts,
`splitAtLastLow_ctxLowEquivC`, `[propext]`); the low-path
equation forces each excursion's start into one of two shapes —
the redex is the last low triple, or it is the innermost low
frame of the redex context (`lowPath_split`, `[propext,
Classical.choice, Quot.sound]`); stepping inside the context
below the innermost low frame keeps the redex context of the
form `ECtx.comp E_out E_mid` with `E_mid` still hole or
`compC`-headed, or leaves a term with no redex
(`findRedex_plug_outer`, `[propext, Classical.choice,
Quot.sound]`); so through a high excursion the context above the
innermost low compartment is invariant — the final reset context
is the start's outer part (`ctxTrack_excursion`, `[propext,
Classical.choice, Quot.sound]`). The two runs cannot be in
different shapes (their filtered frame lists would have different
lengths, against `ctxLowEquivC_compFrames`), so the final
contexts are low-equivalent in both shapes.
What the history does discharge is the no-reset condition of
`lowEquiv_step_bothHigh`: one excursion step from a high config
in a well-typed term either stays both-high or is a reset
restoring a low saved label (`lioStep_bothHigh_one`, `[propext,
Classical.choice, Quot.sound]`; the reset dichotomy
`directStep_reset_bothHigh_or_low`, `[propext,
Classical.choice, Quot.sound]` — highness of the source is not
even needed), so two steps from low-equivalent configs in
well-typed terms either land low-equivalent or at least one is a
reset restoring a low saved label (`lioStep_bothHigh`,
`[propext, Classical.choice, Quot.sound]`). And under the stated
same-entry hypothesis the post-reset+`label` configs are
low-equivalent (`resetSaved_agree_of_sameEntry`, no axioms,
modulo `¬ confLe l2.C ell.C` and the type-tag hypothesis) — and
that hypothesis is now discharged by `sameEntry_highFR` above
(the two excursions reset the same triple) together with the
context agreement `ctxAgree_highFR` (§26). The two are packaged
as `bothHigh_clause_final` (`[propext, Classical.choice,
Quot.sound]`): the both-high clause of `runAlignment` in its
final form, modulo the two hypotheses above and the value-form
(the done-terms are `.val w1`, `.val w2` — the done-values are
`Term`s, `resetSaved_agree_of_sameEntry`'s are `Val`s, and the
bridge is the `label` step, which also needs the compartment
ordering `labelLe l1 l2`, `labelLe l2 l3`). The `runAlignment` induction itself is therefore done, but only
in the conditional form `runAlignment_cond`: the two obligations
above are carried as explicit hypotheses, not discharged. The
type-tag, the value-form, and the high-target hypothesis for the
reset compartment are packaged as `BothHighHyps` (a `Prop`-valued
`def`: for any two reset redexes with agreeing contexts, the
done-terms are `.val`s, their types agree, and the target label
is high); the compartment ordering is cased on at the pending
`label` step (fire or stay post-reset), and the assumption that
every low step lands low again is packaged as `ExcursionsReturn`
(the paper's assumption that programs always take `j` low steps).
The minimal `WellTyped` carries no types, so discharging
`BothHighHyps` still needs a typed judgment with subject
reduction. The §19 `runAlignment` `def` as stated — its three
hypotheses alone — is therefore NOT proved; `runAlignment_cond`
is the theorem, and it additionally assumes crypto/codec
correctness, `StepKeysAgree`, a put-preserving strategy
(`StrategyPutPreserving`; `StrategySkeletonPreserving` is §19's
stated hypothesis and is carried but unused by the proof), a low
starting label, and a compartment-free program body.
`realStepFn_store_low`
(`[propext, Classical.choice, Quot.sound]`) still stands as the
high-step fact: a real step only appends to the trace when the
current label is low — the paper's "high steps do not change the
versions, stores, or interactions" (Lemma B.6 proof). (2) Codec length: the length
property is the named hypothesis `CodecLength` (encryption length
by plaintext length; encoding length by value types and version;
bundle length by message length and signature count — none of it
follows from `CryptoCorrect`). From it, the layer inputs have
equal length (`layerInput_len_eq`, `[propext, Quot.sound]`) and the
wrapper's two messages have equal length
(`cpaWrapper_msgs_equalLength`, `[propext, Quot.sound]`), conditional
on the packaged hypothesis `AlignedPut` at the target put — whose
discharge still needs the full run alignment, though its store
half (the per-key `serialize`-outcome invariant `PutHistAgree`) is
now maintained by the store case of the single-step alignment
(`realStep_align_store`). (3) Granularity: the wrapper at a (put, layer) position
distinguishes `H_i` from the next *put boundary*, not in general
from `H_{i+1}` — a trace entry carries a whole layered ciphertext,
so switching hybrid position `i` switches the whole put containing
it. The identification is proved in range
(`hybridGap_le_boundaryGap`, `[propext, Quot.sound]`): a within-put
gap is `0`, a put-boundary gap *is* the boundary gap
(`boundaryGap`, via `hybridGuessDist_eq_boundaryGuessDist`,
`[propext, Quot.sound]`), when the put index of the position is
constant across the runs — which alignment fixes
(`putIndex_const_of_aligned`, `[propext]`), since the put index
depends only on the secret-put skeleton
(`putIndexOf_eq_of_skel_eq`, `[propext]`). The last gap (`i = q − 1`,
out of range) is NOT covered: identifying the `R1`-fallback hybrid
with the boundary splice needs the probabilistic part of Lemma B.6 —
and §22 (2026-12-01) shows the exact identification fails for the
same reason as the `q = 0` case (readable puts can carry differing
high-labelled sub-values, so the readable parts agree only up to
CPA-indistinguishability, not exactly). §28 (2026-12-01) proves the gap bound in its closest provable form,
and pins down precisely why the full distributional identification
is not provable. Theorem A
(`cpaExperiment_prob_eq_spliceGuessDist_prob`, `[propext,
Quot.sound]`): the wrapper's CPA experiment has the same guess
probability as a bridge experiment (`spliceGuessDist`) that samples
identically but splices the challenge inline — exact plumbing, no
alignment or weight hypothesis (the only difference is the dummy
fallback, and both sides of it have probability `0`,
`Dist.prob_bind_pure_false`, no axioms). The in-range bound
(`hybridGap_le_cpa_in_range`, `[propext, Quot.sound]`): for
`1 ≤ i`, with the put index of position `i` constantly `p` and of
`i + 1` constantly `p` or `p + 1` (`PutIndexConst`), the runs
skeleton-aligned (`RunsAligned`), and the re-keying hypothesis
`EncKeyIndep`, the `i`-th gap is at most the wrapper's CPA advantage
— via `hybridGap_le_boundaryGap` plus Theorem A plus `EncKeyIndep`.
The alignment hypotheses are discharged from `runAlignment_cond`:
`runsAligned_of_runAlignment` (`[propext, Classical.choice,
Quot.sound]`) turns the §27 hypotheses into `RunsAligned`, and
`putIndexConst_of_runsAligned` (`[propext]`) turns `RunsAligned`
plus an existence hypothesis (some sampled trace has an `i`-th
secret position) into `PutIndexConst`, per position — with one
uniformity gap left: the existence hypothesis must give the same
`p` for all choices, so a global `PutIndexConst` still needs the
adversary's choices to share the put-index shape at position `i`.
The re-keying hypothesis `EncKeyIndep` is the precise obstruction,
and it is NOT provable in this framework: the layer key for put
`p`'s label is shared across all puts with that label, so the
wrapper's spliced trace encrypts put `p` under a fresh challenge
key while the other puts with that label stay under the keystore's
layer key, whereas the boundary trace encrypts them all under the
same key — an unbounded distinguisher detects this (it knows the
layer public key and the layer input, so for ElGamal it recovers
`r = dlog (g ^ r)` and checks consistency with the known layer
key). In the ppt setting the identification would hold up to a
DDH-type advantage, but this framework quantifies over all
adversaries and has no ppt model, so the identification is false
as stated for unbounded continuations. `EncKeyIndep` is
satisfiable (for the toy cryptosystem the layer key is irrelevant,
so the re-keyed and original traces coincide), but it is a
key-privacy (IK-CPA) condition, not implied by CPA security.
§29 (2026-12-01) attempts the embedding fix proposed at the end
of §28 and finds it obstructed — a precise negative result, proved,
not a gap. The embedding design (Design A) replaces the target
principal `q`'s public key in the simulated keystore by the
challenge key while keeping the simulated private key. But a
keystore entry is shared by the confidentiality and integrity
layers, and `CryptoCorrect` only constrains genuine key pairs, so
the embedded entry is a non-genuine pair and a key-sensitive
cryptosystem breaks the round trip under it. The witness is
`keySensitiveCrypto` (over the toy codec), proved correct
(`keySensitiveCrypto_correct`, `[propext]`): `gen n` produces
`(n, n)` so `KeyPair pk sk ↔ pk = sk`; encryption shifts the
payload version up by the public key and decryption shifts it down
by the private key; signing tags with the private key and
verification checks the tag. The packaged obstruction
(`embedObstruction`, `[propext]`) shows the round trip under the
genuine keystore `[("q", (5, some 5))]` succeeds and under the
embedded keystore `[("q", (3, some 5))]` fails, in both layers:
confidentiality (`embedBreaksConf` vs `genuineRoundTripConf` — the
version is shifted up by 3 and down by 5, so the decoded version 0
fails the replay check `1 ≤ 0`) and integrity (`embedBreaksInt` vs
`genuineRoundTripInt` — the signature `"5"` is verified against
public key 3). Hence the distributional identification does not
follow from embedding alone, `hybridGap_le_cpa_in_range` keeps
`EncKeyIndep`, and the old theorem is not superseded. The
obstruction is about the general statement (it must hold for every
correct cryptosystem); it does not say embedding fails for every
cryptosystem (for the toy cryptosystem it works), and it leaves open
the re-encryption design (Design B'): run under the fully-known
simulated keystore and re-encrypt in the continuation, so the
program never sees a mismatched keystore. The stated
`hybridGap_le_cpa` def is therefore NOT proved: it quantifies over
all `i < hybridCount` (including `0` and the last gap `q − 1`) with
no re-keying hypothesis; the `i = 0` case needs a marginalisation
argument and the last gap needs `probB6_negligible`.

§30 (2026-12-01) builds the re-encryption design (Design B') and
determines precisely what it does and does not achieve. The wrapper
`cpaWrapperB` runs the program under the fully-known simulated
keystore (genuine key pairs only, so the store-layer round trip is
intact, unlike Design A) and, in the continuation, re-encrypts the
hybrid trace under the challenge key: every layer whose resolving
principal is the target layer's principal `q*` — resolved by
`catKeyPr`/`catKeysPr`, the principal-tagged form of `catKey`/
`catKeys` (`catKeysPr_map_snd`, `[propext, Quot.sound]`) — is
decrypted with the known keystore keys and re-encrypted under `pk`
(`rekeyMsg`, `rekeyTrace`), and put `p`'s own layer is the
challenge ciphertext under the re-keyed outer layers
(`spliceTracesB`). One limitation, stated in the §30 header: layers
are identified by resolving principal, so if two principals shared
one key pair, the other's layers would not be re-keyed. The key
distributional lemma (`rekeyMsg_distrib`, `[propext,
Quot.sound]`) says re-encrypting a genuine layered ciphertext is a
fresh layered encryption under the re-keyed list (distributionally
transparent — the only change is the key), and `rekeyMsg_correct`
(`[propext, Quot.sound]`) says it preserves the plaintext
(decrypting under the re-keyed list with the genuine challenge pair
recovers the message). Theorem A'
(`cpaExperiment_prob_eq_spliceGuessDistB_prob`, `[propext,
Quot.sound]`) is the exact plumbing: the wrapper-B' experiment has
the same guess probability as the bridge experiment
`spliceGuessDistB`. The in-range bound
(`hybridGap_le_cpa_in_range_B`, `[propext, Quot.sound]`) says: for
`1 ≤ i`, under `PutIndexConst`, `RunsAligned`, and the new
re-keying hypothesis `EncKeyReind`, the `i`-th gap is at most the
CPA advantage of `cpaWrapperB` — `EncKeyIndep` is NOT assumed. But
`EncKeyReind` is still a hypothesis, NOT proved, and NOT provable
in this framework: the re-encryption removes the mixed-key
correlation but not the key identity — the boundary trace's layers
are under the keystore key `pk*`, which the distinguisher knows
(it received `pub P`), while the wrapper's layers are under the
fresh challenge key `pk`, and an unbounded distinguisher detects
this by a support-membership test (it knows the plaintexts, so it
computes `encLayers` under the known public keys and checks whether
the observed ciphertext is among the outcomes — no discrete
logarithm, no private key needed). So Design B' restates the
re-keying hypothesis in its pure key-privacy (IK-CPA) form on a
uniformly re-keyed trace; it does not remove it, and
`hybridGap_le_cpa_in_range` (§28) is NOT superseded. The honest
discharge of `EncKeyReind` needs the ppt model. Remaining for the
assembly: `cpaWrapperB_msgs_equalLength` (the same proof as
`cpaWrapper_msgs_equalLength`, since B' returns the same two layer
inputs) and swapping `ctaBound_lio` to the B' wrapper.

§31 (2026-12-01) is Step 3, the simulation argument — and its
headline is a proved obstruction in the style of §29. Extraction
completeness, open since §16.4, is now proved: `HasForgery` is the
trace-level forgery predicate (the mirror image of
`extractForgeryGo`'s scan), and the scan finds a forgery iff the
trace contains one (`extractForgeryGo_complete` /
`extractForgeryGo_returns_forgery` / `extractForgeryGo_iff`, all
`[propext]`), likewise for the multi-trace scan and for
`extractForgery` itself (`extractForgery_isSome_iff`, `[propext]`),
with a Bool version for probability statements
(`hasForgeryBool_eq_true_iff`, `[propext]`). The genuine-oracle
simulation relation is also proved: with a genuine keystore and
the oracle equal to the keystore's own signing for `p`, the
instrumented run projects to the real run
(`genuineSim_traces_agree`, a restating of `stepPI_agree`,
`[propext, Quot.sound]`), and extraction succeeds on an
instrumented outcome exactly when the outcome's trace support
contains a forgery against that outcome's query log
(`genuineSim_extraction_exact`, `[propext, Quot.sound]`, via
`Dist.prob_congr`). But the wrapper's OWN simulation is vacuous
as defined, proved: the simulated keystore maps `p` to
`(pk, none)`, and `catKeyP` only resolves principals that have a
private key, so `p` never appears in `catKeysP`
(`catKeysP_no_p_of_no_priv`, `[propext, Quot.sound]`), `firstPSig`
is always `none`, `extractForgery` always returns `none`, the
wrapper always falls through to its deliberately-losing dummy
answer (`eufWrapper_always_loses`, `[propext, Quot.sound]`), and
its EUF advantage is exactly `0` (`eufWrapper_advantage_zero`,
`[propext, Quot.sound]`). The §16 header's claim that honest
signing for `p` can only go through the oracle is false as
implemented: with `p` absent from `catKeysP`, the oracle is never
invoked at all. The simulation relation `SimCoversForgers`
(§31.3, stated not proved) is therefore FALSE as stated for the
current wrapper — its right-hand side is `0`
(`simExtractSuccessProb_zero`, `[propext, Quot.sound]`) while the
left-hand side is positive in general (the toy witness
`toy_extractForgeryGo_succeeds`, `[propext]`, shows extraction can
succeed on a genuine trace). Two gaps stand between it and a
proof: (a) the routing fix — resolve oracle routing by "the first
principal that has a key or is `p`" (§32's burden, contained to
§16); (b) the confidentiality-layer tracking, which needs the
CPA/re-keying argument or the ppt model, as for the hybrid-gap
identification.

§32 (2026-12-01) fixes the Step 3 routing vacuity (gap (a) of
§31.3). A clause now resolves to the first principal that has a
private key OR is the target `p`: `catKeyPO`/`catKeysPO`
return `(Principal × PubKey × Option PrivKey)` entries, with
`none` meaning oracle-routed (only ever for `p`,
`catKeyPO_none_target`); the oracle-routed signing
(`signLayersOracle`), the query log (`oracleQueried`), and the
extraction scan (`firstPSig`) all run over the new list. When
`p` has a private key the new list is the old one with keys
wrapped in `some` (`catKeysPO_eq_catKeysP_of_has_priv`,
`[propext]`), so the agreement theorems
(`signLayersOracle_agree` [no axioms],
`signForLabelOracle_agree` and `serializeOracle_agree`
`[propext, Quot.sound]`, `realStepFnI_agree`, `stepPI_agree`)
survive unchanged in statement. One subtlety the §31 sketch did
not spell out: `serializeOracle` now emits a longer signature
list than plain `deserialize`'s positional check expects, so the
instrumented fetch deserializes through `deserializeOracle`
(verifying against the routing keys, `verifyForLabelPO`), and
the round trip is proved
(`deserializeOracle_serializeOracle`, `[propext, Quot.sound]`,
via `verifyLayersPk_signLayersOracle`, `[propext, Quot.sound]`);
under a genuine keystore the two deserializers agree
(`deserializeOracle_of_has_priv`, `[propext, Quot.sound]`).
The fix is live at every level: `p` resolves under the
challenge embedding (`catKeysPO_mem_p_embedded`, `[propext,
Quot.sound]`), a `p`-integrity store logs its message
(`oracleQueried_logs_p`, `[propext]`), and the keyless toy
witness now extracts
(`toy_extractForgeryGo_succeeds_keyless`, `[propext]`, by `rfl`).
The §31.2 vacuity theorems (`firstPSig_none_of_no_priv`,
`extractForgeryGo_none_of_no_priv`,
`extractForgery_none_of_no_priv`, `eufWrapper_always_loses`,
`eufWrapper_advantage_zero`, `simExtractSuccessProb_zero`) are
REMOVED — their statements are false under the fixed routing.
For the simulation relation, extraction success on the simulated
run IS support forgery as a probability
(`simExtractSuccessProb_eq_supportForgeryProb`, `[propext,
Quot.sound]`, from `genuineSim_extraction_exact`), so
`SimCoversForgers` follows from exactly the one named hypothesis
`LayerTrackingForgers` (`simCoversForgers_of_layerTracking`,
`[propext, Quot.sound]`). Gap (b) — the confidentiality-layer
tracking — still needs the CPA/re-keying argument or the ppt
model.

§33 (2026-12-01) assembles the bound (Step 5) in conditional form.
`ctaBound_lio_B` is the `ctaBound_lio` statement with the B'
wrapper (`cpaWrapperB`, §30) in the CPA sum, as a `def` whose
antecedents are the exact hypothesis list; `ctaBound_lio_B_proof`
(`[propext, Quot.sound]`) proves it from the telescope (§18), the
per-gap bounds (§30 in-range, plus the two boundary gaps as a
named hypothesis `BoundaryGapsLeCPA_B`), and nonnegativity of the
EUF sum. The in-range constancy is packaged as `GapConstInRange`
(dischargeable per position from `RunsAligned` via
`putIndexConst_of_runsAligned`, modulo the uniformity gap). The
B' wrapper's two messages have equal length
(`cpaWrapperB_msgs_equalLength`, `[propext, Quot.sound]`, under
`CodecLength` and the same `AlignedPut` hypothesis as §19.2) —
not consumed by the bound, but needed for the asymptotic step, so
the wrapper is a legitimate CPA adversary. The Step 3 finding:
the assembled bound does NOT take `LayerTrackingForgers` as a
hypothesis — the EUF sum is a sum of probabilities, hence
nonnegative, so the bound follows from the CPA sum alone, and
the telescope's last-hybrid identification
(`hybridGuessDist_last_prob`) is exact, so the paper's Step 3
gap between hybrid and real distributions is already 0 in this
framework. `LayerTrackingForgers` remains open but is not a
hypothesis of the assembled bound; it would become load-bearing
only if the last gap were bounded by the EUF sum instead of by
CPA. The exact hypothesis list: validity (carried, not
consumed), `1 ≤ hybridCount` (`q = 0` excluded), the telescope's
total-weight hypotheses, `RunsAligned`, `GapConstInRange`,
`EncKeyReind`, `BoundaryGapsLeCPA_B`. Supporting plumbing:
`Frac.zero_le`, `Frac.sum_le_sum`, `Frac.zero_le_sum`,
`mem_range_lt` (core Lean 4.10 has no `List.mem_range`).

§34 (2026-12-01) takes the asymptotic step (Step 6) in conditional
form. The ppt model is a marker, stated honestly: there is no
runtime model in this framework (Lean functions have no observable
running time), so no observable bound can define ppt-ness, and
`PPTCPAFamily` / `PPTEUFFamily` have body `True` as placeholders
for an external runtime-model judgment. `CPA_secure_ppt` /
`EUF_secure_ppt` state the natural "the schemes are secure against
ppt adversaries" — but the final theorem does NOT take them as
hypotheses: with a trivial marker they would range over all
families including unbounded ones, which is false for real schemes
and would make the theorem vacuous. The operative hypotheses are
the specific diagonal ones: `UniformDiagonalCPA_B` (the B'
wrapper's advantage is negligible with a threshold uniform over
the gap index `i` — the uniformity is essential, since the number
of gaps grows with `n`), `DiagonalEUF` (per-`p` negligibility of
the EUF wrapper; no uniformity needed, `ps` is finite),
`PolyHybridCount` (the hybrid count is polynomially bounded), and
`CTAExperimentsTotalWeight` (both experiments have total weight 1
at every `n`). The §33 bundle is packaged uniformly over `n` as
`BoundHypothesesUniform`. The proof: the bound-to-negligibility
transfer (`ctaAdvantage_negligible`, `[propext, Classical.choice,
Quot.sound]`, from the diagonal sum lemma `negligible_sum_poly`
and the finite-sum lemma `negligible_sum_list`), then
negligibility of the advantage to `CompIndist`
(`compIndist_of_advantage_negligible`, same axioms, via the
total-variation bound `Dist.absDiff_prob_bind_le`). The TV lemma
is genuinely needed: `CompIndist` quantifies over ALL
distinguishers, including ones whose outputs have total weight ≠
1, so the naive bound is false for arbitrary `D` (counterexample:
`X = pure true`, `Y = pure false`, `D true = [(true, 2)]` gives
`|P−Q| = 2 > 1`); the provable form carries the constant factor
`P(D true) + P(D false)`, fixed for the given `D`. Supporting
plumbing: `Frac.absDiff_le_iff`, `Frac.add_sub_cancel_of_le`,
`Frac.add_le_add_cancel_right`, `Frac.mul_eq_add_mul_sub_of_le`,
`Frac.absDiff_add_mul_le`, `Dist.prob_not_add`,
`Dist.prob_bind_bool`, `Frac.mul_le_mul_left/right`,
`Frac.sum_range_const`, `Frac.mul_nat_invSuccPow`,
`Frac.invSuccPow_succ_lt`, `negligible_mul_const`
(`set` and `List.Sublist` are not available in plain Lean 4.10.0
core, so the proofs avoid them). `ctaSecure_conditional` is the
conditional `CTA_secure` statement and
`cta_secure_conditional_proof` (`[propext, Classical.choice,
Quot.sound]`) proves it; `CTA_secure_of_uniform` gives the full
`CTA_secure` from the uniform hypothesis package
`CTAUniformHypotheses` (same axioms). Thm 5.4 in asymptotic form
is NOT proved: its reduction is not built — no lemma links the LF
experiment's `freshHighValue` probability to `eufWrapper`
advantage.

§22 (2026-12-01) settles the probabilistic part of Lemma B.6 in
the only form the framework admits. The counterexample is
concrete: one principal `p`, the toy cryptosystem (identity
encryption), inputs `"a"` vs `"b"` wrapped in a high label `lh`
(`⟨[["q"]], [], []⟩`, so the choice is valid —
`b6Counter_valid`, `[propext, Quot.sound]`), a program that
re-labels the input at `ℓ` and stores it under key `"k"`. The put
is readable (`hybridCount = 0`, `b6Counter_count`, `[propext,
Quot.sound]`), and the distinguisher that checks the trace for
`"a"` wins with probability 1 (`b6Counter_advantage`, `[propext,
Quot.sound]`): advantage `1`, telescope sum `0`. The 6-step run
is verified in two 3-step chunks (`b6Step3A`/`b6Step3B`,
`b6Step6A`/`b6Step6B`, no axioms) and the trace distributions
(`b6TraceF`/`b6TraceT`, `[propext, Quot.sound]`), because a direct
6-step kernel computation exceeds the heartbeat/memory budget in
this environment; the glue is a left unit law for the
do-notation bind (`Dist.bind_pure_left`, `[propext,
Quot.sound]`), which the file previously lacked. The positive
distributional content the deterministic part does give is the
erasure lemma (`valLowEquivC_erase`, `[propext, Quot.sound]`):
low-equivalent values have the same low erasure — the two runs
agree after erasing high-labelled sub-values, even though the
trace carries the unerased values, which is exactly why exact
agreement fails. A second, independent finding — now resolved:
`RealInt.isSecret` used to test the opposite implication from the
paper's low/readable (`isSecret_direction_divergence` and
`isSecret_direction_divergence'`, `[propext, Quot.sound]`, kept as
the historical record of the label pairs on which the two
implications disagree); `isSecret` has now been flipped to the
paper's direction, secret iff `¬ confLe l.C ell.C`
(`isSecret_iff_not_confLe` and `not_isSecret_iff_confLe`, both
`[propext, Quot.sound]`), with `secretPuts`, `hybridPositions`,
`hybridCount`, `traceSkel`, `TracesAligned` and everything
downstream (§17–§19, including `hybridTelescope_pos`,
`hybridGap_le_boundaryGap`, `cpaWrapper_msgs_equalLength`,
`runAlignment_counterexample`, `traceSkel_of_PutHistAgree`,
all re-verified with unchanged axiom lists) repaired. The flip
removes the `hybridCount` under-counting, but the exact form is
still false for the first reason above. The paper's B.6 proof is caught
between its two low-equivalence rules: the printed rule (syntactic
value equality for readable labels) would make the exact form
true but breaks lock-step preservation, while the corrected rule
preserves lock-step but breaks exact distributional agreement —
so the negligible form is the only consistent reading, and it
needs CPA security, i.e. Step 3's machinery, not just B.6.
Also still open: the negligible form of Lemma B.6
(`probB6_negligible`, stated not proved); step-metafunction
indistinguishability (Step 3) — extraction completeness is proved
(§31.1) and the genuine-oracle simulation relation is proved
(§31.3), the routing gap is closed (§32), and the
simulated-keystore relation (`SimCoversForgers`, §31.3) now
follows from exactly the one named hypothesis
`LayerTrackingForgers` (`simCoversForgers_of_layerTracking`,
§32.2), with the confidentiality-layer tracking (CPA/re-keying
or the ppt model) still to discharge; and the discharge of
`AlignedPut`. `runAlignment` itself is discharged (§28,
`runsAligned_of_runAlignment`), and `PutIndexConst` per position
(§28, `putIndexConst_of_runsAligned`, modulo the uniformity gap
above). The bound itself is now assembled in conditional form
(§33, `ctaBound_lio_B`) and the asymptotic statement is proved in
conditional form (§34, `ctaSecure_conditional`,
`CTA_secure_of_uniform`); what remains for the unconditional bound
is the two boundary gaps, the `q = 0` case, discharging
`EncKeyReind`, and discharging the diagonal hypotheses from
`CPA_secure_ppt` / `EUF_secure_ppt` (the ppt-closure properties,
which need a real runtime model).

## Two small notes on the statements

While formalising, two small points in the appendix statements
came up — both minor, both with the paper's intended reading
proved alongside. They are recorded here for precision, not as
objections: the chapter's arguments all go through under the
readings the paper evidently intends.

### (1) Lemma B.9 — strictness is up to logical equivalence

App. B.4 states that after j low steps, the probability that
`I(PC(c)) ⋨I I(Start(P0))` is 0, where App. A.1 defines
`I ⋨I I′ ⟺ I ⊑I I′ ∧ I ≠ I′` with formulas as CNF lists.
Read literally, with `≠` as syntactic list inequality, that is
slightly too strong. A one-step trace shows it: take P0 with
principals p and q, both with private keys, so
`I(Start(P0)) = p ∧ q = [["p"],["q"]]`. Unlabel a value labeled
with the starting label itself — legal, since the join stays
below the clearance — and the new current integrity is
`(p ∧ q) ∨ (p ∧ q) = [[p,p],[p,q],[q,p],[q,q]]` (pairwise
clause union), which is *syntactically* a different list
(`decide`-checked) but semantically just `p ∧ q` — so it
counts as strictly more trustworthy than the starting
integrity under the literal reading. That trace is recorded
in the file as `starting_label_floor_syn_false`.

The lemma holds under the reading the paper evidently intends
— formulas compared up to logical equivalence (equivalently,
canonical CNF) — proved as `starting_label_floor`, where the
strict order is `strictImp A B := imp A B ∧ ¬ imp B A`. The
paper never states which equality ⋨ uses; its proof sketch
("in Unlabel, the current label is joined with the level of
the labeled value, so the flows relation … is preserved")
implicitly assumes the equivalence reading. Nothing in the
chapter's argument depends on the syntactic reading.

### (2) Start(P) ⊑ Clr(P) needs a private key in the keystore

All three components of `Start(P) ⊑ Clr(P)` reduce to
`max(P) ⇒ min(P)`, which holds iff P contains a private-key
principal (that principal witnesses `max ⇒ q ⇒ min`) and
fails for a keystore with no private keys at all (`max = ⊤`,
`min = p`). It is proved as `start_le_clearance` under the
hypothesis `∃ q, q ∈ privPrins P`, and
`start_not_le_clearance_of_no_priv` shows the hypothesis is
necessary: without any private key the starting configuration
would not even satisfy `lcur ⊑ lclr`. The paper never states
this side condition, but in its games the keystore always
contains freshly generated private keys, so it never bites
there — it is just an unstated side condition, made explicit
here.

## Checking it

Install Lean 4.10.0 (e.g. via [elan](https://lean-lang.org/)), then
from this directory:

```sh
lean Clio.lean     # exits 0, no errors
lean CTAGame.lean  # exits 0, no errors (Parts 1–3 prove the
                   # probability plumbing; Parts 4–10 are definitions
                   # only; Part 11 is the audit's proved refutation
                   # theorems plus the repaired positive results)
```

There is no `sorry` anywhere. Axioms, checked with
`#print axioms <theorem>`:

- `starting_label_floor`, `starting_label_floor_syn_false`,
  `start_le_clearance`, `start_not_le_clearance_of_no_priv`,
  `no_forged_store`, `max_not_imp_outside`, `inv_reachable`:
  `[propext, Quot.sound]` — no `Classical.choice`: everything
  is proved constructively. (`Quot.sound`/`propext` come from
  core `List` lemmas such as `List.all_eq_true` and from the
  `Bool`-equality lemmas used for formula evaluation.)
- `deserialize_serialize`, `decFor_encFor`: no axioms.
- `verifyFor_signFor`: `[propext]`.
- The audit theorems in `CTAGame.lean` (`ctaSecurityTheorem_false`,
  `leveragedForgeryTheorem_false`, `not_cta_secure_hostile`,
  `not_lf_secure_hostile`, `cpa_secure_empty`, `euf_cma_secure_empty`,
  `negligible_zero`, `not_negligible_one`): `[propext]`.
- The repaired probability plumbing in `CTAGame.lean`:
  `compIndist_refl`, `cpa_secure_const`, `Frac.absDiff_self_lt`,
  `Dist.totalWeight_pure`: no axioms. `compIndist_symm`,
  `Dist.totalWeight_bind`, `Dist.totalWeight_bind_eq_one`,
  `Dist.prob_bind`, `Frac.equiv_trans`, `Frac.sum_map_mul`,
  `Frac.absDiff_triangle`, `Frac.absDiff_triangle_key`,
  `Frac.natAbsDiff_le`, `Frac.add_invSuccPow_self_le`,
  `Frac.add_lt_add`, `Frac.le_trans`, `mem_distMap`:
  `[propext, Quot.sound]`. `Frac.absDiff_comm`: `[propext]`.
  `compIndist_trans`, `negligible_add`, `negligible_mono`,
  `Frac.lt_of_le_of_lt`, `Frac.lt_of_lt_of_le`:
  `[propext, Classical.choice, Quot.sound]` (the `Classical.choice`
  comes from the core `Nat` cancellation lemmas used in the
  `≤`/`<` API for `Frac`).
- §14 (`CTAGame.lean`): `realInv_realStepFn`,
  `realInv_runUntilLow`, `realInv_lowStepFn`, `realInv_stepPGo`,
  `realInv_stepP`: `[propext, Classical.choice, Quot.sound]`
  (inherited from `realStepFn_sound`). `RealInv`: no axioms
  (it is a definition).
- Part 12 (`CTAGame.lean`): `lio_inv_step`, `lio_inv_reachable`,
  `inv_idealStep`, `inv_highSteps`, `inv_lowStep`,
  `deserialize_serialize` (sketch version), `decLayers_encLayers`,
  `verifyLayers_signLayers`, `labelLeDec_iff`, `impDec_sound`,
  `impDec_complete`, `pureStep_sound`, `findRedex_ok`,
  `findRedex_plug`, `findRedexInner_ok`, `findRedexInner_plug`:
  `[propext, Quot.sound]` (the `Quot.sound` comes from the core
  `List` lemmas used for formula evaluation, as in `Clio.lean`).
  `lioToyCryptoCorrect`, `inv_applyAdv`: `[propext]`.
  `lio_inv_start`: no axioms.

## What is *not* formalised (yet)

- Theorem 5.3 (CTA Security) and the full Theorem 5.4 / B.11:
  see "The main theorems are not (yet) proved" above, and "Proof
  status" — the audit shows the theorems *as stated in
  `CTAGame.lean`* are false in this framework (explicit
  counterexample in Part 11 of that file), so they are not merely
  unproved: the statement itself needs the fixes listed in
  the audit before a proof can even be attempted. The
  probability-representation fix is done (2026-11-30); what
  remains is a model that says what `step` does (addressed for
  `lioModel` in Part 12, but the theorems still quantify over
  all models) and a ppt adversary model. The games themselves are
  *defined* in `CTAGame.lean` (see "The CTA game, sketched in
  Lean"), but defining a game is not proving the theorem about it.
- Low equivalence (App. A.5) and its preservation (Lemma B.6):
  low equivalence itself is now encoded (`lowEquivC`, App. A.5)
  in Part 12, and its preservation under steps is now proved
  in §13.2 — `lowEquiv_step` for the low clause, with the
  both-high clause corrected (`lowEquiv_step_bothHigh`) after
  the `reset` counterexample (`reset_breaks_bothHigh`) showed
  the uncorrected both-high statement is false for arbitrary
  terms. Two deviations from the printed App. A.5 definition
  were forced by the proof: the labeled-value rule must be
  recursive when the label is low (the printed syntactic rule
  breaks lock-step preservation — `label_breaks_printed_lowEquiv`),
  and term equivalence is componentwise rather than the printed
  asymmetric pair/application rules (which break the `bind` case).
  What is still open here is the *probabilistic* part of Lemma
  B.6 (distributions over low steps under independently generated
  keystores), which needs the probability machinery.
- The real (probabilistic) store semantics (Fig. 6–7,
  App. A.8): now encoded in Part 12 (`RealCfg`, `realStepFn`,
  `runUntilLow`, `lowStepFn`, `stepP`) — and `realStepFn_sound`
  (each real step reachable by `LIOReach`) is now proved in
  §13.1, so the real layer is connected to the ideal step
  relation. The real layer's *invariant* preservation is now
  proved in §14 (`RealInv`, preserved by `realStepFn`,
  `runUntilLow`, and `j` low steps — the last under a valid
  strategy, `StrategyValid`). The version map's increment rule
  and the fetch replay/missing cases are in the encoding; the
  paper's assumption that programs always take `j` low steps is
  replaced by a fuel bound of 1024 per low step and a
  self-loop on stuck configurations.
- The dissertation PDF's text is garbled (custom font
  encoding), so the definitions and theorems were verified
  against the CCS 2017 / arXiv paper instead; the
  dissertation's Chapter 4 proofs were not recovered verbatim,
  so the Lean proofs are reconstructions of the paper's
  argument, not a transcription.
- §6 implementation and case study: not theorems, not
  formalised.

## Layout

- `Clio.lean` — the whole formalisation: CNF formulas (Part 1),
  the ⟨C, I, A⟩ label lattice (Part 2), keystores (Part 3),
  configurations, steps and reachability (Part 4), the floor
  invariant and Lemma B.9 (Part 5), the deterministic core of
  Theorem 5.4 / B.11 (Part 6), and abstract cryptography with
  the serialize/deserialize round trip (Part 7).
- `CTAGame.lean` — the CTA security game (§5). Parts 1–3 prove
  the probability plumbing (a sound `Frac`, `Dist` weight lemmas,
  `CompIndist` reflexivity/symmetry); Parts 4–10 are definitions
  only: finite distributions, negligibility, computational
  indistinguishability, the CTA/CPA/EUF-CMA games, the
  leveraged-forgery game, and Theorems 5.3/5.4 stated, not proved.
  Part 11 is the feasibility audit: proved refutations showing the
  statements as defined are false, with the exact obstructions —
  and the repaired positive results (the constant scheme is CPA
  secure, `cpa_secure_const`) after the 2026-11-30 `Frac` fix.
  Part 12 is the LIO semantics as the step function: the concrete
  term language, small-step rules, ideal and real store layers,
  serialization, decidable implication, and the concrete model
  `lioModel` on which the game runs. §13 proves the two key
  lemmas for that semantics: §13.1 `realStepFn_sound` (each real
  step reachable by `LIOReach`), and §13.2 Lemma B.6
  (low-equivalence preservation — `lowEquiv_step` for the low
  clause, `lowEquiv_step_bothHigh` for the corrected both-high
  clause, `reset_breaks_bothHigh` for the counterexample).
  See "The CTA game, sketched in Lean", "The LIO semantics as
  the step function", and "Proof status" above.
- `lean-toolchain` — pins Lean 4.10.0.

Sources: the dissertation and the CCS 2017 paper are at
https://lucaswaye.com/ (not included in this repo).
