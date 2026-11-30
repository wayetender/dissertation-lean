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

Formulas are modelled concretely as CNF (`Principal := String`,
a clause is `List Principal`, a formula is `List Clause`),
with semantic implication; `∧` is list append, `∨` is the
pairwise union of clauses, `⊤ = []`, `⊥ = [[]]`. This matches
App. A.1 ("formulas of principals in conjunctive normal form")
and is what makes the atom lemma `max_not_imp_outside`
provable: a conjunction of distinct principals does not imply
a principal outside it (witness assignment: exactly the
private-key principals true).

Terms are abstracted away: Part 4 models only the label effects
of the LIO/store rules. The step relation is a sound
abstraction of the paper's rules in the label dimension — every
rule's label premises and label effects are reproduced exactly
(unlabel joins, toLabeled/reset restores a previously held
label, store requires `lcur ⊑ l1` and `lcur ⊑ ℓ`, adversary put
requires `I(ℓ) ⊑I I(l1)`) — but it does not model evaluation of
terms. The store level is ℓ = authorityOf(P0), as in the paper's
CTA game setup (§5: "ℓ = authorityOf(P0)").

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
core they rest on, not the theorems themselves.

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
lean Clio.lean   # exits 0, no errors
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

## What is *not* formalised (yet)

- Theorem 5.3 (CTA Security) and the full Theorem 5.4 / B.11:
  see "The main theorems are not (yet) proved" above. In short,
  they are computational crypto games and core Lean has no
  probability theory; the pilot proves the deterministic core
  they rest on.
- Low equivalence (App. A.5) and its preservation (Lemma B.6):
  these need the full LIO term language; the pilot abstracts
  terms away and keeps only the label effects of the rules.
- The real (probabilistic) store semantics (Fig. 6–7,
  App. A.8): distributions over interaction sequences, the
  version map's increment rule and the fetch replay/missing
  cases are modelled only through the label-level store/fetch
  rules of Part 4.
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
- `lean-toolchain` — pins Lean 4.10.0.

Sources: the dissertation and the CCS 2017 paper are at
https://lucaswaye.com/ (not included in this repo).
