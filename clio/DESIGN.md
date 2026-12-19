# Clio: proof structure

This note describes how the proofs of Theorems 5.3 and 5.4 are put
together. [`README.md`](README.md) says what is proved;
[`Theorems.lean`](Theorems.lean) lists the statements.

## Probability and games

- `Frac` is an exact rational with a positive denominator and `Dist α`
  is a finite list of weighted outcomes. Equality of probabilities is
  `≈` (rational equality). Experiments are `Dist Bool`; an advantage is
  `absDiff` of two acceptance probabilities.
- Security is never assumed as a quantified hypothesis. Every theorem
  is a concrete inequality whose right-hand side names explicit
  adversaries built from the given one. The asymptotic corollaries
  take negligibility of those advantages as hypotheses, and
  `CostThm.lean` derives the same conclusions from security against
  any class of adversary families that contains them. A cost model
  that would define the class of efficient adversaries is not
  available: adversaries are interaction trees whose continuations
  are arbitrary functions, so a measure can count queries but not
  computation, and `Cost.distAdv_wins` and `Cost.searchF_wins` show
  that query-bounded security fails for every correct scheme. The
  efficiency of each reduction is read off its definition; its query
  counts are proved (`simK_QB`, `Cost.poly_simQ`).
- `CCA.lean` defines IND-CCA2 with an equal-length condition on the
  challenge, and a multi-key left-right game with a decryption oracle.
  `cadv_le_mul_cStar` bounds the multi-key advantage by `K·q` times
  the single-key advantage of one adversary `cStar` that guesses a key
  and a hybrid index. `EUF.lean` defines EUF-CMA with lazy key
  generation (`lazy_eager`), so a reduction can plant its challenge
  key when a key is first used.
- `Prog.lean` gives oracle programs (sample, fresh key, left-right
  query, decryption query) with `Prog.adv_le`, the hybrid bound for
  any program with key bound `K` and query bound `q`, and a relational
  lifting `OP.Rel` for coupling two distributions.

## The store as an interaction tree

`Store.lean` writes the semantics as an interaction tree (`GP`) over
the queries of a *key module* that owns all private keys: generate a
category key, wrap it for a member, sign with a principal key or a
category key, decrypt with a category key. The real experiment runs
the tree against the real key module `hReal`. Each reduction runs the
*same tree* against another key module, and `GP.run_rel` transfers a
relation between handlers to a relation between runs.

## Theorem 5.3

The bound is assembled in four hops (`Headline.lean`, `cta_le_cca`).

1. **Real to ideal, up to forged entries** (`Ideal`, `Hop`, `Games`).
   The ideal key module resolves protected category keys through a log
   of the entries the runtime created, so no honest principal's
   decryption key is used, and it freezes the run when the adversary
   presents a category-key entry that verifies but was never created.
   `cta_le_ideal` bounds the real advantage by the ideal advantage
   plus the probability of such a forged entry.
2. **Forged entries** (`Forge`). `forged_le_euf` bounds that
   probability by the EUF-CMA advantages of forgers `forgerAt i`, one
   per honest principal, each embedding its challenge key as that
   principal's signing key.
3. **Wrapped keys** (`Wrap`). In the ideal game the wrappings of
   protected category keys to honest principals can be replaced by
   encryptions of a fixed message. `wrap_le_cca` bounds the change by
   the IND-CCA2 advantage of `wrapAdv`, whose challenge keys are the
   honest principals' encryption keys.
4. **Stored data** (`SimLayers`, `Sim`, `SimProof`, `SimStep`).
   The simulator `simK` runs both executions at once. Protected
   category keys are challenge keys. Where the two runs' partial
   ciphertexts first differ under a protected key, it makes a
   left-right query; it decrypts adversary-written ciphertexts through
   the decryption oracle or from its own table. `ideal_le_cca` shows
   the simulator's two sides are the two ideal experiments and applies
   `Prog.adv_le`.

Hop 4 needs the two executions to stay in step. `NI.lean` proves
lock-step noninterference for the LIO core: two low-equivalent
configurations make the same low steps and return to low together.
`Good.lean` states the semantic condition the simulator needs along
every reachable pair of configurations (`Sim.Good`): typed block
results, return to low within `fuel`, flat keys and payloads, and a
bound `B` on the categories of a stored label. `Typing.lean` gives a
decidable checker `WT` and proves `good_of_typed`: a moded judgment
(low code, or code inside a `toLabeled` block with a fixed label
bound), substitution and preservation, and a size measure that bounds
the length of every high excursion.

Lengths: the left-right oracle rejects queries of unequal length, so
the simulator needs equal-length payloads (`StoreLen`), which follows
from a length-regular codec (`PayLenReg`), and ciphertext lengths
that depend only on plaintext lengths (`EncLenReg`), because inner
unprotected layers are encrypted before the first protected one.

## Theorem 5.4

The experiment (`Forgery.lean`) carries a ghost log of the payloads
signed under each category key. The adversary wins if the final store
has a valid entry with an integrity clause ⊆ {p} whose payload is not
in the first phase's log for that clause.

1. **Real to ideal** (`lf_le_ideal`), as in Theorem 5.3, with the
   forged-entry probability bounded by a forger `lfF` against p's
   principal signing key (`ForgeryP`) and the wrapped category key by
   `lfWrapAdv` against p's encryption key (`ForgeryWrap`).
2. **Phase 2 never signs for p** (`ForgeryInv`). The integrity of the
   current label only weakens, and a store needs the current label to
   flow to the stored label, so a run started at `Start(P0)` never
   signs under a clause ⊆ {p}. This is where the `comp`-free
   hypothesis on phase-2 programs is used: a `comp` node restores a
   saved label.
3. **A fresh payload is a forgery** (`ForgeryCat`). The adversary may
   destroy category-key entries and force re-keying, so there can be
   several keys for {p}; forger `catF i K` embeds its challenge as the
   i-th generated category signing key, and the union over `i < K`
   gives the bound.

4. **Key count** (`ForgeryKeys`, `ForgeryAsym`). Only key generation
   extends the key table, and a low step creates at most B keys when
   stored labels have at most B categories (`StoreB`), so a run
   creates at most (j + j')·B. `catStar` picks the index uniformly
   and averages the forgers `catF i K`, which gives `lf_negligible`.

## Checks by evaluation

`StoreTests.lean`, `CpaVsCca.lean` and `ForgeryEx.lean` evaluate small
experiments in the kernel against a symbolic scheme (`Sym.lean`): an
honest round trip, a relabelling attack that fails, the CPA-versus-CCA
attack, the literal forgery statement, and non-vacuity of the
corrected one. `KeyRegAttack.lean` runs two attacks against variants
of the runtime that follow the printed `fetch_ck` and `create_ck`. `Example.lean` and `ForgeryEx.lean` instantiate every
hypothesis of the headline theorems.
