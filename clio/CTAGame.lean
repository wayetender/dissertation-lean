/-
  The CTA security game (Clio, §5) — a SKETCH in Lean 4
  ========================================================
  Parts 4–10 are definitions only: they state what Theorem 5.3
  (CTA Security) is *about* — the game, the advantage, and what it
  reduces to — before the (much larger) work of proving it. Parts 1–3
  prove the probability plumbing the games need (a sound `Frac`,
  `Dist` weight lemmas, `CompIndist` reflexivity/symmetry/transitivity
  — an equivalence relation). Part 11
  is the feasibility audit, and its conclusion is that the theorems
  as stated here are FALSE, proved below (`ctaSecurityTheorem_false`,
  `leveragedForgeryTheorem_false`): a cryptosystem and a model over
  it for which the hypothesis holds and the conclusion fails. Two
  independent obstructions were found: the model is too thin
  (`ClioModel.step` is an unconstrained oracle with no connection to
  the cryptosystem, so a model can leak the secret input straight
  through the trace) — still open — and the probability representation
  was broken (`Frac` admitted junk weights with `den = 0`, so
  `CompIndist` was not even reflexive and `CPA_secure` was
  unsatisfiable for every scheme with non-empty key generation).
  The second obstruction is FIXED (2026-11-30, Parts 1–3 and Part 11):
  `Frac` now carries `0 < den` in the type, `CompIndist` is reflexive,
  symmetric, and transitive, and the constant scheme is CPA secure
  (`cpa_secure_const`), replacing the removed `not_cpa_secure_const`.
  The paper's theorems are not impugned:
  they are about the real Clio semantics, and what is false is this
  sketch's formal statement of them. See Part 11 and the README's
  "Proof status" section for the full audit and what would have to
  change.

  Source: Chapter 4 of Lucas Waye's PhD dissertation
  "Composable Enhancements for Gradual Assurances" (Harvard, June 2017),
  and the standalone paper on which the chapter is based:
  Waye, Buiras, Arden, Russo & Chong,
  "Cryptographically Secure Information Flow Control on Key-Value Stores",
  Proc. ACM CCS 2017, pp. 1893–1907, DOI 10.1145/3133956.3134036,
  arXiv:1708.08895 (https://arxiv.org/pdf/1708.08895).

  The CTA game (paper §5.1, Definitions 5.1–5.2, Theorem 5.3)
  ------------------------------------------------------------
  A cryptosystem Π = (Gen, Enc, Dec, Sign, Verify) is CPA secure
  (Def. 5.1) if no non-uniform ppt adversary can distinguish encryptions
  of two equal-length messages it chose:
      IND_b(A, n) = (pk, sk) ← Gen(1^n);
                    m0, m1, A2 ← A(pk) s.t. |m0| = |m1|;
                    c ← Enc(pk, m_b); output A2(c),
  and Π is CPA secure iff {IND_0(A,n)} ≈ {IND_1(A,n)} for all
  non-uniform ppt A, where ≈ is computational indistinguishability:
  for all non-uniform ppt distinguishers D,
  |Pr[D(x) = 1 | x ← X_n] − Pr[D(y) = 1 | y ← Y_n]| is negligible in n.

  CTA — indistinguishability under *chosen-term* attack — is the same
  idea lifted from messages to programs (Def. 5.2). The game
  IND_b(P, A, p̃, j, n), where A is non-uniform ppt, n ∈ ℕ is the
  security parameter, b ∈ {0, 1}, P0 is a fixed keystore, p̃ is the set
  of principals Clio is protecting, and j is the number of low steps:
      P' ← Gen(p̃, 1^n); P = P0 ⊎ P';
      t, v0, v1, S, A2 ← A(pub(P)) such that v0 =Cℓ v1
          and ⊢ t : Labeled τ → LIO τ′ and ⊢ v0, v1 : Labeled τ
          and ℓ = authorityOf(P0);
      ⟨c, ℛ_b, V′⟩ ← step^ℓ_P(⟨Start(P), Clr(P) | (t v_b)⟩, S, j);
      R_b ← ℛ_b; output A2(R_b).
  Clio using Π is CTA secure iff for all non-uniform ppt A, j ∈ ℕ,
  keystores P and principals p̃:
      {IND_0(P, A, p̃, j, n)}_n ≈ {IND_1(P, A, p̃, j, n)}_n.

  In words: the adversary knows some part of the keystore (P0) and all
  public keys, picks a program t and two low-equivalent inputs v0, v1
  (they may differ only on secret values), and a *strategy* S modelling
  how it will interfere with the store while the program runs. The
  program runs for j low steps under the store level ℓ = authorityOf(P0);
  the adversary sees the full trace R_b of store interactions — including
  its own — and must guess which input the program ran with. CTA security
  says the two traces are computationally indistinguishable: the adversary
  learns nothing efficiently extractable about the secret input, despite
  actively interacting with the store while the program runs. (Paper §5.1:
  "the adversary receives the full trace of interactions on the store ...
  this gives it enough information to reconstruct the final state of the
  store and any intermediate state.")

  Why CPA is not enough, and why the game is novel (paper §5.1): CPA
  gives guarantees only for individually chosen plaintext messages, while
  here the adversary chooses *terms*; there are many principals and many
  keys; the adversary may already hold some keys; and it is *active* — it
  sees store interactions and issues new ones adaptively while the program
  runs, and can try to leverage a Clio computation to produce a value it
  should not have. The paper notes that noninterference does not permit
  computationally secure mechanisms, CPA considers only the crypto
  algorithms and not the system they are embedded in, and CCA/CCA2 model
  system behaviour through oracles whose connection to an actual system
  is too abstract. CTA is a new game invented for this paper — there is
  no existing CTA formalisation to copy. The pattern followed here is the
  standard IND-CPA game pattern as formalised in Lean by cryptolib
  (Lean 3; games as PMFs in do-notation, semantic-security game for
  ElGamal via DDH, its own `negligible.lean` — github.com/Loops7/cryptolib,
  drawing on the Coq Foundational Cryptography Framework) and, in Lean 4,
  HOPSCOTCH (Dziembowski, Fabiański, Micciancio & Stefański,
  arXiv:2608.06261 — security as indistinguishability between stateful
  probabilistic oracles, game-hopping proofs as explicit objects, oracles
  and reductions as ordinary Lean definitions).

  Theorem 5.3 (CTA Security). If Π is CPA Secure, then Clio using Π is
  CTA Secure. Its proof (paper §5.1) has three steps:
    Step 1 — Interactions relation: a syntactic relation ≍ on families
      of distributions of interaction sequences preserves computational
      indistinguishability given CPA security (if ℛ1 ≍ ℛ2 and Π is CPA
      secure, then ℛ1 ≈ ℛ2), proved by a hybrid argument like
      multi-message CPA security. The ≍ lemmas deliberately do not refer
      to the Clio store semantics.
    Step 2 — Preservation of low equivalence: as two low-equivalent
      configurations step under the low-step relation ↷_P, low
      equivalence is preserved and the interactions they produce satisfy
      ≍. (This is where the deterministic core formalised in `Clio.lean`
      — the floor invariant, `starting_label_floor`, and the store-label
      bound behind `no_forged_store` — does its work.)
    Step 3 — Indistinguishability of the step metafunction: the
      distributions over interaction sequences produced by `step^ℓ_P`
      on two low-equivalent configurations are computationally
      indistinguishable, with trace probabilities equal with all but
      negligible probability.
  The leveraged-forgery game of §5.2 / Theorem 5.4 is sketched below in
  the same style: the adversary first runs a high-integrity computation
  (starting from Start(P), where P has p's authority) and learns its
  interactions R, then builds a new term t′ and strategy S′ and runs a
  low-integrity computation (starting from Start(P0)); it wins if the low
  run produces a *new* valid labeled bitstring ⟨b : l1⟩ with
  I(l1) ⊑I p that did not appear in the first run. Theorem 5.4 says the
  winning probability is negligible if Π is secure against existential
  forgery under chosen-message attack (EUF-CMA). (The theorem's
  probability bound as extracted from the paper is garbled across the two
  columns; the conclusion recorded here is reconstructed from the §5.2
  prose: "The adversary succeeds if it produces a new valid labeled
  bitstring ⟨b : l1⟩ that did not exist in the first run.")

  What is faithful to §5, and what is abstracted
  -----------------------------------------------
  Faithful: the phases of both games in order (keystore setup, adversary's
  choice, the run under a strategy for j low steps, the guess / win
  check); the adversary's inputs (all public keys) and outputs (program,
  two low-equivalent inputs, strategy, continuation); the store level
  ℓ = authorityOf(P0); the advantage as |Pr[win with b=0] − Pr[win with
  b=1]|; negligibility as "eventually smaller than every inverse
  polynomial"; the reduction targets (CPA, EUF-CMA) as games in the same
  style. The cryptosystem Π is used implicitly by the CTA game to
  generate keys, encrypt, decrypt, sign and verify — exactly as the paper
  does (footnote 9: "IND_b, A, and the semantics are also parameterized
  on Π ... we elide their explicit usage in our notation for clarity");
  here Π is an explicit parameter of `ClioModel`, so the dependence is
  visible rather than elided.
  Abstracted (stated in the file, not hidden):
  * Distributions are finite lists of (outcome, weight) pairs, with
    weights as explicit fractions (see `Frac` below). This mirrors
    Mathlib's `PMF` do-notation pattern from cryptolib. The weight
    laws the games need are proved in Parts 1–3: `bind` preserves
    total weight 1 up to the cross-multiplication equality `≈`
    (`Dist.totalWeight_bind_eq_one`), probability of a bind
    (`Dist.prob_bind`), and `CompIndist` reflexivity/symmetry/transitivity.
    Sampling is over finite support only.
  * The adversary is an arbitrary probabilistic program in the model:
    a function from public keys to a distribution over choices, with the
    guess phase a function from traces to a distribution over bits.
    Polynomial time is NOT modelled — there is no model of computation
    and no complexity class in core Lean — so `CompIndist` and the
    security definitions quantify over *all* adversaries/distinguishers
    in the model, not just ppt ones. That makes the stated properties
    stronger than the paper's (they must hold against a larger class);
    the PPT restriction is an unmodelled assumption, flagged here.
  * Well-typedness of the adversary's terms (⊢ t : Labeled τ → LIO τ′)
    is not modelled: it is a judgment of the full LIO term language,
    which `Clio.lean` also abstracts away. Only the statable constraint
    (v0 =Cℓ v1, as `lowEquiv`) is enforced, in `CTA_secure`.
  * The run itself — `step^ℓ_P`, the low-step relation, serialization,
    and the store — is an oracle in the model (`ClioModel.step`): it
    takes a keystore, a starting current label, a store level, a term, a
    strategy and a step count, and returns a distribution over
    distributions over interaction traces, exactly as the paper's
    `step^ℓ_P` returns ⟨c, ℛ, V′⟩ and the game then samples R ← ℛ.
    Clearance is not tracked (the label-level `Clio.lean` tracks label
    effects; this sketch tracks only the game structure). The concrete
    interaction datatype (Fig. 5: `put ⟨v : l1⟩ at v′`, `get v`, ...)
    is abstracted to an opaque `Trace` type, and `Values_P` (the set of
    valid labeled bitstrings extractable from a trace) is abstracted to
    the Boolean model field `freshHighValue`.
  * The security parameter n is a `Nat` and keys are generated by
    `genKeystore`/`gen`; key *sizes* growing with n are not modelled.

  What turning this into a proof would need — and what the audit found
  ----------------------------------------------------------------------
  The audit (Part 11) shows the statements as defined here are FALSE,
  so "what a proof would need" starts with fixing the statement, not
  with the proof. Three things had to change, in this order; the
  first is DONE (2026-11-30) and the other two remain:
  * DONE — A sound probability representation: `Frac` now carries
    `0 < den` in the type, so junk weights are unrepresentable;
    weight identities are stated up to the cross-multiplication
    relation `≈`; distributions carry a proved total-weight-1
    invariant for `pure`/`bind`; `CompIndist` is reflexive and
    symmetric (transitivity stays open). See Parts 1–3 and Part 11.
  * A model that says what `step` does: assumption fields on
    `ClioModel` linking `step` to `cs` — traces built only from
    `enc`/`sign` outputs, low-equivalence preservation by `step`,
    the floor invariant connecting `Clio.lean`'s label-level steps —
    i.e. the content of Steps 1–3 as hypotheses. But assuming the key
    lemmas makes the theorem nearly tautological; the real work is
    proving those lemmas for the actual semantics, which needs the
    full LIO term language and the low-equivalence relation itself
    (App. A.5) and its preservation (Lemma B.6).
  * A PPT adversary model: a model of computation with a polynomial-time
    class, and reductions (adversary wrappers) that provably preserve
    polynomial time — the part no existing Lean library provides
    out of the box (see the README's "main theorems" section).
    Without it, any repaired implication is vacuous for real schemes,
    since an unbounded adversary can brute-force keys.
  The game-hopping / reduction argument itself (the ≍ relation and
  its indistinguishability lemmas, Step 1; low equivalence
  preservation for the full step relation, Step 2; and the
  step-metafunction indistinguishability, Step 3) can only be built
  once the two remaining points above are in place. §15 (2026-11-30)
  takes the first step in that direction: it restates Thm 5.3 for
  `lioModel` in concrete bounds, with the CPA wrapper defined and
  the EUF wrapper's obstruction recorded — the target is now precise,
  but Steps 1 and 3 themselves, and the ppt model, remain open.
  §17 (2026-11-30) defines Step 1's ≍ relation and the hybrid
  distributions `H_i`, with the adjacent-gap and telescoping facts
  stated, not proved — the hybrid argument itself is still open.

  Conventions: plain Lean 4.10.0 core, no Mathlib, no `sorry` / `admit` /
  `axiom`. Parts 4–10 are definitions only; Parts 1–3 prove the
  probability plumbing; Part 11 contains the audit's proved theorems
  (refutations, no `sorry`) plus the repaired positive results
  (`cpa_secure_const`). §15 restates the main theorem for `lioModel`
  in concrete bounds (`ctaBound_lio`, stated, not proved), with the
  CPA wrapper defined (§15.3) and the EUF wrapper's obstruction
  recorded (§15.4); §16 closes the EUF-wrapper gaps and exhibits
  `eufWrapper`; §17 defines Step 1's ≍ relation and hybrid
  distributions (definitions only; the hybrid argument is part 2,
  still open). A toy cryptosystem and a
  toy model at the end of Part 10 show the structures are inhabited
  (i.e. the definitions are not vacuous).
-/

/-! ### Part 1 — Fractions as probability weights -/

/-- A probability weight as an explicit fraction `num / den` of naturals,
    kept unreduced. Core Lean 4.10 as installed here has no `Rat`
    (there is no `Init/Data/Rat.olean` and `#check Rat` fails in a bare
    file), so weights are explicit fractions instead.

    FIX (2026-11-30; audit obstruction (2)): the original `Frac` was a
    bare pair `(num, den)` and admitted junk weights with `den = 0`,
    which broke `CompIndist` (not even reflexive) and made `CPA_secure`
    unsatisfiable for every scheme with non-empty key generation. The
    type now carries the invariant `0 < den` in the field `den_pos`,
    so a junk weight is *unrepresentable*, not merely avoided. Only the
    operations the sketch needs are defined: `add`, `mul`, a truncated
    `sub` (used only through `absDiff`, which calls it in the right
    order), and `<` by cross-multiplication.

    Two things to know about equality here. Structural equality `=` on
    `Frac` is *finer* than rational equality: `⟨1, 2⟩ ≠ ⟨2, 4⟩` as
    terms, though they denote the same rational — e.g. `mul` does not
    distribute over `add` as `=` (the denominators come out different),
    and `totalWeight uniformBit` is `⟨4, 4⟩`, not `⟨1, 1⟩`. Rational
    equality is the cross-multiplication relation `≈` (`Frac.Equiv`)
    below, and weight identities (total weight of a distribution,
    distributivity, probability of a bind) are stated up to `≈`. `<`
    and `absDiff` are defined on representatives and respect `≈`. -/
structure Frac where
  num : Nat
  den : Nat
  den_pos : 0 < den
  deriving DecidableEq, Repr

namespace Frac

/-- The weight `0`. -/
def zero : Frac := ⟨0, 1, by decide⟩

/-- The weight `1`. -/
def one : Frac := ⟨1, 1, by decide⟩

/-- The weight `1 / 2`. -/
def half : Frac := ⟨1, 2, by decide⟩

/-- `1 / (n+1)^c`, the inverse-polynomial bound used in `Negligible`.
    The `+1` keeps the denominator positive at `n = 0` (where `0^c`
    would be `0` for `c ≥ 1`); the notion is the standard one — "eventually
    smaller than every inverse polynomial" — with the parameter shifted
    by one, which defines the same class of negligible functions. -/
def invSuccPow (n c : Nat) : Frac :=
  ⟨1, (n + 1) ^ c, Nat.pos_pow_of_pos c (Nat.succ_pos n)⟩

/-- Addition of fractions (unnormalised). -/
def add (a b : Frac) : Frac :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Multiplication of fractions (unnormalised). -/
def mul (a b : Frac) : Frac :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Truncated subtraction: correct when `a ≥ b`, junk (`⟨0, _⟩`)
    otherwise. Only ever used through `absDiff`. -/
def sub (a b : Frac) : Frac :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- `|a − b|`, by subtracting in the right order. -/
def absDiff (a b : Frac) : Frac :=
  if a.num * b.den ≤ b.num * a.den then sub b a else sub a b

/-- `a < b` by cross-multiplication. -/
instance : LT Frac where
  lt a b := a.num * b.den < b.num * a.den

/-- Two fractions with equal numerators and denominators are equal
    (the positivity proofs are irrelevant). -/
theorem eq_of_num_den {a b : Frac} (h1 : a.num = b.num) (h2 : a.den = b.den) :
    a = b := by
  cases a; cases b; simp_all

theorem add_zero (a : Frac) : add a zero = a := by
  apply eq_of_num_den <;> simp [add, zero]

theorem zero_add (a : Frac) : add zero a = a := by
  apply eq_of_num_den <;> simp [add, zero]

theorem mul_one (a : Frac) : mul a one = a := by
  apply eq_of_num_den <;> simp [mul, one]

theorem one_mul (a : Frac) : mul one a = a := by
  apply eq_of_num_den <;> simp [mul, one]

theorem add_comm (a b : Frac) : add a b = add b a := by
  apply eq_of_num_den <;> simp [add, Nat.add_comm, Nat.mul_comm]

theorem add_assoc (a b c : Frac) : add (add a b) c = add a (add b c) := by
  apply eq_of_num_den
  · simp only [add]
    simp only [Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc]
    ac_rfl
  · simp [add, Nat.mul_assoc]

/-- Rational equality: equality up to cross-multiplication. This is the
    equality that matters for probabilities; structural `=` is finer. -/
instance : HasEquiv Frac where
  Equiv a b := a.num * b.den = b.num * a.den

theorem equiv_refl (a : Frac) : a ≈ a := rfl

theorem equiv_symm {a b : Frac} (h : a ≈ b) : b ≈ a := h.symm

theorem equiv_of_eq {a b : Frac} (h : a = b) : a ≈ b := by
  subst h
  exact equiv_refl _

theorem equiv_trans {a b c : Frac} (hab : a ≈ b) (hbc : b ≈ c) : a ≈ c := by
  have h1 : a.num * b.den * c.den = b.num * a.den * c.den := by rw [hab]
  have h2 : b.num * c.den * a.den = c.num * b.den * a.den := by rw [hbc]
  have h3 : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den = a.num * b.den * c.den := by ac_rfl
    _ = b.num * a.den * c.den := h1
    _ = b.num * c.den * a.den := by ac_rfl
    _ = c.num * b.den * a.den := h2
    _ = c.num * a.den * b.den := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right b.den_pos h3

theorem add_congr {a a' b b' : Frac} (ha : a ≈ a') (hb : b ≈ b') :
    add a b ≈ add a' b' := by
  show (a.num * b.den + b.num * a.den) * (a'.den * b'.den) =
    (a'.num * b'.den + b'.num * a'.den) * (a.den * b.den)
  have e1 : a.num * b.den * (a'.den * b'.den) = a'.num * b'.den * (a.den * b.den) := by
    calc a.num * b.den * (a'.den * b'.den)
        = (a.num * a'.den) * (b.den * b'.den) := by ac_rfl
      _ = (a'.num * a.den) * (b.den * b'.den) := by rw [ha]
      _ = a'.num * b'.den * (a.den * b.den) := by ac_rfl
  have e2 : b.num * a.den * (a'.den * b'.den) = b'.num * a'.den * (a.den * b.den) := by
    calc b.num * a.den * (a'.den * b'.den)
        = (b.num * b'.den) * (a.den * a'.den) := by ac_rfl
      _ = (b'.num * b.den) * (a.den * a'.den) := by rw [hb]
      _ = b'.num * a'.den * (a.den * b.den) := by ac_rfl
  rw [Nat.add_mul, Nat.add_mul, e1, e2]

theorem mul_congr {a a' b b' : Frac} (ha : a ≈ a') (hb : b ≈ b') :
    mul a b ≈ mul a' b' := by
  show (a.num * b.num) * (a'.den * b'.den) = (a'.num * b'.num) * (a.den * b.den)
  calc (a.num * b.num) * (a'.den * b'.den)
      = (a.num * a'.den) * (b.num * b'.den) := by ac_rfl
    _ = (a'.num * a.den) * (b'.num * b.den) := by rw [ha, hb]
    _ = (a'.num * b'.num) * (a.den * b.den) := by ac_rfl

/-- Multiplication distributes over addition, up to `≈` (as `=` it is
    false for unreduced fractions: the denominators come out different). -/
theorem mul_add_equiv (w a b : Frac) :
    mul w (add a b) ≈ add (mul w a) (mul w b) := by
  show w.num * (a.num * b.den + b.num * a.den) * ((w.den * a.den) * (w.den * b.den)) =
    ((w.num * a.num) * (w.den * b.den) + (w.num * b.num) * (w.den * a.den)) *
      (w.den * (a.den * b.den))
  simp only [Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc]
  ac_rfl

theorem mul_zero_equiv (w : Frac) : mul w zero ≈ zero := by
  show (w.num * 0) * 1 = 0 * (w.den * 1)
  simp

theorem zero_mul_equiv (w : Frac) : mul zero w ≈ zero := by
  show (0 * w.num) * 1 = 0 * (1 * w.den)
  simp

/-- The absolute difference of a weight from itself is `<` any
    inverse-polynomial bound (its numerator is `0`). -/
theorem absDiff_self_lt {a : Frac} {n c : Nat} :
    absDiff a a < invSuccPow n c := by
  unfold absDiff
  rw [if_pos (Nat.le_refl _)]
  show (a.num * a.den - a.num * a.den) * (n + 1) ^ c < 1 * (a.den * a.den)
  rw [Nat.sub_self, Nat.zero_mul, Nat.one_mul]
  exact Nat.mul_pos a.den_pos a.den_pos

/-- Absolute difference is symmetric. -/
theorem absDiff_comm (a b : Frac) : absDiff a b = absDiff b a := by
  unfold absDiff
  rcases Nat.lt_trichotomy (a.num * b.den) (b.num * a.den) with h | h | h
  · rw [if_pos (Nat.le_of_lt h), if_neg (Nat.not_le_of_gt h)]
  · rw [if_pos (Nat.le_of_eq h), if_pos (Nat.le_of_eq h.symm)]
    apply eq_of_num_den
    · simp [sub, h]
    · simp [sub, Nat.mul_comm]
  · rw [if_neg (Nat.not_le_of_gt h), if_pos (Nat.le_of_lt h)]

/-- `1` is not `< 1/(n+1)^0 = 1`. -/
theorem one_not_lt_invSuccPow_zero (n : Nat) : ¬ (one < invSuccPow n 0) := by
  intro h
  exact Nat.lt_irrefl 1 h

/-- The sum of a list of weights. -/
def sum (l : List Frac) : Frac := l.foldr add zero

theorem sum_nil : sum [] = zero := rfl

theorem sum_cons (x : Frac) (l : List Frac) : sum (x :: l) = add x (sum l) := rfl

theorem sum_append (l1 l2 : List Frac) :
    sum (l1 ++ l2) = add (sum l1) (sum l2) := by
  induction l1 with
  | nil => simp [sum_nil, zero_add]
  | cons x xs ih => simp [sum_cons, ih, add_assoc]

theorem sum_map_mul (w : Frac) (l : List Frac) :
    sum (l.map (mul w)) ≈ mul w (sum l) := by
  induction l with
  | nil => exact equiv_symm (mul_zero_equiv w)
  | cons x xs ih =>
    show add (mul w x) (sum (xs.map (mul w))) ≈ mul w (add x (sum xs))
    exact equiv_trans (add_congr (equiv_refl (mul w x)) ih)
      (equiv_symm (mul_add_equiv w x (sum xs)))


/-! ### `≤` on fractions, the triangle inequality, and negligibility closure

    The last piece of the probability plumbing: `CompIndist` should be
    an equivalence relation, and transitivity is the part that needs
    real work — a triangle inequality for `Frac.absDiff` (proved
    here, via the integer triangle inequality after clearing
    denominators) plus negligibility closed under addition. -/

/-- `a ≤ b` by cross-multiplication, the `≤` companion of the `<`
    instance above. -/
instance : LE Frac where
  le a b := a.num * b.den ≤ b.num * a.den

theorem le_refl (a : Frac) : a ≤ a := Nat.le_refl _

theorem le_of_lt {a b : Frac} (h : a < b) : a ≤ b := Nat.le_of_lt h

/-- Cancelling a positive factor on the right of a `≤` between
    products. (Core Lean 4.10 has `Nat.lt_of_mul_lt_mul_right` but no
    `≤` analogue, so this is proved here by contradiction.) -/
theorem le_of_mul_le_mul_right' {a b c : Nat} (h : a * c ≤ b * c)
    (hc : 0 < c) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hcon' : b < a := by omega
    have hlt : b * c < a * c := Nat.mul_lt_mul_of_pos_right hcon' hc
    exact absurd h (fun hle => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hle hlt))

theorem le_trans {a b c : Frac} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  have hab' : a.num * b.den ≤ b.num * a.den := hab
  have hbc' : b.num * c.den ≤ c.num * b.den := hbc
  have e1 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    calc a.num * c.den * b.den = (a.num * b.den) * c.den := by ac_rfl
      _ ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right _ hab'
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right _ hbc'
      _ = c.num * a.den * b.den := by ac_rfl
  exact le_of_mul_le_mul_right' e1 b.den_pos

theorem lt_of_le_of_lt {a b c : Frac} (hab : a ≤ b) (hbc : b < c) :
    a < c := by
  have hab' : a.num * b.den ≤ b.num * a.den := hab
  have hbc' : b.num * c.den < c.num * b.den := hbc
  have e1 : a.num * c.den * b.den < c.num * a.den * b.den := by
    calc a.num * c.den * b.den = (a.num * b.den) * c.den := by ac_rfl
      _ ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right _ hab'
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ < (c.num * b.den) * a.den :=
          Nat.mul_lt_mul_of_pos_right hbc' a.den_pos
      _ = c.num * a.den * b.den := by ac_rfl
  show a.num * c.den < c.num * a.den
  exact Nat.lt_of_mul_lt_mul_right e1

theorem lt_of_lt_of_le {a b c : Frac} (hab : a < b) (hbc : b ≤ c) :
    a < c := by
  have hab' : a.num * b.den < b.num * a.den := hab
  have hbc' : b.num * c.den ≤ c.num * b.den := hbc
  have e1 : a.num * c.den * b.den < c.num * a.den * b.den := by
    calc a.num * c.den * b.den = (a.num * b.den) * c.den := by ac_rfl
      _ < (b.num * a.den) * c.den :=
          Nat.mul_lt_mul_of_pos_right hab' c.den_pos
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right _ hbc'
      _ = c.num * a.den * b.den := by ac_rfl
  show a.num * c.den < c.num * a.den
  exact Nat.lt_of_mul_lt_mul_right e1

/-- Addition is strictly monotone in both arguments. -/
theorem add_lt_add {a b c d : Frac} (h1 : a < b) (h2 : c < d) :
    add a c < add b d := by
  have h1' : a.num * b.den < b.num * a.den := h1
  have h2' : c.num * d.den < d.num * c.den := h2
  have hK : 0 < c.den * d.den := Nat.mul_pos c.den_pos d.den_pos
  have hN : 0 < a.den * b.den := Nat.mul_pos a.den_pos b.den_pos
  show (a.num * c.den + c.num * a.den) * (b.den * d.den) <
    (b.num * d.den + d.num * b.den) * (a.den * c.den)
  calc (a.num * c.den + c.num * a.den) * (b.den * d.den)
      = (a.num * b.den) * (c.den * d.den) +
          (c.num * d.den) * (a.den * b.den) := by
        rw [Nat.add_mul]
        congr 1 <;> ac_rfl
    _ < (b.num * a.den) * (c.den * d.den) +
          (d.num * c.den) * (a.den * b.den) :=
        Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right h1' hK)
          (Nat.mul_lt_mul_of_pos_right h2' hN)
    _ = (b.num * d.den + d.num * b.den) * (a.den * c.den) := by
        rw [Nat.add_mul]
        congr 1 <;> ac_rfl

/-- Two copies of `1/(n+1)^(c+1)` fit under `1/(n+1)^c` once `n ≥ 1`:
    `2/(n+1)^(c+1) = 2/((n+1)·(n+1)^c) ≤ 1/(n+1)^c` since `2 ≤ n+1`. -/
theorem add_invSuccPow_self_le {n c : Nat} (hn : 1 ≤ n) :
    add (invSuccPow n (c + 1)) (invSuccPow n (c + 1)) ≤ invSuccPow n c := by
  have hD : (n + 1) ^ (c + 1) = (n + 1) ^ c * (n + 1) := Nat.pow_succ _ _
  have hn2 : 2 ≤ n + 1 := by omega
  show (1 * (n + 1) ^ (c + 1) + 1 * (n + 1) ^ (c + 1)) * (n + 1) ^ c ≤
    1 * ((n + 1) ^ (c + 1) * (n + 1) ^ (c + 1))
  rw [hD]
  calc (1 * ((n + 1) ^ c * (n + 1)) + 1 * ((n + 1) ^ c * (n + 1))) * (n + 1) ^ c
      = 2 * ((n + 1) ^ c * (n + 1) * (n + 1) ^ c) := by
        rw [Nat.add_mul, ← Nat.two_mul]
        simp only [Nat.one_mul]
    _ ≤ (n + 1) * ((n + 1) ^ c * (n + 1) * (n + 1) ^ c) :=
        Nat.mul_le_mul_right _ hn2
    _ = 1 * (((n + 1) ^ c * (n + 1)) * ((n + 1) ^ c * (n + 1))) := by
        simp only [Nat.one_mul]
        ac_rfl

/-- Truncated subtraction distributes over multiplication on the
    right. (Core Lean 4.10 has no `Nat.sub_mul`.) -/
theorem sub_mul' (a b c : Nat) : (a - b) * c = a * c - b * c := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_mul,
      Nat.sub_eq_zero_of_le (Nat.mul_le_mul_right c h)]
  · obtain ⟨d, rfl⟩ : ∃ d, a = b + d := ⟨a - b, (Nat.add_sub_of_le h).symm⟩
    rw [Nat.add_sub_cancel_left, Nat.add_mul, Nat.add_sub_cancel_left]

/-- The triangle inequality for truncated absolute difference of
    naturals, with the grouping the fraction proof needs. -/
theorem natAbsDiff_le (p q r : Nat) :
    (p - r) + (r - p) ≤
      ((p - q) + (q - p)) + ((q - r) + (r - q)) := by omega

/-- The numerator of `absDiff a b` is the absolute difference of the
    cross-products, as a sum of two truncated subtractions (exactly
    one of which is non-zero). -/
theorem absDiff_num (a b : Frac) :
    (absDiff a b).num =
      (a.num * b.den - b.num * a.den) + (b.num * a.den - a.num * b.den) := by
  unfold absDiff
  by_cases h : a.num * b.den ≤ b.num * a.den
  · rw [if_pos h]
    show b.num * a.den - a.num * b.den =
      (a.num * b.den - b.num * a.den) + (b.num * a.den - a.num * b.den)
    rw [Nat.sub_eq_zero_of_le h, Nat.zero_add]
  · rw [if_neg h]
    show a.num * b.den - b.num * a.den =
      (a.num * b.den - b.num * a.den) + (b.num * a.den - a.num * b.den)
    rw [Nat.sub_eq_zero_of_le (show b.num * a.den ≤ a.num * b.den by omega),
      Nat.add_zero]

/-- The denominator of `absDiff a b` is the product of the
    denominators. -/
theorem absDiff_den (a b : Frac) : (absDiff a b).den = a.den * b.den := by
  unfold absDiff
  by_cases h : a.num * b.den ≤ b.num * a.den
  · rw [if_pos h]
    exact Nat.mul_comm _ _
  · rw [if_neg h]
    rfl

/-- The triangle inequality, cleared of denominators: with
    `p = a.num·b.den·c.den`, `q = b.num·a.den·c.den`,
    `r = c.num·a.den·b.den`, the three scaled absolute differences
    are `|p − r|`, `|p − q|`, `|q − r|`, since `B·Cd·Ad = q` and
    `C·Bd·Ad = r` (the cross-term identity
    `A·Cd·Bd − C·Ad·Bd = (A·Bd·Cd − B·Ad·Cd) + (B·Cd·Ad − C·Bd·Ad)`). -/
theorem absDiff_triangle_key (a b c : Frac) :
    (absDiff a c).num * b.den ≤
      (absDiff a b).num * c.den + (absDiff b c).num * a.den := by
  have e1 : ((a.num * c.den - c.num * a.den) +
        (c.num * a.den - a.num * c.den)) * b.den
      = (a.num * b.den * c.den - c.num * a.den * b.den) +
        (c.num * a.den * b.den - a.num * b.den * c.den) := by
    rw [Nat.add_mul, sub_mul', sub_mul',
      show a.num * c.den * b.den = a.num * b.den * c.den from by ac_rfl]
  have e2 : ((a.num * b.den - b.num * a.den) +
        (b.num * a.den - a.num * b.den)) * c.den
      = (a.num * b.den * c.den - b.num * a.den * c.den) +
        (b.num * a.den * c.den - a.num * b.den * c.den) := by
    rw [Nat.add_mul, sub_mul', sub_mul']
  have e3 : ((b.num * c.den - c.num * b.den) +
        (c.num * b.den - b.num * c.den)) * a.den
      = (b.num * a.den * c.den - c.num * a.den * b.den) +
        (c.num * a.den * b.den - b.num * a.den * c.den) := by
    rw [Nat.add_mul, sub_mul', sub_mul',
      show b.num * c.den * a.den = b.num * a.den * c.den from by ac_rfl,
      show c.num * b.den * a.den = c.num * a.den * b.den from by ac_rfl]
  rw [absDiff_num, absDiff_num, absDiff_num, e1, e2, e3]
  exact natAbsDiff_le _ _ _

/-- The triangle inequality for `absDiff`: `|a − c| ≤ |a − b| + |b − c|`,
    as `≤` on fractions. The `absDiff` definition (truncated
    subtraction in the right order) is exactly what this needs — no
    definition change was required. -/
theorem absDiff_triangle (a b c : Frac) :
    absDiff a c ≤ add (absDiff a b) (absDiff b c) := by
  show (absDiff a c).num * (add (absDiff a b) (absDiff b c)).den ≤
    (add (absDiff a b) (absDiff b c)).num * (absDiff a c).den
  have hden : (add (absDiff a b) (absDiff b c)).den
      = (a.den * b.den) * (b.den * c.den) := by
    show (absDiff a b).den * (absDiff b c).den = _
    rw [absDiff_den, absDiff_den]
  have hnum : (add (absDiff a b) (absDiff b c)).num
      = (absDiff a b).num * (b.den * c.den) +
        (absDiff b c).num * (a.den * b.den) := by
    show (absDiff a b).num * (absDiff b c).den +
      (absDiff b c).num * (absDiff a b).den = _
    rw [absDiff_den, absDiff_den]
  rw [hden, hnum, absDiff_den]
  calc (absDiff a c).num * ((a.den * b.den) * (b.den * c.den))
      = ((absDiff a c).num * b.den) * (a.den * c.den * b.den) := by ac_rfl
    _ ≤ ((absDiff a b).num * c.den + (absDiff b c).num * a.den) *
          (a.den * c.den * b.den) :=
        Nat.mul_le_mul_right _ (absDiff_triangle_key a b c)
    _ = ((absDiff a b).num * (b.den * c.den) +
          (absDiff b c).num * (a.den * b.den)) * (a.den * c.den) := by
        have e1 : (absDiff a b).num * c.den * (a.den * c.den * b.den)
            = (absDiff a b).num * (b.den * c.den) * (a.den * c.den) := by
          ac_rfl
        have e2 : (absDiff b c).num * a.den * (a.den * c.den * b.den)
            = (absDiff b c).num * (a.den * b.den) * (a.den * c.den) := by
          ac_rfl
        calc ((absDiff a b).num * c.den + (absDiff b c).num * a.den) *
              (a.den * c.den * b.den)
            = (absDiff a b).num * c.den * (a.den * c.den * b.den) +
              (absDiff b c).num * a.den * (a.den * c.den * b.den) :=
              Nat.add_mul _ _ _
          _ = (absDiff a b).num * (b.den * c.den) * (a.den * c.den) +
              (absDiff b c).num * (a.den * b.den) * (a.den * c.den) := by
              rw [e1, e2]
          _ = ((absDiff a b).num * (b.den * c.den) +
              (absDiff b c).num * (a.den * b.den)) * (a.den * c.den) :=
              (Nat.add_mul _ _ _).symm

end Frac

/-! ### Part 2 — Finite distributions (the `PMF` pattern, without Mathlib) -/

/-- A finite distribution over `α`: an explicit list of
    `(outcome, weight)` pairs, in the style of Mathlib's `PMF` as used
    by cryptolib — but with no Mathlib, so the "distribution" is just
    this list, and `pure` / `bind` below are its monad operations.
    Weights are intended to sum to 1 (as they do for every distribution
    the games below construct: `pure`, `uniformBit`, and `bind` of
    weight-1 distributions); that invariant is now *proved* below
    (`Dist.totalWeight_bind_eq_one`, up to `≈` — see Part 1 for why
    weight identities are stated up to cross-multiplication). -/
abbrev Dist (α : Type) : Type := List (α × Frac)

namespace Dist

/-- The point mass at `a`. -/
def pure (a : α) : Dist α := [(a, Frac.one)]

/-- Sequential composition: run `d`, then `f` on the outcome, multiplying
    weights. This is the `bind` of cryptolib's PMF do-notation. -/
def bind (d : Dist α) (f : α → Dist β) : Dist β :=
  List.bind d fun (a, w) => List.map (fun (b, w') => (b, Frac.mul w w')) (f a)

/-- The uniform distribution on a bit. -/
def uniformBit : Dist Bool := [(false, Frac.half), (true, Frac.half)]

/-- The probability (total weight) of the event `p` under `d`: the sum of
    the weights of the outcomes satisfying `p`. -/
def prob (d : Dist α) (p : α → Bool) : Frac :=
  (List.filter (fun (a, _) => p a) d).foldr (fun (_, w) acc => Frac.add w acc) Frac.zero

/-- The total weight of a distribution: the probability of the
    trivially-true event. A genuine distribution has total weight `1`
    (up to `≈`); see `totalWeight_bind_eq_one`. -/
def totalWeight (d : Dist α) : Frac :=
  d.foldr (fun (_, w) acc => Frac.add w acc) Frac.zero

theorem totalWeight_eq_sum (d : Dist α) :
    totalWeight d = Frac.sum (d.map Prod.snd) := by
  induction d with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨_, w⟩ := p
    show Frac.add w (totalWeight rest) = Frac.add w (Frac.sum (rest.map Prod.snd))
    rw [ih]

theorem totalWeight_pure (a : α) : totalWeight (pure a) = Frac.one := rfl

theorem totalWeight_append (l1 l2 : Dist α) :
    totalWeight (l1 ++ l2) = Frac.add (totalWeight l1) (totalWeight l2) := by
  induction l1 with
  | nil => exact (Frac.zero_add _).symm
  | cons p rest ih =>
    obtain ⟨_, w⟩ := p
    show Frac.add w (totalWeight (rest ++ l2)) =
      Frac.add (Frac.add w (totalWeight rest)) (totalWeight l2)
    rw [ih, Frac.add_assoc]

theorem totalWeight_map_mul (w : Frac) (l : Dist α) :
    totalWeight (l.map fun (b, w') => (b, Frac.mul w w')) ≈
      Frac.mul w (totalWeight l) := by
  induction l with
  | nil => exact Frac.equiv_symm (Frac.mul_zero_equiv w)
  | cons p rest ih =>
    obtain ⟨_, w'⟩ := p
    show Frac.add (Frac.mul w w') (totalWeight (rest.map fun (b, w') => (b, Frac.mul w w'))) ≈
      Frac.mul w (Frac.add w' (totalWeight rest))
    exact Frac.equiv_trans (Frac.add_congr (Frac.equiv_refl (Frac.mul w w')) ih)
      (Frac.equiv_symm (Frac.mul_add_equiv w w' (totalWeight rest)))

/-- Binding preserves total weight, up to `≈`: if every distribution
    `f` can return has total weight `1` (up to `≈`), then binding
    preserves the total weight of `d`. -/
theorem totalWeight_bind {d : Dist α} {f : α → Dist β}
    (hf : ∀ a ∈ d.map Prod.fst, totalWeight (f a) ≈ Frac.one) :
    totalWeight (bind d f) ≈ totalWeight d := by
  induction d with
  | nil => exact Frac.equiv_refl _
  | cons p rest ih =>
    obtain ⟨a, w⟩ := p
    have hf' : ∀ a' ∈ rest.map Prod.fst, totalWeight (f a') ≈ Frac.one := by
      intro a' ha'
      exact hf a' (List.mem_cons_of_mem a ha')
    have h1 : totalWeight ((f a).map (fun (b, w') => (b, Frac.mul w w'))) ≈
        Frac.mul w (totalWeight (f a)) := totalWeight_map_mul w (f a)
    have h2 : totalWeight (bind rest f) ≈ totalWeight rest := ih hf'
    have h3 : Frac.mul w (totalWeight (f a)) ≈ w := by
      have hfa : totalWeight (f a) ≈ Frac.one :=
        hf a (List.mem_cons_self a (rest.map Prod.fst))
      exact Frac.equiv_trans (Frac.mul_congr (Frac.equiv_refl w) hfa)
        (Frac.equiv_of_eq (Frac.mul_one w))
    show totalWeight ((f a).map (fun (b, w') => (b, Frac.mul w w')) ++ bind rest f) ≈
      totalWeight ((a, w) :: rest)
    rw [totalWeight_append]
    exact Frac.equiv_trans (Frac.add_congr h1 h2)
      (Frac.equiv_trans (Frac.add_congr h3 (Frac.equiv_refl (totalWeight rest)))
        (Frac.equiv_of_eq rfl))

/-- `bind` preserves total weight `1` (up to `≈`). -/
theorem totalWeight_bind_eq_one {d : Dist α} {f : α → Dist β}
    (hd : totalWeight d ≈ Frac.one)
    (hf : ∀ a ∈ d.map Prod.fst, totalWeight (f a) ≈ Frac.one) :
    totalWeight (bind d f) ≈ Frac.one :=
  Frac.equiv_trans (totalWeight_bind hf) hd

/-- Filtering a `map` that only rescales weights: the filter only sees
    outcomes, so it commutes with rescaling. -/
theorem List.filter_map_mul {w : Frac} {l : Dist β} {p : β → Bool} :
    List.filter (fun (b, _) => p b) (l.map fun (b, w') => (b, Frac.mul w w')) =
      (List.filter (fun (b, _) => p b) l).map fun (b, w') => (b, Frac.mul w w') := by
  have hq : ((fun (b, _) => p b) : β × Frac → Bool) ∘
      ((fun (b, w') => (b, Frac.mul w w')) : β × Frac → β × Frac) =
      ((fun (b, _) => p b) : β × Frac → Bool) := by
    funext x
    obtain ⟨b, _⟩ := x
    simp
  rw [List.filter_map, hq]

/-- Probability of a bind: the probability of `p` after binding is the
    weighted sum, over the first distribution, of the probabilities of
    `p` after the second. -/
theorem prob_bind (d : Dist α) (f : α → Dist β) (p : β → Bool) :
    prob (bind d f) p ≈
      Frac.sum (d.map fun (a, w) => Frac.mul w (prob (f a) p)) := by
  have hfilter : ∀ (l : Dist β), prob l p =
      totalWeight (List.filter (fun (b, _) => p b) l) :=
    fun _ => rfl
  have hbind : ∀ (l : Dist α),
      List.filter (fun (b, _) => p b) (bind l f) =
        bind l (fun a => List.filter (fun (b, _) => p b) (f a)) := by
    intro l
    induction l with
    | nil => rfl
    | cons q rest ih =>
      obtain ⟨a, w⟩ := q
      show List.filter (fun (b, _) => p b)
          ((f a).map (fun (b, w') => (b, Frac.mul w w')) ++ bind rest f) =
        (List.filter (fun (b, _) => p b) (f a)).map
          (fun (b, w') => (b, Frac.mul w w')) ++
          bind rest (fun a => List.filter (fun (b, _) => p b) (f a))
      rw [List.filter_append, ih, List.filter_map_mul]
  rw [hfilter, hbind]
  have hsum : ∀ (l : Dist α),
      totalWeight (bind l (fun a => List.filter (fun (b, _) => p b) (f a))) ≈
        Frac.sum (l.map fun (a, w) => Frac.mul w (prob (f a) p)) := by
    intro l
    induction l with
    | nil => exact Frac.equiv_refl _
    | cons q rest ih =>
      obtain ⟨a, w⟩ := q
      show totalWeight ((List.filter (fun (b, _) => p b) (f a)).map
          (fun (b, w') => (b, Frac.mul w w')) ++
          bind rest (fun a => List.filter (fun (b, _) => p b) (f a))) ≈
        Frac.sum (((a, w) :: rest).map fun (a, w) => Frac.mul w (prob (f a) p))
      rw [totalWeight_append]
      exact Frac.add_congr (totalWeight_map_mul w _) ih
  exact hsum d

end Dist

/-- The monad instance that makes `do`-notation work for `Dist`, so the
    games below read like cryptolib's PMF do-blocks. Only `pure`/`bind`
    are given; the other operations take their defaults. (No monad *laws*
    are proved — the instance is for notation only; the weight lemmas
    that matter are the proved `Dist.totalWeight_*` / `Dist.prob_bind`
    theorems above.) -/
instance : Monad Dist where
  pure := Dist.pure
  bind := Dist.bind

/-! ### Part 3 — Negligibility and computational indistinguishability -/

/-- A function `f : ℕ → Frac` is *negligible* if it is eventually smaller
    than every inverse polynomial: for every `c` there is an `N` such that
    `f n < 1 / (n+1)^c` for all `n ≥ N`. This is the textbook definition
    (cryptolib's `negligible.lean` proves the basic closure lemmas for
    its own version of it); `Frac.invSuccPow n c` is the fraction
    `1 / (n+1)^c`, with the `+1` keeping the denominator positive at
    `n = 0` (see `Frac.invSuccPow`). -/
def Negligible (f : Nat → Frac) : Prop :=
  ∀ c : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → f n < Frac.invSuccPow n c

/-- Two families of distributions over `Bool` are *computationally
    indistinguishable* (`{X_n} ≈ {Y_n}` in the paper, §5.1) if no
    distinguisher can tell them apart except negligibly often: for every
    distinguisher `D` (a probabilistic program from a sample to a bit),
    the function `n ↦ |Pr[D(x) = 1 | x ← X_n] − Pr[D(y) = 1 | y ← Y_n]|`
    is negligible. Note the abstraction flagged in the header: the paper
    quantifies over non-uniform *ppt* distinguishers; here, since
    polynomial time is not modelled, the quantifier ranges over *all*
    distinguishers in the model. -/
def CompIndist (X Y : Nat → Dist Bool) : Prop :=
  ∀ D : Bool → Dist Bool,
    Negligible fun n => Frac.absDiff
      (Dist.prob (Dist.bind (X n) D) (fun b => b))
      (Dist.prob (Dist.bind (Y n) D) (fun b => b))

/-- Computational indistinguishability is reflexive: a family is
    indistinguishable from itself, since the absolute difference of a
    probability from itself has numerator `0` (`Frac.absDiff_self_lt`).
    This is the property the broken `Frac` representation violated
    (`compIndist_not_refl`, now removed — see Part 11). -/
theorem compIndist_refl (X : Nat → Dist Bool) : CompIndist X X := by
  intro D c
  exact ⟨0, fun n _ => Frac.absDiff_self_lt⟩

/-- Computational indistinguishability is symmetric, since `absDiff`
    is symmetric (`Frac.absDiff_comm`). -/
theorem compIndist_symm {X Y : Nat → Dist Bool} (h : CompIndist X Y) :
    CompIndist Y X := by
  intro D c
  have h' := h D c
  have heq : (fun n => Frac.absDiff (Dist.prob (Dist.bind (Y n) D) (fun b => b))
      (Dist.prob (Dist.bind (X n) D) (fun b => b))) =
    (fun n => Frac.absDiff (Dist.prob (Dist.bind (X n) D) (fun b => b))
      (Dist.prob (Dist.bind (Y n) D) (fun b => b))) :=
    funext fun n => Frac.absDiff_comm _ _
  rw [heq]
  exact h'

/-- Negligibility is closed under pointwise `≤`: if `f n ≤ g n` for
    all `n` and `g` is negligible, so is `f`. -/
theorem negligible_mono {f g : Nat → Frac} (h : ∀ n, f n ≤ g n)
    (hg : Negligible g) : Negligible f := by
  intro c
  obtain ⟨N, hN⟩ := hg c
  exact ⟨N, fun n hn => Frac.lt_of_le_of_lt (h n) (hN n hn)⟩

/-- Negligibility is closed under addition (pointwise `Frac.add`):
    bound each summand by `1/(n+1)^(c+1)` and use
    `Frac.add_invSuccPow_self_le` (which needs `n ≥ 1`, hence the
    `max … 1` in the threshold). -/
theorem negligible_add {f g : Nat → Frac} (hf : Negligible f)
    (hg : Negligible g) :
    Negligible fun n => Frac.add (f n) (g n) := by
  intro c
  obtain ⟨N1, hN1⟩ := hf (c + 1)
  obtain ⟨N2, hN2⟩ := hg (c + 1)
  refine ⟨max (max N1 N2) 1, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := by omega
  have hn2 : N2 ≤ n := by omega
  have hn0 : 1 ≤ n := by omega
  exact Frac.lt_of_lt_of_le (Frac.add_lt_add (hN1 n hn1) (hN2 n hn2))
    (Frac.add_invSuccPow_self_le hn0)

/-- Computational indistinguishability is transitive: the absolute
    difference of the extreme probabilities is at most the sum of the
    two intermediate differences (`Frac.absDiff_triangle`), and the
    sum of two negligible functions is negligible (`negligible_add`).
    Together with `compIndist_refl` and `compIndist_symm`,
    `CompIndist` is an equivalence relation on families of
    distributions over `Bool`. -/
theorem compIndist_trans {X Y Z : Nat → Dist Bool}
    (hXY : CompIndist X Y) (hYZ : CompIndist Y Z) : CompIndist X Z := by
  intro D
  refine negligible_mono (g := fun n => Frac.add
      (Frac.absDiff (Dist.prob (Dist.bind (X n) D) (fun b => b))
        (Dist.prob (Dist.bind (Y n) D) (fun b => b)))
      (Frac.absDiff (Dist.prob (Dist.bind (Y n) D) (fun b => b))
        (Dist.prob (Dist.bind (Z n) D) (fun b => b))))
    (fun n => Frac.absDiff_triangle _ _ _)
    (negligible_add (hXY D) (hYZ D))

/-! ### Part 4 — The cryptosystem and the Clio model (the game's parameters) -/

variable {Msg Cipher Signature PubKey PrivKey : Type}
variable [DecidableEq Msg]

/-- A cryptosystem `Π = (Gen, Enc, Dec, Sign, Verify)` (paper §5: the
    tuple is `(Gen, Enc, Dec, Sign, Verify)`; `Gen` generates one key
    pair here, while the keystore generator `Gen(p̃, 1^n)` of the CTA
    game lives in `ClioModel` below and calls this `gen` once per
    principal). `len` is the message-length function the CPA game's
    equal-length condition needs; the paper writes it `|m|`. -/
structure Cryptosystem (Msg Cipher Signature PubKey PrivKey : Type) where
  gen : Nat → Dist (PubKey × PrivKey)
  enc : PubKey → Msg → Dist Cipher
  dec : PrivKey → Cipher → Msg
  sign : PrivKey → Msg → Dist Signature
  verify : PubKey → Msg → Signature → Bool
  len : Msg → Nat

variable {cs : Cryptosystem Msg Cipher Signature PubKey PrivKey}

/-- Everything the games need from the Clio language and store,
    packaged as one structure parameterised by the cryptosystem Π —
    the paper's footnote 9 made explicit: the games and the semantics
    are parameterised on Π, and Π is used implicitly to generate keys,
    encrypt, decrypt, sign and verify. The fields are the paper's
    operations with their computational content abstracted:
    * `genKeystore p̃ n` is `Gen(p̃, 1^n)` (§5.1): a fresh keystore with
      private keys for each principal in `p̃`, built with Π's `gen`.
    * `combine` is the keystore union `P0 ⊎ P′`.
    * `pub` is `pub(P)`: all public keys of a keystore.
    * `authorityOf` is `authorityOf(P0)`: the store level ℓ.
    * `startLabel` is `Start(P)`: the starting current label.
    * `lowEquiv` is confidentiality-only low equivalence `=Cℓ`
      (App. A.5): two labeled values that may differ only on secrets,
      relative to the store level `ℓ` — the paper's `=Cℓ` is
      ℓ-parameterized, so the field takes `ℓ` as its first argument.
    * `applyTerm` is application `(t v)`.
    * `step` is the step metafunction `step^ℓ_P` (§4.2, Fig. 7): run
      the term for `j` low steps under store level `ℓ`, with the
      adversary's strategy `S` driving the store. It returns a
      distribution over *distributions* over interaction traces —
      exactly as the paper's step returns `⟨c, ℛ, V′⟩` and the game
      then samples `R ← ℛ`. The configuration's clearance `Clr(P)` is
      not tracked (see header). The concrete interaction datatype
      (Fig. 5) is abstracted to the opaque type `Trace`.
    * `freshHighValue` abbreviates the §5.2 win check for principal
      `p`: `Values_P(R′)` contains a valid labeled bitstring
      `⟨b : l1⟩` with `I(l1) ⊑I p` that is not in `Values_P(R)`.
      (`Values_P` extracts the set of valid — correctly deserialisable
      — labeled bitstrings from a trace, using the keystore's category
      keys.) -/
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

/-- One adversary choice in the CTA game: the program `t`, the two
    low-equivalent inputs `v0`, `v1`, the store strategy `S`, and the
    guess continuation `A2`, which maps the observed interaction trace
    to a distribution over the guessed bit. (Paper §5.1: the adversary
    "returns three well-typed Clio terms: a function `t`, and two program
    inputs to the function `v0` and `v1` ... It also returns a strategy
    `S` that models the behavior of the adversary on the store while the
    computation is running" — and the continuation `A2` that guesses
    from the trace `R_b`.) -/
abbrev CTAChoice {cs : Cryptosystem Msg Cipher Signature PubKey PrivKey} (M : ClioModel Msg Cipher Signature PubKey PrivKey cs) :=
  M.Term × M.LabeledValue × M.LabeledValue × M.Strategy × (M.Trace → Dist Bool)

/-- The statable part of the paper's side conditions on the adversary's
    choice: `v0 =Cℓ v1` (Def. 5.2). The typing conditions
    (`⊢ t : Labeled τ → LIO τ′`, `⊢ v0, v1 : Labeled τ`) are judgments
    of the full LIO term language and are not modelled here; the store
    level condition `ℓ = authorityOf(P0)` is not a check on the choice
    at all — it is how the game *sets* ℓ, in `ctaExperiment` below. -/
def CTAChoice.valid {cs : Cryptosystem Msg Cipher Signature PubKey PrivKey} (M : ClioModel Msg Cipher Signature PubKey PrivKey cs) (ell : M.Label) (c : CTAChoice M) : Prop :=
  M.lowEquiv ell c.2.1 c.2.2.1

/-- A CTA adversary: given all public keys of the (combined) keystore,
    it returns a distribution over choices. The adversary is a
    probabilistic program in the model; polynomial time is not modelled
    (see header). -/
abbrev CTAAdversary {cs : Cryptosystem Msg Cipher Signature PubKey PrivKey} (M : ClioModel Msg Cipher Signature PubKey PrivKey cs) :=
  List PubKey → Dist (CTAChoice M)

/-- The CTA experiment `IND_b(P, A, p̃, j, n)` (Definition 5.2), as a
    distribution over the adversary's guessed bit. The phases, in the
    paper's order: fresh keys for the protected principals; the combined
    keystore; the adversary's choice from the public keys; the run of
    `(t v_b)` for `j` low steps under the store level
    `ℓ = authorityOf(P0)` with strategy `S`; sampling the interaction
    trace `R` from the resulting distribution `ℛ`; the guess `A2(R)`.
    Note that the adversary's choice is *not* checked for validity
    inside the experiment — the validity side condition lives in
    `CTA_secure`, where the quantifier over adversaries is restricted
    to those whose every possible choice is low-equivalent, exactly as
    Def. 5.2 restricts the adversary's return. -/
def ctaExperiment {cs : Cryptosystem Msg Cipher Signature PubKey PrivKey} (M : ClioModel Msg Cipher Signature PubKey PrivKey cs) (P0 : M.Keystore)
    (A : CTAAdversary M) (ps : List String) (j n : Nat) (b : Bool) : Dist Bool := do
  let P' ← M.genKeystore ps n
  let P := M.combine P0 P'
  let (t, v0, v1, S, A2) ← A (M.pub P)
  let Rdist ← M.step P (M.startLabel P) (M.authorityOf P0)
    (M.applyTerm t (if b then v1 else v0)) S j
  let R ← Rdist
  A2 R

/-- The CTA advantage of `A` at security parameter `n`:
    `|Pr[IND_0 = 1] − Pr[IND_1 = 1]|`. -/
def ctaAdvantage {cs : Cryptosystem Msg Cipher Signature PubKey PrivKey} (M : ClioModel Msg Cipher Signature PubKey PrivKey cs) (P0 : M.Keystore)
    (A : CTAAdversary M) (ps : List String) (j : Nat) (n : Nat) : Frac :=
  Frac.absDiff
    (Dist.prob (ctaExperiment M P0 A ps j n false) (fun b => b))
    (Dist.prob (ctaExperiment M P0 A ps j n true) (fun b => b))

/-- CTA security (Definition 5.2): for all adversaries `A`, keystores
    `P0`, protected principals `p̃` and step counts `j`, if every choice
    `A` can return is low-equivalent, then the two experiments are
    computationally indistinguishable:
    `{IND_0(P, A, p̃, j, n)}_n ≈ {IND_1(P, A, p̃, j, n)}_n`.
    This is a `def`, not a theorem: it *states* the security property.
    (Stated here via `CompIndist`, the paper's `≈`; the equivalent
    advantage formulation is `ctaAdvantage`, whose negligibility is the
    same statement in the usual `|Pr[win] − 1/2|` form up to the
    standard factor of 2.) -/
def CTA_secure {cs : Cryptosystem Msg Cipher Signature PubKey PrivKey} (M : ClioModel Msg Cipher Signature PubKey PrivKey cs) : Prop :=
  ∀ (A : CTAAdversary M) (P0 : M.Keystore) (ps : List String) (j : Nat),
    (∀ (pubs : List PubKey) (c : CTAChoice M),
      c ∈ (A pubs).map Prod.fst → CTAChoice.valid M (M.authorityOf P0) c) →
    CompIndist (fun n => ctaExperiment M P0 A ps j n false)
      (fun n => ctaExperiment M P0 A ps j n true)

/-! ### Part 6 — The CPA game (Definition 5.1), the reduction target -/

/-- A CPA adversary: given the public key, it returns a distribution over
    two messages and a guess continuation that maps the challenge
    ciphertext to a distribution over the guessed bit. -/
abbrev CPAAdversary (Msg Cipher PubKey : Type) :=
  PubKey → Dist (Msg × Msg × (Cipher → Dist Bool))

/-- The CPA experiment `IND_b(A, n)` (Definition 5.1): generate a key
    pair, let the adversary choose two messages, encrypt one of them
    under the hidden bit `b`, and let the continuation guess. -/
def cpaExperiment (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) (A : CPAAdversary Msg Cipher PubKey) (n : Nat) (b : Bool) :
    Dist Bool := do
  let (pk, _sk) ← cs.gen n
  let (m0, m1, A2) ← A pk
  let c ← cs.enc pk (if b then m1 else m0)
  A2 c

/-- The CPA advantage of `A` at security parameter `n`:
    `|Pr[IND_0 = 1] − Pr[IND_1 = 1]|`. -/
def cpaAdvantage (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) (A : CPAAdversary Msg Cipher PubKey) (n : Nat) : Frac :=
  Frac.absDiff
    (Dist.prob (cpaExperiment cs A n false) (fun b => b))
    (Dist.prob (cpaExperiment cs A n true) (fun b => b))

/-- CPA security (Definition 5.1): for all adversaries `A`, if every
    pair of messages `A` can return has equal length, then the two
    experiments are computationally indistinguishable:
    `{IND_0(A, n)}_n ≈ {IND_1(A, n)}_n`. A `def`, not a theorem. -/
def CPA_secure (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) : Prop :=
  ∀ A : CPAAdversary Msg Cipher PubKey,
    (∀ (pk : PubKey) (m0 m1 : Msg) (A2 : Cipher → Dist Bool),
      (m0, m1, A2) ∈ (A pk).map Prod.fst → cs.len m0 = cs.len m1) →
    CompIndist (fun n => cpaExperiment cs A n false)
      (fun n => cpaExperiment cs A n true)

/-! ### Part 7 — The EUF-CMA game (signature security), the other reduction target -/

/-- An EUF-CMA adversary: given the challenge public key *and* a
    *signing oracle* (a probabilistic program that signs any message
    of the adversary's choice with the secret key), it returns a
    distribution over a forgery attempt — a message, a signature, and
    the list of messages it asked the oracle to sign. The adaptivity
    (the choice of each query may depend on previous signatures) is
    inside the adversary function itself: it receives the oracle as an
    argument and may call it as it likes while computing its answer.
    The public key is given explicitly — the standard textbook game
    does this, and the EUF wrapper of §16 needs it to embed the
    challenge key in its simulated keystore (before §16 the type
    omitted `pk`; see §15.4, gap (1), now closed). -/
abbrev EUFAdversary (Msg Signature PubKey : Type) :=
  PubKey → (Msg → Dist Signature) → Dist (Msg × Signature × List Msg)

/-- The EUF-CMA experiment: generate a key pair, run the adversary with
    the public key and the signing oracle, and output `true` iff the
    adversary's signature verifies *and* the message was never queried
    to the oracle. -/
def eufExperiment (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) (A : EUFAdversary Msg Signature PubKey) (n : Nat) : Dist Bool := do
  let (pk, sk) ← cs.gen n
  let (m, σ, queried) ← A pk (cs.sign sk)
  pure (cs.verify pk m σ && decide (m ∉ queried))

/-- EUF-CMA security (paper §5.2, informally: "a digital signature
    scheme is secure against existential forgery if no adversary can
    succeed in forging the signature of one message ... under a
    chosen-message attack ... the adversary is allowed to ask the signer
    to sign a number of messages of the adversary's choice"): for all
    adversaries `A`, the probability that the experiment outputs `true`
    is negligible in `n`. A `def`, not a theorem. The paper does not give
    a fully formal EUF-CMA game definition, so this is the standard
    textbook game in the paper's notation, not a transcription. -/
def EUF_CMA_secure (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) : Prop :=
  ∀ A : EUFAdversary Msg Signature PubKey,
    Negligible fun n => Dist.prob (eufExperiment cs A n) (fun b => b)

/-! ### Part 8 — The leveraged-forgery game (Theorem 5.4) -/

/-- A leveraged-forgery adversary: given all public keys, it returns a
    distribution over a first-phase term `t`, a strategy `S`, and a
    second-phase continuation `A2` that maps the first run's trace to a
    distribution over a new term `t′` and strategy `S′`. (Paper §5.2:
    "an adversary chooses a term `t` and strategy `S` that will be run
    with high integrity ... With that information, the adversary
    constructs a new term `t′` and new strategy `S′` that will be run
    with low integrity.") -/
abbrev LFAdversary {cs : Cryptosystem Msg Cipher Signature PubKey PrivKey} (M : ClioModel Msg Cipher Signature PubKey PrivKey cs) :=
  List PubKey → Dist (M.Term × M.Strategy × (M.Trace → Dist (M.Term × M.Strategy)))

/-- The leveraged-forgery experiment (§5.2): fresh keys for the principal
    `p` whose authority is at stake; the adversary's first phase; the
    *high* run of `t` starting from `Start(P)` (note: the run is under
    the combined keystore `P` — the paper's `step^ℓ_P` — with the
    starting label `Start(P)`); the adversary's second phase from the
    observed trace `R`; the *low* run of `t′` starting from `Start(P0)`
    (again under keystore `P`, per the paper's `step^ℓ_P`, with the
    starting label `Start(P0)`); output `true` iff the low run's trace
    `R′` contains a fresh high-integrity value relative to `R`
    (`freshHighValue`, which abbreviates the `Values_P` check — see
    `ClioModel`). -/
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

/-- Leveraged-forgery security: for all adversaries, keystores,
    principals and step counts, the probability that the experiment
    outputs `true` is negligible. A `def`, not a theorem. (The label
    `l1` in the paper's statement — the win is about a value whose label
    `l1` satisfies `I(l1) ⊑I p` — is inside `freshHighValue` here.) -/
def LF_secure {cs : Cryptosystem Msg Cipher Signature PubKey PrivKey} (M : ClioModel Msg Cipher Signature PubKey PrivKey cs) : Prop :=
  ∀ (A : LFAdversary M) (P0 : M.Keystore) (p : String) (j j' : Nat),
    Negligible fun n => Dist.prob (leveragedForgeryExperiment M P0 A p j j' n) (fun b => b)

/-- Theorem 5.4 (Leveraged Forgery), STATED, NOT PROVED: if Π is secure
    against existential forgery under chosen-message attack, then the
    leveraged-forgery game is secure. The paper's proof is in two parts
    — the label of a stored value is no more trustworthy than the current
    label, and the current label never becomes more trustworthy than the
    starting label (the second part is `starting_label_floor` in
    `Clio.lean`). -/
def leveragedForgeryTheorem {cs : Cryptosystem Msg Cipher Signature PubKey PrivKey} (M : ClioModel Msg Cipher Signature PubKey PrivKey cs) : Prop :=
  EUF_CMA_secure cs → LF_secure M

/-! ### Part 9 — Theorem 5.3 (CTA Security), stated, not proved -/

/-- Theorem 5.3 (CTA Security), STATED, NOT PROVED: if Π is CPA Secure,
    then Clio using Π is CTA Secure. This is the whole content of the
    chapter's main theorem, as a `Prop`-valued definition — there is no
    proof here, and the three-step argument outlined in the header
    (the ≍ relation, low-equivalence preservation, step-metafunction
    indistinguishability) is what a proof would have to build. -/
def ctaSecurityTheorem {cs : Cryptosystem Msg Cipher Signature PubKey PrivKey} (M : ClioModel Msg Cipher Signature PubKey PrivKey cs) : Prop :=
  CPA_secure cs → CTA_secure M

/-! ### Part 10 — Toy instances: the definitions are not vacuous -/

/-- A toy cryptosystem (identity encryption, trivial signatures) showing
    `Cryptosystem` is inhabited. It is deliberately *not* secure — it is
    only a witness that the structures can be instantiated. -/
def toyCryptosystem : Cryptosystem String String String String String where
  gen := fun _ => Dist.pure ("pk", "sk")
  enc := fun _ m => Dist.pure m
  dec := fun _ c => c
  sign := fun _ m => Dist.pure m
  verify := fun _ _ _ => true
  len := String.length

/-- A toy model over the toy cryptosystem: unit labels, terms, values,
    strategies and keystores, traces as lists of strings, and a step
    function that returns the empty trace. Again only a witness that
    `ClioModel` is inhabited. -/
def toyModel : ClioModel String String String String String toyCryptosystem where
  Label := Unit
  Term := Unit
  LabeledValue := Unit
  Strategy := Unit
  Trace := List String
  Keystore := Unit
  genKeystore := fun _ _ => Dist.pure ()
  combine := fun _ _ => ()
  pub := fun _ => []
  authorityOf := fun _ => ()
  startLabel := fun _ => ()
  lowEquiv := fun _ _ _ => True
  applyTerm := fun _ _ => ()
  step := fun _ _ _ _ _ _ => Dist.pure (Dist.pure [])
  freshHighValue := fun _ _ _ _ => false

#check @ctaExperiment
#check @CTA_secure
#check @ctaSecurityTheorem
#check @CPA_secure
#check @EUF_CMA_secure
#check @leveragedForgeryTheorem
#check @toyModel

/-! ### Part 11 — Feasibility audit: the theorems as stated are FALSE

  This part is the audit, not a proof attempt. Its conclusion, proved
  below with no `sorry` and no extra assumptions, is that the two
  statements as defined in this file are FALSE — so there is no proof
  of them to find in this framework, and the work stops here rather
  than forcing one.

  The precise findings (see also the README's "Proof status" section):

  (1) The implication is false. `ctaSecurityTheorem_false` and
  `leveragedForgeryTheorem_false` exhibit a cryptosystem and a model
  over it with `CPA_secure` / `EUF_CMA_secure` holding and `CTA_secure`
  / `LF_secure` failing. The cryptosystem is `emptyCryptosystem`: it
  never generates keys, so the CPA and EUF-CMA experiments are the
  empty distribution, their advantages are the zero weight, and
  security holds — vacuously. The model is `hostileModel`: its `step`
  returns the applied term itself as the interaction trace, its
  `lowEquiv` is trivially true, and its `freshHighValue` is always
  true — so the leaking adversary guesses the hidden bit perfectly
  and the forging adversary always "forges", both with advantage the
  constant weight `1` (`not_cta_secure_hostile`,
  `not_lf_secure_hostile`).

  (2) Why the structural-reduction intuition fails. The paper's proof
  works because `step` is the real LIO/store semantics: traces contain
  only serialized, encrypted and signed bitstrings, low equivalence is
  preserved by stepping, and the ≍ relation (Step 1) plus the
  step-metafunction indistinguishability (Step 3) are facts about that
  semantics. In this sketch `ClioModel.step` is an arbitrary function
  with no connection to `cs` at all — it need not encrypt, sign, or
  preserve anything. The model is too thin to carry the reduction: the
  theorem's content was abstracted away together with the semantics.
  No proof can exist until the model says what `step` does.

  (3) FIXED 2026-11-30 — Representation bug: `CompIndist` was not
  reflexive. The original `Frac` was a bare pair `(num, den)` and
  admitted junk weights with `den = 0`; `⟨0, 0⟩` is `<` nothing
  (`0 * _ < _ * 0` is `0 < 0`), so a distribution could fail to be
  indistinguishable from itself (`compIndist_not_refl`, now REMOVED)
  and `CPA_secure` was unsatisfiable for every scheme with non-empty
  key generation — proved for the constant scheme
  (`not_cpa_secure_const`, now REMOVED), the one scheme that *should*
  be CPA secure, since its ciphertext carries no information at all.
  A junk-weight adversary made the advantage the junk weight `⟨0, 0⟩`,
  which is negligible for no `c`.
  The fix (Part 1): `Frac` is now a structure carrying `0 < den` in
  the field `den_pos`, so a junk weight is unrepresentable; weight
  identities are stated up to the cross-multiplication relation `≈`;
  `Negligible` is bounded by `1 / (n+1)^c` (`Frac.invSuccPow`).
  The two removed theorems were artifacts of the broken
  representation and are false under the fix: `CompIndist` is now
  reflexive and symmetric (`compIndist_refl`, `compIndist_symm`,
  Part 3), `bind` preserves total weight 1 up to `≈`
  (`Dist.totalWeight_bind_eq_one`, Part 2), and the constant scheme
  IS CPA secure (`cpa_secure_const` below — its encryption is
  constant, so the two experiments are the same distribution and
  reflexivity closes it). The other audit theorems in this part
  survive unchanged: they only ever use the well-formed weights
  `0` and `1`.

  (4) The two obstructions were independent. Fixing the fractions
  (now done — see (3)) made constant encryption CPA secure, but the
  leaking model still refutes the implication. Conversely,
  constraining the model would not have fixed the fractions. The
  model-thinness obstruction (1)–(2) is the one that survives.

  (5) The all-adversaries quantification is load-bearing. Even with
  (3) fixed, `CPA_secure` as defined here — quantifying over *all*
  adversaries, since ppt is not modelled — is satisfiable only by
  degenerate schemes: an unbounded adversary can brute-force keys
  (`Dist` is a finite list, so `gen` has finite support) and decrypt.
  The paper's ppt restriction is not incidental. Note also that
  `Cryptosystem` has no correctness field (no `dec ∘ enc = id`), so
  "a correct scheme" is not even expressible in the sketch.

  What would have to change (the representation item is now done;
  the other two remain, explicitly):
  (a) DONE 2026-11-30 — Fix the probability representation:
  well-formed fractions (`0 < den` carried in the type), the
  cross-multiplication equality `≈`, a total-weight-1 invariant on
  distributions proved for `pure`/`bind` (`Dist.totalWeight_pure`,
  `Dist.totalWeight_bind_eq_one`), and the probability-of-a-bind
  lemma (`Dist.prob_bind`). `CompIndist` reflexivity and symmetry
  are proved; transitivity is NOT proved (it needs a triangle
  inequality for `absDiff` plus negligibility closed under addition)
  and stays open.
  (b) Constrain the model — add assumption fields to `ClioModel`
  linking `step` to `cs`: traces built only from `enc`/`sign`
  outputs, low-equivalence preservation by `step`, the floor
  invariant connecting `Clio.lean`'s label-level steps — i.e. the
  content of Steps 1–3 as hypotheses. But note: assuming the key
  lemmas makes the theorem nearly tautological; the real work is
  proving those lemmas for the actual semantics, which needs the
  full LIO term language (App. A.5 low equivalence, Lemma B.6) and
  a real probability library.
  (c) Model ppt — a model of computation with a polynomial-time
  class — so the adversary quantifier matches the paper's; without
  it, any repaired implication is vacuous for real schemes.

  What this does NOT say: the paper's Theorems 5.3 and 5.4 are not
  impugned. They are about the real Clio semantics, where `step` is
  the actual LIO/store semantics. What is false is this sketch's
  formal statement of them, because the sketch abstracts away exactly
  the content their proofs use. The deterministic core proved in
  `Clio.lean` is unaffected. -/

/-- The zero weight is negligible (helper). -/
theorem negligible_zero : Negligible fun _ : Nat => Frac.zero := by
  intro c
  exact ⟨0, fun n _ => by show (0 : Nat) * (n + 1) ^ c < 1 * 1; simp⟩

/-- The constant weight `1` is not negligible. -/
theorem not_negligible_one : ¬ Negligible fun _ : Nat => Frac.one := by
  intro h
  obtain ⟨N, hN⟩ := h 0
  have h' := hN (N + 1) (Nat.le_succ N)
  change (1 : Nat) * (N + 1) ^ 0 < 1 * 1 at h'
  simp at h'

/-- A cryptosystem that never generates keys. -/
def emptyCryptosystem : Cryptosystem Bool Unit Unit Unit Unit where
  gen := fun _ => []
  enc := fun _ _ => Dist.pure ()
  dec := fun _ _ => false
  sign := fun _ _ => Dist.pure ()
  verify := fun _ _ _ => true
  len := fun _ => 0

/-- A constant cryptosystem: every message encrypts to the same ciphertext.
    This is the one scheme that *should* be CPA secure (the ciphertext
    carries no information at all) — see `cpa_secure_const` below. -/
def constCryptosystem : Cryptosystem Bool Unit Unit Unit Unit where
  gen := fun _ => Dist.pure ((), ())
  enc := fun _ _ => Dist.pure ()
  dec := fun _ _ => false
  sign := fun _ _ => Dist.pure ()
  verify := fun _ _ _ => true
  len := fun _ => 0

/-- A hostile model: the step function leaks the (applied) term as the
    trace, low equivalence is trivial, and every low run "forges". -/
def hostileModel : ClioModel Bool Unit Unit Unit Unit emptyCryptosystem where
  Label := Unit
  Term := Bool
  LabeledValue := Bool
  Strategy := Unit
  Trace := Bool
  Keystore := Unit
  genKeystore := fun _ _ => Dist.pure ()
  combine := fun _ _ => ()
  pub := fun _ => []
  authorityOf := fun _ => ()
  startLabel := fun _ => ()
  lowEquiv := fun _ _ _ => True
  applyTerm := fun _ v => v
  step := fun _ _ _ t _ _ => Dist.pure (Dist.pure t)
  freshHighValue := fun _ _ _ _ => true

/-- With no keys ever generated, the CPA experiment is empty, so the
    advantage is the zero weight and CPA security holds — vacuously. -/
theorem cpa_secure_empty : CPA_secure emptyCryptosystem := by
  intro A _ _
  show Negligible fun _ : Nat => Frac.zero
  exact negligible_zero

/-- Same for EUF-CMA. -/
theorem euf_cma_secure_empty : EUF_CMA_secure emptyCryptosystem := by
  intro _
  show Negligible fun _ : Nat => Frac.zero
  exact negligible_zero

/-- The leaking CTA adversary: term ignored, `v0 = false`, `v1 = true`,
    guess = the trace itself. -/
def leakAdversary : CTAAdversary hostileModel :=
  fun _ => Dist.pure (false, false, true, (), fun tr => Dist.pure tr)

/-- The leaking adversary's only choice is low-equivalent (trivially). -/
theorem leakAdversary_valid (pubs : List Unit) (c : CTAChoice hostileModel) :
    c ∈ (leakAdversary pubs).map Prod.fst → CTAChoice.valid hostileModel () c := by
  intro hc
  have h1 : (leakAdversary pubs).map Prod.fst =
      [(false, false, true, (), fun tr => Dist.pure tr)] := rfl
  rw [h1] at hc
  rw [List.mem_singleton.mp hc]
  trivial

/-- The hostile model is not CTA secure: the leaking adversary guesses
    perfectly, so the advantage is the constant weight `1`. -/
theorem not_cta_secure_hostile : ¬ CTA_secure hostileModel := by
  intro h
  have hci := h leakAdversary () [] 0 leakAdversary_valid
  have hneg := hci (fun b => Dist.pure b)
  obtain ⟨N, hN⟩ := hneg 0
  have h' := hN (N + 1) (Nat.le_succ N)
  change Frac.one < Frac.invSuccPow (N + 1) 0 at h'
  change (1 : Nat) * (N + 1) ^ 0 < 1 * 1 at h'
  simp at h'

/-- The forging LF adversary. -/
def forgeAdversary : LFAdversary hostileModel :=
  fun _ => Dist.pure (false, (), fun _ => Dist.pure (false, ()))

/-- The hostile model is not leveraged-forgery secure either: every low
    run "forges", so the winning probability is the constant weight `1`. -/
theorem not_lf_secure_hostile : ¬ LF_secure hostileModel := by
  intro h
  have hneg := h forgeAdversary () "p" 0 0
  obtain ⟨N, hN⟩ := hneg 0
  have h' := hN (N + 1) (Nat.le_succ N)
  change Frac.one < Frac.invSuccPow (N + 1) 0 at h'
  change (1 : Nat) * (N + 1) ^ 0 < 1 * 1 at h'
  simp at h'

/-- Theorem 5.3 as stated is FALSE: there is a CPA-secure cryptosystem
    and a model over it that is not CTA secure. -/
theorem ctaSecurityTheorem_false :
    ∃ (cs : Cryptosystem Bool Unit Unit Unit Unit)
      (M : ClioModel Bool Unit Unit Unit Unit cs),
      CPA_secure cs ∧ ¬ CTA_secure M :=
  ⟨emptyCryptosystem, hostileModel, cpa_secure_empty, not_cta_secure_hostile⟩

/-- Theorem 5.4 as stated is FALSE for the same reason. -/
theorem leveragedForgeryTheorem_false :
    ∃ (cs : Cryptosystem Bool Unit Unit Unit Unit)
      (M : ClioModel Bool Unit Unit Unit Unit cs),
      EUF_CMA_secure cs ∧ ¬ LF_secure M :=
  ⟨emptyCryptosystem, hostileModel, euf_cma_secure_empty, not_lf_secure_hostile⟩

/-- The constant cryptosystem IS CPA secure — the counterpart, under the
    fixed representation, of the removed `not_cpa_secure_const`, which
    was an artifact of junk weights (see (3) above). Its encryption is
    constant (`Dist.pure ()` for every message), so the two CPA
    experiments are the same distribution for every adversary and
    every `n`, and `CompIndist` reflexivity (`compIndist_refl`,
    Part 3) closes it. Note the length condition is irrelevant here:
    the proof never uses it. -/
theorem cpa_secure_const : CPA_secure constCryptosystem := by
  intro A _hlen
  exact compIndist_refl _
/-! ### Part 12 — The LIO semantics as the step function

  This part replaces the oracle `ClioModel.step` with the actual LIO /
  Clio semantics of the paper (§3, Fig. 3–7; App. A.4–A.8): a concrete
  term language, a small-step relation with store events, the ideal
  store semantics, serialization/deserialization, the real (probabilistic)
  store semantics, and the `step^ℓ_P` metafunction — which is then used
  to build a concrete `ClioModel` (`lioModel`) on which the CTA game
  runs. This addresses the audit's first obstruction (Part 11, finding
  (2)): `step` is no longer an arbitrary function with no connection to
  the cryptosystem; it is the specific runtime whose no-leakage property
  the paper proves. The `Frac` probability representation (finding (3))
  has since been fixed too (Parts 1–3, 2026-11-30); the remaining open
  obstruction is the ppt model (finding (5)). The
  statements `ctaSecurityTheorem` / `leveragedForgeryTheorem` quantify
  over *all* `ClioModel`s, so they remain false as stated — what this
  part provides is the concrete model on which a *restated* theorem
  (for `lioModel`) could be pursued. See the README's "Proof status"
  section for the updated assessment.

  Sources: paper §3 (Fig. 3 LIO rules, Fig. 4 store/fetch, Fig. 5
  adversary interactions and low steps), §4.1 (category keys, layered
  encryption, concatenated signatures, serialization), §4.2 / Fig. 6–7
  (real store semantics, low-step relation, the `step^ℓ_P`
  metafunction), App. A.4 (remaining LIO rules, evaluation contexts),
  A.5 (low equivalence), A.6 (ideal Clio semantics), A.7
  (serialization), A.8 (real Clio semantics, keystore functions).
  The original LIO paper (Stefan et al., "Flexible Dynamic Information
  Flow Control", ESORICS 2011) is the background for the term language;
  Clio's presentation is followed where it differs.

  File-layout note: this file is self-contained (no imports, no Lakefile;
  checked by plain `lean CTAGame.lean`), so it cannot import the label
  machinery of `Clio.lean`. The small subset of `Clio.lean` Parts 1–3
  that the semantics needs (CNF formulas, semantic implication, DC
  labels, keystore functions) is therefore restated here, with the same
  statements and proofs, in §12.1. Keep the two in sync; a future Lake
  refactor should unify them into one imported module. The bridge:
  §12.1's `Label`/`labelLe`/`labelJoin`/`maxFormula`/`startLabel`/
  `clearanceLabel`/`authorityLabel` are the same definitions as
  `Clio.lean`'s, and the label-level `Step` of `Clio.lean` Part 4 is
  the label projection of the term-level `LIOStep` of §12.3 below:
  every `LIOStep` rule's label effect is exactly one of `Clio.lean`'s
  `Step` constructors (unlabel → join, reset → history, store/advPut
  → stored, lowerClearance, noop), and the floor invariant proved
  here (`lio_inv_step`) has the same shape as `Clio.lean`'s `inv_step`.
  One deliberate difference: `Clio.lean`'s keystore stores only the
  private key (`Option String`) per principal, while §12.1's keystore
  stores the full key pair `(PubKey × Option PrivKey)` — the public
  key is needed for encryption and for the game's `pub(P)`.

  Sections: §12.1 concrete DC labels; §12.2 the term language and
  evaluation contexts; §12.3 the pure step relation and the floor
  invariant; §12.4 the ideal store layer; §12.5 serialization
  (category keys, layered encryption/signatures, the codec);
  §12.6 decidable implication and the low test; §12.7 the real
  layer (`realStepFn`, low steps, `step^ℓ_P`) and the model wiring
  (`lioModel`); §12.8 a toy instance that actually steps.

  Deviations from the paper, decided while encoding (see the relevant
  sections for details):
  * Fetch-Valid returns the stored labeled value with its own label
    (requiring `l ⊑ ld`); the main-text Fig. 4 extraction reads
    `return ⟨v : ld⟩`, but App. A.6/A.8's `got τ ⟨v : l₁⟩ at vₖ`
    events carry the stored label, so the stored label is used.
  * The term-level label-comparison operator `l₁ ⊑ l₂` of App. A.4 is
    omitted: with semantic implication it is not computable as stated
    (a decidable check over the finite principal set would be needed);
    the join/meet operators, which are computable list operations,
    are included.
  * Category keys (App. A.7's `create_ck`/`fetch_ck`, with lazy
    creation and store-backed fetch) are identified with a member
    principal's key pair from the keystore; the lazy-creation
    machinery is abstracted away (see §12.5).
  * The store layer is stated for cryptosystems with `Cipher = Msg`:
    the sketch's `Cryptosystem` separates `Msg` from `Cipher`, but
    layered encryption needs to encrypt a ciphertext again, so the
    paper's encryption is bitstring-to-bitstring (see §12.5).
  * A stuck configuration (no redex, or a failed premise) self-loops
    in `realStepFn` instead of returning the empty distribution, and
    `runUntilLow`/`stepP` carry a fuel bound of 1024 per low step —
    the paper assumes programs always take `j` low steps and gives
    no such bound (see §12.7).
  * `Values_P(R)` (used by `freshHighValue`) deserializes each entry
    with version floor 0; replay protection via the version map is
    not tracked there (see §12.7).
  * `CryptoCorrect` (dec ∘ enc = id, verify ∘ sign = true) is a
    predicate, not a structure field: adding a field would break the
    audit's `emptyCryptosystem`/`constCryptosystem` (see §12.5).

  Soundness proved here: `pureStep_sound` (every pure step the
  function takes is a `LIOStep`), `findRedex_ok` / `findRedex_plug`
  (the redex search returns a well-formed context that really
  decomposes the term). NOT proved: `realStepFn_sound` (each real
  step's outcome reachable by `LIOReach`) — the case analysis over
  the store/fetch branches is future work; the prerequisites are
  all in place. One bug found and fixed while proving the redex
  lemmas: the first `findRedexInner` descended into subterms but
  never checked whether a subterm was itself a redex, so nested
  redexes were never found — it now checks `isRedex` at each
  descent point, pinned by `toyRealStoreNested`. -/

/-! #### §12.1 — Concrete DC labels (mirrors `Clio.lean` Parts 1–3) -/

/-- A principal is identified by name. -/
abbrev Principal := String

/-- A clause is a disjunction of principals. -/
abbrev Clause := List Principal

/-- A CNF formula is a conjunction of clauses. -/
abbrev CNF := List Clause

/-- A clause is true under an assignment iff some principal in it is. -/
def evalClause (v : Principal → Bool) (cl : Clause) : Bool := cl.any v

/-- A CNF formula is true iff every clause in it is. -/
def evalCNF (v : Principal → Bool) (F : CNF) : Bool := F.all (evalClause v)

/-- Semantic implication: every assignment making `F` true makes `G` true. -/
def imp (F G : CNF) : Prop := ∀ v, evalCNF v F = true → evalCNF v G = true

/-- Conjunction of CNF formulas is list append. -/
def cand (F G : CNF) : CNF := F ++ G

/-- Disjunction of CNF formulas is the pairwise union of clauses. -/
def cor (F G : CNF) : CNF := F.bind fun cl => G.map fun dl => cl ++ dl

/-- ⊤ as a CNF formula: the empty conjunction. -/
def ctop : CNF := []

/-- ⊥ as a CNF formula: the single empty clause. -/
def cbot : CNF := [[]]

theorem evalClause_append (v : Principal → Bool) (cl dl : Clause) :
    evalClause v (cl ++ dl) = (evalClause v cl || evalClause v dl) := by
  unfold evalClause
  induction cl with
  | nil => simp
  | cons a cl ih => simp [List.any_cons, ih, Bool.or_assoc]

theorem evalClause_singleton (v : Principal → Bool) (p : Principal) :
    evalClause v [p] = v p := by simp [evalClause]

theorem evalCNF_cand (v : Principal → Bool) (F G : CNF) :
    evalCNF v (cand F G) = (evalCNF v F && evalCNF v G) := by
  unfold evalCNF cand
  induction F with
  | nil => simp
  | cons cl F ih => simp [List.all_cons, ih, Bool.and_assoc]

theorem evalCNF_top (v : Principal → Bool) : evalCNF v ctop = true := rfl

theorem evalCNF_bot (v : Principal → Bool) : evalCNF v cbot = false := rfl

theorem evalCNF_eq_true (v : Principal → Bool) (F : CNF) :
    evalCNF v F = true ↔ ∀ cl ∈ F, evalClause v cl = true :=
  List.all_eq_true

/-- If a formula is false, some clause in it is false. -/
theorem evalCNF_eq_false (v : Principal → Bool) (F : CNF) :
    evalCNF v F = false → ∃ cl ∈ F, evalClause v cl = false := by
  induction F with
  | nil => intro h; simp [evalCNF] at h
  | cons cl F ih =>
      intro h
      simp only [evalCNF, List.all_cons] at h
      by_cases hc : evalClause v cl = true
      · have hF : evalCNF v F = false := by
          rw [hc] at h; simpa using h
        obtain ⟨cl', hmem, hfalse⟩ := ih hF
        exact ⟨cl', List.mem_cons_of_mem _ hmem, hfalse⟩
      · have hcl : evalClause v cl = false := by
          cases hclv : evalClause v cl with
          | true => exact absurd hclv hc
          | false => rfl
        exact ⟨cl, List.mem_cons_self _ _, hcl⟩

/-- A clause of the disjunction is a union of a clause from each side. -/
theorem mem_cor {cl dl : Clause} {F G : CNF}
    (hcl : cl ∈ F) (hdl : dl ∈ G) : cl ++ dl ∈ cor F G := by
  unfold cor
  rw [List.mem_bind]
  exact ⟨cl, hcl, by rw [List.mem_map]; exact ⟨dl, hdl, rfl⟩⟩

/-- If the left side of a disjunction is true, so is the disjunction. -/
theorem evalCNF_cor_of_left (v : Principal → Bool) {F G : CNF}
    (hF : evalCNF v F = true) : evalCNF v (cor F G) = true := by
  rw [evalCNF_eq_true] at hF ⊢
  intro cl hcl
  unfold cor at hcl
  rw [List.mem_bind] at hcl
  obtain ⟨a, ha, hmem⟩ := hcl
  rw [List.mem_map] at hmem
  obtain ⟨b, -, hEq⟩ := hmem
  rw [← hEq, evalClause_append, hF a ha]
  simp

/-- If the right side of a disjunction is true, so is the disjunction. -/
theorem evalCNF_cor_of_right (v : Principal → Bool) {F G : CNF}
    (hG : evalCNF v G = true) : evalCNF v (cor F G) = true := by
  rw [evalCNF_eq_true] at hG ⊢
  intro cl hcl
  unfold cor at hcl
  rw [List.mem_bind] at hcl
  obtain ⟨a, -, hmem⟩ := hcl
  rw [List.mem_map] at hmem
  obtain ⟨b, hb, hEq⟩ := hmem
  rw [← hEq, evalClause_append, hG b hb]
  simp

/-- If a disjunction is false, both sides are false. -/
theorem evalCNF_cor_false_of (v : Principal → Bool) {F G : CNF}
    (hF : evalCNF v F = false) (hG : evalCNF v G = false) :
    evalCNF v (cor F G) = false := by
  obtain ⟨a, ha, hfa⟩ := evalCNF_eq_false v F hF
  obtain ⟨b, hb, hfb⟩ := evalCNF_eq_false v G hG
  have hmem : a ++ b ∈ cor F G := mem_cor ha hb
  have hfalse : evalClause v (a ++ b) = false := by
    rw [evalClause_append, hfa, hfb]; rfl
  by_cases h : evalCNF v (cor F G) = true
  · rw [evalCNF_eq_true] at h
    rw [h _ hmem] at hfalse
    exact absurd hfalse (by simp)
  · cases hcor : evalCNF v (cor F G) with
    | true => exact absurd hcor h
    | false => rfl

/-- Evaluation of a disjunction is the disjunction of the evaluations. -/
theorem evalCNF_cor (v : Principal → Bool) (F G : CNF) :
    evalCNF v (cor F G) = (evalCNF v F || evalCNF v G) := by
  cases hF : evalCNF v F with
  | true =>
      rw [evalCNF_cor_of_left v hF]; simp
  | false =>
      cases hG : evalCNF v G with
      | true =>
          rw [evalCNF_cor_of_right v hG]; simp
      | false =>
          rw [evalCNF_cor_false_of v hF hG]; simp

theorem imp_refl (F : CNF) : imp F F := fun _ h => h

theorem imp_trans {F G H : CNF} (hFG : imp F G) (hGH : imp G H) :
    imp F H := fun v hF => hGH v (hFG v hF)

theorem imp_or_left (F G : CNF) : imp F (cor F G) :=
  fun v hF => evalCNF_cor_of_left v hF

theorem imp_or_right (F G : CNF) : imp G (cor F G) :=
  fun v hG => evalCNF_cor_of_right v hG

theorem imp_and_left (F G : CNF) : imp (cand F G) F := by
  intro v h
  rw [evalCNF_cand, Bool.and_eq_true] at h
  exact h.1

theorem imp_and_right (F G : CNF) : imp (cand F G) G := by
  intro v h
  rw [evalCNF_cand, Bool.and_eq_true] at h
  exact h.2

theorem imp_cand_intro {F G H : CNF} (hFG : imp F G) (hFH : imp F H) :
    imp F (cand G H) := by
  intro v hF
  rw [evalCNF_cand, Bool.and_eq_true]
  exact ⟨hFG v hF, hFH v hF⟩

theorem imp_cor_elim {F G H : CNF} (hFH : imp F H) (hGH : imp G H) :
    imp (cor F G) H := by
  intro v h
  rw [evalCNF_cor] at h
  cases h' : evalCNF v F with
  | true => exact hFH v h'
  | false =>
      have hG : evalCNF v G = true := by
        cases hG' : evalCNF v G with
        | true => rfl
        | false => rw [h', hG'] at h; exact absurd h (by simp)
      exact hGH v hG

theorem imp_top (F : CNF) : imp F ctop := fun _ _ => evalCNF_top _

theorem imp_bot (F : CNF) : imp cbot F := by
  intro v h
  rw [evalCNF_bot] at h
  exact absurd h (by simp)

/-- A DC label: confidentiality, integrity and availability formulas
    (App. A.1). -/
structure Label where
  C : CNF
  I : CNF
  A : CNF
  deriving DecidableEq, Repr

/-- Confidentiality flows: `C ⊑C C'` iff `C' ⇒ C`. -/
def confLe (C C' : CNF) : Prop := imp C' C

/-- Integrity flows: `I ⊑I I'` iff `I ⇒ I'`. -/
def intLe (I I' : CNF) : Prop := imp I I'

/-- Availability flows: `A ⊑A A'` iff `A ⇒ A'`. -/
def availLe (A A' : CNF) : Prop := imp A A'

/-- Label flows: `l ⊑ l'` iff `C(l') ⇒ C(l)`, `I(l) ⇒ I(l')` and
    `A(l) ⇒ A(l')` (App. A.1). -/
def labelLe (l l' : Label) : Prop :=
  confLe l.C l'.C ∧ intLe l.I l'.I ∧ availLe l.A l'.A

/-- Label join: confidentiality conjoins, integrity and availability
    disjoin (App. A.1). -/
def labelJoin (l l' : Label) : Label :=
  ⟨cand l.C l'.C, cor l.I l'.I, cor l.A l'.A⟩

/-- Label meet: confidentiality disjoins, integrity and availability
    conjoin (App. A.1). -/
def labelMeet (l l' : Label) : Label :=
  ⟨cor l.C l'.C, cand l.I l'.I, cand l.A l'.A⟩

theorem labelLe_refl (l : Label) : labelLe l l :=
  ⟨imp_refl _, imp_refl _, imp_refl _⟩

theorem labelLe_trans {l l' l'' : Label}
    (h1 : labelLe l l') (h2 : labelLe l' l'') : labelLe l l'' :=
  ⟨imp_trans h2.1 h1.1, imp_trans h1.2.1 h2.2.1, imp_trans h1.2.2 h2.2.2⟩

theorem labelLe_join_left (l l' : Label) : labelLe l (labelJoin l l') :=
  ⟨imp_and_left _ _, imp_or_left _ _, imp_or_left _ _⟩

theorem labelLe_join_right (l l' : Label) : labelLe l' (labelJoin l l') :=
  ⟨imp_and_right _ _, imp_or_right _ _, imp_or_right _ _⟩

/-- A keystore maps a principal to its public key and its private key,
    if known (⊥) (paper §4.1). Unlike `Clio.lean`'s keystore, the public
    key is carried too: encryption and the game's `pub(P)` need it. -/
abbrev Keystore (PubKey PrivKey : Type) :=
  List (Principal × (PubKey × Option PrivKey))

/-- All principals in the keystore's domain. -/
def domPrins {PubKey PrivKey : Type} (P : Keystore PubKey PrivKey) :
    List Principal := P.map Prod.fst

/-- Principals whose private key the keystore holds. -/
def privPrins {PubKey PrivKey : Type} (P : Keystore PubKey PrivKey) :
    List Principal :=
  (P.filter (fun e => e.2.2.isSome)).map Prod.fst

/-- min(P): the disjunction of all principals in the domain (App. A.8). -/
def minFormula {PubKey PrivKey : Type} (P : Keystore PubKey PrivKey) :
    CNF := [domPrins P]

/-- max(P): the conjunction of the principals with private keys
    (App. A.8). -/
def maxFormula {PubKey PrivKey : Type} (P : Keystore PubKey PrivKey) :
    CNF := (privPrins P).map fun p => [p]

/-- Start(P) = ⟨min(P), max(P), max(P)⟩ (App. A.8). -/
def startLabel {PubKey PrivKey : Type} (P : Keystore PubKey PrivKey) :
    Label :=
  ⟨minFormula P, maxFormula P, maxFormula P⟩

/-- Clr(P) = ⟨max(P), min(P), min(P)⟩ (App. A.8). -/
def clearanceLabel {PubKey PrivKey : Type}
    (P : Keystore PubKey PrivKey) : Label :=
  ⟨maxFormula P, minFormula P, minFormula P⟩

/-- authorityOf(P) = ⟨max(P), max(P), max(P)⟩ (App. A.8). -/
def authorityLabel {PubKey PrivKey : Type}
    (P : Keystore PubKey PrivKey) : Label :=
  ⟨maxFormula P, maxFormula P, maxFormula P⟩

/-- `I(l) ⊑I p`: the integrity of `l` implies the principal `p`
    (the §5.2 win condition is `I(l₁) ⊑I p`). -/
def intImplies (l : Label) (p : Principal) : Prop := imp l.I [[p]]

/-! #### §12.2 — The LIO term language (Fig. 3, App. A.4)

  De Bruijn indices for bound variables. `done t` is the paper's
  `t_CLIO`: a completed computation yielding (the value term) `t`.
  `comp l₁ l₃ l₂ t` is the paper's compartment form `l₁{l₂ t}` (with
  the saved clearance `l₃` — the extraction shows the reset rule
  restoring `⟨l₁, l₃⟩`): it records the label and clearance saved on
  entering `toLabeled`, and the target label `l₂`. -/

/-- Ground values: everything except functions and Clio computations
    (§3). Labeled ground values are `labeled v l`; labeled values must
    contain only ground values. -/
inductive Val where
  | unit : Val
  | bool : Bool → Val
  | str : String → Val
  | pair : Val → Val → Val
  | labeled : Val → Label → Val
  deriving DecidableEq, Repr

/-- A coarse type tag for a ground value, used by low equivalence
    (App. A.5 requires `typeOf v₁ = typeOf v₂` when values may differ). -/
def valType : Val → String
  | .unit => "unit"
  | .bool _ => "bool"
  | .str _ => "str"
  | .pair _ _ => "pair"
  | .labeled _ _ => "labeled"

/-- LIO / Clio terms, de Bruijn indices. The `⊑` label-comparison
    operator of App. A.4 is omitted (see the Part 12 header); the
    join/meet operators are `joinOp` / `meetOp`. -/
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

/-- Shift free variables `≥ c` up by one (capture-avoiding substitution
    machinery). -/
def Term.shift : Nat → Term → Term
  | c, .var n => if n < c then .var n else .var (n + 1)
  | c, .lam t => .lam (Term.shift (c + 1) t)
  | c, .app t1 t2 => .app (Term.shift c t1) (Term.shift c t2)
  | c, .fix t => .fix (Term.shift (c + 1) t)
  | c, .if_ t1 t2 t3 => .if_ (Term.shift c t1) (Term.shift c t2) (Term.shift c t3)
  | c, .ret t => .ret (Term.shift c t)
  | c, .done t => .done (Term.shift c t)
  | c, .bind t1 t2 => .bind (Term.shift c t1) (Term.shift c t2)
  | c, .label t1 t2 => .label (Term.shift c t1) (Term.shift c t2)
  | c, .labelOf t => .labelOf (Term.shift c t)
  | c, .unlabel t => .unlabel (Term.shift c t)
  | c, .lowerClearance t => .lowerClearance (Term.shift c t)
  | c, .toLabeled t1 t2 => .toLabeled (Term.shift c t1) (Term.shift c t2)
  | c, .comp l1 l3 l2 t => .comp l1 l3 l2 (Term.shift c t)
  | c, .store t1 t2 => .store (Term.shift c t1) (Term.shift c t2)
  | c, .fetch t1 t2 => .fetch (Term.shift c t1) (Term.shift c t2)
  | c, .joinOp t1 t2 => .joinOp (Term.shift c t1) (Term.shift c t2)
  | c, .meetOp t1 t2 => .meetOp (Term.shift c t1) (Term.shift c t2)
  | _, .getLabel => .getLabel
  | _, .getClearance => .getClearance
  | _, .labLit l => .labLit l
  | _, .val v => .val v

/-- Substitute `s` for variable `n` in `t`. -/
def Term.subst : Term → Nat → Term → Term
  | .var m, n, s => if m = n then s else if m > n then .var (m - 1) else .var m
  | .lam t, n, s => .lam (Term.subst t (n + 1) (Term.shift 0 s))
  | .fix t, n, s => .fix (Term.subst t (n + 1) (Term.shift 0 s))
  | .app t1 t2, n, s => .app (Term.subst t1 n s) (Term.subst t2 n s)
  | .if_ t1 t2 t3, n, s => .if_ (Term.subst t1 n s) (Term.subst t2 n s) (Term.subst t3 n s)
  | .ret t, n, s => .ret (Term.subst t n s)
  | .done t, n, s => .done (Term.subst t n s)
  | .bind t1 t2, n, s => .bind (Term.subst t1 n s) (Term.subst t2 n s)
  | .label t1 t2, n, s => .label (Term.subst t1 n s) (Term.subst t2 n s)
  | .labelOf t, n, s => .labelOf (Term.subst t n s)
  | .unlabel t, n, s => .unlabel (Term.subst t n s)
  | .lowerClearance t, n, s => .lowerClearance (Term.subst t n s)
  | .toLabeled t1 t2, n, s => .toLabeled (Term.subst t1 n s) (Term.subst t2 n s)
  | .comp l1 l3 l2 t, n, s => .comp l1 l3 l2 (Term.subst t n s)
  | .store t1 t2, n, s => .store (Term.subst t1 n s) (Term.subst t2 n s)
  | .fetch t1 t2, n, s => .fetch (Term.subst t1 n s) (Term.subst t2 n s)
  | .joinOp t1 t2, n, s => .joinOp (Term.subst t1 n s) (Term.subst t2 n s)
  | .meetOp t1 t2, n, s => .meetOp (Term.subst t1 n s) (Term.subst t2 n s)
  | .getLabel, _, _ => .getLabel
  | .getClearance, _, _ => .getClearance
  | .labLit l, _, _ => .labLit l
  | .val v, _, _ => .val v

/-- Values: ground values, functions, label literals, and completed
    computations (`t_CLIO`). -/
def isValue : Term → Bool
  | .val _ => true
  | .lam _ => true
  | .labLit _ => true
  | .done _ => true
  | _ => false

/-- Evaluation contexts (App. A.4), restricted to the implemented
    constructs. In `appR` / `labelR` / `storeR` / `fetchR` / `joinR` /
    `meetR` the stored term is the already-evaluated (value) side; see
    `ECtx.ok`. -/
inductive ECtx where
  | hole : ECtx
  | appL : ECtx → Term → ECtx
  | appR : Term → ECtx → ECtx
  | ifC : ECtx → Term → Term → ECtx
  | bindL : ECtx → Term → ECtx
  | labelL : ECtx → Term → ECtx
  | labelR : Term → ECtx → ECtx
  | labelOfC : ECtx → ECtx
  | unlabelC : ECtx → ECtx
  | lowerClearanceC : ECtx → ECtx
  | toLabeledL : ECtx → Term → ECtx
  | compC : Label → Label → Label → ECtx → ECtx
  | storeL : ECtx → Term → ECtx
  | storeR : Term → ECtx → ECtx
  | fetchL : ECtx → Term → ECtx
  | fetchR : Term → ECtx → ECtx
  | joinL : ECtx → Term → ECtx
  | joinR : Term → ECtx → ECtx
  | meetL : ECtx → Term → ECtx
  | meetR : Term → ECtx → ECtx

/-- Plug a term into a context's hole. -/
def plug : ECtx → Term → Term
  | .hole, t => t
  | .appL E t2, t => .app (plug E t) t2
  | .appR v E, t => .app v (plug E t)
  | .ifC E t2 t3, t => .if_ (plug E t) t2 t3
  | .bindL E t2, t => .bind (plug E t) t2
  | .labelL E t2, t => .label (plug E t) t2
  | .labelR v E, t => .label v (plug E t)
  | .labelOfC E, t => .labelOf (plug E t)
  | .unlabelC E, t => .unlabel (plug E t)
  | .lowerClearanceC E, t => .lowerClearance (plug E t)
  | .toLabeledL E t2, t => .toLabeled (plug E t) t2
  | .compC l1 l3 l2 E, t => .comp l1 l3 l2 (plug E t)
  | .storeL E t2, t => .store (plug E t) t2
  | .storeR v E, t => .store v (plug E t)
  | .fetchL E t2, t => .fetch (plug E t) t2
  | .fetchR v E, t => .fetch v (plug E t)
  | .joinL E t2, t => .joinOp (plug E t) t2
  | .joinR v E, t => .joinOp v (plug E t)
  | .meetL E t2, t => .meetOp (plug E t) t2
  | .meetR v E, t => .meetOp v (plug E t)

/-- A context is well-formed when every "right" position holds a value,
    as the paper's grammar requires (`v E` positions). The step
    relation's congruence rule requires `ok`. -/
def ECtx.ok : ECtx → Bool
  | .hole => true
  | .appL E _ => E.ok
  | .appR v E => isValue v && E.ok
  | .ifC E _ _ => E.ok
  | .bindL E _ => E.ok
  | .labelL E _ => E.ok
  | .labelR v E => isValue v && E.ok
  | .labelOfC E => E.ok
  | .unlabelC E => E.ok
  | .lowerClearanceC E => E.ok
  | .toLabeledL E _ => E.ok
  | .compC _ _ _ E => E.ok
  | .storeL E _ => E.ok
  | .storeR v E => isValue v && E.ok
  | .fetchL E _ => E.ok
  | .fetchR v E => isValue v && E.ok
  | .joinL E _ => E.ok
  | .joinR v E => isValue v && E.ok
  | .meetL E _ => E.ok
  | .meetR v E => isValue v && E.ok

/-- The labels saved by compartment forms in a term — the history the
    `reset` rule restores from. The floor invariant (§12.3) tracks
    these: every saved label's integrity is bounded by `max(P0)`. -/
def compLabels : Term → List Label
  | .var _ => []
  | .lam t => compLabels t
  | .app t1 t2 => compLabels t1 ++ compLabels t2
  | .fix t => compLabels t
  | .if_ t1 t2 t3 => compLabels t1 ++ compLabels t2 ++ compLabels t3
  | .ret t => compLabels t
  | .done t => compLabels t
  | .bind t1 t2 => compLabels t1 ++ compLabels t2
  | .label t1 t2 => compLabels t1 ++ compLabels t2
  | .labelOf t => compLabels t
  | .unlabel t => compLabels t
  | .lowerClearance t => compLabels t
  | .toLabeled t1 t2 => compLabels t1 ++ compLabels t2
  | .comp l1 _ _ t => l1 :: compLabels t
  | .store t1 t2 => compLabels t1 ++ compLabels t2
  | .fetch t1 t2 => compLabels t1 ++ compLabels t2
  | .joinOp t1 t2 => compLabels t1 ++ compLabels t2
  | .meetOp t1 t2 => compLabels t1 ++ compLabels t2
  | _ => []

/-- The saved labels contributed by a context itself. -/
def compLabelsECtx : ECtx → List Label
  | .hole => []
  | .appL E t2 => compLabelsECtx E ++ compLabels t2
  | .appR v E => compLabels v ++ compLabelsECtx E
  | .ifC E t2 t3 => compLabelsECtx E ++ compLabels t2 ++ compLabels t3
  | .bindL E t2 => compLabelsECtx E ++ compLabels t2
  | .labelL E t2 => compLabelsECtx E ++ compLabels t2
  | .labelR v E => compLabels v ++ compLabelsECtx E
  | .labelOfC E => compLabelsECtx E
  | .unlabelC E => compLabelsECtx E
  | .lowerClearanceC E => compLabelsECtx E
  | .toLabeledL E t2 => compLabelsECtx E ++ compLabels t2
  | .compC l1 _ _ E => l1 :: compLabelsECtx E
  | .storeL E t2 => compLabelsECtx E ++ compLabels t2
  | .storeR v E => compLabels v ++ compLabelsECtx E
  | .fetchL E t2 => compLabelsECtx E ++ compLabels t2
  | .fetchR v E => compLabels v ++ compLabelsECtx E
  | .joinL E t2 => compLabelsECtx E ++ compLabels t2
  | .joinR v E => compLabels v ++ compLabelsECtx E
  | .meetL E t2 => compLabelsECtx E ++ compLabels t2
  | .meetR v E => compLabels v ++ compLabelsECtx E

/-- Membership characterization of `compLabels` under plugging: a
    saved label in the plugged term comes either from the context
    itself or from the plugged term. (An *equation*
    `compLabels (plug E t) = compLabelsECtx E ++ compLabels t` is
    false — plugging interleaves the context's other subterms' labels
    with the hole's — so the statement is about membership, which is
    all the invariant needs.) -/
theorem compLabels_plug_mem (E : ECtx) (t : Term) (l : Label) :
    l ∈ compLabels (plug E t) ↔
      l ∈ compLabelsECtx E ∨ l ∈ compLabels t := by
  induction E with
  | hole => simp [plug, compLabels, compLabelsECtx]
  | appL E t2 ih =>
      simp only [plug, compLabels, compLabelsECtx, List.mem_append, ih]
      by_cases h1 : l ∈ compLabelsECtx E <;>
        by_cases h2 : l ∈ compLabels t <;>
        by_cases h3 : l ∈ compLabels t2 <;> simp_all
  | appR v E ih =>
      simp only [plug, compLabels, compLabelsECtx, List.mem_append, ih]
      by_cases h1 : l ∈ compLabels v <;>
        by_cases h2 : l ∈ compLabelsECtx E <;>
        by_cases h3 : l ∈ compLabels t <;> simp_all
  | ifC E t2 t3 ih =>
      simp only [plug, compLabels, compLabelsECtx, List.mem_append, ih]
      by_cases h1 : l ∈ compLabelsECtx E <;>
        by_cases h2 : l ∈ compLabels t <;>
        by_cases h3 : l ∈ compLabels t2 <;>
        by_cases h4 : l ∈ compLabels t3 <;> simp_all
  | bindL E t2 ih =>
      simp only [plug, compLabels, compLabelsECtx, List.mem_append, ih]
      by_cases h1 : l ∈ compLabelsECtx E <;>
        by_cases h2 : l ∈ compLabels t <;>
        by_cases h3 : l ∈ compLabels t2 <;> simp_all
  | labelL E t2 ih =>
      simp only [plug, compLabels, compLabelsECtx, List.mem_append, ih]
      by_cases h1 : l ∈ compLabelsECtx E <;>
        by_cases h2 : l ∈ compLabels t <;>
        by_cases h3 : l ∈ compLabels t2 <;> simp_all
  | labelR v E ih =>
      simp only [plug, compLabels, compLabelsECtx, List.mem_append, ih]
      by_cases h1 : l ∈ compLabels v <;>
        by_cases h2 : l ∈ compLabelsECtx E <;>
        by_cases h3 : l ∈ compLabels t <;> simp_all
  | labelOfC E ih =>
      simp only [plug, compLabels, compLabelsECtx, ih]
  | unlabelC E ih =>
      simp only [plug, compLabels, compLabelsECtx, ih]
  | lowerClearanceC E ih =>
      simp only [plug, compLabels, compLabelsECtx, ih]
  | toLabeledL E t2 ih =>
      simp only [plug, compLabels, compLabelsECtx, List.mem_append, ih]
      by_cases h1 : l ∈ compLabelsECtx E <;>
        by_cases h2 : l ∈ compLabels t <;>
        by_cases h3 : l ∈ compLabels t2 <;> simp_all
  | compC l1 l3 l2 E ih =>
      simp only [plug, compLabels, compLabelsECtx, List.mem_cons, ih]
      by_cases h1 : l = l1 <;>
        by_cases h2 : l ∈ compLabelsECtx E <;>
        by_cases h3 : l ∈ compLabels t <;> simp_all
  | storeL E t2 ih =>
      simp only [plug, compLabels, compLabelsECtx, List.mem_append, ih]
      by_cases h1 : l ∈ compLabelsECtx E <;>
        by_cases h2 : l ∈ compLabels t <;>
        by_cases h3 : l ∈ compLabels t2 <;> simp_all
  | storeR v E ih =>
      simp only [plug, compLabels, compLabelsECtx, List.mem_append, ih]
      by_cases h1 : l ∈ compLabels v <;>
        by_cases h2 : l ∈ compLabelsECtx E <;>
        by_cases h3 : l ∈ compLabels t <;> simp_all
  | fetchL E t2 ih =>
      simp only [plug, compLabels, compLabelsECtx, List.mem_append, ih]
      by_cases h1 : l ∈ compLabelsECtx E <;>
        by_cases h2 : l ∈ compLabels t <;>
        by_cases h3 : l ∈ compLabels t2 <;> simp_all
  | fetchR v E ih =>
      simp only [plug, compLabels, compLabelsECtx, List.mem_append, ih]
      by_cases h1 : l ∈ compLabels v <;>
        by_cases h2 : l ∈ compLabelsECtx E <;>
        by_cases h3 : l ∈ compLabels t <;> simp_all
  | joinL E t2 ih =>
      simp only [plug, compLabels, compLabelsECtx, List.mem_append, ih]
      by_cases h1 : l ∈ compLabelsECtx E <;>
        by_cases h2 : l ∈ compLabels t <;>
        by_cases h3 : l ∈ compLabels t2 <;> simp_all
  | joinR v E ih =>
      simp only [plug, compLabels, compLabelsECtx, List.mem_append, ih]
      by_cases h1 : l ∈ compLabels v <;>
        by_cases h2 : l ∈ compLabelsECtx E <;>
        by_cases h3 : l ∈ compLabels t <;> simp_all
  | meetL E t2 ih =>
      simp only [plug, compLabels, compLabelsECtx, List.mem_append, ih]
      by_cases h1 : l ∈ compLabelsECtx E <;>
        by_cases h2 : l ∈ compLabels t <;>
        by_cases h3 : l ∈ compLabels t2 <;> simp_all
  | meetR v E ih =>
      simp only [plug, compLabels, compLabelsECtx, List.mem_append, ih]
      by_cases h1 : l ∈ compLabels v <;>
        by_cases h2 : l ∈ compLabelsECtx E <;>
        by_cases h3 : l ∈ compLabels t <;> simp_all

/-! #### §12.3 — The pure LIO step relation (Fig. 3, Fig. 4, App. A.4) -/

/-- A configuration: current label, clearance, and the term being
    evaluated (§3: `⟨lcur, lclr | t⟩`). -/
structure LIOCfg where
  lcur : Label
  lclr : Label
  term : Term

/-- Store events (§3): `skip` (internal step), `put ⟨v : l⟩ at k`,
    `got ⟨v : l⟩ at k`, `nothing-at k`. (The `τ` annotation of `got`
    is dropped: the encoding is untyped.) -/
inductive Event where
  | skip : Event
  | put : Val → Label → Val → Event
  | got : Val → Label → Val → Event
  | nothing : Val → Event
  deriving DecidableEq, Repr

/-- The small-step relation `⟨lcur, lclr | t⟩ —α→ ⟨lcur', lclr' | t'⟩`
    (Fig. 3, Fig. 4, App. A.4), parameterized by the store level `ℓ`
    (only the store/fetch rules use it). The congruence rule propagates
    the full configuration through the context — App. A.4's extraction
    shows the inner step with unchanged labels, but that cannot be
    right for `unlabel` under a context, and the original LIO semantics
    propagates the configuration; the rule here does the same. -/
inductive LIOStep (ell : Label) : LIOCfg → Event → LIOCfg → Prop
  | beta {lcur lclr : Label} {t1 t2 : Term} (hv : isValue t2 = true) :
      LIOStep ell ⟨lcur, lclr, .app (.lam t1) t2⟩ .skip
        ⟨lcur, lclr, Term.subst t1 0 t2⟩
  | fix {lcur lclr : Label} {t : Term} :
      LIOStep ell ⟨lcur, lclr, .fix (.lam t)⟩ .skip
        ⟨lcur, lclr, Term.subst t 0 (.fix (.lam t))⟩
  | ifTrue {lcur lclr : Label} {t2 t3 : Term} :
      LIOStep ell ⟨lcur, lclr, .if_ (.val (.bool true)) t2 t3⟩ .skip
        ⟨lcur, lclr, t2⟩
  | ifFalse {lcur lclr : Label} {t2 t3 : Term} :
      LIOStep ell ⟨lcur, lclr, .if_ (.val (.bool false)) t2 t3⟩ .skip
        ⟨lcur, lclr, t3⟩
  | retStep {lcur lclr : Label} {v : Term} (hv : isValue v = true) :
      LIOStep ell ⟨lcur, lclr, .ret v⟩ .skip ⟨lcur, lclr, .done v⟩
  | bind {lcur lclr : Label} {v t2 : Term} :
      LIOStep ell ⟨lcur, lclr, .bind (.done v) t2⟩ .skip
        ⟨lcur, lclr, .app t2 v⟩
  | label {lcur lclr : Label} {l1 : Label} {v : Val}
      (h1 : labelLe lcur l1) (h2 : labelLe l1 lclr) :
      LIOStep ell ⟨lcur, lclr, .label (.labLit l1) (.val v)⟩ .skip
        ⟨lcur, lclr, .ret (.val (.labeled v l1))⟩
  | labelOf {lcur lclr : Label} {v : Val} {l : Label} :
      LIOStep ell ⟨lcur, lclr, .labelOf (.val (.labeled v l))⟩ .skip
        ⟨lcur, lclr, .ret (.labLit l)⟩
  | unlabel {lcur lclr : Label} {v : Val} {l : Label}
      (h : labelLe (labelJoin lcur l) lclr) :
      LIOStep ell ⟨lcur, lclr, .unlabel (.val (.labeled v l))⟩ .skip
        ⟨labelJoin lcur l, lclr, .ret (.val v)⟩
  | getLabel {lcur lclr : Label} :
      LIOStep ell ⟨lcur, lclr, .getLabel⟩ .skip
        ⟨lcur, lclr, .ret (.labLit lcur)⟩
  | getClearance {lcur lclr : Label} :
      LIOStep ell ⟨lcur, lclr, .getClearance⟩ .skip
        ⟨lcur, lclr, .ret (.labLit lclr)⟩
  | lowerClearance {lcur lclr : Label} {l1 : Label}
      (h1 : labelLe lcur l1) (h2 : labelLe l1 lclr) :
      LIOStep ell ⟨lcur, lclr, .lowerClearance (.labLit l1)⟩ .skip
        ⟨lcur, l1, .ret (.val .unit)⟩
  | labelJoinOp {lcur lclr : Label} {l1 l2 : Label} :
      LIOStep ell ⟨lcur, lclr, .joinOp (.labLit l1) (.labLit l2)⟩ .skip
        ⟨lcur, lclr, .labLit (labelJoin l1 l2)⟩
  | labelMeetOp {lcur lclr : Label} {l1 l2 : Label} :
      LIOStep ell ⟨lcur, lclr, .meetOp (.labLit l1) (.labLit l2)⟩ .skip
        ⟨lcur, lclr, .labLit (labelMeet l1 l2)⟩
  | toLabeled {lcur lclr : Label} {l1 : Label} {t : Term}
      (h1 : labelLe lcur l1) (h2 : labelLe l1 lclr) :
      LIOStep ell ⟨lcur, lclr, .toLabeled (.labLit l1) t⟩ .skip
        ⟨lcur, lclr, .comp lcur lclr l1 t⟩
  | reset {lcur lclr : Label} {l1 l3 l2 : Label} {v : Term}
      (h : labelLe lcur l2) :
      LIOStep ell ⟨lcur, lclr, .comp l1 l3 l2 (.done v)⟩ .skip
        ⟨l1, l3, .label (.labLit l2) v⟩
  | store {lcur lclr : Label} {k : Val} {v : Val} {l1 : Label}
      (h1 : labelLe lcur ell) (h2 : labelLe lcur l1) :
      LIOStep ell ⟨lcur, lclr, .store (.val k) (.val (.labeled v l1))⟩
        (.put v l1 k) ⟨lcur, lclr, .ret (.val .unit)⟩
  | fetchValid {lcur lclr : Label} {k : Val} {vd : Val} {ld : Label}
      {v : Val} {l : Label}
      (hA : availLe ell.A ld.A) (h : labelLe l ld) :
      LIOStep ell ⟨lcur, lclr, .fetch (.val k) (.val (.labeled vd ld))⟩
        (.got v l k) ⟨lcur, lclr, .ret (.val (.labeled v l))⟩
  | fetchInvalidNothing {lcur lclr : Label} {k : Val} {vd : Val} {ld : Label}
      (hA : availLe ell.A ld.A) :
      LIOStep ell ⟨lcur, lclr, .fetch (.val k) (.val (.labeled vd ld))⟩
        (.nothing k) ⟨lcur, lclr, .ret (.val (.labeled vd ld))⟩
  | fetchInvalidLabel {lcur lclr : Label} {k : Val} {vd : Val} {ld : Label}
      {v : Val} {l : Label}
      (hA : availLe ell.A ld.A) (h : ¬ labelLe l ld) :
      LIOStep ell ⟨lcur, lclr, .fetch (.val k) (.val (.labeled vd ld))⟩
        (.got v l k) ⟨lcur, lclr, .ret (.val (.labeled vd ld))⟩
  | ctx {lcur lclr lcur' lclr' : Label} {t t' : Term} {E : ECtx}
      {α : Event} (hok : E.ok = true)
      (h : LIOStep ell ⟨lcur, lclr, t⟩ α ⟨lcur', lclr', t'⟩) :
      LIOStep ell ⟨lcur, lclr, plug E t⟩ α ⟨lcur', lclr', plug E t'⟩

/-- Shifting a term does not change its saved labels. -/
theorem compLabels_shift (c : Nat) (t : Term) :
    compLabels (Term.shift c t) = compLabels t := by
  induction t generalizing c with
  | var n => simp only [Term.shift, compLabels]; split <;> rfl
  | lam _t ih => exact ih (c + 1)
  | fix _t ih => exact ih (c + 1)
  | app t1 t2 ih1 ih2 => simp [Term.shift, compLabels, ih1, ih2]
  | if_ t1 t2 t3 ih1 ih2 ih3 => simp [Term.shift, compLabels, ih1, ih2, ih3]
  | ret _t ih => exact ih c
  | done _t ih => exact ih c
  | bind t1 t2 ih1 ih2 => simp [Term.shift, compLabels, ih1, ih2]
  | label t1 t2 ih1 ih2 => simp [Term.shift, compLabels, ih1, ih2]
  | labelOf _t ih => exact ih c
  | unlabel _t ih => exact ih c
  | lowerClearance _t ih => exact ih c
  | toLabeled t1 t2 ih1 ih2 => simp [Term.shift, compLabels, ih1, ih2]
  | comp l1 _l3 _l2 t ih => simp [Term.shift, compLabels, ih]
  | store t1 t2 ih1 ih2 => simp [Term.shift, compLabels, ih1, ih2]
  | fetch t1 t2 ih1 ih2 => simp [Term.shift, compLabels, ih1, ih2]
  | joinOp t1 t2 ih1 ih2 => simp [Term.shift, compLabels, ih1, ih2]
  | meetOp t1 t2 ih1 ih2 => simp [Term.shift, compLabels, ih1, ih2]
  | getLabel => rfl
  | getClearance => rfl
  | labLit l => rfl
  | val v => rfl

/-- Substituting into a term introduces no new saved labels: every
    saved label of the result comes from the term or the substitute. -/
theorem compLabels_subst_mem (t : Term) (n : Nat) (s : Term) (l : Label) :
    l ∈ compLabels (Term.subst t n s) →
      l ∈ compLabels t ∨ l ∈ compLabels s := by
  induction t generalizing n s with
  | var m =>
      intro h
      by_cases hm : m = n
      · subst hm
        simp only [Term.subst, ↓reduceIte] at h
        exact Or.inr h
      · have h2 : Term.subst (.var m) n s = .var (m - 1) ∨
            Term.subst (.var m) n s = .var m := by
          simp only [Term.subst, hm, ↓reduceIte]
          by_cases hm2 : m > n
          · rw [if_pos hm2]; exact Or.inl rfl
          · rw [if_neg hm2]; exact Or.inr rfl
        rcases h2 with h2 | h2 <;> rw [h2] at h <;> simp [compLabels] at h
  | lam t ih =>
      intro h
      simp only [Term.subst, compLabels] at h
      rcases ih (n + 1) (Term.shift 0 s) h with h | h
      · exact Or.inl h
      · rw [compLabels_shift] at h; exact Or.inr h
  | fix t ih =>
      intro h
      simp only [Term.subst, compLabels] at h
      rcases ih (n + 1) (Term.shift 0 s) h with h | h
      · exact Or.inl h
      · rw [compLabels_shift] at h; exact Or.inr h
  | app t1 t2 ih1 ih2 =>
      intro h
      simp only [Term.subst, compLabels, List.mem_append] at h ⊢
      rcases h with h | h
      · rcases ih1 n s h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      · rcases ih2 n s h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | if_ t1 t2 t3 ih1 ih2 ih3 =>
      intro h
      simp only [Term.subst, compLabels, List.mem_append] at h ⊢
      rcases h with h | h
      · rcases h with h | h
        · rcases ih1 n s h with h | h
          · exact Or.inl (Or.inl (Or.inl h))
          · exact Or.inr h
        · rcases ih2 n s h with h | h
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inr h
      · rcases ih3 n s h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | ret t ih =>
      intro h
      simp only [Term.subst, compLabels] at h ⊢
      exact ih n s h
  | done t ih =>
      intro h
      simp only [Term.subst, compLabels] at h ⊢
      exact ih n s h
  | bind t1 t2 ih1 ih2 =>
      intro h
      simp only [Term.subst, compLabels, List.mem_append] at h ⊢
      rcases h with h | h
      · rcases ih1 n s h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      · rcases ih2 n s h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | label t1 t2 ih1 ih2 =>
      intro h
      simp only [Term.subst, compLabels, List.mem_append] at h ⊢
      rcases h with h | h
      · rcases ih1 n s h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      · rcases ih2 n s h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | labelOf t ih =>
      intro h
      simp only [Term.subst, compLabels] at h ⊢
      exact ih n s h
  | unlabel t ih =>
      intro h
      simp only [Term.subst, compLabels] at h ⊢
      exact ih n s h
  | lowerClearance t ih =>
      intro h
      simp only [Term.subst, compLabels] at h ⊢
      exact ih n s h
  | toLabeled t1 t2 ih1 ih2 =>
      intro h
      simp only [Term.subst, compLabels, List.mem_append] at h ⊢
      rcases h with h | h
      · rcases ih1 n s h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      · rcases ih2 n s h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | comp l1 l3 l2 t ih =>
      intro h
      simp only [Term.subst, compLabels, List.mem_cons] at h ⊢
      rcases h with h | h
      · rw [h]; exact Or.inl (Or.inl rfl)
      · rcases ih n s h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | store t1 t2 ih1 ih2 =>
      intro h
      simp only [Term.subst, compLabels, List.mem_append] at h ⊢
      rcases h with h | h
      · rcases ih1 n s h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      · rcases ih2 n s h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | fetch t1 t2 ih1 ih2 =>
      intro h
      simp only [Term.subst, compLabels, List.mem_append] at h ⊢
      rcases h with h | h
      · rcases ih1 n s h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      · rcases ih2 n s h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | joinOp t1 t2 ih1 ih2 =>
      intro h
      simp only [Term.subst, compLabels, List.mem_append] at h ⊢
      rcases h with h | h
      · rcases ih1 n s h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      · rcases ih2 n s h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | meetOp t1 t2 ih1 ih2 =>
      intro h
      simp only [Term.subst, compLabels, List.mem_append] at h ⊢
      rcases h with h | h
      · rcases ih1 n s h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      · rcases ih2 n s h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | getLabel => intro h; simp [compLabels] at h
  | getClearance => intro h; simp [compLabels] at h
  | labLit l => intro h; simp [compLabels] at h
  | val v => intro h; simp [compLabels] at h

/-- The floor invariant for a pure configuration: the starting
    integrity `max(P0)` implies the current label's integrity and the
    integrity of every label saved by a compartment in the term. This
    is the analogue of `Clio.lean`'s `Inv`: its `hist` clause is the
    `compLabels` clause here (compartment forms are where saved labels
    live in the term language), and its `stored` clause is the store
    clause of the ideal layer (§12.4). -/
def LIOInv {PubKey PrivKey : Type} (P0 : Keystore PubKey PrivKey)
    (c : LIOCfg) : Prop :=
  imp (maxFormula P0) c.lcur.I ∧
  (∀ l ∈ compLabels c.term, imp (maxFormula P0) l.I)

/-- One pure step preserves the floor invariant. The `unlabel` case is
    the interesting one: the new integrity is `I(lcur) ∨ I(l)`, and the
    left disjunct is already implied by `max(P0)`. The `reset` case
    restores a saved label, which the `compLabels` clause bounds. -/
theorem lio_inv_step {PubKey PrivKey : Type}
    {P0 : Keystore PubKey PrivKey} {ell : Label}
    {c c' : LIOCfg} {α : Event} (hStep : LIOStep ell c α c') :
    LIOInv P0 c → LIOInv P0 c' := by
  induction hStep with
  | beta _hv =>
      intro hInv
      obtain ⟨hcur, hcomp⟩ := hInv
      refine ⟨hcur, fun l hl => ?_⟩
      rcases compLabels_subst_mem _ _ _ _ hl with h | h
      · exact hcomp l (List.mem_append_left _ h)
      · exact hcomp l (List.mem_append_right _ h)
  | fix =>
      intro hInv
      obtain ⟨hcur, hcomp⟩ := hInv
      refine ⟨hcur, fun l hl => ?_⟩
      rcases compLabels_subst_mem _ _ _ _ hl with h | h
      · exact hcomp l h
      · exact hcomp l h
  | ifTrue =>
      intro hInv
      obtain ⟨hcur, hcomp⟩ := hInv
      refine ⟨hcur, fun l hl => ?_⟩
      exact hcomp l (List.mem_append_left _
        (List.mem_append_right _ hl))
  | ifFalse =>
      intro hInv
      obtain ⟨hcur, hcomp⟩ := hInv
      refine ⟨hcur, fun l hl => ?_⟩
      exact hcomp l (List.mem_append_right _ hl)
  | retStep _hv =>
      intro hInv
      obtain ⟨hcur, hcomp⟩ := hInv
      exact ⟨hcur, hcomp⟩
  | bind =>
      intro hInv
      obtain ⟨hcur, hcomp⟩ := hInv
      refine ⟨hcur, fun l hl => ?_⟩
      rcases List.mem_append.mp hl with h | h
      · exact hcomp l (List.mem_append_right _ h)
      · exact hcomp l (List.mem_append_left _ h)
  | label _h1 _h2 =>
      intro hInv
      obtain ⟨hcur, _hcomp⟩ := hInv
      refine ⟨hcur, fun l hl => ?_⟩
      exact (List.not_mem_nil l hl).elim
  | labelOf =>
      intro hInv
      obtain ⟨hcur, _hcomp⟩ := hInv
      refine ⟨hcur, fun l hl => ?_⟩
      exact (List.not_mem_nil l hl).elim
  | unlabel _h =>
      intro hInv
      obtain ⟨hcur, _hcomp⟩ := hInv
      refine ⟨imp_trans hcur (imp_or_left _ _), fun l hl => ?_⟩
      exact (List.not_mem_nil l hl).elim
  | getLabel =>
      intro hInv
      obtain ⟨hcur, _hcomp⟩ := hInv
      refine ⟨hcur, fun l hl => ?_⟩
      exact (List.not_mem_nil l hl).elim
  | getClearance =>
      intro hInv
      obtain ⟨hcur, _hcomp⟩ := hInv
      refine ⟨hcur, fun l hl => ?_⟩
      exact (List.not_mem_nil l hl).elim
  | lowerClearance _h1 _h2 =>
      intro hInv
      obtain ⟨hcur, _hcomp⟩ := hInv
      refine ⟨hcur, fun l hl => ?_⟩
      exact (List.not_mem_nil l hl).elim
  | labelJoinOp =>
      intro hInv
      obtain ⟨hcur, _hcomp⟩ := hInv
      refine ⟨hcur, fun l hl => ?_⟩
      exact (List.not_mem_nil l hl).elim
  | labelMeetOp =>
      intro hInv
      obtain ⟨hcur, _hcomp⟩ := hInv
      refine ⟨hcur, fun l hl => ?_⟩
      exact (List.not_mem_nil l hl).elim
  | toLabeled _h1 _h2 =>
      intro hInv
      obtain ⟨hcur, hcomp⟩ := hInv
      refine ⟨hcur, fun l hl => ?_⟩
      rcases List.mem_cons.mp hl with h | h
      · rw [h]; exact hcur
      · exact hcomp l h
  | reset _h =>
      intro hInv
      obtain ⟨_hcur, hcomp⟩ := hInv
      refine ⟨hcomp _ (List.mem_cons_self _ _), fun l hl => ?_⟩
      exact hcomp l (List.mem_cons_of_mem _ hl)
  | store _h1 _h2 =>
      intro hInv
      obtain ⟨hcur, _hcomp⟩ := hInv
      refine ⟨hcur, fun l hl => ?_⟩
      exact (List.not_mem_nil l hl).elim
  | fetchValid _hA _h =>
      intro hInv
      obtain ⟨hcur, _hcomp⟩ := hInv
      refine ⟨hcur, fun l hl => ?_⟩
      exact (List.not_mem_nil l hl).elim
  | fetchInvalidNothing _hA =>
      intro hInv
      obtain ⟨hcur, _hcomp⟩ := hInv
      refine ⟨hcur, fun l hl => ?_⟩
      exact (List.not_mem_nil l hl).elim
  | fetchInvalidLabel _hA _h =>
      intro hInv
      obtain ⟨hcur, _hcomp⟩ := hInv
      refine ⟨hcur, fun l hl => ?_⟩
      exact (List.not_mem_nil l hl).elim
  | ctx _hok _h ih =>
      rename_i lcur lclr lcur' lclr' t t' E _α
      intro hInv
      obtain ⟨hcur, hcomp⟩ := hInv
      have hInvInner : LIOInv P0 ⟨lcur, lclr, t⟩ :=
        ⟨hcur, fun l hl => hcomp l ((compLabels_plug_mem E t l).mpr (Or.inr hl))⟩
      obtain ⟨hcur', hcomp'⟩ := ih hInvInner
      refine ⟨hcur', fun l hl => ?_⟩
      rcases (compLabels_plug_mem E t' l).mp hl with h | h
      · exact hcomp l ((compLabels_plug_mem E t l).mpr (Or.inl h))
      · exact hcomp' l h

/-- Reachability: the reflexive-transitive closure of `LIOStep`. -/
inductive LIOReach (ell : Label) : LIOCfg → LIOCfg → Prop
  | refl {c : LIOCfg} : LIOReach ell c c
  | step {c c' c'' : LIOCfg} {α : Event} (h1 : LIOStep ell c α c')
      (h2 : LIOReach ell c' c'') : LIOReach ell c c''

/-- The floor invariant holds at every reachable configuration. -/
theorem lio_inv_reachable {PubKey PrivKey : Type}
    {P0 : Keystore PubKey PrivKey} {ell : Label}
    {c c' : LIOCfg} (h : LIOReach ell c c') (hInv : LIOInv P0 c) :
    LIOInv P0 c' := by
  induction h with
  | refl => exact hInv
  | step hStep _ ih => exact ih (lio_inv_step hStep hInv)

/-- The starting configuration of a computation over keystore `P0`. -/
def startLIOCfg {PubKey PrivKey : Type} (P0 : Keystore PubKey PrivKey)
    (t : Term) : LIOCfg :=
  ⟨startLabel P0, clearanceLabel P0, t⟩

/-- The invariant holds at the start, for a source term (one with no
    compartment forms — compartments are "only generated by
    intermediate reduction steps and are not valid source-level syntax",
    §3). The starting label's integrity is `max(P0)` itself. -/
theorem lio_inv_start {PubKey PrivKey : Type}
    {P0 : Keystore PubKey PrivKey} {t : Term} (h : compLabels t = []) :
    LIOInv P0 (startLIOCfg P0 t) := by
  refine ⟨imp_refl _, fun l hl => ?_⟩
  change l ∈ compLabels t at hl
  rw [h] at hl
  exact absurd hl (List.not_mem_nil l)

/-! #### §12.4 — The ideal store layer (Fig. 5, §3.1–3.2) -/

/-- The ideal store `σ : key → labeled value or ⊥` (§3.1). -/
abbrev IdealStore := Val → Option (Val × Label)

/-- Update an ideal store at one key. (This Lean 4.10.0 core has no
    `Function.update`; this is the same definition.) -/
def storeUpdate (σ : IdealStore) (k : Val) (x : Val × Label) : IdealStore :=
  fun k' => if k' = k then some x else σ k'

theorem storeUpdate_same (σ : IdealStore) (k : Val) (x : Val × Label) :
    storeUpdate σ k x k = some x := by simp [storeUpdate]

theorem storeUpdate_noteq {σ : IdealStore} {k k' : Val} (h : k' ≠ k)
    (x : Val × Label) :
    storeUpdate σ k x k' = σ k' := by simp [storeUpdate, h]

/-- An ideal step `⟨c, σ⟩ ⇝ ⟨c′, σ′⟩` (§3.1): a pure step whose event
    is realized against the ideal store. The `fetchValid` /
    `fetchInvalidLabel` distinction lives in the underlying `LIOStep`
    derivation (which label the step returns); both consult the same
    stored entry. -/
inductive IdealStep (ell : Label) : LIOCfg × IdealStore → LIOCfg × IdealStore → Prop
  | internal {c c' : LIOCfg} {σ : IdealStore}
      (h : LIOStep ell c .skip c') :
      IdealStep ell (c, σ) (c', σ)
  | store {c c' : LIOCfg} {σ : IdealStore} {k : Val} {v : Val} {l : Label}
      (h : LIOStep ell c (.put v l k) c') :
      IdealStep ell (c, σ) (c', storeUpdate σ k (v, l))
  | fetchValid {c c' : LIOCfg} {σ : IdealStore} {k : Val} {v : Val} {l : Label}
      (hσ : σ k = some (v, l))
      (h : LIOStep ell c (.got v l k) c') :
      IdealStep ell (c, σ) (c', σ)
  | fetchInvalidNothing {c c' : LIOCfg} {σ : IdealStore} {k : Val}
      (hσ : σ k = none)
      (h : LIOStep ell c (.nothing k) c') :
      IdealStep ell (c, σ) (c', σ)
  | fetchInvalidLabel {c c' : LIOCfg} {σ : IdealStore} {k : Val} {v : Val} {l : Label}
      (hσ : σ k = some (v, l))
      (h : LIOStep ell c (.got v l k) c') :
      IdealStep ell (c, σ) (c', σ)

/-- The floor invariant for the ideal layer: the pure invariant plus
    every stored label's integrity implied by `max(P0)`. This is the
    analogue of `Clio.lean`'s `Inv` (its `stored` clause). -/
def IdealInv {PubKey PrivKey : Type} (P0 : Keystore PubKey PrivKey)
    (cs : LIOCfg × IdealStore) : Prop :=
  LIOInv P0 cs.1 ∧
  (∀ k v l, cs.2 k = some (v, l) → imp (maxFormula P0) l.I)

/-- A store event only ever stores a label whose integrity is already
    implied by `max(P0)`: the store rule requires `lcur ⊑ l₁`, and the
    integrity component of `⊑` is covariant (`intLe I I' := imp I I'`).
    The event is generalized to a variable `α` with an equation
    hypothesis, since `induction` cannot use a non-variable index. -/
theorem lio_store_label {PubKey PrivKey : Type}
    {P0 : Keystore PubKey PrivKey} {ell : Label}
    {c c' : LIOCfg} {α : Event} (h : LIOStep ell c α c') :
    LIOInv P0 c → ∀ v l k, α = Event.put v l k → imp (maxFormula P0) l.I := by
  induction h with
  | store _h1 h2 =>
      intro _hInv v l k hα
      injection hα with _hv hl _hk
      subst hl
      exact imp_trans _hInv.1 h2.2.1
  | ctx _hok _h ih =>
      rename_i lcur lclr _lcur' _lclr' t _t' E α
      intro hInv v l k hα
      exact ih ⟨hInv.1, fun l' hl' =>
        hInv.2 l' ((compLabels_plug_mem E t l').mpr (Or.inr hl'))⟩ v l k hα
  | beta _hv => intro _hInv v l k hα; exact Event.noConfusion hα
  | fix => intro _hInv v l k hα; exact Event.noConfusion hα
  | ifTrue => intro _hInv v l k hα; exact Event.noConfusion hα
  | ifFalse => intro _hInv v l k hα; exact Event.noConfusion hα
  | retStep _hv => intro _hInv v l k hα; exact Event.noConfusion hα
  | bind => intro _hInv v l k hα; exact Event.noConfusion hα
  | label _h1 _h2 => intro _hInv v l k hα; exact Event.noConfusion hα
  | labelOf => intro _hInv v l k hα; exact Event.noConfusion hα
  | unlabel _h => intro _hInv v l k hα; exact Event.noConfusion hα
  | getLabel => intro _hInv v l k hα; exact Event.noConfusion hα
  | getClearance => intro _hInv v l k hα; exact Event.noConfusion hα
  | lowerClearance _h1 _h2 => intro _hInv v l k hα; exact Event.noConfusion hα
  | labelJoinOp => intro _hInv v l k hα; exact Event.noConfusion hα
  | labelMeetOp => intro _hInv v l k hα; exact Event.noConfusion hα
  | toLabeled _h1 _h2 => intro _hInv v l k hα; exact Event.noConfusion hα
  | reset _h => intro _hInv v l k hα; exact Event.noConfusion hα
  | fetchValid _hA _h => intro _hInv v l k hα; exact Event.noConfusion hα
  | fetchInvalidNothing _hA => intro _hInv v l k hα; exact Event.noConfusion hα
  | fetchInvalidLabel _hA _h => intro _hInv v l k hα; exact Event.noConfusion hα

/-- One ideal step preserves the floor invariant. -/
theorem inv_idealStep {PubKey PrivKey : Type}
    {P0 : Keystore PubKey PrivKey} {ell : Label}
    {cs cs' : LIOCfg × IdealStore}
    (h : IdealStep ell cs cs') (hInv : IdealInv P0 cs) : IdealInv P0 cs' := by
  obtain ⟨hLIO, hStore⟩ := hInv
  cases h with
  | internal hStep =>
      exact ⟨lio_inv_step hStep hLIO, hStore⟩
  | store hStep =>
      rename_i c c' σ k v l
      refine ⟨lio_inv_step hStep hLIO, fun k' v' l' hσ' => ?_⟩
      by_cases hkk : k' = k
      · subst hkk
        dsimp only at hσ'
        rw [storeUpdate_same] at hσ'
        simp only [Option.some.injEq, Prod.mk.injEq] at hσ'
        obtain ⟨rfl, rfl⟩ := hσ'
        exact lio_store_label hStep hLIO v l k' rfl
      · dsimp only at hσ'
        rw [storeUpdate_noteq hkk] at hσ'
        exact hStore k' v' l' hσ'
  | fetchValid _hσ hStep => exact ⟨lio_inv_step hStep hLIO, hStore⟩
  | fetchInvalidNothing _hσ hStep => exact ⟨lio_inv_step hStep hLIO, hStore⟩
  | fetchInvalidLabel _hσ hStep => exact ⟨lio_inv_step hStep hLIO, hStore⟩

/-- Adversary interactions (§3.2): `skip`, `put ⟨v : l⟩ at k` (the
    adversary writes a labeled value it constructed), `corrupt v₁ … vₙ`
    (the adversary deletes keys). -/
inductive AdvInt where
  | skip : AdvInt
  | put : Val → Label → Val → AdvInt
  | corrupt : List Val → AdvInt
  deriving DecidableEq, Repr

/-- Validity of an adversary interaction at store level `ℓ` (§3.2): an
    adversary `put` requires `I(ℓ) ⊑I I(l₁)` — the adversary may only
    write values whose integrity is at least the store level's. -/
def advValid (ell : Label) : AdvInt → Prop
  | .skip => True
  | .put _ l _ => imp ell.I l.I
  | .corrupt _ => True

/-- Apply one adversary interaction to an ideal configuration (§3.2). -/
def applyAdv (a : AdvInt) (cs : LIOCfg × IdealStore) : LIOCfg × IdealStore :=
  match a with
  | .skip => cs
  | .put v l k => (cs.1, storeUpdate cs.2 k (v, l))
  | .corrupt ks => (cs.1, fun k => if k ∈ ks then none else cs.2 k)

/-- A valid adversary interaction preserves the floor invariant. The
    `put` case needs the store level's integrity to be implied by
    `max(P0)` — true definitionally when `ℓ = authorityOf(P0)`, whose
    integrity is `max(P0)` itself — so it is a hypothesis here. -/
theorem inv_applyAdv {PubKey PrivKey : Type}
    {P0 : Keystore PubKey PrivKey} {ell : Label} {a : AdvInt}
    {cs : LIOCfg × IdealStore}
    (hEll : imp (maxFormula P0) ell.I) (hvalid : advValid ell a)
    (hInv : IdealInv P0 cs) : IdealInv P0 (applyAdv a cs) := by
  obtain ⟨hLIO, hStore⟩ := hInv
  cases a with
  | skip => exact ⟨hLIO, hStore⟩
  | put v l k =>
      refine ⟨hLIO, fun k' v' l' hσ' => ?_⟩
      by_cases hkk : k' = k
      · subst hkk
        simp only [applyAdv, storeUpdate_same] at hσ'
        simp only [Option.some.injEq, Prod.mk.injEq] at hσ'
        obtain ⟨rfl, rfl⟩ := hσ'
        exact imp_trans hEll hvalid
      · simp only [applyAdv, storeUpdate_noteq hkk] at hσ'
        exact hStore k' v' l' hσ'
  | corrupt ks =>
      refine ⟨hLIO, fun k' v' l' hσ' => ?_⟩
      simp only [applyAdv] at hσ'
      by_cases hmem : k' ∈ ks
      · rw [if_pos hmem] at hσ'
        exact Option.noConfusion hσ'
      · rw [if_neg hmem] at hσ'
        exact hStore k' v' l' hσ'

/-- A high excursion: a chain of ideal steps starting from a high
    configuration and ending at a low one (§3.2, Low-to-High-to-Low-Step). -/
inductive HighSteps (ell : Label) : LIOCfg × IdealStore → LIOCfg × IdealStore → Prop
  | last {c c' : LIOCfg} {σ σ' : IdealStore}
      (hhigh : ¬ labelLe c.lcur ell) (hlow : labelLe c'.lcur ell)
      (h : IdealStep ell (c, σ) (c', σ')) :
      HighSteps ell (c, σ) (c', σ')
  | cons {c c' c'' : LIOCfg} {σ σ' σ'' : IdealStore}
      (hhigh : ¬ labelLe c.lcur ell)
      (h : IdealStep ell (c, σ) (c', σ'))
      (h2 : HighSteps ell (c', σ') (c'', σ'')) :
      HighSteps ell (c, σ) (c'', σ'')

/-- The low-step relation `↷` (Fig. 5, §3.2): from a low configuration,
    apply one adversary interaction and take ideal steps until the
    configuration is low again — either in one step (Low-Step) or via a
    high excursion (Low-to-High-to-Low-Step). -/
inductive LowStep (ell : Label) : LIOCfg × IdealStore → LIOCfg × IdealStore → Prop
  | lowStep {c c' : LIOCfg} {σ σ' : IdealStore} {a : AdvInt}
      (hvalid : advValid ell a)
      (hPC : labelLe c.lcur ell) (hPC' : labelLe c'.lcur ell)
      (h : IdealStep ell (applyAdv a (c, σ)) (c', σ')) :
      LowStep ell (c, σ) (c', σ')
  | lowHighLow {c c1 c' : LIOCfg} {σ σ1 σ' : IdealStore} {a : AdvInt}
      (hvalid : advValid ell a)
      (hPC : labelLe c.lcur ell)
      (h1 : IdealStep ell (applyAdv a (c, σ)) (c1, σ1))
      (hhigh : ¬ labelLe c1.lcur ell)
      (h2 : HighSteps ell (c1, σ1) (c', σ')) :
      LowStep ell (c, σ) (c', σ')

/-- A high excursion preserves the floor invariant. -/
theorem inv_highSteps {PubKey PrivKey : Type}
    {P0 : Keystore PubKey PrivKey} {ell : Label}
    {cs cs' : LIOCfg × IdealStore}
    (h : HighSteps ell cs cs') (hInv : IdealInv P0 cs) : IdealInv P0 cs' := by
  induction h with
  | last _hhigh _hlow hStep => exact inv_idealStep hStep hInv
  | cons _hhigh hStep _h2 ih => exact ih (inv_idealStep hStep hInv)

/-- A low step preserves the floor invariant. -/
theorem inv_lowStep {PubKey PrivKey : Type}
    {P0 : Keystore PubKey PrivKey} {ell : Label}
    {cs cs' : LIOCfg × IdealStore} (hEll : imp (maxFormula P0) ell.I)
    (h : LowStep ell cs cs') (hInv : IdealInv P0 cs) : IdealInv P0 cs' := by
  cases h with
  | lowStep hvalid _hPC _hPC' hStep =>
      exact inv_idealStep hStep (inv_applyAdv hEll hvalid hInv)
  | lowHighLow hvalid _hPC h1 _hhigh h2 =>
      exact inv_highSteps h2 (inv_idealStep h1 (inv_applyAdv hEll hvalid hInv))

/-! #### §12.5 — Serialization: the cryptographic store (§4.1, App. A.7)

    **Type identification.** The sketch's `Cryptosystem` separates `Msg`
    from `Cipher` (`enc : PubKey → Msg → Dist Cipher`), but layered
    encryption needs to encrypt a ciphertext again, so the store layer
    is stated for cryptosystems with `Cipher = Msg` — the paper's
    encryption is bitstring-to-bitstring. The toy cryptosystem already
    has all types `String`, so it satisfies this; the restriction is
    recorded as a limitation in the README. -/

/-- A key pair produced by `gen`: the pair `(pk, sk)` occurs among the
    outcomes of `gen n` for some `n`. -/
def KeyPair {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (pk : PubKey) (sk : PrivKey) : Prop :=
  ∃ n, (pk, sk) ∈ (cs.gen n).map Prod.fst

/-- Correctness of a cryptosystem, as a predicate (not a structure
    field: adding a field would break the audit's `emptyCryptosystem`
    and `constCryptosystem`). Decryption inverts encryption and
    verification accepts genuine signatures, for every generated key
    pair and every outcome of the probabilistic operations. -/
def CryptoCorrect {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey) : Prop :=
  (∀ pk sk, KeyPair cs pk sk →
    ∀ m, ∀ c ∈ (cs.enc pk m).map Prod.fst, cs.dec sk c = m) ∧
  (∀ pk sk, KeyPair cs pk sk →
    ∀ m, ∀ s ∈ (cs.sign sk m).map Prod.fst, cs.verify pk m s = true)

/-- The category key for one confidentiality/integrity category
    (a clause of a label component): the first principal in the clause
    that holds a private key in the keystore (§4.1, App. A.7). The
    paper's lazy `create_ck`/`fetch_ck` machinery is abstracted away:
    keys are resolved directly from the keystore. -/
def catKey {PubKey PrivKey : Type} (P : Keystore PubKey PrivKey)
    (cl : Clause) : Option (PubKey × PrivKey) :=
  match cl with
  | [] => none
  | p :: rest =>
      match P.lookup p with
      | some (pk, some sk) => some (pk, sk)
      | _ => catKey P rest

/-- The category keys for a list of clauses, in order, skipping
    clauses with no resolvable key (§4.1). -/
def catKeys {PubKey PrivKey : Type} (P : Keystore PubKey PrivKey)
    (cls : List Clause) : List (PubKey × PrivKey) :=
  cls.filterMap (catKey P)

theorem mem_catKeys {PubKey PrivKey : Type} {P : Keystore PubKey PrivKey}
    {cls : List Clause} {pk : PubKey} {sk : PrivKey} :
    (pk, sk) ∈ catKeys P cls ↔ ∃ cl ∈ cls, catKey P cl = some (pk, sk) := by
  simp only [catKeys, List.mem_filterMap]

/-- If every clause of `cls` resolves to a genuine key pair, so does
    every pair in `catKeys P cls`. -/
theorem keyPair_of_mem_catKeys {Msg Signature PubKey PrivKey : Type}
    {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
    {P : Keystore PubKey PrivKey} {cls : List Clause}
    (hKeys : ∀ cl ∈ cls, ∃ pk sk, catKey P cl = some (pk, sk) ∧
      KeyPair cs pk sk) :
    ∀ pk sk, (pk, sk) ∈ catKeys P cls → KeyPair cs pk sk := by
  intro pk sk hmem
  obtain ⟨cl, hcl, hcat⟩ := mem_catKeys.mp hmem
  obtain ⟨pk', sk', hcat', hkp⟩ := hKeys cl hcl
  have heq : (pk, sk) = (pk', sk') := Option.some.inj (hcat.symm.trans hcat')
  rw [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  exact hkp

/-- Layered encryption over a list of category keys (§4.1): encrypt
    under each key in order, so the first key is the innermost layer.
    (A clause with no resolvable key contributes no layer — it never
    appears in `catKeys`.) -/
def encLayers {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey) :
    List (PubKey × PrivKey) → Msg → Dist Msg
  | [], m => Dist.pure m
  | (pk, _sk) :: rest, m => Dist.bind (cs.enc pk m) (encLayers cs rest)

/-- Layered decryption (§4.1): undo the layers in the reverse order —
    recurse first, then decrypt with this key, so the first key in the
    list is decrypted last. -/
def decLayers {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey) :
    List (PubKey × PrivKey) → Msg → Msg
  | [], m => m
  | (_pk, sk) :: rest, m => cs.dec sk (decLayers cs rest m)

/-- An outcome of a `Dist.bind`: `b` is produced by binding `d` with
    `f` exactly when some outcome `a` of `d` produces `b` under `f`. -/
theorem mem_bind_map_fst {α β : Type} {d : Dist α} {f : α → Dist β} {b : β} :
    b ∈ (Dist.bind d f).map Prod.fst ↔
    ∃ a ∈ d.map Prod.fst, b ∈ (f a).map Prod.fst := by
  constructor
  · intro hb
    rw [List.mem_map] at hb
    obtain ⟨x, hx, hxb⟩ := hb
    rw [Dist.bind, List.mem_bind] at hx
    obtain ⟨⟨a, w⟩, ha, hx⟩ := hx
    rw [List.mem_map] at hx
    obtain ⟨⟨b', w'⟩, hb', hxx⟩ := hx
    have hbb : b' = b := by
      have h1 : x = (b', w.mul w') := hxx.symm
      rw [h1] at hxb
      exact hxb
    refine ⟨a, ?_, ?_⟩
    · rw [List.mem_map]; exact ⟨(a, w), ha, rfl⟩
    · rw [List.mem_map]; exact ⟨(b', w'), hb', hbb⟩
  · rintro ⟨a, ha, hb⟩
    rw [List.mem_map] at ha hb ⊢
    obtain ⟨⟨a', w⟩, ha', haa⟩ := ha
    obtain ⟨⟨b', w'⟩, hb', hbb⟩ := hb
    have haa' : a' = a := haa
    have hbb' : b' = b := hbb
    rw [← haa'] at hb'
    refine ⟨(b', Frac.mul w w'), ?_, hbb'⟩
    · rw [Dist.bind, List.mem_bind]
      refine ⟨(a', w), ha', ?_⟩
      rw [List.mem_map]
      exact ⟨(b', w'), hb', rfl⟩

/-- Layered decryption inverts layered encryption, for every outcome
    of the probabilistic encryption (the analogue of `Clio.lean`'s
    `decFor_encFor`, adapted to the sketch's probabilistic `enc`). -/
theorem decLayers_encLayers {Msg Signature PubKey PrivKey : Type}
    {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
    (hCorrect : CryptoCorrect cs)
    (ks : List (PubKey × PrivKey)) (m : Msg) :
    (∀ pk sk, (pk, sk) ∈ ks → KeyPair cs pk sk) →
    ∀ c ∈ (encLayers cs ks m).map Prod.fst, decLayers cs ks c = m := by
  induction ks generalizing m with
  | nil =>
      intro _hPairs c hc
      simp [encLayers, decLayers, Dist.pure] at hc ⊢
      exact hc
  | cons head rest ih =>
      obtain ⟨pk, sk⟩ := head
      intro hPairs c hc
      simp only [encLayers] at hc
      rw [mem_bind_map_fst] at hc
      obtain ⟨c1, hc1, hc2⟩ := hc
      have hdec : decLayers cs rest c = c1 :=
        ih c1 (fun pk sk h => hPairs pk sk (List.mem_cons_of_mem _ h)) c hc2
      show cs.dec sk (decLayers cs rest c) = m
      rw [hdec]
      exact hCorrect.1 pk sk (hPairs pk sk (List.mem_cons_self _ _)) m c1 hc1

/-- Concatenated signatures, one per integrity category key (§4.1). -/
def signLayers {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey) :
    List (PubKey × PrivKey) → Msg → Dist (List Signature)
  | [], _m => Dist.pure []
  | (_pk, sk) :: rest, m =>
      Dist.bind (cs.sign sk m) fun s =>
        Dist.bind (signLayers cs rest m) fun ss =>
          Dist.pure (s :: ss)

/-- Verify a concatenated signature list against the integrity keys. -/
def verifyLayers {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey) :
    List (PubKey × PrivKey) → Msg → List Signature → Bool
  | [], _m, _sigs => true
  | (pk, _sk) :: rest, m, s :: sigs =>
      cs.verify pk m s && verifyLayers cs rest m sigs
  | _ :: _, _, [] => false

/-- A signature list produced by `signLayers` verifies (the analogue
    of `Clio.lean`'s `verifyFor_signFor`). -/
theorem verifyLayers_signLayers {Msg Signature PubKey PrivKey : Type}
    {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
    (hCorrect : CryptoCorrect cs)
    (ks : List (PubKey × PrivKey)) (m : Msg) :
    (∀ pk sk, (pk, sk) ∈ ks → KeyPair cs pk sk) →
    ∀ sigs ∈ (signLayers cs ks m).map Prod.fst,
      verifyLayers cs ks m sigs = true := by
  induction ks generalizing m with
  | nil =>
      intro _hPairs sigs hsigs
      simp [signLayers, Dist.pure] at hsigs
      subst hsigs
      rfl
  | cons head rest ih =>
      obtain ⟨pk, sk⟩ := head
      intro hPairs sigs hsigs
      simp only [signLayers] at hsigs
      rw [mem_bind_map_fst] at hsigs
      obtain ⟨s, hs, hsigs⟩ := hsigs
      rw [mem_bind_map_fst] at hsigs
      obtain ⟨ss0, hss0, hsigs⟩ := hsigs
      simp only [Dist.pure, List.map_cons, List.map_nil,
        List.mem_singleton] at hsigs
      subst hsigs
      show (cs.verify pk m s && verifyLayers cs rest m ss0) = true
      rw [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · exact hCorrect.2 pk sk (hPairs pk sk (List.mem_cons_self _ _)) m s hs
      · exact ih m (fun pk sk h => hPairs pk sk (List.mem_cons_of_mem _ h))
          ss0 hss0

/-- The label-level wrappers: encryption/decryption over the
    confidentiality categories, signing/verification over the integrity
    categories (§4.1). -/
def encForLabel {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey) (l : Label) : Msg → Dist Msg :=
  encLayers cs (catKeys P l.C)

def decForLabel {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey) (l : Label) : Msg → Msg :=
  decLayers cs (catKeys P l.C)

def signForLabel {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey) (l : Label) : Msg → Dist (List Signature) :=
  signLayers cs (catKeys P l.I)

def verifyForLabel {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey) (l : Label) : Msg → List Signature → Bool :=
  verifyLayers cs (catKeys P l.I)

/-- A codec between stored payloads `(value, key, version)` — the key
    is a `Val`, as in the paper — and
    cryptosystem messages, plus bundling of a message with its
    signatures. The sketch's `Cryptosystem` has no serialization of
    values into `Msg` and no bundling operation (unlike `Clio.lean`'s
    `Crypto.bundle`), so the codec is an explicit parameter of the
    store layer, with injectivity as its correctness condition. -/
structure Codec (Msg Signature : Type) where
  encode : Val × Val × Nat → Msg
  decode : Msg → Option (Val × Val × Nat)
  decode_encode : ∀ x, decode (encode x) = some x
  bundle : Msg → List Signature → Msg
  unbundle : Msg → Option (Msg × List Signature)
  -- Only the encoded-message case is needed: `serialize` bundles only
  -- encoded payloads, and `bundle` need not preserve an arbitrary `m`.
  unbundle_bundle : ∀ x ss, unbundle (bundle (encode x) ss) = some (encode x, ss)

/-- Serialize (§4.1): sign the encoded payload per integrity category,
    bundle the payload with its signatures, then encrypt per
    confidentiality category. -/
def serialize {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey) (l : Label)
    (v : Val) (k : Val) (n : Nat) : Dist Msg :=
  Dist.bind (signForLabel cs P l (codec.encode (v, k, n))) fun sigs =>
    encForLabel cs P l (codec.bundle (codec.encode (v, k, n)) sigs)

/-- Deserialize (§4.1): decrypt per confidentiality category, unbundle,
    decode, and check the embedded key, the version against the last
    seen version, and the integrity signatures. Returns the labeled
    value on success, `none` on any failure (missing/corrupt entry,
    replay, wrong key, bad signature). -/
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

/-- Deserialization inverts serialization (the analogue of `Clio.lean`'s
    `deserialize_serialize`): every ciphertext outcome of `serialize`
    deserializes to the stored value at its label, provided every
    confidentiality and integrity category of `l` resolves to a genuine
    key pair in the keystore. -/
theorem deserialize_serialize {Msg Signature PubKey PrivKey : Type}
    {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
    (hCorrect : CryptoCorrect cs)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey) (l : Label)
    (v : Val) (k : Val) (n : Nat)
    (hKeys : ∀ cl ∈ l.C ++ l.I, ∃ pk sk, catKey P cl = some (pk, sk) ∧
      KeyPair cs pk sk) :
    ∀ c ∈ (serialize cs codec P l v k n).map Prod.fst,
      deserialize cs codec P l c k n = some (v, l) := by
  intro c hc
  simp only [serialize] at hc
  rw [mem_bind_map_fst] at hc
  obtain ⟨sigs, hsigs, hc⟩ := hc
  have hdec : decForLabel cs P l c =
      codec.bundle (codec.encode (v, k, n)) sigs := by
    apply decLayers_encLayers hCorrect (catKeys P l.C)
      (codec.bundle (codec.encode (v, k, n)) sigs)
      (keyPair_of_mem_catKeys (fun cl hcl => hKeys cl (List.mem_append_left _ hcl)))
    exact hc
  have hverify : verifyForLabel cs P l (codec.encode (v, k, n)) sigs = true :=
    verifyLayers_signLayers hCorrect (catKeys P l.I) (codec.encode (v, k, n))
      (keyPair_of_mem_catKeys (fun cl hcl => hKeys cl (List.mem_append_right _ hcl)))
      sigs hsigs
  simp only [deserialize, hdec, codec.unbundle_bundle, codec.decode_encode, hverify]
  simp

/-! #### §12.6 — Decidable implication and the low test

    `imp` (and hence `labelLe`) is a `∀`-statement over all valuations
    `Principal → Bool`, so it is not decidable in general. But a CNF
    formula only depends on the valuation at its own principals, so
    implication is decidable by checking every assignment over the
    finitely many principals appearing in the two formulas. The real
    layer (§12.7) uses `labelLeDec` for its "until low again" test. -/

/-- `evalClause` depends only on the valuation at the clause's principals. -/
theorem evalClause_eq_of_agree {v₁ v₂ : Principal → Bool} {cl : Clause}
    (h : ∀ p ∈ cl, v₁ p = v₂ p) : evalClause v₁ cl = evalClause v₂ cl := by
  induction cl with
  | nil => rfl
  | cons p rest ih =>
      have h1 : v₁ p = v₂ p := h p (List.mem_cons_self _ _)
      have h2 : evalClause v₁ rest = evalClause v₂ rest :=
        ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      show (v₁ p || evalClause v₁ rest) = (v₂ p || evalClause v₂ rest)
      rw [h1, h2]

/-- `evalCNF` depends only on the valuation at the formula's principals. -/
theorem evalCNF_eq_of_agree {v₁ v₂ : Principal → Bool} {F : CNF}
    (h : ∀ p ∈ F.bind id, v₁ p = v₂ p) : evalCNF v₁ F = evalCNF v₂ F := by
  induction F with
  | nil => rfl
  | cons cl rest ih =>
      have h1 : evalClause v₁ cl = evalClause v₂ cl :=
        evalClause_eq_of_agree (fun p hp => h p (List.mem_append_left _ hp))
      have h2 : evalCNF v₁ rest = evalCNF v₂ rest :=
        ih (fun p hp => h p (List.mem_append_right _ hp))
      show (evalClause v₁ cl && evalCNF v₁ rest)
        = (evalClause v₂ cl && evalCNF v₂ rest)
      rw [h1, h2]

/-- A valuation built from an assignment over a principal list: the
    assignment is a list of Bools aligned with the principal list. -/
def valOf : List Principal → List Bool → Principal → Bool
  | [], _ => fun _ => false
  | _ :: _, [] => fun _ => false
  | p :: rest, b :: assign => fun q => if q = p then b else valOf rest assign q

/-- All assignments over a principal list (one Bool per principal). -/
def allAssigns : List Principal → List (List Bool)
  | [] => [[]]
  | _ :: rest => (allAssigns rest).bind fun a => [false :: a, true :: a]

theorem mem_allAssigns {prins : List Principal} {assign : List Bool} :
    assign ∈ allAssigns prins ↔ assign.length = prins.length := by
  induction prins generalizing assign with
  | nil =>
      simp only [allAssigns, List.mem_singleton, List.length_nil]
      constructor
      · intro h; subst h; rfl
      · intro h
        cases assign with
        | nil => rfl
        | cons _ _ => simp at h
  | cons p rest ih =>
      constructor
      · intro h
        simp only [allAssigns, List.mem_bind] at h
        obtain ⟨a, ha, hmem⟩ := h
        rcases List.mem_cons.mp hmem with h | h
        · subst h; simp [ih.mp ha]
        · rw [List.mem_singleton] at h; subst h; simp [ih.mp ha]
      · intro h
        cases assign with
        | nil => simp at h
        | cons b assign' =>
            have hlen : assign'.length = rest.length := by
              simp only [List.length_cons] at h ⊢; omega
            apply List.mem_bind.mpr
            refine ⟨assign', ih.mpr hlen, ?_⟩
            cases b <;> simp

/-- The valuation built from `prins.map v` agrees with `v` on `prins`. -/
theorem valOf_map {v : Principal → Bool} (prins : List Principal) :
    ∀ p ∈ prins, valOf prins (prins.map v) p = v p := by
  induction prins with
  | nil => intro p hp; exact absurd hp (by simp)
  | cons p₀ rest ih =>
      intro p hp
      by_cases hpp : p = p₀
      · subst hpp
        simp [valOf]
      · have hp' : p ∈ rest := by
          rcases List.mem_cons.mp hp with h | h
          · exact absurd h hpp
          · exact h
        have h2 := ih p hp'
        show (if p = p₀ then v p₀ else valOf rest (rest.map v) p) = v p
        rw [if_neg hpp]
        exact h2

/-- The principals appearing in either of two formulas. -/
def impDecPrins (F G : CNF) : List Principal := (F ++ G).bind id

theorem mem_impDecPrins_left {F G : CNF} {p : Principal}
    (h : p ∈ F.bind id) : p ∈ impDecPrins F G := by
  obtain ⟨cl, hcl, hp⟩ := List.mem_bind.mp h
  simp only [impDecPrins]
  exact List.mem_bind.mpr ⟨cl, List.mem_append_left _ hcl, hp⟩

theorem mem_impDecPrins_right {F G : CNF} {p : Principal}
    (h : p ∈ G.bind id) : p ∈ impDecPrins F G := by
  obtain ⟨cl, hcl, hp⟩ := List.mem_bind.mp h
  simp only [impDecPrins]
  exact List.mem_bind.mpr ⟨cl, List.mem_append_right _ hcl, hp⟩

/-- Decidable semantic implication: check every assignment over the
    principals appearing in `F` or `G`. -/
def impDec (F G : CNF) : Bool :=
  (allAssigns (impDecPrins F G)).all fun assign =>
    (!evalCNF (valOf (impDecPrins F G) assign) F) ||
    evalCNF (valOf (impDecPrins F G) assign) G

theorem impDec_sound {F G : CNF} (h : impDec F G = true) : imp F G := by
  intro v hvF
  simp only [impDec, List.all_eq_true] at h
  have hmem : (impDecPrins F G).map v ∈ allAssigns (impDecPrins F G) :=
    mem_allAssigns.mpr (by simp [List.length_map])
  have hpass := h _ hmem
  have hagree : ∀ p ∈ impDecPrins F G,
      valOf (impDecPrins F G) ((impDecPrins F G).map v) p = v p :=
    fun p hp => valOf_map _ p hp
  have hagreeF : evalCNF (valOf (impDecPrins F G) ((impDecPrins F G).map v)) F
      = evalCNF v F :=
    evalCNF_eq_of_agree (fun p hp => hagree p (mem_impDecPrins_left hp))
  have hagreeG : evalCNF (valOf (impDecPrins F G) ((impDecPrins F G).map v)) G
      = evalCNF v G :=
    evalCNF_eq_of_agree (fun p hp => hagree p (mem_impDecPrins_right hp))
  rw [hagreeF, hagreeG] at hpass
  rw [hvF] at hpass
  simpa using hpass

theorem impDec_complete {F G : CNF} (h : imp F G) : impDec F G = true := by
  simp only [impDec, List.all_eq_true]
  intro assign _hassign
  have himp := h (valOf (impDecPrins F G) assign)
  by_cases hF : evalCNF (valOf (impDecPrins F G) assign) F = true
  · simp [hF, himp hF]
  · simp [hF]

/-- Decidable label order: `labelLe l l'` with the contravariant
    confidentiality component flipped, as in `confLe`. -/
def labelLeDec (l l' : Label) : Bool :=
  impDec l'.C l.C && impDec l.I l'.I && impDec l.A l'.A

theorem labelLeDec_iff (l l' : Label) :
    labelLeDec l l' = true ↔ labelLe l l' := by
  simp only [labelLeDec, labelLe, confLe, intLe, availLe, Bool.and_eq_true]
  constructor
  · intro h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact ⟨impDec_sound h1, impDec_sound h2, impDec_sound h3⟩
  · intro h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨⟨impDec_complete h1, impDec_complete h2⟩, impDec_complete h3⟩

/-! #### §12.7 — The real layer (Fig. 6/7, App. A.8)

The real semantics is the LIO semantics running on the cryptographic
store: a configuration is `⟨c, ℛ, V⟩` — the LIO configuration `c`, the
distribution `ℛ` over interaction histories (the store's history of
`put`s), and the version map `V`. `realStepFn` is one real step
`⟨c, ℛ, V⟩ ⇝p ⟨c′, ℛ′, V′⟩`; `lowStepFn` is one low step `↷p` (apply
the adversary's strategy, take one step, run until low again); `stepP`
is `step^ℓ_P`: `j` low steps from the starting configuration, returning
a distribution over interaction distributions — the shape the sketch's
`ClioModel.step` already has.

Stuck configurations: `realStepFn` returns the configuration unchanged
(a self-loop) rather than the empty distribution, so that a terminating
program's low steps still produce a result; the excursion idles there.
This is a deviation from the paper, which assumes programs always take
`j` low steps — see `runUntilLow`. The adversary's `corrupt` interaction
needs no constructor here: the strategy `S : ℛ → ℛ` is an arbitrary
function on distributions, so it can drop or rewrite entries on its
own.
-/

/-- Real (cryptographic) interactions: `skip`, or `put` of a ciphertext
    at a key with its label (§4, Fig. 6). The adversary's interactions
    are ciphertext puts (via the strategy) and the store's own puts. -/
inductive RealInt (Msg : Type) where
  | skip : RealInt Msg
  | putBits : Msg → Label → Val → RealInt Msg
  deriving DecidableEq, Repr

/-- A real configuration `⟨c, ℛ, V⟩` (Fig. 6): the LIO configuration,
    the distribution over interaction histories, the version map, and
    the keystore. -/
structure RealCfg (Msg PubKey PrivKey : Type) where
  cfg : LIOCfg
  inters : Dist (List (RealInt Msg))
  versions : Val → Nat
  keystore : Keystore PubKey PrivKey

/-- Map a function over the outcomes of a distribution (weights
    unchanged). -/
def distMap {α β : Type} (f : α → β) (d : Dist α) : Dist β :=
  d.map fun (a, w) => (f a, w)

/-- Store update for the real store: `Val → Option (Msg × Label)`. -/
def realUpdate {Msg : Type} (σ : Val → Option (Msg × Label)) (k : Val)
    (x : Msg × Label) : Val → Option (Msg × Label) :=
  fun k' => if k' = k then some x else σ k'

/-- The real store derived from an interaction history (§4.1, App.
    A.8): the last `putBits` at each key wins; `skip` changes nothing. -/
def realStoreOf {Msg : Type} (inters : List (RealInt Msg)) :
    Val → Option (Msg × Label) :=
  inters.foldl (fun σ i =>
    match i with
    | .skip => σ
    | .putBits c l k => realUpdate σ k (c, l)) (fun _ => none)

/-- Is `t` itself a redex — a term the pure/store/fetch rules step
    directly, with no need to descend into a subterm? -/
def isRedex : Term → Bool
  | .app (.lam _) t2 => isValue t2
  | .fix (.lam _) => true
  | .if_ (.val (.bool _)) _ _ => true
  | .ret v => isValue v
  | .bind (.done _) _ => true
  | .label (.labLit _) (.val _) => true
  | .labelOf (.val (.labeled _ _)) => true
  | .unlabel (.val (.labeled _ _)) => true
  | .getLabel => true
  | .getClearance => true
  | .lowerClearance (.labLit _) => true
  | .joinOp (.labLit _) (.labLit _) => true
  | .meetOp (.labLit _) (.labLit _) => true
  | .toLabeled (.labLit _) _ => true
  | .comp _ _ _ (.done _) => true
  | .store (.val _) (.val (.labeled _ _)) => true
  | .fetch (.val _) (.val (.labeled _ _)) => true
  | _ => false

/-- Inner redex search: descend into a context position (only when the
    stored side is a value), returning the redex itself when a subterm
    is one. Structurally recursive on the term. -/
def findRedexInner : Term → Option (ECtx × Term)
  | .app t1 t2 =>
      if isValue t1 then
        (if isRedex t2 then some (.hole, t2) else findRedexInner t2).map
          fun (E, r) => (.appR t1 E, r)
      else
        (if isRedex t1 then some (.hole, t1) else findRedexInner t1).map
          fun (E, r) => (.appL E t2, r)
  | .if_ c t2 t3 =>
      (if isRedex c then some (.hole, c) else findRedexInner c).map
        fun (E, r) => (.ifC E t2 t3, r)
  | .bind t1 t2 =>
      (if isRedex t1 then some (.hole, t1) else findRedexInner t1).map
        fun (E, r) => (.bindL E t2, r)
  | .label t1 t2 =>
      if isValue t1 then
        (if isRedex t2 then some (.hole, t2) else findRedexInner t2).map
          fun (E, r) => (.labelR t1 E, r)
      else
        (if isRedex t1 then some (.hole, t1) else findRedexInner t1).map
          fun (E, r) => (.labelL E t2, r)
  | .labelOf t =>
      (if isRedex t then some (.hole, t) else findRedexInner t).map
        fun (E, r) => (.labelOfC E, r)
  | .unlabel t =>
      (if isRedex t then some (.hole, t) else findRedexInner t).map
        fun (E, r) => (.unlabelC E, r)
  | .lowerClearance t =>
      (if isRedex t then some (.hole, t) else findRedexInner t).map
        fun (E, r) => (.lowerClearanceC E, r)
  | .toLabeled t1 t2 =>
      (if isRedex t1 then some (.hole, t1) else findRedexInner t1).map
        fun (E, r) => (.toLabeledL E t2, r)
  | .comp l1 l3 l2 t =>
      (if isRedex t then some (.hole, t) else findRedexInner t).map
        fun (E, r) => (.compC l1 l3 l2 E, r)
  | .store t1 t2 =>
      if isValue t1 then
        (if isRedex t2 then some (.hole, t2) else findRedexInner t2).map
          fun (E, r) => (.storeR t1 E, r)
      else
        (if isRedex t1 then some (.hole, t1) else findRedexInner t1).map
          fun (E, r) => (.storeL E t2, r)
  | .fetch t1 t2 =>
      if isValue t1 then
        (if isRedex t2 then some (.hole, t2) else findRedexInner t2).map
          fun (E, r) => (.fetchR t1 E, r)
      else
        (if isRedex t1 then some (.hole, t1) else findRedexInner t1).map
          fun (E, r) => (.fetchL E t2, r)
  | .joinOp t1 t2 =>
      if isValue t1 then
        (if isRedex t2 then some (.hole, t2) else findRedexInner t2).map
          fun (E, r) => (.joinR t1 E, r)
      else
        (if isRedex t1 then some (.hole, t1) else findRedexInner t1).map
          fun (E, r) => (.joinL E t2, r)
  | .meetOp t1 t2 =>
      if isValue t1 then
        (if isRedex t2 then some (.hole, t2) else findRedexInner t2).map
          fun (E, r) => (.meetR t1 E, r)
      else
        (if isRedex t1 then some (.hole, t1) else findRedexInner t1).map
          fun (E, r) => (.meetL E t2, r)
  | _ => none

/-- Find the leftmost-outermost redex of a term, following the context
    grammar of §12.2: descend into a context position only when the
    stored side is a value. `toLabeled` has only the first-arg context,
    so its second argument never steps before the rule fires; `fix` has
    no context, so `fix t` with `t` not a lambda is stuck. -/
def findRedex (t : Term) : Option (ECtx × Term) :=
  if isRedex t then some (.hole, t) else findRedexInner t

/-- One pure step, as a function, for a redex `r` in configuration `c`:
    the new inner configuration and the emitted event, or `none` if `r`
    is not a pure redex or a premise fails. (Store/fetch redexes are
    handled by `realStepFn`, which consults the store.) Premises are
    checked with the decidable `labelLeDec` (§12.6); `labelLeDec_iff`
    connects them to the `labelLe` premises of `LIOStep`. -/
def pureStep (_ell : Label) (c : LIOCfg) (r : Term) : Option (LIOCfg × Event) :=
  match r with
  | .app (.lam t1) t2 =>
      if isValue t2 then some (⟨c.lcur, c.lclr, Term.subst t1 0 t2⟩, .skip) else none
  | .fix (.lam t) =>
      some (⟨c.lcur, c.lclr, Term.subst t 0 (.fix (.lam t))⟩, .skip)
  | .if_ (.val (.bool true)) t2 _t3 => some (⟨c.lcur, c.lclr, t2⟩, .skip)
  | .if_ (.val (.bool false)) _t2 t3 => some (⟨c.lcur, c.lclr, t3⟩, .skip)
  | .ret v =>
      if isValue v then some (⟨c.lcur, c.lclr, .done v⟩, .skip) else none
  | .bind (.done v) t2 => some (⟨c.lcur, c.lclr, .app t2 v⟩, .skip)
  | .label (.labLit l1) (.val v) =>
      if labelLeDec c.lcur l1 && labelLeDec l1 c.lclr then
        some (⟨c.lcur, c.lclr, .ret (.val (.labeled v l1))⟩, .skip)
      else none
  | .labelOf (.val (.labeled _v l)) =>
      some (⟨c.lcur, c.lclr, .ret (.labLit l)⟩, .skip)
  | .unlabel (.val (.labeled v l)) =>
      if labelLeDec (labelJoin c.lcur l) c.lclr then
        some (⟨labelJoin c.lcur l, c.lclr, .ret (.val v)⟩, .skip)
      else none
  | .getLabel => some (⟨c.lcur, c.lclr, .ret (.labLit c.lcur)⟩, .skip)
  | .getClearance => some (⟨c.lcur, c.lclr, .ret (.labLit c.lclr)⟩, .skip)
  | .lowerClearance (.labLit l1) =>
      if labelLeDec c.lcur l1 && labelLeDec l1 c.lclr then
        some (⟨c.lcur, l1, .ret (.val .unit)⟩, .skip)
      else none
  | .joinOp (.labLit l1) (.labLit l2) =>
      some (⟨c.lcur, c.lclr, .labLit (labelJoin l1 l2)⟩, .skip)
  | .meetOp (.labLit l1) (.labLit l2) =>
      some (⟨c.lcur, c.lclr, .labLit (labelMeet l1 l2)⟩, .skip)
  | .toLabeled (.labLit l1) t =>
      if labelLeDec c.lcur l1 && labelLeDec l1 c.lclr then
        some (⟨c.lcur, c.lclr, .comp c.lcur c.lclr l1 t⟩, .skip)
      else none
  | .comp l1 l3 l2 (.done v) =>
      if labelLeDec c.lcur l2 then
        some (⟨l1, l3, .label (.labLit l2) v⟩, .skip)
      else none
  | _ => none

/-- One real step `⟨c, ℛ, V⟩ ⇝p ⟨c′, ℛ′, V′⟩` (Fig. 6): find the
    redex; a store redex serializes and appends a `putBits`; a fetch
    redex consults the store derived from each history `R ∈ ℛ`; an
    internal redex steps purely. A stuck configuration (no redex, or a
    failed premise) steps to itself, so the excursion idles there. -/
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

/-- Run real steps until the configuration is low again, or the fuel
    runs out (Fig. 5's "until low"; the fuel is a bound the paper does
    not give — it assumes programs always take `j` low steps, so the
    excursion always returns to low). If the fuel runs out first, the
    current configuration is returned as-is. -/
def runUntilLow {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (ell : Label) :
    Nat → RealCfg Msg PubKey PrivKey → Dist (RealCfg Msg PubKey PrivKey)
  | 0, rc => Dist.pure rc
  | fuel + 1, rc =>
      if labelLeDec rc.cfg.lcur ell then Dist.pure rc
      else Dist.bind (realStepFn cs codec ell rc) (runUntilLow cs codec ell fuel)

/-- One low step `↷p` (Fig. 5): apply the strategy to the interaction
    distribution, take one real step, then run until low again. -/
def lowStepFn {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (ell : Label)
    (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg)))
    (fuel : Nat) (rc : RealCfg Msg PubKey PrivKey) :
    Dist (RealCfg Msg PubKey PrivKey) :=
  Dist.bind (realStepFn cs codec ell { rc with inters := S rc.inters })
    (runUntilLow cs codec ell fuel)

/-- `j` low steps, as a distribution transformer (helper for `stepP`). -/
def stepPGo {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (ell : Label)
    (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg)))
    (fuel : Nat) : Nat → Dist (RealCfg Msg PubKey PrivKey) →
      Dist (RealCfg Msg PubKey PrivKey)
  | 0, d => d
  | j' + 1, d => stepPGo cs codec ell S fuel j' (Dist.bind d (lowStepFn cs codec ell S fuel))

/-- `step^ℓ_P` (Fig. 7, §5): `j` low steps starting from
    `⟨lcur0, Clr(P) | t⟩` with the empty interaction history and all
    versions at 0, returning a distribution over interaction
    distributions — the shape the sketch's `ClioModel.step` already
    has. The fuel per low step is fixed at 1024, a bound the paper
    does not give. -/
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

/-- Low equivalence `=Cℓ` (App. A.5) for labeled values: same label;
    if the label's confidentiality is below `ℓ`'s, the values must be
    equal; otherwise only their types must agree. -/
def lowEquivC (ell : Label) (x y : Val × Label) : Prop :=
  x.2 = y.2 ∧ valType x.1 = valType y.1 ∧
  (confLe x.2.C ell.C → x.1 = y.1)

/-- Generate a keystore for the protected principals: each gets a fresh
    key pair from `cs.gen`, with the private key stored. -/
def genKeystoreOf {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey) :
    List String → Nat → Dist (Keystore PubKey PrivKey)
  | [], _ => Dist.pure []
  | p :: rest, n =>
      Dist.bind (cs.gen n) fun (pk, sk) =>
        Dist.bind (genKeystoreOf cs rest n) fun ks =>
          Dist.pure ((p, (pk, some sk)) :: ks)

/-- The labeled values obtainable from a trace (§5.2's `Values_P(R)`):
    deserialize each `putBits` entry with version floor 0. Replay
    protection via the version map is not tracked here — this is an
    approximation used only for the `freshHighValue` test. -/
def valuesOf {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey) :
    List (RealInt Msg) → List (Val × Label)
  | [] => []
  | .skip :: rest => valuesOf cs codec P rest
  | .putBits c l k :: rest =>
      match deserialize cs codec P l c k 0 with
      | some (v, l') => (v, l') :: valuesOf cs codec P rest
      | none => valuesOf cs codec P rest

/-- Does the trace `R'` contain a valid high value for principal `p`
    (its integrity implies `p`) that the trace `R` does not? (§5.2's
    `freshHighValue`.) -/
def hasFreshHighValue {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey)
    (p : String) (R R' : List (RealInt Msg)) : Bool :=
  let vals := valuesOf cs codec P R
  let vals' := valuesOf cs codec P R'
  vals'.any fun (b, l₁) =>
    impDec l₁.I [[p]] &&
      !(vals.any fun (b', l₁') => (b' == b) && (l₁' == l₁))

/-- The concrete LIO model: the sketch's `ClioModel` with the term
    language, the LIO semantics, and the cryptographic store. This is
    the re-wiring the audit's first obstruction demands: `step` is no
    longer an arbitrary function but the real LIO semantics
    (`step^ℓ_P`), parameterised by the keystore and the store level
    `ℓ = authorityOf(P0)`. -/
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

/-- Toy message type: a plain payload or a bundled (payload,
    signatures) pair. -/
inductive ToyMsg where
  | plain : Val × Val × Nat → ToyMsg
  | bundled : Val × Val × Nat → List String → ToyMsg
  deriving DecidableEq, Repr

/-- The toy codec: encode is `plain`, decode unwraps `plain`, bundle
    attaches signatures, unbundle recovers the plain payload. -/
def toyCodec : Codec ToyMsg String where
  encode := ToyMsg.plain
  decode := fun m => match m with | .plain x => some x | .bundled _ _ => none
  decode_encode := fun _ => rfl
  bundle := fun m ss => match m with
    | .plain x => .bundled x ss
    | .bundled x _ => .bundled x ss
  unbundle := fun m => match m with
    | .plain x => some (.plain x, [])
    | .bundled x ss => some (.plain x, ss)
  unbundle_bundle := fun _ _ => rfl

/-- The toy cryptosystem over `ToyMsg`: identity encryption and
    signing (every ciphertext is its own plaintext, every signature
    verifies). -/
def lioToyCryptosystem : Cryptosystem ToyMsg ToyMsg String String String where
  gen := fun _ => Dist.pure ("pk", "sk")
  enc := fun _ m => Dist.pure m
  dec := fun _ c => c
  sign := fun _ _ => Dist.pure "sig"
  verify := fun _ _ _ => true
  len := fun _ => 0

/-- The toy cryptosystem is correct: decryption inverts encryption and
    verification always succeeds. -/
theorem lioToyCryptoCorrect : CryptoCorrect lioToyCryptosystem := by
  constructor
  · intro pk sk _hkp m c hc
    simp [lioToyCryptosystem, Dist.pure] at hc
    subst hc
    rfl
  · intro pk sk _hkp m _s _hs
    rfl

/-- A concrete store step: storing a labeled value at a key emits a
    `put` event and returns unit. The store level `ℓ` and the labels
    are all the empty label, so both premises hold by reflexivity. -/
theorem toyStoreStep : LIOStep ⟨[], [], []⟩
    ⟨⟨[], [], []⟩, ⟨[], [], []⟩,
      .store (.val (.str "k")) (.val (.labeled (.str "v") ⟨[], [], []⟩))⟩
    (.put (.str "v") ⟨[], [], []⟩ (.str "k"))
    ⟨⟨[], [], []⟩, ⟨[], [], []⟩, .ret (.val .unit)⟩ :=
  LIOStep.store ⟨imp_refl _, imp_refl _, imp_refl _⟩
    ⟨imp_refl _, imp_refl _, imp_refl _⟩

/-- The same store, at the ideal layer: the store gains the entry. -/
theorem toyIdealStore : IdealStep ⟨[], [], []⟩
    (⟨⟨[], [], []⟩, ⟨[], [], []⟩,
      .store (.val (.str "k")) (.val (.labeled (.str "v") ⟨[], [], []⟩))⟩,
     fun _ => none)
    (⟨⟨[], [], []⟩, ⟨[], [], []⟩, .ret (.val .unit)⟩,
     storeUpdate (fun _ => none) (.str "k") ((.str "v"), ⟨[], [], []⟩)) :=
  IdealStep.store toyStoreStep

/-- And the fetch back: with the entry in the store, fetching returns
    the stored value. -/
theorem toyIdealFetch : IdealStep ⟨[], [], []⟩
    (⟨⟨[], [], []⟩, ⟨[], [], []⟩,
      .fetch (.val (.str "k")) (.val (.labeled (.str "default") ⟨[], [], []⟩))⟩,
     storeUpdate (fun _ => none) (.str "k") ((.str "v"), ⟨[], [], []⟩))
    (⟨⟨[], [], []⟩, ⟨[], [], []⟩,
      .ret (.val (.labeled (.str "v") ⟨[], [], []⟩))⟩,
     storeUpdate (fun _ => none) (.str "k") ((.str "v"), ⟨[], [], []⟩)) :=
  IdealStep.fetchValid (storeUpdate_same _ _ _) (by
    apply LIOStep.fetchValid
    · exact imp_refl _
    · exact ⟨imp_refl _, imp_refl _, imp_refl _⟩)

/-- One real step of the store program, computed by `rfl`: the
    ciphertext is appended to the interaction history and the version
    is bumped to 1. (With the empty keystore there are no categories,
    so serialization is the plain bundle.) -/
theorem toyRealStore : realStepFn lioToyCryptosystem toyCodec ⟨[], [], []⟩
    { cfg := ⟨⟨[], [], []⟩, ⟨[], [], []⟩,
        .store (.val (.str "k")) (.val (.labeled (.str "v") ⟨[], [], []⟩))⟩,
      inters := Dist.pure [],
      versions := fun _ => 0,
      keystore := [] }
    = Dist.pure
    { cfg := ⟨⟨[], [], []⟩, ⟨[], [], []⟩, .ret (.val .unit)⟩,
      inters := [([.putBits (.bundled (.str "v", .str "k", 1) []) ⟨[], [], []⟩
        (.str "k")], Frac.one)],
      versions := fun k' => if k' = (.str "k") then 1 else 0,
      keystore := [] } := rfl

/-- The pure-step function is sound: every step it takes is a step of
    the `LIOStep` relation. (Store/fetch redexes are not pure redexes,
    so `pureStep` returns `none` on them.) -/
theorem pureStep_sound {ell : Label} {c c' : LIOCfg} {α : Event}
    (h : pureStep ell c c.term = some (c', α)) : LIOStep ell c α c' := by
  obtain ⟨lcur, lclr, t⟩ := c
  cases t with
  | var n => simp [pureStep] at h
  | lam t => simp [pureStep] at h
  | app t1 t2 =>
      cases t1 with
      | lam t1' =>
          by_cases hv : isValue t2 = true
          · simp only [pureStep, hv, if_true, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨hcfg, hα⟩ := h
            subst hcfg
            subst hα
            exact LIOStep.beta hv
          · simp [pureStep, hv] at h
      | _ => simp [pureStep] at h
  | fix t =>
      cases t with
      | lam t' =>
          simp only [pureStep, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨hcfg, hα⟩ := h
          subst hcfg
          subst hα
          exact LIOStep.fix
      | _ => simp [pureStep] at h
  | if_ cnd t2 t3 =>
      cases cnd with
      | val v =>
          cases v with
          | bool b =>
              cases b with
              | true =>
                  simp only [pureStep, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨hcfg, hα⟩ := h
                  subst hcfg
                  subst hα
                  exact LIOStep.ifTrue
              | false =>
                  simp only [pureStep, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨hcfg, hα⟩ := h
                  subst hcfg
                  subst hα
                  exact LIOStep.ifFalse
          | _ => simp [pureStep] at h
      | _ => simp [pureStep] at h
  | ret v =>
      by_cases hv : isValue v = true
      · simp only [pureStep, hv, if_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hcfg, hα⟩ := h
        subst hcfg
        subst hα
        exact LIOStep.retStep hv
      · simp [pureStep, hv] at h
  | done v => simp [pureStep] at h
  | bind t1 t2 =>
      cases t1 with
      | done v =>
          simp only [pureStep, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨hcfg, hα⟩ := h
          subst hcfg
          subst hα
          exact LIOStep.bind
      | _ => simp [pureStep] at h
  | label t1 t2 =>
      cases t1 with
      | labLit l1 =>
          cases t2 with
          | val v =>
              by_cases hc : (labelLeDec lcur l1 && labelLeDec l1 lclr) = true
              · simp only [pureStep, hc, if_true, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨hcfg, hα⟩ := h
                subst hcfg
                subst hα
                obtain ⟨h1, h2⟩ := (Bool.and_eq_true_iff _ _).mp hc
                exact LIOStep.label ((labelLeDec_iff _ _).mp h1) ((labelLeDec_iff _ _).mp h2)
              · simp [pureStep, hc] at h
          | _ => simp [pureStep] at h
      | _ => simp [pureStep] at h
  | labelOf t =>
      cases t with
      | val v =>
          cases v with
          | labeled v' l =>
              simp only [pureStep, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨hcfg, hα⟩ := h
              subst hcfg
              subst hα
              exact LIOStep.labelOf
          | _ => simp [pureStep] at h
      | _ => simp [pureStep] at h
  | unlabel t =>
      cases t with
      | val v =>
          cases v with
          | labeled v' l =>
              by_cases hc : labelLeDec (labelJoin lcur l) lclr = true
              · simp only [pureStep, hc, if_true, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨hcfg, hα⟩ := h
                subst hcfg
                subst hα
                exact LIOStep.unlabel ((labelLeDec_iff _ _).mp hc)
              · simp [pureStep, hc] at h
          | _ => simp [pureStep] at h
      | _ => simp [pureStep] at h
  | getLabel =>
      simp only [pureStep, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hcfg, hα⟩ := h
      subst hcfg
      subst hα
      exact LIOStep.getLabel
  | getClearance =>
      simp only [pureStep, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hcfg, hα⟩ := h
      subst hcfg
      subst hα
      exact LIOStep.getClearance
  | lowerClearance t =>
      cases t with
      | labLit l1 =>
          by_cases hc : (labelLeDec lcur l1 && labelLeDec l1 lclr) = true
          · simp only [pureStep, hc, if_true, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨hcfg, hα⟩ := h
            subst hcfg
            subst hα
            obtain ⟨h1, h2⟩ := (Bool.and_eq_true_iff _ _).mp hc
            exact LIOStep.lowerClearance ((labelLeDec_iff _ _).mp h1) ((labelLeDec_iff _ _).mp h2)
          · simp [pureStep, hc] at h
      | _ => simp [pureStep] at h
  | toLabeled t1 t2 =>
      cases t1 with
      | labLit l1 =>
          by_cases hc : (labelLeDec lcur l1 && labelLeDec l1 lclr) = true
          · simp only [pureStep, hc, if_true, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨hcfg, hα⟩ := h
            subst hcfg
            subst hα
            obtain ⟨h1, h2⟩ := (Bool.and_eq_true_iff _ _).mp hc
            exact LIOStep.toLabeled ((labelLeDec_iff _ _).mp h1) ((labelLeDec_iff _ _).mp h2)
          · simp [pureStep, hc] at h
      | _ => simp [pureStep] at h
  | comp l1 l3 l2 t =>
      cases t with
      | done v =>
          by_cases hc : labelLeDec lcur l2 = true
          · simp only [pureStep, hc, if_true, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨hcfg, hα⟩ := h
            subst hcfg
            subst hα
            exact LIOStep.reset ((labelLeDec_iff _ _).mp hc)
          · simp [pureStep, hc] at h
      | _ => simp [pureStep] at h
  | store t1 t2 => simp [pureStep] at h
  | fetch t1 t2 => simp [pureStep] at h
  | labLit l => simp [pureStep] at h
  | joinOp t1 t2 =>
      cases t1 with
      | labLit l1 =>
          cases t2 with
          | labLit l2 =>
              simp only [pureStep, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨hcfg, hα⟩ := h
              subst hcfg
              subst hα
              exact LIOStep.labelJoinOp
          | _ => simp [pureStep] at h
      | _ => simp [pureStep] at h
  | meetOp t1 t2 =>
      cases t1 with
      | labLit l1 =>
          cases t2 with
          | labLit l2 =>
              simp only [pureStep, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨hcfg, hα⟩ := h
              subst hcfg
              subst hα
              exact LIOStep.labelMeetOp
          | _ => simp [pureStep] at h
      | _ => simp [pureStep] at h
  | val v => simp [pureStep] at h

/-- The context `findRedexInner` returns is always well-formed: right
    positions hold values by construction. -/
theorem findRedexInner_ok {t : Term} :
    ∀ {E : ECtx} {r : Term}, findRedexInner t = some (E, r) → E.ok = true := by
  induction t with
  | app t1 t2 ih1 ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hv : isValue t1 = true
      · simp only [hv, if_true] at h
        by_cases hr2 : isRedex t2 = true
        · simp only [hr2, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, _hr⟩ := h
          subst hE
          simp [ECtx.ok, hv]
        · simp only [hr2, if_false] at h
          obtain ⟨⟨E', r'⟩, h2, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [ECtx.ok, hv, ih2 h2]
      · simp only [hv, if_false] at h
        by_cases hr1 : isRedex t1 = true
        · simp only [hr1, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, _hr⟩ := h
          subst hE
          simp [ECtx.ok]
        · simp only [hr1, if_false] at h
          obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [ECtx.ok, ih1 h1]
  | if_ c t2 t3 ih =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex c = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, _hr⟩ := h
        subst hE
        simp [ECtx.ok]
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [ECtx.ok, ih h1]
  | bind t1 t2 ih =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex t1 = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, _hr⟩ := h
        subst hE
        simp [ECtx.ok]
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [ECtx.ok, ih h1]
  | label t1 t2 ih1 ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hv : isValue t1 = true
      · simp only [hv, if_true] at h
        by_cases hr2 : isRedex t2 = true
        · simp only [hr2, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, _hr⟩ := h
          subst hE
          simp [ECtx.ok, hv]
        · simp only [hr2, if_false] at h
          obtain ⟨⟨E', r'⟩, h2, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [ECtx.ok, hv, ih2 h2]
      · simp only [hv, if_false] at h
        by_cases hr1 : isRedex t1 = true
        · simp only [hr1, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, _hr⟩ := h
          subst hE
          simp [ECtx.ok]
        · simp only [hr1, if_false] at h
          obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [ECtx.ok, ih1 h1]
  | labelOf t ih =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex t = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, _hr⟩ := h
        subst hE
        simp [ECtx.ok]
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [ECtx.ok, ih h1]
  | unlabel t ih =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex t = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, _hr⟩ := h
        subst hE
        simp [ECtx.ok]
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [ECtx.ok, ih h1]
  | lowerClearance t ih =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex t = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, _hr⟩ := h
        subst hE
        simp [ECtx.ok]
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [ECtx.ok, ih h1]
  | toLabeled t1 t2 ih1 _ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex t1 = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, _hr⟩ := h
        subst hE
        simp [ECtx.ok]
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [ECtx.ok, ih1 h1]
  | comp l1 l3 l2 t ih =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex t = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, _hr⟩ := h
        subst hE
        simp [ECtx.ok]
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [ECtx.ok, ih h1]
  | store t1 t2 ih1 ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hv : isValue t1 = true
      · simp only [hv, if_true] at h
        by_cases hr2 : isRedex t2 = true
        · simp only [hr2, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, _hr⟩ := h
          subst hE
          simp [ECtx.ok, hv]
        · simp only [hr2, if_false] at h
          obtain ⟨⟨E', r'⟩, h2, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [ECtx.ok, hv, ih2 h2]
      · simp only [hv, if_false] at h
        by_cases hr1 : isRedex t1 = true
        · simp only [hr1, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, _hr⟩ := h
          subst hE
          simp [ECtx.ok]
        · simp only [hr1, if_false] at h
          obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [ECtx.ok, ih1 h1]
  | fetch t1 t2 ih1 ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hv : isValue t1 = true
      · simp only [hv, if_true] at h
        by_cases hr2 : isRedex t2 = true
        · simp only [hr2, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, _hr⟩ := h
          subst hE
          simp [ECtx.ok, hv]
        · simp only [hr2, if_false] at h
          obtain ⟨⟨E', r'⟩, h2, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [ECtx.ok, hv, ih2 h2]
      · simp only [hv, if_false] at h
        by_cases hr1 : isRedex t1 = true
        · simp only [hr1, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, _hr⟩ := h
          subst hE
          simp [ECtx.ok]
        · simp only [hr1, if_false] at h
          obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [ECtx.ok, ih1 h1]
  | joinOp t1 t2 ih1 ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hv : isValue t1 = true
      · simp only [hv, if_true] at h
        by_cases hr2 : isRedex t2 = true
        · simp only [hr2, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, _hr⟩ := h
          subst hE
          simp [ECtx.ok, hv]
        · simp only [hr2, if_false] at h
          obtain ⟨⟨E', r'⟩, h2, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [ECtx.ok, hv, ih2 h2]
      · simp only [hv, if_false] at h
        by_cases hr1 : isRedex t1 = true
        · simp only [hr1, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, _hr⟩ := h
          subst hE
          simp [ECtx.ok]
        · simp only [hr1, if_false] at h
          obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [ECtx.ok, ih1 h1]
  | meetOp t1 t2 ih1 ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hv : isValue t1 = true
      · simp only [hv, if_true] at h
        by_cases hr2 : isRedex t2 = true
        · simp only [hr2, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, _hr⟩ := h
          subst hE
          simp [ECtx.ok, hv]
        · simp only [hr2, if_false] at h
          obtain ⟨⟨E', r'⟩, h2, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [ECtx.ok, hv, ih2 h2]
      · simp only [hv, if_false] at h
        by_cases hr1 : isRedex t1 = true
        · simp only [hr1, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, _hr⟩ := h
          subst hE
          simp [ECtx.ok]
        · simp only [hr1, if_false] at h
          obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [ECtx.ok, ih1 h1]
  | var n => intro E r h; simp [findRedexInner] at h
  | lam t _ih => intro E r h; simp [findRedexInner] at h
  | fix t _ih => intro E r h; simp [findRedexInner] at h
  | ret t _ih => intro E r h; simp [findRedexInner] at h
  | done t _ih => intro E r h; simp [findRedexInner] at h
  | labLit l => intro E r h; simp [findRedexInner] at h
  | val v => intro E r h; simp [findRedexInner] at h
  | getLabel => intro E r h; simp [findRedexInner] at h
  | getClearance => intro E r h; simp [findRedexInner] at h

/-- The context `findRedex` returns is always well-formed. -/
theorem findRedex_ok {t : Term} {E : ECtx} {r : Term}
    (h : findRedex t = some (E, r)) : E.ok = true := by
  unfold findRedex at h
  by_cases hr : isRedex t = true
  · simp only [hr, if_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hE, _hr⟩ := h
    subst hE
    rfl
  · simp only [hr, if_false] at h
    exact findRedexInner_ok h

/-- The context `findRedexInner` returns really does decompose the term:
    plugging the redex back in recovers it. -/
theorem findRedexInner_plug {t : Term} :
    ∀ {E : ECtx} {r : Term}, findRedexInner t = some (E, r) → plug E r = t := by
  induction t with
  | app t1 t2 ih1 ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hv : isValue t1 = true
      · simp only [hv, if_true] at h
        by_cases hr2 : isRedex t2 = true
        · simp only [hr2, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, hr'⟩ := h
          subst hE
          simp [plug]
          exact hr'.symm
        · simp only [hr2, if_false] at h
          obtain ⟨⟨E', r'⟩, h2, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [plug, ih2 h2]
      · simp only [hv, if_false] at h
        by_cases hr1 : isRedex t1 = true
        · simp only [hr1, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, hr'⟩ := h
          subst hE
          simp [plug]
          exact hr'.symm
        · simp only [hr1, if_false] at h
          obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [plug, ih1 h1]
  | if_ c t2 t3 ih =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex c = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, hr'⟩ := h
        subst hE
        simp [plug]
        exact hr'.symm
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [plug, ih h1]
  | bind t1 t2 ih =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex t1 = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, hr'⟩ := h
        subst hE
        simp [plug]
        exact hr'.symm
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [plug, ih h1]
  | label t1 t2 ih1 ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hv : isValue t1 = true
      · simp only [hv, if_true] at h
        by_cases hr2 : isRedex t2 = true
        · simp only [hr2, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, hr'⟩ := h
          subst hE
          simp [plug]
          exact hr'.symm
        · simp only [hr2, if_false] at h
          obtain ⟨⟨E', r'⟩, h2, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [plug, ih2 h2]
      · simp only [hv, if_false] at h
        by_cases hr1 : isRedex t1 = true
        · simp only [hr1, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, hr'⟩ := h
          subst hE
          simp [plug]
          exact hr'.symm
        · simp only [hr1, if_false] at h
          obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [plug, ih1 h1]
  | labelOf t ih =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex t = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, hr'⟩ := h
        subst hE
        simp [plug]
        exact hr'.symm
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [plug, ih h1]
  | unlabel t ih =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex t = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, hr'⟩ := h
        subst hE
        simp [plug]
        exact hr'.symm
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [plug, ih h1]
  | lowerClearance t ih =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex t = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, hr'⟩ := h
        subst hE
        simp [plug]
        exact hr'.symm
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [plug, ih h1]
  | toLabeled t1 t2 ih1 _ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex t1 = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, hr'⟩ := h
        subst hE
        simp [plug]
        exact hr'.symm
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [plug, ih1 h1]
  | comp l1 l3 l2 t ih =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex t = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, hr'⟩ := h
        subst hE
        simp [plug]
        exact hr'.symm
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [plug, ih h1]
  | store t1 t2 ih1 ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hv : isValue t1 = true
      · simp only [hv, if_true] at h
        by_cases hr2 : isRedex t2 = true
        · simp only [hr2, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, hr'⟩ := h
          subst hE
          simp [plug]
          exact hr'.symm
        · simp only [hr2, if_false] at h
          obtain ⟨⟨E', r'⟩, h2, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [plug, ih2 h2]
      · simp only [hv, if_false] at h
        by_cases hr1 : isRedex t1 = true
        · simp only [hr1, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, hr'⟩ := h
          subst hE
          simp [plug]
          exact hr'.symm
        · simp only [hr1, if_false] at h
          obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [plug, ih1 h1]
  | fetch t1 t2 ih1 ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hv : isValue t1 = true
      · simp only [hv, if_true] at h
        by_cases hr2 : isRedex t2 = true
        · simp only [hr2, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, hr'⟩ := h
          subst hE
          simp [plug]
          exact hr'.symm
        · simp only [hr2, if_false] at h
          obtain ⟨⟨E', r'⟩, h2, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [plug, ih2 h2]
      · simp only [hv, if_false] at h
        by_cases hr1 : isRedex t1 = true
        · simp only [hr1, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, hr'⟩ := h
          subst hE
          simp [plug]
          exact hr'.symm
        · simp only [hr1, if_false] at h
          obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [plug, ih1 h1]
  | joinOp t1 t2 ih1 ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hv : isValue t1 = true
      · simp only [hv, if_true] at h
        by_cases hr2 : isRedex t2 = true
        · simp only [hr2, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, hr'⟩ := h
          subst hE
          simp [plug]
          exact hr'.symm
        · simp only [hr2, if_false] at h
          obtain ⟨⟨E', r'⟩, h2, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [plug, ih2 h2]
      · simp only [hv, if_false] at h
        by_cases hr1 : isRedex t1 = true
        · simp only [hr1, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, hr'⟩ := h
          subst hE
          simp [plug]
          exact hr'.symm
        · simp only [hr1, if_false] at h
          obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [plug, ih1 h1]
  | meetOp t1 t2 ih1 ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hv : isValue t1 = true
      · simp only [hv, if_true] at h
        by_cases hr2 : isRedex t2 = true
        · simp only [hr2, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, hr'⟩ := h
          subst hE
          simp [plug]
          exact hr'.symm
        · simp only [hr2, if_false] at h
          obtain ⟨⟨E', r'⟩, h2, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [plug, ih2 h2]
      · simp only [hv, if_false] at h
        by_cases hr1 : isRedex t1 = true
        · simp only [hr1, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, hr'⟩ := h
          subst hE
          simp [plug]
          exact hr'.symm
        · simp only [hr1, if_false] at h
          obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [plug, ih1 h1]
  | var n => intro E r h; simp [findRedexInner] at h
  | lam t _ih => intro E r h; simp [findRedexInner] at h
  | fix t _ih => intro E r h; simp [findRedexInner] at h
  | ret t _ih => intro E r h; simp [findRedexInner] at h
  | done t _ih => intro E r h; simp [findRedexInner] at h
  | labLit l => intro E r h; simp [findRedexInner] at h
  | val v => intro E r h; simp [findRedexInner] at h
  | getLabel => intro E r h; simp [findRedexInner] at h
  | getClearance => intro E r h; simp [findRedexInner] at h

/-- The context `findRedex` returns really does decompose the term. -/
theorem findRedex_plug {t : Term} {E : ECtx} {r : Term}
    (h : findRedex t = some (E, r)) : plug E r = t := by
  unfold findRedex at h
  by_cases hr : isRedex t = true
  · simp only [hr, if_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hE, hr'⟩ := h
    subst hE
    exact hr'.symm
  · simp only [hr, if_false] at h
    exact findRedexInner_plug h

/-- A nested redex is found: the store under a `bind` is the redex,
    in the `bindL` context. (The first version of `findRedexInner`
    never returned a nested redex — this example pins the fix.) -/
example : findRedex (.bind
      (.store (.val (.str "k")) (.val (.labeled (.str "v") ⟨[], [], []⟩)))
      (.lam (.var 0)))
    = some (.bindL .hole (.lam (.var 0)),
        .store (.val (.str "k")) (.val (.labeled (.str "v") ⟨[], [], []⟩))) := rfl

/-- And the real step takes it: the store under the `bind` serializes
    and the `bind`'s first component becomes `ret unit`. -/
theorem toyRealStoreNested : realStepFn lioToyCryptosystem toyCodec ⟨[], [], []⟩
    { cfg := ⟨⟨[], [], []⟩, ⟨[], [], []⟩,
        .bind (.store (.val (.str "k")) (.val (.labeled (.str "v") ⟨[], [], []⟩)))
          (.lam (.var 0))⟩,
      inters := Dist.pure [],
      versions := fun _ => 0,
      keystore := [] }
    = Dist.pure
    { cfg := ⟨⟨[], [], []⟩, ⟨[], [], []⟩,
        .bind (.ret (.val .unit)) (.lam (.var 0))⟩,
      inters := [([.putBits (.bundled (.str "v", .str "k", 1) []) ⟨[], [], []⟩
        (.str "k")], Frac.one)],
      versions := fun k' => if k' = (.str "k") then 1 else 0,
      keystore := [] } := rfl


/-! #### §13.1 — Soundness of the real step function -/

/-- Membership in a point mass. -/
theorem mem_dist_pure {α : Type} {x y : α} :
    x ∈ (Dist.pure y).map Prod.fst ↔ x = y := by
  simp [Dist.pure]

/-- One `LIOStep` gives reachability. -/
theorem lioReach_of_step {ell : Label} {c c' : LIOCfg} {α : Event}
    (h : LIOStep ell c α c') : LIOReach ell c c' :=
  LIOReach.step h LIOReach.refl

/-- A step of the redex found by `findRedex` lifts, through the
    context, to a step (hence reachability) of the whole configuration. -/
theorem lioReach_of_redex_step {Msg PubKey PrivKey : Type} {ell : Label}
    {rc : RealCfg Msg PubKey PrivKey} {E : ECtx} {r : Term}
    {α : Event} {lcur' lclr' : Label} {t' : Term}
    (hFind : findRedex rc.cfg.term = some (E, r))
    (hStep : LIOStep ell ⟨rc.cfg.lcur, rc.cfg.lclr, r⟩ α ⟨lcur', lclr', t'⟩) :
    LIOReach ell rc.cfg ⟨lcur', lclr', plug E t'⟩ := by
  have hCtx : LIOStep ell ⟨rc.cfg.lcur, rc.cfg.lclr, plug E r⟩ α
      ⟨lcur', lclr', plug E t'⟩ :=
    LIOStep.ctx (findRedex_ok hFind) hStep
  rw [findRedex_plug hFind] at hCtx
  exact LIOReach.step hCtx LIOReach.refl

/-- A store redex whose premises hold steps (hence is reachable). -/
theorem lioReach_store {Msg PubKey PrivKey : Type} {ell : Label}
    {rc : RealCfg Msg PubKey PrivKey} {E : ECtx} {k : Val} {v : Val} {l1 : Label}
    (hFind : findRedex rc.cfg.term =
      some (E, .store (.val k) (.val (.labeled v l1))))
    (h1 : labelLe rc.cfg.lcur ell) (h2 : labelLe rc.cfg.lcur l1) :
    LIOReach ell rc.cfg
      ⟨rc.cfg.lcur, rc.cfg.lclr, plug E (.ret (.val .unit))⟩ :=
  lioReach_of_redex_step hFind (LIOStep.store h1 h2)

/-- A fetch redex that finds a valid entry steps (hence is reachable). -/
theorem lioReach_fetchValid {Msg PubKey PrivKey : Type} {ell : Label}
    {rc : RealCfg Msg PubKey PrivKey} {E : ECtx} {k vd : Val} {ld : Label}
    {v : Val} {l : Label}
    (hFind : findRedex rc.cfg.term =
      some (E, .fetch (.val k) (.val (.labeled vd ld))))
    (hA : availLe ell.A ld.A) (h : labelLe l ld) :
    LIOReach ell rc.cfg
      ⟨rc.cfg.lcur, rc.cfg.lclr, plug E (.ret (.val (.labeled v l)))⟩ :=
  lioReach_of_redex_step hFind (LIOStep.fetchValid hA h)

/-- A fetch redex that finds nothing steps to the default. -/
theorem lioReach_fetchNothing {Msg PubKey PrivKey : Type} {ell : Label}
    {rc : RealCfg Msg PubKey PrivKey} {E : ECtx} {k vd : Val} {ld : Label}
    (hFind : findRedex rc.cfg.term =
      some (E, .fetch (.val k) (.val (.labeled vd ld))))
    (hA : availLe ell.A ld.A) :
    LIOReach ell rc.cfg
      ⟨rc.cfg.lcur, rc.cfg.lclr, plug E (.ret (.val (.labeled vd ld)))⟩ :=
  lioReach_of_redex_step hFind (LIOStep.fetchInvalidNothing hA)

/-- A fetch redex whose entry has too high a label steps to the default. -/
theorem lioReach_fetchInvalidLabel {Msg PubKey PrivKey : Type} {ell : Label}
    {rc : RealCfg Msg PubKey PrivKey} {E : ECtx} {k vd : Val} {ld : Label}
    {v : Val} {l : Label}
    (hFind : findRedex rc.cfg.term =
      some (E, .fetch (.val k) (.val (.labeled vd ld))))
    (hA : availLe ell.A ld.A) (h : ¬ labelLe l ld) :
    LIOReach ell rc.cfg
      ⟨rc.cfg.lcur, rc.cfg.lclr, plug E (.ret (.val (.labeled vd ld)))⟩ :=
  -- The stored value `v` (which appears only in the `.got` event, not
  -- in the resulting configuration) must be given explicitly.
  lioReach_of_redex_step hFind (LIOStep.fetchInvalidLabel (v := v) hA h)

/-- A pure redex step lifts to reachability of the whole configuration.
    Note `pureStep_sound` is stated for `pureStep ell c c.term`; here
    it is applied with `c := ⟨rc.cfg.lcur, rc.cfg.lclr, r⟩`, whose
    `.term` is `r` and whose labels are `rc.cfg`'s, so the application
    is definitionally the same call. -/
theorem lioReach_pureStep {Msg PubKey PrivKey : Type} {ell : Label}
    {rc : RealCfg Msg PubKey PrivKey} {E : ECtx} {r : Term}
    {c' : LIOCfg}
    (hFind : findRedex rc.cfg.term = some (E, r))
    (hPure : pureStep ell rc.cfg r = some (c', .skip)) :
    LIOReach ell rc.cfg ⟨c'.lcur, c'.lclr, plug E c'.term⟩ := by
  have hStep : LIOStep ell ⟨rc.cfg.lcur, rc.cfg.lclr, r⟩ .skip c' :=
    pureStep_sound (c := ⟨rc.cfg.lcur, rc.cfg.lclr, r⟩) hPure
  exact lioReach_of_redex_step hFind hStep

/-- **Soundness of the real step function** (the work of §13.1): every
    outcome of one real step is reachable from the starting
    configuration by the ideal step relation `LIOReach`. Case by case:

    - no redex: the outcome is the starting configuration itself;
    - store redex with both premises: the ideal `store` rule;
    - store redex without a premise: no step (self-loop);
    - fetch redex with availability: the ideal `fetchValid` rule if a
      valid entry deserializes with a low enough label, else one of the
      two "invalid" rules returning the default;
    - fetch redex without availability: no step (self-loop);
    - any other redex: the ideal pure step, via `pureStep_sound`;
    - a pure step that does not apply (or is not `.skip`): no step.

    No crypto assumptions are used: the store/fetch cases only need
    the decidable premises to hold, and the fetch cases only need the
    *shape* of what `deserialize` returns. -/
theorem realStepFn_sound {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (ell : Label)
    (rc : RealCfg Msg PubKey PrivKey) (rc' : RealCfg Msg PubKey PrivKey) :
    rc' ∈ (realStepFn cs codec ell rc).map Prod.fst →
    LIOReach ell rc.cfg rc'.cfg := by
  intro hmem
  cases hFind : findRedex rc.cfg.term with
  | none =>
      have hEq : realStepFn cs codec ell rc = Dist.pure rc := by
        simp only [realStepFn, hFind]
      rw [hEq, mem_dist_pure] at hmem
      subst hmem
      exact LIOReach.refl
  | some ER =>
      obtain ⟨E, r⟩ := ER
      by_cases hStore : ∃ k v l1,
        r = .store (.val k) (.val (.labeled v l1))
      · obtain ⟨k, v, l1, rfl⟩ := hStore
        by_cases hc : (labelLeDec rc.cfg.lcur ell &&
            labelLeDec rc.cfg.lcur l1) = true
        · have hEq : realStepFn cs codec ell rc =
              Dist.bind (serialize cs codec rc.keystore l1 v k (rc.versions k + 1))
                fun c =>
                  Dist.pure
                    { cfg := ⟨rc.cfg.lcur, rc.cfg.lclr,
                        plug E (.ret (.val .unit))⟩,
                      inters := distMap (fun R => R ++ [.putBits c l1 k]) rc.inters,
                      versions := fun k' =>
                        if k' = k then rc.versions k + 1 else rc.versions k',
                      keystore := rc.keystore } := by
            simp only [realStepFn, hFind, hc, if_true, if_false]
          rw [hEq, mem_bind_map_fst] at hmem
          obtain ⟨c, _hc, hmem⟩ := hmem
          rw [mem_dist_pure] at hmem
          subst hmem
          obtain ⟨h1, h2⟩ := (Bool.and_eq_true_iff _ _).mp hc
          exact lioReach_store hFind ((labelLeDec_iff _ _).mp h1)
            ((labelLeDec_iff _ _).mp h2)
        · have hEq : realStepFn cs codec ell rc = Dist.pure rc := by
            simp only [realStepFn, hFind, hc, if_true, if_false]
          rw [hEq, mem_dist_pure] at hmem
          subst hmem
          exact LIOReach.refl
      · by_cases hFetch : ∃ k vd ld,
          r = .fetch (.val k) (.val (.labeled vd ld))
        · obtain ⟨k, vd, ld, rfl⟩ := hFetch
          by_cases hA : impDec ell.A ld.A = true
          · have hEq : realStepFn cs codec ell rc =
                Dist.bind rc.inters fun R =>
                  match realStoreOf R k with
                  | none =>
                      Dist.pure { rc with cfg :=
                        ⟨rc.cfg.lcur, rc.cfg.lclr,
                          plug E (.ret (.val (.labeled vd ld)))⟩ }
                  | some (c, _l) =>
                      match deserialize cs codec rc.keystore ld c k (rc.versions k) with
                      | none =>
                          Dist.pure { rc with cfg :=
                            ⟨rc.cfg.lcur, rc.cfg.lclr,
                              plug E (.ret (.val (.labeled vd ld)))⟩ }
                      | some (v, l') =>
                          if labelLeDec l' ld then
                            Dist.pure { rc with cfg :=
                              ⟨rc.cfg.lcur, rc.cfg.lclr,
                                plug E (.ret (.val (.labeled v l')))⟩ }
                          else
                            Dist.pure { rc with cfg :=
                              ⟨rc.cfg.lcur, rc.cfg.lclr,
                                plug E (.ret (.val (.labeled vd ld)))⟩ } := by
              simp only [realStepFn, hFind, hA, if_true, if_false]
            rw [hEq, mem_bind_map_fst] at hmem
            obtain ⟨R, _hR, hmem⟩ := hmem
            cases hσ : realStoreOf R k with
            | none =>
                simp only [hσ] at hmem
                rw [mem_dist_pure] at hmem
                subst hmem
                exact lioReach_fetchNothing hFind (impDec_sound hA)
            | some sc =>
                obtain ⟨c, _l⟩ := sc
                simp only [hσ] at hmem
                cases hDes : deserialize cs codec rc.keystore ld c k (rc.versions k) with
                | none =>
                    simp only [hDes] at hmem
                    rw [mem_dist_pure] at hmem
                    subst hmem
                    exact lioReach_fetchNothing hFind (impDec_sound hA)
                | some vl =>
                    obtain ⟨v, l'⟩ := vl
                    simp only [hDes] at hmem
                    by_cases hl : labelLeDec l' ld = true
                    · simp only [hl, if_true] at hmem
                      rw [mem_dist_pure] at hmem
                      subst hmem
                      exact lioReach_fetchValid hFind (impDec_sound hA)
                        ((labelLeDec_iff _ _).mp hl)
                    · have hl' : labelLeDec l' ld = false := by
                        cases h : labelLeDec l' ld with
                        | true => exact absurd h hl
                        | false => rfl
                      have hnl : ¬ labelLe l' ld :=
                        fun h => hl ((labelLeDec_iff l' ld).mpr h)
                      simp only [hl', if_false] at hmem
                      rw [mem_dist_pure] at hmem
                      subst hmem
                      exact lioReach_fetchInvalidLabel (v := v) hFind
                        (impDec_sound hA) hnl
          · have hEq : realStepFn cs codec ell rc = Dist.pure rc := by
              simp only [realStepFn, hFind, hA, if_true, if_false]
            rw [hEq, mem_dist_pure] at hmem
            subst hmem
            exact LIOReach.refl
        · -- Pure case: `r` is neither a store nor a fetch redex.
          have hEq : realStepFn cs codec ell rc =
              match pureStep ell rc.cfg r with
              | some (c', .skip) =>
                  Dist.pure { rc with cfg := ⟨c'.lcur, c'.lclr, plug E c'.term⟩ }
              | _ => Dist.pure rc := by
            unfold realStepFn
            rw [hFind]
            cases r with
            | store t1 t2 =>
                cases t1 with
                | val k =>
                    cases t2 with
                    | val v =>
                        cases v with
                        | labeled v l1 => exact (hStore ⟨k, v, l1, rfl⟩).elim
                        | _ => rfl
                    | _ => rfl
                | _ => rfl
            | fetch t1 t2 =>
                cases t1 with
                | val k =>
                    cases t2 with
                    | val v =>
                        cases v with
                        | labeled vd ld => exact (hFetch ⟨k, vd, ld, rfl⟩).elim
                        | _ => rfl
                    | _ => rfl
                | _ => rfl
            | _ => rfl
          rw [hEq] at hmem
          obtain ⟨po, hP⟩ : ∃ po, pureStep ell rc.cfg r = po := ⟨_, rfl⟩
          cases po with
          | none =>
              rw [hP] at hmem
              change rc' ∈ (Dist.pure rc).map Prod.fst at hmem
              rw [mem_dist_pure] at hmem
              subst hmem
              exact LIOReach.refl
          | some pe =>
              obtain ⟨c', α⟩ := pe
              cases α with
              | skip =>
                  rw [hP] at hmem
                  change rc' ∈
                    (Dist.pure { rc with cfg := ⟨c'.lcur, c'.lclr, plug E c'.term⟩ }).map
                      Prod.fst at hmem
                  rw [mem_dist_pure] at hmem
                  subst hmem
                  exact lioReach_pureStep hFind hP
              | _ =>
                  rw [hP] at hmem
                  change rc' ∈ (Dist.pure rc).map Prod.fst at hmem
                  rw [mem_dist_pure] at hmem
                  subst hmem
                  exact LIOReach.refl


/-! #### §13.2 — Lemma B.6: preservation of low equivalence

    App. A.5 defines `=Cℓ` (confidentiality-only low equivalence).
    Two deviations from the printed definition, both forced by the
    proof (see the `label` counterexample `label_breaks_printed_lowEquiv`
    below, and the `bind` case of the lock-step theorem):

    (1) The printed labeled-value rule says `⟨v₁ : l₁⟩ =Cℓ ⟨v₂ : l₁⟩`
        when `C(l₁) ⊑C C(ℓ)` requires `v₁ = v₂` (syntactic equality).
        That makes lock-step preservation FALSE: labeling two
        `=Cℓ`-related but unequal high values with a low label produces
        low-labeled values with different contents. The corrected rule
        (the one LIO / Stefan et al. use) requires `v₁ =Cℓ v₂`
        recursively when the label is low. `valLowEquivC.labeled`
        below is the corrected rule.
    (2) The printed pair/application rules are asymmetric (first
        component `=Cℓ`, second component full `=ℓ`). The componentwise
        reading is used instead: the asymmetric reading breaks the
        `bind` case (the result `.app t2 v` would need `v =ℓ v'`, but
        the hypothesis only gives `v =Cℓ v'`). -/

/-- Bare-value low equivalence `=Cℓ` (App. A.5, with the corrected
    recursive labeled rule — see the §13.2 header). Booleans and strings
    must be equal (they decide branches and keys); pairs are
    componentwise; a labeled value keeps its label, and when the label
    is low its contents must be low-equivalent, otherwise only the type
    tag must agree. -/
inductive valLowEquivC (ell : Label) : Val → Val → Prop
  | unit : valLowEquivC ell .unit .unit
  | bool {b : Bool} : valLowEquivC ell (.bool b) (.bool b)
  | str {s : String} : valLowEquivC ell (.str s) (.str s)
  | pair {v1 v2 v1' v2' : Val}
      (h1 : valLowEquivC ell v1 v1') (h2 : valLowEquivC ell v2 v2') :
      valLowEquivC ell (.pair v1 v2) (.pair v1' v2')
  | labeled {v v' : Val} {l : Label}
      (hLow : confLe l.C ell.C → valLowEquivC ell v v')
      (hType : valType v = valType v') :
      valLowEquivC ell (.labeled v l) (.labeled v' l)

/-- Term low equivalence `=Cℓ` (App. A.5, componentwise — see the
    §13.2 header). Labels embedded in terms (`labLit`, `comp`) must be
    equal; every subterm is related by `=Cℓ`. -/
inductive termLowEquivC (ell : Label) : Term → Term → Prop
  | var {n : Nat} : termLowEquivC ell (.var n) (.var n)
  | lam {t t' : Term} (h : termLowEquivC ell t t') :
      termLowEquivC ell (.lam t) (.lam t')
  | app {t1 t2 t1' t2' : Term}
      (h1 : termLowEquivC ell t1 t1') (h2 : termLowEquivC ell t2 t2') :
      termLowEquivC ell (.app t1 t2) (.app t1' t2')
  | fix {t t' : Term} (h : termLowEquivC ell t t') :
      termLowEquivC ell (.fix t) (.fix t')
  | if_ {t1 t2 t3 t1' t2' t3' : Term}
      (h1 : termLowEquivC ell t1 t1') (h2 : termLowEquivC ell t2 t2')
      (h3 : termLowEquivC ell t3 t3') :
      termLowEquivC ell (.if_ t1 t2 t3) (.if_ t1' t2' t3')
  | ret {t t' : Term} (h : termLowEquivC ell t t') :
      termLowEquivC ell (.ret t) (.ret t')
  | done {t t' : Term} (h : termLowEquivC ell t t') :
      termLowEquivC ell (.done t) (.done t')
  | bind {t1 t2 t1' t2' : Term}
      (h1 : termLowEquivC ell t1 t1') (h2 : termLowEquivC ell t2 t2') :
      termLowEquivC ell (.bind t1 t2) (.bind t1' t2')
  | label {t1 t2 t1' t2' : Term}
      (h1 : termLowEquivC ell t1 t1') (h2 : termLowEquivC ell t2 t2') :
      termLowEquivC ell (.label t1 t2) (.label t1' t2')
  | labelOf {t t' : Term} (h : termLowEquivC ell t t') :
      termLowEquivC ell (.labelOf t) (.labelOf t')
  | unlabel {t t' : Term} (h : termLowEquivC ell t t') :
      termLowEquivC ell (.unlabel t) (.unlabel t')
  | getLabel : termLowEquivC ell .getLabel .getLabel
  | getClearance : termLowEquivC ell .getClearance .getClearance
  | lowerClearance {t t' : Term} (h : termLowEquivC ell t t') :
      termLowEquivC ell (.lowerClearance t) (.lowerClearance t')
  | toLabeled {t1 t2 t1' t2' : Term}
      (h1 : termLowEquivC ell t1 t1') (h2 : termLowEquivC ell t2 t2') :
      termLowEquivC ell (.toLabeled t1 t2) (.toLabeled t1' t2')
  | comp {l1 l3 l2 : Label} {t t' : Term} (h : termLowEquivC ell t t') :
      termLowEquivC ell (.comp l1 l3 l2 t) (.comp l1 l3 l2 t')
  | store {t1 t2 t1' t2' : Term}
      (h1 : termLowEquivC ell t1 t1') (h2 : termLowEquivC ell t2 t2') :
      termLowEquivC ell (.store t1 t2) (.store t1' t2')
  | fetch {t1 t2 t1' t2' : Term}
      (h1 : termLowEquivC ell t1 t1') (h2 : termLowEquivC ell t2 t2') :
      termLowEquivC ell (.fetch t1 t2) (.fetch t1' t2')
  | labLit {l : Label} : termLowEquivC ell (.labLit l) (.labLit l)
  | joinOp {t1 t2 t1' t2' : Term}
      (h1 : termLowEquivC ell t1 t1') (h2 : termLowEquivC ell t2 t2') :
      termLowEquivC ell (.joinOp t1 t2) (.joinOp t1' t2')
  | meetOp {t1 t2 t1' t2' : Term}
      (h1 : termLowEquivC ell t1 t1') (h2 : termLowEquivC ell t2 t2') :
      termLowEquivC ell (.meetOp t1 t2) (.meetOp t1' t2')
  | val {v v' : Val} (h : valLowEquivC ell v v') :
      termLowEquivC ell (.val v) (.val v')

/-- Context low equivalence: same shape, stored terms `=Cℓ`. -/
inductive ctxLowEquivC (ell : Label) : ECtx → ECtx → Prop
  | hole : ctxLowEquivC ell .hole .hole
  | appL {E E' : ECtx} {t t' : Term}
      (hE : ctxLowEquivC ell E E') (ht : termLowEquivC ell t t') :
      ctxLowEquivC ell (.appL E t) (.appL E' t')
  | appR {v v' : Term} {E E' : ECtx}
      (hv : termLowEquivC ell v v') (hE : ctxLowEquivC ell E E') :
      ctxLowEquivC ell (.appR v E) (.appR v' E')
  | ifC {E E' : ECtx} {t2 t3 t2' t3' : Term}
      (hE : ctxLowEquivC ell E E') (h2 : termLowEquivC ell t2 t2')
      (h3 : termLowEquivC ell t3 t3') :
      ctxLowEquivC ell (.ifC E t2 t3) (.ifC E' t2' t3')
  | bindL {E E' : ECtx} {t t' : Term}
      (hE : ctxLowEquivC ell E E') (ht : termLowEquivC ell t t') :
      ctxLowEquivC ell (.bindL E t) (.bindL E' t')
  | labelL {E E' : ECtx} {t t' : Term}
      (hE : ctxLowEquivC ell E E') (ht : termLowEquivC ell t t') :
      ctxLowEquivC ell (.labelL E t) (.labelL E' t')
  | labelR {v v' : Term} {E E' : ECtx}
      (hv : termLowEquivC ell v v') (hE : ctxLowEquivC ell E E') :
      ctxLowEquivC ell (.labelR v E) (.labelR v' E')
  | labelOfC {E E' : ECtx} (hE : ctxLowEquivC ell E E') :
      ctxLowEquivC ell (.labelOfC E) (.labelOfC E')
  | unlabelC {E E' : ECtx} (hE : ctxLowEquivC ell E E') :
      ctxLowEquivC ell (.unlabelC E) (.unlabelC E')
  | lowerClearanceC {E E' : ECtx} (hE : ctxLowEquivC ell E E') :
      ctxLowEquivC ell (.lowerClearanceC E) (.lowerClearanceC E')
  | toLabeledL {E E' : ECtx} {t t' : Term}
      (hE : ctxLowEquivC ell E E') (ht : termLowEquivC ell t t') :
      ctxLowEquivC ell (.toLabeledL E t) (.toLabeledL E' t')
  | compC {l1 l3 l2 : Label} {E E' : ECtx} (hE : ctxLowEquivC ell E E') :
      ctxLowEquivC ell (.compC l1 l3 l2 E) (.compC l1 l3 l2 E')
  | storeL {E E' : ECtx} {t t' : Term}
      (hE : ctxLowEquivC ell E E') (ht : termLowEquivC ell t t') :
      ctxLowEquivC ell (.storeL E t) (.storeL E' t')
  | storeR {v v' : Term} {E E' : ECtx}
      (hv : termLowEquivC ell v v') (hE : ctxLowEquivC ell E E') :
      ctxLowEquivC ell (.storeR v E) (.storeR v' E')
  | fetchL {E E' : ECtx} {t t' : Term}
      (hE : ctxLowEquivC ell E E') (ht : termLowEquivC ell t t') :
      ctxLowEquivC ell (.fetchL E t) (.fetchL E' t')
  | fetchR {v v' : Term} {E E' : ECtx}
      (hv : termLowEquivC ell v v') (hE : ctxLowEquivC ell E E') :
      ctxLowEquivC ell (.fetchR v E) (.fetchR v' E')
  | joinL {E E' : ECtx} {t t' : Term}
      (hE : ctxLowEquivC ell E E') (ht : termLowEquivC ell t t') :
      ctxLowEquivC ell (.joinL E t) (.joinL E' t')
  | joinR {v v' : Term} {E E' : ECtx}
      (hv : termLowEquivC ell v v') (hE : ctxLowEquivC ell E E') :
      ctxLowEquivC ell (.joinR v E) (.joinR v' E')
  | meetL {E E' : ECtx} {t t' : Term}
      (hE : ctxLowEquivC ell E E') (ht : termLowEquivC ell t t') :
      ctxLowEquivC ell (.meetL E t) (.meetL E' t')
  | meetR {v v' : Term} {E E' : ECtx}
      (hv : termLowEquivC ell v v') (hE : ctxLowEquivC ell E E') :
      ctxLowEquivC ell (.meetR v E) (.meetR v' E')

/-- Configuration low equivalence `=Cℓ` (App. A.5): the low clause
    (equal labels, low-equivalent terms) and the both-high clause
    (all four labels' confidentiality above `ℓ`'s; terms unconstrained). -/
inductive cfgLowEquiv (ell : Label) : LIOCfg → LIOCfg → Prop
  | low {lcur lclr : Label} {t t' : Term} (h : termLowEquivC ell t t') :
      cfgLowEquiv ell ⟨lcur, lclr, t⟩ ⟨lcur, lclr, t'⟩
  | high {lcur lclr lcur' lclr' : Label} {t t' : Term}
      (h1 : ¬ confLe lcur.C ell.C) (h2 : ¬ confLe lcur'.C ell.C)
      (h3 : ¬ confLe lclr.C ell.C) (h4 : ¬ confLe lclr'.C ell.C) :
      cfgLowEquiv ell ⟨lcur, lclr, t⟩ ⟨lcur', lclr', t'⟩

/-- Event low equivalence: `skip` with `skip`; `put`/`got` with the
    same key and label and low-equivalent labeled values; `nothing`
    with the same key. -/
inductive evLowEquivC (ell : Label) : Event → Event → Prop
  | skip : evLowEquivC ell .skip .skip
  | put {v v' : Val} {l : Label} {k : Val}
      (h : valLowEquivC ell (.labeled v l) (.labeled v' l)) :
      evLowEquivC ell (.put v l k) (.put v' l k)
  | got {v v' : Val} {l : Label} {k : Val}
      (h : valLowEquivC ell (.labeled v l) (.labeled v' l)) :
      evLowEquivC ell (.got v l k) (.got v' l k)
  | nothing {k : Val} : evLowEquivC ell (.nothing k) (.nothing k)

/-- Reflexivity of value low equivalence. -/
theorem valLowEquivC_refl (ell : Label) (v : Val) : valLowEquivC ell v v := by
  induction v with
  | unit => exact .unit
  | bool b => exact .bool
  | str s => exact .str
  | pair v1 v2 ih1 ih2 => exact .pair ih1 ih2
  | labeled v l ih => exact .labeled (fun _ => ih) rfl

/-- Reflexivity of term low equivalence. -/
theorem termLowEquivC_refl (ell : Label) (t : Term) : termLowEquivC ell t t := by
  induction t with
  | var n => exact .var
  | lam _ ih => exact .lam ih
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | fix _ ih => exact .fix ih
  | if_ _ _ _ ih1 ih2 ih3 => exact .if_ ih1 ih2 ih3
  | ret _ ih => exact .ret ih
  | done _ ih => exact .done ih
  | bind _ _ ih1 ih2 => exact .bind ih1 ih2
  | label _ _ ih1 ih2 => exact .label ih1 ih2
  | labelOf _ ih => exact .labelOf ih
  | unlabel _ ih => exact .unlabel ih
  | getLabel => exact .getLabel
  | getClearance => exact .getClearance
  | lowerClearance _ ih => exact .lowerClearance ih
  | toLabeled _ _ ih1 ih2 => exact .toLabeled ih1 ih2
  | comp _ _ _ _ ih => exact .comp ih
  | store _ _ ih1 ih2 => exact .store ih1 ih2
  | fetch _ _ ih1 ih2 => exact .fetch ih1 ih2
  | labLit _ => exact .labLit
  | joinOp _ _ ih1 ih2 => exact .joinOp ih1 ih2
  | meetOp _ _ ih1 ih2 => exact .meetOp ih1 ih2
  | val v => exact .val (valLowEquivC_refl ell v)

/-- Reflexivity of context low equivalence. -/
theorem ctxLowEquivC_refl (ell : Label) (E : ECtx) : ctxLowEquivC ell E E := by
  induction E with
  | hole => exact .hole
  | appL _ _ ih => exact .appL ih (termLowEquivC_refl ell _)
  | appR _ _ ih => exact .appR (termLowEquivC_refl ell _) ih
  | ifC _ _ _ ih => exact .ifC ih (termLowEquivC_refl ell _) (termLowEquivC_refl ell _)
  | bindL _ _ ih => exact .bindL ih (termLowEquivC_refl ell _)
  | labelL _ _ ih => exact .labelL ih (termLowEquivC_refl ell _)
  | labelR _ _ ih => exact .labelR (termLowEquivC_refl ell _) ih
  | labelOfC _ ih => exact .labelOfC ih
  | unlabelC _ ih => exact .unlabelC ih
  | lowerClearanceC _ ih => exact .lowerClearanceC ih
  | toLabeledL _ _ ih => exact .toLabeledL ih (termLowEquivC_refl ell _)
  | compC _ _ _ _ ih => exact .compC ih
  | storeL _ _ ih => exact .storeL ih (termLowEquivC_refl ell _)
  | storeR _ _ ih => exact .storeR (termLowEquivC_refl ell _) ih
  | fetchL _ _ ih => exact .fetchL ih (termLowEquivC_refl ell _)
  | fetchR _ _ ih => exact .fetchR (termLowEquivC_refl ell _) ih
  | joinL _ _ ih => exact .joinL ih (termLowEquivC_refl ell _)
  | joinR _ _ ih => exact .joinR (termLowEquivC_refl ell _) ih
  | meetL _ _ ih => exact .meetL ih (termLowEquivC_refl ell _)
  | meetR _ _ ih => exact .meetR (termLowEquivC_refl ell _) ih

/-- Low-equivalent values have the same type tag. -/
theorem valType_of_valLowEquivC {ell : Label} {v v' : Val}
    (h : valLowEquivC ell v v') : valType v = valType v' := by
  induction h with
  | unit => rfl
  | bool => rfl
  | str => rfl
  | pair _ _ ih1 ih2 => simp [valType, ih1, ih2]
  | labeled _ _ => rfl

/-- Labeling preserves value low equivalence: the corrected rule is
    closed under `label`, which is exactly what the printed
    (syntactic) rule fails — see `label_breaks_printed_lowEquiv`. -/
theorem valLowEquivC_labeled {ell : Label} {v v' : Val} {l : Label}
    (h : valLowEquivC ell v v') : valLowEquivC ell (.labeled v l) (.labeled v' l) :=
  .labeled (fun _ => h) (valType_of_valLowEquivC h)

/-- Low equivalence preserves being a value. -/
theorem termLowEquivC_isValue {ell : Label} {t t' : Term}
    (h : termLowEquivC ell t t') : isValue t = isValue t' := by
  cases h <;> rfl

/-- The existing `lowEquivC` (the printed labeled-value rule, with
    syntactic equality when the label is low) implies the corrected
    `valLowEquivC`. The converse fails — that is the `label`
    counterexample below. -/
theorem valLowEquivC_of_lowEquivC {ell : Label} {v v' : Val} {l : Label}
    (h : lowEquivC ell (v, l) (v', l)) :
    valLowEquivC ell (.labeled v l) (.labeled v' l) := by
  obtain ⟨_, hType, hLow⟩ := h
  exact .labeled
    (fun hl => by have hEq : v = v' := hLow hl; rw [hEq]; exact valLowEquivC_refl ell v')
    hType

/-- **Counterexample: the printed labeled-value rule is not closed
    under `label`.** Take `ℓ` with `C(ℓ) = [["p"]]`, a low label
    `l₁` with `C(l₁) = [["p"]]`, and a high label `l₂` with
    `C(l₂) = [["q"]]`. The high labeled booleans `⟨true : l₂⟩` and
    `⟨false : l₂⟩` are low-equivalent under the printed rule (same
    label, same type, label high so contents may differ) — but after
    labeling both with the LOW label `l₁`, the results are NOT
    low-equivalent under the printed rule, because `l₁` is low so it
    demands the contents be syntactically equal, and they are not.
    Hence lock-step preservation fails for the `label` rule under the
    printed rule: two low-equivalent configurations running
    `label l₁ ⟨true : l₂⟩` and `label l₁ ⟨false : l₂⟩` step to
    configurations whose terms are not `=Cℓ` (and whose labels are
    low, so the both-high clause does not save them either). The
    corrected recursive rule (`valLowEquivC`) does not have this
    defect: `valLowEquivC_labeled` above. -/
theorem label_breaks_printed_lowEquiv :
    lowEquivC ⟨[["p"]], [], []⟩
        (.labeled (.bool true) ⟨[["q"]], [], []⟩, ⟨[["q"]], [], []⟩)
        (.labeled (.bool false) ⟨[["q"]], [], []⟩, ⟨[["q"]], [], []⟩) ∧
    ¬ lowEquivC ⟨[["p"]], [], []⟩
        (.labeled (.labeled (.bool true) ⟨[["q"]], [], []⟩) ⟨[["p"]], [], []⟩,
          ⟨[["p"]], [], []⟩)
        (.labeled (.labeled (.bool false) ⟨[["q"]], [], []⟩) ⟨[["p"]], [], []⟩,
          ⟨[["p"]], [], []⟩) := by
  have hHigh : ¬ confLe (⟨[["q"]], [], []⟩ : Label).C (⟨[["p"]], [], []⟩ : Label).C := by
    intro h
    have hDec := (labelLeDec_iff ⟨[["q"]], [], []⟩ ⟨[["p"]], [], []⟩).mpr
      ⟨h, imp_refl _, imp_refl _⟩
    exact Bool.false_ne_true hDec
  have hLow : confLe (⟨[["p"]], [], []⟩ : Label).C (⟨[["p"]], [], []⟩ : Label).C :=
    (labelLeDec_iff ⟨[["p"]], [], []⟩ ⟨[["p"]], [], []⟩).mp rfl |>.1
  constructor
  · exact ⟨rfl, rfl, fun h => absurd h hHigh⟩
  · intro h
    obtain ⟨_, _, h3⟩ := h
    have hEq := h3 hLow
    simp only [Val.labeled.injEq] at hEq
    obtain ⟨⟨hBool, _⟩, _⟩ := hEq
    simp at hBool

/-- Joining with a high label stays high (confidentiality of a join
    is the conjunction, and `imp` eliminates the right conjunct). -/
theorem not_confLe_join {ell : Label} {lcur l : Label}
    (h : ¬ confLe l.C ell.C) : ¬ confLe (labelJoin lcur l).C ell.C := by
  intro hJoin
  exact h (imp_trans hJoin (imp_and_right lcur.C l.C))

/-- The `unlabel` premise (`lcur ⊔ l ⊑ lclr`) forces the clearance
    high whenever the unlabelled label is high: if `lclr` were low,
    transitivity through the join would make `l` low. -/
theorem not_confLe_clr_of_unlabel {ell : Label} {lcur lclr l : Label}
    (hLe : labelLe (labelJoin lcur l) lclr) (h : ¬ confLe l.C ell.C) :
    ¬ confLe lclr.C ell.C := by
  intro hClr
  exact h (imp_trans (imp_trans hClr hLe.1) (imp_and_right lcur.C l.C))

/-- If `lcur ⊑ lclr` and `lcur` is high, so is `lclr`. -/
theorem not_confLe_clr_of_cur {ell : Label} {lcur lclr : Label}
    (hLe : labelLe lcur lclr) (h : ¬ confLe lcur.C ell.C) :
    ¬ confLe lclr.C ell.C := by
  intro hClr
  exact h (imp_trans hClr hLe.1)

/-- Shifting preserves term low equivalence. -/
theorem termLowEquivC_shift (ell : Label) (c : Nat) {t t' : Term}
    (h : termLowEquivC ell t t') :
    termLowEquivC ell (Term.shift c t) (Term.shift c t') := by
  induction h generalizing c with
  | var => simp only [Term.shift]; split <;> exact .var
  | lam _ ih => exact .lam (ih (c + 1))
  | app _ _ ih1 ih2 => exact .app (ih1 c) (ih2 c)
  | fix _ ih => exact .fix (ih (c + 1))
  | if_ _ _ _ ih1 ih2 ih3 => exact .if_ (ih1 c) (ih2 c) (ih3 c)
  | ret _ ih => exact .ret (ih c)
  | done _ ih => exact .done (ih c)
  | bind _ _ ih1 ih2 => exact .bind (ih1 c) (ih2 c)
  | label _ _ ih1 ih2 => exact .label (ih1 c) (ih2 c)
  | labelOf _ ih => exact .labelOf (ih c)
  | unlabel _ ih => exact .unlabel (ih c)
  | getLabel => exact .getLabel
  | getClearance => exact .getClearance
  | lowerClearance _ ih => exact .lowerClearance (ih c)
  | toLabeled _ _ ih1 ih2 => exact .toLabeled (ih1 c) (ih2 c)
  | comp _ ih => exact .comp (ih c)
  | store _ _ ih1 ih2 => exact .store (ih1 c) (ih2 c)
  | fetch _ _ ih1 ih2 => exact .fetch (ih1 c) (ih2 c)
  | labLit => exact .labLit
  | joinOp _ _ ih1 ih2 => exact .joinOp (ih1 c) (ih2 c)
  | meetOp _ _ ih1 ih2 => exact .meetOp (ih1 c) (ih2 c)
  | val _ => exact .val ‹_›

/-- Substitution preserves term low equivalence. -/
theorem termLowEquivC_subst (ell : Label) (n : Nat) {t t' : Term} {s s' : Term}
    (ht : termLowEquivC ell t t') (hs : termLowEquivC ell s s') :
    termLowEquivC ell (Term.subst t n s) (Term.subst t' n s') := by
  induction ht generalizing n s s' with
  | var =>
      rename_i m
      by_cases hm : m = n
      · subst hm
        simp only [Term.subst, ↓reduceIte]
        exact hs
      · by_cases hm2 : m > n
        · simp only [Term.subst, hm, ↓reduceIte, hm2, ↓reduceIte]
          exact .var
        · simp only [Term.subst, hm, ↓reduceIte, hm2, ↓reduceIte]
          exact .var
  | lam _ ih =>
      exact .lam (ih (n + 1) (termLowEquivC_shift ell 0 hs))
  | app _ _ ih1 ih2 =>
      exact .app (ih1 n hs) (ih2 n hs)
  | fix _ ih =>
      exact .fix (ih (n + 1) (termLowEquivC_shift ell 0 hs))
  | if_ _ _ _ ih1 ih2 ih3 =>
      exact .if_ (ih1 n hs) (ih2 n hs) (ih3 n hs)
  | ret _ ih =>
      exact .ret (ih n hs)
  | done _ ih =>
      exact .done (ih n hs)
  | bind _ _ ih1 ih2 =>
      exact .bind (ih1 n hs) (ih2 n hs)
  | label _ _ ih1 ih2 =>
      exact .label (ih1 n hs) (ih2 n hs)
  | labelOf _ ih =>
      exact .labelOf (ih n hs)
  | unlabel _ ih =>
      exact .unlabel (ih n hs)
  | getLabel =>
      exact .getLabel
  | getClearance =>
      exact .getClearance
  | lowerClearance _ ih =>
      exact .lowerClearance (ih n hs)
  | toLabeled _ _ ih1 ih2 =>
      exact .toLabeled (ih1 n hs) (ih2 n hs)
  | comp _ ih =>
      exact .comp (ih n hs)
  | store _ _ ih1 ih2 =>
      exact .store (ih1 n hs) (ih2 n hs)
  | fetch _ _ ih1 ih2 =>
      exact .fetch (ih1 n hs) (ih2 n hs)
  | labLit =>
      exact .labLit
  | joinOp _ _ ih1 ih2 =>
      exact .joinOp (ih1 n hs) (ih2 n hs)
  | meetOp _ _ ih1 ih2 =>
      exact .meetOp (ih1 n hs) (ih2 n hs)
  | val h =>
      exact .val h

/-- The direct (non-congruence) step rules: `LIOStep` without `ctx`.
    The lock-step argument is first proved for these (where the redex
    is at the root), and the `ctx` case is reduced to it by the
    step decomposition `step_decomp`, which canonicalises every step
    as a direct step under a composed context. -/
inductive DirectStep (ell : Label) : LIOCfg → Event → LIOCfg → Prop
  | beta {lcur lclr : Label} {t1 t2 : Term} (hv : isValue t2 = true) :
      DirectStep ell ⟨lcur, lclr, .app (.lam t1) t2⟩ .skip
        ⟨lcur, lclr, Term.subst t1 0 t2⟩
  | fix {lcur lclr : Label} {t : Term} :
      DirectStep ell ⟨lcur, lclr, .fix (.lam t)⟩ .skip
        ⟨lcur, lclr, Term.subst t 0 (.fix (.lam t))⟩
  | ifTrue {lcur lclr : Label} {t2 t3 : Term} :
      DirectStep ell ⟨lcur, lclr, .if_ (.val (.bool true)) t2 t3⟩ .skip
        ⟨lcur, lclr, t2⟩
  | ifFalse {lcur lclr : Label} {t2 t3 : Term} :
      DirectStep ell ⟨lcur, lclr, .if_ (.val (.bool false)) t2 t3⟩ .skip
        ⟨lcur, lclr, t3⟩
  | retStep {lcur lclr : Label} {v : Term} (hv : isValue v = true) :
      DirectStep ell ⟨lcur, lclr, .ret v⟩ .skip ⟨lcur, lclr, .done v⟩
  | bind {lcur lclr : Label} {v t2 : Term} :
      DirectStep ell ⟨lcur, lclr, .bind (.done v) t2⟩ .skip
        ⟨lcur, lclr, .app t2 v⟩
  | label {lcur lclr : Label} {l1 : Label} {v : Val}
      (h1 : labelLe lcur l1) (h2 : labelLe l1 lclr) :
      DirectStep ell ⟨lcur, lclr, .label (.labLit l1) (.val v)⟩ .skip
        ⟨lcur, lclr, .ret (.val (.labeled v l1))⟩
  | labelOf {lcur lclr : Label} {v : Val} {l : Label} :
      DirectStep ell ⟨lcur, lclr, .labelOf (.val (.labeled v l))⟩ .skip
        ⟨lcur, lclr, .ret (.labLit l)⟩
  | unlabel {lcur lclr : Label} {v : Val} {l : Label}
      (h : labelLe (labelJoin lcur l) lclr) :
      DirectStep ell ⟨lcur, lclr, .unlabel (.val (.labeled v l))⟩ .skip
        ⟨labelJoin lcur l, lclr, .ret (.val v)⟩
  | getLabel {lcur lclr : Label} :
      DirectStep ell ⟨lcur, lclr, .getLabel⟩ .skip
        ⟨lcur, lclr, .ret (.labLit lcur)⟩
  | getClearance {lcur lclr : Label} :
      DirectStep ell ⟨lcur, lclr, .getClearance⟩ .skip
        ⟨lcur, lclr, .ret (.labLit lclr)⟩
  | lowerClearance {lcur lclr : Label} {l1 : Label}
      (h1 : labelLe lcur l1) (h2 : labelLe l1 lclr) :
      DirectStep ell ⟨lcur, lclr, .lowerClearance (.labLit l1)⟩ .skip
        ⟨lcur, l1, .ret (.val .unit)⟩
  | labelJoinOp {lcur lclr : Label} {l1 l2 : Label} :
      DirectStep ell ⟨lcur, lclr, .joinOp (.labLit l1) (.labLit l2)⟩ .skip
        ⟨lcur, lclr, .labLit (labelJoin l1 l2)⟩
  | labelMeetOp {lcur lclr : Label} {l1 l2 : Label} :
      DirectStep ell ⟨lcur, lclr, .meetOp (.labLit l1) (.labLit l2)⟩ .skip
        ⟨lcur, lclr, .labLit (labelMeet l1 l2)⟩
  | toLabeled {lcur lclr : Label} {l1 : Label} {t : Term}
      (h1 : labelLe lcur l1) (h2 : labelLe l1 lclr) :
      DirectStep ell ⟨lcur, lclr, .toLabeled (.labLit l1) t⟩ .skip
        ⟨lcur, lclr, .comp lcur lclr l1 t⟩
  | reset {lcur lclr : Label} {l1 l3 l2 : Label} {v : Term}
      (h : labelLe lcur l2) :
      DirectStep ell ⟨lcur, lclr, .comp l1 l3 l2 (.done v)⟩ .skip
        ⟨l1, l3, .label (.labLit l2) v⟩
  | store {lcur lclr : Label} {k : Val} {v : Val} {l1 : Label}
      (h1 : labelLe lcur ell) (h2 : labelLe lcur l1) :
      DirectStep ell ⟨lcur, lclr, .store (.val k) (.val (.labeled v l1))⟩
        (.put v l1 k) ⟨lcur, lclr, .ret (.val .unit)⟩
  | fetchValid {lcur lclr : Label} {k : Val} {vd : Val} {ld : Label}
      {v : Val} {l : Label}
      (hA : availLe ell.A ld.A) (h : labelLe l ld) :
      DirectStep ell ⟨lcur, lclr, .fetch (.val k) (.val (.labeled vd ld))⟩
        (.got v l k) ⟨lcur, lclr, .ret (.val (.labeled v l))⟩
  | fetchInvalidNothing {lcur lclr : Label} {k : Val} {vd : Val} {ld : Label}
      (hA : availLe ell.A ld.A) :
      DirectStep ell ⟨lcur, lclr, .fetch (.val k) (.val (.labeled vd ld))⟩
        (.nothing k) ⟨lcur, lclr, .ret (.val (.labeled vd ld))⟩
  | fetchInvalidLabel {lcur lclr : Label} {k : Val} {vd : Val} {ld : Label}
      {v : Val} {l : Label}
      (hA : availLe ell.A ld.A) (h : ¬ labelLe l ld) :
      DirectStep ell ⟨lcur, lclr, .fetch (.val k) (.val (.labeled vd ld))⟩
        (.got v l k) ⟨lcur, lclr, .ret (.val (.labeled vd ld))⟩

/-- A direct step is a step. -/
theorem lioStep_of_directStep {ell : Label} {c : LIOCfg} {α : Event} {c' : LIOCfg}
    (h : DirectStep ell c α c') : LIOStep ell c α c' := by
  cases h with
  | beta hv => exact LIOStep.beta hv
  | fix => exact LIOStep.fix
  | ifTrue => exact LIOStep.ifTrue
  | ifFalse => exact LIOStep.ifFalse
  | retStep hv => exact LIOStep.retStep hv
  | bind => exact LIOStep.bind
  | label h1 h2 => exact LIOStep.label h1 h2
  | labelOf => exact LIOStep.labelOf
  | unlabel h => exact LIOStep.unlabel h
  | getLabel => exact LIOStep.getLabel
  | getClearance => exact LIOStep.getClearance
  | lowerClearance h1 h2 => exact LIOStep.lowerClearance h1 h2
  | labelJoinOp => exact LIOStep.labelJoinOp
  | labelMeetOp => exact LIOStep.labelMeetOp
  | toLabeled h1 h2 => exact LIOStep.toLabeled h1 h2
  | reset h => exact LIOStep.reset h
  | store h1 h2 => exact LIOStep.store h1 h2
  | fetchValid hA h => exact LIOStep.fetchValid hA h
  | fetchInvalidNothing hA => exact LIOStep.fetchInvalidNothing hA
  | fetchInvalidLabel hA h => exact LIOStep.fetchInvalidLabel hA h

/-- Context composition: plugging into the composed context is plugging
    twice. -/
def ECtx.comp : ECtx → ECtx → ECtx
  | .hole, E2 => E2
  | .appL E t, E2 => .appL (ECtx.comp E E2) t
  | .appR v E, E2 => .appR v (ECtx.comp E E2)
  | .ifC E t2 t3, E2 => .ifC (ECtx.comp E E2) t2 t3
  | .bindL E t, E2 => .bindL (ECtx.comp E E2) t
  | .labelL E t, E2 => .labelL (ECtx.comp E E2) t
  | .labelR v E, E2 => .labelR v (ECtx.comp E E2)
  | .labelOfC E, E2 => .labelOfC (ECtx.comp E E2)
  | .unlabelC E, E2 => .unlabelC (ECtx.comp E E2)
  | .lowerClearanceC E, E2 => .lowerClearanceC (ECtx.comp E E2)
  | .toLabeledL E t, E2 => .toLabeledL (ECtx.comp E E2) t
  | .compC l1 l3 l2 E, E2 => .compC l1 l3 l2 (ECtx.comp E E2)
  | .storeL E t, E2 => .storeL (ECtx.comp E E2) t
  | .storeR v E, E2 => .storeR v (ECtx.comp E E2)
  | .fetchL E t, E2 => .fetchL (ECtx.comp E E2) t
  | .fetchR v E, E2 => .fetchR v (ECtx.comp E E2)
  | .joinL E t, E2 => .joinL (ECtx.comp E E2) t
  | .joinR v E, E2 => .joinR v (ECtx.comp E E2)
  | .meetL E t, E2 => .meetL (ECtx.comp E E2) t
  | .meetR v E, E2 => .meetR v (ECtx.comp E E2)

theorem plug_comp (E1 E2 : ECtx) (t : Term) :
    plug (ECtx.comp E1 E2) t = plug E1 (plug E2 t) := by
  induction E1 with
  | hole => rfl
  | appL _ _ ih => simp [ECtx.comp, plug, ih]
  | appR _ _ ih => simp [ECtx.comp, plug, ih]
  | ifC _ _ _ ih => simp [ECtx.comp, plug, ih]
  | bindL _ _ ih => simp [ECtx.comp, plug, ih]
  | labelL _ _ ih => simp [ECtx.comp, plug, ih]
  | labelR _ _ ih => simp [ECtx.comp, plug, ih]
  | labelOfC _ ih => simp [ECtx.comp, plug, ih]
  | unlabelC _ ih => simp [ECtx.comp, plug, ih]
  | lowerClearanceC _ ih => simp [ECtx.comp, plug, ih]
  | toLabeledL _ _ ih => simp [ECtx.comp, plug, ih]
  | compC _ _ _ _ ih => simp [ECtx.comp, plug, ih]
  | storeL _ _ ih => simp [ECtx.comp, plug, ih]
  | storeR _ _ ih => simp [ECtx.comp, plug, ih]
  | fetchL _ _ ih => simp [ECtx.comp, plug, ih]
  | fetchR _ _ ih => simp [ECtx.comp, plug, ih]
  | joinL _ _ ih => simp [ECtx.comp, plug, ih]
  | joinR _ _ ih => simp [ECtx.comp, plug, ih]
  | meetL _ _ ih => simp [ECtx.comp, plug, ih]
  | meetR _ _ ih => simp [ECtx.comp, plug, ih]

theorem ok_comp {E1 E2 : ECtx} (h1 : E1.ok = true) (h2 : E2.ok = true) :
    (ECtx.comp E1 E2).ok = true := by
  induction E1 with
  | hole => exact h2
  | appL _ _ ih => exact ih h1
  | appR _ _ ih =>
      simp only [ECtx.ok, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, ih h1.2⟩
  | ifC _ _ _ ih => exact ih h1
  | bindL _ _ ih => exact ih h1
  | labelL _ _ ih => exact ih h1
  | labelR _ _ ih =>
      simp only [ECtx.ok, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, ih h1.2⟩
  | labelOfC _ ih => exact ih h1
  | unlabelC _ ih => exact ih h1
  | lowerClearanceC _ ih => exact ih h1
  | toLabeledL _ _ ih => exact ih h1
  | compC _ _ _ _ ih => exact ih h1
  | storeL _ _ ih => exact ih h1
  | storeR _ _ ih =>
      simp only [ECtx.ok, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, ih h1.2⟩
  | fetchL _ _ ih => exact ih h1
  | fetchR _ _ ih =>
      simp only [ECtx.ok, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, ih h1.2⟩
  | joinL _ _ ih => exact ih h1
  | joinR _ _ ih =>
      simp only [ECtx.ok, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, ih h1.2⟩
  | meetL _ _ ih => exact ih h1
  | meetR _ _ ih =>
      simp only [ECtx.ok, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, ih h1.2⟩

/-- Context composition preserves context low equivalence. -/
theorem ctxLowEquivC_comp {ell : Label} {E1 E1' E2 E2' : ECtx}
    (h1 : ctxLowEquivC ell E1 E1') (h2 : ctxLowEquivC ell E2 E2') :
    ctxLowEquivC ell (ECtx.comp E1 E2) (ECtx.comp E1' E2') := by
  induction h1 with
  | hole => exact h2
  | appL _ ht ih => exact .appL ih ht
  | appR hv _ ih => exact .appR hv ih
  | ifC _ h2 h3 ih => exact .ifC ih h2 h3
  | bindL _ ht ih => exact .bindL ih ht
  | labelL _ ht ih => exact .labelL ih ht
  | labelR hv _ ih => exact .labelR hv ih
  | labelOfC _ ih => exact .labelOfC ih
  | unlabelC _ ih => exact .unlabelC ih
  | lowerClearanceC _ ih => exact .lowerClearanceC ih
  | toLabeledL _ ht ih => exact .toLabeledL ih ht
  | compC _ ih => exact .compC ih
  | storeL _ ht ih => exact .storeL ih ht
  | storeR hv _ ih => exact .storeR hv ih
  | fetchL _ ht ih => exact .fetchL ih ht
  | fetchR hv _ ih => exact .fetchR hv ih
  | joinL _ ht ih => exact .joinL ih ht
  | joinR hv _ ih => exact .joinR hv ih
  | meetL _ ht ih => exact .meetL ih ht
  | meetR hv _ ih => exact .meetR hv ih

/-- Plugging preserves low equivalence. -/
theorem plug_congr {ell : Label} {E E' : ECtx} (t t' : Term)
    (hE : ctxLowEquivC ell E E') (ht : termLowEquivC ell t t') :
    termLowEquivC ell (plug E t) (plug E' t') := by
  induction hE generalizing t t' with
  | hole => exact ht
  | appL _ ht2 ih => exact .app (ih _ _ ht) ht2
  | appR hv _ ih => exact .app hv (ih _ _ ht)
  | ifC _ h2 h3 ih => exact .if_ (ih _ _ ht) h2 h3
  | bindL _ ht2 ih => exact .bind (ih _ _ ht) ht2
  | labelL _ ht2 ih => exact .label (ih _ _ ht) ht2
  | labelR hv _ ih => exact .label hv (ih _ _ ht)
  | labelOfC _ ih => exact .labelOf (ih _ _ ht)
  | unlabelC _ ih => exact .unlabel (ih _ _ ht)
  | lowerClearanceC _ ih => exact .lowerClearance (ih _ _ ht)
  | toLabeledL _ ht2 ih => exact .toLabeled (ih _ _ ht) ht2
  | compC _ ih => exact .comp (ih _ _ ht)
  | storeL _ ht2 ih => exact .store (ih _ _ ht) ht2
  | storeR hv _ ih => exact .store hv (ih _ _ ht)
  | fetchL _ ht2 ih => exact .fetch (ih _ _ ht) ht2
  | fetchR hv _ ih => exact .fetch hv (ih _ _ ht)
  | joinL _ ht2 ih => exact .joinOp (ih _ _ ht) ht2
  | joinR hv _ ih => exact .joinOp hv (ih _ _ ht)
  | meetL _ ht2 ih => exact .meetOp (ih _ _ ht) ht2
  | meetR hv _ ih => exact .meetOp hv (ih _ _ ht)

/-- **Step decomposition**: every `LIOStep` is a direct step under a
    (composed) context. This canonicalises the step position: two steps
    on low-equivalent terms decompose at the same position (up to
    `=Cℓ`), which is what makes the lock-step argument go through
    despite `plug` not being injective. -/
theorem step_decomp {ell : Label} {c c' : LIOCfg} {α : Event}
    (h : LIOStep ell c α c') :
    ∃ E r r', c.term = plug E r ∧ c'.term = plug E r' ∧ E.ok = true ∧
      DirectStep ell ⟨c.lcur, c.lclr, r⟩ α ⟨c'.lcur, c'.lclr, r'⟩ := by
  induction h with
  | beta hv => exact ⟨.hole, _, _, rfl, rfl, rfl, .beta hv⟩
  | fix => exact ⟨.hole, _, _, rfl, rfl, rfl, .fix⟩
  | ifTrue => exact ⟨.hole, _, _, rfl, rfl, rfl, .ifTrue⟩
  | ifFalse => exact ⟨.hole, _, _, rfl, rfl, rfl, .ifFalse⟩
  | retStep hv => exact ⟨.hole, _, _, rfl, rfl, rfl, .retStep hv⟩
  | bind => exact ⟨.hole, _, _, rfl, rfl, rfl, .bind⟩
  | label h1 h2 => exact ⟨.hole, _, _, rfl, rfl, rfl, .label h1 h2⟩
  | labelOf => exact ⟨.hole, _, _, rfl, rfl, rfl, .labelOf⟩
  | unlabel h => exact ⟨.hole, _, _, rfl, rfl, rfl, .unlabel h⟩
  | getLabel => exact ⟨.hole, _, _, rfl, rfl, rfl, .getLabel⟩
  | getClearance => exact ⟨.hole, _, _, rfl, rfl, rfl, .getClearance⟩
  | lowerClearance h1 h2 => exact ⟨.hole, _, _, rfl, rfl, rfl, .lowerClearance h1 h2⟩
  | labelJoinOp => exact ⟨.hole, _, _, rfl, rfl, rfl, .labelJoinOp⟩
  | labelMeetOp => exact ⟨.hole, _, _, rfl, rfl, rfl, .labelMeetOp⟩
  | toLabeled h1 h2 => exact ⟨.hole, _, _, rfl, rfl, rfl, .toLabeled h1 h2⟩
  | reset h => exact ⟨.hole, _, _, rfl, rfl, rfl, .reset h⟩
  | store h1 h2 => exact ⟨.hole, _, _, rfl, rfl, rfl, .store h1 h2⟩
  | fetchValid hA h => exact ⟨.hole, _, _, rfl, rfl, rfl, .fetchValid hA h⟩
  | fetchInvalidNothing hA => exact ⟨.hole, _, _, rfl, rfl, rfl, .fetchInvalidNothing hA⟩
  | fetchInvalidLabel hA h => exact ⟨.hole, _, _, rfl, rfl, rfl, .fetchInvalidLabel hA h⟩
  | ctx hok _h ih =>
      obtain ⟨E0, r, r', hT, hT', hOk0, hd⟩ := ih
      exact ⟨ECtx.comp _ E0, r, r',
        by rw [plug_comp]; exact congrArg (plug _) hT,
        by rw [plug_comp]; exact congrArg (plug _) hT',
        ok_comp hok hOk0, hd⟩

/-- A plugged term is a value exactly when the context is the hole and
    the plugged term is a value. -/
theorem isValue_plug {E : ECtx} {t : Term} :
    isValue (plug E t) = true ↔ E = .hole ∧ isValue t = true := by
  cases E with
  | hole => simp [plug]
  | appL E t2 => simp [plug, isValue]
  | appR v E => simp [plug, isValue]
  | ifC E t2 t3 => simp [plug, isValue]
  | bindL E t2 => simp [plug, isValue]
  | labelL E t2 => simp [plug, isValue]
  | labelR v E => simp [plug, isValue]
  | labelOfC E => simp [plug, isValue]
  | unlabelC E => simp [plug, isValue]
  | lowerClearanceC E => simp [plug, isValue]
  | toLabeledL E t2 => simp [plug, isValue]
  | compC l1 l3 l2 E => simp [plug, isValue]
  | storeL E t2 => simp [plug, isValue]
  | storeR v E => simp [plug, isValue]
  | fetchL E t2 => simp [plug, isValue]
  | fetchR v E => simp [plug, isValue]
  | joinL E t2 => simp [plug, isValue]
  | joinR v E => simp [plug, isValue]
  | meetL E t2 => simp [plug, isValue]
  | meetR v E => simp [plug, isValue]

/-- Values do not step. -/
theorem values_dont_step {ell : Label} {c : LIOCfg}
    {α : Event} {c' : LIOCfg} (hv : isValue c.term = true)
    (h : LIOStep ell c α c') : False := by
  induction h with
  | beta _hv2 => simp [isValue] at hv
  | fix => simp [isValue] at hv
  | ifTrue => simp [isValue] at hv
  | ifFalse => simp [isValue] at hv
  | retStep _hv2 => simp [isValue] at hv
  | bind => simp [isValue] at hv
  | label _ _ => simp [isValue] at hv
  | labelOf => simp [isValue] at hv
  | unlabel _ => simp [isValue] at hv
  | getLabel => simp [isValue] at hv
  | getClearance => simp [isValue] at hv
  | lowerClearance _ _ => simp [isValue] at hv
  | labelJoinOp => simp [isValue] at hv
  | labelMeetOp => simp [isValue] at hv
  | toLabeled _ _ => simp [isValue] at hv
  | reset _ => simp [isValue] at hv
  | store _ _ => simp [isValue] at hv
  | fetchValid _ _ => simp [isValue] at hv
  | fetchInvalidNothing _ => simp [isValue] at hv
  | fetchInvalidLabel _ _ => simp [isValue] at hv
  | ctx _hok _h ih =>
      rw [isValue_plug] at hv
      exact ih hv.2

/-- A direct redex is not a value. -/
theorem directStep_not_value {ell : Label} {lcur lclr : Label} {r : Term}
    {α : Event} {c' : LIOCfg} (h : DirectStep ell ⟨lcur, lclr, r⟩ α c') :
    isValue r = false := by
  cases h <;> rfl

/-- Symmetry of value low equivalence. -/
theorem valLowEquivC_symm {ell : Label} {v v' : Val} (h : valLowEquivC ell v v') :
    valLowEquivC ell v' v := by
  induction h with
  | unit => exact .unit
  | bool => exact .bool
  | str => exact .str
  | pair _ _ ih1 ih2 => exact .pair ih1 ih2
  | labeled _hLow hType ih => exact .labeled (fun hl => ih hl) hType.symm

/-- Symmetry of term low equivalence. -/
theorem termLowEquivC_symm {ell : Label} {t t' : Term} (h : termLowEquivC ell t t') :
    termLowEquivC ell t' t := by
  induction h with
  | var => exact .var
  | lam _ ih => exact .lam ih
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | fix _ ih => exact .fix ih
  | if_ _ _ _ ih1 ih2 ih3 => exact .if_ ih1 ih2 ih3
  | ret _ ih => exact .ret ih
  | done _ ih => exact .done ih
  | bind _ _ ih1 ih2 => exact .bind ih1 ih2
  | label _ _ ih1 ih2 => exact .label ih1 ih2
  | labelOf _ ih => exact .labelOf ih
  | unlabel _ ih => exact .unlabel ih
  | getLabel => exact .getLabel
  | getClearance => exact .getClearance
  | lowerClearance _ ih => exact .lowerClearance ih
  | toLabeled _ _ ih1 ih2 => exact .toLabeled ih1 ih2
  | comp _ ih => exact .comp ih
  | store _ _ ih1 ih2 => exact .store ih1 ih2
  | fetch _ _ ih1 ih2 => exact .fetch ih1 ih2
  | labLit => exact .labLit
  | joinOp _ _ ih1 ih2 => exact .joinOp ih1 ih2
  | meetOp _ _ ih1 ih2 => exact .meetOp ih1 ih2
  | val h => exact .val (valLowEquivC_symm h)

/-- A plugged non-value term cannot be low-equivalent to a value:
    low equivalence preserves `isValue`, and a plugged term is a
    value only when the context is the hole and the term is a value. -/
theorem plug_eq_value_false {ell : Label} {E : ECtx} {t : Term} {v : Term}
    (h : termLowEquivC ell (plug E t) v) (hv : isValue v = true)
    (ht : isValue t = false) : False := by
  have hEq := termLowEquivC_isValue h
  rw [hv] at hEq
  rw [isValue_plug] at hEq
  obtain ⟨-, hVal⟩ := hEq
  rw [hVal] at ht
  simp at ht

/-- Canonical decomposition inversion (Piece 4): if two plugged terms are
    low-equivalent and both plugged terms are direct redexes (not values),
    then the redexes themselves are low-equivalent and so are the contexts.
    The `DirectStep` hypotheses are load-bearing: without them the statement
    is false (`plug` is not injective). -/
theorem plug_inv {ell : Label} {E1 E2 : ECtx} {r1 r2 : Term}
    {lcur lclr : Label} {α1 α2 : Event} {c1' c2' : LIOCfg}
    (h : termLowEquivC ell (plug E1 r1) (plug E2 r2))
    (hOk1 : E1.ok = true) (hOk2 : E2.ok = true)
    (d1 : DirectStep ell ⟨lcur, lclr, r1⟩ α1 c1')
    (d2 : DirectStep ell ⟨lcur, lclr, r2⟩ α2 c2') :
    termLowEquivC ell r1 r2 ∧ ctxLowEquivC ell E1 E2 := by
  induction E1 generalizing E2 r2 with
  | hole =>
      cases E2 with
      | hole => exact ⟨h, .hole⟩
      | appL E2' s =>
          cases d1 with
          | beta hv =>
              cases h with
              | app h1 h2 =>
                  exact (plug_eq_value_false (termLowEquivC_symm h1) rfl
                    (directStep_not_value d2)).elim
          | _ => cases h
      | appR v E2' =>
          cases d1 with
          | beta hv =>
              cases h with
              | app h1 h2 =>
                  exact (plug_eq_value_false (termLowEquivC_symm h2) hv
                    (directStep_not_value d2)).elim
          | _ => cases h
      | ifC E2' t2 t3 =>
          cases d1 with
          | ifTrue =>
              cases h with
              | if_ h1 h2 h3 =>
                  exact (plug_eq_value_false (termLowEquivC_symm h1) rfl
                    (directStep_not_value d2)).elim
          | ifFalse =>
              cases h with
              | if_ h1 h2 h3 =>
                  exact (plug_eq_value_false (termLowEquivC_symm h1) rfl
                    (directStep_not_value d2)).elim
          | _ => cases h
      | bindL E2' t2 =>
          cases d1 with
          | bind =>
              cases h with
              | bind h1 h2 =>
                  exact (plug_eq_value_false (termLowEquivC_symm h1) rfl
                    (directStep_not_value d2)).elim
          | _ => cases h
      | labelL E2' t2 =>
          cases d1 with
          | label =>
              cases h with
              | label h1 h2 =>
                  exact (plug_eq_value_false (termLowEquivC_symm h1) rfl
                    (directStep_not_value d2)).elim
          | _ => cases h
      | labelR l E2' =>
          cases d1 with
          | label =>
              cases h with
              | label h1 h2 =>
                  exact (plug_eq_value_false (termLowEquivC_symm h2) rfl
                    (directStep_not_value d2)).elim
          | _ => cases h
      | labelOfC E2' =>
          cases d1 with
          | labelOf =>
              cases h with
              | labelOf h1 =>
                  exact (plug_eq_value_false (termLowEquivC_symm h1) rfl
                    (directStep_not_value d2)).elim
          | _ => cases h
      | unlabelC E2' =>
          cases d1 with
          | unlabel =>
              cases h with
              | unlabel h1 =>
                  exact (plug_eq_value_false (termLowEquivC_symm h1) rfl
                    (directStep_not_value d2)).elim
          | _ => cases h
      | lowerClearanceC E2' =>
          cases d1 with
          | lowerClearance =>
              cases h with
              | lowerClearance h1 =>
                  exact (plug_eq_value_false (termLowEquivC_symm h1) rfl
                    (directStep_not_value d2)).elim
          | _ => cases h
      | toLabeledL E2' t2 =>
          cases d1 with
          | toLabeled =>
              cases h with
              | toLabeled h1 h2 =>
                  exact (plug_eq_value_false (termLowEquivC_symm h1) rfl
                    (directStep_not_value d2)).elim
          | _ => cases h
      | compC l1 l3 l2 E2' =>
          cases d1 with
          | reset =>
              cases h with
              | comp h1 =>
                  exact (plug_eq_value_false (termLowEquivC_symm h1) rfl
                    (directStep_not_value d2)).elim
          | _ => cases h
      | storeL E2' t2 =>
          cases d1 with
          | store =>
              cases h with
              | store h1 h2 =>
                  exact (plug_eq_value_false (termLowEquivC_symm h1) rfl
                    (directStep_not_value d2)).elim
          | _ => cases h
      | storeR k E2' =>
          cases d1 with
          | store =>
              cases h with
              | store h1 h2 =>
                  exact (plug_eq_value_false (termLowEquivC_symm h2) rfl
                    (directStep_not_value d2)).elim
          | _ => cases h
      | fetchL E2' t2 =>
          cases d1 with
          | fetchValid =>
              cases h with
              | fetch h1 h2 =>
                  exact (plug_eq_value_false (termLowEquivC_symm h1) rfl
                    (directStep_not_value d2)).elim
          | fetchInvalidNothing =>
              cases h with
              | fetch h1 h2 =>
                  exact (plug_eq_value_false (termLowEquivC_symm h1) rfl
                    (directStep_not_value d2)).elim
          | fetchInvalidLabel =>
              cases h with
              | fetch h1 h2 =>
                  exact (plug_eq_value_false (termLowEquivC_symm h1) rfl
                    (directStep_not_value d2)).elim
          | _ => cases h
      | fetchR k E2' =>
          cases d1 with
          | fetchValid =>
              cases h with
              | fetch h1 h2 =>
                  exact (plug_eq_value_false (termLowEquivC_symm h2) rfl
                    (directStep_not_value d2)).elim
          | fetchInvalidNothing =>
              cases h with
              | fetch h1 h2 =>
                  exact (plug_eq_value_false (termLowEquivC_symm h2) rfl
                    (directStep_not_value d2)).elim
          | fetchInvalidLabel =>
              cases h with
              | fetch h1 h2 =>
                  exact (plug_eq_value_false (termLowEquivC_symm h2) rfl
                    (directStep_not_value d2)).elim
          | _ => cases h
      | joinL E2' t2 =>
          cases d1 with
          | labelJoinOp =>
              cases h with
              | joinOp h1 h2 =>
                  exact (plug_eq_value_false (termLowEquivC_symm h1) rfl
                    (directStep_not_value d2)).elim
          | _ => cases h
      | joinR l E2' =>
          cases d1 with
          | labelJoinOp =>
              cases h with
              | joinOp h1 h2 =>
                  exact (plug_eq_value_false (termLowEquivC_symm h2) rfl
                    (directStep_not_value d2)).elim
          | _ => cases h
      | meetL E2' t2 =>
          cases d1 with
          | labelMeetOp =>
              cases h with
              | meetOp h1 h2 =>
                  exact (plug_eq_value_false (termLowEquivC_symm h1) rfl
                    (directStep_not_value d2)).elim
          | _ => cases h
      | meetR l E2' =>
          cases d1 with
          | labelMeetOp =>
              cases h with
              | meetOp h1 h2 =>
                  exact (plug_eq_value_false (termLowEquivC_symm h2) rfl
                    (directStep_not_value d2)).elim
          | _ => cases h
  | appL E1' s ih =>
      cases E2 with
      | hole =>
          cases d2 with
          | beta hv =>
              cases h with
              | app h1 h2 =>
                  exact (plug_eq_value_false h1 rfl
                    (directStep_not_value d1)).elim
          | _ => cases h
      | appL E2' s' =>
          have hOk1' : E1'.ok = true := hOk1
          have hOk2' : E2'.ok = true := hOk2
          cases h with
          | app h1 h2 =>
              obtain ⟨hr, hE⟩ := ih h1 hOk1' hOk2' d2
              exact ⟨hr, .appL hE h2⟩
      | appR v E2' =>
          have hv : isValue v = true := by
            have h2 := hOk2
            simp only [ECtx.ok, Bool.and_eq_true] at h2
            exact h2.1
          cases h with
          | app h1 h2 =>
              exact (plug_eq_value_false h1 hv
                (directStep_not_value d1)).elim
      | _ => cases h
  | appR v E1' ih =>
      cases E2 with
      | hole =>
          cases d2 with
          | beta hv =>
              cases h with
              | app h1 h2 =>
                  exact (plug_eq_value_false h2 hv
                    (directStep_not_value d1)).elim
          | _ => cases h
      | appR v' E2' =>
          have hOk1' : E1'.ok = true := by
            have h1 := hOk1
            simp only [ECtx.ok, Bool.and_eq_true] at h1
            exact h1.2
          have hOk2' : E2'.ok = true := by
            have h2 := hOk2
            simp only [ECtx.ok, Bool.and_eq_true] at h2
            exact h2.2
          cases h with
          | app h1 h2 =>
              obtain ⟨hr, hE⟩ := ih h2 hOk1' hOk2' d2
              exact ⟨hr, .appR h1 hE⟩
      | appL E2' s' =>
          have hv : isValue v = true := by
            have h1 := hOk1
            simp only [ECtx.ok, Bool.and_eq_true] at h1
            exact h1.1
          cases h with
          | app h1 h2 =>
              exact (plug_eq_value_false (termLowEquivC_symm h1) hv
                (directStep_not_value d2)).elim
      | _ => cases h
  | ifC E1' t2 t3 ih =>
      cases E2 with
      | hole =>
          cases d2 with
          | ifTrue =>
              cases h with
              | if_ h1 h2 h3 =>
                  exact (plug_eq_value_false h1 rfl
                    (directStep_not_value d1)).elim
          | ifFalse =>
              cases h with
              | if_ h1 h2 h3 =>
                  exact (plug_eq_value_false h1 rfl
                    (directStep_not_value d1)).elim
          | _ => cases h
      | ifC E2' t2' t3' =>
          have hOk1' : E1'.ok = true := hOk1
          have hOk2' : E2'.ok = true := hOk2
          cases h with
          | if_ h1 h2 h3 =>
              obtain ⟨hr, hE⟩ := ih h1 hOk1' hOk2' d2
              exact ⟨hr, .ifC hE h2 h3⟩
      | _ => cases h
  | bindL E1' t2 ih =>
      cases E2 with
      | hole =>
          cases d2 with
          | bind =>
              cases h with
              | bind h1 h2 =>
                  exact (plug_eq_value_false h1 rfl
                    (directStep_not_value d1)).elim
          | _ => cases h
      | bindL E2' t2' =>
          have hOk1' : E1'.ok = true := hOk1
          have hOk2' : E2'.ok = true := hOk2
          cases h with
          | bind h1 h2 =>
              obtain ⟨hr, hE⟩ := ih h1 hOk1' hOk2' d2
              exact ⟨hr, .bindL hE h2⟩
      | _ => cases h
  | labelL E1' t2 ih =>
      cases E2 with
      | hole =>
          cases d2 with
          | label =>
              cases h with
              | label h1 h2 =>
                  exact (plug_eq_value_false h1 rfl
                    (directStep_not_value d1)).elim
          | _ => cases h
      | labelL E2' t2' =>
          have hOk1' : E1'.ok = true := hOk1
          have hOk2' : E2'.ok = true := hOk2
          cases h with
          | label h1 h2 =>
              obtain ⟨hr, hE⟩ := ih h1 hOk1' hOk2' d2
              exact ⟨hr, .labelL hE h2⟩
      | labelR l E2' =>
          have hv : isValue l = true := by
            have h2 := hOk2
            simp only [ECtx.ok, Bool.and_eq_true] at h2
            exact h2.1
          cases h with
          | label h1 h2 =>
              exact (plug_eq_value_false h1 hv
                (directStep_not_value d1)).elim
      | _ => cases h
  | labelR l E1' ih =>
      cases E2 with
      | hole =>
          cases d2 with
          | label =>
              cases h with
              | label h1 h2 =>
                  exact (plug_eq_value_false h2 rfl
                    (directStep_not_value d1)).elim
          | _ => cases h
      | labelR l' E2' =>
          have hOk1' : E1'.ok = true := by
            have h1 := hOk1
            simp only [ECtx.ok, Bool.and_eq_true] at h1
            exact h1.2
          have hOk2' : E2'.ok = true := by
            have h2 := hOk2
            simp only [ECtx.ok, Bool.and_eq_true] at h2
            exact h2.2
          cases h with
          | label h1 h2 =>
              obtain ⟨hr, hE⟩ := ih h2 hOk1' hOk2' d2
              exact ⟨hr, .labelR h1 hE⟩
      | labelL E2' t2' =>
          have hv : isValue l = true := by
            have h1 := hOk1
            simp only [ECtx.ok, Bool.and_eq_true] at h1
            exact h1.1
          cases h with
          | label h1 h2 =>
              exact (plug_eq_value_false (termLowEquivC_symm h1) hv
                (directStep_not_value d2)).elim
      | _ => cases h
  | labelOfC E1' ih =>
      cases E2 with
      | hole =>
          cases d2 with
          | labelOf =>
              cases h with
              | labelOf h1 =>
                  exact (plug_eq_value_false h1 rfl
                    (directStep_not_value d1)).elim
          | _ => cases h
      | labelOfC E2' =>
          have hOk1' : E1'.ok = true := hOk1
          have hOk2' : E2'.ok = true := hOk2
          cases h with
          | labelOf h1 =>
              obtain ⟨hr, hE⟩ := ih h1 hOk1' hOk2' d2
              exact ⟨hr, .labelOfC hE⟩
      | _ => cases h
  | unlabelC E1' ih =>
      cases E2 with
      | hole =>
          cases d2 with
          | unlabel =>
              cases h with
              | unlabel h1 =>
                  exact (plug_eq_value_false h1 rfl
                    (directStep_not_value d1)).elim
          | _ => cases h
      | unlabelC E2' =>
          have hOk1' : E1'.ok = true := hOk1
          have hOk2' : E2'.ok = true := hOk2
          cases h with
          | unlabel h1 =>
              obtain ⟨hr, hE⟩ := ih h1 hOk1' hOk2' d2
              exact ⟨hr, .unlabelC hE⟩
      | _ => cases h
  | lowerClearanceC E1' ih =>
      cases E2 with
      | hole =>
          cases d2 with
          | lowerClearance =>
              cases h with
              | lowerClearance h1 =>
                  exact (plug_eq_value_false h1 rfl
                    (directStep_not_value d1)).elim
          | _ => cases h
      | lowerClearanceC E2' =>
          have hOk1' : E1'.ok = true := hOk1
          have hOk2' : E2'.ok = true := hOk2
          cases h with
          | lowerClearance h1 =>
              obtain ⟨hr, hE⟩ := ih h1 hOk1' hOk2' d2
              exact ⟨hr, .lowerClearanceC hE⟩
      | _ => cases h
  | toLabeledL E1' t2 ih =>
      cases E2 with
      | hole =>
          cases d2 with
          | toLabeled =>
              cases h with
              | toLabeled h1 h2 =>
                  exact (plug_eq_value_false h1 rfl
                    (directStep_not_value d1)).elim
          | _ => cases h
      | toLabeledL E2' t2' =>
          have hOk1' : E1'.ok = true := hOk1
          have hOk2' : E2'.ok = true := hOk2
          cases h with
          | toLabeled h1 h2 =>
              obtain ⟨hr, hE⟩ := ih h1 hOk1' hOk2' d2
              exact ⟨hr, .toLabeledL hE h2⟩
      | _ => cases h
  | compC l1 l3 l2 E1' ih =>
      cases E2 with
      | hole =>
          cases d2 with
          | reset =>
              cases h with
              | comp h1 =>
                  exact (plug_eq_value_false h1 rfl
                    (directStep_not_value d1)).elim
          | _ => cases h
      | compC l1' l3' l2' E2' =>
          have hOk1' : E1'.ok = true := hOk1
          have hOk2' : E2'.ok = true := hOk2
          cases h with
          | comp h1 =>
              obtain ⟨hr, hE⟩ := ih h1 hOk1' hOk2' d2
              exact ⟨hr, .compC hE⟩
      | _ => cases h
  | storeL E1' t2 ih =>
      cases E2 with
      | hole =>
          cases d2 with
          | store =>
              cases h with
              | store h1 h2 =>
                  exact (plug_eq_value_false h1 rfl
                    (directStep_not_value d1)).elim
          | _ => cases h
      | storeL E2' t2' =>
          have hOk1' : E1'.ok = true := hOk1
          have hOk2' : E2'.ok = true := hOk2
          cases h with
          | store h1 h2 =>
              obtain ⟨hr, hE⟩ := ih h1 hOk1' hOk2' d2
              exact ⟨hr, .storeL hE h2⟩
      | storeR k E2' =>
          have hv : isValue k = true := by
            have h2 := hOk2
            simp only [ECtx.ok, Bool.and_eq_true] at h2
            exact h2.1
          cases h with
          | store h1 h2 =>
              exact (plug_eq_value_false h1 hv
                (directStep_not_value d1)).elim
      | _ => cases h
  | storeR k E1' ih =>
      cases E2 with
      | hole =>
          cases d2 with
          | store =>
              cases h with
              | store h1 h2 =>
                  exact (plug_eq_value_false h2 rfl
                    (directStep_not_value d1)).elim
          | _ => cases h
      | storeR k' E2' =>
          have hOk1' : E1'.ok = true := by
            have h1 := hOk1
            simp only [ECtx.ok, Bool.and_eq_true] at h1
            exact h1.2
          have hOk2' : E2'.ok = true := by
            have h2 := hOk2
            simp only [ECtx.ok, Bool.and_eq_true] at h2
            exact h2.2
          cases h with
          | store h1 h2 =>
              obtain ⟨hr, hE⟩ := ih h2 hOk1' hOk2' d2
              exact ⟨hr, .storeR h1 hE⟩
      | storeL E2' t2' =>
          have hv : isValue k = true := by
            have h1 := hOk1
            simp only [ECtx.ok, Bool.and_eq_true] at h1
            exact h1.1
          cases h with
          | store h1 h2 =>
              exact (plug_eq_value_false (termLowEquivC_symm h1) hv
                (directStep_not_value d2)).elim
      | _ => cases h
  | fetchL E1' t2 ih =>
      cases E2 with
      | hole =>
          cases d2 with
          | fetchValid =>
              cases h with
              | fetch h1 h2 =>
                  exact (plug_eq_value_false h1 rfl
                    (directStep_not_value d1)).elim
          | fetchInvalidNothing =>
              cases h with
              | fetch h1 h2 =>
                  exact (plug_eq_value_false h1 rfl
                    (directStep_not_value d1)).elim
          | fetchInvalidLabel =>
              cases h with
              | fetch h1 h2 =>
                  exact (plug_eq_value_false h1 rfl
                    (directStep_not_value d1)).elim
          | _ => cases h
      | fetchL E2' t2' =>
          have hOk1' : E1'.ok = true := hOk1
          have hOk2' : E2'.ok = true := hOk2
          cases h with
          | fetch h1 h2 =>
              obtain ⟨hr, hE⟩ := ih h1 hOk1' hOk2' d2
              exact ⟨hr, .fetchL hE h2⟩
      | fetchR k E2' =>
          have hv : isValue k = true := by
            have h2 := hOk2
            simp only [ECtx.ok, Bool.and_eq_true] at h2
            exact h2.1
          cases h with
          | fetch h1 h2 =>
              exact (plug_eq_value_false h1 hv
                (directStep_not_value d1)).elim
      | _ => cases h
  | fetchR k E1' ih =>
      cases E2 with
      | hole =>
          cases d2 with
          | fetchValid =>
              cases h with
              | fetch h1 h2 =>
                  exact (plug_eq_value_false h2 rfl
                    (directStep_not_value d1)).elim
          | fetchInvalidNothing =>
              cases h with
              | fetch h1 h2 =>
                  exact (plug_eq_value_false h2 rfl
                    (directStep_not_value d1)).elim
          | fetchInvalidLabel =>
              cases h with
              | fetch h1 h2 =>
                  exact (plug_eq_value_false h2 rfl
                    (directStep_not_value d1)).elim
          | _ => cases h
      | fetchR k' E2' =>
          have hOk1' : E1'.ok = true := by
            have h1 := hOk1
            simp only [ECtx.ok, Bool.and_eq_true] at h1
            exact h1.2
          have hOk2' : E2'.ok = true := by
            have h2 := hOk2
            simp only [ECtx.ok, Bool.and_eq_true] at h2
            exact h2.2
          cases h with
          | fetch h1 h2 =>
              obtain ⟨hr, hE⟩ := ih h2 hOk1' hOk2' d2
              exact ⟨hr, .fetchR h1 hE⟩
      | fetchL E2' t2' =>
          have hv : isValue k = true := by
            have h1 := hOk1
            simp only [ECtx.ok, Bool.and_eq_true] at h1
            exact h1.1
          cases h with
          | fetch h1 h2 =>
              exact (plug_eq_value_false (termLowEquivC_symm h1) hv
                (directStep_not_value d2)).elim
      | _ => cases h
  | joinL E1' t2 ih =>
      cases E2 with
      | hole =>
          cases d2 with
          | labelJoinOp =>
              cases h with
              | joinOp h1 h2 =>
                  exact (plug_eq_value_false h1 rfl
                    (directStep_not_value d1)).elim
          | _ => cases h
      | joinL E2' t2' =>
          have hOk1' : E1'.ok = true := hOk1
          have hOk2' : E2'.ok = true := hOk2
          cases h with
          | joinOp h1 h2 =>
              obtain ⟨hr, hE⟩ := ih h1 hOk1' hOk2' d2
              exact ⟨hr, .joinL hE h2⟩
      | joinR l E2' =>
          have hv : isValue l = true := by
            have h2 := hOk2
            simp only [ECtx.ok, Bool.and_eq_true] at h2
            exact h2.1
          cases h with
          | joinOp h1 h2 =>
              exact (plug_eq_value_false h1 hv
                (directStep_not_value d1)).elim
      | _ => cases h
  | joinR l E1' ih =>
      cases E2 with
      | hole =>
          cases d2 with
          | labelJoinOp =>
              cases h with
              | joinOp h1 h2 =>
                  exact (plug_eq_value_false h2 rfl
                    (directStep_not_value d1)).elim
          | _ => cases h
      | joinR l' E2' =>
          have hOk1' : E1'.ok = true := by
            have h1 := hOk1
            simp only [ECtx.ok, Bool.and_eq_true] at h1
            exact h1.2
          have hOk2' : E2'.ok = true := by
            have h2 := hOk2
            simp only [ECtx.ok, Bool.and_eq_true] at h2
            exact h2.2
          cases h with
          | joinOp h1 h2 =>
              obtain ⟨hr, hE⟩ := ih h2 hOk1' hOk2' d2
              exact ⟨hr, .joinR h1 hE⟩
      | joinL E2' t2' =>
          have hv : isValue l = true := by
            have h1 := hOk1
            simp only [ECtx.ok, Bool.and_eq_true] at h1
            exact h1.1
          cases h with
          | joinOp h1 h2 =>
              exact (plug_eq_value_false (termLowEquivC_symm h1) hv
                (directStep_not_value d2)).elim
      | _ => cases h
  | meetL E1' t2 ih =>
      cases E2 with
      | hole =>
          cases d2 with
          | labelMeetOp =>
              cases h with
              | meetOp h1 h2 =>
                  exact (plug_eq_value_false h1 rfl
                    (directStep_not_value d1)).elim
          | _ => cases h
      | meetL E2' t2' =>
          have hOk1' : E1'.ok = true := hOk1
          have hOk2' : E2'.ok = true := hOk2
          cases h with
          | meetOp h1 h2 =>
              obtain ⟨hr, hE⟩ := ih h1 hOk1' hOk2' d2
              exact ⟨hr, .meetL hE h2⟩
      | meetR l E2' =>
          have hv : isValue l = true := by
            have h2 := hOk2
            simp only [ECtx.ok, Bool.and_eq_true] at h2
            exact h2.1
          cases h with
          | meetOp h1 h2 =>
              exact (plug_eq_value_false h1 hv
                (directStep_not_value d1)).elim
      | _ => cases h
  | meetR l E1' ih =>
      cases E2 with
      | hole =>
          cases d2 with
          | labelMeetOp =>
              cases h with
              | meetOp h1 h2 =>
                  exact (plug_eq_value_false h2 rfl
                    (directStep_not_value d1)).elim
          | _ => cases h
      | meetR l' E2' =>
          have hOk1' : E1'.ok = true := by
            have h1 := hOk1
            simp only [ECtx.ok, Bool.and_eq_true] at h1
            exact h1.2
          have hOk2' : E2'.ok = true := by
            have h2 := hOk2
            simp only [ECtx.ok, Bool.and_eq_true] at h2
            exact h2.2
          cases h with
          | meetOp h1 h2 =>
              obtain ⟨hr, hE⟩ := ih h2 hOk1' hOk2' d2
              exact ⟨hr, .meetR h1 hE⟩
      | meetL E2' t2' =>
          have hv : isValue l = true := by
            have h1 := hOk1
            simp only [ECtx.ok, Bool.and_eq_true] at h1
            exact h1.1
          cases h with
          | meetOp h1 h2 =>
              exact (plug_eq_value_false (termLowEquivC_symm h1) hv
                (directStep_not_value d2)).elim
      | _ => cases h

/-- Lock-step preservation for direct steps (Piece 5): if two direct redexes
    are low-equivalent and their events are low-equivalent, the resulting
    configurations are low-equivalent (low clause or both-high clause).
    The `unlabel` case is the only one that can land in the both-high clause:
    when the unlabelled value's label is high, the joined current label is
    high and the premise forces the clearance high as well. -/
theorem directStep_lowEquiv {ell : Label}
    {r1 r2 : Term} {lcur lclr : Label}
    {α1 α2 : Event} {c1' c2' : LIOCfg}
    (h : termLowEquivC ell r1 r2)
    (d1 : DirectStep ell ⟨lcur, lclr, r1⟩ α1 c1')
    (d2 : DirectStep ell ⟨lcur, lclr, r2⟩ α2 c2')
    (hα : evLowEquivC ell α1 α2) :
    cfgLowEquiv ell c1' c2' := by
  cases d1 with
  | beta _ =>
      cases d2 with
      | beta _ =>
          cases h with
          | app h1 h2 =>
              cases h1 with
              | lam hsub =>
                  exact .low (termLowEquivC_subst ell 0 hsub h2)
      | _ => cases h
  | fix =>
      cases d2 with
      | fix =>
          cases h with
          | fix hsub =>
              cases hsub with
              | lam hsub' =>
                  exact .low (termLowEquivC_subst ell 0 hsub' (.fix (.lam hsub')))
      | _ => cases h
  | ifTrue =>
      cases d2 with
      | ifTrue =>
          cases h with
          | if_ _ h2 _ => exact .low h2
      | ifFalse =>
          cases h with
          | if_ h1 _ _ =>
              cases h1 with
              | val hv => cases hv
      | _ => cases h
  | ifFalse =>
      cases d2 with
      | ifFalse =>
          cases h with
          | if_ _ _ h3 => exact .low h3
      | ifTrue =>
          cases h with
          | if_ h1 _ _ =>
              cases h1 with
              | val hv => cases hv
      | _ => cases h
  | retStep _ =>
      cases d2 with
      | retStep _ =>
          cases h with
          | ret hsub => exact .low (.done hsub)
      | _ => cases h
  | bind =>
      cases d2 with
      | bind =>
          cases h with
          | bind h1 h2 =>
              cases h1 with
              | done hv => exact .low (.app h2 hv)
      | _ => cases h
  | label _ _ =>
      cases d2 with
      | label _ _ =>
          cases h with
          | label h1' h2' =>
              cases h1'
              cases h2' with
              | val hv => exact .low (.ret (.val (valLowEquivC_labeled hv)))
      | _ => cases h
  | labelOf =>
      cases d2 with
      | labelOf =>
          cases h with
          | labelOf hsub =>
              cases hsub with
              | val hv =>
                  cases hv with
                  | labeled _ _ => exact .low (.ret .labLit)
      | _ => cases h
  | unlabel hu =>
      rename_i v l
      cases d2 with
      | unlabel _ =>
          cases h with
          | unlabel hsub =>
              cases hsub with
              | val hv =>
                  cases hv with
                  | labeled hLow _ =>
                      by_cases hl : confLe l.C ell.C
                      · exact .low (.ret (.val (hLow hl)))
                      · exact .high (not_confLe_join hl) (not_confLe_join hl)
                          (not_confLe_clr_of_unlabel hu hl)
                          (not_confLe_clr_of_unlabel hu hl)
      | _ => cases h
  | getLabel =>
      cases d2 with
      | getLabel => exact .low (.ret .labLit)
      | _ => cases h
  | getClearance =>
      cases d2 with
      | getClearance => exact .low (.ret .labLit)
      | _ => cases h
  | lowerClearance _ _ =>
      cases d2 with
      | lowerClearance _ _ =>
          cases h with
          | lowerClearance hsub =>
              cases hsub
              exact .low (.ret (.val .unit))
      | _ => cases h
  | labelJoinOp =>
      cases d2 with
      | labelJoinOp =>
          cases h with
          | joinOp h1' h2' =>
              cases h1'
              cases h2'
              exact .low .labLit
      | _ => cases h
  | labelMeetOp =>
      cases d2 with
      | labelMeetOp =>
          cases h with
          | meetOp h1' h2' =>
              cases h1'
              cases h2'
              exact .low .labLit
      | _ => cases h
  | toLabeled _ _ =>
      cases d2 with
      | toLabeled _ _ =>
          cases h with
          | toLabeled h1' h2' =>
              cases h1'
              exact .low (.comp h2')
      | _ => cases h
  | reset _ =>
      cases d2 with
      | reset _ =>
          cases h with
          | comp hsub =>
              cases hsub with
              | done hv => exact .low (.label .labLit hv)
      | _ => cases h
  | store _ _ =>
      cases d2 with
      | store _ _ => exact .low (.ret (.val .unit))
      | _ => cases h
  | fetchValid hA hle =>
      cases d2 with
      | fetchValid _ _ =>
          cases h with
          | fetch _ h2' =>
              cases h2' with
              | val hl =>
                  cases hl with
                  | labeled _ _ =>
                      cases hα with
                      | got hg => exact .low (.ret (.val hg))
      | fetchInvalidNothing _ =>
          cases hα
      | fetchInvalidLabel _ hle' =>
          cases h with
          | fetch _ h2' =>
              cases h2' with
              | val hl =>
                  cases hl with
                  | labeled _ _ =>
                      cases hα with
                      | got _ => exact absurd hle hle'
      | _ => cases h
  | fetchInvalidNothing hA =>
      cases d2 with
      | fetchInvalidNothing _ =>
          cases h with
          | fetch _ h2' =>
              cases h2' with
              | val hl =>
                  cases hl with
                  | labeled hLow hType => exact .low (.ret (.val (.labeled hLow hType)))
      | fetchValid _ _ => cases hα
      | fetchInvalidLabel _ _ => cases hα
      | _ => cases h
  | fetchInvalidLabel hA hle =>
      cases d2 with
      | fetchInvalidLabel _ _ =>
          cases h with
          | fetch _ h2' =>
              cases h2' with
              | val hl =>
                  cases hl with
                  | labeled hLow hType => exact .low (.ret (.val (.labeled hLow hType)))
      | fetchValid _ hle' =>
          cases h with
          | fetch _ h2' =>
              cases h2' with
              | val hl =>
                  cases hl with
                  | labeled _ _ =>
                      cases hα with
                      | got _ => exact absurd hle' hle
      | fetchInvalidNothing _ => cases hα
      | _ => cases h

/-- Lemma B.6, deterministic core (low clause): two configurations with
    equal labels and low-equivalent terms, stepping with low-equivalent
    events, step to low-equivalent configurations (low clause or both-high
    clause — the latter only via `unlabel` on a high label). This is the
    part of App. B.2 that the paper uses in Step 2 of Thm 5.3. The
    both-high clause is NOT included as a hypothesis: it does not
    lock-step-preserve for arbitrary terms (see `reset_breaks_bothHigh`
    below); it holds for reachable terms, where every `.comp` subterm was
    produced by `toLabeled` from a both-high configuration. -/
theorem lowEquiv_step {ell : Label} {lcur lclr : Label} {t t' : Term}
    {c1' c2' : LIOCfg} {α1 α2 : Event}
    (hT : termLowEquivC ell t t')
    (s1 : LIOStep ell ⟨lcur, lclr, t⟩ α1 c1')
    (s2 : LIOStep ell ⟨lcur, lclr, t'⟩ α2 c2')
    (hα : evLowEquivC ell α1 α2) :
    cfgLowEquiv ell c1' c2' := by
  obtain ⟨E1, r1, r1', hEq1, hEq1', hOk1, d1⟩ := step_decomp s1
  obtain ⟨E2, r2, r2', hEq2, hEq2', hOk2, d2⟩ := step_decomp s2
  change t = plug E1 r1 at hEq1
  change t' = plug E2 r2 at hEq2
  rw [hEq1, hEq2] at hT
  obtain ⟨hr, hE⟩ := plug_inv hT hOk1 hOk2 d1 d2
  obtain ⟨lcur1', lclr1', t1'⟩ := c1'
  obtain ⟨lcur2', lclr2', t2'⟩ := c2'
  change t1' = plug E1 r1' at hEq1'
  change t2' = plug E2 r2' at hEq2'
  have hRes := directStep_lowEquiv hr d1 d2 hα
  rw [hEq1', hEq2']
  cases hRes with
  | low hLow => exact .low (plug_congr r1' r2' hE hLow)
  | high h1 h2 h3 h4 => exact .high h1 h2 h3 h4

/-- Inversion for `cfgLowEquiv` (generic indices, so `cases` unifies):
    either the labels are equal with low-equivalent terms, or all four
    labels are high. Used to refute `cfgLowEquiv` on concrete configs,
    where `cases` on the concrete instance fails on the label equation. -/
theorem cfgLowEquiv_cases {ell : Label} {c1 c2 : LIOCfg} (h : cfgLowEquiv ell c1 c2) :
    (c1.lcur = c2.lcur ∧ c1.lclr = c2.lclr ∧ termLowEquivC ell c1.term c2.term) ∨
    (¬ confLe c1.lcur.C ell.C ∧ ¬ confLe c2.lcur.C ell.C ∧
     ¬ confLe c1.lclr.C ell.C ∧ ¬ confLe c2.lclr.C ell.C) := by
  cases h with
  | low hT => exact Or.inl ⟨rfl, rfl, hT⟩
  | high h1 h2 h3 h4 => exact Or.inr ⟨h1, h2, h3, h4⟩

/-- Both-high does NOT lock-step-preserve for arbitrary terms (Piece 6,
    audit finding): `reset` restores the SAVED labels `l1, l3`, which the
    reset premise does not constrain — only the restored label `l2` is
    constrained (`labelLe lcur l2`). So a both-high configuration whose
    `.comp` term carries LOW saved labels steps to a LOW configuration,
    while a both-high `.getLabel` configuration stays high. The two
    results are in neither clause of `=Cℓ`. For reachable terms this
    cannot happen: every `.comp` subterm is produced by `toLabeled`,
    which saves the (high) current labels. -/
theorem reset_breaks_bothHigh :
    ∃ (ell : Label) (c1 c2 c1' c2' : LIOCfg) (α1 α2 : Event),
      cfgLowEquiv ell c1 c2 ∧ LIOStep ell c1 α1 c1' ∧ LIOStep ell c2 α2 c2' ∧
      evLowEquivC ell α1 α2 ∧ ¬ cfgLowEquiv ell c1' c2' := by
  have hHigh : ¬ confLe (⟨[["q"]], [], []⟩ : Label).C (⟨[["p"]], [], []⟩ : Label).C := by
    intro h
    have hDec := (labelLeDec_iff ⟨[["q"]], [], []⟩ ⟨[["p"]], [], []⟩).mpr
      ⟨h, imp_refl _, imp_refl _⟩
    exact Bool.false_ne_true hDec
  have hLow : confLe (⟨[["p"]], [], []⟩ : Label).C (⟨[["p"]], [], []⟩ : Label).C :=
    (labelLeDec_iff ⟨[["p"]], [], []⟩ ⟨[["p"]], [], []⟩).mp rfl |>.1
  refine ⟨⟨[["p"]], [], []⟩,
    ⟨⟨[["q"]], [], []⟩, ⟨[["q"]], [], []⟩,
      .comp ⟨[["p"]], [], []⟩ ⟨[["p"]], [], []⟩ ⟨[["q"]], [], []⟩ (.done (.val .unit))⟩,
    ⟨⟨[["q"]], [], []⟩, ⟨[["q"]], [], []⟩, .getLabel⟩,
    ⟨⟨[["p"]], [], []⟩, ⟨[["p"]], [], []⟩,
      .label (.labLit ⟨[["q"]], [], []⟩) (.val .unit)⟩,
    ⟨⟨[["q"]], [], []⟩, ⟨[["q"]], [], []⟩, .ret (.labLit ⟨[["q"]], [], []⟩)⟩,
    .skip, .skip, ?_, ?_, ?_, .skip, ?_⟩
  · exact .high hHigh hHigh hHigh hHigh
  · exact .reset (labelLe_refl _)
  · exact .getLabel
  · intro hEq
    rcases cfgLowEquiv_cases hEq with ⟨h1, -, -⟩ | ⟨h1, -, -, -⟩
    · exact absurd h1 (by decide)
    · exact h1 hLow

/-- Joining with a high *current* label stays high (confidentiality of a
    join is the conjunction, and `imp` eliminates the left conjunct). -/
theorem not_confLe_join_cur {ell : Label} {lcur l : Label}
    (h : ¬ confLe lcur.C ell.C) : ¬ confLe (labelJoin lcur l).C ell.C := by
  intro hJoin
  exact h (imp_trans hJoin (imp_and_left lcur.C l.C))

/-- Both-high preservation for direct steps that are not `reset`: if the
    starting labels are high, so are the result labels. `unlabel` raises
    the current label by joining (still high); `lowerClearance` lowers
    the clearance only to a label above the (high) current label;
    every other non-`reset` rule leaves the labels unchanged. The
    `reset` case is excluded by hypothesis — it is exactly the
    counterexample in `reset_breaks_bothHigh`. -/
theorem directStep_bothHigh {ell : Label} {lcur lclr : Label} {r : Term}
    {α : Event} {c' : LIOCfg}
    (h1 : ¬ confLe lcur.C ell.C) (h3 : ¬ confLe lclr.C ell.C)
    (d : DirectStep ell ⟨lcur, lclr, r⟩ α c')
    (hnr : ∀ (l1 l3 l2 : Label) (v : Term), r ≠ .comp l1 l3 l2 (.done v)) :
    ¬ confLe c'.lcur.C ell.C ∧ ¬ confLe c'.lclr.C ell.C := by
  cases d with
  | beta _ => exact ⟨h1, h3⟩
  | fix => exact ⟨h1, h3⟩
  | ifTrue => exact ⟨h1, h3⟩
  | ifFalse => exact ⟨h1, h3⟩
  | retStep _ => exact ⟨h1, h3⟩
  | bind => exact ⟨h1, h3⟩
  | label _ _ => exact ⟨h1, h3⟩
  | labelOf => exact ⟨h1, h3⟩
  | unlabel _ => exact ⟨not_confLe_join_cur h1, h3⟩
  | getLabel => exact ⟨h1, h3⟩
  | getClearance => exact ⟨h1, h3⟩
  | lowerClearance hle _ => exact ⟨h1, not_confLe_clr_of_cur hle h1⟩
  | labelJoinOp => exact ⟨h1, h3⟩
  | labelMeetOp => exact ⟨h1, h3⟩
  | toLabeled _ _ => exact ⟨h1, h3⟩
  | reset _ => exact (hnr _ _ _ _ rfl).elim
  | store _ _ => exact ⟨h1, h3⟩
  | fetchValid _ _ => exact ⟨h1, h3⟩
  | fetchInvalidNothing _ => exact ⟨h1, h3⟩
  | fetchInvalidLabel _ _ => exact ⟨h1, h3⟩

/-- Lemma B.6, both-high clause (corrected): low-equivalent configurations
    stepping with low-equivalent events step to low-equivalent
    configurations, provided neither step is a `reset` — i.e. neither
    term is a reset redex under any context. The low clause is handled
    by `lowEquiv_step`; the both-high clause by `directStep_bothHigh`
    applied to the canonical decompositions. -/
theorem lowEquiv_step_bothHigh {ell : Label} {c1 c2 c1' c2' : LIOCfg}
    {α1 α2 : Event}
    (h : cfgLowEquiv ell c1 c2)
    (s1 : LIOStep ell c1 α1 c1') (s2 : LIOStep ell c2 α2 c2')
    (hα : evLowEquivC ell α1 α2)
    (hnr1 : ∀ (E : ECtx) (l1 l3 l2 : Label) (v : Term),
      c1.term ≠ plug E (.comp l1 l3 l2 (.done v)))
    (hnr2 : ∀ (E : ECtx) (l1 l3 l2 : Label) (v : Term),
      c2.term ≠ plug E (.comp l1 l3 l2 (.done v))) :
    cfgLowEquiv ell c1' c2' := by
  cases h with
  | low hT => exact lowEquiv_step hT s1 s2 hα
  | high h1 h2 h3 h4 =>
      obtain ⟨E1, r1, r1', hEq1, _hEq1', _hOk1, d1⟩ := step_decomp s1
      obtain ⟨E2, r2, r2', hEq2, _hEq2', _hOk2, d2⟩ := step_decomp s2
      have hnr1' : ∀ (l1 l3 l2 : Label) (v : Term), r1 ≠ .comp l1 l3 l2 (.done v) := by
        intro l1 l3 l2 v heq
        exact hnr1 E1 l1 l3 l2 v (hEq1.trans (congrArg (plug E1) heq))
      have hnr2' : ∀ (l1 l3 l2 : Label) (v : Term), r2 ≠ .comp l1 l3 l2 (.done v) := by
        intro l1 l3 l2 v heq
        exact hnr2 E2 l1 l3 l2 v (hEq2.trans (congrArg (plug E2) heq))
      obtain ⟨hb1, hb3⟩ := directStep_bothHigh h1 h3 d1 hnr1'
      obtain ⟨hb2, hb4⟩ := directStep_bothHigh h2 h4 d2 hnr2'
      exact .high hb1 hb2 hb3 hb4


/-! #### §14 — Real-layer invariant preservation

    The floor invariant at the real layer. `RealInv P0 rc` is the
    real analogue of `IdealInv P0` (§12.4): the LIO configuration
    satisfies the floor invariant, and every `putBits` in every
    interaction history carries a label whose integrity is already
    implied by `max(P0)` — the real version of "the store only ever
    holds labels the program was entitled to write" (cf.
    `lio_store_label` and the store part of `IdealInv`). The
    outer label on a `putBits` is what the fetch rule ignores
    (`realStepFn` discards it, `_l`), but it is still the right
    thing to track: it is the label the program *claimed* when it
    stored the value, and the store rule only lets the program claim
    labels above its current label, which the floor invariant bounds.

    One real step preserves it unconditionally (`realInv_realStepFn`,
    via `realStepFn_sound` + `lio_inv_reachable` for the LIO part and
    a case analysis for the histories — the store case is the only
    one that extends a history, and the new label is good by the
    store rule's `labelLe` premise). `runUntilLow` preserves it by
    induction on fuel. A low step (`lowStepFn`) and `j` low steps
    (`stepPGo`, `stepP`) preserve it under a validity hypothesis on
    the strategy `S` (`StrategyValid`): `S` is an arbitrary function
    on distributions, so without the hypothesis it could append a
    `putBits` with an arbitrary (bad) label — the paper's adversary
    interactions are likewise validity-constrained (`advValid`, §3.2),
    so the constraint belongs on the strategy, and it is stated
    here rather than smuggled into the invariant. What is NOT
    claimed: any invariant about *deserialized* values — for a
    general `Cryptosystem`, `deserialize` can return arbitrary
    values (that is exactly EUF-CMA security, a hypothesis of the
    reduction, not a theorem about `realStepFn`). -/

/-- The real-layer invariant for keystore `P0`: the floor invariant
    on the LIO configuration, and every `putBits` label in every
    interaction history has integrity implied by `max(P0)`. -/
def RealInv {Msg PubKey PrivKey : Type} (P0 : Keystore PubKey PrivKey)
    (rc : RealCfg Msg PubKey PrivKey) : Prop :=
  LIOInv P0 rc.cfg ∧
  ∀ R ∈ rc.inters.map Prod.fst, ∀ c l k,
    RealInt.putBits c l k ∈ R → imp (maxFormula P0) l.I

/-- Membership in a mapped distribution: `b` is in the support of
    `distMap f d` iff it is `f a` for some `a` in the support of `d`. -/
theorem mem_distMap {α β : Type} {f : α → β} {d : Dist α} {b : β} :
    b ∈ (distMap f d).map Prod.fst ↔ ∃ a ∈ d.map Prod.fst, b = f a := by
  constructor
  · intro hb
    rw [distMap, List.map_map] at hb
    rw [List.mem_map] at hb
    obtain ⟨⟨a, w⟩, ha, hba⟩ := hb
    exact ⟨a, List.mem_map.mpr ⟨(a, w), ha, rfl⟩, hba.symm⟩
  · rintro ⟨a, ha, rfl⟩
    rw [distMap, List.map_map, List.mem_map]
    rw [List.mem_map] at ha
    obtain ⟨⟨a', w⟩, ha', hba⟩ := ha
    exact ⟨(a', w), ha', congrArg f hba⟩

/-- One real step preserves the real-layer invariant. -/
theorem realInv_realStepFn {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (ell : Label)
    (P0 : Keystore PubKey PrivKey)
    (rc rc' : RealCfg Msg PubKey PrivKey) :
    RealInv P0 rc → rc' ∈ (realStepFn cs codec ell rc).map Prod.fst →
    RealInv P0 rc' := by
  intro hInv hmem
  refine ⟨lio_inv_reachable (realStepFn_sound cs codec ell rc rc' hmem) hInv.1, ?_⟩
  cases hFind : findRedex rc.cfg.term with
  | none =>
      have hEq : realStepFn cs codec ell rc = Dist.pure rc := by
        simp only [realStepFn, hFind]
      rw [hEq, mem_dist_pure] at hmem
      subst hmem
      exact hInv.2
  | some ER =>
      obtain ⟨E, r⟩ := ER
      by_cases hStore : ∃ k v l1,
        r = .store (.val k) (.val (.labeled v l1))
      · obtain ⟨k, v, l1, rfl⟩ := hStore
        by_cases hc : (labelLeDec rc.cfg.lcur ell &&
            labelLeDec rc.cfg.lcur l1) = true
        · have hImp : imp (maxFormula P0) l1.I := by
            obtain ⟨_, h2⟩ := (Bool.and_eq_true_iff _ _).mp hc
            have hle : labelLe rc.cfg.lcur l1 := (labelLeDec_iff _ _).mp h2
            exact imp_trans hInv.1.1 hle.2.1
          have hEq : realStepFn cs codec ell rc =
              Dist.bind (serialize cs codec rc.keystore l1 v k (rc.versions k + 1))
                fun c =>
                  Dist.pure
                    { cfg := ⟨rc.cfg.lcur, rc.cfg.lclr,
                        plug E (.ret (.val .unit))⟩,
                      inters := distMap (fun R => R ++ [.putBits c l1 k]) rc.inters,
                      versions := fun k' =>
                        if k' = k then rc.versions k + 1 else rc.versions k',
                      keystore := rc.keystore } := by
            simp only [realStepFn, hFind, hc, if_true, if_false]
          rw [hEq, mem_bind_map_fst] at hmem
          obtain ⟨c, _hc, hmem⟩ := hmem
          rw [mem_dist_pure] at hmem
          subst hmem
          show ∀ R' ∈ (distMap (fun R => R ++ [.putBits c l1 k])
              rc.inters).map Prod.fst,
            ∀ c' l' k', RealInt.putBits c' l' k' ∈ R' →
              imp (maxFormula P0) l'.I
          intro R' hR' c' l' k' hmem'
          rw [mem_distMap] at hR'
          obtain ⟨R, hR, rfl⟩ := hR'
          rw [List.mem_append] at hmem'
          cases hmem' with
          | inl h => exact hInv.2 R hR c' l' k' h
          | inr h =>
              rw [List.mem_singleton] at h
              injection h with _hc' hl' _hk'
              subst hl'
              exact hImp
        · have hEq : realStepFn cs codec ell rc = Dist.pure rc := by
            simp only [realStepFn, hFind, hc, if_true, if_false]
          rw [hEq, mem_dist_pure] at hmem
          subst hmem
          exact hInv.2
      · by_cases hFetch : ∃ k vd ld,
          r = .fetch (.val k) (.val (.labeled vd ld))
        · obtain ⟨k, vd, ld, rfl⟩ := hFetch
          by_cases hA : impDec ell.A ld.A = true
          · have hEq : realStepFn cs codec ell rc =
                Dist.bind rc.inters fun R =>
                  match realStoreOf R k with
                  | none =>
                      Dist.pure { rc with cfg :=
                        ⟨rc.cfg.lcur, rc.cfg.lclr,
                          plug E (.ret (.val (.labeled vd ld)))⟩ }
                  | some (c, _l) =>
                      match deserialize cs codec rc.keystore ld c k (rc.versions k) with
                      | none =>
                          Dist.pure { rc with cfg :=
                            ⟨rc.cfg.lcur, rc.cfg.lclr,
                              plug E (.ret (.val (.labeled vd ld)))⟩ }
                      | some (v, l') =>
                          if labelLeDec l' ld then
                            Dist.pure { rc with cfg :=
                              ⟨rc.cfg.lcur, rc.cfg.lclr,
                                plug E (.ret (.val (.labeled v l')))⟩ }
                          else
                            Dist.pure { rc with cfg :=
                              ⟨rc.cfg.lcur, rc.cfg.lclr,
                                plug E (.ret (.val (.labeled vd ld)))⟩ } := by
              simp only [realStepFn, hFind, hA, if_true, if_false]
            rw [hEq, mem_bind_map_fst] at hmem
            obtain ⟨R, _hR, hmem⟩ := hmem
            cases hσ : realStoreOf R k with
            | none =>
                simp only [hσ] at hmem
                rw [mem_dist_pure] at hmem
                subst hmem
                exact hInv.2
            | some sc =>
                obtain ⟨c, _l⟩ := sc
                simp only [hσ] at hmem
                cases hDes : deserialize cs codec rc.keystore ld c k (rc.versions k) with
                | none =>
                    simp only [hDes] at hmem
                    rw [mem_dist_pure] at hmem
                    subst hmem
                    exact hInv.2
                | some vl =>
                    obtain ⟨v, l'⟩ := vl
                    simp only [hDes] at hmem
                    by_cases hl : labelLeDec l' ld = true
                    · simp only [hl, if_true] at hmem
                      rw [mem_dist_pure] at hmem
                      subst hmem
                      exact hInv.2
                    · have hl' : labelLeDec l' ld = false := by
                        cases h : labelLeDec l' ld with
                        | true => exact absurd h hl
                        | false => rfl
                      simp only [hl', if_false] at hmem
                      rw [mem_dist_pure] at hmem
                      subst hmem
                      exact hInv.2
          · have hEq : realStepFn cs codec ell rc = Dist.pure rc := by
              simp only [realStepFn, hFind, hA, if_true, if_false]
            rw [hEq, mem_dist_pure] at hmem
            subst hmem
            exact hInv.2
        · -- Pure case: `r` is neither a store nor a fetch redex.
          have hEq : realStepFn cs codec ell rc =
              match pureStep ell rc.cfg r with
              | some (c', .skip) =>
                  Dist.pure { rc with cfg := ⟨c'.lcur, c'.lclr, plug E c'.term⟩ }
              | _ => Dist.pure rc := by
            unfold realStepFn
            rw [hFind]
            cases r with
            | store t1 t2 =>
                cases t1 with
                | val k =>
                    cases t2 with
                    | val v =>
                        cases v with
                        | labeled v l1 => exact (hStore ⟨k, v, l1, rfl⟩).elim
                        | _ => rfl
                    | _ => rfl
                | _ => rfl
            | fetch t1 t2 =>
                cases t1 with
                | val k =>
                    cases t2 with
                    | val v =>
                        cases v with
                        | labeled vd ld => exact (hFetch ⟨k, vd, ld, rfl⟩).elim
                        | _ => rfl
                    | _ => rfl
                | _ => rfl
            | _ => rfl
          rw [hEq] at hmem
          obtain ⟨po, hP⟩ : ∃ po, pureStep ell rc.cfg r = po := ⟨_, rfl⟩
          cases po with
          | none =>
              rw [hP] at hmem
              change rc' ∈ (Dist.pure rc).map Prod.fst at hmem
              rw [mem_dist_pure] at hmem
              subst hmem
              exact hInv.2
          | some pe =>
              obtain ⟨c', α⟩ := pe
              cases α with
              | skip =>
                  rw [hP] at hmem
                  change rc' ∈
                    (Dist.pure { rc with cfg := ⟨c'.lcur, c'.lclr, plug E c'.term⟩ }).map
                      Prod.fst at hmem
                  rw [mem_dist_pure] at hmem
                  subst hmem
                  exact hInv.2
              | _ =>
                  rw [hP] at hmem
                  change rc' ∈ (Dist.pure rc).map Prod.fst at hmem
                  rw [mem_dist_pure] at hmem
                  subst hmem
                  exact hInv.2

/-- Running real steps until low again preserves the real-layer
    invariant (induction on fuel; the low test either stops
    immediately or takes one real step and recurses). -/
theorem realInv_runUntilLow {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (ell : Label)
    (P0 : Keystore PubKey PrivKey) :
    ∀ (fuel : Nat) (rc rc' : RealCfg Msg PubKey PrivKey),
    RealInv P0 rc → rc' ∈ (runUntilLow cs codec ell fuel rc).map Prod.fst →
    RealInv P0 rc' := by
  intro fuel
  induction fuel with
  | zero =>
      intro rc rc' hInv hmem
      have hEq : runUntilLow cs codec ell 0 rc = Dist.pure rc := rfl
      rw [hEq, mem_dist_pure] at hmem
      subst hmem
      exact hInv
  | succ fuel ih =>
      intro rc rc' hInv hmem
      by_cases hl : labelLeDec rc.cfg.lcur ell = true
      · have hEq : runUntilLow cs codec ell (fuel + 1) rc = Dist.pure rc := by
          simp only [runUntilLow, hl, if_true]
        rw [hEq, mem_dist_pure] at hmem
        subst hmem
        exact hInv
      · have hEq : runUntilLow cs codec ell (fuel + 1) rc =
            Dist.bind (realStepFn cs codec ell rc)
              (runUntilLow cs codec ell fuel) := by
          simp only [runUntilLow, hl, if_true, if_false]
        rw [hEq, mem_bind_map_fst] at hmem
        obtain ⟨rc'', hmem'', hmem'⟩ := hmem
        exact ih rc'' rc' (realInv_realStepFn cs codec ell P0 rc rc'' hInv hmem'') hmem'

/-- A strategy is *valid* (for the real-layer invariant) if it
    preserves the history property: every history it produces, from
    inputs whose histories all satisfy the property, satisfies the
    property too. The paper's adversary interactions are likewise
    validity-constrained (`advValid`, §3.2); here the constraint is
    stated directly on the strategy, since `S` is an arbitrary
    function on distributions. Without it, `lowStepFn` would not
    preserve `RealInv` — `S` could append a `putBits` with an
    arbitrary label. -/
def StrategyValid {Msg PubKey PrivKey : Type} (P0 : Keystore PubKey PrivKey)
    (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg))) : Prop :=
  ∀ d : Dist (List (RealInt Msg)),
    (∀ R ∈ d.map Prod.fst, ∀ c l k,
      RealInt.putBits c l k ∈ R → imp (maxFormula P0) l.I) →
    ∀ R' ∈ (S d).map Prod.fst, ∀ c l k,
      RealInt.putBits c l k ∈ R' → imp (maxFormula P0) l.I

/-- One low step preserves the real-layer invariant, for a valid
    strategy: the strategy's output keeps the history property, the
    real step preserves it, and the run-until-low preserves it. -/
theorem realInv_lowStepFn {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (ell : Label)
    (P0 : Keystore PubKey PrivKey)
    (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg)))
    (hS : StrategyValid P0 S) (fuel : Nat)
    (rc rc' : RealCfg Msg PubKey PrivKey) :
    RealInv P0 rc → rc' ∈ (lowStepFn cs codec ell S fuel rc).map Prod.fst →
    RealInv P0 rc' := by
  intro hInv hmem
  have hInvS : RealInv P0 { rc with inters := S rc.inters } :=
    ⟨hInv.1, hS rc.inters hInv.2⟩
  have hEq : lowStepFn cs codec ell S fuel rc =
      Dist.bind (realStepFn cs codec ell { rc with inters := S rc.inters })
        (runUntilLow cs codec ell fuel) := rfl
  rw [hEq, mem_bind_map_fst] at hmem
  obtain ⟨rc'', hmem'', hmem'⟩ := hmem
  exact realInv_runUntilLow cs codec ell P0 fuel rc'' rc'
    (realInv_realStepFn cs codec ell P0 _ rc'' hInvS hmem'') hmem'

/-- `j` low steps preserve the real-layer invariant, for a valid
    strategy (induction on `j`). -/
theorem realInv_stepPGo {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (ell : Label)
    (P0 : Keystore PubKey PrivKey)
    (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg)))
    (hS : StrategyValid P0 S) (fuel : Nat) :
    ∀ (j : Nat) (d : Dist (RealCfg Msg PubKey PrivKey)),
    (∀ rc ∈ d.map Prod.fst, RealInv P0 rc) →
    ∀ rc' ∈ (stepPGo cs codec ell S fuel j d).map Prod.fst,
    RealInv P0 rc' := by
  intro j
  induction j with
  | zero =>
      intro d hInv rc' hmem
      exact hInv rc' hmem
  | succ j ih =>
      intro d hInv rc' hmem
      have hEq : stepPGo cs codec ell S fuel (j + 1) d =
          stepPGo cs codec ell S fuel j
            (Dist.bind d (lowStepFn cs codec ell S fuel)) := rfl
      rw [hEq] at hmem
      refine ih _ ?_ _ hmem
      intro rc'' hmem''
      rw [mem_bind_map_fst] at hmem''
      obtain ⟨rc, hrc, hmem2⟩ := hmem''
      exact realInv_lowStepFn cs codec ell P0 S hS fuel rc rc'' (hInv rc hrc) hmem2

/-- `step^ℓ_P` preserves the real-layer invariant: every interaction
    history in every interaction distribution the game can observe,
    after `j` low steps from an invariant-satisfying start, only
    carries `putBits` labels whose integrity is implied by `max(P0)`
    — for a valid strategy. The start configuration is `stepP`'s
    `init` (`⟨lcur0, Clr(P) | t⟩`, empty history, versions at 0), and
    the invariant there is a hypothesis: in the CTA game
    `lcur0 = Start(P)`, and `LIOInv` at the start is what the
    corrected Lemma B.9 / `start_le_clearance` side condition is
    about (see `Clio.lean`). -/
theorem realInv_stepP {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (ell : Label)
    (P0 : Keystore PubKey PrivKey)
    (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg)))
    (hS : StrategyValid P0 S)
    (lcur0 : Label) (t : Term) (j : Nat)
    (hInv : @RealInv Msg PubKey PrivKey P0
      { cfg := ⟨lcur0, clearanceLabel P0, t⟩,
        inters := Dist.pure [],
        versions := fun _ => 0,
        keystore := P0 }) :
    ∀ d ∈ (stepP cs codec P0 ell lcur0 t S j).map Prod.fst,
    ∀ R ∈ d.map Prod.fst, ∀ c l k,
      RealInt.putBits c l k ∈ R → imp (maxFormula P0) l.I := by
  intro d hd R hR c l k hmem
  have hEq : stepP cs codec P0 ell lcur0 t S j =
      distMap (fun rc => rc.inters)
        (stepPGo cs codec ell S 1024 j (Dist.pure
          { cfg := ⟨lcur0, clearanceLabel P0, t⟩,
            inters := Dist.pure [],
            versions := fun _ => 0,
            keystore := P0 })) := rfl
  rw [hEq, mem_distMap] at hd
  obtain ⟨rc', hrc', rfl⟩ := hd
  have hInv' := realInv_stepPGo cs codec ell P0 S hS 1024 j (Dist.pure
      { cfg := ⟨lcur0, clearanceLabel P0, t⟩,
        inters := Dist.pure [],
        versions := fun _ => 0,
        keystore := P0 })
    (fun rc hrc => by rw [mem_dist_pure] at hrc; subst hrc; exact hInv)
    rc' hrc'
  exact hInv'.2 R hR c l k hmem

/-! #### §15 — The restated main theorem for `lioModel` (concrete bounds)

    The target, stated precisely. The audit (Part 11) showed the
    "secure implies secure" statement `ctaSecurityTheorem` is false
    for arbitrary models, and the ppt discussion (README, "Proof
    status") showed the all-adversaries quantification makes even a
    repaired implication vacuous for real schemes. The way out, as
    the README already said, is concrete bounds: for every CTA
    adversary `A` against the *concrete* model `lioModel`,

        Adv_CTA(A) ≤ Σ_{i < q} Adv_CPA(B_i(A)) + Adv_EUF(C(A)),

    with the wrapper adversaries exhibited explicitly. This section
    states that bound (`ctaBound_lio`, defined in §16.6 — it needs
    the exhibited EUF wrapper) and everything it needs. What is DONE
    here, and what is NOT:

    * §15.1 — the EUF advantage function (`eufAdvantage`).
    * §15.2 — the CTA trace distribution (`ctaTraceDist`) and the
      hybrid count `q` (`hybridCount`): the maximum number of
      (put, layer) hybrid positions over the support of either trace
      distribution, with the bound `hybridPositions_le_hybridCount`
      proved.
    * §15.3 — the CPA wrapper `B(A, P0, p̃, j, n, i)` IS defined
      (`cpaWrapper`), as a real function: a trace-splice hybrid
      reduction. It runs `A` against a simulated keystore, runs the
      program twice (once per input), decrypts the `i`-th secret
      encryption's two candidate plaintexts from the two traces, and
      returns them with a continuation that splices the challenge
      ciphertext into the hybrid trace and runs `A`'s guess.
    * §15.4 — the EUF wrapper `C(A)` was NOT definable in the
      framework as of §15. The precise obstruction is recorded there
      (three independent gaps), together with the exact type the
      wrapper would have to have (`EUFWrapperFamily`). UPDATE
      (2026-11-30, §16): all three gaps are now closed and `C` is
      exhibited (`eufWrapper`, §16.5); the bound in §15.5 was updated
      in §16.6 to use it (the `∃ C` is gone — see §16.6 for the exact
      change). §15.4's text is kept as the record of the obstruction.
    * §15.5 — the bound itself (`ctaBound_lio`, defined in §16.6)
      is STATED, NOT PROVED. Steps 1 and 3 of the paper's proof (the
      ≍ relation and its hybrid argument; step-metafunction
      indistinguishability) are still open, as is the ppt model.

    How the bound maps to the paper's three steps (Thm 5.3, §5.1):
    Step 1 (the ≍ relation, hybrid argument) is the sum over
    `i < q`: each hybrid step replaces one secret encryption, and
    `B_i` is the reduction for that step. Step 2 (low-equivalence
    preservation) is what the bound *relies on* but does not prove:
    the two runs must store the same sequence of keys and labels so
    that the hybrid positions line up (`cpaWrapper` falls back to a
    trivial adversary where they do not), and the stored values must
    have the same type, hence the same serialized length, so that
    the wrapper's two messages satisfy the CPA game's equal-length
    condition — that last point needs a length assumption on the
    codec, which the framework does not currently state (see §15.3).
    Step 3 (step-metafunction indistinguishability, "trace
    probabilities equal with all but negligible probability") is the
    EUF term: the only way the two runs' trace probabilities can
    differ, given low equivalence and CPA security, is a forgery —
    an injected ciphertext that deserializes to a fresh valid
    labeled value — which is exactly the event Thm 5.4 bounds.

    Deviations from the paper, stated plainly. The paper states no
    numeric bound for Thm 5.3 ("if Π is CPA Secure, then Clio using
    Π is CTA Secure"); this bound is the quantitative form of its
    three-step proof. The EUF term is the explicit form of Step 3's
    "with all but negligible probability", which the paper does not
    attribute to a named assumption. The hybrid count `q` counts
    (put, layer) pairs — one hybrid step per encryption *layer* of
    each secret store — because `serialize` layers encryption per
    confidentiality category, so one store is several CPA
    encryptions; the paper's Step 1 hybrid is likewise over
    individual encryptions (`Enc(pk_i, m_i)`, `1 ≤ i ≤ k`).

    The diagonal / non-uniformity point. The wrappers take the
    security parameter `n` as an explicit parameter (families
    indexed by `n`): the CPA adversary type `PubKey → Dist …`
    carries no `n`, so a wrapper that must generate a simulated
    keystore at parameter `n` cannot be a single adversary — it is
    one adversary per `n`. That matches the paper's *non-uniform*
    adversaries (a family of circuits indexed by `n`), and it is
    the honest shape in this framework. But it means the step from
    "the bound holds" to "`CTA_secure (lioModel cs codec)`" needs
    the *diagonal* negligibility — `fun n => cpaAdvantage cs
    (cpaWrapper … n) n` negligible — which does NOT follow from
    `CPA_secure cs` (which controls each fixed adversary
    separately, with a threshold that may depend on the adversary).
    Controlling the diagonal is exactly the ppt / uniformity
    hypothesis, still open; the bound is stated per-`n` and does
    not pretend to imply the asymptotic statement.
-/

/-! ##### §15.1 — Advantages for `lioModel` -/

/-- The EUF-CMA advantage of `A` at security parameter `n`: the
    probability that the EUF-CMA experiment outputs `true` (a
    successful forgery). Unlike the CPA/CTA advantages, which are
    absolute differences of two experiments' win probabilities, the
    EUF advantage is a single win probability, as in the textbook
    game (Part 7). -/
def eufAdvantage {Msg Signature PubKey PrivKey : Type} [DecidableEq Msg]
    (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey)
    (A : EUFAdversary Msg Signature PubKey) (n : Nat) : Frac :=
  Dist.prob (eufExperiment cs A n) (fun b => b)

/-! ##### §15.2 — The CTA trace distribution and the hybrid count -/

/-- The CTA experiment's trace distribution: everything in
    `ctaExperiment` before sampling the trace `R` and guessing —
    the distribution over interaction distributions `ℛ`. The hybrid
    count below ranges over its support, so the trace distribution
    is exposed here as its own definition. -/
def ctaTraceDist {cs : Cryptosystem Msg Cipher Signature PubKey PrivKey}
    (M : ClioModel Msg Cipher Signature PubKey PrivKey cs) (P0 : M.Keystore)
    (A : CTAAdversary M) (ps : List String) (j n : Nat) (b : Bool) :
    Dist (Dist M.Trace) := do
  let P' ← M.genKeystore ps n
  let P := M.combine P0 P'
  let (t, v0, v1, S, _A2) ← A (M.pub P)
  M.step P (M.startLabel P) (M.authorityOf P0)
    (M.applyTerm t (if b then v1 else v0)) S j

/-- Is a `putBits` entry *secret* with respect to the store level `ℓ`:
    its label's confidentiality does not imply `ℓ`'s, so the adversary
    at level `ℓ` cannot read the stored value (cf. `lowEquivC`: values
    whose confidentiality flows to `ℓ` must agree between the two
    runs, so they need no hybrid step). The paper's Step 1 hybrid is
    over the secret encryptions; readable encryptions — whose values
    are the same in both runs — are carried over unchanged. `skip`
    entries are never secret. -/
def RealInt.isSecret {Msg : Type} (ell : Label) : RealInt Msg → Bool
  | .skip => false
  | .putBits _ l _ => !impDec l.C ell.C

/-- The secret `putBits` entries of a trace, in order, as
    `(label, key, ciphertext)` triples. -/
def secretPuts {Msg : Type} (ell : Label) (R : List (RealInt Msg)) :
    List (Label × Val × Msg) :=
  R.filterMap fun i => match i with
    | .skip => none
    | .putBits c l k => if impDec l.C ell.C then none else some (l, k, c)

/-- The number of (put, layer) hybrid positions in a trace: for each
    secret `putBits` with label `l`, the number of confidentiality
    clauses of `l`. That is an upper bound on the number of encryption
    layers `serialize` actually applies — `catKeys P l.C` is a
    `filterMap` of `l.C`, so it can only be shorter — and it is stated
    with the clause count so the hybrid count below does not depend on
    the sampled keystore. -/
def hybridPositions {Msg : Type} (ell : Label) (R : List (RealInt Msg)) : Nat :=
  R.foldr (fun i acc => match i with
    | .skip => acc
    | .putBits _ l _ => if impDec l.C ell.C then acc else acc + l.C.length) 0

/-- The maximum number of hybrid positions over all traces in the
    support of a distribution over interaction distributions. -/
def maxHybridPositions {Msg : Type} (ell : Label)
    (D : Dist (Dist (List (RealInt Msg)))) : Nat :=
  D.foldr (fun (Rd, _) acc =>
    max acc (Rd.foldr (fun (R, _) acc2 => max acc2 (hybridPositions ell R)) 0)) 0

/-- The hybrid count `q(A, P0, p̃, j, n)`: the maximum number of
    (put, layer) hybrid positions over all traces in the support of
    either CTA trace distribution (the `b = false` run and the
    `b = true` run). The bound of §15.5 sums one CPA advantage per
    hybrid position, so `q` is the number of hybrid steps. -/
def hybridCount {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n : Nat) : Nat :=
  max (maxHybridPositions ((lioModel cs codec).authorityOf P0)
        (ctaTraceDist (lioModel cs codec) P0 A ps j n false))
    (maxHybridPositions ((lioModel cs codec).authorityOf P0)
        (ctaTraceDist (lioModel cs codec) P0 A ps j n true))

/-- An outcome's value is at most the `max`-fold over the whole
    distribution: the fold starts at `0` and takes the max with each
    outcome's value, so no outcome's value is missed. -/
theorem le_foldr_max {α : Type} (f : α → Nat) (l : Dist α) (a : α) :
    a ∈ l.map Prod.fst →
    f a ≤ l.foldr (fun (x, _) acc => max acc (f x)) 0 := by
  induction l with
  | nil => intro h; simp at h
  | cons p rest ih =>
      obtain ⟨x, w⟩ := p
      intro h
      have h' : a = x ∨ a ∈ rest.map Prod.fst := by simpa using h
      simp only [List.foldr]
      rcases h' with rfl | hmem
      · exact Nat.le_max_right _ _
      · exact Nat.le_trans (ih hmem) (Nat.le_max_left _ _)

/-- Every trace in the support of a distribution over interaction
    distributions has at most `maxHybridPositions` hybrid positions. -/
theorem hybridPositions_le_maxHybridPositions {Msg : Type} (ell : Label)
    (D : Dist (Dist (List (RealInt Msg)))) (Rd : Dist (List (RealInt Msg)))
    (hRd : Rd ∈ D.map Prod.fst) (R : List (RealInt Msg)) (hR : R ∈ Rd.map Prod.fst) :
    hybridPositions ell R ≤ maxHybridPositions ell D := by
  have h1 : hybridPositions ell R ≤
      Rd.foldr (fun (R, _) acc2 => max acc2 (hybridPositions ell R)) 0 :=
    le_foldr_max (hybridPositions ell) Rd R hR
  have h2 : Rd.foldr (fun (R, _) acc2 => max acc2 (hybridPositions ell R)) 0 ≤
      maxHybridPositions ell D := by
    show Rd.foldr (fun (R, _) acc2 => max acc2 (hybridPositions ell R)) 0 ≤
      D.foldr (fun (Rd, _) acc => max acc
        (Rd.foldr (fun (R, _) acc2 => max acc2 (hybridPositions ell R)) 0)) 0
    exact le_foldr_max
      (fun Rd => Rd.foldr (fun (R, _) acc2 => max acc2 (hybridPositions ell R)) 0)
      D Rd hRd
  exact Nat.le_trans h1 h2

/-- Every trace in the support of either CTA trace distribution has
    at most `hybridCount` hybrid positions: `hybridCount` is the max
    over exactly those traces. -/
theorem hybridPositions_le_hybridCount {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n : Nat) (b : Bool)
    (Rd : Dist (List (RealInt Msg)))
    (hRd : Rd ∈ (ctaTraceDist (lioModel cs codec) P0 A ps j n b).map Prod.fst)
    (R : List (RealInt Msg)) (hR : R ∈ Rd.map Prod.fst) :
    hybridPositions ((lioModel cs codec).authorityOf P0) R ≤
      hybridCount cs codec A P0 ps j n := by
  show hybridPositions ((lioModel cs codec).authorityOf P0) R ≤
    max (maxHybridPositions ((lioModel cs codec).authorityOf P0)
          (ctaTraceDist (lioModel cs codec) P0 A ps j n false))
      (maxHybridPositions ((lioModel cs codec).authorityOf P0)
          (ctaTraceDist (lioModel cs codec) P0 A ps j n true))
  cases b with
  | false =>
      exact Nat.le_trans
        (hybridPositions_le_maxHybridPositions _ _ _ hRd _ hR)
        (Nat.le_max_left _ _)
  | true =>
      exact Nat.le_trans
        (hybridPositions_le_maxHybridPositions _ _ _ hRd _ hR)
        (Nat.le_max_right _ _)

/-! ##### §15.3 — The CPA wrapper `B(A, …)` (defined) -/

/-- The `(put-index, layer, label, key, ciphertext)` of the `i`-th
    hybrid position in a trace, walking the secret puts in order and
    counting encryption layers (`catKeys P l.C` per put). The layer
    is 1-based: layer 1 is the innermost encryption. `none` if `i`
    is out of range (fewer (put, layer) pairs than `i + 1`). -/
def nthHybridPositionGo {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey)
    (puts : List (Label × Val × Msg)) (i : Nat) :
    Option (Nat × Nat × Label × Val × Msg) :=
  match puts with
  | [] => none
  | (l, k, c) :: rest =>
      let layers := (catKeys P l.C).length
      if i < layers then some (0, i + 1, l, k, c)
      else match nthHybridPositionGo cs P rest (i - layers) with
        | none => none
        | some (p, layer, l', k', c') => some (p + 1, layer, l', k', c')

/-- The `i`-th hybrid position of a trace, as
    `(put-index, layer, label, key, ciphertext)`. -/
def nthHybridPosition {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey) (ell : Label) (R : List (RealInt Msg))
    (i : Nat) : Option (Nat × Nat × Label × Val × Msg) :=
  nthHybridPositionGo cs P (secretPuts ell R) i

/-- The input to layer `layer` (1-based, innermost first) of a
    layered encryption: strip the outer layers — layer `layer` and
    above — off the ciphertext with the known private keys.
    Layer 1's input is the bundled plaintext itself (`decLayers`
    over all keys); layer `ℓ`'s input is the output of layers
    `1 .. ℓ - 1`. -/
def layerInput {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey) (l : Label) (c : Msg) (layer : Nat) : Msg :=
  decLayers cs (List.drop (layer - 1) (catKeys P l.C)) c

/-- Splice the challenge ciphertext `c` into the hybrid trace: walk
    `R0` (the `v0`-run's trace), taking secret puts before position
    `p` from `R1` (the `v1`-run's trace), replacing put `p`'s
    ciphertext by `c` re-encrypted under the outer layers (layers
    after `layer`), and keeping secret puts after `p` — and all
    readable puts and `skip`s — from `R0`. The `i`-th hybrid position
    is `(p, layer)`; layers before `layer` of put `p` are already
    inside `c` (it encrypts the layer input, which is the output of
    the earlier layers). If the traces misalign (different secret-put
    sequences, or `R1` runs out of secret puts), the splice falls
    back to `R0`'s entry at the offending position — the bound's
    truth relies on alignment (Step 2: low-equivalent runs store the
    same sequence of keys and labels), which is not proved here. -/
def spliceTracesGo {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey) (ell : Label)
    (r0 : List (RealInt Msg)) (r1secrets : List (Label × Val × Msg))
    (idx p layer : Nat) (c : Msg) (acc : List (RealInt Msg)) :
    Dist (List (RealInt Msg)) :=
  match r0 with
  | [] => Dist.pure acc.reverse
  | .skip :: rest =>
      spliceTracesGo cs P ell rest r1secrets idx p layer c (.skip :: acc)
  | .putBits c0 l0 k0 :: rest =>
      if impDec l0.C ell.C then
        spliceTracesGo cs P ell rest r1secrets idx p layer c
          (.putBits c0 l0 k0 :: acc)
      else if idx < p then
        match r1secrets with
        | [] => spliceTracesGo cs P ell rest [] (idx + 1) p layer c
            (.putBits c0 l0 k0 :: acc)
        | (l1, k1, c1) :: r1rest =>
            spliceTracesGo cs P ell rest r1rest (idx + 1) p layer c
              (.putBits c1 l1 k1 :: acc)
      else if idx = p then
        Dist.bind (encLayers cs (List.drop layer (catKeys P l0.C)) c) fun c' =>
          spliceTracesGo cs P ell rest r1secrets (idx + 1) p layer c
            (.putBits c' l0 k0 :: acc)
      else
        spliceTracesGo cs P ell rest r1secrets (idx + 1) p layer c
          (.putBits c0 l0 k0 :: acc)

/-- The hybrid trace for hybrid position `(p, layer)`: `R0` with its
    first `p` secret puts replaced by `R1`'s, put `p`'s ciphertext
    replaced by the challenge `c` (re-encrypted under the outer
    layers), the rest from `R0`. -/
def spliceTraces {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey) (ell : Label)
    (R0 R1 : List (RealInt Msg)) (p layer : Nat) (c : Msg) :
    Dist (List (RealInt Msg)) :=
  spliceTracesGo cs P ell R0 (secretPuts ell R1) 0 p layer c []

/-- The CPA wrapper `B(A, P0, p̃, j, n, i)` (paper §5.1, Step 1):
    the CPA adversary built from a CTA adversary `A` against
    `lioModel`, targeting hybrid position `i` — the `i`-th
    (put, layer) pair in flattened order over the two runs' secret
    encryptions. It generates a simulated keystore at parameter `n`,
    runs `A` on its public keys, runs the program twice (with `v0`
    and with `v1`) under `A`'s strategy, decrypts the `i`-th secret
    encryption's two candidate plaintexts from the two traces — this
    is possible because every key of the simulated keystore is known
    to the wrapper — and returns them with the continuation that
    splices the challenge ciphertext into the hybrid trace
    (`spliceTraces`) and runs `A`'s guess on it. The challenge public
    key `pk` is never used: it is not embedded in the simulated
    keystore, because the challenge ciphertext is spliced into the
    trace directly, and the other positions' ciphertexts are
    distributed identically whether encrypted under `pk` or under a
    fresh key of the simulated keystore (both are `cs.gen n`
    outcomes) — so the wrapper's two cases are distributed as the
    adjacent hybrids `H_{i-1}` and `H_i`. If the two runs misalign
    at position `i` (different (put, layer) positions, or `i` out of
    range), the wrapper returns a trivial adversary (equal messages,
    always guesses `false`) whose advantage is `0`; the bound's truth
    relies on alignment (Step 2) and on the hybrid count covering
    all positions (§15.2). The wrapper takes `n` as a parameter —
    see the §15 header on the diagonal / non-uniformity point. One
    more point the bound relies on but does not prove: the wrapper's
    two messages must have equal length for `CPA_secure` to apply
    to it — the paper's Step 2 argument (stored values have the same
    type by type soundness, hence the same serialized length) — but
    the framework states no length property of the codec's `encode`,
    so that step needs a codec assumption added later. -/
def cpaWrapper {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n i : Nat) :
    CPAAdversary Msg Msg PubKey :=
  fun _pk => do
    let P' ← genKeystoreOf cs ps n
    let P := P0 ++ P'
    let M := lioModel cs codec
    let (t, v0, v1, S, A2) ← A (M.pub P)
    let ell := M.authorityOf P0
    let D0 ← M.step P (M.startLabel P) ell (M.applyTerm t v0) S j
    let D1 ← M.step P (M.startLabel P) ell (M.applyTerm t v1) S j
    let R0 ← D0
    let R1 ← D1
    let dummy : Msg × Msg × (Msg → Dist Bool) :=
      (codec.encode (Val.unit, Val.unit, 0), codec.encode (Val.unit, Val.unit, 0),
        fun _ => Dist.pure false)
    match nthHybridPosition cs P ell R0 i, nthHybridPosition cs P ell R1 i with
    | some (p, layer, l0, _, c0), some (p', layer', l1, _, c1) =>
        if p == p' && layer == layer' then
          pure (layerInput cs P l0 c0 layer, layerInput cs P l1 c1 layer,
            fun c => Dist.bind (spliceTraces cs P ell R0 R1 p layer c) A2)
        else pure dummy
    | _, _ => pure dummy

/-! ##### §15.4 — The EUF wrapper `C(A, …)` (not definable: the obstruction)

    Unlike `B`, the EUF wrapper cannot be defined in the current
    framework. Three independent gaps, each precise:

    (1) The EUF adversary type does not carry the challenge public
    key. `EUFAdversary Msg Signature` is
    `(Msg → Dist Signature) → Dist (Msg × Signature × List Msg)`:
    the adversary receives the signing oracle but not `pk`. A
    wrapper that is to forge under the challenge key must embed
    `pk` in its simulated keystore (as some principal's public key)
    and route that principal's signing through the oracle — it
    cannot embed a key it never receives. (The standard textbook
    EUF-CMA game *does* give the adversary `pk`; the framework's
    type omits it. Fixing that is a small framework change — it
    touches `eufExperiment` and the audit's `euf_cma_secure_empty`
    — but it is a framework change, not part of this restatement.)

    (2) The store layer has no hook for an external signing oracle.
    `stepP` / `realStepFn` hard-wire `serialize cs codec P`, which
    signs with the keystore's own private keys (`signForLabel` over
    `catKeys P l.I`). There is no variant that signs one integrity
    category with an externally supplied oracle while signing the
    rest with keystore keys. The wrapper would need an instrumented
    store layer — a `stepP` variant threading a signing oracle
    through `serialize` — which does not exist.

    (3) A fresh forgery cannot be told from a replay from the trace
    alone. The forgery event is: the strategy injects a `putBits`
    that deserializes to a valid labeled value the program never
    stored. The trace records ciphertexts, not who put them there
    and not which (message, signature) pairs the program's own
    `serialize` calls produced, so the wrapper cannot identify an
    injected fresh value — it would need the program's signed-message
    set, i.e. origin-tagged puts or a recording `serialize`, neither
    of which exists. (Contrast `B`: the CPA wrapper never needs to
    tell program puts from strategy puts — it splices whole traces.)

    Note the asymmetry with `B`, which is definable: a CPA challenge
    is a *ciphertext* (data, spliceable into a trace), while an EUF
    challenge is a *key* (it must be embedded in the signing
    machinery). That is why the trace-splice construction works for
    `B` and has no analogue for `C`.

    The deliverable for `C` in this section is therefore the precise
    type the wrapper would have to have (`EUFWrapperFamily` below:
    a family indexed by the target principal `p` — whose integrity
    key is the challenge key — and by the challenge public key `pk`,
    as well as by the CTA adversary and the game parameters), plus
    the bound in §15.5, which quantifies `C` existentially. That
    existential is a weakening, stated explicitly in §15.5.

    UPDATE (2026-11-30, §16): all three gaps are now closed — (1)
    the EUF game carries `pk` (Part 7), (2) the instrumented store
    layer routes one principal's signing through an oracle
    (§16.1–16.3), (3) the oracle query log origin-tags the
    program's signed messages (§16.3–16.4) — and `C` is exhibited
    (`eufWrapper`, §16.5). The bound in §15.5 was updated in §16.6
    to use the exhibited wrapper (the `∃ C` is gone). This section's
    text is kept as the record of the obstruction.
-/

/-- The type of the EUF wrapper family `C(A, P0, p̃, j, n, p)`: a
    family indexed by the target principal `p` (whose integrity key
    is the challenge key), as well as by the CTA adversary and the
    game parameters. The `PubKey` parameter the §15 version carried
    is dropped (2026-11-30, §16.6): the game now supplies `pk` to
    the adversary, so the wrapper receives it as its first argument
    and embeds it itself. `eufWrapper` (§16.5) is a term of this
    type — what §15.4 said could not be defined is now defined. -/
abbrev EUFWrapperFamily {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) :=
  CTAAdversary (lioModel cs codec) → Keystore PubKey PrivKey →
    List String → Nat → Nat → String → EUFAdversary Msg Signature PubKey

/-! ##### §15.5 — The restated theorem (`ctaBound_lio`), stated, not proved

    The bound itself is defined in §16.6 (`ctaBound_lio`), not here:
    its EUF term uses the exhibited wrapper `eufWrapper` (§16.5),
    which can only be defined after the instrumented store layer
    (§16.1–§16.4), and Lean definitions must precede their uses.
    What the bound says, in words: for every CTA adversary `A`
    against `lioModel` whose choices are low-equivalent (the same
    validity side condition as `CTA_secure`), the CTA advantage at
    security parameter `n` is at most the sum, over the `q =
    hybridCount` hybrid positions, of the CPA advantages of the
    wrapper adversaries `B_i(A)` of §15.3, plus the sum, over the
    protected principals `p ∈ ps`, of the EUF-CMA advantages of the
    exhibited wrapper adversaries `C(A, p) = eufWrapper ... p` of
    §16.5. CHANGE (2026-11-30, §16.6): the EUF term was
    `eufAdvantage cs C n` for `∃ C : EUFAdversary ...` — an explicit
    weakening, since `C` was not exhibited; it is now the explicit
    sum over `p ∈ ps` of the exhibited wrapper's advantage. The
    bound is STATED, NOT PROVED. What is NOT claimed: the asymptotic
    implication `CPA_secure → CTA_secure` (see the §15 header on the
    diagonal), nor anything about Steps 1 and 3 themselves — the ≍
    relation, the hybrid argument, and step-metafunction
    indistinguishability are still open, and the bound's truth
    relies on them (alignment of the two runs, and the wrapper
    messages' equal length).
-/

/-! #### §16 — The instrumented store layer (the EUF wrapper's substrate)

    This section closes the three §15.4 gaps and exhibits the EUF
    wrapper `C(A)`. What §15.4 said could not be defined is now
    defined; the bound is defined in §16.6 (`ctaBound_lio`) using
    the exhibited wrapper (the `∃ C` is gone — see there for the
    exact change).

    (1) The EUF game now carries the challenge public key (Part 7,
    2026-11-30): `EUFAdversary Msg Signature PubKey` is
    `PubKey → (Msg → Dist Signature) → Dist (Msg × Signature ×
    List Msg)`, and `eufExperiment` passes `pk` to the adversary.
    The audit's `euf_cma_secure_empty` survives unchanged — its
    proof never inspects the adversary — and the refutations
    `ctaSecurityTheorem_false` / `leveragedForgeryTheorem_false`
    still prove (the whole file compiles).

    (2) The store layer gains an instrumented variant. The hook is
    per *principal*, not per public key: `serialize` resolves each
    integrity category to a key via `catKey`, which returns only the
    key pair — the resolving principal is lost. The instrumented
    layer therefore resolves categories with `catKeyP` (§16.1),
    which returns the resolving principal too, and routes signing
    through the oracle exactly for the categories that resolve to
    the target principal `p` (§16.2, `signLayersOracle`,
    `serializeOracle`). Routing by principal is the paper's unit:
    the challenge key belongs to `p`, and every category keyed by
    `p` uses that key. Routing by public key would not work: the
    challenge entry is `(pk, none)` — the wrapper has no private
    key — and `catKey` skips principals with no private key, so the
    challenge key never appears in `catKeys`. The uninstrumented
    `stepP` / `realStepFn` are untouched; the instrumented
    `realStepFnI` (§16.3) is a separate definition, and it agrees
    with `realStepFn` — as a projected distribution equality —
    when the oracle is the keystore's own signing for `p`
    (`realStepFnI_agree`, and `stepPI_agree` for whole runs).

    (3) Origin tagging is the oracle query log. The instrumented
    configuration `RealCfgI` carries, alongside the real
    configuration, the list `queried` of messages the instrumented
    `serialize` routed through the oracle (§16.3). A `putBits`
    whose encoded message is in that log was signed by the program;
    a `putBits` that deserializes to a valid value whose
    `p`-category signature verifies, and whose encoded message is
    *not* in the log, is a forgery — the program never asked the
    oracle to sign it. `extractForgery` (§16.4) scans a trace for
    exactly that, and `extractForgery_sound` proves what it returns
    satisfies the EUF win condition. (Completeness — that it finds
    a forgery whenever the trace contains one — is NOT proved here;
    it is Step 3's burden, stated as an open point in §16.4.)

    The EUF wrapper `C(A)` (§16.5, `eufWrapper`) is then a real
    function of the type `EUFWrapperFamily` stated in §15.4, with
    one change: the family's `PubKey` parameter is dropped, since
    the game now supplies `pk` to the adversary (see §16.5). It
    embeds the challenge key as `p`'s entry in a simulated
    keystore, runs the program twice (once per input) under the
    instrumented step with the oracle, scans both traces for a
    forgery, and returns the first one found (or a deliberately
    losing answer — a fresh oracle signature on a message it
    reports as queried — if none is found).

    Honest caveats, all still in force. The bound in §16.6 is
    STATED, NOT PROVED — Steps 1 and 3 are still open, and the
    bound's truth still relies on them. The instrumented run's
    confidentiality categories resolve differently from the real
    run's — `p` has no private key in the simulated keystore, so
    `catKey` skips `p` and those categories contribute fewer
    encryption layers. That does not break the round trip
    (`serialize` and `deserialize` use the same `catKeys`, so a
    stored value still deserializes), but the trace's ciphertexts
    differ from the real run's — the simulation is faithful for
    the *values* the program sees, and relating the forgery
    probability in the simulation to the forgery probability in
    the real game is part of Step 3, not proved here. The wrapper
    runs the program twice and scans both traces, so a forgery in
    either run is caught; the `queried` list it returns is the
    union of both runs' logs, so the EUF game's freshness check
    is against everything the wrapper asked the oracle to sign.
-/

/-! ##### §16.1 — Principal-tagged category keys -/

/-- The category key for one clause, tagged with the resolving
    principal: like `catKey`, but the principal whose key was used
    is returned as well. The instrumented layer routes signing by
    principal, so it needs the tag `catKey` discards. -/
def catKeyP {PubKey PrivKey : Type} (P : Keystore PubKey PrivKey)
    (cl : Clause) : Option (Principal × PubKey × PrivKey) :=
  match cl with
  | [] => none
  | p :: rest =>
      match P.lookup p with
      | some (pk, some sk) => some (p, pk, sk)
      | _ => catKeyP P rest

/-- The principal-tagged category keys for a list of clauses. -/
def catKeysP {PubKey PrivKey : Type} (P : Keystore PubKey PrivKey)
    (cls : List Clause) : List (Principal × PubKey × PrivKey) :=
  cls.filterMap (catKeyP P)

/-- Forgetting the principal tag recovers `catKey`. -/
theorem catKeyP_map {PubKey PrivKey : Type} (P : Keystore PubKey PrivKey)
    (cl : Clause) :
    (catKeyP P cl).map (fun (_q, pk, sk) => (pk, sk)) = catKey P cl := by
  induction cl with
  | nil => rfl
  | cons p rest ih =>
      cases h : P.lookup p with
      | none => simp [catKeyP, catKey, h, ih]
      | some v =>
          obtain ⟨pk, skopt⟩ := v
          cases skopt with
          | none => simp [catKeyP, catKey, h, ih]
          | some sk => simp [catKeyP, catKey, h]

/-- Forgetting the principal tag recovers `catKeys`. -/
theorem catKeysP_map {PubKey PrivKey : Type} (P : Keystore PubKey PrivKey)
    (cls : List Clause) :
    (catKeysP P cls).map (fun (_q, pk, sk) => (pk, sk)) = catKeys P cls := by
  have hfun : (fun cl => Option.map (fun (_q, pk, sk) => (pk, sk))
      (catKeyP P cl)) = catKey P := by
    funext cl
    exact catKeyP_map P cl
  simp only [catKeysP, catKeys, List.map_filterMap, hfun]

/-- Membership in `catKeysP`, as for `mem_catKeys`. -/
theorem mem_catKeysP {PubKey PrivKey : Type} {P : Keystore PubKey PrivKey}
    {cls : List Clause} {q : Principal} {pk : PubKey} {sk : PrivKey} :
    (q, pk, sk) ∈ catKeysP P cls ↔
      ∃ cl ∈ cls, catKeyP P cl = some (q, pk, sk) := by
  simp only [catKeysP, List.mem_filterMap]

/-- A principal-tagged resolution uses that principal's keystore key. -/
theorem catKeyP_lookup {PubKey PrivKey : Type} {P : Keystore PubKey PrivKey}
    {cl : Clause} {q : Principal} {pk : PubKey} {sk : PrivKey}
    (h : catKeyP P cl = some (q, pk, sk)) :
    P.lookup q = some (pk, some sk) := by
  induction cl with
  | nil => simp [catKeyP] at h
  | cons p rest ih =>
      cases hlook : P.lookup p with
      | none =>
          have hr : catKeyP P rest = some (q, pk, sk) := by
            have h' : catKeyP P (p :: rest) = some (q, pk, sk) := h
            simp only [catKeyP, hlook] at h'
            exact h'
          exact ih hr
      | some v =>
          obtain ⟨pk', skopt⟩ := v
          cases skopt with
          | none =>
              have hr : catKeyP P rest = some (q, pk, sk) := by
                have h' : catKeyP P (p :: rest) = some (q, pk, sk) := h
                simp only [catKeyP, hlook] at h'
                exact h'
              exact ih hr
          | some sk' =>
              have h' : catKeyP P (p :: rest) = some (q, pk, sk) := h
              simp only [catKeyP, hlook] at h'
              have heq : (p, pk', sk') = (q, pk, sk) := Option.some.inj h'
              obtain ⟨rfl, rfl, rfl⟩ := heq
              exact hlook

/-! ##### §16.2 — Oracle-routed signing -/

/-- Layered signing with an oracle hook (§4.1, instrumented): like
    `signLayers`, but the layer whose category resolved to principal
    `p` is signed by the external oracle instead of the keystore's
    private key. All other layers use the keystore keys, as before. -/
def signLayersOracle {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (oracle : Msg → Dist Signature) (p : Principal) :
    List (Principal × PubKey × PrivKey) → Msg → Dist (List Signature)
  | [], _m => Dist.pure []
  | (q, _pk, sk) :: rest, m =>
      Dist.bind (if q = p then oracle m else cs.sign sk m) fun s =>
        Dist.bind (signLayersOracle cs oracle p rest m) fun ss =>
          Dist.pure (s :: ss)

/-- Signing for a label through the oracle hook. -/
def signForLabelOracle {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (oracle : Msg → Dist Signature) (p : Principal)
    (P : Keystore PubKey PrivKey) (l : Label) : Msg → Dist (List Signature) :=
  signLayersOracle cs oracle p (catKeysP P l.I)

/-- Serialize through the oracle hook: sign with
    `signForLabelOracle`, bundle, encrypt — otherwise identical to
    `serialize`. -/
def serializeOracle {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (oracle : Msg → Dist Signature)
    (p : Principal) (P : Keystore PubKey PrivKey) (l : Label)
    (v : Val) (k : Val) (n : Nat) : Dist Msg :=
  Dist.bind (signForLabelOracle cs oracle p P l (codec.encode (v, k, n)))
    fun sigs =>
      encForLabel cs P l (codec.bundle (codec.encode (v, k, n)) sigs)

/-- Oracle-routed signing agrees with keystore signing when the
    oracle *is* the keystore's signing for `p`'s layers. -/
theorem signLayersOracle_agree {Msg Signature PubKey PrivKey : Type}
    {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
    {oracle : Msg → Dist Signature} {p : Principal}
    {ks : List (Principal × PubKey × PrivKey)} {m : Msg}
    (h : ∀ (q : Principal) (pk : PubKey) (sk : PrivKey),
      (q, pk, sk) ∈ ks → q = p → ∀ m', oracle m' = cs.sign sk m') :
    signLayersOracle cs oracle p ks m =
      signLayers cs (ks.map fun (_q, pk, sk) => (pk, sk)) m := by
  induction ks generalizing m with
  | nil => rfl
  | cons head rest ih =>
      obtain ⟨q, pk, sk⟩ := head
      have hrest : ∀ (q' : Principal) (pk' : PubKey) (sk' : PrivKey),
          (q', pk', sk') ∈ rest → q' = p → ∀ m', oracle m' = cs.sign sk' m' :=
        fun q' pk' sk' hmem hqp => h q' pk' sk' (List.mem_cons_of_mem _ hmem) hqp
      by_cases hq : q = p
      · have hor := h q pk sk (List.mem_cons_self _ _) hq
        show Dist.bind (if q = p then oracle m else cs.sign sk m) _ =
          Dist.bind (cs.sign sk m) _
        rw [if_pos hq, hor, ih hrest]
      · show Dist.bind (if q = p then oracle m else cs.sign sk m) _ =
          Dist.bind (cs.sign sk m) _
        rw [if_neg hq, ih hrest]

/-- Label-level agreement. -/
theorem signForLabelOracle_agree {Msg Signature PubKey PrivKey : Type}
    {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
    {oracle : Msg → Dist Signature} {p : Principal}
    {P : Keystore PubKey PrivKey} {l : Label} {m : Msg}
    (h : ∀ (q : Principal) (pk : PubKey) (sk : PrivKey),
      (q, pk, sk) ∈ catKeysP P l.I → q = p → ∀ m', oracle m' = cs.sign sk m') :
    signForLabelOracle cs oracle p P l m = signForLabel cs P l m := by
  show signLayersOracle cs oracle p (catKeysP P l.I) m =
    signLayers cs (catKeys P l.I) m
  rw [← catKeysP_map]
  exact signLayersOracle_agree h

/-- Serialization-level agreement. -/
theorem serializeOracle_agree {Msg Signature PubKey PrivKey : Type}
    {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
    {codec : Codec Msg Signature} {oracle : Msg → Dist Signature}
    {p : Principal} {P : Keystore PubKey PrivKey} {l : Label}
    {v k : Val} {n : Nat}
    (h : ∀ (q : Principal) (pk : PubKey) (sk : PrivKey),
      (q, pk, sk) ∈ catKeysP P l.I → q = p → ∀ m', oracle m' = cs.sign sk m') :
    serializeOracle cs codec oracle p P l v k n =
      serialize cs codec P l v k n := by
  show Dist.bind (signForLabelOracle cs oracle p P l (codec.encode (v, k, n))) _ =
    Dist.bind (signForLabel cs P l (codec.encode (v, k, n))) _
  rw [signForLabelOracle_agree h]

/-- The agreement hypothesis follows from the keystore lookup: if
    `p`'s keystore entry is `(pk, some sk)` and the oracle is
    `cs.sign sk`, then every `p`-tagged category key in every label
    uses that same `sk` (lookup returns the first match, so all
    resolutions of `p` agree). -/
theorem oracle_agree_of_lookup {Msg Signature PubKey PrivKey : Type}
    {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
    {oracle : Msg → Dist Signature} {p : Principal}
    {P : Keystore PubKey PrivKey} {pk : PubKey} {sk : PrivKey}
    (hlookup : P.lookup p = some (pk, some sk))
    (horacle : ∀ m, oracle m = cs.sign sk m)
    {l : Label} :
    ∀ (q : Principal) (pk' : PubKey) (sk' : PrivKey),
      (q, pk', sk') ∈ catKeysP P l.I → q = p → ∀ m', oracle m' = cs.sign sk' m' := by
  intro q pk' sk' hmem hqp m'
  obtain ⟨cl, _, hcl⟩ := mem_catKeysP.mp hmem
  have hlook := catKeyP_lookup hcl
  subst hqp
  have heq : (pk', some sk') = (pk, some sk) :=
    Option.some.inj (hlook.symm.trans hlookup)
  have hsk : sk' = sk := by
    have := congrArg Prod.snd heq
    simp at this
    exact this
  rw [hsk]
  exact horacle m'

/-! ##### §16.3 — The instrumented real layer -/

/-- An instrumented real configuration: a real configuration plus
    the oracle query log — the messages this run's `serializeOracle`
    calls routed through the oracle (§16 header, gap (3)). The log
    is the origin record: a `putBits` whose encoded message is in
    it was signed by the program; one whose message is not in it,
    and whose `p`-category signature verifies, is a forgery. -/
structure RealCfgI (Msg PubKey PrivKey : Type) where
  rc : RealCfg Msg PubKey PrivKey
  queried : List Msg

/-- The oracle queries one store makes: the encoded message, if the
    target principal `p` is among the label's integrity category
    principals (so `serializeOracle` routes at least one layer
    through the oracle), and nothing otherwise. The oracle is called
    on exactly this message, once per `p` layer — the log records
    the message once, which is all the EUF freshness check needs. -/
def oracleQueried {Msg PubKey PrivKey : Type}
    (P : Keystore PubKey PrivKey) (p : Principal) (l : Label) (m : Msg) :
    List Msg :=
  if p ∈ (catKeysP P l.I).map (fun (q, _, _) => q) then [m] else []

/-- Projecting a point mass. -/
theorem distMap_pure {α β : Type} (f : α → β) (a : α) :
    distMap f (Dist.pure a) = Dist.pure (f a) := rfl

/-- Projecting a bind: the projection pushes inside. -/
theorem distMap_bind {α β γ : Type} (f : β → γ) (d : Dist α)
    (g : α → Dist β) :
    distMap f (Dist.bind d g) = Dist.bind d (fun a => distMap f (g a)) := by
  simp only [Dist.bind, distMap, List.map_bind, List.map_map]
  congr 1

/-- Binding after projecting: the projection pulls out of the bind. -/
theorem bind_distMap {α β γ : Type} (d : Dist α) (g : α → β)
    (f : β → Dist γ) :
    Dist.bind (distMap g d) f = Dist.bind d (fun a => f (g a)) := by
  induction d with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨a, w⟩ := p
      show ((f (g a)).map (fun (b, w') => (b, Frac.mul w w'))) ++
              Dist.bind (distMap g rest) f =
          ((f (g a)).map (fun (b, w') => (b, Frac.mul w w'))) ++
              Dist.bind rest (fun a => f (g a))
      rw [ih]

/-- Bind congruence on the support: continuations that agree on
    every outcome of the first distribution give equal binds. -/
theorem Dist.bind_congr_supp {α β : Type} {d : Dist α} {f g : α → Dist β}
    (h : ∀ a ∈ d.map Prod.fst, f a = g a) :
    Dist.bind d f = Dist.bind d g := by
  induction d with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨a, w⟩ := p
      have h1 : f a = g a := h a (List.mem_cons_self a _)
      have h2 : ∀ a' ∈ rest.map Prod.fst, f a' = g a' :=
        fun a' ha' => h a' (List.mem_cons_of_mem a ha')
      show (f a).map (fun (b, w') => (b, Frac.mul w w')) ++ Dist.bind rest f =
        (g a).map (fun (b, w') => (b, Frac.mul w w')) ++ Dist.bind rest g
      rw [h1, ih h2]

/-- One instrumented real step (Fig. 6, instrumented): exactly
    `realStepFn`, except a store serializes through the oracle hook
    (`serializeOracle`) and appends the oracle queries to the log;
    a fetch consults the store with the same `deserialize` (no
    signing, so no oracle); a pure step is unchanged; the log is
    otherwise carried, never read. -/
def realStepFnI {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (oracle : Msg → Dist Signature)
    (p : Principal) (ell : Label)
    (rci : RealCfgI Msg PubKey PrivKey) : Dist (RealCfgI Msg PubKey PrivKey) :=
  match findRedex rci.rc.cfg.term with
  | none => Dist.pure rci
  | some (E, r) =>
      match r with
      | .store (.val k) (.val (.labeled v l1)) =>
          if labelLeDec rci.rc.cfg.lcur ell && labelLeDec rci.rc.cfg.lcur l1 then
            let n := rci.rc.versions k + 1
            Dist.bind (serializeOracle cs codec oracle p rci.rc.keystore l1 v k n)
              fun c =>
              Dist.pure
                { rc :=
                    { cfg := ⟨rci.rc.cfg.lcur, rci.rc.cfg.lclr,
                        plug E (.ret (.val .unit))⟩,
                      inters := distMap (fun R => R ++ [.putBits c l1 k])
                        rci.rc.inters,
                      versions := fun k' => if k' = k then n else rci.rc.versions k',
                      keystore := rci.rc.keystore },
                  queried := rci.queried ++
                    oracleQueried rci.rc.keystore p l1 (codec.encode (v, k, n)) }
          else Dist.pure rci
      | .fetch (.val k) (.val (.labeled vd ld)) =>
          if impDec ell.A ld.A then
            Dist.bind rci.rc.inters fun R =>
              let σ := realStoreOf R
              match σ k with
              | none =>
                  Dist.pure { rci with rc := { rci.rc with cfg :=
                    ⟨rci.rc.cfg.lcur, rci.rc.cfg.lclr,
                      plug E (.ret (.val (.labeled vd ld)))⟩ } }
              | some (c, _l) =>
                  match deserialize cs codec rci.rc.keystore ld c k
                      (rci.rc.versions k) with
                  | none =>
                      Dist.pure { rci with rc := { rci.rc with cfg :=
                        ⟨rci.rc.cfg.lcur, rci.rc.cfg.lclr,
                          plug E (.ret (.val (.labeled vd ld)))⟩ } }
                  | some (v, l') =>
                      if labelLeDec l' ld then
                        Dist.pure { rci with rc := { rci.rc with cfg :=
                          ⟨rci.rc.cfg.lcur, rci.rc.cfg.lclr,
                            plug E (.ret (.val (.labeled v l')))⟩ } }
                      else
                        Dist.pure { rci with rc := { rci.rc with cfg :=
                          ⟨rci.rc.cfg.lcur, rci.rc.cfg.lclr,
                            plug E (.ret (.val (.labeled vd ld)))⟩ } }
          else Dist.pure rci
      | _ =>
          match pureStep ell rci.rc.cfg r with
          | some (c', .skip) =>
              Dist.pure { rci with rc := { rci.rc with cfg :=
                ⟨c'.lcur, c'.lclr, plug E c'.term⟩ } }
          | _ => Dist.pure rci

/-- Run instrumented real steps until the configuration is low
    again, or the fuel runs out — `runUntilLow`, instrumented. -/
def runUntilLowI {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (oracle : Msg → Dist Signature)
    (p : Principal) (ell : Label) :
    Nat → RealCfgI Msg PubKey PrivKey → Dist (RealCfgI Msg PubKey PrivKey)
  | 0, rci => Dist.pure rci
  | fuel + 1, rci =>
      if labelLeDec rci.rc.cfg.lcur ell then Dist.pure rci
      else Dist.bind (realStepFnI cs codec oracle p ell rci)
        (runUntilLowI cs codec oracle p ell fuel)

/-- One instrumented low step — `lowStepFn`, instrumented. -/
def lowStepFnI {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (oracle : Msg → Dist Signature)
    (p : Principal) (ell : Label)
    (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg)))
    (fuel : Nat) (rci : RealCfgI Msg PubKey PrivKey) :
    Dist (RealCfgI Msg PubKey PrivKey) :=
  Dist.bind (realStepFnI cs codec oracle p ell
      { rci with rc := { rci.rc with inters := S rci.rc.inters } })
    (runUntilLowI cs codec oracle p ell fuel)

/-- `j` instrumented low steps — `stepPGo`, instrumented. -/
def stepPGoI {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (oracle : Msg → Dist Signature)
    (p : Principal) (ell : Label)
    (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg)))
    (fuel : Nat) : Nat → Dist (RealCfgI Msg PubKey PrivKey) →
      Dist (RealCfgI Msg PubKey PrivKey)
  | 0, d => d
  | j' + 1, d => stepPGoI cs codec oracle p ell S fuel j'
      (Dist.bind d (lowStepFnI cs codec oracle p ell S fuel))

/-- `step^ℓ_P`, instrumented: `j` low steps starting from the same
    initial configuration as `stepP`, returning a distribution over
    (interaction distribution, oracle query log) pairs. -/
def stepPI {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (oracle : Msg → Dist Signature)
    (p : Principal) (P : Keystore PubKey PrivKey)
    (ell : Label) (lcur0 : Label) (t : Term)
    (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg))) (j : Nat) :
    Dist (Dist (List (RealInt Msg)) × List Msg) :=
  let initI : RealCfgI Msg PubKey PrivKey :=
    { rc := { cfg := ⟨lcur0, clearanceLabel P, t⟩,
              inters := Dist.pure [],
              versions := fun _ => 0,
              keystore := P },
      queried := [] }
  distMap (fun rci => (rci.rc.inters, rci.queried))
    (stepPGoI cs codec oracle p ell S 1024 j (Dist.pure initI))

/-- One-step agreement: when the oracle is the keystore's own signing
    for `p`, the instrumented step's real configuration is distributed
    exactly as the uninstrumented step's — the log is the only
    difference, and the projection drops it. -/
theorem realStepFnI_agree {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (oracle : Msg → Dist Signature)
    (p : Principal) (ell : Label) (rci : RealCfgI Msg PubKey PrivKey)
    (hlookup : ∃ pk sk, rci.rc.keystore.lookup p = some (pk, some sk) ∧
      ∀ m, oracle m = cs.sign sk m) :
    distMap (fun rci => rci.rc) (realStepFnI cs codec oracle p ell rci) =
      realStepFn cs codec ell rci.rc := by
  obtain ⟨pk, sk, hlook, horacle⟩ := hlookup
  have hser : ∀ (l1 : Label) (v k : Val) (n : Nat),
      serializeOracle cs codec oracle p rci.rc.keystore l1 v k n =
        serialize cs codec rci.rc.keystore l1 v k n := by
    intro l1 v k n
    exact serializeOracle_agree (oracle_agree_of_lookup hlook horacle (l := l1))
  cases hfind : findRedex rci.rc.cfg.term with
  | none =>
      simp only [realStepFnI, realStepFn, hfind, distMap, Dist.pure, List.map_cons,
        List.map_nil]
  | some er =>
      obtain ⟨E, r⟩ := er
      simp only [realStepFnI, realStepFn, hfind]
      split
      · -- store case
        split
        · rw [distMap_bind, hser]
          rfl
        · rfl
      · -- fetch case
        split
        · rw [distMap_bind]
          congr 1
          funext a
          split
          · rfl
          · split
            · rfl
            · split
              · rfl
              · rfl
        · rfl
      · -- pure / stuck case
        split
        · rfl
        · rfl

/- ## §16.4 Forgery extraction

`deserialize` discards the encoded message and the integrity
signatures, so a forgery scan needs its own opener. `openPut`
unbundles a `putBits` ciphertext after per-category decryption;
`firstPSig` picks out the signature sitting at a `p`-category
position (the same positional alignment `signForLabel` uses, via
`catKeysP_map`); `extractForgeryGo` scans one interaction history
for a `putBits` whose message opens with a `p` signature that
verifies under `pk` and was never signed by the oracle; and
`extractForgery` scans every trace in an interaction distribution.

Soundness is proved below: whatever the scan returns verifies under
`pk` and was never queried — exactly the EUF experiment's winning
condition. Completeness is NOT proved here: that a forgery present
in the trace is always found needs the instrumented run to actually
produce the adversary's puts with their `p` signatures intact, which
is Step 3's burden (the simulation argument). -/

/-- Open a `putBits` ciphertext: decrypt per confidentiality category
    and unbundle, returning the encoded message with its integrity
    signatures — the parts of `deserialize` that a forgery scan needs
    (`deserialize` itself discards both). -/
def openPut {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey) (l : Label)
    (c : Msg) : Option (Msg × List Signature) :=
  codec.unbundle (decForLabel cs P l c)

/-- The first signature in `sigs` sitting at a `p`-category position,
    aligned with the integrity categories of `l` (the same alignment
    `signForLabel` uses: `catKeysP` and `catKeys` list the same
    principals in the same order, by `catKeysP_map`). Returns `none`
    if no `p` category signs — in particular for a `putBits` the
    program never signed through the oracle. -/
def firstPSig {Signature PubKey PrivKey : Type}
    (P : Keystore PubKey PrivKey) (p : Principal) (l : Label)
    (sigs : List Signature) : Option Signature :=
  (((catKeysP P l.I).zip sigs).find? (fun ((q, _, _), _) => decide (q = p))).map
    Prod.snd

/-- Scan one interaction history for a forgery: a `putBits` whose
    ciphertext opens to a message `m` with a `p`-category signature
    `σ` that verifies under `pk`, where `m` was never signed by the
    oracle (`m ∉ queried`). Returns the first such `(m, σ)`. -/
def extractForgeryGo {Msg Signature PubKey PrivKey : Type} [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey)
    (p : Principal) (pk : PubKey) (queried : List Msg) :
    List (RealInt Msg) → Option (Msg × Signature)
  | [] => none
  | .skip :: rest => extractForgeryGo cs codec P p pk queried rest
  | .putBits c l _k :: rest =>
      match openPut cs codec P l c with
      | none => extractForgeryGo cs codec P p pk queried rest
      | some (m, sigs) =>
          match firstPSig P p l sigs with
          | none => extractForgeryGo cs codec P p pk queried rest
          | some σ =>
              if cs.verify pk m σ = true then
                if m ∈ queried then extractForgeryGo cs codec P p pk queried rest
                else some (m, σ)
              else extractForgeryGo cs codec P p pk queried rest

/-- Scan every trace in a list of interaction histories for a
    forgery, returning the first one found. -/
def extractForgeryGoList {Msg Signature PubKey PrivKey : Type} [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey)
    (p : Principal) (pk : PubKey) (queried : List Msg) :
    List (List (RealInt Msg)) → Option (Msg × Signature)
  | [] => none
  | tr :: rest =>
      match extractForgeryGo cs codec P p pk queried tr with
      | none => extractForgeryGoList cs codec P p pk queried rest
      | some (m, σ) => some (m, σ)

/-- Extract a forgery from one instrumented run outcome: scan every
    trace in the interaction distribution's support, in order, and
    return the first forgery found, together with the query log. -/
def extractForgery {Msg Signature PubKey PrivKey : Type} [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey)
    (p : Principal) (pk : PubKey)
    (inters : Dist (List (RealInt Msg))) (queried : List Msg) :
    Option (Msg × Signature × List Msg) :=
  match extractForgeryGoList cs codec P p pk queried (inters.map Prod.fst) with
  | none => none
  | some (m, σ) => some (m, σ, queried)

/-- Soundness of the single-trace scan: whatever it returns verifies
    under `pk` and was never queried. -/
theorem extractForgeryGo_sound {Msg Signature PubKey PrivKey : Type} [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey)
    (p : Principal) (pk : PubKey) (queried : List Msg)
    (tr : List (RealInt Msg)) (m : Msg) (σ : Signature)
    (h : extractForgeryGo cs codec P p pk queried tr = some (m, σ)) :
    cs.verify pk m σ = true ∧ m ∉ queried := by
  induction tr with
  | nil => simp [extractForgeryGo] at h
  | cons x rest ih =>
      cases x with
      | skip =>
          have h' : extractForgeryGo cs codec P p pk queried rest = some (m, σ) := by
            simpa [extractForgeryGo] using h
          exact ih h'
      | putBits c l k =>
          cases hop : openPut cs codec P l c with
          | none =>
              have h' : extractForgeryGo cs codec P p pk queried rest = some (m, σ) := by
                simpa [extractForgeryGo, hop] using h
              exact ih h'
          | some ms =>
              obtain ⟨m', sigs⟩ := ms
              cases hfp : firstPSig P p l sigs with
              | none =>
                  have h' : extractForgeryGo cs codec P p pk queried rest = some (m, σ) := by
                    simpa [extractForgeryGo, hop, hfp] using h
                  exact ih h'
              | some σ' =>
                  by_cases hver : cs.verify pk m' σ' = true
                  · by_cases hmem : m' ∈ queried
                    · have h' : extractForgeryGo cs codec P p pk queried rest = some (m, σ) := by
                        simpa [extractForgeryGo, hop, hfp, hver, hmem] using h
                      exact ih h'
                    · have h2 : some (m', σ') = some (m, σ) := by
                        simpa [extractForgeryGo, hop, hfp, hver, hmem] using h
                      have heq : (m', σ') = (m, σ) := Option.some.inj h2
                      obtain ⟨rfl, rfl⟩ := heq
                      exact ⟨hver, hmem⟩
                  · have h' : extractForgeryGo cs codec P p pk queried rest = some (m, σ) := by
                      simpa [extractForgeryGo, hop, hfp, hver] using h
                    exact ih h'

/-- Soundness of the multi-trace scan: whatever it returns verifies
    under `pk` and was never queried. -/
theorem extractForgeryGoList_sound {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey)
    (p : Principal) (pk : PubKey) (queried : List Msg)
    (trs : List (List (RealInt Msg))) (m : Msg) (σ : Signature)
    (h : extractForgeryGoList cs codec P p pk queried trs = some (m, σ)) :
    cs.verify pk m σ = true ∧ m ∉ queried := by
  induction trs with
  | nil => simp [extractForgeryGoList] at h
  | cons tr rest ih =>
      cases hg : extractForgeryGo cs codec P p pk queried tr with
      | none =>
          have h' : extractForgeryGoList cs codec P p pk queried rest = some (m, σ) := by
            simpa [extractForgeryGoList, hg] using h
          exact ih h'
      | some ms =>
          obtain ⟨m', σ'⟩ := ms
          have h2 : some (m', σ') = some (m, σ) := by
            simpa [extractForgeryGoList, hg] using h
          have heq : (m', σ') = (m, σ) := Option.some.inj h2
          obtain ⟨rfl, rfl⟩ := heq
          exact extractForgeryGo_sound cs codec P p pk queried tr m σ hg

/-- Soundness of forgery extraction: whatever `extractForgery`
    returns verifies under `pk` and was never queried — exactly the
    EUF experiment's winning condition. -/
theorem extractForgery_sound {Msg Signature PubKey PrivKey : Type} [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey)
    (p : Principal) (pk : PubKey)
    (inters : Dist (List (RealInt Msg))) (queried : List Msg)
    (m : Msg) (σ : Signature)
    (h : extractForgery cs codec P p pk inters queried = some (m, σ, queried)) :
    cs.verify pk m σ = true ∧ m ∉ queried := by
  cases hg : extractForgeryGoList cs codec P p pk queried (inters.map Prod.fst) with
  | none => simp [extractForgery, hg] at h
  | some ms =>
      obtain ⟨m', σ'⟩ := ms
      have h2 : some (m', σ', queried) = some (m, σ, queried) := by
        simpa [extractForgery, hg] using h
      have heq : (m', σ', queried) = (m, σ, queried) := Option.some.inj h2
      obtain ⟨rfl, rfl, rfl⟩ := heq
      exact extractForgeryGoList_sound cs codec P p pk queried
        (inters.map Prod.fst) m σ hg

/- ## §16.5 The EUF wrapper `C(A)` — exhibited

With the three §15.4 gaps closed, the wrapper is definable, and
here it is. For a target principal `p` (whose integrity key is the
challenge key) and a CTA adversary `A`, `eufWrapper` is an EUF
adversary: given the challenge public key `pk` and a signing oracle,
it

* samples a fresh keystore for the protected principals `ps` and
  combines it with the base keystore `P0`, exactly as
  `ctaExperiment` does — then *embeds* the challenge key as `p`'s
  entry (`embedChallengeKey`), with no private key;
* runs the adversary's choice `(t, v0, v1, S, _)` under the
  instrumented store layer for both secret values, with `p`'s
  signing routed through the oracle;
* scans both runs' traces for a forgery with `extractForgery`,
  freshness checked against the *union* of the two runs' query logs
  (both runs query the same oracle, so a message signed in either
  run is not fresh);
* returns the first forgery found, or — if neither run yields one —
  queries the oracle on a dummy message and returns it as queried,
  a deliberately losing answer (no `Inhabited Signature` assumption
  needed).

Two honest caveats, both Step 3's burden, not proved here. First,
the simulated keystore differs from the real game's: `p` has no
private key in it, so `catKeys` resolves fewer confidentiality
categories for `p`'s labels (fewer encryption layers) — the round
trip still holds, since `serialize` and `deserialize` use the same
`catKeys`, and one-step agreement (`realStepFnI_agree`) says the
instrumented run's real configurations match the uninstrumented
run's when the oracle is the keystore's own signing, but relating
forgery probability in this simulation to the real game is the
simulation argument, not proved here. Second, extraction
completeness is not proved: `extractForgery_sound` says whatever is
returned is a genuine forgery, but nothing here proves that a
forgery the strategy injects is always found — that needs the
instrumented run to actually surface the adversary's puts with
their `p` signatures intact. -/

/-- Embed the challenge key in a keystore: principal `p`'s entry
    becomes `(pk, none)` — the challenge public key with NO private
    key. The entry is consed on the front, so `List.lookup` finds it
    first and any existing `p` entry is shadowed. `catKeysP` skips
    principals with no private key, so the challenge key never
    appears in `catKeys` and honest signing for `p` can only go
    through the oracle. -/
def embedChallengeKey {PubKey PrivKey : Type}
    (P : Keystore PubKey PrivKey) (p : Principal) (pk : PubKey) :
    Keystore PubKey PrivKey :=
  (p, (pk, none)) :: P

/-- The embedded key is what `lookup` finds for `p` (shadowing any
    existing entry). -/
theorem embedChallengeKey_lookup {PubKey PrivKey : Type}
    (P : Keystore PubKey PrivKey) (p : Principal) (pk : PubKey) :
    (embedChallengeKey P p pk).lookup p = some (pk, none) := by
  simp [embedChallengeKey]

/-- The EUF wrapper `C(A, P0, ps, j, n, p)` — of the
    `EUFWrapperFamily` type, with the `PubKey` parameter dropped: the
    game now supplies `pk` to the adversary (gap (a)), so the wrapper
    receives it as its first argument and embeds it itself. -/
def eufWrapper {Msg Signature PubKey PrivKey : Type} [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n : Nat) (p : Principal) :
    EUFAdversary Msg Signature PubKey :=
  fun pk oracle => do
    let M := lioModel cs codec
    let P' ← M.genKeystore ps n
    let P := embedChallengeKey (M.combine P0 P') p pk
    let (t, v0, v1, S, _A2) ← A (M.pub P)
    let (inters0, queried0) ← stepPI cs codec oracle p P
      (M.authorityOf P0) (M.startLabel P) (M.applyTerm t v0) S j
    let (inters1, queried1) ← stepPI cs codec oracle p P
      (M.authorityOf P0) (M.startLabel P) (M.applyTerm t v1) S j
    let queried := queried0 ++ queried1
    match extractForgery cs codec P p pk inters0 queried with
    | some (m, σ, q) => pure (m, σ, q)
    | none =>
        match extractForgery cs codec P p pk inters1 queried with
        | some (m, σ, q) => pure (m, σ, q)
        | none => do
            let dummy := codec.encode (Val.unit, Val.unit, 0)
            let σ ← oracle dummy
            pure (dummy, σ, [dummy])

/-! #### §16.6 — The bound, updated (the `∃ C` is gone)

    The bound is defined here, not in §15.5: its EUF term uses the
    exhibited wrapper `eufWrapper` (§16.5), which can only be
    defined after the instrumented store layer (§16.1–§16.4), and
    Lean definitions must precede their uses. The exact change to
    `ctaBound_lio`, made 2026-11-30:

    * BEFORE (§15.5 as pushed): the EUF term was `eufAdvantage cs C
      n` for `∃ C : EUFAdversary Msg Signature PubKey` — an explicit
      weakening, since `C` was not exhibited (§15.4).
    * AFTER: the EUF term is `Frac.sum (ps.map fun p =>
      eufAdvantage cs (eufWrapper cs codec A P0 ps j n p) n)` — the
      explicit sum, over the protected principals `p ∈ ps`, of the
      exhibited wrapper's advantage. No other part of the bound
      changed.
    * `EUFWrapperFamily` (§15.4) lost its `PubKey` parameter: the
      game now supplies `pk` to the adversary, so the wrapper
      receives it as its first argument and embeds it itself
      (`eufWrapper`, §16.5).

    The bound is still STATED, NOT PROVED. What remains open is
    unchanged from §15: Step 1 (the ≍ relation and its hybrid
    argument), Step 3 (step-metafunction indistinguishability —
    including relating forgery probability in the wrapper's
    simulation, where `p` has no private key, to the real game, and
    extraction completeness), and the ppt model. -/

/-- The restated main theorem for `lioModel` (Theorem 5.3, concrete
    bounds), STATED, NOT PROVED: for every CTA adversary `A` against
    `lioModel` whose choices are low-equivalent (the same validity
    side condition as `CTA_secure`), the CTA advantage at security
    parameter `n` is at most the sum, over the `q = hybridCount`
    hybrid positions, of the CPA advantages of the wrapper
    adversaries `B_i(A)` of §15.3, plus the sum, over the protected
    principals `p ∈ ps`, of the EUF-CMA advantages of the exhibited
    wrapper adversaries `C(A, p) = eufWrapper ... p` of §16.5.
    (Defined here rather than in §15.5 because it needs the
    exhibited wrapper; see the §16.6 header for the exact change
    from the `∃ C` version.) -/
def ctaBound_lio {Msg Signature PubKey PrivKey : Type} [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) : Prop :=
  ∀ (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n : Nat),
    (∀ (pubs : List PubKey) (c : CTAChoice (lioModel cs codec)),
      c ∈ (A pubs).map Prod.fst →
        CTAChoice.valid (lioModel cs codec)
          ((lioModel cs codec).authorityOf P0) c) →
    ctaAdvantage (lioModel cs codec) P0 A ps j n ≤
      Frac.add
        (Frac.sum ((List.range (hybridCount cs codec A P0 ps j n)).map
          fun i => cpaAdvantage cs (cpaWrapper cs codec A P0 ps j n i) n))
        (Frac.sum (ps.map
          fun p => eufAdvantage cs (eufWrapper cs codec A P0 ps j n p) n))

/- ## §16.7 Run-level agreement (one-step agreement, lifted)

    The one-step agreement lifts to whole runs. The chain needs two
    distribution lemmas (`distMap_comp`, `distMap_bind_congr`) and
    one fact about the instrumented step: it never changes the
    keystore (`realStepFnI_keystore`), so the oracle-agreement
    hypothesis survives from step to step. -/

/-- Projecting twice is projecting the composition. -/
theorem distMap_comp {α β γ : Type} (f : β → γ) (g : α → β) (d : Dist α) :
    distMap f (distMap g d) = distMap (f ∘ g) d := by
  simp [distMap, List.map_map]

/-- Projecting an append is appending the projections. -/
theorem distMap_append {α β : Type} (π : α → β) (l1 l2 : Dist α) :
    distMap π (l1 ++ l2) = distMap π l1 ++ distMap π l2 := by
  simp [distMap, List.map_append]

/-- Projecting commutes with the weight-multiplication map of
    `Dist.bind`: the projection acts on the outcome, the
    multiplication on the weight, so the two maps commute. -/
theorem distMap_map_mul {α β : Type} (π : α → β) (w : Frac) (l : Dist α) :
    distMap π (l.map (fun (b, w') => (b, Frac.mul w w'))) =
      (distMap π l).map (fun (b, w') => (b, Frac.mul w w')) := by
  simp only [distMap, List.map_map]
  congr 1

/-- Bind congruence through a projection: if the first distributions
    project to each other and the continuations project to each other
    on the first distribution's support, the projected bind equals
    the second bind. -/
theorem distMap_bind_congr {α β : Type} (π : α → β) {d1 : Dist α} {d2 : Dist β}
    {f : α → Dist α} {g : β → Dist β}
    (hd : distMap π d1 = d2)
    (h : ∀ a ∈ d1.map Prod.fst, distMap π (f a) = g (π a)) :
    distMap π (Dist.bind d1 f) = Dist.bind d2 g := by
  induction d1 generalizing d2 with
  | nil =>
      simp only [Dist.bind, distMap, List.map_nil, List.bind_nil] at hd ⊢
      subst hd
      rfl
  | cons p rest ih =>
      obtain ⟨a, w⟩ := p
      have h1 : distMap π (f a) = g (π a) := h a (List.mem_cons_self _ _)
      have h2 : ∀ a' ∈ rest.map Prod.fst, distMap π (f a') = g (π a') :=
        fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
      have htail : distMap π (Dist.bind rest f) = Dist.bind (distMap π rest) g :=
        ih rfl h2
      rw [← hd]
      show distMap π ((f a).map (fun (b, w') => (b, Frac.mul w w')) ++
          Dist.bind rest f) =
        (g (π a)).map (fun (b, w') => (b, Frac.mul w w')) ++
          Dist.bind (distMap π rest) g
      rw [distMap_append, distMap_map_mul, h1, htail]

/-- Membership in a mapped pure distribution. -/
theorem mem_pure_fst {α : Type} (a b : α) :
    b ∈ (Dist.pure a).map Prod.fst ↔ b = a := by
  simp [Dist.pure]

/-- Membership in a mapped bind: `b` is in the support of the
    projected bind iff it is in the projected continuation of some
    outcome of the first distribution. -/
theorem mem_bind_fst {α β : Type} (d : Dist α) (f : α → Dist β) (b : β) :
    b ∈ (Dist.bind d f).map Prod.fst ↔
      ∃ a ∈ d.map Prod.fst, b ∈ (f a).map Prod.fst := by
  constructor
  · intro h
    rw [List.mem_map] at h
    obtain ⟨x, hx, rfl⟩ := h
    rw [Dist.bind, List.mem_bind] at hx
    obtain ⟨⟨a, w⟩, haw, hx⟩ := hx
    rw [List.mem_map] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    refine ⟨a, List.mem_map.mpr ⟨(a, w), haw, rfl⟩, ?_⟩
    rw [List.mem_map]
    have hyx' : (y.fst, Frac.mul w y.snd) = x := hyx
    have hfst : Prod.fst x = y.fst := by rw [← hyx']
    exact ⟨y, hy, hfst.symm⟩
  · rintro ⟨a, ha, hb⟩
    rw [List.mem_map] at ha ⊢
    obtain ⟨⟨a', w⟩, haw, rfl⟩ := ha
    obtain ⟨y, hy, hyfst⟩ := (List.mem_map.mp hb)
    refine ⟨(y.fst, Frac.mul w y.snd), ?_, hyfst⟩
    rw [Dist.bind, List.mem_bind]
    exact ⟨(a', w), haw, List.mem_map.mpr ⟨y, hy, rfl⟩⟩

/-- The instrumented step never changes the keystore: every outcome
    of `realStepFnI` carries the input's keystore. The oracle
    agreement hypothesis therefore survives from step to step. -/
theorem realStepFnI_keystore {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (oracle : Msg → Dist Signature)
    (p : Principal) (ell : Label) (rci : RealCfgI Msg PubKey PrivKey)
    (rci' : RealCfgI Msg PubKey PrivKey)
    (hmem : rci' ∈ (realStepFnI cs codec oracle p ell rci).map Prod.fst) :
    rci'.rc.keystore = rci.rc.keystore := by
  cases hfind : findRedex rci.rc.cfg.term with
  | none =>
      simp only [realStepFnI, hfind] at hmem
      rw [mem_pure_fst] at hmem
      subst hmem
      rfl
  | some er =>
      obtain ⟨E, r⟩ := er
      simp only [realStepFnI, hfind] at hmem
      split at hmem
      · -- store case
        split at hmem
        · rw [mem_bind_fst] at hmem
          obtain ⟨c, _, hmem⟩ := hmem
          rw [mem_pure_fst] at hmem
          subst hmem
          rfl
        · rw [mem_pure_fst] at hmem
          subst hmem
          rfl
      · -- fetch case
        split at hmem
        · rw [mem_bind_fst] at hmem
          obtain ⟨R, _, hmem⟩ := hmem
          split at hmem
          · rw [mem_pure_fst] at hmem
            subst hmem
            rfl
          · split at hmem
            · rw [mem_pure_fst] at hmem
              subst hmem
              rfl
            · split at hmem
              · rw [mem_pure_fst] at hmem
                subst hmem
                rfl
              · rw [mem_pure_fst] at hmem
                subst hmem
                rfl
        · rw [mem_pure_fst] at hmem
          subst hmem
          rfl
      · -- pure / stuck case
        split at hmem
        · rw [mem_pure_fst] at hmem
          subst hmem
          rfl
        · rw [mem_pure_fst] at hmem
          subst hmem
          rfl

/-- Keystore preservation for `runUntilLowI`: every outcome of the
    until-low run carries the input's keystore. -/
theorem runUntilLowI_keystore {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (oracle : Msg → Dist Signature)
    (p : Principal) (ell : Label)
    (fuel : Nat) (rci : RealCfgI Msg PubKey PrivKey)
    (rci' : RealCfgI Msg PubKey PrivKey)
    (hmem : rci' ∈ (runUntilLowI cs codec oracle p ell fuel rci).map Prod.fst) :
    rci'.rc.keystore = rci.rc.keystore := by
  induction fuel generalizing rci with
  | zero =>
      simp only [runUntilLowI] at hmem
      rw [mem_pure_fst] at hmem
      subst hmem
      rfl
  | succ fuel ih =>
      simp only [runUntilLowI] at hmem
      split at hmem
      · rw [mem_pure_fst] at hmem
        subst hmem
        rfl
      · rw [mem_bind_fst] at hmem
        obtain ⟨rci'', hmem'', hmem⟩ := hmem
        have h1 : rci''.rc.keystore = rci.rc.keystore :=
          realStepFnI_keystore cs codec oracle p ell rci rci'' hmem''
        have h2 : rci'.rc.keystore = rci''.rc.keystore := ih rci'' hmem
        rw [h2, h1]

/-- Keystore preservation for `lowStepFnI`. -/
theorem lowStepFnI_keystore {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (oracle : Msg → Dist Signature)
    (p : Principal) (ell : Label)
    (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg)))
    (fuel : Nat) (rci : RealCfgI Msg PubKey PrivKey)
    (rci' : RealCfgI Msg PubKey PrivKey)
    (hmem : rci' ∈ (lowStepFnI cs codec oracle p ell S fuel rci).map Prod.fst) :
    rci'.rc.keystore = rci.rc.keystore := by
  simp only [lowStepFnI] at hmem
  rw [mem_bind_fst] at hmem
  obtain ⟨rci'', hmem'', hmem⟩ := hmem
  have h1 : rci''.rc.keystore =
      ({ rci with rc := { rci.rc with inters := S rci.rc.inters } }).rc.keystore :=
    realStepFnI_keystore cs codec oracle p ell
      { rci with rc := { rci.rc with inters := S rci.rc.inters } } rci'' hmem''
  have h2 : rci'.rc.keystore = rci''.rc.keystore :=
    runUntilLowI_keystore cs codec oracle p ell fuel rci'' rci' hmem
  rw [h2]
  exact h1

/-- Run-level agreement for `runUntilLow`: projecting the
    instrumented until-low run gives the uninstrumented until-low
    run, when the oracle is the keystore's own signing for `p`. -/
theorem runUntilLowI_agree {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (oracle : Msg → Dist Signature)
    (p : Principal) (ell : Label)
    (fuel : Nat) (rci : RealCfgI Msg PubKey PrivKey)
    (hlookup : ∃ pk sk, rci.rc.keystore.lookup p = some (pk, some sk) ∧
      ∀ m, oracle m = cs.sign sk m) :
    distMap (fun rci => rci.rc) (runUntilLowI cs codec oracle p ell fuel rci) =
      runUntilLow cs codec ell fuel rci.rc := by
  induction fuel generalizing rci with
  | zero => rfl
  | succ fuel ih =>
      simp only [runUntilLowI, runUntilLow]
      split
      · rfl
      · apply distMap_bind_congr
        · exact realStepFnI_agree cs codec oracle p ell rci hlookup
        · intro rci' hmem
          obtain ⟨pk, sk, hlook, horacle⟩ := hlookup
          have hks : rci'.rc.keystore = rci.rc.keystore :=
            realStepFnI_keystore cs codec oracle p ell rci rci' hmem
          exact ih rci' ⟨pk, sk, by rw [hks]; exact hlook, horacle⟩

/-- Run-level agreement for one low step. -/
theorem lowStepFnI_agree {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (oracle : Msg → Dist Signature)
    (p : Principal) (ell : Label)
    (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg)))
    (fuel : Nat) (rci : RealCfgI Msg PubKey PrivKey)
    (hlookup : ∃ pk sk, rci.rc.keystore.lookup p = some (pk, some sk) ∧
      ∀ m, oracle m = cs.sign sk m) :
    distMap (fun rci => rci.rc) (lowStepFnI cs codec oracle p ell S fuel rci) =
      lowStepFn cs codec ell S fuel rci.rc := by
  simp only [lowStepFnI, lowStepFn]
  apply distMap_bind_congr
  · exact realStepFnI_agree cs codec oracle p ell
      { rci with rc := { rci.rc with inters := S rci.rc.inters } }
      (by obtain ⟨pk, sk, hlook, horacle⟩ := hlookup
          exact ⟨pk, sk, hlook, horacle⟩)
  · intro rci' hmem
    obtain ⟨pk, sk, hlook, horacle⟩ := hlookup
    have hks : rci'.rc.keystore =
        ({ rci with rc := { rci.rc with inters := S rci.rc.inters } }).rc.keystore :=
      realStepFnI_keystore cs codec oracle p ell
        { rci with rc := { rci.rc with inters := S rci.rc.inters } } rci' hmem
    exact runUntilLowI_agree cs codec oracle p ell fuel rci'
      ⟨pk, sk, by rw [hks]; exact hlook, horacle⟩

/-- Run-level agreement for `j` low steps. -/
theorem stepPGoI_agree {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (oracle : Msg → Dist Signature)
    (p : Principal) (ell : Label)
    (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg)))
    (fuel : Nat) (j : Nat) (d : Dist (RealCfgI Msg PubKey PrivKey))
    (hlookup : ∀ rci ∈ d.map Prod.fst, ∃ pk sk,
      rci.rc.keystore.lookup p = some (pk, some sk) ∧
        ∀ m, oracle m = cs.sign sk m) :
    distMap (fun rci => rci.rc) (stepPGoI cs codec oracle p ell S fuel j d) =
      stepPGo cs codec ell S fuel j (distMap (fun rci => rci.rc) d) := by
  induction j generalizing d with
  | zero => rfl
  | succ j ih =>
      simp only [stepPGoI, stepPGo]
      have hbind : distMap (fun rci => rci.rc)
          (Dist.bind d (lowStepFnI cs codec oracle p ell S fuel)) =
          Dist.bind (distMap (fun rci => rci.rc) d)
            (lowStepFn cs codec ell S fuel) := by
        apply distMap_bind_congr
        · rfl
        · intro rci' hmem'
          exact lowStepFnI_agree cs codec oracle p ell S fuel rci'
            (hlookup rci' hmem')
      have htrans : ∀ rci'' ∈
          (Dist.bind d (lowStepFnI cs codec oracle p ell S fuel)).map Prod.fst,
          ∃ pk sk, rci''.rc.keystore.lookup p = some (pk, some sk) ∧
            ∀ m, oracle m = cs.sign sk m := by
        intro rci'' hmem''
        rw [mem_bind_fst] at hmem''
        obtain ⟨rci', hmem', hmem''⟩ := hmem''
        obtain ⟨pk, sk, hlook, horacle⟩ := hlookup rci' hmem'
        have hks : rci''.rc.keystore = rci'.rc.keystore :=
          lowStepFnI_keystore cs codec oracle p ell S fuel rci' rci'' hmem''
        exact ⟨pk, sk, by rw [hks]; exact hlook, horacle⟩
      have hih := ih (Dist.bind d (lowStepFnI cs codec oracle p ell S fuel)) htrans
      rw [hih, hbind]

/-- Run-level agreement for whole runs: projecting the instrumented
    `step^ℓ_P` run's interaction distributions gives the
    uninstrumented run's — when the oracle is the keystore's own
    signing for `p`. (The query log is dropped by the `Prod.fst`
    projection; the agreement is about interaction distributions.) -/
theorem stepPI_agree {Msg Signature PubKey PrivKey : Type} [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (oracle : Msg → Dist Signature)
    (p : Principal) (P : Keystore PubKey PrivKey)
    (ell : Label) (lcur0 : Label) (t : Term)
    (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg))) (j : Nat)
    (hlookup : ∃ pk sk, P.lookup p = some (pk, some sk) ∧
      ∀ m, oracle m = cs.sign sk m) :
    distMap Prod.fst (stepPI cs codec oracle p P ell lcur0 t S j) =
      stepP cs codec P ell lcur0 t S j := by
  -- Name the initial instrumented configuration once (the literal
  -- is stepPI's `initI`, written out here so the statements below
  -- need not repeat it).
  let initI : RealCfgI Msg PubKey PrivKey :=
    { rc := { cfg := ⟨lcur0, clearanceLabel P, t⟩,
              inters := Dist.pure [], versions := fun _ => 0, keystore := P },
      queried := [] }
  have h1 : distMap Prod.fst (stepPI cs codec oracle p P ell lcur0 t S j) =
      distMap (fun rc => rc.inters)
        (distMap (fun rci => rci.rc)
          (stepPGoI cs codec oracle p ell S 1024 j (Dist.pure initI))) := by
    simp only [stepPI, distMap_comp]
    rfl
  rw [h1]
  have hinit : ∀ rci ∈ (Dist.pure initI).map Prod.fst,
      ∃ pk sk, rci.rc.keystore.lookup p = some (pk, some sk) ∧
        ∀ m, oracle m = cs.sign sk m := by
    intro rci hmem
    rw [mem_pure_fst] at hmem
    subst hmem
    exact hlookup
  rw [stepPGoI_agree cs codec oracle p ell S 1024 j _ hinit]
  rfl

/-! #### §17 — Step 1: the ≍ relation and the hybrid distributions

    (Definitions only, 2026-11-30. The hybrid argument itself — the
    proofs of the two facts stated in §17.4 — is part 2 and is still
    open.)

    The paper's Step 1 (§5.2, Def. B.4, Lemmas B.1/B.5) builds the
    relation ≍ on families of distributions of sequences of
    interactions in three rounds: Round 1 is multi-message security
    (Lemma B.1) — a hybrid sequence `H_i = m¹₁; …; m¹ᵢ; m²ᵢ₊₁; …; m²ₖ`
    switching one message at a time, with adjacent hybrids differing
    in exactly one encryption; Round 2 adds readable encryptions
    (same values in both runs) and low-equivalent interactions;
    Round 3 (Def. B.4) adds the strategy's interactions. Lemma B.5
    then says `ℛ₁ ≍ ℛ₂` plus CPA security gives `ℛ₁ ≈ ℛ₂`.

    What is defined here, and the deviations from the paper (recorded
    explicitly, as the paper's ≍ is more general than what the
    framework can state):

    * The relation is instantiated at the hybrid sequence of the
      concrete `lioModel` experiment (`hybridAdjacent`, §17.3), not
      stated for arbitrary distributions of a certain syntactic form
      as in the paper. The paper's Step 1 lemmas are deliberately
      free of the Clio store semantics; ours is tied to the
      experiment's parameters (`cs`, `codec`, `A`, `P0`, `ps`, `j`,
      `n`). The general form is not defined.
    * Granularity: the paper's Round 1 hybrid switches one *message*
      at a time; our hybrid positions are the (put, layer) pairs of
      §15.2 (`hybridCount`, `nthHybridPosition`), matching
      `cpaWrapper`. But a trace entry carries a whole layered
      ciphertext, so switching hybrid position `i` switches the
      whole put containing it — the hybrid is constant on each put's
      layer range, consecutive hybrids within a put are identical,
      and the effective steps are the put boundaries. The wrapper
      at position `i` (targeting put `p`, layer) has its two cases
      distributed as `H_i` and the next put boundary, not in general
      as `H_i` and `H_{i+1}`; fact (a) (§17.4) is still stated for
      adjacent hybrids — the within-put gaps are 0 and the boundary
      gaps are the wrapper's — but proving it needs that
      distributional identification (part 2).
    * Readable encryptions and strategy interactions (Rounds 2–3)
      are folded in by construction: readable puts and `skip`s are
      carried over unchanged from the `v0` run, and the strategy's
      interactions are already inside the traces (the strategy `S`
      is applied during the run). That readable puts agree between
      the runs is low equivalence, i.e. it needs the validity side
      condition (Step 2) in the proof of fact (a).
    * Equal lengths: the paper's hybrids require `|m¹ᵢ| = |m²ᵢ|` for
      every message (Lemma B.1). No length condition is stated here;
      it surfaces in the proof of fact (a) via the codec length
      property, already flagged as missing in §15.3.
    * Endpoints: `H_0` is *defined* to be the `v0` trace
      distribution, by a case split on `i = 0`
      (`hybridTraceDist_zero`, proved by `rfl`). `H_q =` the `v1`
      trace distribution is NOT definitional — the out-of-range
      fallback in `hybridTrace` gives `R1` pointwise, but
      identifying the resulting distribution with the `v1` run needs
      marginalising out the `v0` run (total weight 1), so it is part
      of the proof of fact (b), not a `rfl` lemma.
-/

/-! ##### §17.1 — The hybrid trace: one put switched at a time -/

/-- The hybrid trace, walking `R0` (the `v0` run's trace) and taking
    secret puts before the put `p` containing hybrid position `i`
    from `R1` (the `v1` run's trace); put `p` itself and everything
    after it come from `R0`. Readable puts and `skip`s always come
    from `R0`. If the runs misalign (different secret-put sequences,
    or `R1` runs out of secret puts), the splice falls back to `R0`'s
    entry at the offending position — the same fallback as
    `spliceTracesGo` (§15.3); the bound's truth relies on alignment
    (Step 2). -/
def hybridTraceGo {Msg : Type} (ell : Label)
    (r0 : List (RealInt Msg)) (r1secrets : List (Label × Val × Msg))
    (idx p : Nat) (acc : List (RealInt Msg)) : List (RealInt Msg) :=
  match r0 with
  | [] => acc.reverse
  | .skip :: rest =>
      hybridTraceGo ell rest r1secrets idx p (.skip :: acc)
  | .putBits c0 l0 k0 :: rest =>
      if impDec l0.C ell.C then
        hybridTraceGo ell rest r1secrets idx p (.putBits c0 l0 k0 :: acc)
      else if idx < p then
        match r1secrets with
        | [] => hybridTraceGo ell rest [] (idx + 1) p (.putBits c0 l0 k0 :: acc)
        | (l1, k1, c1) :: r1rest =>
            hybridTraceGo ell rest r1rest (idx + 1) p (.putBits c1 l1 k1 :: acc)
      else
        hybridTraceGo ell rest r1secrets (idx + 1) p (.putBits c0 l0 k0 :: acc)

/-- The `i`-th hybrid trace for the pair of runs `(R0, R1)`: the
    first `i` hybrid positions switched from the `v0` encryption to
    the `v1` encryption. Concretely, let `(p, layer)` be the `i`-th
    (put, layer) hybrid position of `R0` (`nthHybridPosition`,
    §15.3); the hybrid trace takes secret puts before put `p` from
    `R1` and the rest from `R0`. If `i` is out of range (no `i`-th
    position — the trace has fewer hybrid positions than `i + 1`),
    the hybrid trace is `R1` itself: every position has been
    switched. So `H_0` is `R0` whenever the trace has a secret put
    at all (position 0 is in put 0, nothing is taken from `R1`); if
    the trace has no secret puts there is nothing to switch and the
    fallback gives `R1`.

    Granularity (see the §17 header): the switch is at put
    granularity — the whole put containing position `i` is the
    frontier, so `hybridTrace` is constant as `i` ranges over one
    put's layers. -/
def hybridTrace {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey) (ell : Label)
    (R0 R1 : List (RealInt Msg)) (i : Nat) : List (RealInt Msg) :=
  match nthHybridPosition cs P ell R0 i with
  | none => R1
  | some (p, _, _, _, _) => hybridTraceGo ell R0 (secretPuts ell R1) 0 p []

/-- The `i`-th hybrid step distribution over traces, for a fixed
    pair of run distributions `D0`, `D1`: sample a trace from each
    run and take their `i`-th hybrid trace. -/
def hybridStepDist {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey) (ell : Label)
    (D0 D1 : Dist (List (RealInt Msg))) (i : Nat) :
    Dist (List (RealInt Msg)) :=
  Dist.bind D0 fun R0 =>
    Dist.bind D1 fun R1 =>
      Dist.pure (hybridTrace cs P ell R0 R1 i)

/-! ##### §17.2 — The hybrid distributions `H_i` -/

/-- The `i`-th hybrid distribution `H_i`: the CTA trace
    distribution (`ctaTraceDist`, §15.2) with the `i`-th hybrid
    position switched from the `v0` encryption to the `v1`
    encryption — the first `i` hybrid positions from the `v1` run,
    the rest from the `v0` run. At `i = 0` this is *defined* to be
    the `v0` trace distribution (the case split below), so
    `hybridTraceDist_zero` holds by `rfl`; for `i ≥ 1` both runs are
    executed and their traces are spliced by `hybridTrace`. At
    `i = hybridCount` every position is switched (the out-of-range
    fallback in `hybridTrace`), so `H_q` is the `v1` trace
    distribution — as a distribution identity, which needs the
    marginalisation argument and is part of fact (b)'s proof, not a
    definitional equality. -/
def hybridTraceDist {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n i : Nat) :
    Dist (Dist (List (RealInt Msg))) :=
  let M := lioModel cs codec
  if i = 0 then
    ctaTraceDist M P0 A ps j n false
  else do
    let P' ← M.genKeystore ps n
    let P := M.combine P0 P'
    let (t, v0, v1, S, _A2) ← A (M.pub P)
    let ell := M.authorityOf P0
    let D0 ← M.step P (M.startLabel P) ell (M.applyTerm t v0) S j
    let D1 ← M.step P (M.startLabel P) ell (M.applyTerm t v1) S j
    Dist.pure (hybridStepDist cs P ell D0 D1 i)

/-- `H_0` is the `v0` trace distribution, by definition. -/
theorem hybridTraceDist_zero {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n : Nat) :
    hybridTraceDist cs codec A P0 ps j n 0 =
      ctaTraceDist (lioModel cs codec) P0 A ps j n false := rfl

/-! ##### §17.3 — The ≍ relation: adjacent hybrids -/

/-- Two trace distributions are adjacent hybrids at position `i`
    (the paper's `≍`, Step 1 / Def. B.4, instantiated at the hybrid
    sequence): `D` is the `i`-th hybrid `H_i` and `D'` is `H_{i+1}`,
    for `i` below the hybrid count `q`. The "differ only at one
    (put, layer) hybrid position" content is in `hybridTrace`
    (§17.1): `H_i` and `H_{i+1}` are built from the same pair of
    runs by the same splice, and differ only in the put containing
    hybrid position `i + 1`, which switches from the `v0`
    ciphertext to the `v1` ciphertext — or not at all, when `i`
    and `i + 1` lie in the same put (then the two hybrids are the
    same distribution; the per-layer indices within a put are
    redundant, see the §17 header). -/
def hybridAdjacent {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n i : Nat)
    (D D' : Dist (Dist (List (RealInt Msg)))) : Prop :=
  i < hybridCount cs codec A P0 ps j n ∧
    D = hybridTraceDist cs codec A P0 ps j n i ∧
    D' = hybridTraceDist cs codec A P0 ps j n (i + 1)

/-! ##### §17.4 — The hybrid gaps and the two facts part 2 will prove -/

/-- The adversary's guess distribution on the `i`-th hybrid: the
    CTA experiment (`ctaExperiment`, Part 5) with the trace sampled
    from `H_i` instead of from one of the two runs. At `i = 0` this
    is *defined* to be the `b = false` experiment, so
    `hybridGuessDist_zero` holds by `rfl` (the same case split as
    `hybridTraceDist`). -/
def hybridGuessDist {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n i : Nat) : Dist Bool :=
  let M := lioModel cs codec
  if i = 0 then
    ctaExperiment M P0 A ps j n false
  else do
    let P' ← M.genKeystore ps n
    let P := M.combine P0 P'
    let (t, v0, v1, S, A2) ← A (M.pub P)
    let ell := M.authorityOf P0
    let D0 ← M.step P (M.startLabel P) ell (M.applyTerm t v0) S j
    let D1 ← M.step P (M.startLabel P) ell (M.applyTerm t v1) S j
    let R ← hybridStepDist cs P ell D0 D1 i
    A2 R

/-- `H_0`'s guess distribution is the `b = false` experiment, by
    definition. -/
theorem hybridGuessDist_zero {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n : Nat) :
    hybridGuessDist cs codec A P0 ps j n 0 =
      ctaExperiment (lioModel cs codec) P0 A ps j n false := rfl

/-- The `i`-th adjacent-hybrid gap: how much better than chance the
    adversary's guess distinguishes `H_i` from `H_{i+1}` — the
    absolute difference of the guess-1 probabilities on the two
    hybrids. -/
def hybridGap {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n i : Nat) : Frac :=
  Frac.absDiff
    (Dist.prob (hybridGuessDist cs codec A P0 ps j n i) (fun b => b))
    (Dist.prob (hybridGuessDist cs codec A P0 ps j n (i + 1)) (fun b => b))

/-- Fact (a), STATED, NOT PROVED (part 2): the `i`-th
    adjacent-hybrid gap is at most the CPA advantage of the wrapper
    adversary `B_i(A)` targeting hybrid position `i` (§15.3).
    The validity hypothesis is `ctaBound_lio`'s: every choice of
    `A` is low-equivalent. The proof will need Step 2 (the two runs
    align — same sequence of keys and labels, so the wrapper's
    splice targets the same position in both runs) and the codec
    length property (the wrapper's two messages must have equal
    length for `CPA_secure` to apply), neither of which is proved
    here. -/
def hybridGap_le_cpa {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) : Prop :=
  ∀ (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n i : Nat),
    (∀ (pubs : List PubKey) (c : CTAChoice (lioModel cs codec)),
      c ∈ (A pubs).map Prod.fst →
        CTAChoice.valid (lioModel cs codec)
          ((lioModel cs codec).authorityOf P0) c) →
    i < hybridCount cs codec A P0 ps j n →
    hybridGap cs codec A P0 ps j n i ≤
      cpaAdvantage cs (cpaWrapper cs codec A P0 ps j n i) n

/-- Fact (b), STATED, NOT PROVED (part 2): the telescoping bound —
    the CTA advantage is at most the sum of the adjacent-hybrid
    gaps. Stated in the exact form needed to plug into
    `ctaBound_lio`'s CPA sum (§16.6): the sum ranges over
    `List.range (hybridCount ...)` and `hybridGap` sits where
    `cpaAdvantage cs (cpaWrapper ... i) n` sits there, so fact (a)
    plus monotonicity of `Frac.sum` turns this into the CPA half of
    the bound. The proof is the triangle inequality over the hybrid
    sequence, together with the endpoint identifications `H_0 =`
    the `v0` distribution (by definition, `hybridTraceDist_zero`)
    and `H_q =` the `v1` distribution (the out-of-range fallback
    plus marginalisation — not definitional). No validity hypothesis
    is needed: the hybrid sequence is defined from `A`'s choices
    whatever they are. -/
def hybridTelescope {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) : Prop :=
  ∀ (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n : Nat),
    ctaAdvantage (lioModel cs codec) P0 A ps j n ≤
      Frac.sum ((List.range (hybridCount cs codec A P0 ps j n)).map
        fun i => hybridGap cs codec A P0 ps j n i)

/-! #### §18 — Step 1, part 2: the hybrid argument

    (2026-11-30. The proofs of the two facts stated in §17.4.

    Status, stated plainly. Fact (b) (`hybridTelescope`) is proved
    here in the form `hybridTelescope_pos`: for `q = hybridCount ≥ 1`,
    under the two weight hypotheses below, the CTA advantage is at most
    the sum of the adjacent-hybrid gaps. Two weakenings from the stated
    `hybridTelescope` def, both documented, neither silent:

    * `q ≥ 1`: the endpoint identification `H_q =` the `v1`
      distribution goes through the out-of-range fallback of
      `hybridTrace` plus marginalisation (total weight 1), which needs
      `q ≥ 1` — at `i = 0` the hybrid is *defined* to be the `v0`
      distribution, so the `q = 0` case would need the two experiments
      to agree when there are no secret puts. That is the probabilistic
      part of Lemma B.6 (distributions over low steps), still open —
      and without the validity hypothesis the unconditioned statement
      is false in general: an invalid choice with low-labelled
      differing values stored at a readable label is distinguishable
      (the adversary knows the low keys) while contributing no hybrid
      positions. So the `q = 0` case needs validity *and* the
      probabilistic B.6; it is not proved here.
    * The weight hypotheses (`hWout`, `hWin` in `hybridTelescope_pos`):
      the framework's `Dist` does not enforce that a distribution has
      total weight 1 — an arbitrary adversary/strategy may return any
      list of weighted outcomes — and marginalising a distribution
      (the `D0` run in the endpoint argument) genuinely needs total
      weight 1. The paper's games are over genuine distributions, so
      these hypotheses are the formal counterpart of that standing
      assumption; discharging them needs weight-preservation hypotheses
      on the cryptosystem's algorithms and on the strategy `S`, which
      the framework does not currently state.

    Fact (a) (`hybridGap_le_cpa`) is NOT proved here. Its precise
    obstruction is recorded at the end of this section: the proof
    needs Step 2 (run alignment — the two runs store the same sequence
    of keys and labels, so the wrapper's splice targets the same
    position in both runs), the codec length property (the wrapper's
    two messages must have equal length for `CPA_secure` to apply),
    and the granularity identification (the wrapper at position `i`
    distinguishes `H_i` from the next *put boundary*, not in general
    from `H_{i+1}`; the within-put gaps are 0, but the distributional
    identification is part of the argument). None of those is proved
    in this file yet. The `hybridGap_le_cpa` def in §17.4 stays as the
    record of the statement.)

    Plumbing proved here, all with `#print axioms` checked:
    `Frac` multiplication commutes/associates (as `=`), addition is
    monotone, `≈` gives `≤` both ways, `absDiff` is congruent under
    `≈`, the finite triangle inequality (`absDiff_chain_le_sum`),
    `Dist.bind` is associative with `pure` as a right unit, and the
    probability of a bind with a constant continuation marginalises
    (`prob_bind_const`). -/

/-- `List.map` respects pointwise equality on the list's elements
    (core Lean 4.10 has no `List.map_congr`). -/
theorem list_map_congr {α β : Type} {l : List α} {f g : α → β}
    (h : ∀ a ∈ l, f a = g a) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      show f a :: rest.map f = g a :: rest.map g
      rw [h a (List.mem_cons_self _ _),
        ih (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))]

/-- `List.bind` respects pointwise equality on the list's elements
    (core Lean 4.10 has no `List.bind_congr`). -/
theorem list_bind_congr {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.bind f = l.bind g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      show f a ++ rest.bind f = g a ++ rest.bind g
      rw [h a (List.mem_cons_self _ _),
        ih (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))]

/-- `List.range (n + 1) = List.range n ++ [n]` (core Lean 4.10 has no
    `List.range_succ`). -/
theorem list_range_succ (n : Nat) : List.range (n + 1) = List.range n ++ [n] := by
  have h : ∀ (n : Nat) (s : List Nat) (a : Nat),
      List.range.loop n (s ++ [a]) = List.range.loop n s ++ [a] := by
    intro n s a
    induction n generalizing s with
    | zero => rfl
    | succ k ih => exact ih (k :: s)
  show List.range.loop (n + 1) [] = List.range.loop n [] ++ [n]
  have h1 : List.range.loop (n + 1) [] = List.range.loop n [n] := rfl
  rw [h1, ← h n [] n]
  rfl

/-- Multiplication of fractions commutes (as an equality). -/
theorem Frac.mul_comm (a b : Frac) : Frac.mul a b = Frac.mul b a := by
  apply Frac.eq_of_num_den <;> simp [Frac.mul, Nat.mul_comm]

/-- Multiplication of fractions is associative (as an equality). -/
theorem Frac.mul_assoc (a b c : Frac) :
    Frac.mul (Frac.mul a b) c = Frac.mul a (Frac.mul b c) := by
  apply Frac.eq_of_num_den <;> simp [Frac.mul, Nat.mul_assoc]

/-- Addition of fractions is monotone in both arguments
    (cross-multiplication). -/
theorem Frac.add_le_add {a b c d : Frac} (hab : a ≤ b) (hcd : c ≤ d) :
    Frac.add a c ≤ Frac.add b d := by
  show (a.num * c.den + c.num * a.den) * (b.den * d.den) ≤
    (b.num * d.den + d.num * b.den) * (a.den * c.den)
  have h1 : (a.num * c.den) * (b.den * d.den) ≤
      (b.num * d.den) * (a.den * c.den) := by
    have h : a.num * b.den ≤ b.num * a.den := hab
    calc (a.num * c.den) * (b.den * d.den)
        = (a.num * b.den) * (c.den * d.den) := by ac_rfl
      _ ≤ (b.num * a.den) * (c.den * d.den) := Nat.mul_le_mul_right _ h
      _ = (b.num * d.den) * (a.den * c.den) := by ac_rfl
  have h2 : (c.num * a.den) * (b.den * d.den) ≤
      (d.num * b.den) * (a.den * c.den) := by
    have h : c.num * d.den ≤ d.num * c.den := hcd
    calc (c.num * a.den) * (b.den * d.den)
        = (c.num * d.den) * (a.den * b.den) := by ac_rfl
      _ ≤ (d.num * c.den) * (a.den * b.den) := Nat.mul_le_mul_right _ h
      _ = (d.num * b.den) * (a.den * c.den) := by ac_rfl
  calc (a.num * c.den + c.num * a.den) * (b.den * d.den)
      = (a.num * c.den) * (b.den * d.den) +
          (c.num * a.den) * (b.den * d.den) := Nat.add_mul _ _ _
    _ ≤ (b.num * d.den) * (a.den * c.den) +
          (d.num * b.den) * (a.den * c.den) := Nat.add_le_add h1 h2
    _ = (b.num * d.den + d.num * b.den) * (a.den * c.den) :=
        (Nat.add_mul _ _ _).symm

/-- `≤` follows from `≈` (cross-multiplication equality gives the
    inequality). -/
theorem Frac.le_of_equiv {a b : Frac} (h : a ≈ b) : a ≤ b := Nat.le_of_eq h

/-- `≈` follows from `≤` both ways (cross-multiplication). -/
theorem Frac.equiv_of_le_le {a b : Frac} (h1 : a ≤ b) (h2 : b ≤ a) :
    a ≈ b := Nat.le_antisymm h1 h2

/-- The absolute difference of a fraction from itself is `≈ 0`. -/
theorem Frac.absDiff_self_equiv_zero (a : Frac) :
    Frac.absDiff a a ≈ Frac.zero := by
  have hnum : (Frac.absDiff a a).num = 0 := by
    rw [Frac.absDiff_num, Nat.sub_self, Nat.add_zero]
  show (Frac.absDiff a a).num * Frac.zero.den =
    Frac.zero.num * (Frac.absDiff a a).den
  rw [hnum]
  simp [Frac.zero]

/-- The absolute difference of a fraction from itself is `≤ 0`. -/
theorem Frac.absDiff_self_le_zero (a : Frac) :
    Frac.absDiff a a ≤ Frac.zero :=
  Frac.le_of_equiv (Frac.absDiff_self_equiv_zero a)

/-- `absDiff` is congruent in its second argument under `≈` (via the
    triangle inequality and the fact that the absolute difference of
    `≈`-equal fractions is `≈ 0`). -/
theorem Frac.absDiff_congr_right {a b b' : Frac} (h : b ≈ b') :
    Frac.absDiff a b ≈ Frac.absDiff a b' := by
  have hbb : Frac.absDiff b' b ≈ Frac.zero := by
    have hnum : (Frac.absDiff b' b).num = 0 := by
      rw [Frac.absDiff_num,
        Nat.sub_eq_zero_of_le (Nat.le_of_eq h.symm),
        Nat.sub_eq_zero_of_le (Nat.le_of_eq h), Nat.add_zero]
    show (Frac.absDiff b' b).num * Frac.zero.den =
      Frac.zero.num * (Frac.absDiff b' b).den
    rw [hnum]
    simp [Frac.zero]
  have hbb' : Frac.absDiff b b' ≈ Frac.zero := by
    rw [Frac.absDiff_comm]
    exact hbb
  apply Frac.equiv_of_le_le
  · exact Frac.le_trans (Frac.absDiff_triangle a b' b)
      (Frac.le_trans (Frac.add_le_add (Frac.le_refl _) (Frac.le_of_equiv hbb))
        (by rw [Frac.add_zero]; exact Frac.le_refl _))
  · exact Frac.le_trans (Frac.absDiff_triangle a b b')
      (Frac.le_trans (Frac.add_le_add (Frac.le_refl _) (Frac.le_of_equiv hbb'))
        (by rw [Frac.add_zero]; exact Frac.le_refl _))

/-- The finite triangle inequality (telescoping): the absolute
    difference across a chain is at most the sum of the adjacent
    gaps. -/
theorem Frac.absDiff_chain_le_sum (p : Nat → Frac) (q : Nat) :
    Frac.absDiff (p 0) (p q) ≤
      Frac.sum ((List.range q).map fun i => Frac.absDiff (p i) (p (i + 1))) := by
  induction q with
  | zero =>
      simp only [List.range_zero, List.map_nil, Frac.sum_nil]
      exact Frac.absDiff_self_le_zero _
  | succ q ih =>
      have h1 : Frac.absDiff (p 0) (p (q + 1)) ≤
          Frac.add (Frac.absDiff (p 0) (p q))
            (Frac.absDiff (p q) (p (q + 1))) :=
        Frac.absDiff_triangle _ _ _
      have h2 : Frac.add (Frac.absDiff (p 0) (p q))
            (Frac.absDiff (p q) (p (q + 1))) ≤
          Frac.add (Frac.sum ((List.range q).map
              fun i => Frac.absDiff (p i) (p (i + 1))))
            (Frac.absDiff (p q) (p (q + 1))) :=
        Frac.add_le_add ih (Frac.le_refl _)
      have h3 : Frac.add (Frac.sum ((List.range q).map
              fun i => Frac.absDiff (p i) (p (i + 1))))
            (Frac.absDiff (p q) (p (q + 1))) =
          Frac.sum ((List.range (q + 1)).map
            fun i => Frac.absDiff (p i) (p (i + 1))) := by
        simp only [list_range_succ, List.map_append, Frac.sum_append,
          List.map_cons, List.map_nil, Frac.sum_cons, Frac.sum_nil,
          Frac.add_zero]
      rw [← h3]
      exact Frac.le_trans h1 h2

/-- Sums respect `≈` pointwise. -/
theorem Frac.sum_congr {α : Type} {l : List α} {f g : α → Frac}
    (h : ∀ a ∈ l, f a ≈ g a) : Frac.sum (l.map f) ≈ Frac.sum (l.map g) := by
  induction l with
  | nil => exact Frac.equiv_refl _
  | cons x xs ih =>
      show Frac.add (f x) (Frac.sum (xs.map f)) ≈
        Frac.add (g x) (Frac.sum (xs.map g))
      exact Frac.add_congr (h x (List.mem_cons_self _ _))
        (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- `Dist.bind` is associative (as an equality of distributions). -/
theorem Dist.bind_assoc {α β γ : Type} (d : Dist α) (f : α → Dist β)
    (g : β → Dist γ) :
    Dist.bind (Dist.bind d f) g = Dist.bind d (fun a => Dist.bind (f a) g) := by
  simp only [Dist.bind]
  rw [List.bind_assoc]
  apply list_bind_congr
  intro (a, w) _
  simp only [List.bind_map, List.map_bind, List.map_map, Function.comp_def,
    Frac.mul_assoc]

/-- `Dist.pure` is a right unit for `Dist.bind` (as an equality). -/
theorem Dist.bind_pure_right {α : Type} (d : Dist α) :
    Dist.bind d Dist.pure = d := by
  induction d with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨a, w⟩ := p
      show (Dist.pure a).map (fun (b, w') => (b, Frac.mul w w')) ++
        Dist.bind rest Dist.pure = (a, w) :: rest
      simp [Dist.pure, Frac.mul_one, ih]

/-- `Dist.bind` respects pointwise equality of the continuation on the
    distribution's support. -/
theorem Dist.bind_congr {α β : Type} {d : Dist α} {f g : α → Dist β}
    (h : ∀ a ∈ d.map Prod.fst, f a = g a) :
    Dist.bind d f = Dist.bind d g := by
  induction d with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨a, w⟩ := p
      show (f a).map (fun (b, w') => (b, Frac.mul w w')) ++ Dist.bind rest f =
        (g a).map (fun (b, w') => (b, Frac.mul w w')) ++ Dist.bind rest g
      rw [h a (List.mem_cons_self _ _),
        ih (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))]

/-- Probability of a bind respects `≈` of the continuation's
    probabilities, pointwise on the support. -/
theorem Dist.prob_bind_congr {α β : Type} {d : Dist α} {f g : α → Dist β}
    {p : β → Bool}
    (h : ∀ a ∈ d.map Prod.fst, Dist.prob (f a) p ≈ Dist.prob (g a) p) :
    Dist.prob (Dist.bind d f) p ≈ Dist.prob (Dist.bind d g) p := by
  exact Frac.equiv_trans (Dist.prob_bind d f p)
    (Frac.equiv_trans
      (Frac.sum_congr (fun (a, w) ha =>
        Frac.mul_congr (Frac.equiv_refl _) (h a (List.mem_map_of_mem Prod.fst ha))))
      (Frac.equiv_symm (Dist.prob_bind d g p)))

/-- The weighted sum with a constant second factor is the constant
    times the total weight. -/
theorem Dist.sum_mul_prob_const {α : Type} (d : Dist α) (X : Frac) :
    Frac.sum (d.map fun (_, w) => Frac.mul w X) ≈
      Frac.mul X (Dist.totalWeight d) := by
  calc Frac.sum (d.map fun (_, w) => Frac.mul w X)
      = Frac.sum ((d.map Prod.snd).map (Frac.mul X)) := by
        congr 1
        rw [List.map_map]
        apply list_map_congr
        intro (a, w) _
        exact Frac.mul_comm _ _
    _ ≈ Frac.mul X (Frac.sum (d.map Prod.snd)) :=
        Frac.sum_map_mul _ _
    _ = Frac.mul X (Dist.totalWeight d) := by rw [Dist.totalWeight_eq_sum]

/-- Probability of a bind with a constant continuation: marginalising
    out a total-weight-1 distribution. -/
theorem Dist.prob_bind_const {α β : Type} {d : Dist α} {E : Dist β}
    {p : β → Bool} (hd : Dist.totalWeight d ≈ Frac.one) :
    Dist.prob (Dist.bind d fun _ => E) p ≈ Dist.prob E p := by
  exact Frac.equiv_trans (Dist.prob_bind d _ p)
    (Frac.equiv_trans (Dist.sum_mul_prob_const d (Dist.prob E p))
      (Frac.equiv_trans (Frac.mul_congr (Frac.equiv_refl _) hd)
        (Frac.equiv_of_eq (Frac.mul_one _))))

/-! ##### §18.3 — The `nthHybridPosition` none-lemmas -/

/-- The `i`-th hybrid position does not exist when `i` is at least
    the total number of layers over all secret puts. -/
theorem nthHybridPositionGo_none {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey)
    (puts : List (Label × Val × Msg)) :
    ∀ {i : Nat},
      puts.foldr (fun (l, _, _) acc => (catKeys P l.C).length + acc) 0 ≤ i →
      nthHybridPositionGo cs P puts i = none := by
  induction puts with
  | nil => intro i _; rfl
  | cons p rest ih =>
      obtain ⟨l, k, c⟩ := p
      intro i h
      have h2 : (catKeys P l.C).length +
          rest.foldr (fun (l, _, _) acc => (catKeys P l.C).length + acc) 0 ≤ i := h
      show (if i < (catKeys P l.C).length then some (0, i + 1, l, k, c)
        else match nthHybridPositionGo cs P rest (i - (catKeys P l.C).length) with
          | none => none
          | some (p, layer, l', k', c') => some (p + 1, layer, l', k', c')) = none
      rw [if_neg (by omega : ¬ i < (catKeys P l.C).length), ih (by omega)]

/-- The total number of layers over the secret puts of a trace is at
    most the number of hybrid positions of the trace (layers per put
    are counted with multiplicity `1` per clause, and each put
    contributes its clause count). -/
theorem layers_le_hybridPositions {Msg : Type} (ell : Label)
    (R : List (RealInt Msg)) (P : Keystore PubKey PrivKey) :
    (secretPuts ell R).foldr (fun (l, _, _) acc => (catKeys P l.C).length + acc) 0 ≤
      hybridPositions ell R := by
  induction R with
  | nil => simp [secretPuts, hybridPositions]
  | cons i rest ih =>
      cases i with
      | skip => exact ih
      | putBits c l k =>
          by_cases hdec : impDec l.C ell.C = true
          · have e1 : secretPuts ell (RealInt.putBits c l k :: rest) =
                secretPuts ell rest := by
              simp only [secretPuts, List.filterMap_cons, hdec, if_true]
            have e2 : hybridPositions ell (RealInt.putBits c l k :: rest) =
                hybridPositions ell rest := by
              simp only [hybridPositions, List.foldr, hdec, if_true]
            rw [e1, e2]
            exact ih
          · have hdec' : impDec l.C ell.C = false := by
              cases h : impDec l.C ell.C with
              | true => exact absurd h hdec
              | false => rfl
            have e1 : secretPuts ell (RealInt.putBits c l k :: rest) =
                (l, k, c) :: secretPuts ell rest := by
              simp only [secretPuts, List.filterMap_cons, hdec', if_false]
            have e2 : hybridPositions ell (RealInt.putBits c l k :: rest) =
                hybridPositions ell rest + l.C.length := by
              simp only [hybridPositions, List.foldr, hdec', if_false]
            rw [e1, e2]
            show (catKeys P l.C).length +
                (secretPuts ell rest).foldr
                  (fun (l, _, _) acc => (catKeys P l.C).length + acc) 0 ≤
              hybridPositions ell rest + l.C.length
            exact Nat.le_trans (Nat.add_le_add (List.length_filterMap_le _ _) ih)
              (by omega)

/-- For a trace in the support of a CTA trace distribution, every
    hybrid index at or beyond `hybridCount` is out of range. -/
theorem nthHybridPosition_none_of_le {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n : Nat) (b : Bool)
    (Rd : Dist (List (RealInt Msg)))
    (hRd : Rd ∈ (ctaTraceDist (lioModel cs codec) P0 A ps j n b).map Prod.fst)
    (R : List (RealInt Msg)) (hR : R ∈ Rd.map Prod.fst)
    (P : Keystore PubKey PrivKey)
    {i : Nat} (h : hybridCount cs codec A P0 ps j n ≤ i) :
    nthHybridPosition cs P ((lioModel cs codec).authorityOf P0) R i = none := by
  show nthHybridPositionGo cs P
      (secretPuts ((lioModel cs codec).authorityOf P0) R) i = none
  apply nthHybridPositionGo_none
  exact Nat.le_trans (layers_le_hybridPositions _ _ _)
    (Nat.le_trans
      (hybridPositions_le_hybridCount cs codec A P0 ps j n b Rd hRd R hR) h)

/-- Out of range, the hybrid trace is the `v1`-run's trace. -/
theorem hybridTrace_of_none {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey) (ell : Label)
    (R0 R1 : List (RealInt Msg)) {i : Nat}
    (h : nthHybridPosition cs P ell R0 i = none) :
    hybridTrace cs P ell R0 R1 i = R1 := by
  show (match nthHybridPosition cs P ell R0 i with
    | none => R1
    | some (p, _, _, _, _) => hybridTraceGo ell R0 (secretPuts ell R1) 0 p []) = R1
  rw [h]

/-! ##### §18.4 — The endpoint: the last hybrid is the `v1` experiment -/

/-- Marginalising the `v0` side of a hybrid step: when the `i`-th
    hybrid position does not exist in any `v0` trace, the hybrid
    step distribution guesses exactly as the `v1` distribution does. -/
theorem hybridStepDist_prob {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey) (ell : Label)
    (D0 D1 : Dist (List (RealInt Msg))) (i : Nat)
    (A2 : List (RealInt Msg) → Dist Bool)
    (hW : Dist.totalWeight D0 ≈ Frac.one)
    (hnone : ∀ R0 ∈ D0.map Prod.fst,
      nthHybridPosition cs P ell R0 i = none) :
    Dist.prob (Dist.bind (hybridStepDist cs P ell D0 D1 i) A2) (fun b => b) ≈
      Dist.prob (Dist.bind D1 A2) (fun b => b) := by
  have step1 : Dist.bind (hybridStepDist cs P ell D0 D1 i) A2 =
      Dist.bind D0 (fun _ => Dist.bind D1 A2) := by
    show Dist.bind (Dist.bind D0 fun R0 => Dist.bind D1 fun R1 =>
        Dist.pure (hybridTrace cs P ell R0 R1 i)) A2 =
      Dist.bind D0 (fun _ => Dist.bind D1 A2)
    rw [Dist.bind_assoc]
    apply Dist.bind_congr
    intro R0 hR0
    have hR : ∀ R1, hybridTrace cs P ell R0 R1 i = R1 := fun R1 =>
      hybridTrace_of_none cs P ell R0 R1 (hnone R0 hR0)
    have inner : Dist.bind D1 (fun R1 => Dist.pure (hybridTrace cs P ell R0 R1 i)) = D1 := by
      calc Dist.bind D1 (fun R1 => Dist.pure (hybridTrace cs P ell R0 R1 i))
          = Dist.bind D1 Dist.pure :=
            Dist.bind_congr (fun R1 _ => by rw [hR R1])
        _ = D1 := Dist.bind_pure_right D1
    rw [inner]
  rw [step1]
  exact Dist.prob_bind_const hW

/-- The per-choice endpoint: for a fixed sampled keystore and
    adversary choice, with the hybrid index at or beyond
    `hybridCount`, the hybrid guess distribution agrees with the
    `v1` experiment's guess distribution. Needs the two weight
    hypotheses: the `v0` step distribution has total weight `≈ 1`,
    and each of its outcomes (a trace distribution) has total
    weight `≈ 1`. -/
theorem hybridGuess_inner_prob {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n : Nat)
    (P' : Keystore PubKey PrivKey)
    (hP' : P' ∈ ((lioModel cs codec).genKeystore ps n).map Prod.fst)
    (t : (lioModel cs codec).Term)
    (v0 v1 : (lioModel cs codec).LabeledValue)
    (S : (lioModel cs codec).Strategy)
    (A2 : List (RealInt Msg) → Dist Bool)
    (hc : (t, v0, v1, S, A2) ∈
      (A ((lioModel cs codec).pub ((lioModel cs codec).combine P0 P'))).map Prod.fst)
    {i : Nat} (hi : hybridCount cs codec A P0 ps j n ≤ i)
    (hWstep : Dist.totalWeight ((lioModel cs codec).step
        ((lioModel cs codec).combine P0 P')
        ((lioModel cs codec).startLabel ((lioModel cs codec).combine P0 P'))
        ((lioModel cs codec).authorityOf P0)
        ((lioModel cs codec).applyTerm t v0) S j) ≈ Frac.one)
    (hWRd : ∀ D0 ∈ ((lioModel cs codec).step
        ((lioModel cs codec).combine P0 P')
        ((lioModel cs codec).startLabel ((lioModel cs codec).combine P0 P'))
        ((lioModel cs codec).authorityOf P0)
        ((lioModel cs codec).applyTerm t v0) S j).map Prod.fst,
      Dist.totalWeight D0 ≈ Frac.one) :
    Dist.prob (Dist.bind ((lioModel cs codec).step
        ((lioModel cs codec).combine P0 P')
        ((lioModel cs codec).startLabel ((lioModel cs codec).combine P0 P'))
        ((lioModel cs codec).authorityOf P0)
        ((lioModel cs codec).applyTerm t v0) S j) fun D0 =>
      Dist.bind ((lioModel cs codec).step
        ((lioModel cs codec).combine P0 P')
        ((lioModel cs codec).startLabel ((lioModel cs codec).combine P0 P'))
        ((lioModel cs codec).authorityOf P0)
        ((lioModel cs codec).applyTerm t v1) S j) fun D1 =>
          Dist.bind (hybridStepDist cs ((lioModel cs codec).combine P0 P')
            ((lioModel cs codec).authorityOf P0) D0 D1 i) A2) (fun b => b)
    ≈ Dist.prob (Dist.bind ((lioModel cs codec).step
        ((lioModel cs codec).combine P0 P')
        ((lioModel cs codec).startLabel ((lioModel cs codec).combine P0 P'))
        ((lioModel cs codec).authorityOf P0)
        ((lioModel cs codec).applyTerm t v1) S j) fun D1 =>
          Dist.bind D1 A2) (fun b => b) := by
  have hnone : ∀ D0 ∈ ((lioModel cs codec).step
        ((lioModel cs codec).combine P0 P')
        ((lioModel cs codec).startLabel ((lioModel cs codec).combine P0 P'))
        ((lioModel cs codec).authorityOf P0)
        ((lioModel cs codec).applyTerm t v0) S j).map Prod.fst,
      ∀ R0 ∈ D0.map Prod.fst,
        nthHybridPosition cs ((lioModel cs codec).combine P0 P')
          ((lioModel cs codec).authorityOf P0) R0 i = none := by
    intro D0 hD0 R0 hR0
    have hD0' : D0 ∈ (ctaTraceDist (lioModel cs codec) P0 A ps j n false).map Prod.fst := by
      show D0 ∈ (Dist.bind ((lioModel cs codec).genKeystore ps n) fun P' =>
        Dist.bind (A ((lioModel cs codec).pub ((lioModel cs codec).combine P0 P')))
          fun (t, v0, _v1, S, _A2) =>
            (lioModel cs codec).step ((lioModel cs codec).combine P0 P')
              ((lioModel cs codec).startLabel ((lioModel cs codec).combine P0 P'))
              ((lioModel cs codec).authorityOf P0)
              ((lioModel cs codec).applyTerm t v0) S j).map Prod.fst
      rw [mem_bind_map_fst]
      exact ⟨P', hP', mem_bind_map_fst.mpr ⟨(t, v0, v1, S, A2), hc, hD0⟩⟩
    exact nthHybridPosition_none_of_le cs codec A P0 ps j n false D0 hD0' R0 hR0
      ((lioModel cs codec).combine P0 P') hi
  have hpoint : ∀ D0 ∈ ((lioModel cs codec).step
        ((lioModel cs codec).combine P0 P')
        ((lioModel cs codec).startLabel ((lioModel cs codec).combine P0 P'))
        ((lioModel cs codec).authorityOf P0)
        ((lioModel cs codec).applyTerm t v0) S j).map Prod.fst,
      Dist.prob (Dist.bind ((lioModel cs codec).step
        ((lioModel cs codec).combine P0 P')
        ((lioModel cs codec).startLabel ((lioModel cs codec).combine P0 P'))
        ((lioModel cs codec).authorityOf P0)
        ((lioModel cs codec).applyTerm t v1) S j) fun D1 =>
          Dist.bind (hybridStepDist cs ((lioModel cs codec).combine P0 P')
            ((lioModel cs codec).authorityOf P0) D0 D1 i) A2) (fun b => b)
      ≈ Dist.prob (Dist.bind ((lioModel cs codec).step
        ((lioModel cs codec).combine P0 P')
        ((lioModel cs codec).startLabel ((lioModel cs codec).combine P0 P'))
        ((lioModel cs codec).authorityOf P0)
        ((lioModel cs codec).applyTerm t v1) S j) fun D1 =>
          Dist.bind D1 A2) (fun b => b) := by
    intro D0 hD0
    apply Dist.prob_bind_congr
    intro D1 _
    exact hybridStepDist_prob cs ((lioModel cs codec).combine P0 P')
      ((lioModel cs codec).authorityOf P0) D0 D1 i A2 (hWRd D0 hD0) (hnone D0 hD0)
  exact Frac.equiv_trans (Dist.prob_bind_congr hpoint) (Dist.prob_bind_const hWstep)

/-- The endpoint identity: at index `q = hybridCount ≥ 1` the hybrid
    guess distribution is the `v1` experiment's guess distribution.
    Needs the two weight hypotheses, quantified over every sampled
    keystore and adversary choice. -/
theorem hybridGuessDist_last_prob {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n : Nat)
    (hq : 1 ≤ hybridCount cs codec A P0 ps j n)
    (hWstep : ∀ P' ∈ ((lioModel cs codec).genKeystore ps n).map Prod.fst,
      ∀ (t : (lioModel cs codec).Term) (v0 v1 : (lioModel cs codec).LabeledValue)
        (S : (lioModel cs codec).Strategy) (A2 : List (RealInt Msg) → Dist Bool),
        (t, v0, v1, S, A2) ∈
          (A ((lioModel cs codec).pub ((lioModel cs codec).combine P0 P'))).map Prod.fst →
        Dist.totalWeight ((lioModel cs codec).step
          ((lioModel cs codec).combine P0 P')
          ((lioModel cs codec).startLabel ((lioModel cs codec).combine P0 P'))
          ((lioModel cs codec).authorityOf P0)
          ((lioModel cs codec).applyTerm t v0) S j) ≈ Frac.one)
    (hWRd : ∀ P' ∈ ((lioModel cs codec).genKeystore ps n).map Prod.fst,
      ∀ (t : (lioModel cs codec).Term) (v0 v1 : (lioModel cs codec).LabeledValue)
        (S : (lioModel cs codec).Strategy) (A2 : List (RealInt Msg) → Dist Bool),
        (t, v0, v1, S, A2) ∈
          (A ((lioModel cs codec).pub ((lioModel cs codec).combine P0 P'))).map Prod.fst →
        ∀ D0 ∈ ((lioModel cs codec).step
          ((lioModel cs codec).combine P0 P')
          ((lioModel cs codec).startLabel ((lioModel cs codec).combine P0 P'))
          ((lioModel cs codec).authorityOf P0)
          ((lioModel cs codec).applyTerm t v0) S j).map Prod.fst,
          Dist.totalWeight D0 ≈ Frac.one) :
    Dist.prob (hybridGuessDist cs codec A P0 ps j n (hybridCount cs codec A P0 ps j n))
      (fun b => b)
    ≈ Dist.prob (ctaExperiment (lioModel cs codec) P0 A ps j n true) (fun b => b) := by
  have hq0 : hybridCount cs codec A P0 ps j n ≠ 0 := by omega
  simp only [hybridGuessDist, ctaExperiment, if_neg hq0, eq_self_iff_true, if_true]
  apply Dist.prob_bind_congr
  intro P' hP'
  apply Dist.prob_bind_congr
  intro c hc
  obtain ⟨t, v0, v1, S, A2⟩ := c
  exact hybridGuess_inner_prob cs codec A P0 ps j n P' hP' t v0 v1 S A2 hc
    (Nat.le_refl _) (hWstep P' hP' t v0 v1 S A2 hc) (hWRd P' hP' t v0 v1 S A2 hc)

/-- The hybrid telescope, for `q = hybridCount ≥ 1`: the CTA
    advantage is at most the sum of the adjacent-hybrid gaps.
    This is the `q ≥ 1` case of `hybridTelescope`. The `q = 0`
    case is NOT covered: at `i = 0` the hybrid is *defined* to be
    the `v0` distribution, so the telescope would need the two
    experiments to agree when there are no secret puts — that is
    the probabilistic part of Lemma B.6, still open. The two
    weight hypotheses are the formal counterpart of the paper's
    standing assumption that the games are over genuine
    distributions: the `v0` step distribution has total weight
    `≈ 1`, and each of its outcomes (a trace distribution) has
    total weight `≈ 1`. -/
theorem hybridTelescope_pos {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n : Nat)
    (hq : 1 ≤ hybridCount cs codec A P0 ps j n)
    (hWstep : ∀ P' ∈ ((lioModel cs codec).genKeystore ps n).map Prod.fst,
      ∀ (t : (lioModel cs codec).Term) (v0 v1 : (lioModel cs codec).LabeledValue)
        (S : (lioModel cs codec).Strategy) (A2 : List (RealInt Msg) → Dist Bool),
        (t, v0, v1, S, A2) ∈
          (A ((lioModel cs codec).pub ((lioModel cs codec).combine P0 P'))).map Prod.fst →
        Dist.totalWeight ((lioModel cs codec).step
          ((lioModel cs codec).combine P0 P')
          ((lioModel cs codec).startLabel ((lioModel cs codec).combine P0 P'))
          ((lioModel cs codec).authorityOf P0)
          ((lioModel cs codec).applyTerm t v0) S j) ≈ Frac.one)
    (hWRd : ∀ P' ∈ ((lioModel cs codec).genKeystore ps n).map Prod.fst,
      ∀ (t : (lioModel cs codec).Term) (v0 v1 : (lioModel cs codec).LabeledValue)
        (S : (lioModel cs codec).Strategy) (A2 : List (RealInt Msg) → Dist Bool),
        (t, v0, v1, S, A2) ∈
          (A ((lioModel cs codec).pub ((lioModel cs codec).combine P0 P'))).map Prod.fst →
        ∀ D0 ∈ ((lioModel cs codec).step
          ((lioModel cs codec).combine P0 P')
          ((lioModel cs codec).startLabel ((lioModel cs codec).combine P0 P'))
          ((lioModel cs codec).authorityOf P0)
          ((lioModel cs codec).applyTerm t v0) S j).map Prod.fst,
          Dist.totalWeight D0 ≈ Frac.one) :
    ctaAdvantage (lioModel cs codec) P0 A ps j n ≤
      Frac.sum ((List.range (hybridCount cs codec A P0 ps j n)).map
        fun i => hybridGap cs codec A P0 ps j n i) := by
  have hchain := Frac.absDiff_chain_le_sum
    (fun i => Dist.prob (hybridGuessDist cs codec A P0 ps j n i) (fun b => b))
    (hybridCount cs codec A P0 ps j n)
  have hlast := hybridGuessDist_last_prob cs codec A P0 ps j n hq hWstep hWRd
  show Frac.absDiff
      (Dist.prob (ctaExperiment (lioModel cs codec) P0 A ps j n false) (fun b => b))
      (Dist.prob (ctaExperiment (lioModel cs codec) P0 A ps j n true) (fun b => b))
    ≤ Frac.sum ((List.range (hybridCount cs codec A P0 ps j n)).map
        fun i => hybridGap cs codec A P0 ps j n i)
  exact Frac.le_trans
    (Frac.le_of_equiv (Frac.equiv_symm (Frac.absDiff_congr_right hlast)))
    hchain
