import Typing
import Sym

/-! # Why Theorem 5.3 needs IND-CCA2, not IND-CPA: a small attack

The dissertation states Theorem 12 (CTA security) for an IND-CPA
scheme.  This file runs a three-line Clio program in the store model of
`Store.lean` against a scheme that is IND-CPA but not IND-CCA2, and
checks by kernel evaluation that the adversary learns the secret with
probability 1.  Changing only what the scheme's decryption does on a
ciphertext that encryption never produces brings the advantage to 0.

## Why decryption matters

The adversary controls the store and may write arbitrary bits.  The
label of an entry is stored in the clear, and a label with trivial
integrity carries no signature.  So when a program fetches at a label
with protected confidentiality and trivial integrity, the store
decrypts, with the protected key, a ciphertext the adversary chose.
IND-CPA says nothing about what decryption returns on such a
ciphertext; IND-CCA2 says it reveals nothing.

## The scheme

`scheme leaky` is the symbolic scheme of `Sym.lean`, with keys
`(pk, sk) = (i, i + 10)`, plus two quirks:

* (D) decrypting the special ciphertext `probe vk` returns the private
  key, packaged as a well-formed payload for key `vk`.  This is the
  textbook IND-CPA-but-not-IND-CCA2 scheme.  It is switched off in
  `scheme false`.
* (E) encrypting a payload that contains the private key of the
  encryption key itself outputs the payload in the clear.  This is the
  simplest way for a leaked key to reach the adversary.  It is present
  in both schemes, and `clear m` decrypts to `m`, so both schemes are
  correct.

Both quirks keep the scheme IND-CPA in the usual computational
reading: the CPA game has no decryption oracle, so (D) never fires,
and (E) fires only on a message containing the private key, which a
CPA adversary cannot produce except by guessing the key.  (The toy has
two keys, so this is a modelling stance, as for every symbolic scheme
in this development; the claim is the standard textbook argument and
is not proved here.)  With (D) switched off, decryption never yields a
private key, so a program never holds one and (E) never fires on
anything it stores.

## The program

```
λ s. store k s;                      -- save the secret input
     x ← fetch k2 ⟨"" : lf⟩;          -- read a record at label lf
     store k3 x                       -- copy it to another key
```

`s` is labeled `lh` (readable by `p` only); `lf` has the same
confidentiality `p`, trivial integrity.  The program passes the
type checker of `Typing` (`prog_WT`) and never unlabels anything: it
copies a `p`-confidential record from one key to another, which IFC
allows.

## The attack

1. Before the fetch, the adversary writes `probe k2` at `k2` with label
   `lf`.
2. The fetch decrypts it with the private key of the category `{p}`
   (unwrapped from the category's store entry).  With (D) the result
   is that private key, as a payload for `k2` of the expected type;
   `lf` has no integrity categories, so no signature is checked, and
   the stored label equals `lf`, so FetchValid's `l ⊑ ld` holds.
3. `store k3 x` encrypts the key under the public key of `{p}`; by (E)
   the store now holds the private key of `{p}` in the clear at `k3`.
4. The guesser reads it and decrypts the secret stored at `k`.

## What is checked

* `prog_WT`: the program passes the type checker of Theorem 5.3.
* `attack_wins`: with `scheme true` the CTA advantage is 1.
* `attack_fails`: with `scheme false` the same adversary has
  advantage 0.  `attack_fails_reaches`: there, the run still performs
  the final store; the fetch just returns the default.
* `leaky_not_cca`, `fixed_cca_zero`: the same probe, asked of the
  IND-CCA2 game's decryption oracle (`CCA.ccaExperiment`), wins it
  with probability 1 against `scheme true` and never against
  `scheme false`.  So `scheme true` is not IND-CCA2, and
  `Store.cta_le_cca` (which bounds the CTA advantage by IND-CCA2 and
  EUF-CMA advantages) says nothing about it; the attack is exactly the gap between CPA and CCA2. -/

namespace CpaVsCca
open Store

/-- Symbolic messages: payloads, bundles, ciphertexts under a public
    key, the adversary's probe for key `vk`, cleartext output of (E);
    encoded private keys and encoded category-key entries (`wnil` /
    `wcons` list the wrapped keys of an entry). -/
inductive M where
  | pay : Val × Val × Nat → M
  | bun : M → List Nat → M
  | ct : Nat → M → M
  | probe : Val → M
  | clear : M → M
  | key : Nat → M
  | wnil : M
  | wcons : Principal → M → M → M
  | ck : Clause → Nat → M → M
  | junk : M
  deriving DecidableEq

/-- How a private key `sk` is written as a value. -/
def keyVal (sk : Nat) : Val := .str ("sk" ++ toString sk)

/-- Does the payload inside `m` hold the private key `sk`? -/
def holdsKey (sk : Nat) : M → Bool
  | .bun (.pay (v, _, _)) _ => v == keyVal sk
  | _ => false

/-- The scheme; `leaky = true` turns on quirk (D).  Key pairs are
    `(i, i + 10)`, generated uniformly for `i ∈ {0, 1}`.  A ciphertext
    `ct pk m` opens only with `pk + 10`; a signature is the signing
    key, checked against `pk + 10`. -/
def scheme (leaky : Bool) : Cryptosystem M M Nat Nat Nat where
  gen := fun _ => [((0, 10), ⟨1, 2, by decide⟩), ((1, 11), ⟨1, 2, by decide⟩)]
  enc := fun pk m =>
    -- (E): a payload holding this key's private key goes out in the clear.
    if holdsKey (pk + 10) m then Dist.pure (.clear m) else Dist.pure (.ct pk m)
  dec := fun sk c => match c with
    | .ct pk m => if pk + 10 = sk then m else .junk
    -- (D): the probe decrypts to the private key, as a payload for `vk`.
    | .probe vk => if leaky then .bun (.pay (keyVal sk, vk, 0)) [] else .junk
    | .clear m => m
    | _ => .junk
  sign := fun sk _ => Dist.pure sk
  verify := fun pk _ s => s == pk + 10
  len := fun _ => 0

def codec : Codec M Nat where
  encode := .pay
  decode := fun m => match m with | .pay x => some x | _ => none
  decode_encode := fun _ => rfl
  bundle := fun m ss => .bun m ss
  unbundle := fun m => match m with | .bun m ss => some (m, ss) | _ => none
  unbundle_bundle := fun _ _ => rfl

/-- The wrapped keys of a category-key entry as one message. -/
def encWs : List (Principal × M) → M
  | [] => .wnil
  | (p, w) :: rest => .wcons p w (encWs rest)

theorem encWs_inj : ∀ a b : List (Principal × M), encWs a = encWs b → a = b
  | [], [], _ => rfl
  | [], (_, _) :: _, h => by cases h
  | (_, _) :: _, [], h => by cases h
  | (p, w) :: a, (q, x) :: b, h => by
      simp only [encWs, M.wcons.injEq] at h
      obtain ⟨rfl, rfl, h⟩ := h
      rw [encWs_inj a b h]

/-- Private keys and category-key entries as messages. -/
def kc : KCodec M Nat Nat where
  encSK := .key
  decSK := fun m => match m with | .key k => some k | _ => none
  decSK_encSK := fun _ => rfl
  encCK := fun x => .ck x.1 x.2.1 (encWs x.2.2)
  encCK_inj := fun a b h => by
    obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b
    simp only [M.ck.injEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    rw [encWs_inj a3 b3 h]

/-- The adversary principal `a` and its key pair. -/
def P0 : Keystore Nat Nat := [("a", (7, some 17))]
/-- The secret's label: confidentiality `p` (as `Store.Regress.lh`). -/
def lh : Label := ⟨[["p"]], [["a"], ["p"]], [["a"], ["p"]]⟩
/-- The fetch label: confidentiality `p`, trivial integrity. -/
def lf : Label := ⟨[["p"]], [], [["a"]]⟩
def k : Val := .str "k"
def k2 : Val := .str "k2"
def k3 : Val := .str "k3"

/-- `λ s. store k s; x ← fetch k2 ⟨"" : lf⟩; store k3 x`. -/
def prog : Term :=
  .lam (.bind (.store (.val k) (.var 0))
    (.lam (.bind (.fetch (.val k2) (.val (.labeled (.str "") lf)))
      (.lam (.store (.val k3) (.var 0))))))

/-- The program passes `Typing`'s checker at the type of a secret bit. -/
theorem prog_WT : Typing.WT Typing.Demo.AB Typing.Demo.la 3 0 (.labeled .bool lh) prog = true := by
  decide

/-- Step 1: at the first step, write the probe at `k2` with label `lf`. -/
def plant (_ : List (Principal × Nat)) (h : Hist M Nat Nat) : Dist (Hist M Nat Nat) :=
  Dist.pure (if h.isEmpty then [.putBits (.probe k2) lf k2] else [])

/-- The private key found in the clear at `k3`, if any. -/
def leakedKey (h : Hist M Nat Nat) : Option Nat :=
  match storeOf h k3 with
  | some (.clear (.bun (.pay (.str s, _, _)) _), _) =>
      [10, 11].find? fun sk => s == "sk" ++ toString sk
  | _ => none

/-- Step 4: decrypt the entry at `k` with the leaked key and output the
    secret bit (`false` if anything fails). -/
def guess (_ : List (Principal × Nat)) (h : Hist M Nat Nat) : Dist Bool :=
  Dist.pure <| match leakedKey h, storeOf h k with
    | some sk, some (c, _) =>
        match (scheme true).dec sk c with
        | .bun (.pay (.bool b, _, _)) _ => b
        | _ => false
    | _, _ => false

/-- The CTA adversary: the program, secrets `false`/`true` at `lh`,
    the probe strategy and the guesser. -/
def attacker (G : List (Principal × Nat) → Hist M Nat Nat → Dist Bool) :
    Adversary M Nat Nat Nat :=
  fun _ => Dist.pure (prog, (.bool false, lh), (.bool true, lh), plant, G)

/-- Did the run perform the final store at `k3`? -/
def reached (_ : List (Principal × Nat)) (h : Hist M Nat Nat) : Dist Bool :=
  Dist.pure (storeOf h k3).isSome

/-- Low steps and fuel for the runs below. -/
abbrev J := 12
abbrev F := 4

/-! ## The CPA-only scheme: advantage 1 -/

set_option maxHeartbeats 0 in
/-- Secret `false`: the guess is never `true`. -/
theorem leaky_b0 :
    Dist.prob (ctaExp (scheme true) kc codec P0 (attacker guess) ["p"] J F 0 false) id
      = Frac.zero := by kernel_rfl

set_option maxHeartbeats 0 in
/-- Secret `true`: the guess is never `false`. -/
theorem leaky_b1 :
    Dist.prob (ctaExp (scheme true) kc codec P0 (attacker guess) ["p"] J F 0 true) (!·)
      = Frac.zero := by kernel_rfl

/-- **The attack wins**: CTA advantage 1 against the IND-CPA scheme. -/
theorem attack_wins :
    ctaAdv (scheme true) kc codec P0 (attacker guess) ["p"] J F 0 ≈ Frac.one := by
  unfold ctaAdv; rw [leaky_b0]
  show Frac.num _ * Frac.den _ = Frac.num _ * Frac.den _
  kernel_rfl

/-! ## Decryption of crafted ciphertexts fixed: advantage 0 -/

set_option maxHeartbeats 0 in
theorem fixed_b0 :
    Dist.prob (ctaExp (scheme false) kc codec P0 (attacker guess) ["p"] J F 0 false) id
      = Frac.zero := by kernel_rfl

set_option maxHeartbeats 0 in
theorem fixed_b1 :
    Dist.prob (ctaExp (scheme false) kc codec P0 (attacker guess) ["p"] J F 0 true) id
      = Frac.zero := by kernel_rfl

/-- **The attack fails** once decryption of the probe returns junk. -/
theorem attack_fails :
    ctaAdv (scheme false) kc codec P0 (attacker guess) ["p"] J F 0 = Frac.zero := by
  unfold ctaAdv; rw [fixed_b0, fixed_b1]; rfl

set_option maxHeartbeats 0 in
/-- Not vacuous: with the fixed scheme the run still reaches the final
    store at `k3` with probability 1 (the fetch returns the default). -/
theorem attack_fails_reaches (b : Bool) :
    Dist.prob (ctaExp (scheme false) kc codec P0 (attacker reached) ["p"] J F 0 b) (!·)
      = Frac.zero := by
  cases b <;> kernel_rfl

/-! ## The same probe in the IND-CCA2 game -/

/-- Ask the decryption oracle for the probe; read the key off the
    answer; then decrypt the challenge with it. -/
def ccaProbe : CCA.CCAAdversary M M Nat 1 0 := fun _ =>
  Dist.pure (Sum.inr (.probe k, fun r => Dist.pure
    (codec.encode (.bool false, k, 1), codec.encode (.bool true, k, 1), fun c =>
      Dist.pure (match r with
        | some (.bun (.pay (.str s, _, _)) _) =>
            match [10, 11].find? (fun sk => s == "sk" ++ toString sk) with
            | some sk => match (scheme true).dec sk c with
                | .pay (.bool b, _, _) => b
                | _ => false
            | none => false
        | _ => false))))

set_option maxHeartbeats 0 in
/-- `scheme true` is not IND-CCA2: the probe wins with advantage 1. -/
theorem leaky_not_cca : CCA.ccaAdvantage (scheme true) ccaProbe 0 ≈ Frac.one := by
  show Frac.num _ * Frac.den _ = Frac.num _ * Frac.den _
  kernel_rfl

set_option maxHeartbeats 0 in
/-- Against `scheme false` the same adversary has advantage 0. -/
theorem fixed_cca_zero : CCA.ccaAdvantage (scheme false) ccaProbe 0 = Frac.zero := by
  kernel_rfl

end CpaVsCca

#print axioms CpaVsCca.prog_WT
#print axioms CpaVsCca.attack_wins
#print axioms CpaVsCca.attack_fails
#print axioms CpaVsCca.attack_fails_reaches
#print axioms CpaVsCca.leaky_not_cca
#print axioms CpaVsCca.fixed_cca_zero
