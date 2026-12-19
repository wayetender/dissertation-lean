import Typing
import ForgeryThm
import Sym

/-! # The two changes to `fetch_ck` / `create_ck` are needed: two attacks

`Store.lean` departs from the pseudo-code of dissertation App. C.1.7 in
two places:

* (i) `fetch_ck` unwraps the category private key with the first member
  key *in keystore order, adversary principals first*, where the
  pseudo-code takes any member `i` with `sk_i ≠ ⊥`;
* (ii) the signature of a category-key entry covers `(cl, pk, ws)`,
  where the pseudo-code signs `(pk, ws)`.

This file runs the store model with either change undone and checks, by
kernel evaluation against a symbolic scheme whose signatures bind the
signed message, that each variant is broken and that the same adversary
has advantage 0 against the runtime of `Store.lean`.

## The variants

`ctaExpV hf g` and `lfRunV hf g` are `Store.ctaExp` and `Forgery.lfRun`
with two parameters (`ctaExpV_real`, `lfRunV_real`: at `false`, `id`
they are the experiments of `Store.lean` and `Forgery.lean`):

* `hf = true`: `fetch_ck` unwraps with the first member key in the
  order *honest principals first* (`fetchV`): a legal resolution of the
  pseudo-code's "any `i` with `sk_i ≠ ⊥`";
* `g`: principal signatures on category-key entries are made and
  verified on `g (cl, pk, ws)` (`hSig`, `fetchV`).  `noClause` erases
  the category, so the signature covers `(pk, ws)` only.

## (i) Honest-first unwrap breaks confidentiality (Theorem 5.3)

The adversary `a` is a member of the category `{p ∨ a}`.  The program

```
λ s. store k s;                  -- s : ⟨bool : {p}⟩, the secret
     x ← fetch k ⟨false : la⟩;   -- read k at a's label
     store k2 x                  -- copy the record to k2
```

passes the type checker (`prog_WT`): the fetch at `la` of an entry
stored at `{p}` fails FetchValid's `l ⊑ ld` and yields the default.

1. After the first store the history holds the entry of the protected
   category `{p}`: its public key and the private key wrapped to `p`.
   The adversary registers that public key and that wrapped key as the
   entry of `{p ∨ a}`, signed by `a` itself, a member, over the full
   `(cl, pk, ws)`; and it puts the secret's ciphertext back at `k` with
   the confidentiality label `{p ∨ a}`.
2. The fetch at `la` accepts the label (`{p ∨ a} ⊑ {a}`).  With
   honest-first unwrap the runtime opens the entry of `{p ∨ a}` with
   `p`'s key and obtains the private key of `{p}`: it decrypts the
   secret and returns it labeled `la`.
3. `store k2 x` encrypts it under the key of `{a}`, which the adversary
   unwraps with its own key.

`unwrap_attack_wins`: CTA advantage 1 for `hf = true`, `g = id`; the
signature covers the category, so (ii) does not prevent this.
`unwrap_attack_fails`: advantage 0 against `Store.ctaExp`, whose
`fetch_ck` unwraps the entry of `{p ∨ a}` with `a`'s key and finds no
wrapping for `a`; the run still reaches the final store
(`unwrap_attack_reaches`).

## (ii) A signature on `(pk, ws)` breaks integrity (Theorem 5.4)

Let `q` be a principal whose keys the node does not hold.

1. Phase 1 (authority `p`) stores `⟨true : l1⟩`, of integrity
   `{p ∨ q}`; the runtime creates the key of the category `{p ∨ q}`,
   wrapped to `p` and signed by `p`.
2. Phase 2: the adversary appends the same `(pk, ws)` and signature as
   the entry of the category `{p}`, and puts the stored bitstring back
   with integrity `{p}`.

With signatures on `(pk, ws)` the entry verifies for `{p}`, and the
payload, signed under `{p ∨ q}` only, is a valid entry of
`p`-integrity: `replay_attack_wins`, winning probability 1 in the
experiment of Theorem 5.4 for `hf = false`, `g = noClause`, with
freshness over the signed payload.  Against `Forgery.lfRun` the
probability is 0 (`replay_attack_fails`).  Unwrap order plays no role
here, and the signature plays none in (i): each change is needed on its
own, (i) for Theorem 5.3 and (ii) for Theorem 5.4. -/

namespace KeyRegAttack
open Store Forgery

/-! ## The variant runtime -/

section Variant
variable {Msg Sig PK SK : Type}

/-- `Store.fetchWith` with principal signatures verified on `g` of the
    signed part. -/
def fetchV (g : Msg → Msg) (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK)
    (D : Keystore PK SK) (pv : PubView PK) (h : Hist Msg Sig PK) (cl : Clause) :
    Option (Tok PK SK) :=
  match lastCK h cl with
  | some (c, pk, ws, some s) =>
      match D.find? (fun e => e.2.2.isSome && cl.contains e.1) with
      | some (p, (_, some skp)) =>
          match ws.lookup p with
          | some w =>
              match kc.decSK (cs.dec skp w) with
              | some sk =>
                  if verifies cs pv cl (g (kc.encCK (c, pk, ws))) s then some (pk, .inl sk)
                  else none
              | none => none
          | none => none
      | _ => none
  | _ => none

/-- The variant policy: unwrap in the order honest-first (`hf`) or
    adversary-first; signatures verified on `g` of the signed part. -/
def ksV (hf : Bool) (g : Msg → Msg) (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK)
    (P0 P' : Keystore PK SK) : KS Msg Sig PK SK where
  fetch := fun _ h cl =>
    fetchV g cs kc (if hf then P' ++ P0 else P0 ++ P') (pubView (P0 ++ P')) h cl
  ok := fun _ => .ret true

/-- The real key module, with principal signatures made on `g` of the
    message. -/
def hSig (g : Msg → Msg) (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK) (n : Nat)
    (P : Keystore PK SK) : GP.Handler (KQ Msg Sig PK) (KR Msg Sig PK) (Tbl PK SK)
  | .psign p m, T => hReal cs kc n P (.psign p (g m)) T
  | q, T => hReal cs kc n P q T

theorem fetchV_id (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK) :
    fetchV id cs kc = fetchWith cs kc := rfl

theorem ksV_real (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK)
    (P0 P' : Keystore PK SK) : ksV false id cs kc P0 P' = ksReal cs kc (P0 ++ P') := rfl

theorem hSig_id (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK) (n : Nat)
    (P : Keystore PK SK) : hSig id cs kc n P = hReal cs kc n P := by
  funext q T; cases q <;> rfl

/-- `Store.ctaExp` for the variant runtime. -/
def ctaExpV (hf : Bool) (g : Msg → Msg) (cs : Cryptosystem Msg Msg Sig PK SK)
    (kc : KCodec Msg PK SK) (codec : Codec Msg Sig) (P0 : Keystore PK SK)
    (A : Adversary Msg Sig PK SK) (ps : List Principal) (j fuel n : Nat) (b : Bool) : Dist Bool :=
  Dist.bind (genKeystoreOf cs ps n) fun P' =>
    Dist.bind (A ((P0 ++ P').map fun e => e.2.1)) fun ch =>
      Dist.bind (GP.run (hSig g cs kc n (P0 ++ P'))
          (stepJ (ksV hf g cs kc P0 P') cs kc codec (pubView (P0 ++ P')) (authorityLabel P0)
            (ch.2.2.2.1 (advSKs P0)) fuel j
            (initCfg (P0 ++ P') ch.1 (if b then ch.2.2.1 else ch.2.1))) [])
        fun r => ch.2.2.2.2 (advSKs P0) r.1.hist

/-- The CTA advantage against the variant runtime. -/
def ctaAdvV (hf : Bool) (g : Msg → Msg) (cs : Cryptosystem Msg Msg Sig PK SK)
    (kc : KCodec Msg PK SK) (codec : Codec Msg Sig) (P0 : Keystore PK SK)
    (A : Adversary Msg Sig PK SK) (ps : List Principal) (j fuel n : Nat) : Frac :=
  Frac.absDiff (Dist.prob (ctaExpV hf g cs kc codec P0 A ps j fuel n false) id)
    (Dist.prob (ctaExpV hf g cs kc codec P0 A ps j fuel n true) id)

/-- With adversary-first unwrap and signatures on the whole signed
    part, the variant experiment is `Store.ctaExp`. -/
theorem ctaExpV_real (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK)
    (codec : Codec Msg Sig) (P0 : Keystore PK SK) (A : Adversary Msg Sig PK SK)
    (ps : List Principal) (j fuel n : Nat) (b : Bool) :
    ctaExpV false id cs kc codec P0 A ps j fuel n b = ctaExp cs kc codec P0 A ps j fuel n b := by
  simp only [ctaExpV, ctaExp, hSig_id, ksV_real]

/-- `Forgery.lfRun` for the variant runtime. -/
def lfRunV (hf : Bool) (g : Msg → Msg) (cs : Cryptosystem Msg Msg Sig PK SK)
    (kc : KCodec Msg PK SK) (codec : Codec Msg Sig) (n : Nat) (P0 : Keystore PK SK)
    (A : LFAdversary Msg Sig PK SK) (p : Principal) (j j' fuel : Nat) :
    Dist (Keystore PK SK × Out Msg Sig PK × Tbl PK SK) :=
  Dist.bind (genKeystoreOf cs [p] n) fun P' =>
    Dist.bind (A ((P0 ++ P').map fun e => e.2.1)) fun a =>
      Dist.bind (GP.run (hSig g cs kc n (P0 ++ P'))
        (lfTree (ksV hf g cs kc P0 P') cs kc codec (pubView (P0 ++ P')) P0 P' a j j' fuel) [])
        fun r => Dist.pure (P', r)

/-- The winning probability of Theorem 5.4's experiment (`lfWinP`:
    a valid entry of `p`-integrity whose payload phase 1 never signed
    under that clause) against the variant runtime. -/
def lfAdvV (hf : Bool) (g : Msg → Msg) (cs : Cryptosystem Msg Msg Sig PK SK)
    (kc : KCodec Msg PK SK) (codec : Codec Msg Sig) (n : Nat) (P0 : Keystore PK SK)
    (A : LFAdversary Msg Sig PK SK) (p : Principal) (j j' fuel : Nat) : Frac :=
  Dist.prob (lfRunV hf g cs kc codec n P0 A p j j' fuel) fun r =>
    lfWinP (ksV hf g cs kc P0 r.1) cs codec (fun _ m => m) p r.2.1

/-- With adversary-first unwrap and signatures on the whole signed
    part, the variant experiment is that of Theorem 5.4. -/
theorem lfAdvV_real (cs : Cryptosystem Msg Msg Sig PK SK) (kc : KCodec Msg PK SK)
    (codec : Codec Msg Sig) (n : Nat) (P0 : Keystore PK SK) (A : LFAdversary Msg Sig PK SK)
    (p : Principal) (j j' fuel : Nat) :
    lfAdvV false id cs kc codec n P0 A p j j' fuel = lfAdvP cs kc codec n P0 A p j j' fuel := by
  simp only [lfAdvV, lfRunV, lfAdvP, lfRun, hSig_id, ksV_real]; rfl

end Variant

/-! ## A symbolic scheme with message-binding signatures -/

/-- Symbolic messages: payloads, bundles, ciphertexts under a public
    key, encoded private keys, signatures (signing key and message),
    lists (`nil` / `cons`), wrapped keys and encoded category-key
    entries. -/
inductive M where
  | pay : Val × Val × Nat → M
  | bun : M → M → M
  | ct : Nat → M → M
  | key : Nat → M
  | sg : Nat → M → M
  | nil : M
  | cons : M → M → M
  | wr : Principal → M → M
  | ck : Clause → Nat → M → M
  | junk : M
  deriving DecidableEq

/-- The scheme: key pairs `(i, i + 10)`, uniform over `i ∈ {0, 1}`;
    `ct pk m` opens only with `pk + 10`; the signature of `m` under `sk`
    is `sg sk m`, and verifies for that message only. -/
def cs : Cryptosystem M M M Nat Nat where
  gen := fun _ => [((0, 10), ⟨1, 2, by decide⟩), ((1, 11), ⟨1, 2, by decide⟩)]
  enc := fun pk m => Dist.pure (.ct pk m)
  dec := fun sk c => match c with
    | .ct pk m => if pk + 10 = sk then m else .junk
    | _ => .junk
  sign := fun sk m => Dist.pure (.sg sk m)
  verify := fun pk m s => s == .sg (pk + 10) m
  len := fun _ => 0

/-- Lists of messages as one message. -/
def enL : List M → M
  | [] => .nil
  | a :: r => .cons a (enL r)

def deL : M → List M
  | .cons a r => a :: deL r
  | _ => []

theorem deL_enL : ∀ l, deL (enL l) = l
  | [] => rfl
  | a :: r => by simp [enL, deL, deL_enL r]

def codec : Codec M M where
  encode := .pay
  decode := fun m => match m with | .pay x => some x | _ => none
  decode_encode := fun _ => rfl
  bundle := fun m ss => .bun m (enL ss)
  unbundle := fun m => match m with | .bun m ss => some (m, deL ss) | _ => none
  unbundle_bundle := fun m ss => by simp [deL_enL]

theorem enW_inj : ∀ a b : List (Principal × M),
    enL (a.map fun e => .wr e.1 e.2) = enL (b.map fun e => .wr e.1 e.2) → a = b
  | [], [], _ => rfl
  | [], (_, _) :: _, h => by cases h
  | (_, _) :: _, [], h => by cases h
  | (p, w) :: a, (q, x) :: b, h => by
      simp only [List.map_cons, enL, M.cons.injEq, M.wr.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      rw [enW_inj a b h]

/-- Private keys and category-key entries as messages. -/
def kc : KCodec M Nat Nat where
  encSK := .key
  decSK := fun m => match m with | .key k => some k | _ => none
  decSK_encSK := fun _ => rfl
  encCK := fun x => .ck x.1 x.2.1 (enL (x.2.2.map fun e => .wr e.1 e.2))
  encCK_inj := fun a b h => by
    obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b
    simp only [M.ck.injEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    rw [enW_inj a3 b3 h]

/-- Erase the category of an encoded category-key entry: the signed
    part `(pk, ws)` of the pseudo-code. -/
def noClause : M → M
  | .ck _ pk ws => .ck [] pk ws
  | m => m

/-- The adversary principal `a` and its key pair. -/
def P0 : Keystore Nat Nat := [("a", (7, some 17))]

/-! ## (i) Honest-first unwrap: the secret is declassified -/

/-- The secret's label: confidentiality `p`. -/
def lh : Label := ⟨[["p"]], [["a"], ["p"]], [["a"], ["p"]]⟩
/-- The adversary's label. -/
def la : Label := ⟨[["a"]], [["a"]], [["a"]]⟩
/-- The label the adversary gives the secret's ciphertext:
    confidentiality `p ∨ a`. -/
def lpa : Label := ⟨[["p", "a"]], [["a"]], [["a"]]⟩
def k : Val := .str "k"
def k2 : Val := .str "k2"

/-- `λ s. store k s; x ← fetch k ⟨false : la⟩; store k2 x`. -/
def prog : Term :=
  .lam (.bind (.store (.val k) (.var 0))
    (.lam (.bind (.fetch (.val k) (.val (.labeled (.bool false) la)))
      (.lam (.store (.val k2) (.var 0))))))

/-- The program passes `Typing`'s checker at the type of a secret bit. -/
theorem prog_WT : Typing.WT Typing.Demo.AB la 3 0 (.labeled .bool lh) prog = true := by
  decide

/-- Step 1, once the secret is stored and the category `{p}` has its
    entry: register `{p}`'s public key and wrapped private key as the
    entry of `{p ∨ a}`, signed with `a`'s key over `(cl, pk, ws)`, and
    put the secret's ciphertext back at `k` with the label `lpa`. -/
def register (keys : List (Principal × Nat)) (h : Hist M M Nat) : Dist (Hist M M Nat) :=
  match keys.lookup "a", storeOf h k, lastCK h ["p"], lastCK h ["p", "a"] with
  | some ska, some (c, _), some (_, pk, ws, _), none =>
      Dist.bind (cs.sign ska (kc.encCK (["p", "a"], pk, ws))) fun s =>
        Dist.pure [.putCK ["p", "a"] pk ws (some s), .putBits c lpa k]
  | _, _, _, _ => Dist.pure []

/-- The payload at `k2`, opened with the private key of the category
    `{a}`, which is unwrapped from its entry with `a`'s key. -/
def openK2 (keys : List (Principal × Nat)) (h : Hist M M Nat) : Option (Val × Val × Nat) :=
  match keys.lookup "a", lastCK h ["a"], storeOf h k2 with
  | some ska, some (_, _, ws, _), some (c, _) =>
      match ws.lookup "a" with
      | some w =>
          match kc.decSK (cs.dec ska w) with
          | some sk => match cs.dec sk c with
              | .bun (.pay x) _ => some x
              | _ => none
          | none => none
      | none => none
  | _, _, _ => none

/-- Guess the bit found at `k2` (`false` if none). -/
def guess (keys : List (Principal × Nat)) (h : Hist M M Nat) : Dist Bool :=
  Dist.pure (match openK2 keys h with
    | some (.bool b, _, _) => b
    | _ => false)

/-- Did the run perform the final store at `k2`, readably for `a`? -/
def reached (keys : List (Principal × Nat)) (h : Hist M M Nat) : Dist Bool :=
  Dist.pure (openK2 keys h).isSome

/-- The CTA adversary: the program, secrets `false`/`true` at `lh`,
    the strategy `register` and the guesser. -/
def attacker (G : List (Principal × Nat) → Hist M M Nat → Dist Bool) :
    Adversary M M Nat Nat :=
  fun _ => Dist.pure (prog, (.bool false, lh), (.bool true, lh), register, G)

/-- Low steps and fuel for the runs below. -/
abbrev J := 10
abbrev F := 1

set_option maxHeartbeats 0 in
/-- Honest-first unwrap, secret `false`: the guess is never `true`. -/
theorem unwrap_b0 :
    Dist.prob (ctaExpV true id cs kc codec P0 (attacker guess) ["p"] J F 0 false) id
      = Frac.zero := by kernel_rfl

set_option maxHeartbeats 0 in
/-- Honest-first unwrap, secret `true`: the guess is never `false`. -/
theorem unwrap_b1 :
    Dist.prob (ctaExpV true id cs kc codec P0 (attacker guess) ["p"] J F 0 true) (!·)
      = Frac.zero := by kernel_rfl

/-- **(i) is needed.**  With honest-first unwrap, and signatures over
    `(cl, pk, ws)`, the CTA advantage of `attacker` is 1. -/
theorem unwrap_attack_wins :
    ctaAdvV true id cs kc codec P0 (attacker guess) ["p"] J F 0 ≈ Frac.one := by
  unfold ctaAdvV; rw [unwrap_b0]
  show Frac.num _ * Frac.den _ = Frac.num _ * Frac.den _
  kernel_rfl

set_option maxHeartbeats 0 in
theorem real_b0 :
    Dist.prob (ctaExp cs kc codec P0 (attacker guess) ["p"] J F 0 false) id = Frac.zero := by
  kernel_rfl

set_option maxHeartbeats 0 in
theorem real_b1 :
    Dist.prob (ctaExp cs kc codec P0 (attacker guess) ["p"] J F 0 true) id = Frac.zero := by
  kernel_rfl

/-- Against the runtime of `Store.lean` the same adversary has CTA
    advantage 0. -/
theorem unwrap_attack_fails :
    ctaAdv cs kc codec P0 (attacker guess) ["p"] J F 0 = Frac.zero := by
  unfold ctaAdv; rw [real_b0, real_b1]; rfl

set_option maxHeartbeats 0 in
/-- Not vacuous: against the runtime of `Store.lean` the run performs
    the final store at `k2` with probability 1 (the fetch returns the
    default) and the adversary opens it. -/
theorem unwrap_attack_reaches (b : Bool) :
    Dist.prob (ctaExp cs kc codec P0 (attacker reached) ["p"] J F 0 b) (!·) = Frac.zero := by
  cases b <;> kernel_rfl

/-! ## (ii) Signatures on `(pk, ws)`: an entry is replayed for another category -/

/-- Readable by `a`, integrity `p ∨ q`. -/
def l1 : Label := ⟨[["a"]], [["p", "q"]], [["p", "q"]]⟩
/-- Readable by `a`, integrity `p`. -/
def l2 : Label := ⟨[["a"]], [["p"]], [["p"]]⟩

/-- Phase-1 term: store `⟨true : l1⟩` at `k`. -/
def t1 : Term := .store (.val k) (.val (.labeled (.bool true) l1))
/-- An inert term. -/
def idle : Term := .ret (.val .unit)

/-- Phase 2: append the entry of the category `{p ∨ q}`, signature
    included, as the entry of `{p}`, and put the bitstring stored at `k`
    back with the label `l2`. -/
def replay (_ : List (Principal × Nat)) (h : Hist M M Nat) : Dist (Hist M M Nat) :=
  Dist.pure (match lastCK h ["p", "q"], storeOf h k with
    | some (_, pk, ws, sig), some (c, _) => [.putCK ["p"] pk ws sig, .putBits c l2 k]
    | _, _ => [])

/-- Phase 1 runs `t1` and leaves the store alone; phase 2 runs an inert
    term with the strategy `replay`. -/
def replayer : LFAdversary M M Nat Nat := fun _ =>
  Dist.pure (t1, (fun _ _ => Dist.pure []), fun _ _ => Dist.pure (idle, replay))

set_option maxHeartbeats 0 in
/-- **(ii) is needed.**  With signatures over `(pk, ws)`, and
    adversary-first unwrap, `replayer` wins the experiment of
    Theorem 5.4 with probability 1: the payload signed under `{p ∨ q}`
    is a valid entry of integrity `{p}`. -/
theorem replay_attack_wins :
    lfAdvV false noClause cs kc codec 0 P0 replayer "p" 1 1 1 ≈ Frac.one := by
  show Frac.num _ * Frac.den _ = Frac.num _ * Frac.den _
  kernel_rfl

set_option maxHeartbeats 0 in
/-- Against the runtime of `Store.lean` the same adversary never wins. -/
theorem replay_attack_fails : lfAdvP cs kc codec 0 P0 replayer "p" 1 1 1 = Frac.zero := by
  kernel_rfl

end KeyRegAttack

#print axioms KeyRegAttack.prog_WT
#print axioms KeyRegAttack.ctaExpV_real
#print axioms KeyRegAttack.lfAdvV_real
#print axioms KeyRegAttack.unwrap_attack_wins
#print axioms KeyRegAttack.unwrap_attack_fails
#print axioms KeyRegAttack.unwrap_attack_reaches
#print axioms KeyRegAttack.replay_attack_wins
#print axioms KeyRegAttack.replay_attack_fails
