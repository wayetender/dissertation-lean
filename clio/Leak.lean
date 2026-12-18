import ClioBase

/-! # A non-cryptographic leak in `lioModel`

`lioModel` keys each confidentiality clause by its first principal that
has a private key (`catKey`), and the serialized payload does not
record the label it was stored under.  So a program can store a secret
at label `{p}` (key of `p`), fetch it back at the low label `{p ∨ a}`
(also keyed by `p`, so decryption succeeds), unlabel it without leaving
low context, relabel it at `{a ∨ p}` (same formula, but keyed by `a`)
and store it where the adversary can decrypt it.

`leak_b0`/`leak_b1` evaluate the CTA experiment for this program with a
symbolic, correct scheme.  The guesser decrypts only with the
adversary's own secret key `"ska"`, so no encryption is broken: the
program itself moves the secret into a low store entry.  Advantage 1.
Real Clio has one key per category and does not suffer from this, so
this is a modelling error that any faithful rebuild must fix (bind the
label into the payload, or key categories, not principals). -/

inductive SM where
  | pay : Val × Val × Nat → SM
  | bun : SM → List String → SM
  | ct : String → SM → SM      -- ciphertext under public key
  | junk : SM
  deriving DecidableEq, Repr

def symCS : Cryptosystem SM SM String String String where
  gen := fun _ => Dist.pure ("pkp", "skp")
  enc := fun pk m => Dist.pure (.ct pk m)
  dec := fun sk c => match c with
    | .ct pk m => if pk = "pk" ++ sk.drop 2 then m else .junk
    | _ => .junk
  sign := fun _ _ => Dist.pure "sig"
  verify := fun _ _ _ => true
  len := fun _ => 0

def symCodec : Codec SM String where
  encode := .pay
  decode := fun m => match m with | .pay x => some x | _ => none
  decode_encode := fun _ => rfl
  bundle := fun m ss => .bun m ss
  unbundle := fun m => match m with | .bun m ss => some (m, ss) | _ => none
  unbundle_bundle := fun _ _ => rfl

def P0 : Keystore String String := [("a", ("pka", some "ska"))]
def lh : Label := ⟨[["p"]], [["a"], ["p"]], [["a"], ["p"]]⟩            -- secret: readable by p only
def ld : Label := ⟨[["p", "a"]], [["a"], ["p"]], [["a"]]⟩       -- p ∨ a: low, but keyed by p
def ld2 : Label := ⟨[["a", "p"]], [["a", "p"]], [["a", "p"]]⟩      -- same formula, keyed by a
def kk : Val := .str "k"
def k2 : Val := .str "k2"

/-- store input at k (label lh); fetch k at ld; unlabel; relabel at
    ld2; store at k2. -/
def t5 : Term := .lam (.store (.val k2) (.var 0))
def t4 : Term := .lam (.bind (.label (.labLit ld2) (.var 0)) t5)
def t3 : Term := .lam (.bind (.unlabel (.var 0)) t4)
def t2 : Term := .lam (.bind (.fetch (.val kk) (.val (.labeled (.bool false) ld))) t3)
def prog : Term := .lam (.bind (.store (.val kk) (.var 0)) t2)

/-- Guess: decrypt the entry at k2 with the adversary's own key. -/
def guess (R : List (RealInt SM)) : Dist Bool :=
  match realStoreOf R k2 with
  | some (c, _) => match symCS.dec "ska" c with
      | .bun (.pay (.bool b, _, _)) _ => Dist.pure b
      | _ => Dist.pure false
  | none => Dist.pure false

def attacker : CTAAdversary (lioModel symCS symCodec) :=
  fun _ => Dist.pure (prog, (.bool false, lh), (.bool true, lh), id, guess)

set_option maxHeartbeats 0 in
theorem leak_b0 :
    Dist.prob (ctaExperiment (lioModel symCS symCodec) P0 attacker ["p"] 18 0 false) (fun b => b)
      = Frac.zero := by rfl
set_option maxHeartbeats 0 in
theorem leak_b1 :
    Dist.prob (ctaExperiment (lioModel symCS symCodec) P0 attacker ["p"] 18 0 true) (fun b => b)
      = Frac.one := by rfl
#print axioms leak_b1

