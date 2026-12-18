import ClioBase
import Lean.Elab.Tactic

/-! # The rebuilt Clio crypto store (DESIGN.md, "Layer 3 spec")

A corrected model of the real Clio store of dissertation App. C.1.7,
replacing `lioModel`/`realStepFn` of `CTAGame`, which `Leak.lean` shows
to be unsound.  The fixes:

* **Category keys.**  Every category (clause) has its own key pair,
  created on first use with `cs.gen n` and announced by `putCK cl pk`.
* **Cleartext, stored labels.**  The store maps `vk ↦ ⟨b : l⟩`;
  `deserialize` uses and returns the *stored* label and `fetch` checks
  FetchValid's `l ⊑ ld` (returning `⟨v : ld⟩`), the embedded key and the
  version.
* **Kernel strategies.**  A strategy maps one history to a distribution
  of interactions to append; the configuration carries one history.
* **Sign then encrypt**, signature over `(v, vk, n)` only.

Simplifications (relative to C.1.7):
* Categories are compared with `catEq` (mutual inclusion of the member
  lists, i.e. set equality of clauses); no other normalisation.
* The category keystore lives in the configuration, not in the store:
  `putCK cl pk` is a notification only, and `putCK`s written by the
  strategy are ignored (in Clio a category key is signed by a member, so
  the adversary cannot replace a protected one).  The encrypted private
  keys `esk` and the signature on the category key are not modelled;
  instead the strategy and the guesser are *handed* the private keys of
  every category with an adversary member (`advKeys`).
* Principal keys are used only for `Start(P)`, `Clr(P)`, `authorityOf`
  and `pub(P)`.  A category of unknown principals still gets a key.
* `deserialize` never creates keys (C.1.7 uses `fetch_ck` there): a
  missing category key makes the entry undeserialisable.
* The type check `typeOf v = τ` is `valType v = valType vd`.
* High excursions are cut off by an explicit fuel; a stuck
  configuration idles.  Internal steps add nothing to the history.
* Histories record own `putCK`s before the `putBits` they belong to.
* `ctaExp` is a stand-alone experiment, not a `ClioModel` instance
  (`ClioModel.step` has the old distribution-level shape).

The regression theorems at the end are checked by kernel evaluation
(`kernel_rfl`).  Their labels are kept small on purpose: `impDec`
enumerates assignments over all principal *occurrences*, so the joined
labels of `Leak.lean`'s original `ld` (integrity `a ∧ p`) cost about
2^10 assignments per flow check; here `ld` has integrity `a`. -/

namespace Store

variable {Msg Sig PK SK : Type}

/-- Category equality: clauses with the same set of members. -/
def catEq (c d : Clause) : Bool := c.all (d.contains ·) && d.all (c.contains ·)

/-- A category is protected iff none of its members is an adversary principal. -/
def protectedCat (adv : List Principal) (cl : Clause) : Bool := cl.all (!adv.contains ·)

/-- The category keystore: one key pair per category created so far. -/
abbrev CK (PK SK : Type) := List (Clause × (PK × SK))

/-- `fetch_ck`: the key pair of a category, if it exists. -/
def ckLookup (ck : CK PK SK) (cl : Clause) : Option (PK × SK) :=
  (ck.find? (fun e => catEq cl e.1)).map (·.2)

/-- Real interactions (C.1.7): `skip`, publication of a category public
    key, or a put of a bitstring with its label in the clear. -/
inductive Interaction (Msg PK : Type) where
  | skip : Interaction Msg PK
  | putCK (cl : Clause) (pk : PK) : Interaction Msg PK
  | putBits (b : Msg) (l : Label) (vk : Val) : Interaction Msg PK

/-- An interaction history. -/
abbrev Hist (Msg PK : Type) := List (Interaction Msg PK)

/-- A store strategy: a kernel from the sampled history to the
    interactions the adversary appends before the next low step. -/
abbrev Strategy (Msg PK : Type) := Hist Msg PK → Dist (Hist Msg PK)

/-- A real configuration: LIO configuration, the (single, sampled)
    history, the version map and the category keystore. -/
structure Cfg (Msg PK SK : Type) where
  cfg : LIOCfg
  hist : Hist Msg PK
  versions : Val → Nat
  ck : CK PK SK

/-- The store `vk ↦ ⟨b : l⟩` denoted by a history: the last put wins. -/
def storeOf (h : Hist Msg PK) (vk : Val) : Option (Msg × Label) :=
  h.foldl (fun acc i => match i with
    | .putBits b l k => if k = vk then some (b, l) else acc
    | _ => acc) none

/-- `initialize_ck`: fetch the category key, or create it (`create_ck`:
    sample `cs.gen n`, record it, emit `putCK cl pk`). -/
def initCK (cs : Cryptosystem Msg Msg Sig PK SK) (n : Nat) (ck : CK PK SK) (cl : Clause) :
    Dist ((PK × SK) × CK PK SK × Hist Msg PK) :=
  match ckLookup ck cl with
  | some k => Dist.pure (k, ck, [])
  | none => Dist.bind (cs.gen n) fun k => Dist.pure (k, ck ++ [(cl, k)], [.putCK cl k.1])

/-- `initialize_ck` for each category of a formula, left to right. -/
def initCKs (cs : Cryptosystem Msg Msg Sig PK SK) (n : Nat) :
    CK PK SK → List Clause → Dist (List (PK × SK) × CK PK SK × Hist Msg PK)
  | ck, [] => Dist.pure ([], ck, [])
  | ck, cl :: rest =>
      Dist.bind (initCK cs n ck cl) fun (k, ck1, i1) =>
        Dist.bind (initCKs cs n ck1 rest) fun (ks, ck2, i2) =>
          Dist.pure (k :: ks, ck2, i1 ++ i2)

/-- `fetch_ck` for each category of a formula; `none` if one is missing. -/
def fetchCKs (ck : CK PK SK) : List Clause → Option (List (PK × SK))
  | [] => some []
  | cl :: rest =>
      match ckLookup ck cl, fetchCKs ck rest with
      | some k, some ks => some (k :: ks)
      | _, _ => none

/-- `serialize` (C.1.7): sign the payload `(v, vk, n)` under each
    integrity category key of `l`, bundle payload and signatures, then
    layer-encrypt under each confidentiality category key.  Returns the
    bitstring, the extended keystore and the emitted `putCK`s. -/
def serialize (cs : Cryptosystem Msg Msg Sig PK SK) (codec : Codec Msg Sig) (n : Nat)
    (ck : CK PK SK) (l : Label) (x : Val × Val × Nat) :
    Dist (Msg × CK PK SK × Hist Msg PK) :=
  Dist.bind (initCKs cs n ck l.I) fun (iks, ck1, i1) =>
    Dist.bind (signLayers cs iks (codec.encode x)) fun sigs =>
      Dist.bind (initCKs cs n ck1 l.C) fun (cks, ck2, i2) =>
        Dist.bind (encLayers cs cks (codec.bundle (codec.encode x) sigs)) fun c =>
          Dist.pure (c, ck2, i1 ++ i2)

/-- `deserialize` (C.1.7) of a stored `⟨c : l⟩` at type `ty`: decrypt
    with `l`'s confidentiality keys, unbundle, verify with `l`'s
    integrity keys, decode, check the type.  Returns the payload with
    the *stored* label `l`. -/
def deserialize (cs : Cryptosystem Msg Msg Sig PK SK) (codec : Codec Msg Sig)
    (ck : CK PK SK) (c : Msg) (l : Label) (ty : String) : Option ((Val × Val × Nat) × Label) :=
  match fetchCKs ck l.C, fetchCKs ck l.I with
  | some cks, some iks =>
      match codec.unbundle (decLayers cs cks c) with
      | some (m, sigs) =>
          match codec.decode m with
          | some x => if verifyLayers cs iks m sigs && valType x.1 == ty then some (x, l) else none
          | none => none
      | none => none
  | _, _ => none

/-- The result of `fetch vk ⟨vd : ld⟩` against a history: FetchValid
    needs a deserialisable entry `⟨(v, vk', n) : l⟩` with `vk' = vk`,
    `n ≥ version(vk)` and `l ⊑ ld`, and yields `v`; every other case
    (missing, invalid, replay, label too high) yields the default `vd`. -/
def fetchVal (cs : Cryptosystem Msg Msg Sig PK SK) (codec : Codec Msg Sig)
    (rc : Cfg Msg PK SK) (vk vd : Val) (ld : Label) : Val :=
  match storeOf rc.hist vk with
  | some (c, l) =>
      match deserialize cs codec rc.ck c l (valType vd) with
      | some ((v, vk', n), l') =>
          if vk' = vk ∧ rc.versions vk ≤ n ∧ labelLeDec l' ld = true then v else vd
      | none => vd
  | none => vd

/-- One real step.  Store: `lcur ⊑ ℓ`, `lcur ⊑ l`, bump the version,
    serialize `(v, vk, n)` and append the `putCK`s and the `putBits`.
    Fetch: `A(ℓ) ⊑ A(ld)`, then `fetchVal`, returning `⟨· : ld⟩`.
    Otherwise a pure LIO step.  Stuck configurations idle. -/
def realStep (cs : Cryptosystem Msg Msg Sig PK SK) (codec : Codec Msg Sig) (n : Nat)
    (ell : Label) (rc : Cfg Msg PK SK) : Dist (Cfg Msg PK SK) :=
  match findRedex rc.cfg.term with
  | none => Dist.pure rc
  | some (E, r) =>
      match r with
      | .store (.val k) (.val (.labeled v l)) =>
          if labelLeDec rc.cfg.lcur ell && labelLeDec rc.cfg.lcur l then
            let ver := rc.versions k + 1
            Dist.bind (serialize cs codec n rc.ck l (v, k, ver)) fun (c, ck', is) =>
              Dist.pure
                { cfg := ⟨rc.cfg.lcur, rc.cfg.lclr, plug E (.ret (.val .unit))⟩,
                  hist := rc.hist ++ is ++ [.putBits c l k],
                  versions := fun k' => if k' = k then ver else rc.versions k',
                  ck := ck' }
          else Dist.pure rc
      | .fetch (.val k) (.val (.labeled vd ld)) =>
          if impDec ell.A ld.A then
            Dist.pure { rc with cfg := ⟨rc.cfg.lcur, rc.cfg.lclr,
              plug E (.ret (.val (.labeled (fetchVal cs codec rc k vd ld) ld)))⟩ }
          else Dist.pure rc
      | _ =>
          match pureStep ell rc.cfg r with
          | some (c', .skip) => Dist.pure { rc with cfg := ⟨c'.lcur, c'.lclr, plug E c'.term⟩ }
          | _ => Dist.pure rc

/-- Run real steps until the current label is low (`⊑ ℓ`) again, or
    the fuel runs out. -/
def runUntilLow (cs : Cryptosystem Msg Msg Sig PK SK) (codec : Codec Msg Sig) (n : Nat)
    (ell : Label) : Nat → Cfg Msg PK SK → Dist (Cfg Msg PK SK)
  | 0, rc => Dist.pure rc
  | fuel + 1, rc =>
      if labelLeDec rc.cfg.lcur ell then Dist.pure rc
      else Dist.bind (realStep cs codec n ell rc) (runUntilLow cs codec n ell fuel)

/-- The private keys the adversary holds: those of every category with
    an adversary member (in Clio they are encrypted to that member). -/
def advKeys (adv : List Principal) (ck : CK PK SK) : List (Clause × SK) :=
  (ck.filter fun e => !protectedCat adv e.1).map fun e => (e.1, e.2.2)

/-- One low step: the strategy (given the adversary's category keys)
    appends its interactions to the history, then one real step, then
    run until low. -/
def lowStep (cs : Cryptosystem Msg Msg Sig PK SK) (codec : Codec Msg Sig) (n : Nat)
    (ell : Label) (adv : List Principal) (S : List (Clause × SK) → Strategy Msg PK)
    (fuel : Nat) (rc : Cfg Msg PK SK) : Dist (Cfg Msg PK SK) :=
  Dist.bind (S (advKeys adv rc.ck) rc.hist) fun ext =>
    Dist.bind (realStep cs codec n ell { rc with hist := rc.hist ++ ext })
      (runUntilLow cs codec n ell fuel)

/-- `j` low steps. -/
def stepJ (cs : Cryptosystem Msg Msg Sig PK SK) (codec : Codec Msg Sig) (n : Nat)
    (ell : Label) (adv : List Principal) (S : List (Clause × SK) → Strategy Msg PK)
    (fuel : Nat) : Nat → Cfg Msg PK SK → Dist (Cfg Msg PK SK)
  | 0, rc => Dist.pure rc
  | j + 1, rc => Dist.bind (lowStep cs codec n ell adv S fuel rc) (stepJ cs codec n ell adv S fuel j)

/-- A CTA adversary choice: program, two inputs, a strategy and a
    guesser.  Strategy and guesser receive the adversary's category
    private keys (`advKeys`); the guesser also the final history. -/
abbrev Choice (Msg PK SK : Type) :=
  Term × (Val × Label) × (Val × Label) × (List (Clause × SK) → Strategy Msg PK) ×
    (List (Clause × SK) → Hist Msg PK → Dist Bool)

/-- A CTA adversary: from the public keys `pub(P)` to a choice. -/
abbrev Adversary (Msg PK SK : Type) := List PK → Dist (Choice Msg PK SK)

/-- The CTA experiment `IND_b(P0, A, p̃, j, n)` for the rebuilt store:
    fresh principal keys for `ps`; the adversary sees `pub(P)` and
    chooses; `(t v_b)` runs for `j` low steps from `Start(P)` under
    `ℓ = authorityOf(P0)`; the guesser sees the final history and the
    adversary's category keys.  Adversary principals are those of `P0`
    outside `ps`.  `fuel` bounds each high excursion. -/
def ctaExp (cs : Cryptosystem Msg Msg Sig PK SK) (codec : Codec Msg Sig)
    (P0 : Keystore PK SK) (A : Adversary Msg PK SK) (ps : List Principal)
    (j fuel n : Nat) (b : Bool) : Dist Bool :=
  let adv := (domPrins P0).filter (!ps.contains ·)
  Dist.bind (genKeystoreOf cs ps n) fun P' =>
    let P := P0 ++ P'
    Dist.bind (A (P.map fun e => e.2.1)) fun (t, v0, v1, S, G) =>
      let v := if b then v1 else v0
      Dist.bind (stepJ cs codec n (authorityLabel P0) adv S fuel j
          { cfg := ⟨startLabel P, clearanceLabel P, .app t (.val (.labeled v.1 v.2))⟩,
            hist := [], versions := fun _ => 0, ck := [] })
        fun rc => G (advKeys adv rc.ck) rc.hist

/-- The CTA advantage `|Pr[IND_0 = 1] − Pr[IND_1 = 1]|`. -/
def ctaAdv (cs : Cryptosystem Msg Msg Sig PK SK) (codec : Codec Msg Sig)
    (P0 : Keystore PK SK) (A : Adversary Msg PK SK) (ps : List Principal) (j fuel n : Nat) : Frac :=
  Frac.absDiff (Dist.prob (ctaExp cs codec P0 A ps j fuel n false) id)
    (Dist.prob (ctaExp cs codec P0 A ps j fuel n true) id)

/-- The side condition of Def. 5.2: every choice has `v0 =Cℓ v1`. -/
def Adversary.valid (P0 : Keystore PK SK) (A : Adversary Msg PK SK) : Prop :=
  ∀ pubs c, c ∈ (A pubs).map Prod.fst → lowEquivC (authorityLabel P0) c.2.1 c.2.2.1

/-! ## Regression: the `Leak.lean` attack has advantage 0 here -/

namespace Regress

/-- Symbolic messages: payloads, bundles and ciphertexts under a key id. -/
inductive SM where
  | pay : Val × Val × Nat → SM
  | bun : SM → List Nat → SM
  | ct : Nat → SM → SM
  | junk : SM

/-- A symbolic, correct scheme.  Keys are ids (`pk = sk`), `gen` is
    uniform over two of them, a ciphertext opens only with its own key,
    and a signature is the signing key's id. -/
def symCS : Cryptosystem SM SM Nat Nat Nat where
  gen := fun _ => [((0, 0), ⟨1, 2, by decide⟩), ((1, 1), ⟨1, 2, by decide⟩)]
  enc := fun pk m => Dist.pure (.ct pk m)
  dec := fun sk c => match c with
    | .ct pk m => if pk = sk then m else .junk
    | _ => .junk
  sign := fun sk _ => Dist.pure sk
  verify := fun pk _ s => s == pk
  len := fun _ => 0

def symCodec : Codec SM Nat where
  encode := .pay
  decode := fun m => match m with | .pay x => some x | _ => none
  decode_encode := fun _ => rfl
  bundle := fun m ss => .bun m ss
  unbundle := fun m => match m with | .bun m ss => some (m, ss) | _ => none
  unbundle_bundle := fun _ _ => rfl

def P0 : Keystore Nat Nat := [("a", (7, some 7))]
/-- Secret: readable by `p` only. -/
def lh : Label := ⟨[["p"]], [["a"], ["p"]], [["a"], ["p"]]⟩
/-- `p ∨ a`: low. -/
def ld : Label := ⟨[["p", "a"]], [["a"]], [["a"]]⟩
/-- `a ∨ p`: a category whose key the adversary holds. -/
def ld2 : Label := ⟨[["a", "p"]], [["a", "p"]], [["a", "p"]]⟩
def kk : Val := .str "k"
def k2 : Val := .str "k2"

/-- `Leak.lean`'s program shape: store the input at `k`; fetch `k` with
    default `⟨false : lf⟩`; unlabel; relabel at `ld2`; store at `k2`. -/
def prog (lf : Label) : Term :=
  .lam (.bind (.store (.val kk) (.var 0))
    (.lam (.bind (.fetch (.val kk) (.val (.labeled (.bool false) lf)))
      (.lam (.bind (.unlabel (.var 0))
        (.lam (.bind (.label (.labLit ld2) (.var 0))
          (.lam (.store (.val k2) (.var 0))))))))))

/-- Open the entry at `k2` with any of the adversary's category keys. -/
def openK2 (keys : List (Clause × Nat)) (R : Hist SM Nat) : Option (Val × Val × Nat) :=
  match storeOf R k2 with
  | some (c, _) => keys.findSome? fun e => match symCS.dec e.2 c with
      | .bun (.pay x) _ => some x
      | _ => none
  | none => none

/-- Guess the bit found at `k2` (`false` if none). -/
def guess (keys : List (Clause × Nat)) (R : Hist SM Nat) : Dist Bool :=
  match openK2 keys R with
  | some (.bool b, _, _) => Dist.pure b
  | _ => Dist.pure false

/-- Did the run reach the final store (an openable entry for `k2`)? -/
def reached (keys : List (Clause × Nat)) (R : Hist SM Nat) : Dist Bool :=
  match openK2 keys R with
  | some (_, vk, _) => Dist.pure (vk == k2)
  | none => Dist.pure false

/-- The `Leak.lean` attacker: secret inputs `false`/`true` at `lh`,
    fetch-back at the low label `ld`, no store interference. -/
def attacker (G : List (Clause × Nat) → Hist SM Nat → Dist Bool) : Adversary SM Nat Nat :=
  fun _ => Dist.pure (prog ld, (.bool false, lh), (.bool true, lh), fun _ _ => Dist.pure [], G)

/-- Control: the same program on a public input `true` at `ld`. -/
def honest : Adversary SM Nat Nat :=
  fun _ => Dist.pure (prog ld, (.bool true, ld), (.bool true, ld), fun _ _ => Dist.pure [], guess)

/-- Close `a = b` with `Eq.refl a`, leaving the check entirely to the
    kernel (the elaborator's own `rfl`/`decide` unfolding runs out of
    memory on these runs).  No axioms, no native code. -/
elab "kernel_rfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  match (← Lean.instantiateMVars (← g.getType)).eq? with
  | some (_, a, _) => g.assign (← Lean.Meta.mkEqRefl a)
  | none => Lean.throwError "kernel_rfl: not an equality"

set_option maxHeartbeats 0 in
/-- World 0 of the `Leak.lean` attack: the guess is never `true`. -/
theorem leak_b0 :
    Dist.prob (ctaExp symCS symCodec P0 (attacker guess) ["p"] 18 4 0 false) id = Frac.zero := by
  kernel_rfl

set_option maxHeartbeats 0 in
/-- World 1 (secret `true`): the guess is never `true` either.  In
    `lioModel` this probability is 1 (`leak_b1` of `Leak.lean`). -/
theorem leak_b1 :
    Dist.prob (ctaExp symCS symCodec P0 (attacker guess) ["p"] 18 4 0 true) id = Frac.zero := by
  kernel_rfl

/-- **Regression.**  The `Leak.lean` attack (advantage 1 against
    `lioModel`) guesses `true` with the same probability in both worlds
    here: the fetch at `{p ∨ a}` of an entry stored at `{p}` fails
    FetchValid's `l ⊑ ld`, so only the default reaches `k2`. -/
theorem leak_defeated :
    Dist.prob (ctaExp symCS symCodec P0 (attacker guess) ["p"] 18 4 0 false) id
      = Dist.prob (ctaExp symCS symCodec P0 (attacker guess) ["p"] 18 4 0 true) id :=
  leak_b0.trans leak_b1.symm

/-- Hence the attack's CTA advantage is literally zero. -/
theorem leak_adv_zero : ctaAdv symCS symCodec P0 (attacker guess) ["p"] 18 4 0 = Frac.zero := by
  unfold ctaAdv; rw [leak_b0, leak_b1]; rfl

set_option maxHeartbeats 0 in
/-- The regression run is not vacuous: in both worlds, with probability
    1 (the complement has no outcome), the 18 low steps pass the fetch
    and perform the final store, and the adversary opens the `k2` entry
    with its own category key. -/
theorem leak_run_reaches (b : Bool) :
    Dist.prob (ctaExp symCS symCodec P0 (attacker reached) ["p"] 18 4 0 b) (!·) = Frac.zero := by
  cases b <;> kernel_rfl

set_option maxHeartbeats 0 in
/-- Control: the store is not simply dead.  The same program on a
    public input at `ld` fetches the value back and the adversary reads
    `true` at `k2` (the guess is never `false`). -/
theorem honest_roundtrip :
    Dist.prob (ctaExp symCS symCodec P0 honest ["p"] 18 4 0 true) (!·) = Frac.zero := by kernel_rfl

#print axioms leak_defeated
#print axioms leak_adv_zero
#print axioms leak_run_reaches
#print axioms honest_roundtrip

end Regress
end Store
