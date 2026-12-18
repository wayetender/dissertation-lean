import ForgeryThm

/-! # Theorem 5.4: the literal statement fails; the corrected one is
    neither vacuous nor unsatisfiable

All runs are over `pairCS symCS sg` for a symbolic, correct encryption
scheme `symCS`, with adversary principal `a` and honest principal `p`,
and are checked by kernel evaluation (`kernel_rfl`, no axioms beyond
`propext`/`Quot.sound`; labels are kept small because `impDec` is
exponential).

* `literal_win`, `literal_no_signing`, `literal_no_forgery`: the literal
  statement of the dissertation fails.
* `forger_wins`, `forger_euf`: with a signature scheme that accepts
  everything the corrected experiment *is* won, and the reduction's
  EUF-CMA advantage is then 1 — `lfWin` is not vacuous.
* `forger0_wins`, `forger0_wins_only_empty`, `forger0_euf`: the same for
  the empty integrity clause — the win is through the `{}` category
  only, so the second term of `lfP_le_euf` is needed.
* `hyps_satisfiable`, `hypsP_satisfiable`,
  `leveraged_forgery_satisfiable`: every hypothesis of `lf_le_euf` /
  `lfP_le_euf` / `leveraged_forgery` holds for a concrete instance. -/

namespace Forgery.Ex
open Store OP Sim EUF Forgery

/-- Symbolic messages: payloads, bundles and ciphertexts under a key id. -/
inductive SM where
  | pay : Val × Val × Nat → SM
  | bun : SM → List Nat → SM
  | ct : Nat → SM → SM
  | junk : SM
  deriving DecidableEq

/-- A symbolic, correct scheme (as `Store.Regress.symCS`): keys are ids
    (`pk = sk`), `gen` is uniform over two of them, a ciphertext opens
    only with its key, a signature is the signing key's id. -/
def symCS : Cryptosystem SM SM Nat Nat Nat where
  gen := fun _ => [((0, 0), ⟨1, 2, by decide⟩), ((1, 1), ⟨1, 2, by decide⟩)]
  enc := fun pk m => Dist.pure (.ct pk m)
  dec := fun sk c => match c with
    | .ct pk m => if pk = sk then m else .junk
    | _ => .junk
  sign := fun sk _ => Dist.pure sk
  verify := fun pk _ s => s == pk
  len := fun _ => 0

/-- A signature scheme that accepts everything (trivially forgeable). -/
def trivSig : Cryptosystem SM SM Nat Nat Nat := { symCS with verify := fun _ _ _ => true }

def symCodec : Codec SM Nat where
  encode := .pay
  decode := fun m => match m with | .pay x => some x | _ => none
  decode_encode := fun _ => rfl
  bundle := fun m ss => .bun m ss
  unbundle := fun m => match m with | .bun m ss => some (m, ss) | _ => none
  unbundle_bundle := fun _ _ => rfl

def P0 : Keystore (Nat × Nat) (Nat × Nat) := [("a", ((7, 7), some (7, 7)))]
/-- Readable by `a`, integrity `p`. -/
def l1 : Label := ⟨[["a"]], [["p"]], [["p"]]⟩
/-- Public, integrity `p`. -/
def l2 : Label := ⟨[], [["p"]], [["p"]]⟩
def kk : Val := .str "k"

/-- Phase-1 term (run with `p`'s authority): store `⟨true : l1⟩` at `k`.
    This signs `(true, k, 1)` under the `{p}` key and encrypts under the
    `{a}` key, which the adversary holds. -/
def t1 : Term := .store (.val kk) (.val (.labeled (.bool true) l1))

/-! ## The literal statement is false

In phase 2 the adversary's *strategy* strips the `{a}` encryption layer
of the phase-1 entry and puts the inner bundle (payload and `p`'s
signature) back under `l2 = ⟨C = true, I = p⟩`.  This is a new labeled
bitstring of `p`-integrity in `Values_P(I')`, although phase 2 signs
nothing and no payload is new. -/

/-- Decrypt the first stored bitstring with the adversary's first
    category key and put the result at `l2`. -/
def strip (keys : List (Clause × (Nat × Nat))) (h : Hist SM (Nat × Nat)) :
    Dist (Hist SM (Nat × Nat)) :=
  Dist.pure
    (match h.findSome? (fun i => match i with | .putBits c _ _ => some c | _ => none), keys with
     | some c, (_, sk) :: _ => [.putBits (symCS.dec sk.1 c) l2 kk]
     | _, _ => [])

/-- Phase 1 runs `t1` and leaves the store alone; phase 2 runs an inert
    term with the strategy `strip`. -/
def attacker : LFAdversary SM (Nat × Nat) (Nat × Nat) := fun _ =>
  Dist.pure (t1, (fun _ _ => Dist.pure []), fun _ _ => Dist.pure (.ret (.val .unit), strip))

set_option maxHeartbeats 0 in
/-- **The literal statement of Theorem 5.4 fails**: `attacker` wins the
    literal experiment with probability 1 ... -/
theorem literal_win :
    Dist.prob (lfRun (pairCS symCS symCS) symCodec 0 P0 attacker "p" 1 1 2)
      (lfWinLit (pairCS symCS symCS) symCodec "p") ≈ Frac.one := by
  show Frac.num _ * Frac.den _ = Frac.num _ * Frac.den _
  kernel_rfl

set_option maxHeartbeats 0 in
/-- ... although phase 2 signs nothing under the `{p}` key (the ghost
    log never grows) ... -/
theorem literal_no_signing :
    Dist.prob (lfRun (pairCS symCS symCS) symCodec 0 P0 attacker "p" 1 1 2)
      (fun y => decide (y.2.2 ≠ y.1.2)) = Frac.zero := by
  kernel_rfl

set_option maxHeartbeats 0 in
/-- ... and no `p`-integrity payload is new: the corrected winning
    condition never holds. -/
theorem literal_no_forgery (n : Nat) :
    lfAdv (pairCS symCS symCS) symCodec n ["p"] P0 attacker "p" 1 1 2 = Frac.zero := by
  kernel_rfl

/-! ## The corrected experiment can be won, and then the reduction forges -/

/-- Put a made-up payload with a made-up signature at `l2`. -/
def forgeS (_ : List (Clause × (Nat × Nat))) (_ : Hist SM (Nat × Nat)) :
    Dist (Hist SM (Nat × Nat)) :=
  Dist.pure [.putBits (.bun (.pay (.bool false, kk, 9)) [0]) l2 kk]

def forger : LFAdversary SM (Nat × Nat) (Nat × Nat) := fun _ =>
  Dist.pure (t1, (fun _ _ => Dist.pure []), fun _ _ => Dist.pure (.ret (.val .unit), forgeS))

set_option maxHeartbeats 0 in
/-- Against a signature scheme that accepts everything, `forger` wins
    the corrected experiment with probability 1. -/
theorem forger_wins :
    lfAdv (pairCS symCS trivSig) symCodec 0 ["p"] P0 forger "p" 1 1 2 ≈ Frac.one := by
  show Frac.num _ * Frac.den _ = Frac.num _ * Frac.den _
  kernel_rfl

theorem P0_fresh : ∀ q ∈ ["p"], q ∉ domPrins P0 := by decide

/-- Hence (by `lf_le_euf`) the reduction `lfB` wins the EUF-CMA game
    against that scheme with probability 1. -/
theorem forger_euf :
    Frac.one ≤ eufAdv trivSig 0 (lfB symCS trivSig symCodec 0 ["p"] P0 forger "p" 1 1 2) :=
  Frac.le_trans (Frac.le_of_equiv (Frac.equiv_symm forger_wins))
    (lf_le_euf symCS trivSig symCodec 0 ["p"] P0 forger "p" 1 1 2 P0_fresh
      (fun _ a ha _ _ a' ha' => by
        have := mem_pure ha; subst this
        have := mem_pure ha'; subst this; rfl))

/-! ## The empty integrity clause

The `{}` category key exists once some entry names the empty clause; a
store at confidentiality `False` creates it (legitimately: nobody can
read the entry).  Nothing is ever signed under it, yet with a forgeable
signature scheme an entry of integrity `False` is "valid". -/

/-- Unreadable (confidentiality `False`), integrity `p`. -/
def l0 : Label := ⟨[[]], [["p"]], [["p"]]⟩
/-- Public, integrity `False` (the empty clause). -/
def lF : Label := ⟨[], [[]], [[]]⟩

/-- Phase-1 term: store at `l0`; this creates the `{}` category key. -/
def t0 : Term := .store (.val kk) (.val (.labeled (.bool true) l0))

/-- Put a made-up payload with a made-up signature at `lF`. -/
def forgeS0 (_ : List (Clause × (Nat × Nat))) (_ : Hist SM (Nat × Nat)) :
    Dist (Hist SM (Nat × Nat)) :=
  Dist.pure [.putBits (.bun (.pay (.bool false, kk, 9)) [0]) lF kk]

def forger0 : LFAdversary SM (Nat × Nat) (Nat × Nat) := fun _ =>
  Dist.pure (t0, (fun _ _ => Dist.pure []), fun _ _ => Dist.pure (.ret (.val .unit), forgeS0))

set_option maxHeartbeats 0 in
/-- Against a signature scheme that accepts everything, `forger0` wins
    the full experiment with probability 1 ... -/
theorem forger0_wins :
    lfAdvP (pairCS symCS trivSig) symCodec 0 P0 forger0 "p" 1 1 2 ≈ Frac.one := by
  show Frac.num _ * Frac.den _ = Frac.num _ * Frac.den _
  kernel_rfl

set_option maxHeartbeats 0 in
/-- ... but never the `{p}` experiment: the win is through the empty
    clause alone. -/
theorem forger0_wins_only_empty :
    lfAdv (pairCS symCS trivSig) symCodec 0 ["p"] P0 forger0 "p" 1 1 2 = Frac.zero := by
  kernel_rfl

theorem forger0_ok : ∀ pubs a, a ∈ (forger0 pubs).map Prod.fst → ∀ keys h a',
    a' ∈ (a.2.2 keys h).map Prod.fst → compTriples a'.1 = [] := by
  intro _ a ha _ _ a' ha'
  have := mem_pure ha; subst this
  have := mem_pure ha'; subst this; rfl

set_option maxHeartbeats 0 in
/-- Hence the forger for the `{}` category wins the EUF-CMA game: the
    one for `{p}` never does, and `lfP_le_euf` bounds the sum. -/
theorem forger0_euf :
    Frac.one ≤ eufAdv trivSig 0 (lfB symCS trivSig symCodec 0 [] P0 forger0 "p" 1 1 2) := by
  have h := Frac.le_trans (Frac.le_of_equiv (Frac.equiv_symm forger0_wins))
    (lfP_le_euf symCS trivSig symCodec 0 P0 forger0 "p" 1 1 2 (by decide) forger0_ok)
  have z : eufAdv trivSig 0 (lfB symCS trivSig symCodec 0 ["p"] P0 forger0 "p" 1 1 2) =
      Frac.zero := by kernel_rfl
  rwa [z, Frac.zero_add] at h

/-! ## The hypotheses are satisfiable -/

theorem attacker_ok : ∀ pubs a, a ∈ (attacker pubs).map Prod.fst → ∀ keys h a',
    a' ∈ (a.2.2 keys h).map Prod.fst → compTriples a'.1 = [] := by
  intro _ a ha _ _ a' ha'
  have := mem_pure ha; subst this
  have := mem_pure ha'; subst this; rfl

/-- **All hypotheses of `lf_le_euf` hold together** for `attacker`. -/
theorem hyps_satisfiable (n : Nat) :
    lfAdv (pairCS symCS symCS) symCodec n ["p"] P0 attacker "p" 1 1 2 ≤
      eufAdv symCS n (lfB symCS symCS symCodec n ["p"] P0 attacker "p" 1 1 2) :=
  lf_le_euf symCS symCS symCodec n ["p"] P0 attacker "p" 1 1 2 P0_fresh attacker_ok

set_option maxHeartbeats 0 in
/-- The reduction built from `attacker` never forges. -/
theorem attacker_euf_zero (n : Nat) :
    eufAdv symCS n (lfB symCS symCS symCodec n ["p"] P0 attacker "p" 1 1 2) = Frac.zero := by
  kernel_rfl

set_option maxHeartbeats 0 in
/-- Nor does the reduction for the empty category. -/
theorem attacker_euf0_zero (n : Nat) :
    eufAdv symCS n (lfB symCS symCS symCodec n [] P0 attacker "p" 1 1 2) = Frac.zero := by
  kernel_rfl

/-- **All hypotheses of `lfP_le_euf` hold together** for `attacker`. -/
theorem hypsP_satisfiable (n : Nat) :
    lfAdvP (pairCS symCS symCS) symCodec n P0 attacker "p" 1 1 2 ≤
      Frac.add (eufAdv symCS n (lfB symCS symCS symCodec n ["p"] P0 attacker "p" 1 1 2))
        (eufAdv symCS n (lfB symCS symCS symCodec n [] P0 attacker "p" 1 1 2)) :=
  lfP_le_euf symCS symCS symCodec n P0 attacker "p" 1 1 2 (by decide) attacker_ok

/-- **All hypotheses of `leveraged_forgery` hold together**, including
    EUF-CMA security for a class containing the two reductions (here
    the class of those two families). -/
theorem leveraged_forgery_satisfiable :
    Negligible fun n => lfAdvP (pairCS symCS symCS) symCodec n P0 attacker "p" 1 1 2 :=
  leveraged_forgery symCS symCS symCodec
    (fun B => (B = fun n => lfB symCS symCS symCodec n ["p"] P0 attacker "p" 1 1 2) ∨
      B = fun n => lfB symCS symCS symCodec n [] P0 attacker "p" 1 1 2)
    (fun B hB => by
      rcases hB with rfl | rfl
      · simp only [attacker_euf_zero]; exact negligible_zero
      · simp only [attacker_euf0_zero]; exact negligible_zero)
    P0 (fun _ => attacker) "p" (fun _ => 1) (fun _ => 1) (fun _ => 2) (by decide)
    (fun _ => attacker_ok) (Or.inl rfl) (Or.inr rfl)

end Forgery.Ex

#print axioms Forgery.Ex.literal_win
#print axioms Forgery.Ex.literal_no_signing
#print axioms Forgery.Ex.literal_no_forgery
#print axioms Forgery.Ex.forger_wins
#print axioms Forgery.Ex.forger_euf
#print axioms Forgery.Ex.forger0_wins
#print axioms Forgery.Ex.forger0_wins_only_empty
#print axioms Forgery.Ex.forger0_euf
#print axioms Forgery.Ex.hyps_satisfiable
#print axioms Forgery.Ex.hypsP_satisfiable
#print axioms Forgery.Ex.attacker_euf_zero
#print axioms Forgery.Ex.leveraged_forgery_satisfiable
