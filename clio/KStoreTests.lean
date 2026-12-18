import KSym
import Lean.Elab.Tactic

/-! # Regression checks for the store model (kernel evaluation)

The `Leak.lean` attack (advantage 1 against the old `lioModel`) has
advantage 0 against `KStore.ctaExp`, the run is not vacuous, and an
honest round trip works — all with category keys living in the store:
the adversary opens the entry at `k2` by unwrapping the category key of
`{a ∨ p}` from its store entry with the private key of its principal `a`.

The theorems are checked by kernel evaluation (`kernel_rfl`); labels are
kept small on purpose (`impDec` enumerates assignments over all
principal occurrences). -/

namespace KStore
namespace Regress

def P0 : Keystore Nat Nat := [("a", (7, some 7))]

/-- The private key of the category `{a ∨ p}`, unwrapped from its
    latest store entry with the adversary's principal keys. -/
def catKey (keys : List (Principal × Nat)) (R : Hist SM Nat Nat) : Option Nat :=
  match lastCK R ["a", "p"] with
  | some (_, _, ws, _) => keys.findSome? fun e => match ws.lookup e.1 with
      | some w => symKC.decSK (symCS.dec e.2 w)
      | none => none
  | none => none

/-- Open the entry at `k2` with the category key of `{a ∨ p}`. -/
def openK2 (keys : List (Principal × Nat)) (R : Hist SM Nat Nat) : Option (Val × Val × Nat) :=
  match storeOf R k2, catKey keys R with
  | some (c, _), some sk => match symCS.dec sk c with
      | .bun (.pay x) _ => some x
      | _ => none
  | _, _ => none

/-- Guess the bit found at `k2` (`false` if none). -/
def guess (keys : List (Principal × Nat)) (R : Hist SM Nat Nat) : Dist Bool :=
  match openK2 keys R with
  | some (.bool b, _, _) => Dist.pure b
  | _ => Dist.pure false

/-- Did the run reach the final store (an openable entry for `k2`)? -/
def reached (keys : List (Principal × Nat)) (R : Hist SM Nat Nat) : Dist Bool :=
  match openK2 keys R with
  | some (_, vk, _) => Dist.pure (vk == k2)
  | none => Dist.pure false

/-- The `Leak.lean` attacker: secret inputs `false`/`true` at `lh`,
    fetch-back at the low label `ld`, no store interference. -/
def attacker (G : List (Principal × Nat) → Hist SM Nat Nat → Dist Bool) :
    Adversary SM Nat Nat Nat :=
  fun _ => Dist.pure (prog ld, (.bool false, lh), (.bool true, lh), fun _ _ => Dist.pure [], G)

/-- Control: the same program on a public input `true` at `ld`. -/
def honest : Adversary SM Nat Nat Nat :=
  fun _ => Dist.pure (prog ld, (.bool true, ld), (.bool true, ld), fun _ _ => Dist.pure [], guess)

/-- Close `a = b` with `Eq.refl a`, leaving the check entirely to the
    kernel.  No axioms, no native code. -/
elab "kernel_rfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  match (← Lean.instantiateMVars (← g.getType)).eq? with
  | some (_, a, _) => g.assign (← Lean.Meta.mkEqRefl a)
  | none => Lean.throwError "kernel_rfl: not an equality"

set_option maxHeartbeats 0 in
/-- World 0 of the `Leak.lean` attack: the guess is never `true`. -/
theorem leak_b0 :
    Dist.prob (ctaExp symCS symKC symCodec P0 (attacker guess) ["p"] 18 4 0 false) id
      = Frac.zero := by
  kernel_rfl

set_option maxHeartbeats 0 in
/-- World 1 (secret `true`): the guess is never `true` either.  In
    `lioModel` this probability is 1 (`leak_b1` of `Leak.lean`). -/
theorem leak_b1 :
    Dist.prob (ctaExp symCS symKC symCodec P0 (attacker guess) ["p"] 18 4 0 true) id
      = Frac.zero := by
  kernel_rfl

/-- **Regression.**  The `Leak.lean` attack guesses `true` with the same
    probability in both worlds: the fetch at `{p ∨ a}` of an entry
    stored at `{p}` fails FetchValid's `l ⊑ ld`, so only the default
    reaches `k2`. -/
theorem leak_defeated :
    Dist.prob (ctaExp symCS symKC symCodec P0 (attacker guess) ["p"] 18 4 0 false) id
      = Dist.prob (ctaExp symCS symKC symCodec P0 (attacker guess) ["p"] 18 4 0 true) id :=
  leak_b0.trans leak_b1.symm

/-- Hence the attack's CTA advantage is literally zero. -/
theorem leak_adv_zero :
    ctaAdv symCS symKC symCodec P0 (attacker guess) ["p"] 18 4 0 = Frac.zero := by
  unfold ctaAdv; rw [leak_b0, leak_b1]; rfl

set_option maxHeartbeats 0 in
/-- The regression run is not vacuous: in both worlds, with probability
    1 (the complement has no outcome), the 18 low steps pass the fetch
    and perform the final store, and the adversary opens the `k2` entry
    with the category key it unwrapped from the store. -/
theorem leak_run_reaches (b : Bool) :
    Dist.prob (ctaExp symCS symKC symCodec P0 (attacker reached) ["p"] 18 4 0 b) (!·)
      = Frac.zero := by
  cases b <;> kernel_rfl

set_option maxHeartbeats 0 in
/-- Control: the store is not simply dead.  The same program on a
    public input at `ld` fetches the value back (through `fetch_ck` on
    the store's category-key entries) and the adversary reads `true` at
    `k2` (the guess is never `false`). -/
theorem honest_roundtrip :
    Dist.prob (ctaExp symCS symKC symCodec P0 honest ["p"] 18 4 0 true) (!·) = Frac.zero := by
  kernel_rfl

#print axioms leak_defeated
#print axioms leak_adv_zero
#print axioms leak_run_reaches
#print axioms honest_roundtrip

end Regress
end KStore
