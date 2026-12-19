import Store
import Lean.Elab.Tactic

/-! # A symbolic cryptosystem and codecs

Instances used by the regression checks (`StoreTests.lean`) and by the
satisfiability example (`Example.lean`). -/

namespace Store
namespace Regress

/-- Symbolic messages: payloads, bundles, ciphertexts under a key id,
    encoded private keys and encoded category-key entries. -/
inductive SM where
  | pay : Val × Val × Nat → SM
  | bun : SM → List Nat → SM
  | ct : Nat → SM → SM
  | key : Nat → SM
  | ck : Clause → Nat → List (Principal × SM) → SM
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

def symKC : KCodec SM Nat Nat where
  encSK := .key
  decSK := fun m => match m with | .key k => some k | _ => none
  decSK_encSK := fun _ => rfl
  encCK := fun x => .ck x.1 x.2.1 x.2.2
  encCK_inj := fun a b h => by
    obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b
    simp only [SM.ck.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; rfl

/-- Close `a = b` with `Eq.refl a`, leaving the check entirely to the
    kernel.  No axioms, no native code. -/
elab "kernel_rfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  match (← Lean.instantiateMVars (← g.getType)).eq? with
  | some (_, a, _) => g.assign (← Lean.Meta.mkEqRefl a)
  | none => Lean.throwError "kernel_rfl: not an equality"

end Regress
end Store
