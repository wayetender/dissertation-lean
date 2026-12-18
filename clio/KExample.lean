import KWrap
import KSym

/-! # The hypotheses of `KStore.cta_le_fake` are satisfiable

For the symbolic scheme of `KSym.lean` (used both as the encryption
scheme and as the signature scheme), a codec for key pairs and
category-key entries, the adversary keystore `{a}` and the honest
principal `p`, all hypotheses of `cta_le_fake` hold together, for every
adversary whose strategies and guessers are sub-probabilities
(`hyps_satisfiable`); `adv0` is such an adversary. -/

namespace KStore.Example
open KStore Regress OP GP CCA

noncomputable instance : DecidableEq SM := fun _ _ => Classical.propDecidable _
instance : Inhabited SM := ⟨.junk⟩

/-- Key pairs and category-key entries as symbolic messages. -/
def pairKC : KCodec SM (Nat × Nat) (Nat × Nat) where
  encSK := fun k => .bun (.key k.1) [k.2]
  decSK := fun m => match m with
    | .bun (.key a) [b] => some (a, b)
    | _ => none
  decSK_encSK := fun _ => rfl
  encCK := fun x => .bun (.ck x.1 x.2.1.1 x.2.2) [x.2.1.2]
  encCK_inj := fun a b h => by
    obtain ⟨a1, ⟨a2, a2'⟩, a3⟩ := a; obtain ⟨b1, ⟨b2, b2'⟩, b3⟩ := b
    simp only [SM.bun.injEq, SM.ck.injEq, List.cons.injEq, and_true] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h; rfl

def P0 : Keystore (Nat × Nat) (Nat × Nat) := [("a", ((7, 7), some (7, 7)))]

theorem weight_gen (n : Nat) : Dist.totalWeight (symCS.gen n) ≈ Frac.one :=
  show (Dist.totalWeight (symCS.gen n)).num * Frac.one.den =
    Frac.one.num * (Dist.totalWeight (symCS.gen n)).den from rfl

theorem weight_pure {α : Type} (a : α) : Dist.totalWeight (Dist.pure a) ≈ Frac.one := by
  show (1 * 1 + 0 * 1) * 1 = 1 * (1 * 1); rfl

theorem mem_pure {α : Type} {x a : α} (h : x ∈ (Dist.pure a).map Prod.fst) : x = a := by
  simpa [Dist.pure] using h

theorem sym_corr (n : Nat) : ∀ pk sk, (pk, sk) ∈ ((pairCS symCS symCS).gen n).map Prod.fst →
    ∀ m c, c ∈ ((pairCS symCS symCS).enc pk m).map Prod.fst → (pairCS symCS symCS).dec sk c = m := by
  intro pk sk hk m c hc
  have hc' : c = .ct pk.1 m := mem_pure hc
  subst hc'
  simp only [pairCS] at hk
  obtain ⟨e, he, hk⟩ := (mem_bind_fst _ _ _).mp hk
  obtain ⟨s, -, hk⟩ := (mem_bind_fst _ _ _).mp hk
  have hk' := mem_pure hk
  simp only [Prod.mk.injEq] at hk'
  obtain ⟨rfl, rfl⟩ := hk'
  have he' : e.1 = e.2 := by
    simp only [symCS, List.map_cons, List.map_nil, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl
  simp [pairCS, symCS, he']

theorem sym_sub : CSSub (pairCS symCS symCS) where
  gen := fun n => Sub.of_weight (Dist.totalWeight_bind_eq_one (weight_gen n) fun _ _ =>
    Dist.totalWeight_bind_eq_one (weight_gen n) fun _ _ => weight_pure _)
  enc := fun _ _ => Sub.pure _
  sign := fun _ _ => Sub.pure _

/-- **All hypotheses of `cta_le_fake` hold together.** -/
theorem hyps_satisfiable (A : Adversary SM Nat (Nat × Nat) (Nat × Nat)) (hA : A.Sub P0)
    (q j fuel n : Nat) :
    ctaAdv (pairCS symCS symCS) pairKC symCodec P0 A ["p"] j fuel n ≤
      Frac.add
        (Frac.absDiff
          (Dist.prob (ctaIdeal (pairCS symCS symCS) pairKC symCodec P0 A ["p"] j fuel n .junk q false) id)
          (Dist.prob (ctaIdeal (pairCS symCS symCS) pairKC symCodec P0 A ["p"] j fuel n .junk q true) id))
        (Frac.add
          (Frac.add
            (Frac.sum ((List.range 1).map fun i =>
              EUF.eufAdv symCS n (forgerAt symCS symCS pairKC symCodec n (P0 := P0) .junk A j fuel
                ["p"] i false)))
            (Frac.sum ((List.range 1).map fun i =>
              EUF.eufAdv symCS n (forgerAt symCS symCS pairKC symCodec n (P0 := P0) .junk A j fuel
                ["p"] i true))))
          (Frac.add
            (Frac.mul ⟨(1 + 1) * (q + 1), 1, Nat.one_pos⟩
              (ccaAdvantage symCS (cStar symCS (1 + 1)
                (fun pks => toC (wrapAdv symCS symCS pairKC symCodec n P0 .junk A ["p"] j fuel q false)
                  pks 0 (q + 1)) (Nat.succ_pos _) (Nat.succ_pos _) n) n))
            (Frac.mul ⟨(1 + 1) * (q + 1), 1, Nat.one_pos⟩
              (ccaAdvantage symCS (cStar symCS (1 + 1)
                (fun pks => toC (wrapAdv symCS symCS pairKC symCodec n P0 .junk A ["p"] j fuel q true)
                  pks 0 (q + 1)) (Nat.succ_pos _) (Nat.succ_pos _) n) n)))) :=
  cta_le_fake symCS symCS pairKC symCodec n .junk A ["p"] j fuel q (weight_gen n)
    (fun _ _ => weight_pure _) (sym_corr n) (fun _ => rfl)
    (fun p hp => by
      have : p = "p" := by simpa using hp
      subst this; simp [P0, domPrins])
    ⟨fun h => (by cases h), trivial⟩
    (fun e he => by
      have : e = ("a", ((7, 7), some (7, 7))) := by simpa [P0] using he
      subst this; rfl)
    sym_sub hA

/-- An adversary: store the secret bit at the label readable by `p`
    only; no interference with the store; a constant guess. -/
def adv0 : Adversary SM Nat (Nat × Nat) (Nat × Nat) := fun _ =>
  Dist.pure (.lam (.store (.val kk) (.var 0)), (.bool false, lh), (.bool true, lh),
    fun _ _ => Dist.pure [], fun _ _ => Dist.pure true)

theorem adv0_sub : adv0.Sub P0 := by
  intro pubs ch hch
  rw [mem_pure hch]
  exact ⟨fun _ => Sub.pure _, fun _ => Frac.le_refl _⟩

end KStore.Example

#print axioms KStore.Example.hyps_satisfiable
