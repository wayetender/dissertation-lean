import KHeadline
import KSym

/-! # The hypotheses of the theorems over `KStore` are satisfiable

For the symbolic scheme of `KSym.lean` (used both as the encryption
scheme and as the signature scheme), a codec for key pairs and
category-key entries, the adversary keystore `{a}` and the honest
principal `p`:

* `hyps_satisfiable`: all hypotheses of `cta_le_fake` hold together,
  for every adversary whose strategies and guessers are
  sub-probabilities; `adv0` is such an adversary;
* `typed_satisfiable`: all hypotheses of the final theorem
  `cta_le_cca_typed` hold together, for every adversary that picks a
  program passing the type checker at the type of a secret bit, with
  the secret bits `false` / `true` at the label `{p}`, any
  sub-probability strategy writing labels of at most three categories
  and any guesser;
* `prog_satisfiable`: the instance for the regression program
  `Regress.prog` (store, fetch, unlabel, relabel, store). -/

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

/-! ## The final theorem -/

theorem sym_corr_ce (n : Nat) : ∀ pk sk, (pk, sk) ∈ (symCS.gen n).map Prod.fst →
    ∀ m c, c ∈ (symCS.enc pk m).map Prod.fst → symCS.dec sk c = m := by
  intro pk sk hk m c hc
  have hc' : c = .ct pk m := mem_pure hc
  subst hc'
  have he : pk = sk := by
    simp only [symCS, List.map_cons, List.map_nil, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false, Prod.mk.injEq] at hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  simp [symCS, he]

/-- The adversary that picks the program `t`, the secret bits `false`
    and `true` at the label `{p}`, the strategy `S` and the guesser `G`. -/
def bitAdv (t : Term) (S : List (Principal × (Nat × Nat)) → Strategy SM Nat (Nat × Nat))
    (G : List (Principal × (Nat × Nat)) → Hist SM Nat (Nat × Nat) → Dist Bool) :
    Adversary SM Nat (Nat × Nat) (Nat × Nat) :=
  fun _ => Dist.pure (t, (.bool false, lh), (.bool true, lh), S, G)

/-- **All hypotheses of `cta_le_cca_typed` hold together**, for every
    program that checks at the type of a secret bit, every
    sub-probability strategy that writes labels of at most three
    confidentiality categories, and every guesser. -/
theorem typed_satisfiable (t : Term) (An : Typing.Ann) (N : Nat)
    (S : List (Principal × (Nat × Nat)) → Strategy SM Nat (Nat × Nat))
    (G : List (Principal × (Nat × Nat)) → Hist SM Nat (Nat × Nat) → Dist Bool)
    (hSsub : ∀ keys h, Sub (S keys h))
    (hG1 : ∀ keys h, Dist.prob (G keys h) (fun b => b) ≤ Frac.one)
    (hSB : ∀ keys h ext, ext ∈ (S keys h).map Prod.fst →
      ∀ m l vk, Interaction.putBits m l vk ∈ ext → l.C.length ≤ 3)
    (j fuel n : Nat) (hN : N ≤ fuel)
    (hW : Typing.WT An Typing.Demo.la 3 N (.labeled .bool lh) t = true) :
    ctaAdv (pairCS symCS symCS) pairKC symCodec P0 (bitAdv t S G) ["p"] j fuel n ≤
      ctaBound symCS symCS pairKC symCodec P0 (bitAdv t S G) ["p"] j fuel 3 n .junk := by
  refine cta_le_cca_typed symCS symCS pairKC symCodec P0 _ ["p"] j fuel 3 n .junk (weight_gen n)
    (fun _ _ => weight_pure _) (fun _ _ => weight_pure _) (sym_corr_ce n) (fun _ => rfl)
    (fun p hp => by
      have : p = "p" := by simpa using hp
      subst this; simp [P0, domPrins])
    ⟨fun h => (by cases h), trivial⟩
    (fun e he => by
      have : e = ("a", ((7, 7), some (7, 7))) := by simpa [P0] using he
      subst this; rfl)
    (by simp [P0]) sym_sub ?_ ?_ (fun _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => rfl)
  · intro pubs ch hch
    rw [mem_pure hch]
    exact ⟨fun h => hSsub _ h, fun h => hG1 _ h⟩
  · intro P' _ ch hch
    have := mem_pure hch; subst this
    refine ⟨⟨rfl, rfl, fun hc => ?_⟩, ⟨An, N, hN, hW, hW⟩, hSB⟩
    exfalso
    have := hc (fun p => p == "a")
      (by simp [P0, authorityLabel, maxFormula, privPrins, evalCNF, evalClause])
    simp [lh, evalCNF, evalClause] at this

/-- The regression program (store the input at `k`; fetch `k`; unlabel;
    relabel; store at `k2`) passes the checker at the type of a secret bit. -/
theorem prog_WT : Typing.WT Typing.Demo.AB Typing.Demo.la 3 0 (.labeled .bool lh) (prog ld) = true :=
  Typing.Demo.prog_WT

/-- **The final bound for the regression program**, for every number
    of low steps, fuel and security parameter. -/
theorem prog_satisfiable (j fuel n : Nat) :
    ctaAdv (pairCS symCS symCS) pairKC symCodec P0
        (bitAdv (prog ld) (fun _ _ => Dist.pure []) (fun _ _ => Dist.pure true)) ["p"] j fuel n ≤
      ctaBound symCS symCS pairKC symCodec P0
        (bitAdv (prog ld) (fun _ _ => Dist.pure []) (fun _ _ => Dist.pure true)) ["p"] j fuel 3 n
        .junk :=
  typed_satisfiable (prog ld) Typing.Demo.AB 0 (fun _ _ => Dist.pure []) (fun _ _ => Dist.pure true)
    (fun _ _ => Sub.pure _)
    (fun _ _ => Frac.le_refl _)
    (fun _ _ ext hext m l vk hm => by have := mem_pure hext; subst this; cases hm)
    j fuel n (Nat.zero_le _) prog_WT

end KStore.Example

#print axioms KStore.Example.hyps_satisfiable
#print axioms KStore.Example.typed_satisfiable
#print axioms KStore.Example.prog_satisfiable
