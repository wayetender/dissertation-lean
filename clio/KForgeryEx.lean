import KForgeryThm
import KExample

/-! # Theorem 5.4 over `KStore`: examples

For the symbolic scheme of `KSym.lean` with key pairs (`pairCS`,
`KStore.Example.pairKC`), the adversary keystore `{a}` and the honest
principal `p`:

* `forger_wins`: against a signature scheme that accepts everything,
  an adversary wins the experiment with probability 1 by writing its
  own category-key entry for `{p}` (wrapped to `p`'s public key, with a
  made-up signature) and an entry signed with that key: the statement
  is not vacuous.  No category key is created by the runtime, so the
  bound for `K = 0` applies (`forger_bound`): the forger `lfF` against
  `p`'s principal signing key and the wrap adversary account for it;
* `literal_win`, `literal_no_forgery`: the literal statement of the
  dissertation fails on this model too: stripping the `{a}` encryption
  layer of a phase-1 entry yields a new valid labeled bitstring of
  `p`-integrity, although no payload is new;
* `hyps_satisfiable` (with `attacker_sub`, `attacker_compFree`): all
  hypotheses of `lfK_le_euf_cca` hold together. -/

namespace KForgery.Ex
open KStore OP GP EUF CCA
open KStore.Regress (SM symCS symCodec)
open KStore.Example (pairKC P0)

/-- A signature scheme that accepts everything. -/
def trivSig : Cryptosystem SM SM Nat Nat Nat := { symCS with verify := fun _ _ _ => true }

/-- Readable by `a`, integrity `p`. -/
def l1 : Label := ⟨[["a"]], [["p"]], [["p"]]⟩
/-- Public, integrity `p`. -/
def l2 : Label := ⟨[], [["p"]], [["p"]]⟩
def kk : Val := .str "k"

/-- Phase-1 term: store `⟨true : l1⟩` at `k`. -/
def t1 : Term := .store (.val kk) (.val (.labeled (.bool true) l1))
/-- An inert term. -/
def idle : Term := .ret (.val .unit)

/-! ## The experiment can be won -/

/-- Write a category-key entry for `{p}` with the key pair `(9, 9)`,
    wrapped to `p`'s public encryption key, with a made-up signature;
    then an entry at `l2` with a made-up payload and signature. -/
def forgeS (pubs : List (Nat × Nat)) (_ : List (Principal × (Nat × Nat)))
    (_ : Hist SM Nat (Nat × Nat)) : Dist (Hist SM Nat (Nat × Nat)) :=
  Dist.pure (match pubs with
    | [_, pkp] =>
        [.putCK ["p"] (9, 9) [("p", .ct pkp.1 (.bun (.key 9) [9]))] (some 0),
         .putBits (.bun (.pay (.bool false, kk, 9)) [0]) l2 kk]
    | _ => [])

def forger : LFAdversary SM Nat (Nat × Nat) (Nat × Nat) := fun pubs =>
  Dist.pure (idle, (fun _ _ => Dist.pure []), fun _ _ => Dist.pure (idle, forgeS pubs))

set_option maxHeartbeats 0 in
/-- **Non-vacuity.**  Against a signature scheme that accepts
    everything, `forger` wins with probability 1, without any category
    key being created by the runtime. -/
theorem forger_wins :
    lfAdvK (pairCS symCS trivSig) pairKC symCodec 0 P0 forger "p" 1 1 2 0 ≈ Frac.one := by
  show Frac.num _ * Frac.den _ = Frac.num _ * Frac.den _
  kernel_rfl

/-! ## The hypotheses -/

theorem pair_corr (sg : Cryptosystem SM SM Nat Nat Nat) (n : Nat) :
    ∀ pk sk, (pk, sk) ∈ ((pairCS symCS sg).gen n).map Prod.fst →
    ∀ m c, c ∈ ((pairCS symCS sg).enc pk m).map Prod.fst → (pairCS symCS sg).dec sk c = m := by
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

theorem triv_sub : CSSub (pairCS symCS trivSig) where
  gen := fun n => Sub.of_weight (Dist.totalWeight_bind_eq_one (KStore.Example.weight_gen n)
    fun _ _ => Dist.totalWeight_bind_eq_one (KStore.Example.weight_gen n) fun _ _ =>
      KStore.Example.weight_pure _)
  enc := fun _ _ => Sub.pure _
  sign := fun _ _ => Sub.pure _

theorem p_fresh : "p" ∉ domPrins P0 := by decide

theorem P0_priv : ∀ e ∈ P0, e.2.2.isSome = true := fun e he => by
  have : e = ("a", ((7, 7), some (7, 7))) := by simpa [P0] using he
  subst this; rfl

theorem forger_sub : LFAdversary.Sub P0 forger := by
  intro pubs a ha
  rw [mem_pure ha]
  refine ⟨fun _ => Sub.pure _, fun _ => Sub.pure _, fun h a' ha' h' => ?_⟩
  rw [mem_pure ha']
  exact Sub.pure _

theorem forger_compFree : LFAdversary.CompFree P0 forger := by
  intro pubs a ha h a' ha'
  rw [mem_pure ha] at ha'
  rw [mem_pure ha']; rfl

/-- **The bound is not vacuous**: for `forger` against the scheme that
    accepts everything it is at least 1.  With `K = 0` it consists of
    the EUF-CMA advantage of the forger `lfF` against `p`'s principal
    signing key and the IND-CCA2 term. -/
theorem forger_bound :
    Frac.one ≤ lfBound symCS trivSig pairKC symCodec 0 P0 .junk forger "p" 1 1 2 0 :=
  Frac.le_trans (Frac.le_of_equiv (Frac.equiv_symm forger_wins))
    (lfK_le_euf_cca symCS trivSig pairKC symCodec 0 P0 .junk forger "p" 1 1 2 0
      (KStore.Example.weight_gen 0) (fun _ _ => KStore.Example.weight_pure _)
      (pair_corr trivSig 0) (fun _ => rfl) p_fresh P0_priv triv_sub forger_sub forger_compFree)

/-! ## The literal statement is false -/

/-- The literal winning condition, with freshness tested on the label
    only (computable; it implies `lfWinLit`). -/
def lfWinLitL {Msg Sig PK SK : Type} (ks : KS Msg Sig PK SK) (cs : Cryptosystem Msg Msg Sig PK SK)
    (codec : Codec Msg Sig) (D : Nat → Msg → Msg) (p : Principal) (y : Out Msg Sig PK) : Bool :=
  y.2.1.hist.any fun
    | .putBits c l _ => l.I.any (fun cl => cl.all (· == p)) &&
        (openEntry ks cs codec D y.2.1.log y.2.1.hist c l).isSome &&
        !(y.1.1.hist.any fun
          | .putBits _ l' _ => decide (l' = l)
          | _ => false)
    | _ => false

theorem lfWinLitL_lit {Msg Sig PK SK : Type} [DecidableEq Msg] (ks : KS Msg Sig PK SK)
    (cs : Cryptosystem Msg Msg Sig PK SK) (codec : Codec Msg Sig) (D : Nat → Msg → Msg)
    (p : Principal) (y : Out Msg Sig PK) (h : lfWinLitL ks cs codec D p y = true) :
    lfWinLit ks cs codec D p y = true := by
  simp only [lfWinLitL, List.any_eq_true] at h
  obtain ⟨it, hit, h⟩ := h
  refine List.any_eq_true.mpr ⟨it, hit, ?_⟩
  cases it with
  | skip => cases h
  | putCK _ _ _ _ => cases h
  | putBits c l vk =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      refine ⟨h.1, ?_⟩
      cases hx : (y.1.1.hist.any fun
          | .putBits c' l' _ => decide (c' = c ∧ l' = l)
          | _ => false) with
      | false => exact hx
      | true =>
          obtain ⟨it', hit', h'⟩ := List.any_eq_true.mp hx
          have : (y.1.1.hist.any fun
              | .putBits _ l' _ => decide (l' = l)
              | _ => false) = true := List.any_eq_true.mpr ⟨it', hit', by
            cases it' with
            | skip => cases h'
            | putCK _ _ _ _ => cases h'
            | putBits c' l' vk' => simp only [decide_eq_true_eq] at h' ⊢; exact h'.2⟩
          rw [this] at h; cases h.2

/-- Unwrap the `{a}` category key from its store entry with the
    adversary's principal key, strip the `{a}` encryption layer of the
    first stored bitstring and put the result at `l2`. -/
def strip (keys : List (Principal × (Nat × Nat))) (h : Hist SM Nat (Nat × Nat)) :
    Dist (Hist SM Nat (Nat × Nat)) :=
  Dist.pure
    (match lastCK h ["a"], keys,
        h.findSome? (fun i => match i with | .putBits c _ _ => some c | _ => none) with
     | some (_, _, ws, _), (_, sk) :: _, some c =>
         match ws.lookup "a" with
         | some w =>
             match pairKC.decSK (symCS.dec sk.1 w) with
             | some ck => [.putBits (symCS.dec ck.1 c) l2 kk]
             | none => []
         | none => []
     | _, _, _ => [])

/-- Phase 1 runs `t1` and leaves the store alone; phase 2 runs an inert
    term with the strategy `strip`. -/
def attacker : LFAdversary SM Nat (Nat × Nat) (Nat × Nat) := fun _ =>
  Dist.pure (t1, (fun _ _ => Dist.pure []), fun _ _ => Dist.pure (idle, strip))

set_option maxHeartbeats 0 in
theorem literal_winL :
    Dist.prob (lfRun (pairCS symCS symCS) pairKC symCodec 0 P0 attacker "p" 1 1 2)
      (fun r => lfWinLitL (ksReal (pairCS symCS symCS) pairKC (P0 ++ r.1)) (pairCS symCS symCS)
        symCodec (fun _ m => m) "p" r.2.1) ≈ Frac.one := by
  show Frac.num _ * Frac.den _ = Frac.num _ * Frac.den _
  kernel_rfl

/-- **The literal statement of Theorem 5.4 fails on this model too**:
    `attacker` wins the literal experiment with probability 1 ... -/
theorem literal_win :
    Frac.one ≤ Dist.prob (lfRun (pairCS symCS symCS) pairKC symCodec 0 P0 attacker "p" 1 1 2)
      (fun r => lfWinLit (ksReal (pairCS symCS symCS) pairKC (P0 ++ r.1)) (pairCS symCS symCS)
        symCodec (fun _ m => m) "p" r.2.1) :=
  Frac.le_trans (Frac.le_of_equiv (Frac.equiv_symm literal_winL))
    (Forgery.prob_mono fun _ _ h => lfWinLitL_lit _ _ _ _ _ _ h)

set_option maxHeartbeats 0 in
/-- ... although no `p`-integrity payload is new: the corrected winning
    condition never holds. -/
theorem literal_no_forgery :
    lfAdvP (pairCS symCS symCS) pairKC symCodec 0 P0 attacker "p" 1 1 2 = Frac.zero := by
  kernel_rfl

/-! ## The hypotheses are satisfiable -/

theorem attacker_sub : LFAdversary.Sub P0 attacker := by
  intro pubs a ha
  rw [mem_pure ha]
  refine ⟨fun _ => Sub.pure _, fun _ => Sub.pure _, fun h a' ha' h' => ?_⟩
  rw [mem_pure ha']
  exact Sub.pure _

theorem attacker_compFree : LFAdversary.CompFree P0 attacker := by
  intro pubs a ha h a' ha'
  rw [mem_pure ha] at ha'
  rw [mem_pure ha']; rfl

/-- **All hypotheses of `lfK_le_euf_cca` hold together**, for every
    adversary whose strategies are sub-probabilities and whose phase-2
    terms are `comp`-free (such as `attacker`: `attacker_sub`,
    `attacker_compFree`). -/
theorem hyps_satisfiable (A : LFAdversary SM Nat (Nat × Nat) (Nat × Nat)) (hA : A.Sub P0)
    (hA2 : LFAdversary.CompFree P0 A) (K j j' fuel n : Nat) :
    lfAdvK (pairCS symCS symCS) pairKC symCodec n P0 A "p" j j' fuel K ≤
      lfBound symCS symCS pairKC symCodec n P0 .junk A "p" j j' fuel K :=
  lfK_le_euf_cca symCS symCS pairKC symCodec n P0 .junk A "p" j j' fuel K
    (KStore.Example.weight_gen n) (fun _ _ => KStore.Example.weight_pure _)
    (pair_corr symCS n) (fun _ => rfl) p_fresh P0_priv KStore.Example.sym_sub hA hA2

end KForgery.Ex

#print axioms KForgery.Ex.forger_wins
#print axioms KForgery.Ex.forger_bound
#print axioms KForgery.Ex.literal_win
#print axioms KForgery.Ex.literal_no_forgery
#print axioms KForgery.Ex.hyps_satisfiable
