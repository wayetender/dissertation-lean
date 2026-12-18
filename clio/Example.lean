import Headline

/-! # The hypotheses of `Sim.cta_le_cca` are satisfiable

The program `λx. store "k" x` — store the (secret) input — satisfies
`Sim.Good` for flat inputs (`storeProg_good`), so every adversary that
chooses it, with any guesser and any strategy writing labels of at most
`B` categories, satisfies `Sim.ChoiceOK`.  `secretStore_le_cca`
instantiates the headline theorem for the secret bit at label `{p}`
against the adversary principal `a` (the labels of `Store.Regress`).

The equal-length hypotheses (`EncLenReg`, `ChoiceLen`) are witnessed
twice: `hyps_satisfiable` for any codec with the constant length, and
`hyps_satisfiable_len` for a codec with a faithful length function
(string lengths count), for which the two secret bits serialise to equal
lengths although `PayLenReg` fails (`not_payLenReg`). -/

namespace Sim.Example
open OP Store CCA Sim

def kk : Val := .str "k"

/-- `λx. store "k" x`. -/
def prog : Term := .lam (.store (.val kk) (.var 0))

/-- The configurations of a run of `prog` on `⟨v : l⟩`. -/
def Sh (lc lr : Label) (v : Val) (l : Label) (c : LIOCfg) : Prop :=
  c = ⟨lc, lr, .app prog (.val (.labeled v l))⟩ ∨
  c = ⟨lc, lr, .store (.val kk) (.val (.labeled v l))⟩ ∨
  c = ⟨lc, lr, .ret (.val .unit)⟩ ∨
  c = ⟨lc, lr, .done (.val .unit)⟩

variable {ell lc lr : Label} {v : Val} {l : Label}

theorem Sh_step (F : NI.Oracle) {c : LIOCfg} (h : Sh lc lr v l c) :
    Sh lc lr v l (NI.step ell F c) := by
  rcases h with rfl | rfl | rfl | rfl
  · right; left
    simp [NI.step, findRedex, isRedex, findRedexInner, NI.redexStep, pureStep, isValue,
      Term.subst, Term.shift, plug, prog]
  · by_cases hg : (labelLeDec lc ell && labelLeDec lc l) = true
    · right; right; left
      simp [NI.step, findRedex, isRedex, findRedexInner, NI.redexStep, isValue, plug, hg]
    · right; left
      simp [NI.step, findRedex, isRedex, findRedexInner, NI.redexStep, isValue, plug, hg]
  · right; right; right
    simp [NI.step, findRedex, isRedex, findRedexInner, NI.redexStep, pureStep, isValue, plug]
  · right; right; right
    simp [NI.step, findRedex, isRedex, findRedexInner, NI.redexStep, pureStep, isValue, plug]

theorem Sh_iter (F : NI.Oracle) : ∀ (i : Nat) {c : LIOCfg}, Sh lc lr v l c →
    Sh lc lr v l (NI.iter ell F i c)
  | 0, _, h => h
  | i + 1, _, h => Sh_iter F i (Sh_step F h)

theorem Sh_run (F : NI.Oracle) : ∀ (n : Nat) {c : LIOCfg}, Sh lc lr v l c →
    Sh lc lr v l (NI.run ell F n c)
  | 0, _, h => h
  | n + 1, c, h => by
      simp only [NI.run]
      split
      · exact h
      · exact Sh_run F n (Sh_step F h)

theorem Sh_lcur {c : LIOCfg} (h : Sh lc lr v l c) : c.lcur = lc := by
  rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem compTriples_plug_comp (E : ECtx) (l1 l3 l2 : Label) (u : Term) :
    compTriples (plug E (.comp l1 l3 l2 u)) ≠ [] := by
  induction E <;> simp_all [plug, compTriples]

theorem Sh_nocomp {c : LIOCfg} (h : Sh lc lr v l c) (E : ECtx) (l1 l3 l2 : Label) (u : Term) :
    c.term ≠ plug E (.comp l1 l3 l2 u) := by
  intro he
  have hc := compTriples_plug_comp E l1 l3 l2 u
  rw [← he] at hc
  rcases h with rfl | rfl | rfl | rfl <;> simp [compTriples, prog] at hc

theorem Sh_store {c : LIOCfg} (h : Sh lc lr v l c) {E : ECtx} {k' v' : Val} {l' : Label}
    (hf : findRedex c.term = some (E, .store (.val k') (.val (.labeled v' l')))) :
    k' = kk ∧ v' = v ∧ l' = l := by
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [findRedex, isRedex, findRedexInner, isValue, prog] at hf
  exact ⟨hf.2.1.symm, hf.2.2.1.symm, hf.2.2.2.symm⟩

theorem Sh_nofetch {c : LIOCfg} (h : Sh lc lr v l c) : FlatFetch c := by
  intro E k vd ld hf
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [findRedex, isRedex, findRedexInner, isValue, prog] at hf

theorem Sh_reach {ell : Label} {fuel : Nat} {lc lr : Label} {v0 v1 : Val} {l : Label}
    {c0 c1 : LIOCfg} (h : Reach ell fuel ⟨lc, lr, .app prog (.val (.labeled v0 l))⟩
      ⟨lc, lr, .app prog (.val (.labeled v1 l))⟩ c0 c1) : Sh lc lr v0 l c0 ∧ Sh lc lr v1 l c1 := by
  induction h with
  | init => exact ⟨.inl rfl, .inl rfl⟩
  | step _ F0 F1 _ _ _ ih => exact ⟨Sh_run F0 fuel (Sh_step F0 ih.1), Sh_run F1 fuel (Sh_step F1 ih.2)⟩

/-- **`prog` is `Good`** from any low starting label, for flat inputs
    and a label of at most `B` categories. -/
theorem storeProg_good (ell : Label) (fuel B : Nat) (lc lr : Label)
    (hlc : labelLeDec lc ell = true) (v0 v1 : Val) (l : Label) (hf0 : NI.flat v0 = true)
    (hf1 : NI.flat v1 = true) (hsz : l.I.length + l.C.length ≤ B) :
    Good ell fuel B ⟨lc, lr, .app prog (.val (.labeled v0 l))⟩
      ⟨lc, lr, .app prog (.val (.labeled v1 l))⟩ := by
  refine ⟨fun c0 c1 hr F0 F1 _ _ _ => ?_⟩
  obtain ⟨h0, h1⟩ := Sh_reach hr
  refine ⟨?_, ?_, ?_, ?_, ?_, fun i _ => Sh_nofetch (Sh_iter F0 i h0),
    fun i _ => Sh_nofetch (Sh_iter F1 i h1)⟩
  · intro i j E E' l1 l3 l2 w0 w1 _ _ _ ht _
    exact absurd ht (Sh_nocomp (Sh_iter F0 i h0) E l1 l3 l2 _)
  · rw [Sh_lcur (Sh_run F0 fuel (Sh_step F0 h0))]; exact hlc
  · rw [Sh_lcur (Sh_run F1 fuel (Sh_step F1 h1))]; exact hlc
  · intro E k' v' l' hf _
    obtain ⟨rfl, rfl, rfl⟩ := Sh_store h0 hf
    exact ⟨rfl, hf0, hsz⟩
  · intro E k' v' l' hf _
    obtain ⟨rfl, rfl, rfl⟩ := Sh_store h1 hf
    exact ⟨rfl, hf1, hsz⟩

/-! ## A concrete instance: a secret bit at `{p}` against principal `a` -/

/-- Secret: readable by `p` only (as `Store.Regress.lh`). -/
def lh : Label := ⟨[["p"]], [["a"], ["p"]], [["a"], ["p"]]⟩

/-- The adversary: store the secret bit `false` / `true` at `{p}`; any
    strategy and any guesser. -/
def secretStore {Msg PK SK : Type} (S : List (Clause × SK) → Strategy Msg PK)
    (G : List (Clause × SK) → Hist Msg PK → Dist Bool) : Adversary Msg PK SK :=
  fun _ => Dist.pure (prog, (.bool false, lh), (.bool true, lh), S, G)

/-- **The headline bound for `secretStore`.**  For every encryption
    scheme `ce` (weight-one `gen`/`enc`, correct decryption), signature
    scheme `sg` (weight-one `sign`), adversary key pair for `a`, honest
    principal `p`, strategy writing labels of at most three
    confidentiality categories, and guesser — provided encryption is
    length-regular and the two bits serialise to equal lengths. -/
theorem secretStore_le_cca {Msg Sig PKe SKe PKs SKs : Type} [DecidableEq Msg] [Inhabited Msg]
    (ce : Cryptosystem Msg Msg Sig PKe SKe) (sg : Cryptosystem Msg Msg Sig PKs SKs)
    (codec : Codec Msg Sig) (pka : PKe × PKs) (ska : SKe × SKs)
    (S : List (Clause × (SKe × SKs)) → Strategy Msg (PKe × PKs))
    (G : List (Clause × (SKe × SKs)) → Hist Msg (PKe × PKs) → Dist Bool) (j fuel n : Nat)
    (hG : Dist.totalWeight (ce.gen n) ≈ Frac.one)
    (hE : ∀ pk m, Dist.totalWeight (ce.enc pk m) ≈ Frac.one)
    (hS : ∀ sk m, Dist.totalWeight (sg.sign sk m) ≈ Frac.one)
    (hcorr : ∀ pk sk, (pk, sk) ∈ (ce.gen n).map Prod.fst → ∀ m c,
      c ∈ (ce.enc pk m).map Prod.fst → ce.dec sk c = m)
    (hSB : ∀ keys h ext, ext ∈ (S keys h).map Prod.fst →
      ∀ m l vk, Interaction.putBits m l vk ∈ ext → l.C.length ≤ 3)
    (hlenE : EncLenReg ce)
    (hlenB : ∀ (k : Val) (ver : Nat) (s0 s1 : List Sig), s0.length = s1.length →
      ce.len (codec.bundle (codec.encode (.bool false, k, ver)) s0) =
        ce.len (codec.bundle (codec.encode (.bool true, k, ver)) s1)) :
    ctaAdv (pairCS ce sg) codec [("a", (pka, some ska))] (secretStore S G) ["p"] j fuel n ≤
      Frac.mul ⟨(j * 3 + 1) * (j * qLow fuel 3 + 1), 1, Nat.one_pos⟩
        (ccaAdvantage ce (cStar ce (j * 3 + 1)
          (fun pks => toC (simProg ce sg codec [("a", (pka, some ska))] (secretStore S G) ["p"]
            j fuel 3 n) pks 0 (j * qLow fuel 3 + 1))
          (Nat.succ_pos _) (Nat.succ_pos _) n) n) := by
  refine cta_le_cca ce sg codec _ _ _ j fuel 3 n hG hE hS hcorr (by simp [domPrins]) (by simp) ?_
    hlenE ?_
  case refine_2 =>
    intro P' _ ch hch c0 c1 hr _ E0 E1 k v0 v1 l hf0 hf1 _ _ ver s0 s1 hs
    have := mem_pure hch; subst this
    obtain ⟨h0, h1⟩ := Sh_reach hr
    obtain ⟨rfl, rfl, -⟩ := Sh_store h0 hf0
    obtain ⟨-, rfl, -⟩ := Sh_store h1 hf1
    exact hlenB _ _ _ _ hs
  intro P' hP' ch hch
  have := mem_pure hch; subst this
  -- the generated keystore is `[("p", (pk, some sk))]`
  have hP : ∃ pk sk, P' = [("p", (pk, some sk))] := by
    simp only [genKeystoreOf] at hP'
    rw [mem_bind_fst] at hP'
    obtain ⟨⟨pk, sk⟩, -, hP'⟩ := hP'
    simp only [Dist.bind_pure_left_dist] at hP'
    exact ⟨pk, sk, mem_pure hP'⟩
  obtain ⟨pk, sk, rfl⟩ := hP
  refine ⟨⟨rfl, rfl, fun hc => ?_⟩, rfl, ?_, hSB⟩
  · exfalso
    have := hc (fun p => p == "a")
      (by simp [authorityLabel, maxFormula, privPrins, evalCNF, evalClause])
    simp [lh, evalCNF, evalClause] at this
  · have hlow : labelLeDec (startLabel ([("a", (pka, some ska))] ++ [("p", (pk, some sk))]))
        (authorityLabel [("a", (pka, some ska))]) = true := by
      show labelLeDec ⟨[["a", "p"]], [["a"], ["p"]], [["a"], ["p"]]⟩ ⟨[["a"]], [["a"]], [["a"]]⟩ = true
      decide
    exact storeProg_good _ fuel 3 _ _ hlow _ _ lh rfl rfl (by decide)

/-- A trivial (insecure, but weight-one and correct) scheme, with an
    arbitrary length function. -/
def idCS (Msg : Type) (len : Msg → Nat := fun _ => 0) : Cryptosystem Msg Msg Unit Unit Unit where
  gen := fun _ => Dist.pure ((), ())
  enc := fun _ m => Dist.pure m
  dec := fun _ c => c
  sign := fun _ _ => Dist.pure ()
  verify := fun _ _ _ => true
  len := len

/-- **All hypotheses of the headline theorem hold together**: with the
    trivial scheme and the silent strategy, `secretStore_le_cca` has no
    hypothesis left. -/
theorem hyps_satisfiable {Msg : Type} [DecidableEq Msg] [Inhabited Msg] (codec : Codec Msg Unit)
    (G : List (Clause × (Unit × Unit)) → Hist Msg (Unit × Unit) → Dist Bool) (j fuel n : Nat) :
    ctaAdv (pairCS (idCS Msg) (idCS Msg)) codec [("a", (((), ()), some ((), ())))]
        (secretStore (fun _ _ => Dist.pure []) G) ["p"] j fuel n ≤
      Frac.mul ⟨(j * 3 + 1) * (j * qLow fuel 3 + 1), 1, Nat.one_pos⟩
        (ccaAdvantage (idCS Msg) (cStar (idCS Msg) (j * 3 + 1)
          (fun pks => toC (simProg (idCS Msg) (idCS Msg) codec [("a", (((), ()), some ((), ())))]
            (secretStore (fun _ _ => Dist.pure []) G) ["p"] j fuel 3 n) pks 0
            (j * qLow fuel 3 + 1))
          (Nat.succ_pos _) (Nat.succ_pos _) n) n) :=
  secretStore_le_cca (idCS Msg) (idCS Msg) codec _ _ _ G j fuel n (Frac.equiv_refl _)
    (fun _ _ => Frac.equiv_refl _) (fun _ _ => Frac.equiv_refl _)
    (fun _ _ _ m c hc => mem_pure hc)
    (fun _ _ ext hext m l vk hm => by have := mem_pure hext; subst this; cases hm)
    (fun _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)

/-! ## A witness with a faithful length function -/

/-- Messages of a transparent codec: payloads and signed bundles. -/
inductive LM where
  | pay : Val × Val × Nat → LM
  | bun : LM → List Unit → LM
  deriving DecidableEq

instance : Inhabited LM := ⟨.pay (.unit, .unit, 0)⟩

/-- Size of a value: strings count their characters. -/
def vsize : Val → Nat
  | .unit => 1
  | .bool _ => 1
  | .str s => s.length
  | .pair a b => vsize a + vsize b
  | .labeled v _ => vsize v

/-- Length: value and key sizes, a fixed-width version, one unit per signature. -/
def LM.len : LM → Nat
  | .pay x => vsize x.1 + vsize x.2.1 + 8
  | .bun m ss => m.len + ss.length

def lenCodec : Codec LM Unit where
  encode := .pay
  decode := fun m => match m with | .pay x => some x | _ => none
  decode_encode := fun _ => rfl
  bundle := .bun
  unbundle := fun m => match m with | .bun m ss => some (m, ss) | _ => none
  unbundle_bundle := fun _ _ => rfl

theorem idCS_encLenReg {Msg : Type} (len : Msg → Nat) : EncLenReg (idCS Msg len) :=
  fun _ _ _ _ _ h h0 h1 => by rw [mem_pure h0, mem_pure h1]; exact h

/-- **All hypotheses hold together for a length function that is not
    constant**: the two secret bits have equal size, so `ChoiceLen`
    holds for `secretStore`. -/
theorem hyps_satisfiable_len
    (G : List (Clause × (Unit × Unit)) → Hist LM (Unit × Unit) → Dist Bool) (j fuel n : Nat) :
    ctaAdv (pairCS (idCS LM LM.len) (idCS LM)) lenCodec [("a", (((), ()), some ((), ())))]
        (secretStore (fun _ _ => Dist.pure []) G) ["p"] j fuel n ≤
      Frac.mul ⟨(j * 3 + 1) * (j * qLow fuel 3 + 1), 1, Nat.one_pos⟩
        (ccaAdvantage (idCS LM LM.len) (cStar (idCS LM LM.len) (j * 3 + 1)
          (fun pks => toC (simProg (idCS LM LM.len) (idCS LM) lenCodec
            [("a", (((), ()), some ((), ())))] (secretStore (fun _ _ => Dist.pure []) G) ["p"]
            j fuel 3 n) pks 0 (j * qLow fuel 3 + 1))
          (Nat.succ_pos _) (Nat.succ_pos _) n) n) :=
  secretStore_le_cca (idCS LM LM.len) (idCS LM) lenCodec _ _ _ G j fuel n (Frac.equiv_refl _)
    (fun _ _ => Frac.equiv_refl _) (fun _ _ => Frac.equiv_refl _)
    (fun _ _ _ m c hc => mem_pure hc)
    (fun _ _ ext hext m l vk hm => by have := mem_pure hext; subst this; cases hm)
    (idCS_encLenReg _) (fun k ver s0 s1 hs => congrArg (vsize (.bool false) + vsize k + 8 + ·) hs)

/-- With a faithful length, the type-level regularity `PayLenReg` fails
    (strings of different lengths have the same `valType`): it forces a
    length function that ignores the size of strings and pairs. -/
theorem not_payLenReg : ¬ PayLenReg (idCS LM LM.len) lenCodec := fun h =>
  absurd (h (.str "") (.str "a") .unit 0 [] [] rfl rfl rfl rfl) (by decide)

end Sim.Example

#print axioms Sim.Example.storeProg_good
#print axioms Sim.Example.secretStore_le_cca
#print axioms Sim.Example.hyps_satisfiable
#print axioms Sim.Example.hyps_satisfiable_len
#print axioms Sim.Example.not_payLenReg
