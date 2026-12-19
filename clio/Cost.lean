import GP

/-! # A query-complexity cost model for IND-CCA2 and EUF-CMA

Adversaries in this development are semantic objects: interaction
trees (`CCA.OProg`, `EUF.SP`) whose continuations are arbitrary Lean
functions into finite distributions.  The only resources such an
object has *intrinsically* are the ones visible in the tree: oracle
queries, sampling nodes and the supports of the sampled distributions.
The work done by a continuation between two nodes is not visible, so
no measure defined on these objects can charge it.

This file fixes the resource that the security games themselves count,
the number of oracle queries, and states security against classes of
adversary families:

* `PolyBounded`: polynomially bounded functions `Nat → Nat`;
* `CCASecureFor C cs`, `EUFSecureFor C sg`: every family in the class
  `C` has negligible advantage.  The class is a parameter, so a reader
  with a notion of efficient family (which cannot be defined on
  semantic adversaries) can instantiate it;
* `CCASecure cs`: the class of all families with polynomially many
  decryption queries (the query bound is the type index of
  `CCA.CCAAdversary`);
* `EUFSecure sg`: the class of all families of signing-oracle programs;
  `EUFSecureQ sg`: those with polynomially many signing queries
  (`SB`), a weaker assumption.

What the measure charges: decryption queries (IND-CCA2) and signing
queries (EUF-CMA, in `EUFSecureQ`).  What it does not charge: sampling
steps, the size of sampled distributions, and all local computation of
the continuations.  The notions are therefore *statistical*: security
against computationally unbounded, query-bounded adversaries.  This
file proves how strong that is.

* Satisfiable: a scheme whose length function is injective is
  `CCASecure` (`ccaSecure_of_len_inj`); a scheme whose verification
  never accepts is `EUFSecure` (`eufSecure_of_no_verify`).
* Not true of every scheme: `distAdv` (no query, no sampling, point
  masses only) has IND-CCA2 advantage `≥ 1` against every perfectly
  correct scheme with two distinct messages of equal length
  (`distAdv_wins`); `searchF` (no signing query) has EUF-CMA advantage
  `≥ 1` against every scheme in which each generated verification key
  accepts some pair (`searchF_wins`).
* Hence, for a perfectly correct scheme, `CCASecure` holds iff the
  length function is injective (`len_inj_of_ccaSecure`), and no scheme
  whose signatures verify is `EUFSecure` or `EUFSecureQ`
  (`not_eufSecureQ`).  Both witnesses are single-node trees, so
  charging sampling steps or support sizes as well would not change
  this: a computational notion needs adversaries given as programs in
  a syntax with a step count, which this development does not have.

`mixF`, `sum_le_mixF`: a sum of `K` EUF-CMA advantages is `K` times the
advantage of the forger that picks one of the `K` forgers uniformly;
this turns a polynomially long sum of advantages into one advantage. -/

namespace Cost
open CCA EUF OP

/-! ## Polynomial bounds -/

/-- `g` is bounded by a polynomial: `g n ≤ (n + 2) ^ d` for some `d`
    and all `n`.  (Every polynomial is below some `(n + 2) ^ d`.) -/
def PolyBounded (g : Nat → Nat) : Prop := ∃ d, ∀ n, g n ≤ (n + 2) ^ d

theorem PolyBounded.mono {f g : Nat → Nat} (hg : PolyBounded g) (h : ∀ n, f n ≤ g n) :
    PolyBounded f :=
  hg.elim fun d hd => ⟨d, fun n => Nat.le_trans (h n) (hd n)⟩

theorem le_two_pow : ∀ c : Nat, c ≤ 2 ^ c
  | 0 => Nat.zero_le _
  | c + 1 => by
      have := le_two_pow c
      have : 0 < 2 ^ c := Nat.pos_pow_of_pos c (by decide)
      rw [Nat.pow_succ]; omega

theorem PolyBounded.const (c : Nat) : PolyBounded fun _ => c :=
  ⟨c, fun n => Nat.le_trans (le_two_pow c) (Nat.pow_le_pow_left (Nat.le_add_left 2 n) c)⟩

theorem PolyBounded.mul {f g : Nat → Nat} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded fun n => f n * g n := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun n => by rw [Nat.pow_add]; exact Nat.mul_le_mul (ha n) (hb n)⟩

theorem PolyBounded.add {f g : Nat → Nat} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded fun n => f n + g n := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  refine ⟨a + b + 1, fun n => ?_⟩
  have h1 : (n + 2) ^ a ≤ (n + 2) ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (n + 2) ^ b ≤ (n + 2) ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (n + 2) ^ (a + b) * 2 ≤ (n + 2) ^ (a + b) * (n + 2) := Nat.mul_le_mul_left _ (by omega)
  have := ha n; have := hb n
  show f n + g n ≤ (n + 2) ^ (a + b + 1)
  rw [Nat.pow_succ]; omega

/-- A negligible function times a polynomially bounded factor is negligible. -/
theorem negligible_mul_bounded {f : Nat → Frac} {g : Nat → Nat} (hg : PolyBounded g)
    (hf : Negligible f) : Negligible fun n => Frac.mul ⟨g n, 1, Nat.one_pos⟩ (f n) := by
  obtain ⟨d, hd⟩ := hg
  intro c
  obtain ⟨N, hN⟩ := hf (c + 2 * d)
  refine ⟨N + 1, fun n hn => ?_⟩
  have h : (f n).num * (n + 1) ^ (c + 2 * d) < 1 * (f n).den := hN n (by omega)
  have hsq : n + 2 ≤ (n + 1) ^ 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have : (m + 1 + 1) * 2 ≤ (m + 1 + 1) * (m + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.pow_succ, Nat.pow_one]; omega
  have hg' : g n ≤ (n + 1) ^ (2 * d) :=
    Nat.le_trans (hd n) (by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hsq d)
  rw [Nat.pow_add] at h
  show g n * (f n).num * (n + 1) ^ c < 1 * (1 * (f n).den)
  calc g n * (f n).num * (n + 1) ^ c
      ≤ (n + 1) ^ (2 * d) * (f n).num * (n + 1) ^ c :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hg')
    _ = (f n).num * ((n + 1) ^ c * (n + 1) ^ (2 * d)) := by ac_rfl
    _ < 1 * (f n).den := h
    _ = 1 * (1 * (f n).den) := by simp only [Nat.one_mul]

/-- A function that is at least `1` everywhere is not negligible. -/
theorem not_negligible_of_one_le {f : Nat → Frac} (h : ∀ n, Frac.one ≤ f n) : ¬ Negligible f := by
  intro hn
  obtain ⟨N, hN⟩ := hn 0
  have h1 : (f N).num * (N + 1) ^ 0 < 1 * (f N).den := hN N (Nat.le_refl _)
  have h2 : 1 * (f N).den ≤ (f N).num * 1 := h N
  rw [Nat.pow_zero] at h1; omega

/-! ## Probability helpers -/

theorem weight_pure {α : Type} (a : α) : Dist.totalWeight (Dist.pure a) ≈ Frac.one := by
  show (1 * 1 + 0 * 1) * 1 = 1 * (1 * 1); rfl

/-- An event that holds on the whole support has the total weight. -/
theorem prob_of_all {α : Type} (p : α → Bool) : ∀ d : Dist α,
    (∀ a ∈ d.map Prod.fst, p a = true) → Dist.prob d p = Dist.totalWeight d
  | [], _ => rfl
  | (a, w) :: d, h => by
      rw [Dist.prob_cons, if_pos (h a (List.mem_cons_self _ _)),
        prob_of_all p d fun a' ha' => h a' (List.mem_cons_of_mem _ ha')]
      rfl

/-- An event that fails on the whole support has probability zero. -/
theorem prob_of_none {α : Type} (p : α → Bool) : ∀ d : Dist α,
    (∀ a ∈ d.map Prod.fst, p a = false) → Dist.prob d p = Frac.zero
  | [], _ => rfl
  | (a, w) :: d, h => by
      rw [Dist.prob_cons, if_neg (by rw [h a (List.mem_cons_self _ _)]; exact Bool.false_ne_true)]
      exact prob_of_none p d fun a' ha' => h a' (List.mem_cons_of_mem _ ha')

/-! ## IND-CCA2 against a class of adversary families -/

section CCASec
variable {Msg Cipher Signature PubKey PrivKey : Type} [DecidableEq Cipher]

/-- **IND-CCA2 security against a class.**  `C q A` says that the
    family `A`, whose member at security parameter `n` makes at most
    `q n` decryption queries in each phase, belongs to the class; every
    such family has negligible advantage. -/
def CCASecureFor
    (C : (q : Nat → Nat) → ((n : Nat) → CCAAdversary Msg Cipher PubKey (q n) (q n)) → Prop)
    (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) : Prop :=
  ∀ q A, C q A → Negligible fun n => ccaAdvantage cs (A n) n

/-- **IND-CCA2 security against query-bounded adversaries**: every
    family with polynomially many decryption queries has negligible
    advantage.  Local computation is not charged, so this is
    statistical security (see the file header). -/
def CCASecure (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) : Prop :=
  CCASecureFor (fun q _ => PolyBounded q) cs

/-- The distinguisher that makes no query and samples nothing: it
    submits `m0`, `m1` and answers whether the challenge lies in the
    support of the encryptions of `m1`. -/
def distAdv (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) (m0 m1 : Msg) (q : Nat) :
    CCAAdversary Msg Cipher PubKey q q :=
  fun pk => Dist.pure (OProg.ret
    (m0, m1, fun c => Dist.pure (OProg.ret (decide (c ∈ (cs.enc pk m1).map Prod.fst)) q)) q)

variable (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey)

theorem distAdv_exp (m0 m1 : Msg) (q n : Nat) (b : Bool) (hlen : cs.len m0 = cs.len m1) :
    ccaExperiment cs (distAdv cs m0 m1 q) n b =
      Dist.bind (cs.gen n) fun k => Dist.bind (cs.enc k.1 (if b then m1 else m0)) fun c =>
        Dist.pure (decide (c ∈ (cs.enc k.1 m1).map Prod.fst)) := by
  unfold ccaExperiment distAdv
  simp only [Dist.bind_pure_left_dist, orun_ret, if_pos hlen]

/-- **Query bounds alone give statistical security.**  Against a
    perfectly correct scheme, the zero-query distinguisher `distAdv`
    for two distinct messages of equal length has advantage at
    least `1`. -/
theorem distAdv_wins (m0 m1 : Msg) (q n : Nat)
    (hG : Dist.totalWeight (cs.gen n) ≈ Frac.one)
    (hE : ∀ pk m, Dist.totalWeight (cs.enc pk m) ≈ Frac.one)
    (hcorr : ∀ pk sk, (pk, sk) ∈ (cs.gen n).map Prod.fst → ∀ m c,
      c ∈ (cs.enc pk m).map Prod.fst → cs.dec sk c = m)
    (hne : m0 ≠ m1) (hlen : cs.len m0 = cs.len m1) :
    Frac.one ≤ ccaAdvantage cs (distAdv cs m0 m1 q) n := by
  have h0 : Dist.prob (ccaExperiment cs (distAdv cs m0 m1 q) n false) (fun b => b) = Frac.zero := by
    rw [distAdv_exp cs m0 m1 q n false hlen]
    refine prob_of_none _ _ fun x hx => ?_
    obtain ⟨k, hk, hx⟩ := (mem_bind_fst _ _ _).mp hx
    obtain ⟨c, hc, hx⟩ := (mem_bind_fst _ _ _).mp hx
    rw [mem_pure hx]
    exact decide_eq_false fun h => hne ((hcorr k.1 k.2 hk m0 c hc).symm.trans (hcorr k.1 k.2 hk m1 c h))
  have h1 : Dist.prob (ccaExperiment cs (distAdv cs m0 m1 q) n true) (fun b => b) ≈ Frac.one := by
    rw [distAdv_exp cs m0 m1 q n true hlen, prob_of_all]
    · exact Dist.totalWeight_bind_eq_one hG fun k _ =>
        Dist.totalWeight_bind_eq_one (hE _ _) fun _ _ => weight_pure _
    · intro x hx
      obtain ⟨k, _, hx⟩ := (mem_bind_fst _ _ _).mp hx
      obtain ⟨c, hc, hx⟩ := (mem_bind_fst _ _ _).mp hx
      rw [mem_pure hx]
      exact decide_eq_true hc
  have h := Frac.le_add_absDiff (Dist.prob (ccaExperiment cs (distAdv cs m0 m1 q) n true) (fun b => b))
    (Dist.prob (ccaExperiment cs (distAdv cs m0 m1 q) n false) (fun b => b))
  unfold ccaAdvantage
  rw [h0, Frac.zero_add, Frac.absDiff_comm] at h
  rw [h0]
  exact Frac.le_trans (Frac.le_of_equiv (Frac.equiv_symm h1)) h

/-- No class that contains the zero-query distinguishers admits a
    perfectly correct scheme with two distinct messages of equal length. -/
theorem not_ccaSecureFor
    (C : (q : Nat → Nat) → ((n : Nat) → CCAAdversary Msg Cipher PubKey (q n) (q n)) → Prop)
    (m0 m1 : Msg) (hC : C (fun _ => 0) fun _ => distAdv cs m0 m1 0)
    (hG : ∀ n, Dist.totalWeight (cs.gen n) ≈ Frac.one)
    (hE : ∀ pk m, Dist.totalWeight (cs.enc pk m) ≈ Frac.one)
    (hcorr : ∀ n pk sk, (pk, sk) ∈ (cs.gen n).map Prod.fst → ∀ m c,
      c ∈ (cs.enc pk m).map Prod.fst → cs.dec sk c = m)
    (hne : m0 ≠ m1) (hlen : cs.len m0 = cs.len m1) : ¬ CCASecureFor C cs := fun h =>
  not_negligible_of_one_le (fun n => distAdv_wins cs m0 m1 0 n (hG n) hE (hcorr n) hne hlen)
    (h _ _ hC)

/-- **`CCASecure` is not true of every scheme, and is degenerate for
    correct ones.**  A perfectly correct `CCASecure` scheme has an
    injective length function: two messages of equal length are equal. -/
theorem len_inj_of_ccaSecure (hsec : CCASecure cs)
    (hG : ∀ n, Dist.totalWeight (cs.gen n) ≈ Frac.one)
    (hE : ∀ pk m, Dist.totalWeight (cs.enc pk m) ≈ Frac.one)
    (hcorr : ∀ n pk sk, (pk, sk) ∈ (cs.gen n).map Prod.fst → ∀ m c,
      c ∈ (cs.enc pk m).map Prod.fst → cs.dec sk c = m) (m0 m1 : Msg)
    (hlen : cs.len m0 = cs.len m1) : m0 = m1 :=
  Classical.byContradiction fun hne =>
    not_ccaSecureFor cs _ m0 m1 (PolyBounded.const 0) hG hE hcorr hne hlen hsec

/-- **`CCASecure` is satisfiable.**  If the length function is
    injective, the challenge messages coincide and every adversary has
    advantage zero; so the scheme is secure against every class. -/
theorem ccaSecure_of_len_inj
    (C : (q : Nat → Nat) → ((n : Nat) → CCAAdversary Msg Cipher PubKey (q n) (q n)) → Prop)
    (h : ∀ m0 m1, cs.len m0 = cs.len m1 → m0 = m1) : CCASecureFor C cs := by
  intro q A _
  refine negligible_mono (fun n => ?_) negligible_zero
  have e : ccaExperiment cs (A n) n false = ccaExperiment cs (A n) n true := by
    unfold ccaExperiment
    congr 1; funext k; congr 1; funext P; congr 1; funext x
    by_cases hl : cs.len x.1 = cs.len x.2.1
    · rw [if_pos hl, if_pos hl, if_neg Bool.false_ne_true, if_pos rfl, h _ _ hl]
    · rw [if_neg hl, if_neg hl]
  unfold ccaAdvantage
  rw [e]
  exact Frac.absDiff_le_iff.mpr ⟨by rw [Frac.add_zero]; exact Frac.le_refl _,
    by rw [Frac.add_zero]; exact Frac.le_refl _⟩

end CCASec

/-! ## EUF-CMA against a class of adversary families -/

section EUFSec
variable {Msg Sig PKs SKs Cipher α : Type}

/-- `SB p q`: the program `p` makes at most `q` signing queries on
    every path. -/
inductive SB : SP PKs Msg Sig α → Nat → Prop
  | ret (a : α) (q : Nat) : SB (.ret a) q
  | samp {β : Type} {d : Dist β} {k : β → SP PKs Msg Sig α} {q : Nat} (h : ∀ x, SB (k x) q) :
      SB (.samp d k) q
  | key {k : PKs → SP PKs Msg Sig α} {q : Nat} (h : ∀ pk, SB (k pk) q) : SB (.key k) q
  | sign {m : Msg} {k : Sig → SP PKs Msg Sig α} {q : Nat} (h : ∀ s, SB (k s) q) :
      SB (.sign m k) (q + 1)

variable [DecidableEq Msg]

/-- **EUF-CMA security against a class** of forger families. -/
def EUFSecureFor (C : (Nat → SP PKs Msg Sig (Option (Msg × Sig))) → Prop)
    (sg : Cryptosystem Msg Cipher Sig PKs SKs) : Prop :=
  ∀ F, C F → Negligible fun n => eufAdv sg n (F n)

/-- **EUF-CMA security against all families** of signing-oracle
    programs: no bound on the signing queries, and local computation
    is not charged (statistical unforgeability). -/
def EUFSecure (sg : Cryptosystem Msg Cipher Sig PKs SKs) : Prop :=
  EUFSecureFor (fun _ => True) sg

/-- **EUF-CMA security against query-bounded forgers**: families with
    polynomially many signing queries. -/
def EUFSecureQ (sg : Cryptosystem Msg Cipher Sig PKs SKs) : Prop :=
  EUFSecureFor (fun F => ∃ q, PolyBounded q ∧ ∀ n, SB (F n) (q n)) sg

variable (sg : Cryptosystem Msg Cipher Sig PKs SKs)

theorem EUFSecure.toQ (h : EUFSecure sg) : EUFSecureQ sg := fun F _ => h F trivial

open Classical in
/-- The forger that makes no signing query: it reads the verification
    key and outputs a pair that verifies, if there is one. -/
noncomputable def searchF : SP PKs Msg Sig (Option (Msg × Sig)) :=
  .key fun pk => .ret
    (if h : ∃ ms : Msg × Sig, sg.verify pk ms.1 ms.2 = true then some (Classical.choose h) else none)

theorem searchF_SB : SB (searchF sg) 0 := .key fun _ => .ret _ _

open Classical in
/-- **Query bounds alone give statistical unforgeability.**  If every
    generated verification key accepts some pair, the zero-query forger
    `searchF` wins with probability at least `1`. -/
theorem searchF_wins (n : Nat) (hG : Dist.totalWeight (sg.gen n) ≈ Frac.one)
    (hv : ∀ pk sk, (pk, sk) ∈ (sg.gen n).map Prod.fst → ∃ m s, sg.verify pk m s = true) :
    Frac.one ≤ eufAdv sg n (searchF sg) := by
  have e : eufExp sg n (searchF sg) = Dist.bind (sg.gen n) fun k =>
      Dist.pure (eufWin sg k.1 (if h : ∃ ms : Msg × Sig, sg.verify k.1 ms.1 ms.2 = true
        then some (Classical.choose h) else none) []) := by
    unfold eufExp searchF
    simp only [srun, Dist.bind_pure_left_dist]
  have h1 : eufAdv sg n (searchF sg) ≈ Frac.one := by
    unfold eufAdv
    rw [e, prob_of_all]
    · exact Dist.totalWeight_bind_eq_one hG fun _ _ => weight_pure _
    · intro x hx
      obtain ⟨k, hk, hx⟩ := (mem_bind_fst _ _ _).mp hx
      rw [mem_pure hx]
      obtain ⟨m, s, hms⟩ := hv k.1 k.2 hk
      have hex : ∃ ms : Msg × Sig, sg.verify k.1 ms.1 ms.2 = true := ⟨(m, s), hms⟩
      rw [dif_pos hex]
      simp [eufWin, Classical.choose_spec hex]
  exact Frac.le_of_equiv (Frac.equiv_symm h1)

/-- **`EUFSecureQ` (and so `EUFSecure`) is not true of every scheme.**
    No scheme whose generated verification keys each accept some pair,
    in particular no scheme whose honest signatures verify, is secure
    against query-bounded forgers. -/
theorem not_eufSecureQ (hG : ∀ n, Dist.totalWeight (sg.gen n) ≈ Frac.one)
    (hv : ∀ n pk sk, (pk, sk) ∈ (sg.gen n).map Prod.fst → ∃ m s, sg.verify pk m s = true) :
    ¬ EUFSecureQ sg := fun h =>
  not_negligible_of_one_le (fun n => searchF_wins sg n (hG n) (hv n))
    (h (fun _ => searchF sg) ⟨_, PolyBounded.const 0, fun _ => searchF_SB sg⟩)

/-- **`EUFSecure` is satisfiable.**  A scheme whose verification never
    accepts is unforgeable against every class. -/
theorem eufSecure_of_no_verify (C : (Nat → SP PKs Msg Sig (Option (Msg × Sig))) → Prop)
    (h : ∀ pk m s, sg.verify pk m s = false) : EUFSecureFor C sg := by
  intro F _
  refine negligible_mono (fun n => ?_) negligible_zero
  have e : eufAdv sg n (F n) = Frac.zero := by
    unfold eufAdv eufExp
    refine prob_of_none _ _ fun x hx => ?_
    obtain ⟨k, _, hx⟩ := (mem_bind_fst _ _ _).mp hx
    obtain ⟨r, _, hx⟩ := (mem_bind_fst _ _ _).mp hx
    rw [mem_pure hx]
    cases r.1 <;> simp [eufWin, h]
  rw [e]; exact Frac.le_refl _

/-! ## A uniform mixture of forgers -/

/-- Pick one of the programs `F 0, …, F (K-1)` uniformly and run it
    (`a0` if `K = 0`). -/
def mixF (K : Nat) (F : Nat → SP PKs Msg Sig α) (a0 : α) : SP PKs Msg Sig α :=
  if h : 0 < K then .samp (uniformIdx K h) F else .ret a0

theorem SB.mixF {K : Nat} {F : Nat → SP PKs Msg Sig α} {q : Nat} (h : ∀ i, SB (F i) q) (a0 : α) :
    SB (mixF K F a0) q := by
  unfold Cost.mixF; split
  · exact .samp h
  · exact .ret _ _

/-- The advantage of a forger that samples first is the weighted sum
    of the advantages of its continuations. -/
theorem eufAdv_samp {β : Type} (n : Nat) (d : Dist β)
    (k : β → SP PKs Msg Sig (Option (Msg × Sig))) :
    eufAdv sg n (.samp d k) ≈ Frac.sum (d.map fun (x, w) => Frac.mul w (eufAdv sg n (k x))) := by
  unfold eufAdv eufExp
  simp only [srun, Dist.bind_assoc]
  exact Frac.equiv_trans (prob_bind_comm2216 (sg.gen n) d _) (Dist.prob_bind _ _ _)

/-- **A sum of advantages is one advantage.**  The sum of the EUF-CMA
    advantages of `K` forgers is at most `K` times the advantage of
    their uniform mixture. -/
theorem sum_le_mixF (n K : Nat) (F : Nat → SP PKs Msg Sig (Option (Msg × Sig))) :
    Frac.sum ((List.range K).map fun i => eufAdv sg n (F i)) ≤
      Frac.mul ⟨K, 1, Nat.one_pos⟩ (eufAdv sg n (mixF K F none)) := by
  by_cases hK : 0 < K
  · have hQ : ∀ x, Frac.mul ⟨K, 1, Nat.one_pos⟩ (Frac.mul ⟨1, K, hK⟩ x) ≈ x := fun x => by
      show K * (1 * x.num) * x.den = x.num * (1 * (K * x.den))
      simp only [Nat.one_mul]; ac_rfl
    have h1 : eufAdv sg n (mixF K F none) ≈
        Frac.mul ⟨1, K, hK⟩ (Frac.sum ((List.range K).map fun i => eufAdv sg n (F i))) := by
      unfold mixF; rw [dif_pos hK]
      refine Frac.equiv_trans (eufAdv_samp sg n _ _) (Frac.equiv_symm
        (Frac.equiv_trans (Frac.mul_sum _ _ _) ?_))
      unfold uniformIdx
      rw [List.map_map]
      exact Frac.equiv_refl _
    exact Frac.le_of_equiv (Frac.equiv_symm
      (Frac.equiv_trans (Frac.mul_congr (Frac.equiv_refl _) h1) (hQ _)))
  · obtain rfl : K = 0 := by omega
    exact Frac.zero_le _

end EUFSec

end Cost

#print axioms Cost.distAdv_wins
#print axioms Cost.len_inj_of_ccaSecure
#print axioms Cost.ccaSecure_of_len_inj
#print axioms Cost.searchF_wins
#print axioms Cost.not_eufSecureQ
#print axioms Cost.eufSecure_of_no_verify
#print axioms Cost.sum_le_mixF
#print axioms Cost.negligible_mul_bounded
