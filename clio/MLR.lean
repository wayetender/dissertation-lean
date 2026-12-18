import LR

/-! # Multi-key left-right CPA hybrid (Layer 2)

`K` independently generated key pairs; a program makes at most `q`
left-right queries in total, each naming a key index.  A key hybrid
(key `j` answers right iff `j < t`) reduces the multi-key advantage to
the single-key left-right game of `LR`, and from there to one explicit
CPA adversary `mStar`, losing a factor `K * q`. -/

namespace MLR
open LR

/-- A program with at most `q` left-right queries, each naming a key
    index, returning `α`. -/
def MProg (Msg Cipher α : Type) : Nat → Type
  | 0 => α
  | q + 1 => α ⊕ (Nat × Msg × Msg × (Cipher → Dist (MProg Msg Cipher α q)))

variable {Msg Cipher α Signature PubKey PrivKey : Type}

/-- Encryption oracle for a list of public keys.  A query to an
    out-of-range key index aborts the run (empty distribution), so it
    contributes nothing to any outcome probability. -/
def oracle (e : PubKey → Msg → Dist Cipher) : List PubKey → Nat → Msg → Dist Cipher
  | [], _, _ => []
  | pk :: _, 0, m => e pk m
  | _ :: l, j + 1, m => oracle e l j m

/-- Run a multi-key program: a query to key `j` gets the right
    plaintext iff `j < T`. -/
def mrun (O : Nat → Msg → Dist Cipher) (T : Nat) :
    (q : Nat) → MProg Msg Cipher α q → Dist α
  | 0, a => Dist.pure a
  | _ + 1, Sum.inl a => Dist.pure a
  | q + 1, Sum.inr (j, m0, m1, k) =>
      Dist.bind (O j (if j < T then m1 else m0)) fun c => Dist.bind (k c) (mrun O T q)

/-- `K` independently generated public keys. -/
def genPks (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) (n : Nat) :
    Nat → Dist (List PubKey)
  | 0 => Dist.pure []
  | K + 1 => Dist.bind (cs.gen n) fun k =>
      Dist.bind (genPks cs n K) fun l => Dist.pure (k.1 :: l)

/-- The multi-key experiment with key-hybrid index `T`: keys `< T`
    encrypt right plaintexts, the others left ones. -/
def mexp (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) (K : Nat) {q : Nat}
    (A : List PubKey → Dist (MProg Msg Cipher Bool q)) (n T : Nat) : Dist Bool :=
  Dist.bind (genPks cs n K) fun pks => Dist.bind (A pks) (mrun (oracle cs.enc pks) T q)

/-- Multi-key left-right advantage: all-left (`T = 0`) versus
    all-right (`T = K`). -/
def madv (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) (K : Nat) {q : Nat}
    (A : List PubKey → Dist (MProg Msg Cipher Bool q)) (n : Nat) : Frac :=
  Frac.absDiff (Dist.prob (mexp cs K A n 0) (fun b => b))
    (Dist.prob (mexp cs K A n K) (fun b => b))

/-! ## Conversion to a single-key program -/

/-- Prefix a dummy query `(default, default)`. -/
def lift [Inhabited Msg] {q : Nat} (P : Prog Msg Cipher α q) : Prog Msg Cipher α (q + 1) :=
  (default, default, fun _ => Dist.pure P)

/-- The program that makes `q` dummy queries and returns `a`. -/
def pad [Inhabited Msg] (a : α) : (q : Nat) → Prog Msg Cipher α q
  | 0 => a
  | q + 1 => lift (pad a q)

/-- Turn a multi-key program into a single-key program for key `t`
    with exactly `q` queries: queries to keys `< t` / `> t` are answered
    internally right / left (each replaced by a dummy query to keep the
    count), queries to key `t` are forwarded, and the program is padded
    with dummy queries once it finishes. -/
def conv [Inhabited Msg] (O : Nat → Msg → Dist Cipher) (t : Nat) :
    (q : Nat) → MProg Msg Cipher α q → Dist (Prog Msg Cipher α q)
  | 0, a => Dist.pure a
  | q + 1, Sum.inl a => Dist.pure (pad a (q + 1))
  | q + 1, Sum.inr (j, m0, m1, k) =>
      if j = t then Dist.pure (m0, m1, fun c => Dist.bind (k c) (conv O t q))
      else Dist.bind (O j (if j < t then m1 else m0)) fun c =>
        Dist.bind (k c) fun p => Dist.bind (conv O t q p) fun P => Dist.pure (lift P)

theorem prob_run_lift [Inhabited Msg] (e : Msg → Dist Cipher)
    (hE : ∀ m, Dist.totalWeight (e m) ≈ Frac.one) (g : α → Bool) (b : Bool) (q : Nat)
    (P : Prog Msg Cipher α q) :
    Dist.prob (run e (q + 1) (List.replicate (q + 1) b) (lift P)) g ≈
      Dist.prob (run e q (List.replicate q b) P) g := by
  show Dist.prob (Dist.bind (e (if b then default else default)) fun _ =>
      Dist.bind (Dist.pure P) (run e q (List.replicate q b))) g ≈ _
  simp only [Dist.bind_pure_left_dist]
  exact Dist.prob_bind_const (hE _)

theorem prob_run_pad [Inhabited Msg] (e : Msg → Dist Cipher)
    (hE : ∀ m, Dist.totalWeight (e m) ≈ Frac.one) (g : α → Bool) (b : Bool) (a : α) :
    ∀ q : Nat, Dist.prob (run e q (List.replicate q b) (pad a q)) g ≈ Dist.prob (Dist.pure a) g
  | 0 => Frac.equiv_refl _
  | q + 1 => Frac.equiv_trans (prob_run_lift e hE g b q (pad a q)) (prob_run_pad e hE g b a q)

/-- Running the converted program against key `t` with constant
    selector `b` is the multi-key run with threshold `T`, where `T`
    agrees with `t` off `t` and has `t < T ↔ b`. -/
theorem prob_conv [Inhabited Msg] (O : Nat → Msg → Dist Cipher) (t T : Nat) (b : Bool)
    (hE : ∀ m, Dist.totalWeight (O t m) ≈ Frac.one)
    (h1 : ∀ j, j ≠ t → (j < T ↔ j < t)) (h2 : t < T ↔ b = true) (g : α → Bool) :
    ∀ (q : Nat) (p : MProg Msg Cipher α q),
      Dist.prob (Dist.bind (conv O t q p) (run (O t) q (List.replicate q b))) g ≈
        Dist.prob (mrun O T q p) g
  | 0, a => by
      show Dist.prob (Dist.bind (Dist.pure a) _) g ≈ _
      rw [Dist.bind_pure_left_dist]; exact Frac.equiv_refl _
  | q + 1, Sum.inl a => by
      show Dist.prob (Dist.bind (Dist.pure (pad a (q + 1))) _) g ≈ Dist.prob (Dist.pure a) g
      rw [Dist.bind_pure_left_dist]; exact prob_run_pad (O t) hE g b a (q + 1)
  | q + 1, Sum.inr (j, m0, m1, k) => by
      have hc : conv O t (q + 1) (Sum.inr (j, m0, m1, k)) =
          if j = t then Dist.pure (m0, m1, fun c => Dist.bind (k c) (conv O t q))
          else Dist.bind (O j (if j < t then m1 else m0)) fun c =>
            Dist.bind (k c) fun p => Dist.bind (conv O t q p) fun P => Dist.pure (lift P) := rfl
      show _ ≈ Dist.prob (Dist.bind (O j (if j < T then m1 else m0)) fun c =>
        Dist.bind (k c) (mrun O T q)) g
      rw [hc]
      by_cases hj : j = t
      · subst hj
        rw [if_pos rfl, Dist.bind_pure_left_dist]
        show Dist.prob (Dist.bind (O j (if b = true then m1 else m0)) fun c =>
          Dist.bind (Dist.bind (k c) (conv O j q)) (run (O j) q (List.replicate q b))) g ≈ _
        simp only [h2, Dist.bind_assoc]
        exact Dist.prob_bind_congr fun c _ => Dist.prob_bind_congr fun p _ => prob_conv O j T b hE h1 h2 g q p
      · rw [if_neg hj]
        simp only [Dist.bind_assoc, Dist.bind_pure_left_dist, h1 j hj]
        exact Dist.prob_bind_congr fun c _ => Dist.prob_bind_congr fun p _ =>
          Frac.equiv_trans (Dist.prob_bind_congr fun P _ => prob_run_lift (O t) hE g b q P)
            (prob_conv O t T b hE h1 h2 g q p)

/-! ## Key generation lemmas -/

theorem genPks_split (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) (n r : Nat) :
    ∀ t : Nat, genPks cs n (r + 1 + t) =
      Dist.bind (genPks cs n t) fun pre => Dist.bind (cs.gen n) fun k =>
        Dist.bind (genPks cs n r) fun post => Dist.pure (pre ++ k.1 :: post)
  | 0 => by
      show _ = Dist.bind (Dist.pure []) _
      rw [Dist.bind_pure_left_dist]; rfl
  | t + 1 => by
      show Dist.bind (cs.gen n) (fun k => Dist.bind (genPks cs n (r + 1 + t)) fun l =>
          Dist.pure (k.1 :: l)) =
        Dist.bind (Dist.bind (cs.gen n) fun k => Dist.bind (genPks cs n t) fun l =>
          Dist.pure (k.1 :: l)) _
      rw [genPks_split cs n r t]
      simp only [Dist.bind_assoc, Dist.bind_pure_left_dist]; rfl

/-- Congruence under `genPks t`, knowing the sampled list has length `t`. -/
theorem prob_genPks_congr (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) (n : Nat)
    {β : Type} (g : β → Bool) : ∀ (t : Nat) (F G : List PubKey → Dist β),
      (∀ l, l.length = t → Dist.prob (F l) g ≈ Dist.prob (G l) g) →
      Dist.prob (Dist.bind (genPks cs n t) F) g ≈ Dist.prob (Dist.bind (genPks cs n t) G) g
  | 0, F, G, h => by
      show Dist.prob (Dist.bind (Dist.pure []) F) g ≈ Dist.prob (Dist.bind (Dist.pure []) G) g
      rw [Dist.bind_pure_left_dist, Dist.bind_pure_left_dist]; exact h [] rfl
  | t + 1, F, G, h => by
      show Dist.prob (Dist.bind (Dist.bind (cs.gen n) fun k => Dist.bind (genPks cs n t) fun l =>
          Dist.pure (k.1 :: l)) F) g ≈
        Dist.prob (Dist.bind (Dist.bind (cs.gen n) fun k => Dist.bind (genPks cs n t) fun l =>
          Dist.pure (k.1 :: l)) G) g
      simp only [Dist.bind_assoc, Dist.bind_pure_left_dist]
      exact Dist.prob_bind_congr fun k _ => prob_genPks_congr cs n g t _ _ fun l hl =>
        h _ (by rw [List.length_cons, hl])

theorem oracle_at (e : PubKey → Msg → Dist Cipher) (pk : PubKey) (post : List PubKey) :
    ∀ pre : List PubKey, oracle e (pre ++ pk :: post) pre.length = e pk
  | [] => by funext m; rfl
  | _ :: pre => by funext m; exact congrFun (oracle_at e pk post pre) m

/-! ## The reductions -/

/-- Single-key left-right adversary for key slot `t`: generate the
    other `K - 1` keys, embed the challenge key at slot `t`, and
    convert the multi-key program. -/
def keyRed [Inhabited Msg] (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) (K t : Nat)
    {q : Nat} (A : List PubKey → Dist (MProg Msg Cipher Bool q)) (n : Nat) :
    PubKey → Dist (Prog Msg Cipher Bool q) :=
  fun pk => Dist.bind (genPks cs n t) fun pre =>
    Dist.bind (genPks cs n (K - 1 - t)) fun post =>
      Dist.bind (A (pre ++ pk :: post)) (conv (oracle cs.enc (pre ++ pk :: post)) t q)

/-- The single CPA adversary: pick a key slot `t` uniformly, then run
    the random-query-index reduction `LR.redStar` of `keyRed … t`. -/
def mStar [Inhabited Msg] (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) (K : Nat)
    {q : Nat} (A : List PubKey → Dist (MProg Msg Cipher Bool q)) (hK : 0 < K) (hq : 0 < q)
    (n : Nat) : CPAAdversary Msg Cipher PubKey :=
  fun pk => Dist.bind (uniformIdx K hK) fun t => redStar cs (keyRed cs K t A n) hq pk

theorem exp_replicate_false (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) {q : Nat}
    (A : PubKey → Dist (Prog Msg Cipher Bool q)) (n : Nat) :
    ∀ i : Nat, exp cs A n (List.replicate i false) = exp cs A n []
  | 0 => rfl
  | i + 1 => by rw [replicate_succ_append, exp_append_false, exp_replicate_false cs A n i]

/-- The single-key experiment of `keyRed … t` with constant selector
    `b` is the key hybrid `T` (`T = t` for left, `T = t + 1` for right). -/
theorem prob_exp_keyRed [Inhabited Msg] (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey)
    (hE : ∀ pk m, Dist.totalWeight (cs.enc pk m) ≈ Frac.one) (K t T : Nat) (ht : t < K)
    {q : Nat} (A : List PubKey → Dist (MProg Msg Cipher Bool q)) (n : Nat) (b : Bool)
    (h1 : ∀ j, j ≠ t → (j < T ↔ j < t)) (h2 : t < T ↔ b = true) :
    Dist.prob (exp cs (keyRed cs K t A n) n (List.replicate q b)) (fun b => b) ≈
      Dist.prob (mexp cs K A n T) (fun b => b) := by
  obtain ⟨r, rfl⟩ : ∃ r, K = r + 1 + t := ⟨K - 1 - t, by omega⟩
  have hr : r + 1 + t - 1 - t = r := by omega
  unfold mexp exp keyRed
  rw [hr, genPks_split]
  simp only [Dist.bind_assoc, Dist.bind_pure_left_dist]
  refine Frac.equiv_trans ?_ (Frac.equiv_symm (prob_bind_comm2216 _ _ _))
  refine Dist.prob_bind_congr fun k _ => prob_genPks_congr cs n _ t _ _ fun pre hpre =>
    Dist.prob_bind_congr fun post _ => Dist.prob_bind_congr fun p _ => ?_
  have ho : oracle cs.enc (pre ++ k.1 :: post) t = cs.enc k.1 := by
    rw [← hpre]; exact oracle_at _ _ _ _
  have h := prob_conv (oracle cs.enc (pre ++ k.1 :: post)) t T b
    (by rw [ho]; exact hE _) h1 h2 (fun b => b) q p
  rw [ho] at h; exact h

/-! ## Arithmetic and averaging helpers -/

/-- The CPA experiment of a uniform mixture of adversaries is the
    average of their experiments. -/
theorem prob_cpa_uniform (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey)
    (B : Nat → CPAAdversary Msg Cipher PubKey) (K : Nat) (hK : 0 < K) (n : Nat) (b : Bool) :
    Dist.prob (cpaExperiment cs (fun pk => Dist.bind (uniformIdx K hK) fun t => B t pk) n b)
        (fun b => b) ≈
      Frac.sum ((List.range K).map fun t => Frac.mul ⟨1, K, hK⟩
        (Dist.prob (cpaExperiment cs (B t) n b) (fun b => b))) := by
  have e : cpaExperiment cs (fun pk => Dist.bind (uniformIdx K hK) fun t => B t pk) n b =
      Dist.bind (cs.gen n) fun k => Dist.bind (uniformIdx K hK) fun i =>
        Dist.bind (B i k.1) fun x =>
          Dist.bind (cs.enc k.1 (if b then x.2.1 else x.1)) x.2.2 := by
    show Dist.bind (cs.gen n) (fun k =>
      Dist.bind (Dist.bind (uniformIdx K hK) fun i => B i k.1) fun x =>
        Dist.bind (cs.enc k.1 (if b then x.2.1 else x.1)) x.2.2) = _
    simp only [Dist.bind_assoc]
  rw [e]
  refine Frac.equiv_trans (prob_bind_comm2216 (cs.gen n) (uniformIdx K hK) fun k i =>
    Dist.bind (B i k.1) fun x =>
      Dist.bind (cs.enc k.1 (if b then x.2.1 else x.1)) x.2.2) ?_
  refine Frac.equiv_trans (Dist.prob_bind _ _ _) ?_
  unfold uniformIdx
  rw [List.map_map]
  exact Frac.equiv_refl _

/-- `LR.redStar` as a scaled sum of single-key hybrids. -/
theorem prob_redStar_hyb (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) {q : Nat}
    (A : PubKey → Dist (Prog Msg Cipher Bool q)) (hq : 0 < q) (n : Nat) (b : Bool) :
    Dist.prob (cpaExperiment cs (redStar cs A hq) n b) (fun b => b) ≈
      Frac.mul ⟨1, q, hq⟩ (Frac.sum ((List.range q).map fun i =>
        Dist.prob (exp cs A n (List.replicate (i + if b then 1 else 0) true)) (fun b => b))) := by
  refine Frac.equiv_trans (prob_redStar cs A hq n b)
    (Frac.equiv_trans (Frac.sum_congr fun i hi => Frac.equiv_of_eq ?_)
      (Frac.equiv_symm (Frac.mul_sum _ _ _)))
  rw [← hybrid_step cs A n i (mem_range_lt hi) b]
  cases b
  · rw [exp_append_false]; rfl
  · rw [← replicate_succ_append]; rfl

/-- Telescoping up to `≈` over an outer index. -/
theorem sum_tele_equiv (P a c : Nat → Frac) : ∀ K : Nat,
    (∀ t, t < K → Frac.add (a t) (P (t + 1)) ≈ Frac.add (P t) (c t)) →
    Frac.add (Frac.sum ((List.range K).map a)) (P K) ≈
      Frac.add (P 0) (Frac.sum ((List.range K).map c))
  | 0, _ => by
      show Frac.add Frac.zero (P 0) ≈ Frac.add (P 0) Frac.zero
      rw [Frac.zero_add, Frac.add_zero]; exact Frac.equiv_refl _
  | K + 1, h => by
      have hs : ∀ f : Nat → Frac, Frac.sum ((List.range (K + 1)).map f) =
          Frac.add (Frac.sum ((List.range K).map f)) (f K) := fun f => by
        rw [list_range_succ, List.map_append, Frac.sum_append]
        show Frac.add _ (Frac.add (f K) Frac.zero) = _
        rw [Frac.add_zero]
      rw [hs a, hs c, Frac.add_assoc, ← Frac.add_assoc (P 0)]
      exact Frac.equiv_trans (Frac.add_congr (Frac.equiv_refl _) (h K (Nat.lt_succ_self K)))
        (Frac.equiv_trans (Frac.equiv_of_eq (Frac.add_assoc _ _ _).symm)
          (Frac.add_congr (sum_tele_equiv P a c K fun t ht => h t (Nat.lt_succ_of_lt ht))
            (Frac.equiv_refl _)))

/-- `LR.absDiff_le_of_tele` with the telescoping identity up to `≈`. -/
theorem absDiff_le_of_tele' {a b c d D : Frac} (h : Frac.add a d ≈ Frac.add c b)
    (h1 : a ≤ Frac.add b D) (h2 : b ≤ Frac.add a D) : Frac.absDiff c d ≤ D := by
  refine Frac.absDiff_le_iff.mpr ⟨?_, ?_⟩
  · apply Frac.add_le_add_cancel_right (p := b)
    have h3 := Frac.le_trans (Frac.le_of_equiv (Frac.equiv_symm h))
      (Frac.add_le_add h1 (Frac.le_refl d))
    rw [Frac.add_assoc, Frac.add_comm b, Frac.add_comm D] at h3
    exact h3
  · apply Frac.add_le_add_cancel_right (p := a)
    have h3 := Frac.le_trans (Frac.le_of_equiv h) (Frac.add_le_add (Frac.le_refl c) h2)
    rw [Frac.add_comm a D, ← Frac.add_assoc, Frac.add_comm a d] at h3
    exact h3

/-! ## Main theorems -/

/-- **Multi-key left-right hybrid, single reduction.**  The multi-key
    advantage of a program with at most `q` queries over `K` keys is at
    most `K * q` times the CPA advantage of the explicit adversary
    `mStar cs K A hK hq n`. -/
theorem madv_le_mul_mStar [Inhabited Msg] (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey)
    (hE : ∀ pk m, Dist.totalWeight (cs.enc pk m) ≈ Frac.one) (K : Nat) {q : Nat}
    (A : List PubKey → Dist (MProg Msg Cipher Bool q)) (hK : 0 < K) (hq : 0 < q) (n : Nat) :
    madv cs K A n ≤
      Frac.mul ⟨K * q, 1, Nat.one_pos⟩ (cpaAdvantage cs (mStar cs K A hK hq n) n) := by
  let P : Nat → Frac := fun T => Dist.prob (mexp cs K A n T) (fun b => b)
  let H : Nat → Nat → Frac := fun t i =>
    Dist.prob (exp cs (keyRed cs K t A n) n (List.replicate i true)) (fun b => b)
  let S : Bool → Nat → Frac := fun b t =>
    Frac.sum ((List.range q).map fun i => H t (i + if b then 1 else 0))
  have hKq : 0 < K * q := Nat.mul_pos hK hq
  have hQ : ∀ x, Frac.mul ⟨K * q, 1, Nat.one_pos⟩ (Frac.mul ⟨1, K * q, hKq⟩ x) ≈ x := fun x => by
    show K * q * (1 * x.num) * x.den = x.num * (1 * (K * q * x.den))
    simp only [Nat.one_mul]; ac_rfl
  have hr : ∀ b : Bool, Dist.prob (cpaExperiment cs (mStar cs K A hK hq n) n b) (fun b => b) ≈
      Frac.mul ⟨1, K * q, hKq⟩ (Frac.sum ((List.range K).map (S b))) := fun b => by
    refine Frac.equiv_trans (prob_cpa_uniform cs (fun t => redStar cs (keyRed cs K t A n) hq) K hK n b)
      (Frac.equiv_trans (Frac.sum_congr fun t _ => ?_) (Frac.equiv_symm (Frac.mul_sum _ _ _)))
    refine Frac.equiv_trans (Frac.mul_congr (Frac.equiv_refl _)
      (prob_redStar_hyb cs (keyRed cs K t A n) hq n b)) ?_
    show 1 * (1 * (S b t).num) * (K * q * (S b t).den) = 1 * (S b t).num * (K * (q * (S b t).den))
    simp only [Nat.one_mul, Nat.mul_assoc]
  have htele : Frac.add (Frac.sum ((List.range K).map (S false))) (P K) ≈
      Frac.add (P 0) (Frac.sum ((List.range K).map (S true))) :=
    sum_tele_equiv P (S false) (S true) K fun t ht => by
      have h0 : H t 0 ≈ P t := by
        have := prob_exp_keyRed cs hE K t t ht A n false (fun _ _ => Iff.rfl) (by simp)
        rw [exp_replicate_false] at this; exact this
      have hq' : H t q ≈ P (t + 1) :=
        prob_exp_keyRed cs hE K t (t + 1) ht A n true (fun j hj => by omega) (by simp)
      exact Frac.equiv_trans (Frac.add_congr (Frac.equiv_refl _) (Frac.equiv_symm hq'))
        (Frac.equiv_trans (Frac.equiv_of_eq (sum_telescope (H t) q))
          (Frac.add_congr h0 (Frac.equiv_refl _)))
  have h0 := hr false
  have h1 := hr true
  have ht := le_add_scaled_absDiff hQ h1 h0
  rw [Frac.absDiff_comm] at ht
  exact absDiff_le_of_tele' htele (le_add_scaled_absDiff hQ h0 h1) ht

/-- **Multi-key left-right hybrid, asymptotic form.**  For polynomially
    many keys and queries, if the explicit reduction `mStar` has
    negligible CPA advantage then the multi-key advantage is negligible. -/
theorem madv_negligible [Inhabited Msg] (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey)
    (hE : ∀ pk m, Dist.totalWeight (cs.enc pk m) ≈ Frac.one)
    (K q : Nat → Nat) (hK : ∀ n, 0 < K n) (hq : ∀ n, 0 < q n)
    (A : (n : Nat) → List PubKey → Dist (MProg Msg Cipher Bool (q n))) (dK dq : Nat)
    (hKpoly : ∀ n, K n ≤ (n + 1) ^ dK) (hqpoly : ∀ n, q n ≤ (n + 1) ^ dq)
    (hneg : Negligible fun n => cpaAdvantage cs (mStar cs (K n) (A n) (hK n) (hq n) n) n) :
    Negligible fun n => madv cs (K n) (A n) n :=
  negligible_mono (fun n => Frac.le_trans (madv_le_mul_mStar cs hE (K n) (A n) (hK n) (hq n) n)
    (Frac.mul_nat_le (by rw [Nat.pow_add]; exact Nat.mul_le_mul (hKpoly n) (hqpoly n)) _))
    (negligible_mul_poly (dK + dq) hneg)


end MLR
