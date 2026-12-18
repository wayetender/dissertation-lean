import ClioBase

/-! # Left-right CPA hybrid (Layer 1)

A program that makes exactly `q` left-right encryption queries under
one public key.  Each query offers two plaintexts; the oracle encrypts
one of them.  Between queries the program may sample arbitrarily. -/

namespace LR

/-- A program with exactly `q` left-right queries, returning `α`. -/
def Prog (Msg Cipher α : Type) : Nat → Type
  | 0 => α
  | q + 1 => Msg × Msg × (Cipher → Dist (Prog Msg Cipher α q))

variable {Msg Cipher α : Type}

/-- Head of a selector list, defaulting to `false` (left). -/
def hd : List Bool → Bool
  | [] => false
  | b :: _ => b

/-- Tail of a selector list. -/
def tl : List Bool → List Bool
  | [] => []
  | _ :: s => s

/-- Run a program; query `j` encrypts the right plaintext iff
    `sel.headD false` is `true` at that point (`sel` is consumed one
    entry per query). -/
def run (e : Msg → Dist Cipher) : (q : Nat) → List Bool → Prog Msg Cipher α q → Dist α
  | 0, _, a => Dist.pure a
  | q + 1, s, (m0, m1, k) =>
      Dist.bind (e (if hd s then m1 else m0)) fun c =>
        Dist.bind (k c) (run e q (tl s))

/-- Run the first `i` queries with right plaintexts, then stop at
    query `i` and return its two plaintexts and continuation. -/
def splitAt (e : Msg → Dist Cipher) (r : Nat) :
    (i : Nat) → Prog Msg Cipher α (r + 1 + i) →
      Dist (Msg × Msg × (Cipher → Dist (Prog Msg Cipher α r)))
  | 0, p => Dist.pure p
  | i + 1, (_, m1, k) =>
      Dist.bind (e m1) fun c => Dist.bind (k c) (splitAt e r i)


/-- Running with `true^i ++ [b]` = split at `i`, answer query `i`
    with `b`, then run the rest with left plaintexts. -/
theorem run_split (e : Msg → Dist Cipher) (r : Nat) (b : Bool) :
    ∀ (i : Nat) (p : Prog Msg Cipher α (r + 1 + i)),
      run e (r + 1 + i) (List.replicate i true ++ [b]) p =
        Dist.bind (splitAt e r i p) fun x =>
          Dist.bind (e (if b then x.2.1 else x.1)) fun c =>
            Dist.bind (x.2.2 c) (run e r [])
  | 0, (m0, m1, k) => by
      rw [splitAt, Dist.bind_pure_left_dist]; rfl
  | i + 1, (m0, m1, k) => by
      show Dist.bind (e (if true then m1 else m0)) (fun c =>
          Dist.bind (k c) (run e (r + 1 + i) (List.replicate i true ++ [b]))) =
        Dist.bind (Dist.bind (e m1) fun c => Dist.bind (k c) (splitAt e r i)) _
      simp only [Dist.bind_assoc, if_true]
      congr 1; funext c; congr 1; funext p'
      exact run_split e r b i p'


/-- Trailing left selections change nothing. -/
theorem run_append_false (e : Msg → Dist Cipher) :
    ∀ (q : Nat) (s : List Bool) (p : Prog Msg Cipher α q),
      run e q (s ++ [false]) p = run e q s p
  | 0, _, _ => rfl
  | q + 1, [], (m0, m1, k) => by
      show Dist.bind (e (if false then m1 else m0)) (fun c => Dist.bind (k c) (run e q [])) = _
      rfl
  | q + 1, b :: s, (m0, m1, k) => by
      show Dist.bind (e (if b then m1 else m0)) (fun c => Dist.bind (k c) (run e q (s ++ [false]))) =
        Dist.bind (e (if b then m1 else m0)) (fun c => Dist.bind (k c) (run e q s))
      congr 1; funext c; congr 1; funext p; exact run_append_false e q s p

variable {Signature PubKey PrivKey : Type}

/-- The left-right experiment: generate a key, let the adversary
    build a `q`-query program from the public key, run it with
    selector list `s`. -/
def exp (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) {q : Nat}
    (A : PubKey → Dist (Prog Msg Cipher Bool q)) (n : Nat) (s : List Bool) : Dist Bool :=
  Dist.bind (cs.gen n) fun k => Dist.bind (A k.1) (run (cs.enc k.1) q s)

/-- Left-right advantage: all-left versus all-right. -/
def adv (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) {q : Nat}
    (A : PubKey → Dist (Prog Msg Cipher Bool q)) (n : Nat) : Frac :=
  Frac.absDiff (Dist.prob (exp cs A n []) (fun b => b))
    (Dist.prob (exp cs A n (List.replicate q true)) (fun b => b))

/-- The `i`-th hybrid reduction: an ordinary CPA adversary that runs
    the program, answering the first `i` queries itself with right
    plaintexts, submits query `i` as its challenge, and answers the
    remaining queries itself with left plaintexts. -/
def redB (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) (r i : Nat)
    (A : PubKey → Dist (Prog Msg Cipher Bool (r + 1 + i))) :
    CPAAdversary Msg Cipher PubKey :=
  fun pk => Dist.bind (A pk) fun p =>
    Dist.bind (splitAt (cs.enc pk) r i p) fun x =>
      Dist.pure (x.1, x.2.1, fun c => Dist.bind (x.2.2 c) (run (cs.enc pk) r []))

/-- Hybrid `i` with challenge bit `b` is exactly the CPA experiment of
    `redB` with bit `b`. -/
theorem exp_eq_cpa (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) (r i : Nat)
    (A : PubKey → Dist (Prog Msg Cipher Bool (r + 1 + i))) (n : Nat) (b : Bool) :
    exp cs A n (List.replicate i true ++ [b]) = cpaExperiment cs (redB cs r i A) n b := by
  show _ = Dist.bind (cs.gen n) fun k => Dist.bind (redB cs r i A k.1) fun x =>
    Dist.bind (cs.enc k.1 (if b then x.2.1 else x.1)) x.2.2
  unfold exp redB
  congr 1; funext k
  simp only [Dist.bind_assoc, Dist.bind_pure_left_dist]
  congr 1; funext p
  exact run_split (cs.enc k.1) r b i p

theorem exp_append_false (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) {q : Nat}
    (A : PubKey → Dist (Prog Msg Cipher Bool q)) (n : Nat) (s : List Bool) :
    exp cs A n (s ++ [false]) = exp cs A n s := by
  unfold exp; congr 1; funext k; congr 1; funext p; exact run_append_false _ q s p

/-- Transport a program family along an equation of query counts. -/
def castA {q q' : Nat} (h : q = q') (A : PubKey → Dist (Prog Msg Cipher Bool q)) :
    PubKey → Dist (Prog Msg Cipher Bool q') :=
  fun pk => cast (congrArg (fun m => Dist (Prog Msg Cipher Bool m)) h) (A pk)

theorem exp_castA (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) {q q' : Nat}
    (h : q = q') (A : PubKey → Dist (Prog Msg Cipher Bool q)) (n : Nat) (s : List Bool) :
    exp cs (castA h A) n s = exp cs A n s := by
  subst h; rfl

theorem replicate_succ_append (a : Bool) : ∀ i : Nat,
    List.replicate (i + 1) a = List.replicate i a ++ [a]
  | 0 => rfl
  | i + 1 => by
      show a :: List.replicate (i + 1) a = a :: (List.replicate i a ++ [a])
      rw [replicate_succ_append a i]

/-- The `i`-th reduction for a `q`-query family (the trivial adversary
    when `i ≥ q`, never used). -/
def redBq (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) {q : Nat}
    (A : PubKey → Dist (Prog Msg Cipher Bool q)) (i : Nat) : CPAAdversary Msg Cipher PubKey :=
  if h : i < q then redB cs (q - 1 - i) i (castA (by omega) A) else fun _ => []

theorem hybrid_step (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) {q : Nat}
    (A : PubKey → Dist (Prog Msg Cipher Bool q)) (n i : Nat) (hi : i < q) (b : Bool) :
    exp cs A n (List.replicate i true ++ [b]) = cpaExperiment cs (redBq cs A i) n b := by
  have h : q = q - 1 - i + 1 + i := by omega
  rw [← exp_castA cs h A, exp_eq_cpa]
  simp only [redBq, dif_pos hi]

/-- **Left-right hybrid, concrete form.**  The left-right advantage of
    a `q`-query program is at most the sum of the ordinary CPA
    advantages of the `q` explicit reductions `redBq cs A i`. -/
theorem adv_le_sum (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) {q : Nat}
    (A : PubKey → Dist (Prog Msg Cipher Bool q)) (n : Nat) :
    adv cs A n ≤
      Frac.sum ((List.range q).map fun i => cpaAdvantage cs (redBq cs A i) n) := by
  have hc := Frac.absDiff_chain_le_sum
    (fun j => Dist.prob (exp cs A n (List.replicate j true)) (fun b => b)) q
  refine Frac.le_trans hc (Frac.sum_le_sum fun i hi => Frac.le_of_equiv (Frac.equiv_of_eq ?_))
  have hi : i < q := mem_range_lt hi
  unfold cpaAdvantage
  rw [← hybrid_step cs A n i hi false, ← hybrid_step cs A n i hi true, exp_append_false,
    replicate_succ_append]

/-! ## Single random-index reduction -/

/-- Uniform distribution on `{0, …, q-1}`. -/
def uniformIdx (q : Nat) (hq : 0 < q) : Dist Nat :=
  (List.range q).map fun i => (i, ⟨1, q, hq⟩)

/-- The single CPA adversary: pick a hybrid index uniformly, run that
    hybrid reduction. -/
def redStar (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) {q : Nat}
    (A : PubKey → Dist (Prog Msg Cipher Bool q)) (hq : 0 < q) :
    CPAAdversary Msg Cipher PubKey :=
  fun pk => Dist.bind (uniformIdx q hq) fun i => redBq cs A i pk

/-- The CPA experiment of `redStar` is the uniform average of the
    experiments of the `redBq cs A i`. -/
theorem prob_redStar (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) {q : Nat}
    (A : PubKey → Dist (Prog Msg Cipher Bool q)) (hq : 0 < q) (n : Nat) (b : Bool) :
    Dist.prob (cpaExperiment cs (redStar cs A hq) n b) (fun b => b) ≈
      Frac.sum ((List.range q).map fun i => Frac.mul ⟨1, q, hq⟩
        (Dist.prob (cpaExperiment cs (redBq cs A i) n b) (fun b => b))) := by
  have e : cpaExperiment cs (redStar cs A hq) n b =
      Dist.bind (cs.gen n) fun k => Dist.bind (uniformIdx q hq) fun i =>
        Dist.bind (redBq cs A i k.1) fun x =>
          Dist.bind (cs.enc k.1 (if b then x.2.1 else x.1)) x.2.2 := by
    show Dist.bind (cs.gen n) (fun k =>
      Dist.bind (Dist.bind (uniformIdx q hq) fun i => redBq cs A i k.1) fun x =>
        Dist.bind (cs.enc k.1 (if b then x.2.1 else x.1)) x.2.2) = _
    simp only [Dist.bind_assoc]
  rw [e]
  refine Frac.equiv_trans (prob_bind_comm2216 (cs.gen n) (uniformIdx q hq) fun k i =>
    Dist.bind (redBq cs A i k.1) fun x =>
      Dist.bind (cs.enc k.1 (if b then x.2.1 else x.1)) x.2.2) ?_
  refine Frac.equiv_trans (Dist.prob_bind _ _ _) ?_
  unfold uniformIdx
  rw [List.map_map]
  exact Frac.equiv_refl _

/-- Telescoping: `Σ_{i<q} P i + P q = P 0 + Σ_{i<q} P (i+1)`. -/
theorem sum_telescope (P : Nat → Frac) : ∀ q : Nat,
    Frac.add (Frac.sum ((List.range q).map P)) (P q) =
      Frac.add (P 0) (Frac.sum ((List.range q).map fun i => P (i + 1)))
  | 0 => by
      show Frac.add Frac.zero (P 0) = Frac.add (P 0) Frac.zero
      rw [Frac.zero_add, Frac.add_zero]
  | q + 1 => by
      have h : ∀ f : Nat → Frac, Frac.sum ((List.range (q + 1)).map f) =
          Frac.add (Frac.sum ((List.range q).map f)) (f q) := fun f => by
        rw [list_range_succ, List.map_append, Frac.sum_append]
        show Frac.add _ (Frac.add (f q) Frac.zero) = _
        rw [Frac.add_zero]
      rw [h P, h fun i => P (i + 1), sum_telescope P q, Frac.add_assoc]

/-- If `a + d = c + b` and `a`, `b` are within `D` of each other, so are `c`, `d`. -/
theorem absDiff_le_of_tele {a b c d D : Frac} (h : Frac.add a d = Frac.add c b)
    (h1 : a ≤ Frac.add b D) (h2 : b ≤ Frac.add a D) : Frac.absDiff c d ≤ D := by
  refine Frac.absDiff_le_iff.mpr ⟨?_, ?_⟩
  · apply Frac.add_le_add_cancel_right (p := b)
    have h3 : Frac.add a d ≤ Frac.add (Frac.add b D) d := Frac.add_le_add h1 (Frac.le_refl d)
    rw [h, Frac.add_assoc, Frac.add_comm b, Frac.add_comm D] at h3
    exact h3
  · apply Frac.add_le_add_cancel_right (p := a)
    have h3 : Frac.add c b ≤ Frac.add c (Frac.add a D) := Frac.add_le_add (Frac.le_refl c) h2
    rw [← h, Frac.add_comm a D, ← Frac.add_assoc, Frac.add_comm a d] at h3
    exact h3

/-- Undo a scaling by `w` (with inverse `Q`) inside an `absDiff` bound. -/
theorem le_add_scaled_absDiff {Q w : Frac} (hQ : ∀ x, Frac.mul Q (Frac.mul w x) ≈ x)
    {r r' s s' : Frac} (hr : r ≈ Frac.mul w s) (hr' : r' ≈ Frac.mul w s') :
    s ≤ Frac.add s' (Frac.mul Q (Frac.absDiff r r')) :=
  Frac.le_trans
    (Frac.le_of_equiv (Frac.equiv_symm
      (Frac.equiv_trans (Frac.mul_congr (Frac.equiv_refl Q) hr) (hQ s))))
    (Frac.le_trans (Frac.mul_le_mul_left (Frac.le_add_absDiff r r'))
      (Frac.le_of_equiv (Frac.equiv_trans (Frac.mul_add_equiv _ _ _)
        (Frac.add_congr (Frac.equiv_trans (Frac.mul_congr (Frac.equiv_refl Q) hr') (hQ s'))
          (Frac.equiv_refl _)))))

/-- **Left-right hybrid, single reduction.**  The left-right advantage
    of a `q`-query program is at most `q` times the CPA advantage of
    the random-index reduction `redStar cs A hq`. -/
theorem adv_le_mul_redStar (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) {q : Nat}
    (A : PubKey → Dist (Prog Msg Cipher Bool q)) (hq : 0 < q) (n : Nat) :
    adv cs A n ≤ Frac.mul ⟨q, 1, Nat.one_pos⟩ (cpaAdvantage cs (redStar cs A hq) n) := by
  let P : Nat → Frac := fun j => Dist.prob (exp cs A n (List.replicate j true)) (fun b => b)
  have hQ : ∀ x, Frac.mul ⟨q, 1, Nat.one_pos⟩ (Frac.mul ⟨1, q, hq⟩ x) ≈ x := fun x => by
    show q * (1 * x.num) * x.den = x.num * (1 * (q * x.den))
    simp only [Nat.one_mul]; ac_rfl
  have hr : ∀ b : Bool, Dist.prob (cpaExperiment cs (redStar cs A hq) n b) (fun b => b) ≈
      Frac.mul ⟨1, q, hq⟩ (Frac.sum ((List.range q).map fun i =>
        P (i + if b then 1 else 0))) := fun b => by
    refine Frac.equiv_trans (prob_redStar cs A hq n b)
      (Frac.equiv_trans (Frac.sum_congr fun i hi => Frac.equiv_of_eq ?_)
        (Frac.equiv_symm (Frac.mul_sum _ _ _)))
    rw [← hybrid_step cs A n i (mem_range_lt hi) b]
    cases b
    · rw [exp_append_false]; rfl
    · rw [← replicate_succ_append]; rfl
  have h0 := hr false
  have h1 := hr true
  have ht := le_add_scaled_absDiff hQ h1 h0
  rw [Frac.absDiff_comm] at ht
  exact absDiff_le_of_tele (sum_telescope P q) (le_add_scaled_absDiff hQ h0 h1) ht

/-- A negligible function times a polynomial is negligible. -/
theorem negligible_mul_poly {f : Nat → Frac} (d : Nat) (hf : Negligible f) :
    Negligible fun n => Frac.mul ⟨(n + 1) ^ d, 1, Nat.one_pos⟩ (f n) := by
  intro c
  obtain ⟨N, hN⟩ := hf (c + d)
  refine ⟨N, fun n hn => ?_⟩
  have h : (f n).num * (n + 1) ^ (c + d) < 1 * (f n).den := hN n hn
  show (n + 1) ^ d * (f n).num * (n + 1) ^ c < 1 * (1 * (f n).den)
  rw [Nat.pow_add] at h
  calc (n + 1) ^ d * (f n).num * (n + 1) ^ c
      = (f n).num * ((n + 1) ^ c * (n + 1) ^ d) := by ac_rfl
    _ < 1 * (f n).den := h
    _ = 1 * (1 * (f n).den) := by simp only [Nat.one_mul]

/-- **Left-right hybrid, asymptotic form.**  For polynomially many
    queries, if the random-index reduction has negligible CPA
    advantage then the left-right advantage is negligible. -/
theorem adv_negligible (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey)
    (q : Nat → Nat) (hq : ∀ n, 0 < q n)
    (A : (n : Nat) → PubKey → Dist (Prog Msg Cipher Bool (q n))) (d : Nat)
    (hpoly : ∀ n, q n ≤ (n + 1) ^ d)
    (hneg : Negligible fun n => cpaAdvantage cs (redStar cs (A n) (hq n)) n) :
    Negligible fun n => adv cs (A n) n :=
  negligible_mono (fun n => Frac.le_trans (adv_le_mul_redStar cs (A n) (hq n) n)
    (Frac.mul_nat_le (hpoly n) _)) (negligible_mul_poly d hneg)

end LR
