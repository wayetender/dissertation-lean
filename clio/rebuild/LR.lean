import CTAGame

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

end LR
