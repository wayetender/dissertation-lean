import ClioBase

/-! # IND-CCA2 and the multi-key left-right CCA hybrid

* `OProg`, `ccaExperiment`, `ccaAdvantage`: the standard two-phase
  IND-CCA2 game with a decryption oracle (query-bounded interaction
  trees; a phase-2 query on the challenge ciphertext is refused).  The
  challenge messages must have equal length (`cs.len`, dissertation
  Def. 10): otherwise the experiment outputs `false` for both bits.
* `CProg`, `cexp`, `cadv`: multi-key left-right programs with
  decryption queries; a decryption of a ciphertext previously returned
  by a left-right query to the same key is refused, and a left-right
  query with messages of unequal length aborts the run (for both bits).
* `cadv_le_mul_cStar`: the multi-key LR-CCA advantage is at most
  `K * q` times the CCA advantage of one explicit adversary `cStar`. -/

namespace CCA

/-! ## Generic hybrid-argument helpers -/

/-- Uniform distribution on `{0, …, q-1}`. -/
def uniformIdx (q : Nat) (hq : 0 < q) : Dist Nat :=
  (List.range q).map fun i => (i, ⟨1, q, hq⟩)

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

/-- If `a + d ≈ c + b` and `a`, `b` are within `D` of each other, so are `c`, `d`. -/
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

/-- Negligible functions are closed under addition. -/
theorem negligible_add {f g : Nat → Frac} (hf : Negligible f) (hg : Negligible g) :
    Negligible fun n => Frac.add (f n) (g n) := by
  intro c
  obtain ⟨N1, h1⟩ := hf (c + 1)
  obtain ⟨N2, h2⟩ := hg (c + 1)
  refine ⟨N1 + N2 + 1, fun n hn => ?_⟩
  have a1 : (f n).num * (n + 1) ^ (c + 1) < 1 * (f n).den := h1 n (by omega)
  have a2 : (g n).num * (n + 1) ^ (c + 1) < 1 * (g n).den := h2 n (by omega)
  show ((f n).num * (g n).den + (g n).num * (f n).den) * (n + 1) ^ c < 1 * ((f n).den * (g n).den)
  have two : ∀ x : Nat, x * (n + 1) ^ c * 2 ≤ x * (n + 1) ^ (c + 1) := fun x => by
    rw [Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  have b1 := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt (two _) a1) (g n).den_pos
  have b2 := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt (two _) a2) (f n).den_pos
  rw [Nat.add_mul, Nat.one_mul]
  have e1 : (f n).num * (n + 1) ^ c * 2 * (g n).den = (f n).num * (g n).den * (n + 1) ^ c * 2 := by
    ac_rfl
  have e2 : (g n).num * (n + 1) ^ c * 2 * (f n).den = (g n).num * (f n).den * (n + 1) ^ c * 2 := by
    ac_rfl
  have e3 : 1 * (g n).den * (f n).den = (f n).den * (g n).den := by ac_rfl
  rw [e1] at b1; rw [e2, e3] at b2; rw [Nat.one_mul] at b1
  omega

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

/-! ## Oracle programs and the IND-CCA2 game -/

/-- An interaction tree making at most `q` queries of type `Q` (answers
    of type `R`), sampling between queries, returning `α`. -/
def OProg (Q R α : Type) : Nat → Type
  | 0 => α
  | q + 1 => α ⊕ (Q × (R → Dist (OProg Q R α q)))

variable {Q R α Msg Cipher Signature PubKey PrivKey : Type}

/-- Run an oracle program against a deterministic oracle `f`. -/
def orun (f : Q → R) : (q : Nat) → OProg Q R α q → Dist α
  | 0, a => Dist.pure a
  | _ + 1, Sum.inl a => Dist.pure a
  | q + 1, Sum.inr (c, k) => Dist.bind (k (f c)) (orun f q)

/-- The program that returns `a` without querying. -/
def OProg.ret (a : α) : (q : Nat) → OProg Q R α q
  | 0 => a
  | _ + 1 => Sum.inl a

/-- Query `c` and continue with `k` (returns `a0` if no budget is left). -/
def OProg.ask (a0 : α) (c : Q) : (F : Nat) → (R → Dist (OProg Q R α (F - 1))) → OProg Q R α F
  | 0, _ => a0
  | _ + 1, k => Sum.inr (c, k)

theorem orun_ret (f : Q → R) (a : α) : ∀ q : Nat, orun f q (OProg.ret a q) = Dist.pure a
  | 0 => rfl
  | _ + 1 => rfl

theorem orun_ask (f : Q → R) (a0 : α) (c : Q) :
    ∀ (F : Nat) (k : R → Dist (OProg Q R α (F - 1))), 0 < F →
      orun f F (OProg.ask a0 c F k) = Dist.bind (k (f c)) (orun f (F - 1))
  | 0, _, h => absurd h (Nat.lt_irrefl 0)
  | _ + 1, _, _ => rfl

/-- An IND-CCA2 adversary: given the public key, phase 1 makes at most
    `q1` decryption queries and outputs two messages and a continuation;
    the continuation receives the challenge ciphertext and makes at most
    `q2` further decryption queries before guessing. -/
abbrev CCAAdversary (Msg Cipher PubKey : Type) (q1 q2 : Nat) :=
  PubKey → Dist (OProg Cipher (Option Msg)
    (Msg × Msg × (Cipher → Dist (OProg Cipher (Option Msg) Bool q2))) q1)

/-- The IND-CCA2 experiment with challenge bit `b`.  Phase-1 queries
    are answered `some (dec sk c)`; phase-2 queries likewise, except
    that a query on the challenge ciphertext is refused (`none`).  The
    challenge messages must satisfy `|m0| = |m1|` (Def. 10); if they do
    not, the adversary loses: the experiment outputs `false` whatever
    `b` is. -/
def ccaExperiment [DecidableEq Cipher] (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey)
    {q1 q2 : Nat} (A : CCAAdversary Msg Cipher PubKey q1 q2) (n : Nat) (b : Bool) : Dist Bool :=
  Dist.bind (cs.gen n) fun k => Dist.bind (A k.1) fun P =>
    Dist.bind (orun (fun c => some (cs.dec k.2 c)) q1 P) fun x =>
      if cs.len x.1 = cs.len x.2.1 then
        Dist.bind (cs.enc k.1 (if b then x.2.1 else x.1)) fun c =>
          Dist.bind (x.2.2 c) (orun (fun c' => if c' = c then none else some (cs.dec k.2 c')) q2)
      else Dist.pure false

/-- The IND-CCA2 advantage of `A` at security parameter `n`. -/
def ccaAdvantage [DecidableEq Cipher] (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey)
    {q1 q2 : Nat} (A : CCAAdversary Msg Cipher PubKey q1 q2) (n : Nat) : Frac :=
  Frac.absDiff (Dist.prob (ccaExperiment cs A n false) (fun b => b))
    (Dist.prob (ccaExperiment cs A n true) (fun b => b))

/-! ## Multi-key left-right programs with decryption -/

/-- A program making at most `q` queries, each either a left-right
    encryption `(j, m0, m1)` or a decryption `(j, c)` for key index `j`. -/
def CProg (Msg Cipher α : Type) : Nat → Type
  | 0 => α
  | q + 1 => α ⊕ ((Nat × Msg × Msg × (Cipher → Dist (CProg Msg Cipher α q))) ⊕
      (Nat × Cipher × (Option Msg → Dist (CProg Msg Cipher α q))))

/-- Run a program in hybrid `(T, i)`: a left-right query to key `j`
    gets the right plaintext iff `j < T`, or `j = T` and fewer than `i`
    left-right queries went to key `T` so far.  `L` records the
    `(key, ciphertext)` pairs returned by left-right queries; a
    decryption query on a recorded pair is refused (`none`), any other
    is answered by `D`.  A left-right query whose messages differ in
    length (`len`) aborts the run (empty distribution) in every hybrid. -/
def crun [DecidableEq Cipher] (len : Msg → Nat) (E : Nat → Msg → Dist Cipher) (D : Nat → Cipher → Option Msg)
    (T : Nat) : (q : Nat) → Nat → List (Nat × Cipher) → CProg Msg Cipher α q → Dist α
  | 0, _, _, a => Dist.pure a
  | _ + 1, _, _, Sum.inl a => Dist.pure a
  | q + 1, i, L, Sum.inr (Sum.inl (j, m0, m1, k)) =>
      if len m0 = len m1 then
        Dist.bind (E j (if j < T ∨ (j = T ∧ 0 < i) then m1 else m0)) fun c =>
          Dist.bind (k c) (crun len E D T q (if j = T then i - 1 else i) ((j, c) :: L))
      else []
  | q + 1, i, L, Sum.inr (Sum.inr (j, c, k)) =>
      Dist.bind (k (if (j, c) ∈ L then none else D j c)) (crun len E D T q i L)

section
variable [DecidableEq Cipher] (len : Msg → Nat) (E : Nat → Msg → Dist Cipher)
  (D : Nat → Cipher → Option Msg)

theorem crun_lr (T q i : Nat) (L : List (Nat × Cipher)) (j : Nat) (m0 m1 : Msg)
    (k : Cipher → Dist (CProg Msg Cipher α q)) (hl : len m0 = len m1) :
    crun len E D T (q + 1) i L (Sum.inr (Sum.inl (j, m0, m1, k))) =
      Dist.bind (E j (if j < T ∨ (j = T ∧ 0 < i) then m1 else m0)) fun c =>
        Dist.bind (k c) (crun len E D T q (if j = T then i - 1 else i) ((j, c) :: L)) :=
  if_pos hl

theorem crun_lr_ne (T q i : Nat) (L : List (Nat × Cipher)) (j : Nat) (m0 m1 : Msg)
    (k : Cipher → Dist (CProg Msg Cipher α q)) (hl : len m0 ≠ len m1) :
    crun len E D T (q + 1) i L (Sum.inr (Sum.inl (j, m0, m1, k))) = [] := if_neg hl

theorem crun_dec (T q i : Nat) (L : List (Nat × Cipher)) (j : Nat) (c : Cipher)
    (k : Option Msg → Dist (CProg Msg Cipher α q)) :
    crun len E D T (q + 1) i L (Sum.inr (Sum.inr (j, c, k))) =
      Dist.bind (k (if (j, c) ∈ L then none else D j c)) (crun len E D T q i L) := rfl

/-- Once the right-budget of key `T` covers all remaining queries, the
    hybrid is the next key's hybrid with budget `0`. -/
theorem crun_full (T : Nat) : ∀ (q i : Nat) (L : List (Nat × Cipher))
    (p : CProg Msg Cipher α q), q ≤ i → crun len E D T q i L p = crun len E D (T + 1) q 0 L p
  | 0, _, _, _, _ => rfl
  | _ + 1, _, _, Sum.inl _, _ => rfl
  | q + 1, i, L, Sum.inr (Sum.inl (j, m0, m1, k)), h => by
      by_cases hl : len m0 = len m1
      case neg => rw [crun_lr_ne _ _ _ _ _ _ _ _ _ _ _ hl, crun_lr_ne _ _ _ _ _ _ _ _ _ _ _ hl]
      rw [crun_lr _ _ _ _ _ _ _ _ _ _ _ hl, crun_lr _ _ _ _ _ _ _ _ _ _ _ hl]
      have e1 : (if j < T ∨ (j = T ∧ 0 < i) then m1 else m0) =
          (if j < T + 1 ∨ (j = T + 1 ∧ 0 < 0) then m1 else m0) := by
        by_cases hj : j ≤ T
        · rw [if_pos (by omega), if_pos (by omega)]
        · rw [if_neg (by omega), if_neg (by omega)]
      have e2 : (if j = T + 1 then 0 - 1 else 0) = 0 := by split <;> rfl
      rw [e1, e2]
      congr 1; funext c; congr 1; funext p'
      exact crun_full T q _ _ p' (by split <;> omega)
  | q + 1, i, L, Sum.inr (Sum.inr (j, c, k)), h => by
      rw [crun_dec, crun_dec]
      congr 1; funext p'
      exact crun_full T q i L p' (by omega)

/-! ## The reduction on programs

`E`: encryption oracle for all keys (public); `D'`: the reduction's own
decryption for keys other than `t`; key `t` is the challenge key. -/

variable (D' : Nat → Cipher → Option Msg) (t : Nat)

/-- Phase 2 of the reduction (after the challenge, which is recorded in
    `L`): left-right queries are answered right for keys `< t`, left
    otherwise (unequal lengths abort); decryptions of recorded pairs are
    refused, others go to the CCA oracle (key `t`) or are computed with
    `D'`. -/
def conv2 [Inhabited α] : (q F : Nat) → List (Nat × Cipher) → CProg Msg Cipher α q →
    Dist (OProg Cipher (Option Msg) α F)
  | 0, F, _, a => Dist.pure (OProg.ret a F)
  | _ + 1, F, _, Sum.inl a => Dist.pure (OProg.ret a F)
  | q + 1, F, L, Sum.inr (Sum.inl (j, m0, m1, k)) =>
      if len m0 = len m1 then
        Dist.bind (E j (if j < t then m1 else m0)) fun c =>
          Dist.bind (k c) (conv2 q F ((j, c) :: L))
      else []
  | q + 1, F, L, Sum.inr (Sum.inr (j, c, k)) =>
      if (j, c) ∈ L then Dist.bind (k none) (conv2 q F L)
      else if j = t then
        Dist.pure (OProg.ask default c F fun r => Dist.bind (k r) (conv2 q (F - 1) L))
      else Dist.bind (k (D' j c)) (conv2 q F L)

/-- Phase 1 of the reduction with hybrid index `i`: the first `i`
    left-right queries to key `t` are encrypted right by the reduction
    itself, the next one is submitted as the challenge (its continuation
    is `conv2`).  If the program ends first, a dummy challenge is
    submitted.  A left-right query with messages of unequal length
    aborts, so every submitted challenge has `|m0| = |m1|`. -/
def conv1 [Inhabited Msg] [Inhabited α] (F2 : Nat) :
    (q F i : Nat) → List (Nat × Cipher) → CProg Msg Cipher α q →
      Dist (OProg Cipher (Option Msg)
        (Msg × Msg × (Cipher → Dist (OProg Cipher (Option Msg) α F2))) F)
  | 0, F, _, _, a => Dist.pure (OProg.ret (default, default, fun _ => Dist.pure (OProg.ret a F2)) F)
  | _ + 1, F, _, _, Sum.inl a =>
      Dist.pure (OProg.ret (default, default, fun _ => Dist.pure (OProg.ret a F2)) F)
  | q + 1, F, i, L, Sum.inr (Sum.inl (j, m0, m1, k)) =>
      if len m0 = len m1 then
        if j = t then
          match i with
          | 0 => Dist.pure (OProg.ret
              (m0, m1, fun c => Dist.bind (k c) (conv2 len E D' t q F2 ((t, c) :: L))) F)
          | i + 1 => Dist.bind (E t m1) fun c => Dist.bind (k c) (conv1 F2 q F i ((t, c) :: L))
        else Dist.bind (E j (if j < t then m1 else m0)) fun c =>
          Dist.bind (k c) (conv1 F2 q F i ((j, c) :: L))
      else []
  | q + 1, F, i, L, Sum.inr (Sum.inr (j, c, k)) =>
      if (j, c) ∈ L then Dist.bind (k none) (conv1 F2 q F i L)
      else if j = t then
        Dist.pure (OProg.ask (default, default, fun _ => []) c F fun r =>
          Dist.bind (k r) (conv1 F2 q (F - 1) i L))
      else Dist.bind (k (D' j c)) (conv1 F2 q F i L)


theorem conv2_lr [Inhabited α] (q F : Nat) (L : List (Nat × Cipher)) (j : Nat) (m0 m1 : Msg)
    (k : Cipher → Dist (CProg Msg Cipher α q)) :
    conv2 len E D' t (q + 1) F L (Sum.inr (Sum.inl (j, m0, m1, k))) =
      if len m0 = len m1 then
        Dist.bind (E j (if j < t then m1 else m0)) fun c =>
          Dist.bind (k c) (conv2 len E D' t q F ((j, c) :: L))
      else [] := rfl

theorem conv2_dec [Inhabited α] (q F : Nat) (L : List (Nat × Cipher)) (j : Nat) (c : Cipher)
    (k : Option Msg → Dist (CProg Msg Cipher α q)) :
    conv2 len E D' t (q + 1) F L (Sum.inr (Sum.inr (j, c, k))) =
      if (j, c) ∈ L then Dist.bind (k none) (conv2 len E D' t q F L)
      else if j = t then
        Dist.pure (OProg.ask default c F fun r => Dist.bind (k r) (conv2 len E D' t q (F - 1) L))
      else Dist.bind (k (D' j c)) (conv2 len E D' t q F L) := rfl

theorem conv1_lr [Inhabited Msg] [Inhabited α] (F2 q F i : Nat) (L : List (Nat × Cipher))
    (j : Nat) (m0 m1 : Msg) (k : Cipher → Dist (CProg Msg Cipher α q)) :
    conv1 len E D' t F2 (q + 1) F i L (Sum.inr (Sum.inl (j, m0, m1, k))) =
      if len m0 = len m1 then
        if j = t then
          match i with
          | 0 => Dist.pure (OProg.ret
              (m0, m1, fun c => Dist.bind (k c) (conv2 len E D' t q F2 ((t, c) :: L))) F)
          | i + 1 => Dist.bind (E t m1) fun c =>
              Dist.bind (k c) (conv1 len E D' t F2 q F i ((t, c) :: L))
        else Dist.bind (E j (if j < t then m1 else m0)) fun c =>
          Dist.bind (k c) (conv1 len E D' t F2 q F i ((j, c) :: L))
      else [] := rfl

theorem conv1_dec [Inhabited Msg] [Inhabited α] (F2 q F i : Nat) (L : List (Nat × Cipher))
    (j : Nat) (c : Cipher) (k : Option Msg → Dist (CProg Msg Cipher α q)) :
    conv1 len E D' t F2 (q + 1) F i L (Sum.inr (Sum.inr (j, c, k))) =
      if (j, c) ∈ L then Dist.bind (k none) (conv1 len E D' t F2 q F i L)
      else if j = t then
        Dist.pure (OProg.ask (default, default, fun _ => []) c F fun r =>
          Dist.bind (k r) (conv1 len E D' t F2 q (F - 1) i L))
      else Dist.bind (k (D' j c)) (conv1 len E D' t F2 q F i L) := rfl

/-- Phase 2 of the reduction, run against the CCA oracle that refuses
    the challenge `cs`, is exactly the hybrid `(t, 0)` from the same
    state (provided the challenge is recorded and the budget suffices). -/
theorem conv2_run [Inhabited α] (d : Cipher → Msg)
    (hD' : ∀ j c, j ≠ t → D' j c = D j c) (hDt : ∀ c, D t c = some (d c)) (cs : Cipher) :
    ∀ (q F : Nat) (L : List (Nat × Cipher)) (p : CProg Msg Cipher α q), q ≤ F → (t, cs) ∈ L →
      Dist.bind (conv2 len E D' t q F L p)
          (orun (fun c => if c = cs then none else some (d c)) F) = crun len E D t q 0 L p
  | 0, F, _, a, _, _ => by
      show Dist.bind (Dist.pure (OProg.ret a F)) _ = Dist.pure a
      rw [Dist.bind_pure_left_dist, orun_ret]
  | _ + 1, F, _, Sum.inl a, _, _ => by
      show Dist.bind (Dist.pure (OProg.ret a F)) _ = Dist.pure a
      rw [Dist.bind_pure_left_dist, orun_ret]
  | q + 1, F, L, Sum.inr (Sum.inl (j, m0, m1, k)), hF, hL => by
      rw [conv2_lr]
      by_cases hl : len m0 = len m1
      case neg => rw [if_neg hl, crun_lr_ne _ _ _ _ _ _ _ _ _ _ _ hl]; rfl
      rw [if_pos hl, crun_lr _ _ _ _ _ _ _ _ _ _ _ hl]
      have e1 : (if j < t ∨ (j = t ∧ 0 < 0) then m1 else m0) = (if j < t then m1 else m0) := by
        by_cases hj : j < t
        · rw [if_pos (Or.inl hj), if_pos hj]
        · rw [if_neg (by omega), if_neg hj]
      have e2 : (if j = t then 0 - 1 else 0) = 0 := by split <;> rfl
      rw [e1, e2]
      simp only [Dist.bind_assoc]
      congr 1; funext c; congr 1; funext p'
      exact conv2_run d hD' hDt cs q F _ p' (by omega) (List.mem_cons_of_mem _ hL)
  | q + 1, F, L, Sum.inr (Sum.inr (j, c, k)), hF, hL => by
      rw [conv2_dec, crun_dec]
      by_cases hm : (j, c) ∈ L
      · rw [if_pos hm, if_pos hm, Dist.bind_assoc]
        congr 1; funext p'
        exact conv2_run d hD' hDt cs q F L p' (by omega) hL
      · rw [if_neg hm, if_neg hm]
        by_cases hj : j = t
        · subst j
          have hc : c ≠ cs := fun h => hm (h ▸ hL)
          rw [if_pos rfl, Dist.bind_pure_left_dist, orun_ask _ _ _ _ _ (by omega), if_neg hc,
            hDt, Dist.bind_assoc]
          congr 1; funext p'
          exact conv2_run d hD' hDt cs q (F - 1) L p' (by omega) hL
        · rw [if_neg hj, hD' j c hj, Dist.bind_assoc]
          congr 1; funext p'
          exact conv2_run d hD' hDt cs q F L p' (by omega) hL

/-- Phase 1 of the reduction with index `i`, followed by the CCA
    challenge with bit `b` and phase 2, has the same outcome
    probabilities as the hybrid `(t, i + b)`. -/
theorem conv1_run [Inhabited Msg] [Inhabited α] (d : Cipher → Msg)
    (hD' : ∀ j c, j ≠ t → D' j c = D j c) (hDt : ∀ c, D t c = some (d c))
    (hE : ∀ m, Dist.totalWeight (E t m) ≈ Frac.one) (g : α → Bool) (F2 : Nat) (b : Bool)
    (Z : Dist α) :
    ∀ (q F i h : Nat) (L : List (Nat × Cipher)) (p : CProg Msg Cipher α q),
      q ≤ F → q ≤ F2 → h = i + (if b then 1 else 0) →
      Dist.prob (Dist.bind (conv1 len E D' t F2 q F i L p) fun P =>
        Dist.bind (orun (fun c => some (d c)) F P) fun x =>
          if len x.1 = len x.2.1 then
            Dist.bind (E t (if b then x.2.1 else x.1)) fun c =>
              Dist.bind (x.2.2 c) (orun (fun c' => if c' = c then none else some (d c')) F2)
          else Z) g ≈
        Dist.prob (crun len E D t q h L p) g
  | 0, F, _, _, _, a, _, _, _ => by
      show Dist.prob (Dist.bind (Dist.pure (OProg.ret _ F)) _) g ≈ Dist.prob (Dist.pure a) g
      simp only [Dist.bind_pure_left_dist, orun_ret, ↓reduceIte]
      exact Dist.prob_bind_const (hE _)
  | _ + 1, F, _, _, _, Sum.inl a, _, _, _ => by
      show Dist.prob (Dist.bind (Dist.pure (OProg.ret _ F)) _) g ≈ Dist.prob (Dist.pure a) g
      simp only [Dist.bind_pure_left_dist, orun_ret, ↓reduceIte]
      exact Dist.prob_bind_const (hE _)
  | q + 1, F, i, h, L, Sum.inr (Sum.inl (j, m0, m1, k)), hF, hF2, hh => by
      rw [conv1_lr]
      by_cases hl : len m0 = len m1
      case neg => rw [if_neg hl, crun_lr_ne _ _ _ _ _ _ _ _ _ _ _ hl]; exact Frac.equiv_refl _
      rw [if_pos hl, crun_lr _ _ _ _ _ _ _ _ _ _ _ hl]
      by_cases hj : j = t
      · subst j
        rw [if_pos rfl]
        cases i with
        | zero =>
          have e1 : (if t < t ∨ (t = t ∧ 0 < h) then m1 else m0) = (if b then m1 else m0) := by
            cases b
            · rw [if_neg (by simp at hh; omega)]; rfl
            · rw [if_pos (by simp at hh; omega)]; rfl
          have e2 : (if t = t then h - 1 else h) = 0 := by
            rw [if_pos rfl]; cases b <;> simp at hh <;> omega
          rw [e1, e2]
          simp only [Dist.bind_pure_left_dist, orun_ret, Dist.bind_assoc, if_pos hl]
          refine Frac.equiv_of_eq (congrArg (fun x => Dist.prob x g) ?_)
          congr 1; funext c; congr 1; funext p'
          exact conv2_run len E D D' t d hD' hDt c q F2 _ p' (by omega) (List.mem_cons_self _ _)
        | succ i =>
          have e1 : (if t < t ∨ (t = t ∧ 0 < h) then m1 else m0) = m1 := by
            rw [if_pos (by cases b <;> simp at hh <;> omega)]
          rw [e1, if_pos rfl]
          simp only [Dist.bind_assoc]
          exact Dist.prob_bind_congr fun c _ => Dist.prob_bind_congr fun p' _ =>
            conv1_run d hD' hDt hE g F2 b Z q F i (h - 1) _ p' (by omega) (by omega)
              (by cases b <;> simp at hh ⊢ <;> omega)
      · have e1 : (if j < t ∨ (j = t ∧ 0 < h) then m1 else m0) = (if j < t then m1 else m0) := by
          by_cases hj' : j < t
          · rw [if_pos (Or.inl hj'), if_pos hj']
          · rw [if_neg (by omega), if_neg hj']
        rw [if_neg hj, e1, if_neg hj]
        simp only [Dist.bind_assoc]
        exact Dist.prob_bind_congr fun c _ => Dist.prob_bind_congr fun p' _ =>
          conv1_run d hD' hDt hE g F2 b Z q F i h _ p' (by omega) (by omega) hh
  | q + 1, F, i, h, L, Sum.inr (Sum.inr (j, c, k)), hF, hF2, hh => by
      rw [conv1_dec, crun_dec]
      by_cases hm : (j, c) ∈ L
      · rw [if_pos hm, if_pos hm, Dist.bind_assoc]
        exact Dist.prob_bind_congr fun p' _ =>
          conv1_run d hD' hDt hE g F2 b Z q F i h L p' (by omega) (by omega) hh
      · rw [if_neg hm, if_neg hm]
        by_cases hj : j = t
        · subst j
          rw [if_pos rfl, Dist.bind_pure_left_dist, orun_ask _ _ _ _ _ (by omega), hDt]
          simp only [Dist.bind_assoc]
          exact Dist.prob_bind_congr fun p' _ =>
            conv1_run d hD' hDt hE g F2 b Z q (F - 1) i h L p' (by omega) (by omega) hh
        · rw [if_neg hj, hD' j c hj, Dist.bind_assoc]
          exact Dist.prob_bind_congr fun p' _ =>
            conv1_run d hD' hDt hE g F2 b Z q F i h L p' (by omega) (by omega) hh

end

/-! ## Keys and the multi-key experiment -/

/-- `K` independently generated key pairs.  Secret keys are wrapped in
    `some` so that the reduction can leave the challenge slot empty. -/
def genKeys (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) (n : Nat) :
    Nat → Dist (List (PubKey × Option PrivKey))
  | 0 => Dist.pure []
  | K + 1 => Dist.bind (cs.gen n) fun k =>
      Dist.bind (genKeys cs n K) fun l => Dist.pure ((k.1, some k.2) :: l)

/-- Encryption oracle for a key list; an out-of-range key index aborts
    the run (empty distribution). -/
def encO (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) :
    List (PubKey × Option PrivKey) → Nat → Msg → Dist Cipher
  | [], _, _ => []
  | k :: _, 0, m => cs.enc k.1 m
  | _ :: l, j + 1, m => encO cs l j m

/-- Decryption for a key list; `none` for an out-of-range index or a
    slot without secret key. -/
def decO (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) :
    List (PubKey × Option PrivKey) → Nat → Cipher → Option Msg
  | [], _, _ => none
  | k :: _, 0, c => k.2.map fun sk => cs.dec sk c
  | _ :: l, j + 1, c => decO cs l j c

/-- The multi-key LR-CCA experiment in hybrid `(T, i)` (see `crun`):
    `(0, 0)` is all-left, `(K, 0)` is all-right.  Left-right queries
    must offer messages of equal `cs.len`. -/
def cexp [DecidableEq Cipher] (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) (K : Nat)
    {q : Nat} (A : List PubKey → Dist (CProg Msg Cipher Bool q)) (n T i : Nat) : Dist Bool :=
  Dist.bind (genKeys cs n K) fun keys =>
    Dist.bind (A (keys.map Prod.fst)) (crun cs.len (encO cs keys) (decO cs keys) T q i [])

/-- Multi-key LR-CCA advantage: all-left versus all-right. -/
def cadv [DecidableEq Cipher] (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) (K : Nat)
    {q : Nat} (A : List PubKey → Dist (CProg Msg Cipher Bool q)) (n : Nat) : Frac :=
  Frac.absDiff (Dist.prob (cexp cs K A n 0 0) (fun b => b))
    (Dist.prob (cexp cs K A n K 0) (fun b => b))

theorem genKeys_split (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) (n r : Nat) :
    ∀ t : Nat, genKeys cs n (r + 1 + t) =
      Dist.bind (genKeys cs n t) fun pre => Dist.bind (cs.gen n) fun k =>
        Dist.bind (genKeys cs n r) fun post => Dist.pure (pre ++ (k.1, some k.2) :: post)
  | 0 => by
      show _ = Dist.bind (Dist.pure []) _
      rw [Dist.bind_pure_left_dist]; rfl
  | t + 1 => by
      show Dist.bind (cs.gen n) (fun k => Dist.bind (genKeys cs n (r + 1 + t)) fun l =>
          Dist.pure ((k.1, some k.2) :: l)) =
        Dist.bind (Dist.bind (cs.gen n) fun k => Dist.bind (genKeys cs n t) fun l =>
          Dist.pure ((k.1, some k.2) :: l)) _
      rw [genKeys_split cs n r t]
      simp only [Dist.bind_assoc, Dist.bind_pure_left_dist]; rfl

/-- Congruence under `genKeys t`, knowing the sampled list has length `t`. -/
theorem prob_genKeys_congr (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) (n : Nat)
    {β : Type} (g : β → Bool) : ∀ (t : Nat) (F G : List (PubKey × Option PrivKey) → Dist β),
      (∀ l, l.length = t → Dist.prob (F l) g ≈ Dist.prob (G l) g) →
      Dist.prob (Dist.bind (genKeys cs n t) F) g ≈ Dist.prob (Dist.bind (genKeys cs n t) G) g
  | 0, F, G, h => by
      show Dist.prob (Dist.bind (Dist.pure []) F) g ≈ Dist.prob (Dist.bind (Dist.pure []) G) g
      rw [Dist.bind_pure_left_dist, Dist.bind_pure_left_dist]; exact h [] rfl
  | t + 1, F, G, h => by
      show Dist.prob (Dist.bind (Dist.bind (cs.gen n) fun k => Dist.bind (genKeys cs n t) fun l =>
          Dist.pure ((k.1, some k.2) :: l)) F) g ≈
        Dist.prob (Dist.bind (Dist.bind (cs.gen n) fun k => Dist.bind (genKeys cs n t) fun l =>
          Dist.pure ((k.1, some k.2) :: l)) G) g
      simp only [Dist.bind_assoc, Dist.bind_pure_left_dist]
      exact Dist.prob_bind_congr fun k _ => prob_genKeys_congr cs n g t _ _ fun l hl =>
        h _ (by rw [List.length_cons, hl])

section
variable (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) (pk : PubKey)
  (x y : Option PrivKey) (post : List (PubKey × Option PrivKey))

theorem encO_at : ∀ pre : List (PubKey × Option PrivKey),
    encO cs (pre ++ (pk, x) :: post) pre.length = cs.enc pk
  | [] => by funext m; rfl
  | _ :: pre => by funext m; exact congrFun (encO_at pre) m

theorem encO_sk : ∀ pre : List (PubKey × Option PrivKey),
    encO cs (pre ++ (pk, x) :: post) = encO cs (pre ++ (pk, y) :: post)
  | [] => by funext j m; cases j <;> rfl
  | _ :: pre => by
      funext j m; cases j
      · rfl
      · exact congrFun (congrFun (encO_sk pre) _) m

theorem decO_ne : ∀ (pre : List (PubKey × Option PrivKey)) (j : Nat) (c : Cipher),
    j ≠ pre.length → decO cs (pre ++ (pk, x) :: post) j c = decO cs (pre ++ (pk, y) :: post) j c
  | [], 0, _, h => absurd rfl h
  | [], _ + 1, _, _ => rfl
  | _ :: _, 0, _, _ => rfl
  | _ :: pre, j + 1, c, h => decO_ne pre j c fun e => h (by rw [List.length_cons, e])

theorem decO_at (sk : PrivKey) (c : Cipher) : ∀ pre : List (PubKey × Option PrivKey),
    decO cs (pre ++ (pk, some sk) :: post) pre.length c = some (cs.dec sk c)
  | [] => rfl
  | _ :: pre => decO_at sk c pre

theorem map_fst_sk (pre : List (PubKey × Option PrivKey)) :
    (pre ++ (pk, x) :: post).map Prod.fst = (pre ++ (pk, y) :: post).map Prod.fst := by
  rw [List.map_append, List.map_append]; rfl

end

/-! ## The reductions -/

/-- The CCA adversary for key slot `t` and hybrid index `i`: generate
    the other `K - 1` key pairs, embed the challenge key at slot `t`,
    and simulate the program with `conv1` / `conv2`. -/
def redTI [Inhabited Msg] [DecidableEq Cipher]
    (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) (K t i : Nat) {q : Nat}
    (A : List PubKey → Dist (CProg Msg Cipher Bool q)) (n : Nat) :
    CCAAdversary Msg Cipher PubKey q q :=
  fun pk => Dist.bind (genKeys cs n t) fun pre =>
    Dist.bind (genKeys cs n (K - 1 - t)) fun post =>
      Dist.bind (A ((pre ++ (pk, none) :: post).map Prod.fst))
        (conv1 cs.len (encO cs (pre ++ (pk, none) :: post)) (decO cs (pre ++ (pk, none) :: post))
          t q q q i [])

/-- The single CCA adversary: pick a key slot `t` and a hybrid index
    `i` uniformly, then run `redTI … t i`. -/
def cStar [Inhabited Msg] [DecidableEq Cipher]
    (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) (K : Nat) {q : Nat}
    (A : List PubKey → Dist (CProg Msg Cipher Bool q)) (hK : 0 < K) (hq : 0 < q) (n : Nat) :
    CCAAdversary Msg Cipher PubKey q q :=
  fun pk => Dist.bind (uniformIdx K hK) fun t => Dist.bind (uniformIdx q hq) fun i =>
    redTI cs K t i A n pk

/-- **Hybrid step.**  The CCA experiment of `redTI … t i` with bit `b`
    has the same outcome probability as hybrid `(t, i + b)`. -/
theorem prob_cca_redTI [Inhabited Msg] [DecidableEq Cipher]
    (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey)
    (hE : ∀ pk m, Dist.totalWeight (cs.enc pk m) ≈ Frac.one) (K t : Nat) (ht : t < K) {q : Nat}
    (A : List PubKey → Dist (CProg Msg Cipher Bool q)) (n i : Nat) (b : Bool) :
    Dist.prob (ccaExperiment cs (redTI cs K t i A n) n b) (fun b => b) ≈
      Dist.prob (cexp cs K A n t (i + if b then 1 else 0)) (fun b => b) := by
  obtain ⟨r, rfl⟩ : ∃ r, K = r + 1 + t := ⟨K - 1 - t, by omega⟩
  have hr : r + 1 + t - 1 - t = r := by omega
  unfold cexp ccaExperiment redTI
  rw [hr, genKeys_split]
  simp only [Dist.bind_assoc, Dist.bind_pure_left_dist]
  refine Frac.equiv_trans ?_ (Frac.equiv_symm (prob_bind_comm2216 _ _ _))
  refine Dist.prob_bind_congr fun k _ => prob_genKeys_congr cs n _ t _ _ fun pre hpre =>
    Dist.prob_bind_congr fun post _ => ?_
  rw [map_fst_sk k.1 (some k.2) none post pre, encO_sk cs k.1 (some k.2) none post pre]
  refine Dist.prob_bind_congr fun p _ => ?_
  have ho : encO cs (pre ++ (k.1, none) :: post) t = cs.enc k.1 := by
    rw [← hpre]; exact encO_at _ _ _ _ _
  have h := conv1_run cs.len (encO cs (pre ++ (k.1, none) :: post))
    (decO cs (pre ++ (k.1, some k.2) :: post)) (decO cs (pre ++ (k.1, none) :: post)) t
    (cs.dec k.2) (fun j c hj => decO_ne cs k.1 none (some k.2) post pre j c (hpre ▸ hj))
    (fun c => by rw [← hpre]; exact decO_at cs k.1 post k.2 c pre)
    (by rw [ho]; exact hE _) (fun b => b) q b (Dist.pure false) q q i _ [] p (Nat.le_refl _) (Nat.le_refl _) rfl
  rw [ho] at h; exact h

/-- The CCA experiment of a uniform mixture of adversaries is the
    average of their experiments. -/
theorem prob_cca_uniform [DecidableEq Cipher]
    (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) {q1 q2 : Nat}
    (B : Nat → CCAAdversary Msg Cipher PubKey q1 q2) (K : Nat) (hK : 0 < K) (n : Nat) (b : Bool) :
    Dist.prob (ccaExperiment cs (fun pk => Dist.bind (uniformIdx K hK) fun t => B t pk) n b)
        (fun b => b) ≈
      Frac.sum ((List.range K).map fun t => Frac.mul ⟨1, K, hK⟩
        (Dist.prob (ccaExperiment cs (B t) n b) (fun b => b))) := by
  unfold ccaExperiment
  simp only [Dist.bind_assoc]
  refine Frac.equiv_trans (prob_bind_comm2216 (cs.gen n) (uniformIdx K hK) _) ?_
  refine Frac.equiv_trans (Dist.prob_bind _ _ _) ?_
  unfold uniformIdx
  rw [List.map_map]
  exact Frac.equiv_refl _

/-! ## Main theorems -/

/-- **Multi-key LR-CCA hybrid, single reduction.**  The multi-key
    LR-CCA advantage of a program with at most `q` queries (left-right
    and decryption together) over `K` keys is at most `K * q` times the
    IND-CCA2 advantage of the explicit adversary `cStar cs K A hK hq n`. -/
theorem cadv_le_mul_cStar [Inhabited Msg] [DecidableEq Cipher]
    (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey)
    (hE : ∀ pk m, Dist.totalWeight (cs.enc pk m) ≈ Frac.one) (K : Nat) {q : Nat}
    (A : List PubKey → Dist (CProg Msg Cipher Bool q)) (hK : 0 < K) (hq : 0 < q) (n : Nat) :
    cadv cs K A n ≤
      Frac.mul ⟨K * q, 1, Nat.one_pos⟩ (ccaAdvantage cs (cStar cs K A hK hq n) n) := by
  let H : Nat → Nat → Frac := fun t i => Dist.prob (cexp cs K A n t i) (fun b => b)
  let P : Nat → Frac := fun T => H T 0
  let S : Bool → Nat → Frac := fun b t =>
    Frac.sum ((List.range q).map fun i => H t (i + if b then 1 else 0))
  have hKq : 0 < K * q := Nat.mul_pos hK hq
  have hQ : ∀ x, Frac.mul ⟨K * q, 1, Nat.one_pos⟩ (Frac.mul ⟨1, K * q, hKq⟩ x) ≈ x := fun x => by
    show K * q * (1 * x.num) * x.den = x.num * (1 * (K * q * x.den))
    simp only [Nat.one_mul]; ac_rfl
  have hr : ∀ b : Bool, Dist.prob (ccaExperiment cs (cStar cs K A hK hq n) n b) (fun b => b) ≈
      Frac.mul ⟨1, K * q, hKq⟩ (Frac.sum ((List.range K).map (S b))) := fun b => by
    refine Frac.equiv_trans (prob_cca_uniform cs
        (fun t pk => Dist.bind (uniformIdx q hq) fun i => redTI cs K t i A n pk) K hK n b)
      (Frac.equiv_trans (Frac.sum_congr fun t ht => ?_) (Frac.equiv_symm (Frac.mul_sum _ _ _)))
    have h1 : Dist.prob (ccaExperiment cs
          (fun pk => Dist.bind (uniformIdx q hq) fun i => redTI cs K t i A n pk) n b) (fun b => b) ≈
        Frac.mul ⟨1, q, hq⟩ (S b t) :=
      Frac.equiv_trans (prob_cca_uniform cs (fun i => redTI cs K t i A n) q hq n b)
        (Frac.equiv_trans (Frac.sum_congr fun i _ => Frac.mul_congr (Frac.equiv_refl _)
            (prob_cca_redTI cs hE K t (mem_range_lt ht) A n i b))
          (Frac.equiv_symm (Frac.mul_sum _ _ _)))
    refine Frac.equiv_trans (Frac.mul_congr (Frac.equiv_refl _) h1) ?_
    show 1 * (1 * (S b t).num) * (K * q * (S b t).den) = 1 * (S b t).num * (K * (q * (S b t).den))
    simp only [Nat.one_mul, Nat.mul_assoc]
  have htele : Frac.add (Frac.sum ((List.range K).map (S false))) (P K) ≈
      Frac.add (P 0) (Frac.sum ((List.range K).map (S true))) :=
    sum_tele_equiv P (S false) (S true) K fun t _ => by
      have hq' : H t q = P (t + 1) := by
        show Dist.prob (cexp cs K A n t q) _ = Dist.prob (cexp cs K A n (t + 1) 0) _
        unfold cexp
        congr 2; funext keys; congr 1; funext p
        exact crun_full _ _ _ t q q [] p (Nat.le_refl q)
      rw [← hq']
      exact Frac.equiv_of_eq (sum_telescope (H t) q)
  have h0 := hr false
  have h1 := hr true
  have ht := le_add_scaled_absDiff hQ h1 h0
  rw [Frac.absDiff_comm] at ht
  exact absDiff_le_of_tele' htele (le_add_scaled_absDiff hQ h0 h1) ht

/-- **Multi-key LR-CCA hybrid, asymptotic form.**  For polynomially
    many keys and queries, if the explicit reduction `cStar` has
    negligible IND-CCA2 advantage then the multi-key LR-CCA advantage
    is negligible. -/
theorem cadv_negligible [Inhabited Msg] [DecidableEq Cipher]
    (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey)
    (hE : ∀ pk m, Dist.totalWeight (cs.enc pk m) ≈ Frac.one)
    (K q : Nat → Nat) (hK : ∀ n, 0 < K n) (hq : ∀ n, 0 < q n)
    (A : (n : Nat) → List PubKey → Dist (CProg Msg Cipher Bool (q n))) (dK dq : Nat)
    (hKpoly : ∀ n, K n ≤ (n + 1) ^ dK) (hqpoly : ∀ n, q n ≤ (n + 1) ^ dq)
    (hneg : Negligible fun n => ccaAdvantage cs (cStar cs (K n) (A n) (hK n) (hq n) n) n) :
    Negligible fun n => cadv cs (K n) (A n) n :=
  negligible_mono (fun n => Frac.le_trans (cadv_le_mul_cStar cs hE (K n) (A n) (hK n) (hq n) n)
    (Frac.mul_nat_le (by rw [Nat.pow_add]; exact Nat.mul_le_mul (hKpoly n) (hqpoly n)) _))
    (negligible_mul_poly (dK + dq) hneg)

end CCA
