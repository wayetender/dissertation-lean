/-
  Clio base library: exact rationals `Frac`, weighted distributions
  `Dist`, negligible functions, the `Cryptosystem` interface, DC labels,
  keystores, and the LIO term language with its small-step semantics.
-/

/-! ### Part 1 — Fractions as probability weights -/

/-- A probability weight as an explicit fraction `num / den` of naturals,
    kept unreduced. Core Lean 4.10 as installed here has no `Rat`
    (there is no `Init/Data/Rat.olean` and `#check Rat` fails in a bare
    file), so weights are explicit fractions instead.

    FIX (2026-11-30; audit obstruction (2)): the original `Frac` was a
    bare pair `(num, den)` and admitted junk weights with `den = 0`,
    which broke `CompIndist` (not even reflexive) and made `CPA_secure`
    unsatisfiable for every scheme with non-empty key generation. The
    type now carries the invariant `0 < den` in the field `den_pos`,
    so a junk weight is *unrepresentable*, not merely avoided. Only the
    operations the sketch needs are defined: `add`, `mul`, a truncated
    `sub` (used only through `absDiff`, which calls it in the right
    order), and `<` by cross-multiplication.

    Two things to know about equality here. Structural equality `=` on
    `Frac` is *finer* than rational equality: `⟨1, 2⟩ ≠ ⟨2, 4⟩` as
    terms, though they denote the same rational — e.g. `mul` does not
    distribute over `add` as `=` (the denominators come out different),
    and `totalWeight uniformBit` is `⟨4, 4⟩`, not `⟨1, 1⟩`. Rational
    equality is the cross-multiplication relation `≈` (`Frac.Equiv`)
    below, and weight identities (total weight of a distribution,
    distributivity, probability of a bind) are stated up to `≈`. `<`
    and `absDiff` are defined on representatives and respect `≈`. -/
structure Frac where
  num : Nat
  den : Nat
  den_pos : 0 < den
  deriving DecidableEq, Repr

namespace Frac

/-- The weight `0`. -/
def zero : Frac := ⟨0, 1, by decide⟩

/-- The weight `1`. -/
def one : Frac := ⟨1, 1, by decide⟩

/-- `1 / (n+1)^c`, the inverse-polynomial bound used in `Negligible`.
    The `+1` keeps the denominator positive at `n = 0` (where `0^c`
    would be `0` for `c ≥ 1`); the notion is the standard one — "eventually
    smaller than every inverse polynomial" — with the parameter shifted
    by one, which defines the same class of negligible functions. -/
def invSuccPow (n c : Nat) : Frac :=
  ⟨1, (n + 1) ^ c, Nat.pos_pow_of_pos c (Nat.succ_pos n)⟩

/-- Addition of fractions (unnormalised). -/
def add (a b : Frac) : Frac :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Multiplication of fractions (unnormalised). -/
def mul (a b : Frac) : Frac :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Truncated subtraction: correct when `a ≥ b`, junk (`⟨0, _⟩`)
    otherwise. Only ever used through `absDiff`. -/
def sub (a b : Frac) : Frac :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- `|a − b|`, by subtracting in the right order. -/
def absDiff (a b : Frac) : Frac :=
  if a.num * b.den ≤ b.num * a.den then sub b a else sub a b

/-- `a < b` by cross-multiplication. -/
instance : LT Frac where
  lt a b := a.num * b.den < b.num * a.den

/-- Two fractions with equal numerators and denominators are equal
    (the positivity proofs are irrelevant). -/
theorem eq_of_num_den {a b : Frac} (h1 : a.num = b.num) (h2 : a.den = b.den) :
    a = b := by
  cases a; cases b; simp_all

theorem add_zero (a : Frac) : add a zero = a := by
  apply eq_of_num_den <;> simp [add, zero]

theorem zero_add (a : Frac) : add zero a = a := by
  apply eq_of_num_den <;> simp [add, zero]

theorem mul_one (a : Frac) : mul a one = a := by
  apply eq_of_num_den <;> simp [mul, one]

theorem one_mul (a : Frac) : mul one a = a := by
  apply eq_of_num_den <;> simp [mul, one]

theorem add_comm (a b : Frac) : add a b = add b a := by
  apply eq_of_num_den <;> simp [add, Nat.add_comm, Nat.mul_comm]

theorem add_assoc (a b c : Frac) : add (add a b) c = add a (add b c) := by
  apply eq_of_num_den
  · simp only [add]
    simp only [Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc]
    ac_rfl
  · simp [add, Nat.mul_assoc]

/-- Rational equality: equality up to cross-multiplication. This is the
    equality that matters for probabilities; structural `=` is finer. -/
instance : HasEquiv Frac where
  Equiv a b := a.num * b.den = b.num * a.den

theorem equiv_refl (a : Frac) : a ≈ a := rfl

theorem equiv_symm {a b : Frac} (h : a ≈ b) : b ≈ a := h.symm

theorem equiv_of_eq {a b : Frac} (h : a = b) : a ≈ b := by
  subst h
  exact equiv_refl _

theorem equiv_trans {a b c : Frac} (hab : a ≈ b) (hbc : b ≈ c) : a ≈ c := by
  have h1 : a.num * b.den * c.den = b.num * a.den * c.den := by rw [hab]
  have h2 : b.num * c.den * a.den = c.num * b.den * a.den := by rw [hbc]
  have h3 : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den = a.num * b.den * c.den := by ac_rfl
    _ = b.num * a.den * c.den := h1
    _ = b.num * c.den * a.den := by ac_rfl
    _ = c.num * b.den * a.den := h2
    _ = c.num * a.den * b.den := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right b.den_pos h3

theorem add_congr {a a' b b' : Frac} (ha : a ≈ a') (hb : b ≈ b') :
    add a b ≈ add a' b' := by
  show (a.num * b.den + b.num * a.den) * (a'.den * b'.den) =
    (a'.num * b'.den + b'.num * a'.den) * (a.den * b.den)
  have e1 : a.num * b.den * (a'.den * b'.den) = a'.num * b'.den * (a.den * b.den) := by
    calc a.num * b.den * (a'.den * b'.den)
        = (a.num * a'.den) * (b.den * b'.den) := by ac_rfl
      _ = (a'.num * a.den) * (b.den * b'.den) := by rw [ha]
      _ = a'.num * b'.den * (a.den * b.den) := by ac_rfl
  have e2 : b.num * a.den * (a'.den * b'.den) = b'.num * a'.den * (a.den * b.den) := by
    calc b.num * a.den * (a'.den * b'.den)
        = (b.num * b'.den) * (a.den * a'.den) := by ac_rfl
      _ = (b'.num * b.den) * (a.den * a'.den) := by rw [hb]
      _ = b'.num * a'.den * (a.den * b.den) := by ac_rfl
  rw [Nat.add_mul, Nat.add_mul, e1, e2]

theorem mul_congr {a a' b b' : Frac} (ha : a ≈ a') (hb : b ≈ b') :
    mul a b ≈ mul a' b' := by
  show (a.num * b.num) * (a'.den * b'.den) = (a'.num * b'.num) * (a.den * b.den)
  calc (a.num * b.num) * (a'.den * b'.den)
      = (a.num * a'.den) * (b.num * b'.den) := by ac_rfl
    _ = (a'.num * a.den) * (b'.num * b.den) := by rw [ha, hb]
    _ = (a'.num * b'.num) * (a.den * b.den) := by ac_rfl

/-- Multiplication distributes over addition, up to `≈` (as `=` it is
    false for unreduced fractions: the denominators come out different). -/
theorem mul_add_equiv (w a b : Frac) :
    mul w (add a b) ≈ add (mul w a) (mul w b) := by
  show w.num * (a.num * b.den + b.num * a.den) * ((w.den * a.den) * (w.den * b.den)) =
    ((w.num * a.num) * (w.den * b.den) + (w.num * b.num) * (w.den * a.den)) *
      (w.den * (a.den * b.den))
  simp only [Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc]
  ac_rfl

theorem mul_zero_equiv (w : Frac) : mul w zero ≈ zero := by
  show (w.num * 0) * 1 = 0 * (w.den * 1)
  simp

/-- Absolute difference is symmetric. -/
theorem absDiff_comm (a b : Frac) : absDiff a b = absDiff b a := by
  unfold absDiff
  rcases Nat.lt_trichotomy (a.num * b.den) (b.num * a.den) with h | h | h
  · rw [if_pos (Nat.le_of_lt h), if_neg (Nat.not_le_of_gt h)]
  · rw [if_pos (Nat.le_of_eq h), if_pos (Nat.le_of_eq h.symm)]
    apply eq_of_num_den
    · simp [sub, h]
    · simp [sub, Nat.mul_comm]
  · rw [if_neg (Nat.not_le_of_gt h), if_pos (Nat.le_of_lt h)]

/-- The sum of a list of weights. -/
def sum (l : List Frac) : Frac := l.foldr add zero

theorem sum_nil : sum [] = zero := rfl

theorem sum_cons (x : Frac) (l : List Frac) : sum (x :: l) = add x (sum l) := rfl

theorem sum_append (l1 l2 : List Frac) :
    sum (l1 ++ l2) = add (sum l1) (sum l2) := by
  induction l1 with
  | nil => simp [sum_nil, zero_add]
  | cons x xs ih => simp [sum_cons, ih, add_assoc]

theorem sum_map_mul (w : Frac) (l : List Frac) :
    sum (l.map (mul w)) ≈ mul w (sum l) := by
  induction l with
  | nil => exact equiv_symm (mul_zero_equiv w)
  | cons x xs ih =>
    show add (mul w x) (sum (xs.map (mul w))) ≈ mul w (add x (sum xs))
    exact equiv_trans (add_congr (equiv_refl (mul w x)) ih)
      (equiv_symm (mul_add_equiv w x (sum xs)))

/-! ### `≤` on fractions and the triangle inequality -/

/-- `a ≤ b` by cross-multiplication, the `≤` companion of the `<`
    instance above. -/
instance : LE Frac where
  le a b := a.num * b.den ≤ b.num * a.den

theorem le_refl (a : Frac) : a ≤ a := Nat.le_refl _

/-- Cancelling a positive factor on the right of a `≤` between
    products. (Core Lean 4.10 has `Nat.lt_of_mul_lt_mul_right` but no
    `≤` analogue, so this is proved here by contradiction.) -/
theorem le_of_mul_le_mul_right' {a b c : Nat} (h : a * c ≤ b * c)
    (hc : 0 < c) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hcon' : b < a := by omega
    have hlt : b * c < a * c := Nat.mul_lt_mul_of_pos_right hcon' hc
    exact absurd h (fun hle => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hle hlt))

theorem le_trans {a b c : Frac} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  have hab' : a.num * b.den ≤ b.num * a.den := hab
  have hbc' : b.num * c.den ≤ c.num * b.den := hbc
  have e1 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    calc a.num * c.den * b.den = (a.num * b.den) * c.den := by ac_rfl
      _ ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right _ hab'
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right _ hbc'
      _ = c.num * a.den * b.den := by ac_rfl
  exact le_of_mul_le_mul_right' e1 b.den_pos

theorem lt_of_le_of_lt {a b c : Frac} (hab : a ≤ b) (hbc : b < c) :
    a < c := by
  have hab' : a.num * b.den ≤ b.num * a.den := hab
  have hbc' : b.num * c.den < c.num * b.den := hbc
  have e1 : a.num * c.den * b.den < c.num * a.den * b.den := by
    calc a.num * c.den * b.den = (a.num * b.den) * c.den := by ac_rfl
      _ ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right _ hab'
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ < (c.num * b.den) * a.den :=
          Nat.mul_lt_mul_of_pos_right hbc' a.den_pos
      _ = c.num * a.den * b.den := by ac_rfl
  show a.num * c.den < c.num * a.den
  exact Nat.lt_of_mul_lt_mul_right e1

/-- Truncated subtraction distributes over multiplication on the
    right. (Core Lean 4.10 has no `Nat.sub_mul`.) -/
theorem sub_mul' (a b c : Nat) : (a - b) * c = a * c - b * c := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_mul,
      Nat.sub_eq_zero_of_le (Nat.mul_le_mul_right c h)]
  · obtain ⟨d, rfl⟩ : ∃ d, a = b + d := ⟨a - b, (Nat.add_sub_of_le h).symm⟩
    rw [Nat.add_sub_cancel_left, Nat.add_mul, Nat.add_sub_cancel_left]

/-- The triangle inequality for truncated absolute difference of
    naturals, with the grouping the fraction proof needs. -/
theorem natAbsDiff_le (p q r : Nat) :
    (p - r) + (r - p) ≤
      ((p - q) + (q - p)) + ((q - r) + (r - q)) := by omega

/-- The numerator of `absDiff a b` is the absolute difference of the
    cross-products, as a sum of two truncated subtractions (exactly
    one of which is non-zero). -/
theorem absDiff_num (a b : Frac) :
    (absDiff a b).num =
      (a.num * b.den - b.num * a.den) + (b.num * a.den - a.num * b.den) := by
  unfold absDiff
  by_cases h : a.num * b.den ≤ b.num * a.den
  · rw [if_pos h]
    show b.num * a.den - a.num * b.den =
      (a.num * b.den - b.num * a.den) + (b.num * a.den - a.num * b.den)
    rw [Nat.sub_eq_zero_of_le h, Nat.zero_add]
  · rw [if_neg h]
    show a.num * b.den - b.num * a.den =
      (a.num * b.den - b.num * a.den) + (b.num * a.den - a.num * b.den)
    rw [Nat.sub_eq_zero_of_le (show b.num * a.den ≤ a.num * b.den by omega),
      Nat.add_zero]

/-- The denominator of `absDiff a b` is the product of the
    denominators. -/
theorem absDiff_den (a b : Frac) : (absDiff a b).den = a.den * b.den := by
  unfold absDiff
  by_cases h : a.num * b.den ≤ b.num * a.den
  · rw [if_pos h]
    exact Nat.mul_comm _ _
  · rw [if_neg h]
    rfl

/-- The triangle inequality, cleared of denominators: with
    `p = a.num·b.den·c.den`, `q = b.num·a.den·c.den`,
    `r = c.num·a.den·b.den`, the three scaled absolute differences
    are `|p − r|`, `|p − q|`, `|q − r|`, since `B·Cd·Ad = q` and
    `C·Bd·Ad = r` (the cross-term identity
    `A·Cd·Bd − C·Ad·Bd = (A·Bd·Cd − B·Ad·Cd) + (B·Cd·Ad − C·Bd·Ad)`). -/
theorem absDiff_triangle_key (a b c : Frac) :
    (absDiff a c).num * b.den ≤
      (absDiff a b).num * c.den + (absDiff b c).num * a.den := by
  have e1 : ((a.num * c.den - c.num * a.den) +
        (c.num * a.den - a.num * c.den)) * b.den
      = (a.num * b.den * c.den - c.num * a.den * b.den) +
        (c.num * a.den * b.den - a.num * b.den * c.den) := by
    rw [Nat.add_mul, sub_mul', sub_mul',
      show a.num * c.den * b.den = a.num * b.den * c.den from by ac_rfl]
  have e2 : ((a.num * b.den - b.num * a.den) +
        (b.num * a.den - a.num * b.den)) * c.den
      = (a.num * b.den * c.den - b.num * a.den * c.den) +
        (b.num * a.den * c.den - a.num * b.den * c.den) := by
    rw [Nat.add_mul, sub_mul', sub_mul']
  have e3 : ((b.num * c.den - c.num * b.den) +
        (c.num * b.den - b.num * c.den)) * a.den
      = (b.num * a.den * c.den - c.num * a.den * b.den) +
        (c.num * a.den * b.den - b.num * a.den * c.den) := by
    rw [Nat.add_mul, sub_mul', sub_mul',
      show b.num * c.den * a.den = b.num * a.den * c.den from by ac_rfl,
      show c.num * b.den * a.den = c.num * a.den * b.den from by ac_rfl]
  rw [absDiff_num, absDiff_num, absDiff_num, e1, e2, e3]
  exact natAbsDiff_le _ _ _

/-- The triangle inequality for `absDiff`: `|a − c| ≤ |a − b| + |b − c|`,
    as `≤` on fractions. The `absDiff` definition (truncated
    subtraction in the right order) is exactly what this needs — no
    definition change was required. -/
theorem absDiff_triangle (a b c : Frac) :
    absDiff a c ≤ add (absDiff a b) (absDiff b c) := by
  show (absDiff a c).num * (add (absDiff a b) (absDiff b c)).den ≤
    (add (absDiff a b) (absDiff b c)).num * (absDiff a c).den
  have hden : (add (absDiff a b) (absDiff b c)).den
      = (a.den * b.den) * (b.den * c.den) := by
    show (absDiff a b).den * (absDiff b c).den = _
    rw [absDiff_den, absDiff_den]
  have hnum : (add (absDiff a b) (absDiff b c)).num
      = (absDiff a b).num * (b.den * c.den) +
        (absDiff b c).num * (a.den * b.den) := by
    show (absDiff a b).num * (absDiff b c).den +
      (absDiff b c).num * (absDiff a b).den = _
    rw [absDiff_den, absDiff_den]
  rw [hden, hnum, absDiff_den]
  calc (absDiff a c).num * ((a.den * b.den) * (b.den * c.den))
      = ((absDiff a c).num * b.den) * (a.den * c.den * b.den) := by ac_rfl
    _ ≤ ((absDiff a b).num * c.den + (absDiff b c).num * a.den) *
          (a.den * c.den * b.den) :=
        Nat.mul_le_mul_right _ (absDiff_triangle_key a b c)
    _ = ((absDiff a b).num * (b.den * c.den) +
          (absDiff b c).num * (a.den * b.den)) * (a.den * c.den) := by
        have e1 : (absDiff a b).num * c.den * (a.den * c.den * b.den)
            = (absDiff a b).num * (b.den * c.den) * (a.den * c.den) := by
          ac_rfl
        have e2 : (absDiff b c).num * a.den * (a.den * c.den * b.den)
            = (absDiff b c).num * (a.den * b.den) * (a.den * c.den) := by
          ac_rfl
        calc ((absDiff a b).num * c.den + (absDiff b c).num * a.den) *
              (a.den * c.den * b.den)
            = (absDiff a b).num * c.den * (a.den * c.den * b.den) +
              (absDiff b c).num * a.den * (a.den * c.den * b.den) :=
              Nat.add_mul _ _ _
          _ = (absDiff a b).num * (b.den * c.den) * (a.den * c.den) +
              (absDiff b c).num * (a.den * b.den) * (a.den * c.den) := by
              rw [e1, e2]
          _ = ((absDiff a b).num * (b.den * c.den) +
              (absDiff b c).num * (a.den * b.den)) * (a.den * c.den) :=
              (Nat.add_mul _ _ _).symm

end Frac

/-! ### Part 2 — Finite distributions (the `PMF` pattern, without Mathlib) -/

/-- A finite distribution over `α`: an explicit list of
    `(outcome, weight)` pairs, in the style of Mathlib's `PMF` as used
    by cryptolib — but with no Mathlib, so the "distribution" is just
    this list, and `pure` / `bind` below are its monad operations.
    Weights are intended to sum to 1 (as they do for every distribution
    the games below construct: `pure`, `uniformBit`, and `bind` of
    weight-1 distributions); that invariant is now *proved* below
    (`Dist.totalWeight_bind_eq_one`, up to `≈` — see Part 1 for why
    weight identities are stated up to cross-multiplication). -/
abbrev Dist (α : Type) : Type := List (α × Frac)

namespace Dist

/-- The point mass at `a`. -/
def pure (a : α) : Dist α := [(a, Frac.one)]

/-- Sequential composition: run `d`, then `f` on the outcome, multiplying
    weights. This is the `bind` of cryptolib's PMF do-notation. -/
def bind (d : Dist α) (f : α → Dist β) : Dist β :=
  List.bind d fun (a, w) => List.map (fun (b, w') => (b, Frac.mul w w')) (f a)

/-- The probability (total weight) of the event `p` under `d`: the sum of
    the weights of the outcomes satisfying `p`. -/
def prob (d : Dist α) (p : α → Bool) : Frac :=
  (List.filter (fun (a, _) => p a) d).foldr (fun (_, w) acc => Frac.add w acc) Frac.zero

/-- The total weight of a distribution: the probability of the
    trivially-true event. A genuine distribution has total weight `1`
    (up to `≈`); see `totalWeight_bind_eq_one`. -/
def totalWeight (d : Dist α) : Frac :=
  d.foldr (fun (_, w) acc => Frac.add w acc) Frac.zero

theorem totalWeight_eq_sum (d : Dist α) :
    totalWeight d = Frac.sum (d.map Prod.snd) := by
  induction d with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨_, w⟩ := p
    show Frac.add w (totalWeight rest) = Frac.add w (Frac.sum (rest.map Prod.snd))
    rw [ih]

theorem totalWeight_append (l1 l2 : Dist α) :
    totalWeight (l1 ++ l2) = Frac.add (totalWeight l1) (totalWeight l2) := by
  induction l1 with
  | nil => exact (Frac.zero_add _).symm
  | cons p rest ih =>
    obtain ⟨_, w⟩ := p
    show Frac.add w (totalWeight (rest ++ l2)) =
      Frac.add (Frac.add w (totalWeight rest)) (totalWeight l2)
    rw [ih, Frac.add_assoc]

theorem totalWeight_map_mul (w : Frac) (l : Dist α) :
    totalWeight (l.map fun (b, w') => (b, Frac.mul w w')) ≈
      Frac.mul w (totalWeight l) := by
  induction l with
  | nil => exact Frac.equiv_symm (Frac.mul_zero_equiv w)
  | cons p rest ih =>
    obtain ⟨_, w'⟩ := p
    show Frac.add (Frac.mul w w') (totalWeight (rest.map fun (b, w') => (b, Frac.mul w w'))) ≈
      Frac.mul w (Frac.add w' (totalWeight rest))
    exact Frac.equiv_trans (Frac.add_congr (Frac.equiv_refl (Frac.mul w w')) ih)
      (Frac.equiv_symm (Frac.mul_add_equiv w w' (totalWeight rest)))

/-- Binding preserves total weight, up to `≈`: if every distribution
    `f` can return has total weight `1` (up to `≈`), then binding
    preserves the total weight of `d`. -/
theorem totalWeight_bind {d : Dist α} {f : α → Dist β}
    (hf : ∀ a ∈ d.map Prod.fst, totalWeight (f a) ≈ Frac.one) :
    totalWeight (bind d f) ≈ totalWeight d := by
  induction d with
  | nil => exact Frac.equiv_refl _
  | cons p rest ih =>
    obtain ⟨a, w⟩ := p
    have hf' : ∀ a' ∈ rest.map Prod.fst, totalWeight (f a') ≈ Frac.one := by
      intro a' ha'
      exact hf a' (List.mem_cons_of_mem a ha')
    have h1 : totalWeight ((f a).map (fun (b, w') => (b, Frac.mul w w'))) ≈
        Frac.mul w (totalWeight (f a)) := totalWeight_map_mul w (f a)
    have h2 : totalWeight (bind rest f) ≈ totalWeight rest := ih hf'
    have h3 : Frac.mul w (totalWeight (f a)) ≈ w := by
      have hfa : totalWeight (f a) ≈ Frac.one :=
        hf a (List.mem_cons_self a (rest.map Prod.fst))
      exact Frac.equiv_trans (Frac.mul_congr (Frac.equiv_refl w) hfa)
        (Frac.equiv_of_eq (Frac.mul_one w))
    show totalWeight ((f a).map (fun (b, w') => (b, Frac.mul w w')) ++ bind rest f) ≈
      totalWeight ((a, w) :: rest)
    rw [totalWeight_append]
    exact Frac.equiv_trans (Frac.add_congr h1 h2)
      (Frac.equiv_trans (Frac.add_congr h3 (Frac.equiv_refl (totalWeight rest)))
        (Frac.equiv_of_eq rfl))

/-- `bind` preserves total weight `1` (up to `≈`). -/
theorem totalWeight_bind_eq_one {d : Dist α} {f : α → Dist β}
    (hd : totalWeight d ≈ Frac.one)
    (hf : ∀ a ∈ d.map Prod.fst, totalWeight (f a) ≈ Frac.one) :
    totalWeight (bind d f) ≈ Frac.one :=
  Frac.equiv_trans (totalWeight_bind hf) hd

/-- Filtering a `map` that only rescales weights: the filter only sees
    outcomes, so it commutes with rescaling. -/
theorem List.filter_map_mul {w : Frac} {l : Dist β} {p : β → Bool} :
    List.filter (fun (b, _) => p b) (l.map fun (b, w') => (b, Frac.mul w w')) =
      (List.filter (fun (b, _) => p b) l).map fun (b, w') => (b, Frac.mul w w') := by
  have hq : ((fun (b, _) => p b) : β × Frac → Bool) ∘
      ((fun (b, w') => (b, Frac.mul w w')) : β × Frac → β × Frac) =
      ((fun (b, _) => p b) : β × Frac → Bool) := by
    funext x
    obtain ⟨b, _⟩ := x
    simp
  rw [List.filter_map, hq]

/-- Probability of a bind: the probability of `p` after binding is the
    weighted sum, over the first distribution, of the probabilities of
    `p` after the second. -/
theorem prob_bind (d : Dist α) (f : α → Dist β) (p : β → Bool) :
    prob (bind d f) p ≈
      Frac.sum (d.map fun (a, w) => Frac.mul w (prob (f a) p)) := by
  have hfilter : ∀ (l : Dist β), prob l p =
      totalWeight (List.filter (fun (b, _) => p b) l) :=
    fun _ => rfl
  have hbind : ∀ (l : Dist α),
      List.filter (fun (b, _) => p b) (bind l f) =
        bind l (fun a => List.filter (fun (b, _) => p b) (f a)) := by
    intro l
    induction l with
    | nil => rfl
    | cons q rest ih =>
      obtain ⟨a, w⟩ := q
      show List.filter (fun (b, _) => p b)
          ((f a).map (fun (b, w') => (b, Frac.mul w w')) ++ bind rest f) =
        (List.filter (fun (b, _) => p b) (f a)).map
          (fun (b, w') => (b, Frac.mul w w')) ++
          bind rest (fun a => List.filter (fun (b, _) => p b) (f a))
      rw [List.filter_append, ih, List.filter_map_mul]
  rw [hfilter, hbind]
  have hsum : ∀ (l : Dist α),
      totalWeight (bind l (fun a => List.filter (fun (b, _) => p b) (f a))) ≈
        Frac.sum (l.map fun (a, w) => Frac.mul w (prob (f a) p)) := by
    intro l
    induction l with
    | nil => exact Frac.equiv_refl _
    | cons q rest ih =>
      obtain ⟨a, w⟩ := q
      show totalWeight ((List.filter (fun (b, _) => p b) (f a)).map
          (fun (b, w') => (b, Frac.mul w w')) ++
          bind rest (fun a => List.filter (fun (b, _) => p b) (f a))) ≈
        Frac.sum (((a, w) :: rest).map fun (a, w) => Frac.mul w (prob (f a) p))
      rw [totalWeight_append]
      exact Frac.add_congr (totalWeight_map_mul w _) ih
  exact hsum d

end Dist

/-- The monad instance that makes `do`-notation work for `Dist`, so the
    games below read like cryptolib's PMF do-blocks. Only `pure`/`bind`
    are given; the other operations take their defaults. (No monad *laws*
    are proved — the instance is for notation only; the weight lemmas
    that matter are the proved `Dist.totalWeight_*` / `Dist.prob_bind`
    theorems above.) -/
instance : Monad Dist where
  pure := Dist.pure
  bind := Dist.bind

/-! ### Part 3 — Negligibility and computational indistinguishability -/

/-- A function `f : ℕ → Frac` is *negligible* if it is eventually smaller
    than every inverse polynomial: for every `c` there is an `N` such that
    `f n < 1 / (n+1)^c` for all `n ≥ N`. This is the textbook definition
    (cryptolib's `negligible.lean` proves the basic closure lemmas for
    its own version of it); `Frac.invSuccPow n c` is the fraction
    `1 / (n+1)^c`, with the `+1` keeping the denominator positive at
    `n = 0` (see `Frac.invSuccPow`). -/
def Negligible (f : Nat → Frac) : Prop :=
  ∀ c : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → f n < Frac.invSuccPow n c

/-- Negligibility is closed under pointwise `≤`: if `f n ≤ g n` for
    all `n` and `g` is negligible, so is `f`. -/
theorem negligible_mono {f g : Nat → Frac} (h : ∀ n, f n ≤ g n)
    (hg : Negligible g) : Negligible f := by
  intro c
  obtain ⟨N, hN⟩ := hg c
  exact ⟨N, fun n hn => Frac.lt_of_le_of_lt (h n) (hN n hn)⟩

/-! ### Part 4 — The cryptosystem and the Clio model (the game's parameters) -/

variable {Msg Cipher Signature PubKey PrivKey : Type}

variable [DecidableEq Msg]

/-- A cryptosystem `Π = (Gen, Enc, Dec, Sign, Verify)` (paper §5: the
    tuple is `(Gen, Enc, Dec, Sign, Verify)`; `Gen` generates one key
    pair here, while the keystore generator `Gen(p̃, 1^n)` of the CTA
    game lives in `ClioModel` below and calls this `gen` once per
    principal). `len` is the message-length function the CPA game's
    equal-length condition needs; the paper writes it `|m|`. -/
structure Cryptosystem (Msg Cipher Signature PubKey PrivKey : Type) where
  gen : Nat → Dist (PubKey × PrivKey)
  enc : PubKey → Msg → Dist Cipher
  dec : PrivKey → Cipher → Msg
  sign : PrivKey → Msg → Dist Signature
  verify : PubKey → Msg → Signature → Bool
  len : Msg → Nat

variable {cs : Cryptosystem Msg Cipher Signature PubKey PrivKey}

/-! ### Part 5 — DC labels, keystores, the LIO term language, layered
    encryption, low equivalence, and auxiliary lemmas -/

/-- The zero weight is negligible (helper). -/
theorem negligible_zero : Negligible fun _ : Nat => Frac.zero := by
  intro c
  exact ⟨0, fun n _ => by show (0 : Nat) * (n + 1) ^ c < 1 * 1; simp⟩

/-- A principal is identified by name. -/
abbrev Principal := String

/-- A clause is a disjunction of principals. -/
abbrev Clause := List Principal

/-- A CNF formula is a conjunction of clauses. -/
abbrev CNF := List Clause

/-- A clause is true under an assignment iff some principal in it is. -/
def evalClause (v : Principal → Bool) (cl : Clause) : Bool := cl.any v

/-- A CNF formula is true iff every clause in it is. -/
def evalCNF (v : Principal → Bool) (F : CNF) : Bool := F.all (evalClause v)

/-- Semantic implication: every assignment making `F` true makes `G` true. -/
def imp (F G : CNF) : Prop := ∀ v, evalCNF v F = true → evalCNF v G = true

/-- Conjunction of CNF formulas is list append. -/
def cand (F G : CNF) : CNF := F ++ G

/-- Disjunction of CNF formulas is the pairwise union of clauses. -/
def cor (F G : CNF) : CNF := F.bind fun cl => G.map fun dl => cl ++ dl

theorem evalClause_append (v : Principal → Bool) (cl dl : Clause) :
    evalClause v (cl ++ dl) = (evalClause v cl || evalClause v dl) := by
  unfold evalClause
  induction cl with
  | nil => simp
  | cons a cl ih => simp [List.any_cons, ih, Bool.or_assoc]

theorem evalCNF_cand (v : Principal → Bool) (F G : CNF) :
    evalCNF v (cand F G) = (evalCNF v F && evalCNF v G) := by
  unfold evalCNF cand
  induction F with
  | nil => simp
  | cons cl F ih => simp [List.all_cons, ih, Bool.and_assoc]

theorem evalCNF_eq_true (v : Principal → Bool) (F : CNF) :
    evalCNF v F = true ↔ ∀ cl ∈ F, evalClause v cl = true :=
  List.all_eq_true

/-- If the left side of a disjunction is true, so is the disjunction. -/
theorem evalCNF_cor_of_left (v : Principal → Bool) {F G : CNF}
    (hF : evalCNF v F = true) : evalCNF v (cor F G) = true := by
  rw [evalCNF_eq_true] at hF ⊢
  intro cl hcl
  unfold cor at hcl
  rw [List.mem_bind] at hcl
  obtain ⟨a, ha, hmem⟩ := hcl
  rw [List.mem_map] at hmem
  obtain ⟨b, -, hEq⟩ := hmem
  rw [← hEq, evalClause_append, hF a ha]
  simp

theorem imp_trans {F G H : CNF} (hFG : imp F G) (hGH : imp G H) :
    imp F H := fun v hF => hGH v (hFG v hF)

theorem imp_or_left (F G : CNF) : imp F (cor F G) :=
  fun v hF => evalCNF_cor_of_left v hF

theorem imp_and_left (F G : CNF) : imp (cand F G) F := by
  intro v h
  rw [evalCNF_cand, Bool.and_eq_true] at h
  exact h.1

theorem imp_and_right (F G : CNF) : imp (cand F G) G := by
  intro v h
  rw [evalCNF_cand, Bool.and_eq_true] at h
  exact h.2

/-- A DC label: confidentiality, integrity and availability formulas
    (App. A.1). -/
structure Label where
  C : CNF
  I : CNF
  A : CNF
  deriving DecidableEq, Repr

/-- Confidentiality flows: `C ⊑C C'` iff `C' ⇒ C`. -/
def confLe (C C' : CNF) : Prop := imp C' C

/-- Integrity flows: `I ⊑I I'` iff `I ⇒ I'`. -/
def intLe (I I' : CNF) : Prop := imp I I'

/-- Availability flows: `A ⊑A A'` iff `A ⇒ A'`. -/
def availLe (A A' : CNF) : Prop := imp A A'

/-- Label flows: `l ⊑ l'` iff `C(l') ⇒ C(l)`, `I(l) ⇒ I(l')` and
    `A(l) ⇒ A(l')` (App. A.1). -/
def labelLe (l l' : Label) : Prop :=
  confLe l.C l'.C ∧ intLe l.I l'.I ∧ availLe l.A l'.A

/-- Label join: confidentiality conjoins, integrity and availability
    disjoin (App. A.1). -/
def labelJoin (l l' : Label) : Label :=
  ⟨cand l.C l'.C, cor l.I l'.I, cor l.A l'.A⟩

/-- Label meet: confidentiality disjoins, integrity and availability
    conjoin (App. A.1). -/
def labelMeet (l l' : Label) : Label :=
  ⟨cor l.C l'.C, cand l.I l'.I, cand l.A l'.A⟩

theorem labelLe_trans {l l' l'' : Label}
    (h1 : labelLe l l') (h2 : labelLe l' l'') : labelLe l l'' :=
  ⟨imp_trans h2.1 h1.1, imp_trans h1.2.1 h2.2.1, imp_trans h1.2.2 h2.2.2⟩

/-- A keystore maps a principal to its public key and its private key,
    if known (⊥) (paper §4.1). Unlike `Clio.lean`'s keystore, the public
    key is carried too: encryption and the game's `pub(P)` need it. -/
abbrev Keystore (PubKey PrivKey : Type) :=
  List (Principal × (PubKey × Option PrivKey))

/-- All principals in the keystore's domain. -/
def domPrins {PubKey PrivKey : Type} (P : Keystore PubKey PrivKey) :
    List Principal := P.map Prod.fst

/-- Principals whose private key the keystore holds. -/
def privPrins {PubKey PrivKey : Type} (P : Keystore PubKey PrivKey) :
    List Principal :=
  (P.filter (fun e => e.2.2.isSome)).map Prod.fst

/-- min(P): the disjunction of all principals in the domain (App. A.8). -/
def minFormula {PubKey PrivKey : Type} (P : Keystore PubKey PrivKey) :
    CNF := [domPrins P]

/-- max(P): the conjunction of the principals with private keys
    (App. A.8). -/
def maxFormula {PubKey PrivKey : Type} (P : Keystore PubKey PrivKey) :
    CNF := (privPrins P).map fun p => [p]

/-- Start(P) = ⟨min(P), max(P), max(P)⟩ (App. A.8). -/
def startLabel {PubKey PrivKey : Type} (P : Keystore PubKey PrivKey) :
    Label :=
  ⟨minFormula P, maxFormula P, maxFormula P⟩

/-- Clr(P) = ⟨max(P), min(P), min(P)⟩ (App. A.8). -/
def clearanceLabel {PubKey PrivKey : Type}
    (P : Keystore PubKey PrivKey) : Label :=
  ⟨maxFormula P, minFormula P, minFormula P⟩

/-- authorityOf(P) = ⟨max(P), max(P), max(P)⟩ (App. A.8). -/
def authorityLabel {PubKey PrivKey : Type}
    (P : Keystore PubKey PrivKey) : Label :=
  ⟨maxFormula P, maxFormula P, maxFormula P⟩

/-- Ground values: everything except functions and Clio computations
    (§3). Labeled ground values are `labeled v l`; labeled values must
    contain only ground values. -/
inductive Val where
  | unit : Val
  | bool : Bool → Val
  | str : String → Val
  | pair : Val → Val → Val
  | labeled : Val → Label → Val
  deriving DecidableEq, Repr

/-- A coarse type tag for a ground value, used by low equivalence
    (App. A.5 requires `typeOf v₁ = typeOf v₂` when values may differ). -/
def valType : Val → String
  | .unit => "unit"
  | .bool _ => "bool"
  | .str _ => "str"
  | .pair _ _ => "pair"
  | .labeled _ _ => "labeled"

/-- LIO / Clio terms, de Bruijn indices. The `⊑` label-comparison
    operator of App. A.4 is omitted (see the Part 12 header); the
    join/meet operators are `joinOp` / `meetOp`. -/
inductive Term where
  | var : Nat → Term
  | lam : Term → Term
  | app : Term → Term → Term
  | fix : Term → Term
  | if_ : Term → Term → Term → Term
  | ret : Term → Term
  | done : Term → Term
  | bind : Term → Term → Term
  | label : Term → Term → Term
  | labelOf : Term → Term
  | unlabel : Term → Term
  | getLabel : Term
  | getClearance : Term
  | lowerClearance : Term → Term
  | toLabeled : Term → Term → Term
  | comp : Label → Label → Label → Term → Term
  | store : Term → Term → Term
  | fetch : Term → Term → Term
  | labLit : Label → Term
  | joinOp : Term → Term → Term
  | meetOp : Term → Term → Term
  | val : Val → Term
  deriving DecidableEq, Repr

/-- Shift free variables `≥ c` up by one (capture-avoiding substitution
    machinery). -/
def Term.shift : Nat → Term → Term
  | c, .var n => if n < c then .var n else .var (n + 1)
  | c, .lam t => .lam (Term.shift (c + 1) t)
  | c, .app t1 t2 => .app (Term.shift c t1) (Term.shift c t2)
  | c, .fix t => .fix (Term.shift c t)
  | c, .if_ t1 t2 t3 => .if_ (Term.shift c t1) (Term.shift c t2) (Term.shift c t3)
  | c, .ret t => .ret (Term.shift c t)
  | c, .done t => .done (Term.shift c t)
  | c, .bind t1 t2 => .bind (Term.shift c t1) (Term.shift c t2)
  | c, .label t1 t2 => .label (Term.shift c t1) (Term.shift c t2)
  | c, .labelOf t => .labelOf (Term.shift c t)
  | c, .unlabel t => .unlabel (Term.shift c t)
  | c, .lowerClearance t => .lowerClearance (Term.shift c t)
  | c, .toLabeled t1 t2 => .toLabeled (Term.shift c t1) (Term.shift c t2)
  | c, .comp l1 l3 l2 t => .comp l1 l3 l2 (Term.shift c t)
  | c, .store t1 t2 => .store (Term.shift c t1) (Term.shift c t2)
  | c, .fetch t1 t2 => .fetch (Term.shift c t1) (Term.shift c t2)
  | c, .joinOp t1 t2 => .joinOp (Term.shift c t1) (Term.shift c t2)
  | c, .meetOp t1 t2 => .meetOp (Term.shift c t1) (Term.shift c t2)
  | _, .getLabel => .getLabel
  | _, .getClearance => .getClearance
  | _, .labLit l => .labLit l
  | _, .val v => .val v

/-- Substitute `s` for variable `n` in `t`. -/
def Term.subst : Term → Nat → Term → Term
  | .var m, n, s => if m = n then s else if m > n then .var (m - 1) else .var m
  | .lam t, n, s => .lam (Term.subst t (n + 1) (Term.shift 0 s))
  | .fix t, n, s => .fix (Term.subst t n s)
  | .app t1 t2, n, s => .app (Term.subst t1 n s) (Term.subst t2 n s)
  | .if_ t1 t2 t3, n, s => .if_ (Term.subst t1 n s) (Term.subst t2 n s) (Term.subst t3 n s)
  | .ret t, n, s => .ret (Term.subst t n s)
  | .done t, n, s => .done (Term.subst t n s)
  | .bind t1 t2, n, s => .bind (Term.subst t1 n s) (Term.subst t2 n s)
  | .label t1 t2, n, s => .label (Term.subst t1 n s) (Term.subst t2 n s)
  | .labelOf t, n, s => .labelOf (Term.subst t n s)
  | .unlabel t, n, s => .unlabel (Term.subst t n s)
  | .lowerClearance t, n, s => .lowerClearance (Term.subst t n s)
  | .toLabeled t1 t2, n, s => .toLabeled (Term.subst t1 n s) (Term.subst t2 n s)
  | .comp l1 l3 l2 t, n, s => .comp l1 l3 l2 (Term.subst t n s)
  | .store t1 t2, n, s => .store (Term.subst t1 n s) (Term.subst t2 n s)
  | .fetch t1 t2, n, s => .fetch (Term.subst t1 n s) (Term.subst t2 n s)
  | .joinOp t1 t2, n, s => .joinOp (Term.subst t1 n s) (Term.subst t2 n s)
  | .meetOp t1 t2, n, s => .meetOp (Term.subst t1 n s) (Term.subst t2 n s)
  | .getLabel, _, _ => .getLabel
  | .getClearance, _, _ => .getClearance
  | .labLit l, _, _ => .labLit l
  | .val v, _, _ => .val v

/-- Values: ground values, functions, label literals, and completed
    computations (`t_CLIO`). -/
def isValue : Term → Bool
  | .val _ => true
  | .lam _ => true
  | .labLit _ => true
  | .done _ => true
  | _ => false

/-- Evaluation contexts (App. A.4), restricted to the implemented
    constructs. In `appR` / `labelR` / `storeR` / `fetchR` / `joinR` /
    `meetR` the stored term is the already-evaluated (value) side; see
    `ECtx.ok`. -/
inductive ECtx where
  | hole : ECtx
  | appL : ECtx → Term → ECtx
  | appR : Term → ECtx → ECtx
  | ifC : ECtx → Term → Term → ECtx
  | bindL : ECtx → Term → ECtx
  | labelL : ECtx → Term → ECtx
  | labelR : Term → ECtx → ECtx
  | labelOfC : ECtx → ECtx
  | unlabelC : ECtx → ECtx
  | lowerClearanceC : ECtx → ECtx
  | toLabeledL : ECtx → Term → ECtx
  | compC : Label → Label → Label → ECtx → ECtx
  | storeL : ECtx → Term → ECtx
  | storeR : Term → ECtx → ECtx
  | fetchL : ECtx → Term → ECtx
  | fetchR : Term → ECtx → ECtx
  | joinL : ECtx → Term → ECtx
  | joinR : Term → ECtx → ECtx
  | meetL : ECtx → Term → ECtx
  | meetR : Term → ECtx → ECtx

/-- Plug a term into a context's hole. -/
def plug : ECtx → Term → Term
  | .hole, t => t
  | .appL E t2, t => .app (plug E t) t2
  | .appR v E, t => .app v (plug E t)
  | .ifC E t2 t3, t => .if_ (plug E t) t2 t3
  | .bindL E t2, t => .bind (plug E t) t2
  | .labelL E t2, t => .label (plug E t) t2
  | .labelR v E, t => .label v (plug E t)
  | .labelOfC E, t => .labelOf (plug E t)
  | .unlabelC E, t => .unlabel (plug E t)
  | .lowerClearanceC E, t => .lowerClearance (plug E t)
  | .toLabeledL E t2, t => .toLabeled (plug E t) t2
  | .compC l1 l3 l2 E, t => .comp l1 l3 l2 (plug E t)
  | .storeL E t2, t => .store (plug E t) t2
  | .storeR v E, t => .store v (plug E t)
  | .fetchL E t2, t => .fetch (plug E t) t2
  | .fetchR v E, t => .fetch v (plug E t)
  | .joinL E t2, t => .joinOp (plug E t) t2
  | .joinR v E, t => .joinOp v (plug E t)
  | .meetL E t2, t => .meetOp (plug E t) t2
  | .meetR v E, t => .meetOp v (plug E t)

/-- A context is well-formed when every "right" position holds a value,
    as the paper's grammar requires (`v E` positions). The step
    relation's congruence rule requires `ok`. -/
def ECtx.ok : ECtx → Bool
  | .hole => true
  | .appL E _ => E.ok
  | .appR v E => isValue v && E.ok
  | .ifC E _ _ => E.ok
  | .bindL E _ => E.ok
  | .labelL E _ => E.ok
  | .labelR v E => isValue v && E.ok
  | .labelOfC E => E.ok
  | .unlabelC E => E.ok
  | .lowerClearanceC E => E.ok
  | .toLabeledL E _ => E.ok
  | .compC _ _ _ E => E.ok
  | .storeL E _ => E.ok
  | .storeR v E => isValue v && E.ok
  | .fetchL E _ => E.ok
  | .fetchR v E => isValue v && E.ok
  | .joinL E _ => E.ok
  | .joinR v E => isValue v && E.ok
  | .meetL E _ => E.ok
  | .meetR v E => isValue v && E.ok

/-- A configuration: current label, clearance, and the term being
    evaluated (§3: `⟨lcur, lclr | t⟩`). -/
structure LIOCfg where
  lcur : Label
  lclr : Label
  term : Term

/-- Store events (§3): `skip` (internal step), `put ⟨v : l⟩ at k`,
    `got ⟨v : l⟩ at k`, `nothing-at k`. (The `τ` annotation of `got`
    is dropped: the encoding is untyped.) -/
inductive Event where
  | skip : Event
  | put : Val → Label → Val → Event
  | got : Val → Label → Val → Event
  | nothing : Val → Event
  deriving DecidableEq, Repr

/-- Layered encryption over a list of category keys (§4.1): encrypt
    under each key in order, so the first key is the innermost layer.
    (A clause with no resolvable key contributes no layer — it never
    appears in `catKeys`.) -/
def encLayers {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey) :
    List (PubKey × PrivKey) → Msg → Dist Msg
  | [], m => Dist.pure m
  | (pk, _sk) :: rest, m => Dist.bind (cs.enc pk m) (encLayers cs rest)

/-- Layered decryption (§4.1): undo the layers in the reverse order —
    recurse first, then decrypt with this key, so the first key in the
    list is decrypted last. -/
def decLayers {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey) :
    List (PubKey × PrivKey) → Msg → Msg
  | [], m => m
  | (_pk, sk) :: rest, m => cs.dec sk (decLayers cs rest m)

/-- Concatenated signatures, one per integrity category key (§4.1). -/
def signLayers {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey) :
    List (PubKey × PrivKey) → Msg → Dist (List Signature)
  | [], _m => Dist.pure []
  | (_pk, sk) :: rest, m =>
      Dist.bind (cs.sign sk m) fun s =>
        Dist.bind (signLayers cs rest m) fun ss =>
          Dist.pure (s :: ss)

/-- Verify a concatenated signature list against the integrity keys. -/
def verifyLayers {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey) :
    List (PubKey × PrivKey) → Msg → List Signature → Bool
  | [], _m, _sigs => true
  | (pk, _sk) :: rest, m, s :: sigs =>
      cs.verify pk m s && verifyLayers cs rest m sigs
  | _ :: _, _, [] => false

/-- A codec between stored payloads `(value, key, version)` — the key
    is a `Val`, as in the paper — and
    cryptosystem messages, plus bundling of a message with its
    signatures. The sketch's `Cryptosystem` has no serialization of
    values into `Msg` and no bundling operation (unlike `Clio.lean`'s
    `Crypto.bundle`), so the codec is an explicit parameter of the
    store layer, with injectivity as its correctness condition. -/
structure Codec (Msg Signature : Type) where
  encode : Val × Val × Nat → Msg
  decode : Msg → Option (Val × Val × Nat)
  decode_encode : ∀ x, decode (encode x) = some x
  bundle : Msg → List Signature → Msg
  unbundle : Msg → Option (Msg × List Signature)
  -- Only the encoded-message case is needed: `serialize` bundles only
  -- encoded payloads, and `bundle` need not preserve an arbitrary `m`.
  unbundle_bundle : ∀ x ss, unbundle (bundle (encode x) ss) = some (encode x, ss)

/-- `evalClause` depends only on the valuation at the clause's principals. -/
theorem evalClause_eq_of_agree {v₁ v₂ : Principal → Bool} {cl : Clause}
    (h : ∀ p ∈ cl, v₁ p = v₂ p) : evalClause v₁ cl = evalClause v₂ cl := by
  induction cl with
  | nil => rfl
  | cons p rest ih =>
      have h1 : v₁ p = v₂ p := h p (List.mem_cons_self _ _)
      have h2 : evalClause v₁ rest = evalClause v₂ rest :=
        ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      show (v₁ p || evalClause v₁ rest) = (v₂ p || evalClause v₂ rest)
      rw [h1, h2]

/-- `evalCNF` depends only on the valuation at the formula's principals. -/
theorem evalCNF_eq_of_agree {v₁ v₂ : Principal → Bool} {F : CNF}
    (h : ∀ p ∈ F.bind id, v₁ p = v₂ p) : evalCNF v₁ F = evalCNF v₂ F := by
  induction F with
  | nil => rfl
  | cons cl rest ih =>
      have h1 : evalClause v₁ cl = evalClause v₂ cl :=
        evalClause_eq_of_agree (fun p hp => h p (List.mem_append_left _ hp))
      have h2 : evalCNF v₁ rest = evalCNF v₂ rest :=
        ih (fun p hp => h p (List.mem_append_right _ hp))
      show (evalClause v₁ cl && evalCNF v₁ rest)
        = (evalClause v₂ cl && evalCNF v₂ rest)
      rw [h1, h2]

/-- A valuation built from an assignment over a principal list: the
    assignment is a list of Bools aligned with the principal list. -/
def valOf : List Principal → List Bool → Principal → Bool
  | [], _ => fun _ => false
  | _ :: _, [] => fun _ => false
  | p :: rest, b :: assign => fun q => if q = p then b else valOf rest assign q

/-- All assignments over a principal list (one Bool per principal). -/
def allAssigns : List Principal → List (List Bool)
  | [] => [[]]
  | _ :: rest => (allAssigns rest).bind fun a => [false :: a, true :: a]

theorem mem_allAssigns {prins : List Principal} {assign : List Bool} :
    assign ∈ allAssigns prins ↔ assign.length = prins.length := by
  induction prins generalizing assign with
  | nil =>
      simp only [allAssigns, List.mem_singleton, List.length_nil]
      constructor
      · intro h; subst h; rfl
      · intro h
        cases assign with
        | nil => rfl
        | cons _ _ => simp at h
  | cons p rest ih =>
      constructor
      · intro h
        simp only [allAssigns, List.mem_bind] at h
        obtain ⟨a, ha, hmem⟩ := h
        rcases List.mem_cons.mp hmem with h | h
        · subst h; simp [ih.mp ha]
        · rw [List.mem_singleton] at h; subst h; simp [ih.mp ha]
      · intro h
        cases assign with
        | nil => simp at h
        | cons b assign' =>
            have hlen : assign'.length = rest.length := by
              simp only [List.length_cons] at h ⊢; omega
            apply List.mem_bind.mpr
            refine ⟨assign', ih.mpr hlen, ?_⟩
            cases b <;> simp

/-- The valuation built from `prins.map v` agrees with `v` on `prins`. -/
theorem valOf_map {v : Principal → Bool} (prins : List Principal) :
    ∀ p ∈ prins, valOf prins (prins.map v) p = v p := by
  induction prins with
  | nil => intro p hp; exact absurd hp (by simp)
  | cons p₀ rest ih =>
      intro p hp
      by_cases hpp : p = p₀
      · subst hpp
        simp [valOf]
      · have hp' : p ∈ rest := by
          rcases List.mem_cons.mp hp with h | h
          · exact absurd h hpp
          · exact h
        have h2 := ih p hp'
        show (if p = p₀ then v p₀ else valOf rest (rest.map v) p) = v p
        rw [if_neg hpp]
        exact h2

/-- The principals appearing in either of two formulas. -/
def impDecPrins (F G : CNF) : List Principal := (F ++ G).bind id

theorem mem_impDecPrins_left {F G : CNF} {p : Principal}
    (h : p ∈ F.bind id) : p ∈ impDecPrins F G := by
  obtain ⟨cl, hcl, hp⟩ := List.mem_bind.mp h
  simp only [impDecPrins]
  exact List.mem_bind.mpr ⟨cl, List.mem_append_left _ hcl, hp⟩

theorem mem_impDecPrins_right {F G : CNF} {p : Principal}
    (h : p ∈ G.bind id) : p ∈ impDecPrins F G := by
  obtain ⟨cl, hcl, hp⟩ := List.mem_bind.mp h
  simp only [impDecPrins]
  exact List.mem_bind.mpr ⟨cl, List.mem_append_right _ hcl, hp⟩

/-- Decidable semantic implication: check every assignment over the
    principals appearing in `F` or `G`. -/
def impDec (F G : CNF) : Bool :=
  (allAssigns (impDecPrins F G)).all fun assign =>
    (!evalCNF (valOf (impDecPrins F G) assign) F) ||
    evalCNF (valOf (impDecPrins F G) assign) G

theorem impDec_sound {F G : CNF} (h : impDec F G = true) : imp F G := by
  intro v hvF
  simp only [impDec, List.all_eq_true] at h
  have hmem : (impDecPrins F G).map v ∈ allAssigns (impDecPrins F G) :=
    mem_allAssigns.mpr (by simp [List.length_map])
  have hpass := h _ hmem
  have hagree : ∀ p ∈ impDecPrins F G,
      valOf (impDecPrins F G) ((impDecPrins F G).map v) p = v p :=
    fun p hp => valOf_map _ p hp
  have hagreeF : evalCNF (valOf (impDecPrins F G) ((impDecPrins F G).map v)) F
      = evalCNF v F :=
    evalCNF_eq_of_agree (fun p hp => hagree p (mem_impDecPrins_left hp))
  have hagreeG : evalCNF (valOf (impDecPrins F G) ((impDecPrins F G).map v)) G
      = evalCNF v G :=
    evalCNF_eq_of_agree (fun p hp => hagree p (mem_impDecPrins_right hp))
  rw [hagreeF, hagreeG] at hpass
  rw [hvF] at hpass
  simpa using hpass

theorem impDec_complete {F G : CNF} (h : imp F G) : impDec F G = true := by
  simp only [impDec, List.all_eq_true]
  intro assign _hassign
  have himp := h (valOf (impDecPrins F G) assign)
  by_cases hF : evalCNF (valOf (impDecPrins F G) assign) F = true
  · simp [hF, himp hF]
  · simp [hF]

/-- Decidable label order: `labelLe l l'` with the contravariant
    confidentiality component flipped, as in `confLe`. -/
def labelLeDec (l l' : Label) : Bool :=
  impDec l'.C l.C && impDec l.I l'.I && impDec l.A l'.A

theorem labelLeDec_iff (l l' : Label) :
    labelLeDec l l' = true ↔ labelLe l l' := by
  simp only [labelLeDec, labelLe, confLe, intLe, availLe, Bool.and_eq_true]
  constructor
  · intro h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact ⟨impDec_sound h1, impDec_sound h2, impDec_sound h3⟩
  · intro h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨⟨impDec_complete h1, impDec_complete h2⟩, impDec_complete h3⟩

/-- Is `t` itself a redex — a term the pure/store/fetch rules step
    directly, with no need to descend into a subterm? -/
def isRedex : Term → Bool
  | .app (.lam _) t2 => isValue t2
  | .fix (.lam _) => true
  | .if_ (.val (.bool _)) _ _ => true
  | .ret v => isValue v
  | .bind (.done _) _ => true
  | .label (.labLit _) (.val _) => true
  | .labelOf (.val (.labeled _ _)) => true
  | .unlabel (.val (.labeled _ _)) => true
  | .getLabel => true
  | .getClearance => true
  | .lowerClearance (.labLit _) => true
  | .joinOp (.labLit _) (.labLit _) => true
  | .meetOp (.labLit _) (.labLit _) => true
  | .toLabeled (.labLit _) _ => true
  | .comp _ _ _ (.done _) => true
  | .store (.val _) (.val (.labeled _ _)) => true
  | .fetch (.val _) (.val (.labeled _ _)) => true
  | _ => false

/-- Inner redex search: descend into a context position (only when the
    stored side is a value), returning the redex itself when a subterm
    is one. Structurally recursive on the term. -/
def findRedexInner : Term → Option (ECtx × Term)
  | .app t1 t2 =>
      if isValue t1 then
        (if isRedex t2 then some (.hole, t2) else findRedexInner t2).map
          fun (E, r) => (.appR t1 E, r)
      else
        (if isRedex t1 then some (.hole, t1) else findRedexInner t1).map
          fun (E, r) => (.appL E t2, r)
  | .if_ c t2 t3 =>
      (if isRedex c then some (.hole, c) else findRedexInner c).map
        fun (E, r) => (.ifC E t2 t3, r)
  | .bind t1 t2 =>
      (if isRedex t1 then some (.hole, t1) else findRedexInner t1).map
        fun (E, r) => (.bindL E t2, r)
  | .label t1 t2 =>
      if isValue t1 then
        (if isRedex t2 then some (.hole, t2) else findRedexInner t2).map
          fun (E, r) => (.labelR t1 E, r)
      else
        (if isRedex t1 then some (.hole, t1) else findRedexInner t1).map
          fun (E, r) => (.labelL E t2, r)
  | .labelOf t =>
      (if isRedex t then some (.hole, t) else findRedexInner t).map
        fun (E, r) => (.labelOfC E, r)
  | .unlabel t =>
      (if isRedex t then some (.hole, t) else findRedexInner t).map
        fun (E, r) => (.unlabelC E, r)
  | .lowerClearance t =>
      (if isRedex t then some (.hole, t) else findRedexInner t).map
        fun (E, r) => (.lowerClearanceC E, r)
  | .toLabeled t1 t2 =>
      (if isRedex t1 then some (.hole, t1) else findRedexInner t1).map
        fun (E, r) => (.toLabeledL E t2, r)
  | .comp l1 l3 l2 t =>
      (if isRedex t then some (.hole, t) else findRedexInner t).map
        fun (E, r) => (.compC l1 l3 l2 E, r)
  | .store t1 t2 =>
      if isValue t1 then
        (if isRedex t2 then some (.hole, t2) else findRedexInner t2).map
          fun (E, r) => (.storeR t1 E, r)
      else
        (if isRedex t1 then some (.hole, t1) else findRedexInner t1).map
          fun (E, r) => (.storeL E t2, r)
  | .fetch t1 t2 =>
      if isValue t1 then
        (if isRedex t2 then some (.hole, t2) else findRedexInner t2).map
          fun (E, r) => (.fetchR t1 E, r)
      else
        (if isRedex t1 then some (.hole, t1) else findRedexInner t1).map
          fun (E, r) => (.fetchL E t2, r)
  | .joinOp t1 t2 =>
      if isValue t1 then
        (if isRedex t2 then some (.hole, t2) else findRedexInner t2).map
          fun (E, r) => (.joinR t1 E, r)
      else
        (if isRedex t1 then some (.hole, t1) else findRedexInner t1).map
          fun (E, r) => (.joinL E t2, r)
  | .meetOp t1 t2 =>
      if isValue t1 then
        (if isRedex t2 then some (.hole, t2) else findRedexInner t2).map
          fun (E, r) => (.meetR t1 E, r)
      else
        (if isRedex t1 then some (.hole, t1) else findRedexInner t1).map
          fun (E, r) => (.meetL E t2, r)
  | _ => none

/-- Find the leftmost-outermost redex of a term, following the context
    grammar of §12.2: descend into a context position only when the
    stored side is a value. `toLabeled` has only the first-arg context,
    so its second argument never steps before the rule fires; `fix` has
    no context, so `fix t` with `t` not a lambda is stuck. -/
def findRedex (t : Term) : Option (ECtx × Term) :=
  if isRedex t then some (.hole, t) else findRedexInner t

/-- One pure step, as a function, for a redex `r` in configuration `c`:
    the new inner configuration and the emitted event, or `none` if `r`
    is not a pure redex or a premise fails. (Store/fetch redexes are
    handled by `realStepFn`, which consults the store.) Premises are
    checked with the decidable `labelLeDec` (§12.6); `labelLeDec_iff`
    connects them to the `labelLe` premises of `LIOStep`. -/
def pureStep (_ell : Label) (c : LIOCfg) (r : Term) : Option (LIOCfg × Event) :=
  match r with
  | .app (.lam t1) t2 =>
      if isValue t2 then some (⟨c.lcur, c.lclr, Term.subst t1 0 t2⟩, .skip) else none
  | .fix (.lam t) =>
      some (⟨c.lcur, c.lclr, Term.subst t 0 (.fix (.lam t))⟩, .skip)
  | .if_ (.val (.bool true)) t2 _t3 => some (⟨c.lcur, c.lclr, t2⟩, .skip)
  | .if_ (.val (.bool false)) _t2 t3 => some (⟨c.lcur, c.lclr, t3⟩, .skip)
  | .ret v =>
      if isValue v then some (⟨c.lcur, c.lclr, .done v⟩, .skip) else none
  | .bind (.done v) t2 => some (⟨c.lcur, c.lclr, .app t2 v⟩, .skip)
  | .label (.labLit l1) (.val v) =>
      if labelLeDec c.lcur l1 && labelLeDec l1 c.lclr then
        some (⟨c.lcur, c.lclr, .ret (.val (.labeled v l1))⟩, .skip)
      else none
  | .labelOf (.val (.labeled _v l)) =>
      some (⟨c.lcur, c.lclr, .ret (.labLit l)⟩, .skip)
  | .unlabel (.val (.labeled v l)) =>
      if labelLeDec (labelJoin c.lcur l) c.lclr then
        some (⟨labelJoin c.lcur l, c.lclr, .ret (.val v)⟩, .skip)
      else none
  | .getLabel => some (⟨c.lcur, c.lclr, .ret (.labLit c.lcur)⟩, .skip)
  | .getClearance => some (⟨c.lcur, c.lclr, .ret (.labLit c.lclr)⟩, .skip)
  | .lowerClearance (.labLit l1) =>
      if labelLeDec c.lcur l1 && labelLeDec l1 c.lclr then
        some (⟨c.lcur, l1, .ret (.val .unit)⟩, .skip)
      else none
  | .joinOp (.labLit l1) (.labLit l2) =>
      some (⟨c.lcur, c.lclr, .labLit (labelJoin l1 l2)⟩, .skip)
  | .meetOp (.labLit l1) (.labLit l2) =>
      some (⟨c.lcur, c.lclr, .labLit (labelMeet l1 l2)⟩, .skip)
  | .toLabeled (.labLit l1) t =>
      if labelLeDec c.lcur l1 && labelLeDec l1 c.lclr then
        some (⟨c.lcur, c.lclr, .comp c.lcur c.lclr l1 t⟩, .skip)
      else none
  | .comp l1 l3 l2 (.done v) =>
      if labelLeDec c.lcur l2 then
        some (⟨l1, l3, .label (.labLit l2) v⟩, .skip)
      else none
  | _ => none

/-- Low equivalence `=Cℓ` (App. A.5) for labeled values: same label;
    if the label's confidentiality is below `ℓ`'s, the values must be
    equal; otherwise only their types must agree. -/
def lowEquivC (ell : Label) (x y : Val × Label) : Prop :=
  x.2 = y.2 ∧ valType x.1 = valType y.1 ∧
  (confLe x.2.C ell.C → x.1 = y.1)

/-- Generate a keystore for the protected principals: each gets a fresh
    key pair from `cs.gen`, with the private key stored. -/
def genKeystoreOf {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey) :
    List String → Nat → Dist (Keystore PubKey PrivKey)
  | [], _ => Dist.pure []
  | p :: rest, n =>
      Dist.bind (cs.gen n) fun (pk, sk) =>
        Dist.bind (genKeystoreOf cs rest n) fun ks =>
          Dist.pure ((p, (pk, some sk)) :: ks)

/-- The context `findRedexInner` returns is always well-formed: right
    positions hold values by construction. -/
theorem findRedexInner_ok {t : Term} :
    ∀ {E : ECtx} {r : Term}, findRedexInner t = some (E, r) → E.ok = true := by
  induction t with
  | app t1 t2 ih1 ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hv : isValue t1 = true
      · simp only [hv, if_true] at h
        by_cases hr2 : isRedex t2 = true
        · simp only [hr2, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, _hr⟩ := h
          subst hE
          simp [ECtx.ok, hv]
        · simp only [hr2, if_false] at h
          obtain ⟨⟨E', r'⟩, h2, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [ECtx.ok, hv, ih2 h2]
      · simp only [hv, if_false] at h
        by_cases hr1 : isRedex t1 = true
        · simp only [hr1, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, _hr⟩ := h
          subst hE
          simp [ECtx.ok]
        · simp only [hr1, if_false] at h
          obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [ECtx.ok, ih1 h1]
  | if_ c t2 t3 ih =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex c = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, _hr⟩ := h
        subst hE
        simp [ECtx.ok]
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [ECtx.ok, ih h1]
  | bind t1 t2 ih =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex t1 = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, _hr⟩ := h
        subst hE
        simp [ECtx.ok]
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [ECtx.ok, ih h1]
  | label t1 t2 ih1 ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hv : isValue t1 = true
      · simp only [hv, if_true] at h
        by_cases hr2 : isRedex t2 = true
        · simp only [hr2, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, _hr⟩ := h
          subst hE
          simp [ECtx.ok, hv]
        · simp only [hr2, if_false] at h
          obtain ⟨⟨E', r'⟩, h2, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [ECtx.ok, hv, ih2 h2]
      · simp only [hv, if_false] at h
        by_cases hr1 : isRedex t1 = true
        · simp only [hr1, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, _hr⟩ := h
          subst hE
          simp [ECtx.ok]
        · simp only [hr1, if_false] at h
          obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [ECtx.ok, ih1 h1]
  | labelOf t ih =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex t = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, _hr⟩ := h
        subst hE
        simp [ECtx.ok]
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [ECtx.ok, ih h1]
  | unlabel t ih =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex t = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, _hr⟩ := h
        subst hE
        simp [ECtx.ok]
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [ECtx.ok, ih h1]
  | lowerClearance t ih =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex t = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, _hr⟩ := h
        subst hE
        simp [ECtx.ok]
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [ECtx.ok, ih h1]
  | toLabeled t1 t2 ih1 _ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex t1 = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, _hr⟩ := h
        subst hE
        simp [ECtx.ok]
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [ECtx.ok, ih1 h1]
  | comp l1 l3 l2 t ih =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex t = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, _hr⟩ := h
        subst hE
        simp [ECtx.ok]
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [ECtx.ok, ih h1]
  | store t1 t2 ih1 ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hv : isValue t1 = true
      · simp only [hv, if_true] at h
        by_cases hr2 : isRedex t2 = true
        · simp only [hr2, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, _hr⟩ := h
          subst hE
          simp [ECtx.ok, hv]
        · simp only [hr2, if_false] at h
          obtain ⟨⟨E', r'⟩, h2, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [ECtx.ok, hv, ih2 h2]
      · simp only [hv, if_false] at h
        by_cases hr1 : isRedex t1 = true
        · simp only [hr1, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, _hr⟩ := h
          subst hE
          simp [ECtx.ok]
        · simp only [hr1, if_false] at h
          obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [ECtx.ok, ih1 h1]
  | fetch t1 t2 ih1 ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hv : isValue t1 = true
      · simp only [hv, if_true] at h
        by_cases hr2 : isRedex t2 = true
        · simp only [hr2, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, _hr⟩ := h
          subst hE
          simp [ECtx.ok, hv]
        · simp only [hr2, if_false] at h
          obtain ⟨⟨E', r'⟩, h2, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [ECtx.ok, hv, ih2 h2]
      · simp only [hv, if_false] at h
        by_cases hr1 : isRedex t1 = true
        · simp only [hr1, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, _hr⟩ := h
          subst hE
          simp [ECtx.ok]
        · simp only [hr1, if_false] at h
          obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [ECtx.ok, ih1 h1]
  | joinOp t1 t2 ih1 ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hv : isValue t1 = true
      · simp only [hv, if_true] at h
        by_cases hr2 : isRedex t2 = true
        · simp only [hr2, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, _hr⟩ := h
          subst hE
          simp [ECtx.ok, hv]
        · simp only [hr2, if_false] at h
          obtain ⟨⟨E', r'⟩, h2, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [ECtx.ok, hv, ih2 h2]
      · simp only [hv, if_false] at h
        by_cases hr1 : isRedex t1 = true
        · simp only [hr1, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, _hr⟩ := h
          subst hE
          simp [ECtx.ok]
        · simp only [hr1, if_false] at h
          obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [ECtx.ok, ih1 h1]
  | meetOp t1 t2 ih1 ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hv : isValue t1 = true
      · simp only [hv, if_true] at h
        by_cases hr2 : isRedex t2 = true
        · simp only [hr2, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, _hr⟩ := h
          subst hE
          simp [ECtx.ok, hv]
        · simp only [hr2, if_false] at h
          obtain ⟨⟨E', r'⟩, h2, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [ECtx.ok, hv, ih2 h2]
      · simp only [hv, if_false] at h
        by_cases hr1 : isRedex t1 = true
        · simp only [hr1, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, _hr⟩ := h
          subst hE
          simp [ECtx.ok]
        · simp only [hr1, if_false] at h
          obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [ECtx.ok, ih1 h1]
  | var n => intro E r h; simp [findRedexInner] at h
  | lam t _ih => intro E r h; simp [findRedexInner] at h
  | fix t _ih => intro E r h; simp [findRedexInner] at h
  | ret t _ih => intro E r h; simp [findRedexInner] at h
  | done t _ih => intro E r h; simp [findRedexInner] at h
  | labLit l => intro E r h; simp [findRedexInner] at h
  | val v => intro E r h; simp [findRedexInner] at h
  | getLabel => intro E r h; simp [findRedexInner] at h
  | getClearance => intro E r h; simp [findRedexInner] at h

/-- The context `findRedex` returns is always well-formed. -/
theorem findRedex_ok {t : Term} {E : ECtx} {r : Term}
    (h : findRedex t = some (E, r)) : E.ok = true := by
  unfold findRedex at h
  by_cases hr : isRedex t = true
  · simp only [hr, if_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hE, _hr⟩ := h
    subst hE
    rfl
  · simp only [hr, if_false] at h
    exact findRedexInner_ok h

/-- The context `findRedexInner` returns really does decompose the term:
    plugging the redex back in recovers it. -/
theorem findRedexInner_plug {t : Term} :
    ∀ {E : ECtx} {r : Term}, findRedexInner t = some (E, r) → plug E r = t := by
  induction t with
  | app t1 t2 ih1 ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hv : isValue t1 = true
      · simp only [hv, if_true] at h
        by_cases hr2 : isRedex t2 = true
        · simp only [hr2, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, hr'⟩ := h
          subst hE
          simp [plug]
          exact hr'.symm
        · simp only [hr2, if_false] at h
          obtain ⟨⟨E', r'⟩, h2, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [plug, ih2 h2]
      · simp only [hv, if_false] at h
        by_cases hr1 : isRedex t1 = true
        · simp only [hr1, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, hr'⟩ := h
          subst hE
          simp [plug]
          exact hr'.symm
        · simp only [hr1, if_false] at h
          obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [plug, ih1 h1]
  | if_ c t2 t3 ih =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex c = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, hr'⟩ := h
        subst hE
        simp [plug]
        exact hr'.symm
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [plug, ih h1]
  | bind t1 t2 ih =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex t1 = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, hr'⟩ := h
        subst hE
        simp [plug]
        exact hr'.symm
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [plug, ih h1]
  | label t1 t2 ih1 ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hv : isValue t1 = true
      · simp only [hv, if_true] at h
        by_cases hr2 : isRedex t2 = true
        · simp only [hr2, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, hr'⟩ := h
          subst hE
          simp [plug]
          exact hr'.symm
        · simp only [hr2, if_false] at h
          obtain ⟨⟨E', r'⟩, h2, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [plug, ih2 h2]
      · simp only [hv, if_false] at h
        by_cases hr1 : isRedex t1 = true
        · simp only [hr1, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, hr'⟩ := h
          subst hE
          simp [plug]
          exact hr'.symm
        · simp only [hr1, if_false] at h
          obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [plug, ih1 h1]
  | labelOf t ih =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex t = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, hr'⟩ := h
        subst hE
        simp [plug]
        exact hr'.symm
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [plug, ih h1]
  | unlabel t ih =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex t = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, hr'⟩ := h
        subst hE
        simp [plug]
        exact hr'.symm
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [plug, ih h1]
  | lowerClearance t ih =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex t = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, hr'⟩ := h
        subst hE
        simp [plug]
        exact hr'.symm
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [plug, ih h1]
  | toLabeled t1 t2 ih1 _ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex t1 = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, hr'⟩ := h
        subst hE
        simp [plug]
        exact hr'.symm
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [plug, ih1 h1]
  | comp l1 l3 l2 t ih =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hr : isRedex t = true
      · simp only [hr, if_true, Option.map_some', Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨hE, hr'⟩ := h
        subst hE
        simp [plug]
        exact hr'.symm
      · simp only [hr, if_false] at h
        obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
        injection hmap with hE hr'
        subst hE
        subst hr'
        simp [plug, ih h1]
  | store t1 t2 ih1 ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hv : isValue t1 = true
      · simp only [hv, if_true] at h
        by_cases hr2 : isRedex t2 = true
        · simp only [hr2, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, hr'⟩ := h
          subst hE
          simp [plug]
          exact hr'.symm
        · simp only [hr2, if_false] at h
          obtain ⟨⟨E', r'⟩, h2, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [plug, ih2 h2]
      · simp only [hv, if_false] at h
        by_cases hr1 : isRedex t1 = true
        · simp only [hr1, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, hr'⟩ := h
          subst hE
          simp [plug]
          exact hr'.symm
        · simp only [hr1, if_false] at h
          obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [plug, ih1 h1]
  | fetch t1 t2 ih1 ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hv : isValue t1 = true
      · simp only [hv, if_true] at h
        by_cases hr2 : isRedex t2 = true
        · simp only [hr2, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, hr'⟩ := h
          subst hE
          simp [plug]
          exact hr'.symm
        · simp only [hr2, if_false] at h
          obtain ⟨⟨E', r'⟩, h2, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [plug, ih2 h2]
      · simp only [hv, if_false] at h
        by_cases hr1 : isRedex t1 = true
        · simp only [hr1, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, hr'⟩ := h
          subst hE
          simp [plug]
          exact hr'.symm
        · simp only [hr1, if_false] at h
          obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [plug, ih1 h1]
  | joinOp t1 t2 ih1 ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hv : isValue t1 = true
      · simp only [hv, if_true] at h
        by_cases hr2 : isRedex t2 = true
        · simp only [hr2, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, hr'⟩ := h
          subst hE
          simp [plug]
          exact hr'.symm
        · simp only [hr2, if_false] at h
          obtain ⟨⟨E', r'⟩, h2, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [plug, ih2 h2]
      · simp only [hv, if_false] at h
        by_cases hr1 : isRedex t1 = true
        · simp only [hr1, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, hr'⟩ := h
          subst hE
          simp [plug]
          exact hr'.symm
        · simp only [hr1, if_false] at h
          obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [plug, ih1 h1]
  | meetOp t1 t2 ih1 ih2 =>
      intro E r h
      simp only [findRedexInner] at h
      by_cases hv : isValue t1 = true
      · simp only [hv, if_true] at h
        by_cases hr2 : isRedex t2 = true
        · simp only [hr2, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, hr'⟩ := h
          subst hE
          simp [plug]
          exact hr'.symm
        · simp only [hr2, if_false] at h
          obtain ⟨⟨E', r'⟩, h2, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [plug, ih2 h2]
      · simp only [hv, if_false] at h
        by_cases hr1 : isRedex t1 = true
        · simp only [hr1, if_true, Option.map_some', Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨hE, hr'⟩ := h
          subst hE
          simp [plug]
          exact hr'.symm
        · simp only [hr1, if_false] at h
          obtain ⟨⟨E', r'⟩, h1, hmap⟩ := Option.map_eq_some.mp h
          injection hmap with hE hr'
          subst hE
          subst hr'
          simp [plug, ih1 h1]
  | var n => intro E r h; simp [findRedexInner] at h
  | lam t _ih => intro E r h; simp [findRedexInner] at h
  | fix t _ih => intro E r h; simp [findRedexInner] at h
  | ret t _ih => intro E r h; simp [findRedexInner] at h
  | done t _ih => intro E r h; simp [findRedexInner] at h
  | labLit l => intro E r h; simp [findRedexInner] at h
  | val v => intro E r h; simp [findRedexInner] at h
  | getLabel => intro E r h; simp [findRedexInner] at h
  | getClearance => intro E r h; simp [findRedexInner] at h

/-- The context `findRedex` returns really does decompose the term. -/
theorem findRedex_plug {t : Term} {E : ECtx} {r : Term}
    (h : findRedex t = some (E, r)) : plug E r = t := by
  unfold findRedex at h
  by_cases hr : isRedex t = true
  · simp only [hr, if_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hE, hr'⟩ := h
    subst hE
    exact hr'.symm
  · simp only [hr, if_false] at h
    exact findRedexInner_plug h

/-- Bare-value low equivalence `=Cℓ` (App. A.5, with the corrected
    recursive labeled rule — see the §13.2 header). Booleans and strings
    must be equal (they decide branches and keys); pairs are
    componentwise; a labeled value keeps its label, and when the label
    is low its contents must be low-equivalent, otherwise only the type
    tag must agree. -/
inductive valLowEquivC (ell : Label) : Val → Val → Prop
  | unit : valLowEquivC ell .unit .unit
  | bool {b : Bool} : valLowEquivC ell (.bool b) (.bool b)
  | str {s : String} : valLowEquivC ell (.str s) (.str s)
  | pair {v1 v2 v1' v2' : Val}
      (h1 : valLowEquivC ell v1 v1') (h2 : valLowEquivC ell v2 v2') :
      valLowEquivC ell (.pair v1 v2) (.pair v1' v2')
  | labeled {v v' : Val} {l : Label}
      (hLow : confLe l.C ell.C → valLowEquivC ell v v')
      (hType : valType v = valType v') :
      valLowEquivC ell (.labeled v l) (.labeled v' l)

/-- Term low equivalence `=Cℓ` (App. A.5, componentwise — see the
    §13.2 header). Labels embedded in terms (`labLit`, `comp`) must be
    equal; every subterm is related by `=Cℓ`. -/
inductive termLowEquivC (ell : Label) : Term → Term → Prop
  | var {n : Nat} : termLowEquivC ell (.var n) (.var n)
  | lam {t t' : Term} (h : termLowEquivC ell t t') :
      termLowEquivC ell (.lam t) (.lam t')
  | app {t1 t2 t1' t2' : Term}
      (h1 : termLowEquivC ell t1 t1') (h2 : termLowEquivC ell t2 t2') :
      termLowEquivC ell (.app t1 t2) (.app t1' t2')
  | fix {t t' : Term} (h : termLowEquivC ell t t') :
      termLowEquivC ell (.fix t) (.fix t')
  | if_ {t1 t2 t3 t1' t2' t3' : Term}
      (h1 : termLowEquivC ell t1 t1') (h2 : termLowEquivC ell t2 t2')
      (h3 : termLowEquivC ell t3 t3') :
      termLowEquivC ell (.if_ t1 t2 t3) (.if_ t1' t2' t3')
  | ret {t t' : Term} (h : termLowEquivC ell t t') :
      termLowEquivC ell (.ret t) (.ret t')
  | done {t t' : Term} (h : termLowEquivC ell t t') :
      termLowEquivC ell (.done t) (.done t')
  | bind {t1 t2 t1' t2' : Term}
      (h1 : termLowEquivC ell t1 t1') (h2 : termLowEquivC ell t2 t2') :
      termLowEquivC ell (.bind t1 t2) (.bind t1' t2')
  | label {t1 t2 t1' t2' : Term}
      (h1 : termLowEquivC ell t1 t1') (h2 : termLowEquivC ell t2 t2') :
      termLowEquivC ell (.label t1 t2) (.label t1' t2')
  | labelOf {t t' : Term} (h : termLowEquivC ell t t') :
      termLowEquivC ell (.labelOf t) (.labelOf t')
  | unlabel {t t' : Term} (h : termLowEquivC ell t t') :
      termLowEquivC ell (.unlabel t) (.unlabel t')
  | getLabel : termLowEquivC ell .getLabel .getLabel
  | getClearance : termLowEquivC ell .getClearance .getClearance
  | lowerClearance {t t' : Term} (h : termLowEquivC ell t t') :
      termLowEquivC ell (.lowerClearance t) (.lowerClearance t')
  | toLabeled {t1 t2 t1' t2' : Term}
      (h1 : termLowEquivC ell t1 t1') (h2 : termLowEquivC ell t2 t2') :
      termLowEquivC ell (.toLabeled t1 t2) (.toLabeled t1' t2')
  | comp {l1 l3 l2 : Label} {t t' : Term} (h : termLowEquivC ell t t') :
      termLowEquivC ell (.comp l1 l3 l2 t) (.comp l1 l3 l2 t')
  | store {t1 t2 t1' t2' : Term}
      (h1 : termLowEquivC ell t1 t1') (h2 : termLowEquivC ell t2 t2') :
      termLowEquivC ell (.store t1 t2) (.store t1' t2')
  | fetch {t1 t2 t1' t2' : Term}
      (h1 : termLowEquivC ell t1 t1') (h2 : termLowEquivC ell t2 t2') :
      termLowEquivC ell (.fetch t1 t2) (.fetch t1' t2')
  | labLit {l : Label} : termLowEquivC ell (.labLit l) (.labLit l)
  | joinOp {t1 t2 t1' t2' : Term}
      (h1 : termLowEquivC ell t1 t1') (h2 : termLowEquivC ell t2 t2') :
      termLowEquivC ell (.joinOp t1 t2) (.joinOp t1' t2')
  | meetOp {t1 t2 t1' t2' : Term}
      (h1 : termLowEquivC ell t1 t1') (h2 : termLowEquivC ell t2 t2') :
      termLowEquivC ell (.meetOp t1 t2) (.meetOp t1' t2')
  | val {v v' : Val} (h : valLowEquivC ell v v') :
      termLowEquivC ell (.val v) (.val v')

/-- Context low equivalence: same shape, stored terms `=Cℓ`. -/
inductive ctxLowEquivC (ell : Label) : ECtx → ECtx → Prop
  | hole : ctxLowEquivC ell .hole .hole
  | appL {E E' : ECtx} {t t' : Term}
      (hE : ctxLowEquivC ell E E') (ht : termLowEquivC ell t t') :
      ctxLowEquivC ell (.appL E t) (.appL E' t')
  | appR {v v' : Term} {E E' : ECtx}
      (hv : termLowEquivC ell v v') (hE : ctxLowEquivC ell E E') :
      ctxLowEquivC ell (.appR v E) (.appR v' E')
  | ifC {E E' : ECtx} {t2 t3 t2' t3' : Term}
      (hE : ctxLowEquivC ell E E') (h2 : termLowEquivC ell t2 t2')
      (h3 : termLowEquivC ell t3 t3') :
      ctxLowEquivC ell (.ifC E t2 t3) (.ifC E' t2' t3')
  | bindL {E E' : ECtx} {t t' : Term}
      (hE : ctxLowEquivC ell E E') (ht : termLowEquivC ell t t') :
      ctxLowEquivC ell (.bindL E t) (.bindL E' t')
  | labelL {E E' : ECtx} {t t' : Term}
      (hE : ctxLowEquivC ell E E') (ht : termLowEquivC ell t t') :
      ctxLowEquivC ell (.labelL E t) (.labelL E' t')
  | labelR {v v' : Term} {E E' : ECtx}
      (hv : termLowEquivC ell v v') (hE : ctxLowEquivC ell E E') :
      ctxLowEquivC ell (.labelR v E) (.labelR v' E')
  | labelOfC {E E' : ECtx} (hE : ctxLowEquivC ell E E') :
      ctxLowEquivC ell (.labelOfC E) (.labelOfC E')
  | unlabelC {E E' : ECtx} (hE : ctxLowEquivC ell E E') :
      ctxLowEquivC ell (.unlabelC E) (.unlabelC E')
  | lowerClearanceC {E E' : ECtx} (hE : ctxLowEquivC ell E E') :
      ctxLowEquivC ell (.lowerClearanceC E) (.lowerClearanceC E')
  | toLabeledL {E E' : ECtx} {t t' : Term}
      (hE : ctxLowEquivC ell E E') (ht : termLowEquivC ell t t') :
      ctxLowEquivC ell (.toLabeledL E t) (.toLabeledL E' t')
  | compC {l1 l3 l2 : Label} {E E' : ECtx} (hE : ctxLowEquivC ell E E') :
      ctxLowEquivC ell (.compC l1 l3 l2 E) (.compC l1 l3 l2 E')
  | storeL {E E' : ECtx} {t t' : Term}
      (hE : ctxLowEquivC ell E E') (ht : termLowEquivC ell t t') :
      ctxLowEquivC ell (.storeL E t) (.storeL E' t')
  | storeR {v v' : Term} {E E' : ECtx}
      (hv : termLowEquivC ell v v') (hE : ctxLowEquivC ell E E') :
      ctxLowEquivC ell (.storeR v E) (.storeR v' E')
  | fetchL {E E' : ECtx} {t t' : Term}
      (hE : ctxLowEquivC ell E E') (ht : termLowEquivC ell t t') :
      ctxLowEquivC ell (.fetchL E t) (.fetchL E' t')
  | fetchR {v v' : Term} {E E' : ECtx}
      (hv : termLowEquivC ell v v') (hE : ctxLowEquivC ell E E') :
      ctxLowEquivC ell (.fetchR v E) (.fetchR v' E')
  | joinL {E E' : ECtx} {t t' : Term}
      (hE : ctxLowEquivC ell E E') (ht : termLowEquivC ell t t') :
      ctxLowEquivC ell (.joinL E t) (.joinL E' t')
  | joinR {v v' : Term} {E E' : ECtx}
      (hv : termLowEquivC ell v v') (hE : ctxLowEquivC ell E E') :
      ctxLowEquivC ell (.joinR v E) (.joinR v' E')
  | meetL {E E' : ECtx} {t t' : Term}
      (hE : ctxLowEquivC ell E E') (ht : termLowEquivC ell t t') :
      ctxLowEquivC ell (.meetL E t) (.meetL E' t')
  | meetR {v v' : Term} {E E' : ECtx}
      (hv : termLowEquivC ell v v') (hE : ctxLowEquivC ell E E') :
      ctxLowEquivC ell (.meetR v E) (.meetR v' E')

/-- Reflexivity of value low equivalence. -/
theorem valLowEquivC_refl (ell : Label) (v : Val) : valLowEquivC ell v v := by
  induction v with
  | unit => exact .unit
  | bool b => exact .bool
  | str s => exact .str
  | pair v1 v2 ih1 ih2 => exact .pair ih1 ih2
  | labeled v l ih => exact .labeled (fun _ => ih) rfl

/-- Reflexivity of term low equivalence. -/
theorem termLowEquivC_refl (ell : Label) (t : Term) : termLowEquivC ell t t := by
  induction t with
  | var n => exact .var
  | lam _ ih => exact .lam ih
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | fix _ ih => exact .fix ih
  | if_ _ _ _ ih1 ih2 ih3 => exact .if_ ih1 ih2 ih3
  | ret _ ih => exact .ret ih
  | done _ ih => exact .done ih
  | bind _ _ ih1 ih2 => exact .bind ih1 ih2
  | label _ _ ih1 ih2 => exact .label ih1 ih2
  | labelOf _ ih => exact .labelOf ih
  | unlabel _ ih => exact .unlabel ih
  | getLabel => exact .getLabel
  | getClearance => exact .getClearance
  | lowerClearance _ ih => exact .lowerClearance ih
  | toLabeled _ _ ih1 ih2 => exact .toLabeled ih1 ih2
  | comp _ _ _ _ ih => exact .comp ih
  | store _ _ ih1 ih2 => exact .store ih1 ih2
  | fetch _ _ ih1 ih2 => exact .fetch ih1 ih2
  | labLit _ => exact .labLit
  | joinOp _ _ ih1 ih2 => exact .joinOp ih1 ih2
  | meetOp _ _ ih1 ih2 => exact .meetOp ih1 ih2
  | val v => exact .val (valLowEquivC_refl ell v)

/-- Low-equivalent values have the same type tag. -/
theorem valType_of_valLowEquivC {ell : Label} {v v' : Val}
    (h : valLowEquivC ell v v') : valType v = valType v' := by
  induction h with
  | unit => rfl
  | bool => rfl
  | str => rfl
  | pair _ _ ih1 ih2 => simp [valType, ih1, ih2]
  | labeled _ _ => rfl

/-- Labeling preserves value low equivalence: the corrected rule is
    closed under `label`, which is exactly what the printed
    (syntactic) rule fails — see `label_breaks_printed_lowEquiv`. -/
theorem valLowEquivC_labeled {ell : Label} {v v' : Val} {l : Label}
    (h : valLowEquivC ell v v') : valLowEquivC ell (.labeled v l) (.labeled v' l) :=
  .labeled (fun _ => h) (valType_of_valLowEquivC h)

/-- Low equivalence preserves being a value. -/
theorem termLowEquivC_isValue {ell : Label} {t t' : Term}
    (h : termLowEquivC ell t t') : isValue t = isValue t' := by
  cases h <;> rfl

/-- Joining with a high label stays high (confidentiality of a join
    is the conjunction, and `imp` eliminates the right conjunct). -/
theorem not_confLe_join {ell : Label} {lcur l : Label}
    (h : ¬ confLe l.C ell.C) : ¬ confLe (labelJoin lcur l).C ell.C := by
  intro hJoin
  exact h (imp_trans hJoin (imp_and_right lcur.C l.C))

/-- Shifting preserves term low equivalence. -/
theorem termLowEquivC_shift (ell : Label) (c : Nat) {t t' : Term}
    (h : termLowEquivC ell t t') :
    termLowEquivC ell (Term.shift c t) (Term.shift c t') := by
  induction h generalizing c with
  | var => simp only [Term.shift]; split <;> exact .var
  | lam _ ih => exact .lam (ih (c + 1))
  | app _ _ ih1 ih2 => exact .app (ih1 c) (ih2 c)
  | fix _ ih => exact .fix (ih c)
  | if_ _ _ _ ih1 ih2 ih3 => exact .if_ (ih1 c) (ih2 c) (ih3 c)
  | ret _ ih => exact .ret (ih c)
  | done _ ih => exact .done (ih c)
  | bind _ _ ih1 ih2 => exact .bind (ih1 c) (ih2 c)
  | label _ _ ih1 ih2 => exact .label (ih1 c) (ih2 c)
  | labelOf _ ih => exact .labelOf (ih c)
  | unlabel _ ih => exact .unlabel (ih c)
  | getLabel => exact .getLabel
  | getClearance => exact .getClearance
  | lowerClearance _ ih => exact .lowerClearance (ih c)
  | toLabeled _ _ ih1 ih2 => exact .toLabeled (ih1 c) (ih2 c)
  | comp _ ih => exact .comp (ih c)
  | store _ _ ih1 ih2 => exact .store (ih1 c) (ih2 c)
  | fetch _ _ ih1 ih2 => exact .fetch (ih1 c) (ih2 c)
  | labLit => exact .labLit
  | joinOp _ _ ih1 ih2 => exact .joinOp (ih1 c) (ih2 c)
  | meetOp _ _ ih1 ih2 => exact .meetOp (ih1 c) (ih2 c)
  | val _ => exact .val ‹_›

/-- Substitution preserves term low equivalence. -/
theorem termLowEquivC_subst (ell : Label) (n : Nat) {t t' : Term} {s s' : Term}
    (ht : termLowEquivC ell t t') (hs : termLowEquivC ell s s') :
    termLowEquivC ell (Term.subst t n s) (Term.subst t' n s') := by
  induction ht generalizing n s s' with
  | var =>
      rename_i m
      by_cases hm : m = n
      · subst hm
        simp only [Term.subst, ↓reduceIte]
        exact hs
      · by_cases hm2 : m > n
        · simp only [Term.subst, hm, ↓reduceIte, hm2, ↓reduceIte]
          exact .var
        · simp only [Term.subst, hm, ↓reduceIte, hm2, ↓reduceIte]
          exact .var
  | lam _ ih =>
      exact .lam (ih (n + 1) (termLowEquivC_shift ell 0 hs))
  | app _ _ ih1 ih2 =>
      exact .app (ih1 n hs) (ih2 n hs)
  | fix _ ih =>
      exact .fix (ih n hs)
  | if_ _ _ _ ih1 ih2 ih3 =>
      exact .if_ (ih1 n hs) (ih2 n hs) (ih3 n hs)
  | ret _ ih =>
      exact .ret (ih n hs)
  | done _ ih =>
      exact .done (ih n hs)
  | bind _ _ ih1 ih2 =>
      exact .bind (ih1 n hs) (ih2 n hs)
  | label _ _ ih1 ih2 =>
      exact .label (ih1 n hs) (ih2 n hs)
  | labelOf _ ih =>
      exact .labelOf (ih n hs)
  | unlabel _ ih =>
      exact .unlabel (ih n hs)
  | getLabel =>
      exact .getLabel
  | getClearance =>
      exact .getClearance
  | lowerClearance _ ih =>
      exact .lowerClearance (ih n hs)
  | toLabeled _ _ ih1 ih2 =>
      exact .toLabeled (ih1 n hs) (ih2 n hs)
  | comp _ ih =>
      exact .comp (ih n hs)
  | store _ _ ih1 ih2 =>
      exact .store (ih1 n hs) (ih2 n hs)
  | fetch _ _ ih1 ih2 =>
      exact .fetch (ih1 n hs) (ih2 n hs)
  | labLit =>
      exact .labLit
  | joinOp _ _ ih1 ih2 =>
      exact .joinOp (ih1 n hs) (ih2 n hs)
  | meetOp _ _ ih1 ih2 =>
      exact .meetOp (ih1 n hs) (ih2 n hs)
  | val h =>
      exact .val h

/-- Context composition: plugging into the composed context is plugging
    twice. -/
def ECtx.comp : ECtx → ECtx → ECtx
  | .hole, E2 => E2
  | .appL E t, E2 => .appL (ECtx.comp E E2) t
  | .appR v E, E2 => .appR v (ECtx.comp E E2)
  | .ifC E t2 t3, E2 => .ifC (ECtx.comp E E2) t2 t3
  | .bindL E t, E2 => .bindL (ECtx.comp E E2) t
  | .labelL E t, E2 => .labelL (ECtx.comp E E2) t
  | .labelR v E, E2 => .labelR v (ECtx.comp E E2)
  | .labelOfC E, E2 => .labelOfC (ECtx.comp E E2)
  | .unlabelC E, E2 => .unlabelC (ECtx.comp E E2)
  | .lowerClearanceC E, E2 => .lowerClearanceC (ECtx.comp E E2)
  | .toLabeledL E t, E2 => .toLabeledL (ECtx.comp E E2) t
  | .compC l1 l3 l2 E, E2 => .compC l1 l3 l2 (ECtx.comp E E2)
  | .storeL E t, E2 => .storeL (ECtx.comp E E2) t
  | .storeR v E, E2 => .storeR v (ECtx.comp E E2)
  | .fetchL E t, E2 => .fetchL (ECtx.comp E E2) t
  | .fetchR v E, E2 => .fetchR v (ECtx.comp E E2)
  | .joinL E t, E2 => .joinL (ECtx.comp E E2) t
  | .joinR v E, E2 => .joinR v (ECtx.comp E E2)
  | .meetL E t, E2 => .meetL (ECtx.comp E E2) t
  | .meetR v E, E2 => .meetR v (ECtx.comp E E2)

theorem plug_comp (E1 E2 : ECtx) (t : Term) :
    plug (ECtx.comp E1 E2) t = plug E1 (plug E2 t) := by
  induction E1 with
  | hole => rfl
  | appL _ _ ih => simp [ECtx.comp, plug, ih]
  | appR _ _ ih => simp [ECtx.comp, plug, ih]
  | ifC _ _ _ ih => simp [ECtx.comp, plug, ih]
  | bindL _ _ ih => simp [ECtx.comp, plug, ih]
  | labelL _ _ ih => simp [ECtx.comp, plug, ih]
  | labelR _ _ ih => simp [ECtx.comp, plug, ih]
  | labelOfC _ ih => simp [ECtx.comp, plug, ih]
  | unlabelC _ ih => simp [ECtx.comp, plug, ih]
  | lowerClearanceC _ ih => simp [ECtx.comp, plug, ih]
  | toLabeledL _ _ ih => simp [ECtx.comp, plug, ih]
  | compC _ _ _ _ ih => simp [ECtx.comp, plug, ih]
  | storeL _ _ ih => simp [ECtx.comp, plug, ih]
  | storeR _ _ ih => simp [ECtx.comp, plug, ih]
  | fetchL _ _ ih => simp [ECtx.comp, plug, ih]
  | fetchR _ _ ih => simp [ECtx.comp, plug, ih]
  | joinL _ _ ih => simp [ECtx.comp, plug, ih]
  | joinR _ _ ih => simp [ECtx.comp, plug, ih]
  | meetL _ _ ih => simp [ECtx.comp, plug, ih]
  | meetR _ _ ih => simp [ECtx.comp, plug, ih]

/-- Plugging preserves low equivalence. -/
theorem plug_congr {ell : Label} {E E' : ECtx} (t t' : Term)
    (hE : ctxLowEquivC ell E E') (ht : termLowEquivC ell t t') :
    termLowEquivC ell (plug E t) (plug E' t') := by
  induction hE generalizing t t' with
  | hole => exact ht
  | appL _ ht2 ih => exact .app (ih _ _ ht) ht2
  | appR hv _ ih => exact .app hv (ih _ _ ht)
  | ifC _ h2 h3 ih => exact .if_ (ih _ _ ht) h2 h3
  | bindL _ ht2 ih => exact .bind (ih _ _ ht) ht2
  | labelL _ ht2 ih => exact .label (ih _ _ ht) ht2
  | labelR hv _ ih => exact .label hv (ih _ _ ht)
  | labelOfC _ ih => exact .labelOf (ih _ _ ht)
  | unlabelC _ ih => exact .unlabel (ih _ _ ht)
  | lowerClearanceC _ ih => exact .lowerClearance (ih _ _ ht)
  | toLabeledL _ ht2 ih => exact .toLabeled (ih _ _ ht) ht2
  | compC _ ih => exact .comp (ih _ _ ht)
  | storeL _ ht2 ih => exact .store (ih _ _ ht) ht2
  | storeR hv _ ih => exact .store hv (ih _ _ ht)
  | fetchL _ ht2 ih => exact .fetch (ih _ _ ht) ht2
  | fetchR hv _ ih => exact .fetch hv (ih _ _ ht)
  | joinL _ ht2 ih => exact .joinOp (ih _ _ ht) ht2
  | joinR hv _ ih => exact .joinOp hv (ih _ _ ht)
  | meetL _ ht2 ih => exact .meetOp (ih _ _ ht) ht2
  | meetR hv _ ih => exact .meetOp hv (ih _ _ ht)

/-- Symmetry of value low equivalence. -/
theorem valLowEquivC_symm {ell : Label} {v v' : Val} (h : valLowEquivC ell v v') :
    valLowEquivC ell v' v := by
  induction h with
  | unit => exact .unit
  | bool => exact .bool
  | str => exact .str
  | pair _ _ ih1 ih2 => exact .pair ih1 ih2
  | labeled _hLow hType ih => exact .labeled (fun hl => ih hl) hType.symm

/-- Symmetry of term low equivalence. -/
theorem termLowEquivC_symm {ell : Label} {t t' : Term} (h : termLowEquivC ell t t') :
    termLowEquivC ell t' t := by
  induction h with
  | var => exact .var
  | lam _ ih => exact .lam ih
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | fix _ ih => exact .fix ih
  | if_ _ _ _ ih1 ih2 ih3 => exact .if_ ih1 ih2 ih3
  | ret _ ih => exact .ret ih
  | done _ ih => exact .done ih
  | bind _ _ ih1 ih2 => exact .bind ih1 ih2
  | label _ _ ih1 ih2 => exact .label ih1 ih2
  | labelOf _ ih => exact .labelOf ih
  | unlabel _ ih => exact .unlabel ih
  | getLabel => exact .getLabel
  | getClearance => exact .getClearance
  | lowerClearance _ ih => exact .lowerClearance ih
  | toLabeled _ _ ih1 ih2 => exact .toLabeled ih1 ih2
  | comp _ ih => exact .comp ih
  | store _ _ ih1 ih2 => exact .store ih1 ih2
  | fetch _ _ ih1 ih2 => exact .fetch ih1 ih2
  | labLit => exact .labLit
  | joinOp _ _ ih1 ih2 => exact .joinOp ih1 ih2
  | meetOp _ _ ih1 ih2 => exact .meetOp ih1 ih2
  | val h => exact .val (valLowEquivC_symm h)

/-- Membership in a mapped bind: `b` is in the support of the
    projected bind iff it is in the projected continuation of some
    outcome of the first distribution. -/
theorem mem_bind_fst {α β : Type} (d : Dist α) (f : α → Dist β) (b : β) :
    b ∈ (Dist.bind d f).map Prod.fst ↔
      ∃ a ∈ d.map Prod.fst, b ∈ (f a).map Prod.fst := by
  constructor
  · intro h
    rw [List.mem_map] at h
    obtain ⟨x, hx, rfl⟩ := h
    rw [Dist.bind, List.mem_bind] at hx
    obtain ⟨⟨a, w⟩, haw, hx⟩ := hx
    rw [List.mem_map] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    refine ⟨a, List.mem_map.mpr ⟨(a, w), haw, rfl⟩, ?_⟩
    rw [List.mem_map]
    have hyx' : (y.fst, Frac.mul w y.snd) = x := hyx
    have hfst : Prod.fst x = y.fst := by rw [← hyx']
    exact ⟨y, hy, hfst.symm⟩
  · rintro ⟨a, ha, hb⟩
    rw [List.mem_map] at ha ⊢
    obtain ⟨⟨a', w⟩, haw, rfl⟩ := ha
    obtain ⟨y, hy, hyfst⟩ := (List.mem_map.mp hb)
    refine ⟨(y.fst, Frac.mul w y.snd), ?_, hyfst⟩
    rw [Dist.bind, List.mem_bind]
    exact ⟨(a', w), haw, List.mem_map.mpr ⟨y, hy, rfl⟩⟩

/-- `List.map` respects pointwise equality on the list's elements
    (core Lean 4.10 has no `List.map_congr`). -/
theorem list_map_congr {α β : Type} {l : List α} {f g : α → β}
    (h : ∀ a ∈ l, f a = g a) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      show f a :: rest.map f = g a :: rest.map g
      rw [h a (List.mem_cons_self _ _),
        ih (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))]

/-- `List.bind` respects pointwise equality on the list's elements
    (core Lean 4.10 has no `List.bind_congr`). -/
theorem list_bind_congr {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.bind f = l.bind g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      show f a ++ rest.bind f = g a ++ rest.bind g
      rw [h a (List.mem_cons_self _ _),
        ih (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))]

/-- `List.range (n + 1) = List.range n ++ [n]` (core Lean 4.10 has no
    `List.range_succ`). -/
theorem list_range_succ (n : Nat) : List.range (n + 1) = List.range n ++ [n] := by
  have h : ∀ (n : Nat) (s : List Nat) (a : Nat),
      List.range.loop n (s ++ [a]) = List.range.loop n s ++ [a] := by
    intro n s a
    induction n generalizing s with
    | zero => rfl
    | succ k ih => exact ih (k :: s)
  show List.range.loop (n + 1) [] = List.range.loop n [] ++ [n]
  have h1 : List.range.loop (n + 1) [] = List.range.loop n [n] := rfl
  rw [h1, ← h n [] n]
  rfl

/-- Multiplication of fractions commutes (as an equality). -/
theorem Frac.mul_comm (a b : Frac) : Frac.mul a b = Frac.mul b a := by
  apply Frac.eq_of_num_den <;> simp [Frac.mul, Nat.mul_comm]

/-- Multiplication of fractions is associative (as an equality). -/
theorem Frac.mul_assoc (a b c : Frac) :
    Frac.mul (Frac.mul a b) c = Frac.mul a (Frac.mul b c) := by
  apply Frac.eq_of_num_den <;> simp [Frac.mul, Nat.mul_assoc]

/-- Addition of fractions is monotone in both arguments
    (cross-multiplication). -/
theorem Frac.add_le_add {a b c d : Frac} (hab : a ≤ b) (hcd : c ≤ d) :
    Frac.add a c ≤ Frac.add b d := by
  show (a.num * c.den + c.num * a.den) * (b.den * d.den) ≤
    (b.num * d.den + d.num * b.den) * (a.den * c.den)
  have h1 : (a.num * c.den) * (b.den * d.den) ≤
      (b.num * d.den) * (a.den * c.den) := by
    have h : a.num * b.den ≤ b.num * a.den := hab
    calc (a.num * c.den) * (b.den * d.den)
        = (a.num * b.den) * (c.den * d.den) := by ac_rfl
      _ ≤ (b.num * a.den) * (c.den * d.den) := Nat.mul_le_mul_right _ h
      _ = (b.num * d.den) * (a.den * c.den) := by ac_rfl
  have h2 : (c.num * a.den) * (b.den * d.den) ≤
      (d.num * b.den) * (a.den * c.den) := by
    have h : c.num * d.den ≤ d.num * c.den := hcd
    calc (c.num * a.den) * (b.den * d.den)
        = (c.num * d.den) * (a.den * b.den) := by ac_rfl
      _ ≤ (d.num * c.den) * (a.den * b.den) := Nat.mul_le_mul_right _ h
      _ = (d.num * b.den) * (a.den * c.den) := by ac_rfl
  calc (a.num * c.den + c.num * a.den) * (b.den * d.den)
      = (a.num * c.den) * (b.den * d.den) +
          (c.num * a.den) * (b.den * d.den) := Nat.add_mul _ _ _
    _ ≤ (b.num * d.den) * (a.den * c.den) +
          (d.num * b.den) * (a.den * c.den) := Nat.add_le_add h1 h2
    _ = (b.num * d.den + d.num * b.den) * (a.den * c.den) :=
        (Nat.add_mul _ _ _).symm

/-- `≤` follows from `≈` (cross-multiplication equality gives the
    inequality). -/
theorem Frac.le_of_equiv {a b : Frac} (h : a ≈ b) : a ≤ b := Nat.le_of_eq h

/-- `≈` follows from `≤` both ways (cross-multiplication). -/
theorem Frac.equiv_of_le_le {a b : Frac} (h1 : a ≤ b) (h2 : b ≤ a) :
    a ≈ b := Nat.le_antisymm h1 h2

/-- `absDiff` is congruent in its second argument under `≈` (via the
    triangle inequality and the fact that the absolute difference of
    `≈`-equal fractions is `≈ 0`). -/
theorem Frac.absDiff_congr_right {a b b' : Frac} (h : b ≈ b') :
    Frac.absDiff a b ≈ Frac.absDiff a b' := by
  have hbb : Frac.absDiff b' b ≈ Frac.zero := by
    have hnum : (Frac.absDiff b' b).num = 0 := by
      rw [Frac.absDiff_num,
        Nat.sub_eq_zero_of_le (Nat.le_of_eq h.symm),
        Nat.sub_eq_zero_of_le (Nat.le_of_eq h), Nat.add_zero]
    show (Frac.absDiff b' b).num * Frac.zero.den =
      Frac.zero.num * (Frac.absDiff b' b).den
    rw [hnum]
    simp [Frac.zero]
  have hbb' : Frac.absDiff b b' ≈ Frac.zero := by
    rw [Frac.absDiff_comm]
    exact hbb
  apply Frac.equiv_of_le_le
  · exact Frac.le_trans (Frac.absDiff_triangle a b' b)
      (Frac.le_trans (Frac.add_le_add (Frac.le_refl _) (Frac.le_of_equiv hbb))
        (by rw [Frac.add_zero]; exact Frac.le_refl _))
  · exact Frac.le_trans (Frac.absDiff_triangle a b b')
      (Frac.le_trans (Frac.add_le_add (Frac.le_refl _) (Frac.le_of_equiv hbb'))
        (by rw [Frac.add_zero]; exact Frac.le_refl _))

/-- Sums respect `≈` pointwise. -/
theorem Frac.sum_congr {α : Type} {l : List α} {f g : α → Frac}
    (h : ∀ a ∈ l, f a ≈ g a) : Frac.sum (l.map f) ≈ Frac.sum (l.map g) := by
  induction l with
  | nil => exact Frac.equiv_refl _
  | cons x xs ih =>
      show Frac.add (f x) (Frac.sum (xs.map f)) ≈
        Frac.add (g x) (Frac.sum (xs.map g))
      exact Frac.add_congr (h x (List.mem_cons_self _ _))
        (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- `Dist.bind` is associative (as an equality of distributions). -/
theorem Dist.bind_assoc {α β γ : Type} (d : Dist α) (f : α → Dist β)
    (g : β → Dist γ) :
    Dist.bind (Dist.bind d f) g = Dist.bind d (fun a => Dist.bind (f a) g) := by
  simp only [Dist.bind]
  rw [List.bind_assoc]
  apply list_bind_congr
  intro (a, w) _
  simp only [List.bind_map, List.map_bind, List.map_map, Function.comp_def,
    Frac.mul_assoc]

/-- `Dist.pure` is a right unit for `Dist.bind` (as an equality). -/
theorem Dist.bind_pure_right {α : Type} (d : Dist α) :
    Dist.bind d Dist.pure = d := by
  induction d with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨a, w⟩ := p
      show (Dist.pure a).map (fun (b, w') => (b, Frac.mul w w')) ++
        Dist.bind rest Dist.pure = (a, w) :: rest
      simp [Dist.pure, Frac.mul_one, ih]

/-- Probability of a bind respects `≈` of the continuation's
    probabilities, pointwise on the support. -/
theorem Dist.prob_bind_congr {α β : Type} {d : Dist α} {f g : α → Dist β}
    {p : β → Bool}
    (h : ∀ a ∈ d.map Prod.fst, Dist.prob (f a) p ≈ Dist.prob (g a) p) :
    Dist.prob (Dist.bind d f) p ≈ Dist.prob (Dist.bind d g) p := by
  exact Frac.equiv_trans (Dist.prob_bind d f p)
    (Frac.equiv_trans
      (Frac.sum_congr (fun (a, w) ha =>
        Frac.mul_congr (Frac.equiv_refl _) (h a (List.mem_map_of_mem Prod.fst ha))))
      (Frac.equiv_symm (Dist.prob_bind d g p)))

/-- The weighted sum with a constant second factor is the constant
    times the total weight. -/
theorem Dist.sum_mul_prob_const {α : Type} (d : Dist α) (X : Frac) :
    Frac.sum (d.map fun (_, w) => Frac.mul w X) ≈
      Frac.mul X (Dist.totalWeight d) := by
  calc Frac.sum (d.map fun (_, w) => Frac.mul w X)
      = Frac.sum ((d.map Prod.snd).map (Frac.mul X)) := by
        congr 1
        rw [List.map_map]
        apply list_map_congr
        intro (a, w) _
        exact Frac.mul_comm _ _
    _ ≈ Frac.mul X (Frac.sum (d.map Prod.snd)) :=
        Frac.sum_map_mul _ _
    _ = Frac.mul X (Dist.totalWeight d) := by rw [Dist.totalWeight_eq_sum]

/-- Probability of a bind with a constant continuation: marginalising
    out a total-weight-1 distribution. -/
theorem Dist.prob_bind_const {α β : Type} {d : Dist α} {E : Dist β}
    {p : β → Bool} (hd : Dist.totalWeight d ≈ Frac.one) :
    Dist.prob (Dist.bind d fun _ => E) p ≈ Dist.prob E p := by
  exact Frac.equiv_trans (Dist.prob_bind d _ p)
    (Frac.equiv_trans (Dist.sum_mul_prob_const d (Dist.prob E p))
      (Frac.equiv_trans (Frac.mul_congr (Frac.equiv_refl _) hd)
        (Frac.equiv_of_eq (Frac.mul_one _))))

/-- `isRedex` agrees on low-equivalent terms: the redex test depends
    only on the term's head constructor (and, for `app`/`ret`, on
    `isValue` of a subterm, which low equivalence preserves). -/
theorem isRedex_agree {ell : Label} {t t' : Term}
    (h : termLowEquivC ell t t') : isRedex t = isRedex t' := by
  induction h with
  | var => rfl
  | lam _ _ => rfl
  | app h1 h2 _ _ =>
      cases h1 with
      | lam _ => exact termLowEquivC_isValue h2
      | _ => rfl
  | fix h _ =>
      cases h with
      | lam _ => rfl
      | _ => rfl
  | if_ h1 _ _ _ _ _ =>
      cases h1 with
      | val hv =>
          cases hv with
          | bool => rfl
          | _ => rfl
      | _ => rfl
  | ret h _ => exact termLowEquivC_isValue h
  | done _ _ => rfl
  | bind h1 _ _ _ =>
      cases h1 with
      | done _ => rfl
      | _ => rfl
  | label h1 h2 _ _ =>
      cases h1 with
      | labLit =>
          cases h2 with
          | val _ => rfl
          | _ => rfl
      | _ => rfl
  | labelOf h _ =>
      cases h with
      | val hv =>
          cases hv with
          | labeled _ _ => rfl
          | _ => rfl
      | _ => rfl
  | unlabel h _ =>
      cases h with
      | val hv =>
          cases hv with
          | labeled _ _ => rfl
          | _ => rfl
      | _ => rfl
  | getLabel => rfl
  | getClearance => rfl
  | lowerClearance h _ =>
      cases h with
      | labLit => rfl
      | _ => rfl
  | toLabeled h1 _ _ _ =>
      cases h1 with
      | labLit => rfl
      | _ => rfl
  | comp h _ =>
      cases h with
      | done _ => rfl
      | _ => rfl
  | store h1 h2 _ _ =>
      cases h1 with
      | val _ =>
          cases h2 with
          | val hv =>
              cases hv with
              | labeled _ _ => rfl
              | _ => rfl
          | _ => rfl
      | _ => rfl
  | fetch h1 h2 _ _ =>
      cases h1 with
      | val _ =>
          cases h2 with
          | val hv =>
              cases hv with
              | labeled _ _ => rfl
              | _ => rfl
          | _ => rfl
      | _ => rfl
  | labLit => rfl
  | joinOp h1 h2 _ _ =>
      cases h1 with
      | labLit =>
          cases h2 with
          | labLit => rfl
          | _ => rfl
      | _ => rfl
  | meetOp h1 h2 _ _ =>
      cases h1 with
      | labLit =>
          cases h2 with
          | labLit => rfl
          | _ => rfl
      | _ => rfl
  | val _ => rfl

/-- Agreement of redex-search outcomes: both stuck, or both found a
    redex in low-equivalent contexts with low-equivalent redex terms. -/
inductive RedexAgree (ell : Label) : Option (ECtx × Term) → Option (ECtx × Term) → Prop
  | none : RedexAgree ell none none
  | some {E E' : ECtx} {r r' : Term}
      (hE : ctxLowEquivC ell E E') (hr : termLowEquivC ell r r') :
      RedexAgree ell (some (E, r)) (some (E', r'))

/-- `RedexAgree` is preserved by mapping both sides through
    context-building functions that preserve the relation. -/
theorem RedexAgree_map {ell : Label} {o o' : Option (ECtx × Term)}
    {f g : ECtx × Term → ECtx × Term}
    (h : RedexAgree ell o o')
    (hf : ∀ E E' r r', ctxLowEquivC ell E E' → termLowEquivC ell r r' →
      RedexAgree ell (some (f (E, r))) (some (g (E', r')))) :
    RedexAgree ell (o.map f) (o'.map g) := by
  cases h with
  | none => exact .none
  | some hE hr => exact hf _ _ _ _ hE hr

/-- Single-subterm recursion step for `findRedexInner` agreement
    (`if_`, `bind`, `labelOf`, `unlabel`, `lowerClearance`,
    `toLabeled`, `comp`): the redex test agrees, so both sides take
    the same branch — a found redex (handled by `hf`) or a recursive
    search (handled by `ih`). -/
theorem RedexAgree_recurse_single {ell : Label} {t t' : Term}
    (h : termLowEquivC ell t t')
    (ih : RedexAgree ell (findRedexInner t) (findRedexInner t'))
    {f g : ECtx × Term → ECtx × Term}
    (hf : ∀ E E' r r', ctxLowEquivC ell E E' → termLowEquivC ell r r' →
      RedexAgree ell (some (f (E, r))) (some (g (E', r')))) :
    RedexAgree ell
      ((if isRedex t then some (.hole, t) else findRedexInner t).map f)
      ((if isRedex t' then some (.hole, t') else findRedexInner t').map g) := by
  have hRed : isRedex t = isRedex t' := isRedex_agree h
  rw [hRed]
  cases _hr : isRedex t' with
  | true =>
      simp only [if_true]
      exact hf .hole .hole t t' .hole h
  | false =>
      simp only [if_false]
      exact RedexAgree_map ih hf

/-- Two-subterm recursion step for `findRedexInner` agreement (`app`,
    `label`, `store`, `fetch`, `joinOp`, `meetOp`): the `isValue`
    branch agrees, and within each branch the redex test agrees, so
    both sides take the same branch — a found redex (handled by
    `hfR`/`hfL`) or a recursive search (handled by `ih2`/`ih1`). -/
theorem RedexAgree_recurse_double {ell : Label} {t1 t1' t2 t2' : Term}
    (h1 : termLowEquivC ell t1 t1') (h2 : termLowEquivC ell t2 t2')
    (ih1 : RedexAgree ell (findRedexInner t1) (findRedexInner t1'))
    (ih2 : RedexAgree ell (findRedexInner t2) (findRedexInner t2'))
    {fR gR fL gL : ECtx × Term → ECtx × Term}
    (hfR : ∀ E E' r r', ctxLowEquivC ell E E' → termLowEquivC ell r r' →
      RedexAgree ell (some (fR (E, r))) (some (gR (E', r'))))
    (hfL : ∀ E E' r r', ctxLowEquivC ell E E' → termLowEquivC ell r r' →
      RedexAgree ell (some (fL (E, r))) (some (gL (E', r')))) :
    RedexAgree ell
      ((if isValue t1 then
          (if isRedex t2 then some (.hole, t2) else findRedexInner t2).map fR
        else
          (if isRedex t1 then some (.hole, t1) else findRedexInner t1).map fL))
      ((if isValue t1' then
          (if isRedex t2' then some (.hole, t2') else findRedexInner t2').map gR
        else
          (if isRedex t1' then some (.hole, t1') else findRedexInner t1').map gL)) := by
  have hVal : isValue t1 = isValue t1' := termLowEquivC_isValue h1
  have hRed1 : isRedex t1 = isRedex t1' := isRedex_agree h1
  have hRed2 : isRedex t2 = isRedex t2' := isRedex_agree h2
  rw [hVal]
  cases _hv : isValue t1' with
  | true =>
      simp only [if_true]
      rw [hRed2]
      cases _hr : isRedex t2' with
      | true =>
          simp only [if_true]
          exact hfR .hole .hole t2 t2' .hole h2
      | false =>
          simp only [if_false]
          exact RedexAgree_map ih2 hfR
  | false =>
      simp only [if_false]
      rw [hRed1]
      cases _hr : isRedex t1' with
      | true =>
          simp only [if_true]
          exact hfL .hole .hole t1 t1' .hole h1
      | false =>
          simp only [if_false]
          exact RedexAgree_map ih1 hfL

/-- `findRedexInner` agrees on low-equivalent terms: the search
    descends only into low-equivalent subterms, branching on
    `isValue`/`isRedex`, which agree, and builds the same context
    shape with low-equivalent stored terms. -/
theorem findRedexInner_agree {ell : Label} {t t' : Term}
    (h : termLowEquivC ell t t') :
    RedexAgree ell (findRedexInner t) (findRedexInner t') := by
  induction h with
  | var => exact .none
  | lam _ _ => exact .none
  | fix _ _ => exact .none
  | ret _ _ => exact .none
  | done _ _ => exact .none
  | getLabel => exact .none
  | getClearance => exact .none
  | labLit => exact .none
  | val _ => exact .none
  | app h1 h2 ih1 ih2 =>
      simp only [findRedexInner]
      exact RedexAgree_recurse_double h1 h2 ih1 ih2
        (fun E E' r r' hE hr => .some (.appR h1 hE) hr)
        (fun E E' r r' hE hr => .some (.appL hE h2) hr)
  | if_ h1 h2 h3 ih1 _ih2 _ih3 =>
      simp only [findRedexInner]
      exact RedexAgree_recurse_single h1 ih1
        (fun E E' r r' hE hr => .some (.ifC hE h2 h3) hr)
  | bind h1 h2 ih1 _ih2 =>
      simp only [findRedexInner]
      exact RedexAgree_recurse_single h1 ih1
        (fun E E' r r' hE hr => .some (.bindL hE h2) hr)
  | label h1 h2 ih1 ih2 =>
      simp only [findRedexInner]
      exact RedexAgree_recurse_double h1 h2 ih1 ih2
        (fun E E' r r' hE hr => .some (.labelR h1 hE) hr)
        (fun E E' r r' hE hr => .some (.labelL hE h2) hr)
  | labelOf h ih =>
      simp only [findRedexInner]
      exact RedexAgree_recurse_single h ih
        (fun E E' r r' hE hr => .some (.labelOfC hE) hr)
  | unlabel h ih =>
      simp only [findRedexInner]
      exact RedexAgree_recurse_single h ih
        (fun E E' r r' hE hr => .some (.unlabelC hE) hr)
  | lowerClearance h ih =>
      simp only [findRedexInner]
      exact RedexAgree_recurse_single h ih
        (fun E E' r r' hE hr => .some (.lowerClearanceC hE) hr)
  | toLabeled h1 h2 ih1 _ih2 =>
      simp only [findRedexInner]
      exact RedexAgree_recurse_single h1 ih1
        (fun E E' r r' hE hr => .some (.toLabeledL hE h2) hr)
  | comp h ih =>
      simp only [findRedexInner]
      exact RedexAgree_recurse_single h ih
        (fun E E' r r' hE hr => .some (.compC hE) hr)
  | store h1 h2 ih1 ih2 =>
      simp only [findRedexInner]
      exact RedexAgree_recurse_double h1 h2 ih1 ih2
        (fun E E' r r' hE hr => .some (.storeR h1 hE) hr)
        (fun E E' r r' hE hr => .some (.storeL hE h2) hr)
  | fetch h1 h2 ih1 ih2 =>
      simp only [findRedexInner]
      exact RedexAgree_recurse_double h1 h2 ih1 ih2
        (fun E E' r r' hE hr => .some (.fetchR h1 hE) hr)
        (fun E E' r r' hE hr => .some (.fetchL hE h2) hr)
  | joinOp h1 h2 ih1 ih2 =>
      simp only [findRedexInner]
      exact RedexAgree_recurse_double h1 h2 ih1 ih2
        (fun E E' r r' hE hr => .some (.joinR h1 hE) hr)
        (fun E E' r r' hE hr => .some (.joinL hE h2) hr)
  | meetOp h1 h2 ih1 ih2 =>
      simp only [findRedexInner]
      exact RedexAgree_recurse_double h1 h2 ih1 ih2
        (fun E E' r r' hE hr => .some (.meetR h1 hE) hr)
        (fun E E' r r' hE hr => .some (.meetL hE h2) hr)

/-- `findRedex` agrees on low-equivalent terms: same redex shape in
    low-equivalent contexts — the missing piece §19.1 named. The two
    runs' redex searches agree, so at each lock-step point they take
    the same kind of step. -/
theorem findRedex_agree {ell : Label} {t t' : Term}
    (h : termLowEquivC ell t t') :
    RedexAgree ell (findRedex t) (findRedex t') := by
  have hRed : isRedex t = isRedex t' := isRedex_agree h
  simp only [findRedex]
  rw [hRed]
  cases _hr : isRedex t' with
  | true =>
      simp only [if_true]
      exact .some .hole h
  | false =>
      simp only [if_false]
      exact findRedexInner_agree h

/-- Inverting a term low-equivalence whose left side is a store
    redex shape: the right side is a store redex shape with
    low-equivalent keys and labeled values. -/
theorem termLowEquivC_store_inv {ell : Label} {r1 : Term} {k : Val} {v : Val} {l1 : Label}
    (h : termLowEquivC ell (.store (.val k) (.val (.labeled v l1))) r1) :
    ∃ k' v', r1 = .store (.val k') (.val (.labeled v' l1)) ∧
      valLowEquivC ell k k' ∧ valLowEquivC ell (.labeled v l1) (.labeled v' l1) := by
  cases h with
  | store h1 h2 =>
      cases h1 with
      | val hv1 =>
          cases h2 with
          | val hv2 =>
              cases hv2 with
              | labeled hLow hType => exact ⟨_, _, rfl, hv1, .labeled hLow hType⟩

/-- Inverting a term low-equivalence whose left side is a fetch
    redex shape: the right side is a fetch redex shape with
    low-equivalent keys and labeled defaults. -/
theorem termLowEquivC_fetch_inv {ell : Label} {r1 : Term} {k : Val} {vd : Val} {ld : Label}
    (h : termLowEquivC ell (.fetch (.val k) (.val (.labeled vd ld))) r1) :
    ∃ k' vd', r1 = .fetch (.val k') (.val (.labeled vd' ld)) ∧
      valLowEquivC ell k k' ∧ valLowEquivC ell (.labeled vd ld) (.labeled vd' ld) := by
  cases h with
  | fetch h1 h2 =>
      cases h1 with
      | val hv1 =>
          cases h2 with
          | val hv2 =>
              cases hv2 with
              | labeled hLow hType => exact ⟨_, _, rfl, hv1, .labeled hLow hType⟩

/-- Left unit law for `Dist.bind`: binding a point mass just applies
    the continuation. (The file has `Dist.bind_pure_right` but no left
    unit law; this is the rewrite the §22 glue needs to eliminate the
    `do`-binds over the singleton keystore / adversary choice.) -/
theorem Dist.bind_pure_left {α β : Type} (a : α) (f : α → Dist β) :
    (Dist.pure a >>= f) = f a := by
  show Dist.bind (Dist.pure a) f = f a
  simp [Dist.bind, Dist.pure, Frac.one_mul]

/-- All compartment triples occurring in a term, in order — the
    analogue of `compLabels`, but carrying the full triple (saved
    current, saved clearance, target) that the reset rule restores,
    not just the saved current label. -/
def compTriples : Term → List (Label × Label × Label)
  | .var _ => []
  | .lam t => compTriples t
  | .app t1 t2 => compTriples t1 ++ compTriples t2
  | .fix t => compTriples t
  | .if_ t1 t2 t3 => compTriples t1 ++ compTriples t2 ++ compTriples t3
  | .ret t => compTriples t
  | .done t => compTriples t
  | .bind t1 t2 => compTriples t1 ++ compTriples t2
  | .label t1 t2 => compTriples t1 ++ compTriples t2
  | .labelOf t => compTriples t
  | .unlabel t => compTriples t
  | .lowerClearance t => compTriples t
  | .toLabeled t1 t2 => compTriples t1 ++ compTriples t2
  | .comp l1 l3 l2 t => (l1, l3, l2) :: compTriples t
  | .store t1 t2 => compTriples t1 ++ compTriples t2
  | .fetch t1 t2 => compTriples t1 ++ compTriples t2
  | .joinOp t1 t2 => compTriples t1 ++ compTriples t2
  | .meetOp t1 t2 => compTriples t1 ++ compTriples t2
  | _ => []

/-- Shifting a term does not change its compartment triples. -/
theorem compTriples_shift (c : Nat) (t : Term) :
    compTriples (Term.shift c t) = compTriples t := by
  induction t generalizing c with
  | var n => simp only [Term.shift, compTriples]; split <;> rfl
  | lam _t ih => exact ih (c + 1)
  | fix _t ih => exact ih c
  | app t1 t2 ih1 ih2 => simp [Term.shift, compTriples, ih1, ih2]
  | if_ t1 t2 t3 ih1 ih2 ih3 => simp [Term.shift, compTriples, ih1, ih2, ih3]
  | ret _t ih => exact ih c
  | done _t ih => exact ih c
  | bind t1 t2 ih1 ih2 => simp [Term.shift, compTriples, ih1, ih2]
  | label t1 t2 ih1 ih2 => simp [Term.shift, compTriples, ih1, ih2]
  | labelOf _t ih => exact ih c
  | unlabel _t ih => exact ih c
  | lowerClearance _t ih => exact ih c
  | toLabeled t1 t2 ih1 ih2 => simp [Term.shift, compTriples, ih1, ih2]
  | comp l1 _l3 _l2 t ih => simp [Term.shift, compTriples, ih]
  | store t1 t2 ih1 ih2 => simp [Term.shift, compTriples, ih1, ih2]
  | fetch t1 t2 ih1 ih2 => simp [Term.shift, compTriples, ih1, ih2]
  | joinOp t1 t2 ih1 ih2 => simp [Term.shift, compTriples, ih1, ih2]
  | meetOp t1 t2 ih1 ih2 => simp [Term.shift, compTriples, ih1, ih2]
  | getLabel => rfl
  | getClearance => rfl
  | labLit l => rfl
  | val v => rfl

/-- Substituting into a term introduces no new compartment triples:
    every triple of the result comes from the term or the substitute. -/
theorem compTriples_subst_mem (t : Term) (n : Nat) (s : Term)
    (x : Label × Label × Label) :
    x ∈ compTriples (Term.subst t n s) →
      x ∈ compTriples t ∨ x ∈ compTriples s := by
  induction t generalizing n s with
  | var m =>
      intro h
      by_cases hm : m = n
      · subst hm
        simp only [Term.subst, ↓reduceIte] at h
        exact Or.inr h
      · have h2 : Term.subst (.var m) n s = .var (m - 1) ∨
            Term.subst (.var m) n s = .var m := by
          simp only [Term.subst, hm, ↓reduceIte]
          by_cases hm2 : m > n
          · rw [if_pos hm2]; exact Or.inl rfl
          · rw [if_neg hm2]; exact Or.inr rfl
        rcases h2 with h2 | h2 <;> rw [h2] at h <;> simp [compTriples] at h
  | lam t ih =>
      intro h
      simp only [Term.subst, compTriples] at h
      rcases ih (n + 1) (Term.shift 0 s) h with h | h
      · exact Or.inl h
      · rw [compTriples_shift] at h; exact Or.inr h
  | fix t ih =>
      intro h
      simp only [Term.subst, compTriples] at h
      exact ih n s h
  | app t1 t2 ih1 ih2 =>
      intro h
      simp only [Term.subst, compTriples, List.mem_append] at h ⊢
      rcases h with h | h
      · rcases ih1 n s h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      · rcases ih2 n s h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | if_ t1 t2 t3 ih1 ih2 ih3 =>
      intro h
      simp only [Term.subst, compTriples, List.mem_append] at h ⊢
      rcases h with h | h
      · rcases h with h | h
        · rcases ih1 n s h with h | h
          · exact Or.inl (Or.inl (Or.inl h))
          · exact Or.inr h
        · rcases ih2 n s h with h | h
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inr h
      · rcases ih3 n s h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | ret t ih =>
      intro h
      simp only [Term.subst, compTriples] at h ⊢
      exact ih n s h
  | done t ih =>
      intro h
      simp only [Term.subst, compTriples] at h ⊢
      exact ih n s h
  | bind t1 t2 ih1 ih2 =>
      intro h
      simp only [Term.subst, compTriples, List.mem_append] at h ⊢
      rcases h with h | h
      · rcases ih1 n s h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      · rcases ih2 n s h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | label t1 t2 ih1 ih2 =>
      intro h
      simp only [Term.subst, compTriples, List.mem_append] at h ⊢
      rcases h with h | h
      · rcases ih1 n s h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      · rcases ih2 n s h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | labelOf t ih =>
      intro h
      simp only [Term.subst, compTriples] at h ⊢
      exact ih n s h
  | unlabel t ih =>
      intro h
      simp only [Term.subst, compTriples] at h ⊢
      exact ih n s h
  | lowerClearance t ih =>
      intro h
      simp only [Term.subst, compTriples] at h ⊢
      exact ih n s h
  | toLabeled t1 t2 ih1 ih2 =>
      intro h
      simp only [Term.subst, compTriples, List.mem_append] at h ⊢
      rcases h with h | h
      · rcases ih1 n s h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      · rcases ih2 n s h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | comp l1 l3 l2 t ih =>
      intro h
      simp only [Term.subst, compTriples, List.mem_cons] at h ⊢
      rcases h with h | h
      · rw [h]; exact Or.inl (Or.inl rfl)
      · rcases ih n s h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | store t1 t2 ih1 ih2 =>
      intro h
      simp only [Term.subst, compTriples, List.mem_append] at h ⊢
      rcases h with h | h
      · rcases ih1 n s h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      · rcases ih2 n s h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | fetch t1 t2 ih1 ih2 =>
      intro h
      simp only [Term.subst, compTriples, List.mem_append] at h ⊢
      rcases h with h | h
      · rcases ih1 n s h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      · rcases ih2 n s h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | joinOp t1 t2 ih1 ih2 =>
      intro h
      simp only [Term.subst, compTriples, List.mem_append] at h ⊢
      rcases h with h | h
      · rcases ih1 n s h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      · rcases ih2 n s h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | meetOp t1 t2 ih1 ih2 =>
      intro h
      simp only [Term.subst, compTriples, List.mem_append] at h ⊢
      rcases h with h | h
      · rcases ih1 n s h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      · rcases ih2 n s h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | getLabel => intro h; simp [compTriples] at h
  | getClearance => intro h; simp [compTriples] at h
  | labLit l => intro h; simp [compTriples] at h
  | val v => intro h; simp [compTriples] at h

/-- First-argument redex helpers: if the application of the redex
    rule fires, the active subterm is a value. -/

theorem isRedex_appL {t1 t2 : Term} (h : isRedex (.app t1 t2) = true) :
    isValue t1 = true := by
  cases t1 <;> simp_all [isRedex, isValue]

theorem isRedex_appR {t1 t2 : Term} (h : isRedex (.app t1 t2) = true) :
    isValue t2 = true := by
  cases t1 <;> simp_all [isRedex, isValue]

theorem isRedex_bind {t1 t2 : Term} (h : isRedex (.bind t1 t2) = true) :
    isValue t1 = true := by
  cases t1 <;> simp_all [isRedex, isValue]

theorem isRedex_labelL {t1 t2 : Term} (h : isRedex (.label t1 t2) = true) :
    isValue t1 = true := by
  cases t1 <;> simp_all [isRedex, isValue]

theorem isRedex_labelR {t1 t2 : Term} (h : isRedex (.label t1 t2) = true) :
    isValue t2 = true := by
  cases t2 <;> simp_all [isRedex, isValue]

theorem isRedex_if {c t2 t3 : Term} (h : isRedex (.if_ c t2 t3) = true) :
    isValue c = true := by
  cases c <;> simp_all [isRedex, isValue]

theorem isRedex_labelOf {t : Term} (h : isRedex (.labelOf t) = true) :
    isValue t = true := by
  cases t <;> simp_all [isRedex, isValue]

theorem isRedex_unlabel {t : Term} (h : isRedex (.unlabel t) = true) :
    isValue t = true := by
  cases t <;> simp_all [isRedex, isValue]

theorem isRedex_lowerClearance {t : Term} (h : isRedex (.lowerClearance t) = true) :
    isValue t = true := by
  cases t <;> simp_all [isRedex, isValue]

theorem isRedex_toLabeled {t1 t2 : Term} (h : isRedex (.toLabeled t1 t2) = true) :
    isValue t1 = true := by
  cases t1 <;> simp_all [isRedex, isValue]

theorem isRedex_comp {l1 l3 l2 : Label} {t : Term} (h : isRedex (.comp l1 l3 l2 t) = true) :
    isValue t = true := by
  cases t <;> simp_all [isRedex, isValue]

theorem isRedex_storeL {t1 t2 : Term} (h : isRedex (.store t1 t2) = true) :
    isValue t1 = true := by
  cases t1 <;> simp_all [isRedex, isValue]

theorem isRedex_storeR {t1 t2 : Term} (h : isRedex (.store t1 t2) = true) :
    isValue t2 = true := by
  cases t2 <;> simp_all [isRedex, isValue]

theorem isRedex_fetchL {t1 t2 : Term} (h : isRedex (.fetch t1 t2) = true) :
    isValue t1 = true := by
  cases t1 <;> simp_all [isRedex, isValue]

theorem isRedex_fetchR {t1 t2 : Term} (h : isRedex (.fetch t1 t2) = true) :
    isValue t2 = true := by
  cases t2 <;> simp_all [isRedex, isValue]

theorem isRedex_joinL {t1 t2 : Term} (h : isRedex (.joinOp t1 t2) = true) :
    isValue t1 = true := by
  cases t1 <;> simp_all [isRedex, isValue]

theorem isRedex_joinR {t1 t2 : Term} (h : isRedex (.joinOp t1 t2) = true) :
    isValue t2 = true := by
  cases t2 <;> simp_all [isRedex, isValue]

theorem isRedex_meetL {t1 t2 : Term} (h : isRedex (.meetOp t1 t2) = true) :
    isValue t1 = true := by
  cases t1 <;> simp_all [isRedex, isValue]

theorem isRedex_meetR {t1 t2 : Term} (h : isRedex (.meetOp t1 t2) = true) :
    isValue t2 = true := by
  cases t2 <;> simp_all [isRedex, isValue]

theorem isRedex_comp_not_done {l1 l3 l2 : Label} {t : Term}
    (h : ∀ v, t ≠ .done v) : isRedex (.comp l1 l3 l2 t) = false := by
  cases t <;> simp_all [isRedex]

/-- A redex is never a value, and plugging a redex into any context
    never produces a value: the plugged term's head is the redex's
    head (hole) or a frame constructor (non-hole), neither of which
    is a value. -/
theorem isValue_plug_of_isRedex {E : ECtx} {r : Term}
    (hr : isRedex r = true) : isValue (plug E r) = false := by
  cases E with
  | hole =>
      cases r with
      | var n => simp [isRedex] at hr
      | lam t => simp [isRedex] at hr
      | app t1 t2 =>
          cases t1 with
          | lam t1' => simp [plug, isValue]
          | _ => simp [isRedex] at hr
      | fix t =>
          cases t with
          | lam t' => simp [plug, isValue]
          | _ => simp [isRedex] at hr
      | if_ c t2 t3 =>
          cases c with
          | val v =>
              cases v with
              | bool b => simp [plug, isValue]
              | _ => simp [isRedex] at hr
          | _ => simp [isRedex] at hr
      | ret v => simp [plug, isValue]
      | bind t1 t2 =>
          cases t1 with
          | done v => simp [plug, isValue]
          | _ => simp [isRedex] at hr
      | label t1 t2 =>
          cases t1 with
          | labLit l =>
              cases t2 with
              | val v => simp [plug, isValue]
              | _ => simp [isRedex] at hr
          | _ => simp [isRedex] at hr
      | labelOf t =>
          cases t with
          | val v =>
              cases v with
              | labeled v' l => simp [plug, isValue]
              | _ => simp [isRedex] at hr
          | _ => simp [isRedex] at hr
      | unlabel t =>
          cases t with
          | val v =>
              cases v with
              | labeled v' l => simp [plug, isValue]
              | _ => simp [isRedex] at hr
          | _ => simp [isRedex] at hr
      | getLabel => simp [plug, isValue]
      | getClearance => simp [plug, isValue]
      | lowerClearance t =>
          cases t with
          | labLit l => simp [plug, isValue]
          | _ => simp [isRedex] at hr
      | toLabeled t1 t2 =>
          cases t1 with
          | labLit l => simp [plug, isValue]
          | _ => simp [isRedex] at hr
      | comp l1 l3 l2 t =>
          cases t with
          | done v => simp [plug, isValue]
          | _ => simp [isRedex] at hr
      | store t1 t2 =>
          cases t1 with
          | val k =>
              cases t2 with
              | val v =>
                  cases v with
                  | labeled v' l => simp [plug, isValue]
                  | _ => simp [isRedex] at hr
              | _ => simp [isRedex] at hr
          | _ => simp [isRedex] at hr
      | fetch t1 t2 =>
          cases t1 with
          | val k =>
              cases t2 with
              | val v =>
                  cases v with
                  | labeled v' l => simp [plug, isValue]
                  | _ => simp [isRedex] at hr
              | _ => simp [isRedex] at hr
          | _ => simp [isRedex] at hr
      | labLit l => simp [isRedex] at hr
      | joinOp t1 t2 =>
          cases t1 with
          | labLit l1 =>
              cases t2 with
              | labLit l2 => simp [plug, isValue]
              | _ => simp [isRedex] at hr
          | _ => simp [isRedex] at hr
      | meetOp t1 t2 =>
          cases t1 with
          | labLit l1 =>
              cases t2 with
              | labLit l2 => simp [plug, isValue]
              | _ => simp [isRedex] at hr
          | _ => simp [isRedex] at hr
      | val v => simp [isRedex] at hr
      | done v => simp [isRedex] at hr
  | appL E t2 => simp [plug, isValue]
  | appR v E => simp [plug, isValue]
  | ifC E t2 t3 => simp [plug, isValue]
  | bindL E t2 => simp [plug, isValue]
  | labelL E t2 => simp [plug, isValue]
  | labelR v E => simp [plug, isValue]
  | labelOfC E => simp [plug, isValue]
  | unlabelC E => simp [plug, isValue]
  | lowerClearanceC E => simp [plug, isValue]
  | toLabeledL E t2 => simp [plug, isValue]
  | compC l1 l3 l2 E => simp [plug, isValue]
  | storeL E t2 => simp [plug, isValue]
  | storeR v E => simp [plug, isValue]
  | fetchL E t2 => simp [plug, isValue]
  | fetchR v E => simp [plug, isValue]
  | joinL E t2 => simp [plug, isValue]
  | joinR v E => simp [plug, isValue]
  | meetL E t2 => simp [plug, isValue]
  | meetR v E => simp [plug, isValue]

/-- Plugging a redex into an ok context: `findRedex` finds exactly
    that redex at that context. The outer term is never itself a
    redex (shape lemmas + `isValue_plug_of_isRedex`), and the
    `isValue` gates all go toward the hole. -/
theorem findRedex_plug_redex {E : ECtx} {r : Term}
    (hr : isRedex r = true) (hOk : E.ok = true) :
    findRedex (plug E r) = some (E, r) := by
  induction E with
  | hole =>
      simp only [plug, findRedex, hr, if_true]
  | appL E t2 ih =>
      have hOkE : E.ok = true := by simpa [ECtx.ok] using hOk
      have hNotRed : isRedex (.app (plug E r) t2) = false := by
        by_cases h : isRedex (.app (plug E r) t2) = true
        · exact absurd (isRedex_appL h) (by simp [isValue_plug_of_isRedex hr])
        · exact Bool.eq_false_iff.mpr h
      have hVal : isValue (plug E r) = false := isValue_plug_of_isRedex hr
      have hOuter : findRedex (.app (plug E r) t2) = findRedexInner (.app (plug E r) t2) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.app (plug E r) t2) =
          (findRedex (plug E r)).map fun (E', r') => (.appL E' t2, r') := by
        simp only [findRedexInner, hVal, if_false]
        rfl
      show findRedex (.app (plug E r) t2) = some (.appL E t2, r)
      rw [hOuter, hInner, ih hOkE]
      rfl
  | appR v E ih =>
      have hOkE : E.ok = true := by
        have h := hOk
        simp only [ECtx.ok, Bool.and_eq_true_iff] at h
        exact h.2
      have hv : isValue v = true := by
        have h := hOk
        simp only [ECtx.ok, Bool.and_eq_true_iff] at h
        exact h.1
      have hNotRed : isRedex (.app v (plug E r)) = false := by
        by_cases h : isRedex (.app v (plug E r)) = true
        · exact absurd (isRedex_appR h) (by simp [isValue_plug_of_isRedex hr])
        · exact Bool.eq_false_iff.mpr h
      have hOuter : findRedex (.app v (plug E r)) = findRedexInner (.app v (plug E r)) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.app v (plug E r)) =
          (findRedex (plug E r)).map fun (E', r') => (.appR v E', r') := by
        simp only [findRedexInner, hv, if_true]
        rfl
      show findRedex (.app v (plug E r)) = some (.appR v E, r)
      rw [hOuter, hInner, ih hOkE]
      rfl
  | ifC E t2 t3 ih =>
      have hOkE : E.ok = true := by simpa [ECtx.ok] using hOk
      have hNotRed : isRedex (.if_ (plug E r) t2 t3) = false := by
        by_cases h : isRedex (.if_ (plug E r) t2 t3) = true
        · exact absurd (isRedex_if h) (by simp [isValue_plug_of_isRedex hr])
        · exact Bool.eq_false_iff.mpr h
      have hOuter : findRedex (.if_ (plug E r) t2 t3) = findRedexInner (.if_ (plug E r) t2 t3) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.if_ (plug E r) t2 t3) =
          (findRedex (plug E r)).map fun (E', r') => (.ifC E' t2 t3, r') := by
        simp only [findRedexInner]
        rfl
      show findRedex (.if_ (plug E r) t2 t3) = some (.ifC E t2 t3, r)
      rw [hOuter, hInner, ih hOkE]
      rfl
  | bindL E t2 ih =>
      have hOkE : E.ok = true := by simpa [ECtx.ok] using hOk
      have hNotRed : isRedex (.bind (plug E r) t2) = false := by
        by_cases h : isRedex (.bind (plug E r) t2) = true
        · exact absurd (isRedex_bind h) (by simp [isValue_plug_of_isRedex hr])
        · exact Bool.eq_false_iff.mpr h
      have hOuter : findRedex (.bind (plug E r) t2) = findRedexInner (.bind (plug E r) t2) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.bind (plug E r) t2) =
          (findRedex (plug E r)).map fun (E', r') => (.bindL E' t2, r') := by
        simp only [findRedexInner]
        rfl
      show findRedex (.bind (plug E r) t2) = some (.bindL E t2, r)
      rw [hOuter, hInner, ih hOkE]
      rfl
  | labelL E t2 ih =>
      have hOkE : E.ok = true := by simpa [ECtx.ok] using hOk
      have hNotRed : isRedex (.label (plug E r) t2) = false := by
        by_cases h : isRedex (.label (plug E r) t2) = true
        · exact absurd (isRedex_labelL h) (by simp [isValue_plug_of_isRedex hr])
        · exact Bool.eq_false_iff.mpr h
      have hVal : isValue (plug E r) = false := isValue_plug_of_isRedex hr
      have hOuter : findRedex (.label (plug E r) t2) = findRedexInner (.label (plug E r) t2) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.label (plug E r) t2) =
          (findRedex (plug E r)).map fun (E', r') => (.labelL E' t2, r') := by
        simp only [findRedexInner, hVal, if_false]
        rfl
      show findRedex (.label (plug E r) t2) = some (.labelL E t2, r)
      rw [hOuter, hInner, ih hOkE]
      rfl
  | labelR v E ih =>
      have hOkE : E.ok = true := by
        have h := hOk
        simp only [ECtx.ok, Bool.and_eq_true_iff] at h
        exact h.2
      have hv : isValue v = true := by
        have h := hOk
        simp only [ECtx.ok, Bool.and_eq_true_iff] at h
        exact h.1
      have hNotRed : isRedex (.label v (plug E r)) = false := by
        by_cases h : isRedex (.label v (plug E r)) = true
        · exact absurd (isRedex_labelR h) (by simp [isValue_plug_of_isRedex hr])
        · exact Bool.eq_false_iff.mpr h
      have hOuter : findRedex (.label v (plug E r)) = findRedexInner (.label v (plug E r)) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.label v (plug E r)) =
          (findRedex (plug E r)).map fun (E', r') => (.labelR v E', r') := by
        simp only [findRedexInner, hv, if_true]
        rfl
      show findRedex (.label v (plug E r)) = some (.labelR v E, r)
      rw [hOuter, hInner, ih hOkE]
      rfl
  | labelOfC E ih =>
      have hOkE : E.ok = true := by simpa [ECtx.ok] using hOk
      have hNotRed : isRedex (.labelOf (plug E r)) = false := by
        by_cases h : isRedex (.labelOf (plug E r)) = true
        · exact absurd (isRedex_labelOf h) (by simp [isValue_plug_of_isRedex hr])
        · exact Bool.eq_false_iff.mpr h
      have hOuter : findRedex (.labelOf (plug E r)) = findRedexInner (.labelOf (plug E r)) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.labelOf (plug E r)) =
          (findRedex (plug E r)).map fun (E', r') => (.labelOfC E', r') := by
        simp only [findRedexInner]
        rfl
      show findRedex (.labelOf (plug E r)) = some (.labelOfC E, r)
      rw [hOuter, hInner, ih hOkE]
      rfl
  | unlabelC E ih =>
      have hOkE : E.ok = true := by simpa [ECtx.ok] using hOk
      have hNotRed : isRedex (.unlabel (plug E r)) = false := by
        by_cases h : isRedex (.unlabel (plug E r)) = true
        · exact absurd (isRedex_unlabel h) (by simp [isValue_plug_of_isRedex hr])
        · exact Bool.eq_false_iff.mpr h
      have hOuter : findRedex (.unlabel (plug E r)) = findRedexInner (.unlabel (plug E r)) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.unlabel (plug E r)) =
          (findRedex (plug E r)).map fun (E', r') => (.unlabelC E', r') := by
        simp only [findRedexInner]
        rfl
      show findRedex (.unlabel (plug E r)) = some (.unlabelC E, r)
      rw [hOuter, hInner, ih hOkE]
      rfl
  | lowerClearanceC E ih =>
      have hOkE : E.ok = true := by simpa [ECtx.ok] using hOk
      have hNotRed : isRedex (.lowerClearance (plug E r)) = false := by
        by_cases h : isRedex (.lowerClearance (plug E r)) = true
        · exact absurd (isRedex_lowerClearance h) (by simp [isValue_plug_of_isRedex hr])
        · exact Bool.eq_false_iff.mpr h
      have hOuter : findRedex (.lowerClearance (plug E r)) = findRedexInner (.lowerClearance (plug E r)) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.lowerClearance (plug E r)) =
          (findRedex (plug E r)).map fun (E', r') => (.lowerClearanceC E', r') := by
        simp only [findRedexInner]
        rfl
      show findRedex (.lowerClearance (plug E r)) = some (.lowerClearanceC E, r)
      rw [hOuter, hInner, ih hOkE]
      rfl
  | toLabeledL E t2 ih =>
      have hOkE : E.ok = true := by simpa [ECtx.ok] using hOk
      have hNotRed : isRedex (.toLabeled (plug E r) t2) = false := by
        by_cases h : isRedex (.toLabeled (plug E r) t2) = true
        · exact absurd (isRedex_toLabeled h) (by simp [isValue_plug_of_isRedex hr])
        · exact Bool.eq_false_iff.mpr h
      have hOuter : findRedex (.toLabeled (plug E r) t2) = findRedexInner (.toLabeled (plug E r) t2) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.toLabeled (plug E r) t2) =
          (findRedex (plug E r)).map fun (E', r') => (.toLabeledL E' t2, r') := by
        simp only [findRedexInner]
        rfl
      show findRedex (.toLabeled (plug E r) t2) = some (.toLabeledL E t2, r)
      rw [hOuter, hInner, ih hOkE]
      rfl
  | compC l1 l3 l2 E ih =>
      have hOkE : E.ok = true := by simpa [ECtx.ok] using hOk
      have hNotRed : isRedex (.comp l1 l3 l2 (plug E r)) = false := by
        by_cases h : isRedex (.comp l1 l3 l2 (plug E r)) = true
        · exact absurd (isRedex_comp h) (by simp [isValue_plug_of_isRedex hr])
        · exact Bool.eq_false_iff.mpr h
      have hOuter : findRedex (.comp l1 l3 l2 (plug E r)) = findRedexInner (.comp l1 l3 l2 (plug E r)) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.comp l1 l3 l2 (plug E r)) =
          (findRedex (plug E r)).map fun (E', r') => (.compC l1 l3 l2 E', r') := by
        simp only [findRedexInner]
        rfl
      show findRedex (.comp l1 l3 l2 (plug E r)) = some (.compC l1 l3 l2 E, r)
      rw [hOuter, hInner, ih hOkE]
      rfl
  | storeL E t2 ih =>
      have hOkE : E.ok = true := by simpa [ECtx.ok] using hOk
      have hNotRed : isRedex (.store (plug E r) t2) = false := by
        by_cases h : isRedex (.store (plug E r) t2) = true
        · exact absurd (isRedex_storeL h) (by simp [isValue_plug_of_isRedex hr])
        · exact Bool.eq_false_iff.mpr h
      have hVal : isValue (plug E r) = false := isValue_plug_of_isRedex hr
      have hOuter : findRedex (.store (plug E r) t2) = findRedexInner (.store (plug E r) t2) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.store (plug E r) t2) =
          (findRedex (plug E r)).map fun (E', r') => (.storeL E' t2, r') := by
        simp only [findRedexInner, hVal, if_false]
        rfl
      show findRedex (.store (plug E r) t2) = some (.storeL E t2, r)
      rw [hOuter, hInner, ih hOkE]
      rfl
  | storeR v E ih =>
      have hOkE : E.ok = true := by
        have h := hOk
        simp only [ECtx.ok, Bool.and_eq_true_iff] at h
        exact h.2
      have hv : isValue v = true := by
        have h := hOk
        simp only [ECtx.ok, Bool.and_eq_true_iff] at h
        exact h.1
      have hNotRed : isRedex (.store v (plug E r)) = false := by
        by_cases h : isRedex (.store v (plug E r)) = true
        · exact absurd (isRedex_storeR h) (by simp [isValue_plug_of_isRedex hr])
        · exact Bool.eq_false_iff.mpr h
      have hOuter : findRedex (.store v (plug E r)) = findRedexInner (.store v (plug E r)) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.store v (plug E r)) =
          (findRedex (plug E r)).map fun (E', r') => (.storeR v E', r') := by
        simp only [findRedexInner, hv, if_true]
        rfl
      show findRedex (.store v (plug E r)) = some (.storeR v E, r)
      rw [hOuter, hInner, ih hOkE]
      rfl
  | fetchL E t2 ih =>
      have hOkE : E.ok = true := by simpa [ECtx.ok] using hOk
      have hNotRed : isRedex (.fetch (plug E r) t2) = false := by
        by_cases h : isRedex (.fetch (plug E r) t2) = true
        · exact absurd (isRedex_fetchL h) (by simp [isValue_plug_of_isRedex hr])
        · exact Bool.eq_false_iff.mpr h
      have hVal : isValue (plug E r) = false := isValue_plug_of_isRedex hr
      have hOuter : findRedex (.fetch (plug E r) t2) = findRedexInner (.fetch (plug E r) t2) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.fetch (plug E r) t2) =
          (findRedex (plug E r)).map fun (E', r') => (.fetchL E' t2, r') := by
        simp only [findRedexInner, hVal, if_false]
        rfl
      show findRedex (.fetch (plug E r) t2) = some (.fetchL E t2, r)
      rw [hOuter, hInner, ih hOkE]
      rfl
  | fetchR v E ih =>
      have hOkE : E.ok = true := by
        have h := hOk
        simp only [ECtx.ok, Bool.and_eq_true_iff] at h
        exact h.2
      have hv : isValue v = true := by
        have h := hOk
        simp only [ECtx.ok, Bool.and_eq_true_iff] at h
        exact h.1
      have hNotRed : isRedex (.fetch v (plug E r)) = false := by
        by_cases h : isRedex (.fetch v (plug E r)) = true
        · exact absurd (isRedex_fetchR h) (by simp [isValue_plug_of_isRedex hr])
        · exact Bool.eq_false_iff.mpr h
      have hOuter : findRedex (.fetch v (plug E r)) = findRedexInner (.fetch v (plug E r)) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.fetch v (plug E r)) =
          (findRedex (plug E r)).map fun (E', r') => (.fetchR v E', r') := by
        simp only [findRedexInner, hv, if_true]
        rfl
      show findRedex (.fetch v (plug E r)) = some (.fetchR v E, r)
      rw [hOuter, hInner, ih hOkE]
      rfl
  | joinL E t2 ih =>
      have hOkE : E.ok = true := by simpa [ECtx.ok] using hOk
      have hNotRed : isRedex (.joinOp (plug E r) t2) = false := by
        by_cases h : isRedex (.joinOp (plug E r) t2) = true
        · exact absurd (isRedex_joinL h) (by simp [isValue_plug_of_isRedex hr])
        · exact Bool.eq_false_iff.mpr h
      have hVal : isValue (plug E r) = false := isValue_plug_of_isRedex hr
      have hOuter : findRedex (.joinOp (plug E r) t2) = findRedexInner (.joinOp (plug E r) t2) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.joinOp (plug E r) t2) =
          (findRedex (plug E r)).map fun (E', r') => (.joinL E' t2, r') := by
        simp only [findRedexInner, hVal, if_false]
        rfl
      show findRedex (.joinOp (plug E r) t2) = some (.joinL E t2, r)
      rw [hOuter, hInner, ih hOkE]
      rfl
  | joinR v E ih =>
      have hOkE : E.ok = true := by
        have h := hOk
        simp only [ECtx.ok, Bool.and_eq_true_iff] at h
        exact h.2
      have hv : isValue v = true := by
        have h := hOk
        simp only [ECtx.ok, Bool.and_eq_true_iff] at h
        exact h.1
      have hNotRed : isRedex (.joinOp v (plug E r)) = false := by
        by_cases h : isRedex (.joinOp v (plug E r)) = true
        · exact absurd (isRedex_joinR h) (by simp [isValue_plug_of_isRedex hr])
        · exact Bool.eq_false_iff.mpr h
      have hOuter : findRedex (.joinOp v (plug E r)) = findRedexInner (.joinOp v (plug E r)) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.joinOp v (plug E r)) =
          (findRedex (plug E r)).map fun (E', r') => (.joinR v E', r') := by
        simp only [findRedexInner, hv, if_true]
        rfl
      show findRedex (.joinOp v (plug E r)) = some (.joinR v E, r)
      rw [hOuter, hInner, ih hOkE]
      rfl
  | meetL E t2 ih =>
      have hOkE : E.ok = true := by simpa [ECtx.ok] using hOk
      have hNotRed : isRedex (.meetOp (plug E r) t2) = false := by
        by_cases h : isRedex (.meetOp (plug E r) t2) = true
        · exact absurd (isRedex_meetL h) (by simp [isValue_plug_of_isRedex hr])
        · exact Bool.eq_false_iff.mpr h
      have hVal : isValue (plug E r) = false := isValue_plug_of_isRedex hr
      have hOuter : findRedex (.meetOp (plug E r) t2) = findRedexInner (.meetOp (plug E r) t2) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.meetOp (plug E r) t2) =
          (findRedex (plug E r)).map fun (E', r') => (.meetL E' t2, r') := by
        simp only [findRedexInner, hVal, if_false]
        rfl
      show findRedex (.meetOp (plug E r) t2) = some (.meetL E t2, r)
      rw [hOuter, hInner, ih hOkE]
      rfl
  | meetR v E ih =>
      have hOkE : E.ok = true := by
        have h := hOk
        simp only [ECtx.ok, Bool.and_eq_true_iff] at h
        exact h.2
      have hv : isValue v = true := by
        have h := hOk
        simp only [ECtx.ok, Bool.and_eq_true_iff] at h
        exact h.1
      have hNotRed : isRedex (.meetOp v (plug E r)) = false := by
        by_cases h : isRedex (.meetOp v (plug E r)) = true
        · exact absurd (isRedex_meetR h) (by simp [isValue_plug_of_isRedex hr])
        · exact Bool.eq_false_iff.mpr h
      have hOuter : findRedex (.meetOp v (plug E r)) = findRedexInner (.meetOp v (plug E r)) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.meetOp v (plug E r)) =
          (findRedex (plug E r)).map fun (E', r') => (.meetR v E', r') := by
        simp only [findRedexInner, hv, if_true]
        rfl
      show findRedex (.meetOp v (plug E r)) = some (.meetR v E, r)
      rw [hOuter, hInner, ih hOkE]
      rfl

/-- Plugging a non-value into any context never produces a value. -/
theorem isValue_plug_of_not_value {E : ECtx} {r : Term}
    (h : isValue r = false) : isValue (plug E r) = false := by
  cases E with
  | hole => simpa [plug] using h
  | appL E t2 => simp [plug, isValue]
  | appR v E => simp [plug, isValue]
  | ifC E t2 t3 => simp [plug, isValue]
  | bindL E t2 => simp [plug, isValue]
  | labelL E t2 => simp [plug, isValue]
  | labelR v E => simp [plug, isValue]
  | labelOfC E => simp [plug, isValue]
  | unlabelC E => simp [plug, isValue]
  | lowerClearanceC E => simp [plug, isValue]
  | toLabeledL E t2 => simp [plug, isValue]
  | compC l1 l3 l2 E => simp [plug, isValue]
  | storeL E t2 => simp [plug, isValue]
  | storeR v E => simp [plug, isValue]
  | fetchL E t2 => simp [plug, isValue]
  | fetchR v E => simp [plug, isValue]
  | joinL E t2 => simp [plug, isValue]
  | joinR v E => simp [plug, isValue]
  | meetL E t2 => simp [plug, isValue]
  | meetR v E => simp [plug, isValue]

/-- Plugging a non-value into an ok context: `findRedex` descends
    through the context to the redex inside the plugged term (if
    any), at the composed context. No frame-level redex can form,
    since the plugged term is not a value. (When the plugged term
    itself is a redex, this agrees with `findRedex_plug_redex`.) -/
theorem findRedex_plug_nonvalue {E : ECtx} {r : Term}
    (hVal : isValue r = false) (hOk : E.ok = true) :
    findRedex (plug E r) =
      (findRedex r).map fun (E', r') => (ECtx.comp E E', r') := by
  induction E with
  | hole =>
      simp only [plug, ECtx.comp]
      simp
  | appL E t2 ih =>
      have hOkE : E.ok = true := by simpa [ECtx.ok] using hOk
      have hNotRed : isRedex (.app (plug E r) t2) = false := by
        by_cases h : isRedex (.app (plug E r) t2) = true
        · exact absurd (isRedex_appL h) (by simp [isValue_plug_of_not_value hVal])
        · exact Bool.eq_false_iff.mpr h
      have hValP : isValue (plug E r) = false := isValue_plug_of_not_value hVal
      have hOuter : findRedex (.app (plug E r) t2) = findRedexInner (.app (plug E r) t2) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.app (plug E r) t2) =
          (findRedex (plug E r)).map fun (E', r') => (.appL E' t2, r') := by
        simp only [findRedexInner, hValP, if_false]
        rfl
      show findRedex (.app (plug E r) t2) =
        (findRedex r).map fun (E', r') => (ECtx.comp (.appL E t2) E', r')
      rw [hOuter, hInner, ih hOkE, Option.map_map]
      rfl
  | appR v E ih =>
      have hOkE : E.ok = true := by
        have h := hOk
        simp only [ECtx.ok, Bool.and_eq_true_iff] at h
        exact h.2
      have hv : isValue v = true := by
        have h := hOk
        simp only [ECtx.ok, Bool.and_eq_true_iff] at h
        exact h.1
      have hNotRed : isRedex (.app v (plug E r)) = false := by
        by_cases h : isRedex (.app v (plug E r)) = true
        · exact absurd (isRedex_appR h) (by simp [isValue_plug_of_not_value hVal])
        · exact Bool.eq_false_iff.mpr h
      have hOuter : findRedex (.app v (plug E r)) = findRedexInner (.app v (plug E r)) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.app v (plug E r)) =
          (findRedex (plug E r)).map fun (E', r') => (.appR v E', r') := by
        simp only [findRedexInner, hv, if_true]
        rfl
      show findRedex (.app v (plug E r)) =
        (findRedex r).map fun (E', r') => (ECtx.comp (.appR v E) E', r')
      rw [hOuter, hInner, ih hOkE, Option.map_map]
      rfl
  | ifC E t2 t3 ih =>
      have hOkE : E.ok = true := by simpa [ECtx.ok] using hOk
      have hNotRed : isRedex (.if_ (plug E r) t2 t3) = false := by
        by_cases h : isRedex (.if_ (plug E r) t2 t3) = true
        · exact absurd (isRedex_if h) (by simp [isValue_plug_of_not_value hVal])
        · exact Bool.eq_false_iff.mpr h
      have hOuter : findRedex (.if_ (plug E r) t2 t3) = findRedexInner (.if_ (plug E r) t2 t3) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.if_ (plug E r) t2 t3) =
          (findRedex (plug E r)).map fun (E', r') => (.ifC E' t2 t3, r') := by
        simp only [findRedexInner]
        rfl
      show findRedex (.if_ (plug E r) t2 t3) =
        (findRedex r).map fun (E', r') => (ECtx.comp (.ifC E t2 t3) E', r')
      rw [hOuter, hInner, ih hOkE, Option.map_map]
      rfl
  | bindL E t2 ih =>
      have hOkE : E.ok = true := by simpa [ECtx.ok] using hOk
      have hNotRed : isRedex (.bind (plug E r) t2) = false := by
        by_cases h : isRedex (.bind (plug E r) t2) = true
        · exact absurd (isRedex_bind h) (by simp [isValue_plug_of_not_value hVal])
        · exact Bool.eq_false_iff.mpr h
      have hOuter : findRedex (.bind (plug E r) t2) = findRedexInner (.bind (plug E r) t2) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.bind (plug E r) t2) =
          (findRedex (plug E r)).map fun (E', r') => (.bindL E' t2, r') := by
        simp only [findRedexInner]
        rfl
      show findRedex (.bind (plug E r) t2) =
        (findRedex r).map fun (E', r') => (ECtx.comp (.bindL E t2) E', r')
      rw [hOuter, hInner, ih hOkE, Option.map_map]
      rfl
  | labelL E t2 ih =>
      have hOkE : E.ok = true := by simpa [ECtx.ok] using hOk
      have hNotRed : isRedex (.label (plug E r) t2) = false := by
        by_cases h : isRedex (.label (plug E r) t2) = true
        · exact absurd (isRedex_labelL h) (by simp [isValue_plug_of_not_value hVal])
        · exact Bool.eq_false_iff.mpr h
      have hValP : isValue (plug E r) = false := isValue_plug_of_not_value hVal
      have hOuter : findRedex (.label (plug E r) t2) = findRedexInner (.label (plug E r) t2) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.label (plug E r) t2) =
          (findRedex (plug E r)).map fun (E', r') => (.labelL E' t2, r') := by
        simp only [findRedexInner, hValP, if_false]
        rfl
      show findRedex (.label (plug E r) t2) =
        (findRedex r).map fun (E', r') => (ECtx.comp (.labelL E t2) E', r')
      rw [hOuter, hInner, ih hOkE, Option.map_map]
      rfl
  | labelR v E ih =>
      have hOkE : E.ok = true := by
        have h := hOk
        simp only [ECtx.ok, Bool.and_eq_true_iff] at h
        exact h.2
      have hv : isValue v = true := by
        have h := hOk
        simp only [ECtx.ok, Bool.and_eq_true_iff] at h
        exact h.1
      have hNotRed : isRedex (.label v (plug E r)) = false := by
        by_cases h : isRedex (.label v (plug E r)) = true
        · exact absurd (isRedex_labelR h) (by simp [isValue_plug_of_not_value hVal])
        · exact Bool.eq_false_iff.mpr h
      have hOuter : findRedex (.label v (plug E r)) = findRedexInner (.label v (plug E r)) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.label v (plug E r)) =
          (findRedex (plug E r)).map fun (E', r') => (.labelR v E', r') := by
        simp only [findRedexInner, hv, if_true]
        rfl
      show findRedex (.label v (plug E r)) =
        (findRedex r).map fun (E', r') => (ECtx.comp (.labelR v E) E', r')
      rw [hOuter, hInner, ih hOkE, Option.map_map]
      rfl
  | labelOfC E ih =>
      have hOkE : E.ok = true := by simpa [ECtx.ok] using hOk
      have hNotRed : isRedex (.labelOf (plug E r)) = false := by
        by_cases h : isRedex (.labelOf (plug E r)) = true
        · exact absurd (isRedex_labelOf h) (by simp [isValue_plug_of_not_value hVal])
        · exact Bool.eq_false_iff.mpr h
      have hOuter : findRedex (.labelOf (plug E r)) = findRedexInner (.labelOf (plug E r)) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.labelOf (plug E r)) =
          (findRedex (plug E r)).map fun (E', r') => (.labelOfC E', r') := by
        simp only [findRedexInner]
        rfl
      show findRedex (.labelOf (plug E r)) =
        (findRedex r).map fun (E', r') => (ECtx.comp (.labelOfC E) E', r')
      rw [hOuter, hInner, ih hOkE, Option.map_map]
      rfl
  | unlabelC E ih =>
      have hOkE : E.ok = true := by simpa [ECtx.ok] using hOk
      have hNotRed : isRedex (.unlabel (plug E r)) = false := by
        by_cases h : isRedex (.unlabel (plug E r)) = true
        · exact absurd (isRedex_unlabel h) (by simp [isValue_plug_of_not_value hVal])
        · exact Bool.eq_false_iff.mpr h
      have hOuter : findRedex (.unlabel (plug E r)) = findRedexInner (.unlabel (plug E r)) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.unlabel (plug E r)) =
          (findRedex (plug E r)).map fun (E', r') => (.unlabelC E', r') := by
        simp only [findRedexInner]
        rfl
      show findRedex (.unlabel (plug E r)) =
        (findRedex r).map fun (E', r') => (ECtx.comp (.unlabelC E) E', r')
      rw [hOuter, hInner, ih hOkE, Option.map_map]
      rfl
  | lowerClearanceC E ih =>
      have hOkE : E.ok = true := by simpa [ECtx.ok] using hOk
      have hNotRed : isRedex (.lowerClearance (plug E r)) = false := by
        by_cases h : isRedex (.lowerClearance (plug E r)) = true
        · exact absurd (isRedex_lowerClearance h) (by simp [isValue_plug_of_not_value hVal])
        · exact Bool.eq_false_iff.mpr h
      have hOuter : findRedex (.lowerClearance (plug E r)) = findRedexInner (.lowerClearance (plug E r)) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.lowerClearance (plug E r)) =
          (findRedex (plug E r)).map fun (E', r') => (.lowerClearanceC E', r') := by
        simp only [findRedexInner]
        rfl
      show findRedex (.lowerClearance (plug E r)) =
        (findRedex r).map fun (E', r') => (ECtx.comp (.lowerClearanceC E) E', r')
      rw [hOuter, hInner, ih hOkE, Option.map_map]
      rfl
  | toLabeledL E t2 ih =>
      have hOkE : E.ok = true := by simpa [ECtx.ok] using hOk
      have hNotRed : isRedex (.toLabeled (plug E r) t2) = false := by
        by_cases h : isRedex (.toLabeled (plug E r) t2) = true
        · exact absurd (isRedex_toLabeled h) (by simp [isValue_plug_of_not_value hVal])
        · exact Bool.eq_false_iff.mpr h
      have hOuter : findRedex (.toLabeled (plug E r) t2) = findRedexInner (.toLabeled (plug E r) t2) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.toLabeled (plug E r) t2) =
          (findRedex (plug E r)).map fun (E', r') => (.toLabeledL E' t2, r') := by
        simp only [findRedexInner]
        rfl
      show findRedex (.toLabeled (plug E r) t2) =
        (findRedex r).map fun (E', r') => (ECtx.comp (.toLabeledL E t2) E', r')
      rw [hOuter, hInner, ih hOkE, Option.map_map]
      rfl
  | compC l1 l3 l2 E ih =>
      have hOkE : E.ok = true := by simpa [ECtx.ok] using hOk
      have hNotRed : isRedex (.comp l1 l3 l2 (plug E r)) = false := by
        by_cases h : isRedex (.comp l1 l3 l2 (plug E r)) = true
        · exact absurd (isRedex_comp h) (by simp [isValue_plug_of_not_value hVal])
        · exact Bool.eq_false_iff.mpr h
      have hOuter : findRedex (.comp l1 l3 l2 (plug E r)) = findRedexInner (.comp l1 l3 l2 (plug E r)) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.comp l1 l3 l2 (plug E r)) =
          (findRedex (plug E r)).map fun (E', r') => (.compC l1 l3 l2 E', r') := by
        simp only [findRedexInner]
        rfl
      show findRedex (.comp l1 l3 l2 (plug E r)) =
        (findRedex r).map fun (E', r') => (ECtx.comp (.compC l1 l3 l2 E) E', r')
      rw [hOuter, hInner, ih hOkE, Option.map_map]
      rfl
  | storeL E t2 ih =>
      have hOkE : E.ok = true := by simpa [ECtx.ok] using hOk
      have hNotRed : isRedex (.store (plug E r) t2) = false := by
        by_cases h : isRedex (.store (plug E r) t2) = true
        · exact absurd (isRedex_storeL h) (by simp [isValue_plug_of_not_value hVal])
        · exact Bool.eq_false_iff.mpr h
      have hValP : isValue (plug E r) = false := isValue_plug_of_not_value hVal
      have hOuter : findRedex (.store (plug E r) t2) = findRedexInner (.store (plug E r) t2) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.store (plug E r) t2) =
          (findRedex (plug E r)).map fun (E', r') => (.storeL E' t2, r') := by
        simp only [findRedexInner, hValP, if_false]
        rfl
      show findRedex (.store (plug E r) t2) =
        (findRedex r).map fun (E', r') => (ECtx.comp (.storeL E t2) E', r')
      rw [hOuter, hInner, ih hOkE, Option.map_map]
      rfl
  | storeR v E ih =>
      have hOkE : E.ok = true := by
        have h := hOk
        simp only [ECtx.ok, Bool.and_eq_true_iff] at h
        exact h.2
      have hv : isValue v = true := by
        have h := hOk
        simp only [ECtx.ok, Bool.and_eq_true_iff] at h
        exact h.1
      have hNotRed : isRedex (.store v (plug E r)) = false := by
        by_cases h : isRedex (.store v (plug E r)) = true
        · exact absurd (isRedex_storeR h) (by simp [isValue_plug_of_not_value hVal])
        · exact Bool.eq_false_iff.mpr h
      have hOuter : findRedex (.store v (plug E r)) = findRedexInner (.store v (plug E r)) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.store v (plug E r)) =
          (findRedex (plug E r)).map fun (E', r') => (.storeR v E', r') := by
        simp only [findRedexInner, hv, if_true]
        rfl
      show findRedex (.store v (plug E r)) =
        (findRedex r).map fun (E', r') => (ECtx.comp (.storeR v E) E', r')
      rw [hOuter, hInner, ih hOkE, Option.map_map]
      rfl
  | fetchL E t2 ih =>
      have hOkE : E.ok = true := by simpa [ECtx.ok] using hOk
      have hNotRed : isRedex (.fetch (plug E r) t2) = false := by
        by_cases h : isRedex (.fetch (plug E r) t2) = true
        · exact absurd (isRedex_fetchL h) (by simp [isValue_plug_of_not_value hVal])
        · exact Bool.eq_false_iff.mpr h
      have hValP : isValue (plug E r) = false := isValue_plug_of_not_value hVal
      have hOuter : findRedex (.fetch (plug E r) t2) = findRedexInner (.fetch (plug E r) t2) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.fetch (plug E r) t2) =
          (findRedex (plug E r)).map fun (E', r') => (.fetchL E' t2, r') := by
        simp only [findRedexInner, hValP, if_false]
        rfl
      show findRedex (.fetch (plug E r) t2) =
        (findRedex r).map fun (E', r') => (ECtx.comp (.fetchL E t2) E', r')
      rw [hOuter, hInner, ih hOkE, Option.map_map]
      rfl
  | fetchR v E ih =>
      have hOkE : E.ok = true := by
        have h := hOk
        simp only [ECtx.ok, Bool.and_eq_true_iff] at h
        exact h.2
      have hv : isValue v = true := by
        have h := hOk
        simp only [ECtx.ok, Bool.and_eq_true_iff] at h
        exact h.1
      have hNotRed : isRedex (.fetch v (plug E r)) = false := by
        by_cases h : isRedex (.fetch v (plug E r)) = true
        · exact absurd (isRedex_fetchR h) (by simp [isValue_plug_of_not_value hVal])
        · exact Bool.eq_false_iff.mpr h
      have hOuter : findRedex (.fetch v (plug E r)) = findRedexInner (.fetch v (plug E r)) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.fetch v (plug E r)) =
          (findRedex (plug E r)).map fun (E', r') => (.fetchR v E', r') := by
        simp only [findRedexInner, hv, if_true]
        rfl
      show findRedex (.fetch v (plug E r)) =
        (findRedex r).map fun (E', r') => (ECtx.comp (.fetchR v E) E', r')
      rw [hOuter, hInner, ih hOkE, Option.map_map]
      rfl
  | joinL E t2 ih =>
      have hOkE : E.ok = true := by simpa [ECtx.ok] using hOk
      have hNotRed : isRedex (.joinOp (plug E r) t2) = false := by
        by_cases h : isRedex (.joinOp (plug E r) t2) = true
        · exact absurd (isRedex_joinL h) (by simp [isValue_plug_of_not_value hVal])
        · exact Bool.eq_false_iff.mpr h
      have hValP : isValue (plug E r) = false := isValue_plug_of_not_value hVal
      have hOuter : findRedex (.joinOp (plug E r) t2) = findRedexInner (.joinOp (plug E r) t2) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.joinOp (plug E r) t2) =
          (findRedex (plug E r)).map fun (E', r') => (.joinL E' t2, r') := by
        simp only [findRedexInner, hValP, if_false]
        rfl
      show findRedex (.joinOp (plug E r) t2) =
        (findRedex r).map fun (E', r') => (ECtx.comp (.joinL E t2) E', r')
      rw [hOuter, hInner, ih hOkE, Option.map_map]
      rfl
  | joinR v E ih =>
      have hOkE : E.ok = true := by
        have h := hOk
        simp only [ECtx.ok, Bool.and_eq_true_iff] at h
        exact h.2
      have hv : isValue v = true := by
        have h := hOk
        simp only [ECtx.ok, Bool.and_eq_true_iff] at h
        exact h.1
      have hNotRed : isRedex (.joinOp v (plug E r)) = false := by
        by_cases h : isRedex (.joinOp v (plug E r)) = true
        · exact absurd (isRedex_joinR h) (by simp [isValue_plug_of_not_value hVal])
        · exact Bool.eq_false_iff.mpr h
      have hOuter : findRedex (.joinOp v (plug E r)) = findRedexInner (.joinOp v (plug E r)) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.joinOp v (plug E r)) =
          (findRedex (plug E r)).map fun (E', r') => (.joinR v E', r') := by
        simp only [findRedexInner, hv, if_true]
        rfl
      show findRedex (.joinOp v (plug E r)) =
        (findRedex r).map fun (E', r') => (ECtx.comp (.joinR v E) E', r')
      rw [hOuter, hInner, ih hOkE, Option.map_map]
      rfl
  | meetL E t2 ih =>
      have hOkE : E.ok = true := by simpa [ECtx.ok] using hOk
      have hNotRed : isRedex (.meetOp (plug E r) t2) = false := by
        by_cases h : isRedex (.meetOp (plug E r) t2) = true
        · exact absurd (isRedex_meetL h) (by simp [isValue_plug_of_not_value hVal])
        · exact Bool.eq_false_iff.mpr h
      have hValP : isValue (plug E r) = false := isValue_plug_of_not_value hVal
      have hOuter : findRedex (.meetOp (plug E r) t2) = findRedexInner (.meetOp (plug E r) t2) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.meetOp (plug E r) t2) =
          (findRedex (plug E r)).map fun (E', r') => (.meetL E' t2, r') := by
        simp only [findRedexInner, hValP, if_false]
        rfl
      show findRedex (.meetOp (plug E r) t2) =
        (findRedex r).map fun (E', r') => (ECtx.comp (.meetL E t2) E', r')
      rw [hOuter, hInner, ih hOkE, Option.map_map]
      rfl
  | meetR v E ih =>
      have hOkE : E.ok = true := by
        have h := hOk
        simp only [ECtx.ok, Bool.and_eq_true_iff] at h
        exact h.2
      have hv : isValue v = true := by
        have h := hOk
        simp only [ECtx.ok, Bool.and_eq_true_iff] at h
        exact h.1
      have hNotRed : isRedex (.meetOp v (plug E r)) = false := by
        by_cases h : isRedex (.meetOp v (plug E r)) = true
        · exact absurd (isRedex_meetR h) (by simp [isValue_plug_of_not_value hVal])
        · exact Bool.eq_false_iff.mpr h
      have hOuter : findRedex (.meetOp v (plug E r)) = findRedexInner (.meetOp v (plug E r)) := by
        simp only [findRedex, hNotRed, if_false]
      have hInner : findRedexInner (.meetOp v (plug E r)) =
          (findRedex (plug E r)).map fun (E', r') => (.meetR v E', r') := by
        simp only [findRedexInner, hv, if_true]
        rfl
      show findRedex (.meetOp v (plug E r)) =
        (findRedex r).map fun (E', r') => (ECtx.comp (.meetR v E) E', r')
      rw [hOuter, hInner, ih hOkE, Option.map_map]
      rfl

/-- `Dist.bind_pure_left` in `Dist.bind` form, for `simp`/`rw` on
    goals written with `Dist.bind` (the lemma itself is stated with
    `>>=`, i.e. `Bind.bind`, which does not match `Dist.bind`
    syntactically). -/
theorem Dist.bind_pure_left_dist {α β : Type} (a : α) (f : α → Dist β) :
    Dist.bind (Dist.pure a) f = f a := Dist.bind_pure_left a f

/-- `absDiff` is congruent in both arguments under `≈`. -/
theorem Frac.absDiff_congr {a a' b b' : Frac} (ha : a ≈ a') (hb : b ≈ b') :
    Frac.absDiff a b ≈ Frac.absDiff a' b' := by
  exact Frac.equiv_trans
    (Frac.equiv_of_eq (Frac.absDiff_comm a b))
    (Frac.equiv_trans (Frac.absDiff_congr_right ha)
      (Frac.equiv_trans (Frac.equiv_of_eq (Frac.absDiff_comm b a'))
        (Frac.absDiff_congr_right hb)))

/-- Every fraction is nonnegative: the numerator of `zero` is `0`. -/
theorem Frac.zero_le (a : Frac) : Frac.zero ≤ a := by
  show (0 : Nat) * a.den ≤ a.num * 1
  simp

/-- Adding a fraction can only increase a fraction (unconditionally:
    numerators are naturals). -/
theorem Frac.le_add_left {a b : Frac} :
    a ≤ Frac.add a b := by
  show a.num * (a.den * b.den) ≤ (a.num * b.den + b.num * a.den) * a.den
  have e : a.num * (a.den * b.den) = (a.num * b.den) * a.den := by ac_rfl
  rw [e, Nat.add_mul]
  exact Nat.le_add_right _ _

/-- Pointwise `≤` implies `≤` of sums. -/
theorem Frac.sum_le_sum {α : Type} {l : List α} {f g : α → Frac}
    (h : ∀ a ∈ l, f a ≤ g a) :
    Frac.sum (l.map f) ≤ Frac.sum (l.map g) := by
  induction l with
  | nil => exact Frac.le_refl _
  | cons x xs ih =>
      simp only [List.map_cons, Frac.sum_cons]
      exact Frac.add_le_add (h x (List.mem_cons_self _ _))
        (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

/-- Membership in a range is a strict bound (core Lean 4.10 has no
    `List.mem_range` under that name; the file's own `list_range_succ`
    supplies the step). -/
theorem mem_range_lt {i q : Nat} (h : i ∈ List.range q) : i < q := by
  induction q with
  | zero => simp at h
  | succ q ih =>
      rw [list_range_succ, List.mem_append] at h
      rcases h with h' | h'
      · exact Nat.lt_trans (ih h') (Nat.lt_succ_self q)
      · rw [List.mem_singleton] at h'
        omega

/-- Multiplication is monotone in the right argument (all fractions
    are nonnegative). -/
theorem Frac.mul_le_mul_left {w a b : Frac} (h : a ≤ b) :
    Frac.mul w a ≤ Frac.mul w b := by
  show w.num * a.num * (w.den * b.den) ≤ w.num * b.num * (w.den * a.den)
  calc w.num * a.num * (w.den * b.den)
      = (w.num * w.den) * (a.num * b.den) := by ac_rfl
    _ ≤ (w.num * w.den) * (b.num * a.den) :=
        Nat.mul_le_mul (Nat.le_refl _) h
    _ = w.num * b.num * (w.den * a.den) := by ac_rfl

/-- Monotonicity in the natural factor: `⟨a, 1⟩ * y ≤ ⟨b, 1⟩ * y`
    when `a ≤ b`. -/
theorem Frac.mul_nat_le {a b : Nat} (h : a ≤ b) (y : Frac) :
    Frac.mul ⟨a, 1, Nat.one_pos⟩ y ≤ Frac.mul ⟨b, 1, Nat.one_pos⟩ y := by
  show a * y.num * (1 * y.den) ≤ b * y.num * (1 * y.den)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)

/-- Rearranging a sum of two sums (proved by an explicit `rw`
    chain; `simp only [add_assoc, add_comm]` does not close it). -/
theorem Frac.add_add_swap (a b c d : Frac) :
    Frac.add (Frac.add a b) (Frac.add c d) = Frac.add (Frac.add a c) (Frac.add b d) := by
  rw [← Frac.add_assoc, Frac.add_assoc a b c, Frac.add_comm b c,
    ← Frac.add_assoc a c b]
  exact Frac.add_assoc _ _ _

/-- `absDiff` is characterized by two one-sided bounds: `|a − b| ≤ c`
    iff `a ≤ b + c` and `b ≤ a + c`. Proved by clearing denominators
    (`absDiff_num` / `absDiff_den`) and truncated-subtraction
    arithmetic (`sub_mul'`, `omega`). -/
theorem Frac.absDiff_le_iff {a b c : Frac} :
    Frac.absDiff a b ≤ c ↔ a ≤ Frac.add b c ∧ b ≤ Frac.add a c := by
  have hnum : (Frac.absDiff a b).num =
      (a.num * b.den - b.num * a.den) + (b.num * a.den - a.num * b.den) :=
    Frac.absDiff_num a b
  have hden : (Frac.absDiff a b).den = a.den * b.den := Frac.absDiff_den a b
  have e1 : (a.num * b.den - b.num * a.den) * c.den =
      (a.num * b.den) * c.den - (b.num * a.den) * c.den :=
    Frac.sub_mul' _ _ _
  have e2 : (b.num * a.den - a.num * b.den) * c.den =
      (b.num * a.den) * c.den - (a.num * b.den) * c.den :=
    Frac.sub_mul' _ _ _
  have hdist : ((a.num * b.den - b.num * a.den) + (b.num * a.den - a.num * b.den)) * c.den =
      (a.num * b.den - b.num * a.den) * c.den +
        (b.num * a.den - a.num * b.den) * c.den :=
    Nat.add_mul _ _ _
  have e3 : a.num * (b.den * c.den) = (a.num * b.den) * c.den := by ac_rfl
  have e4 : (b.num * c.den + c.num * b.den) * a.den =
      (b.num * a.den) * c.den + c.num * (a.den * b.den) := by
    rw [Nat.add_mul]; ac_rfl
  have e5 : b.num * (a.den * c.den) = (b.num * a.den) * c.den := by ac_rfl
  have e6 : (a.num * c.den + c.num * a.den) * b.den =
      (a.num * b.den) * c.den + c.num * (a.den * b.den) := by
    rw [Nat.add_mul]; ac_rfl
  constructor
  · intro h
    have h' : ((a.num * b.den - b.num * a.den) + (b.num * a.den - a.num * b.den)) * c.den ≤
        c.num * (a.den * b.den) := by
      have h0 : (Frac.absDiff a b).num * c.den ≤ c.num * (Frac.absDiff a b).den := h
      rw [hnum, hden] at h0
      exact h0
    constructor
    · show a.num * (b.den * c.den) ≤ (b.num * c.den + c.num * b.den) * a.den
      rw [e3, e4]
      omega
    · show b.num * (a.den * c.den) ≤ (a.num * c.den + c.num * a.den) * b.den
      rw [e5, e6]
      omega
  · intro ⟨h1, h2⟩
    have g1 : (a.num * b.den) * c.den ≤
        (b.num * a.den) * c.den + c.num * (a.den * b.den) := by
      have h0 : a.num * (b.den * c.den) ≤ (b.num * c.den + c.num * b.den) * a.den := h1
      rw [e3, e4] at h0
      exact h0
    have g2 : (b.num * a.den) * c.den ≤
        (a.num * b.den) * c.den + c.num * (a.den * b.den) := by
      have h0 : b.num * (a.den * c.den) ≤ (a.num * c.den + c.num * a.den) * b.den := h2
      rw [e5, e6] at h0
      exact h0
    show (Frac.absDiff a b).num * c.den ≤ c.num * (Frac.absDiff a b).den
    rw [hnum, hden]
    omega

/-- Adding `a`'s complement: if `a ≤ b` then `add a (sub b a) ≈ b`. -/
theorem Frac.add_sub_cancel_of_le {a b : Frac} (h : a ≤ b) :
    Frac.add a (Frac.sub b a) ≈ b := by
  show (a.num * (b.den * a.den) + (b.num * a.den - a.num * b.den) * a.den) * b.den =
    b.num * (a.den * (b.den * a.den))
  have h1 : a.num * (b.den * a.den) + (b.num * a.den - a.num * b.den) * a.den =
      (b.num * a.den) * a.den := by
    have e : a.num * (b.den * a.den) = (a.num * b.den) * a.den := by ac_rfl
    rw [e, ← Nat.add_mul]
    congr 1
    exact Nat.add_sub_of_le h
  rw [h1]
  ac_rfl

/-- Cancelling a common summand on the right of a `≤`. -/
theorem Frac.add_le_add_cancel_right {r t p : Frac}
    (h : Frac.add r p ≤ Frac.add t p) : r ≤ t := by
  have h' : (r.num * p.den + p.num * r.den) * (t.den * p.den) ≤
      (t.num * p.den + p.num * t.den) * (r.den * p.den) := h
  have e1 : (r.num * p.den + p.num * r.den) * (t.den * p.den) =
      (r.num * t.den) * (p.den * p.den) + (p.num * r.den * t.den * p.den) := by
    rw [Nat.add_mul]; ac_rfl
  have e2 : (t.num * p.den + p.num * t.den) * (r.den * p.den) =
      (t.num * r.den) * (p.den * p.den) + (p.num * r.den * t.den * p.den) := by
    rw [Nat.add_mul]; ac_rfl
  rw [e1, e2] at h'
  have h'' : (r.num * t.den) * (p.den * p.den) ≤ (t.num * r.den) * (p.den * p.den) := by
    omega
  exact Frac.le_of_mul_le_mul_right' h'' (Nat.mul_pos p.den_pos p.den_pos)

/-- Shifting preserves valuedness. -/
theorem isValue_shift {c : Nat} {t : Term} (h : isValue t = true) :
    isValue (Term.shift c t) = true := by
  cases t <;> simp [Term.shift, isValue] at h ⊢

/-- Substituting preserves valuedness. -/
theorem isValue_subst {t : Term} {n : Nat} {s : Term}
    (h : isValue t = true) : isValue (Term.subst t n s) = true := by
  cases t <;> simp [Term.subst, isValue] at h ⊢

/-- Probability of a bind is monotone in the continuation's
    probabilities, pointwise on the support. (The `≤` twin of
    `Dist.prob_bind_congr`.) -/
theorem Dist.prob_bind_le {α β : Type} {d : Dist α} {f g : α → Dist β}
    {p : β → Bool}
    (h : ∀ a ∈ d.map Prod.fst, Dist.prob (f a) p ≤ Dist.prob (g a) p) :
    Dist.prob (Dist.bind d f) p ≤ Dist.prob (Dist.bind d g) p := by
  have h1 := Dist.prob_bind d f p
  have h2 := Dist.prob_bind d g p
  have hsum : Frac.sum (d.map fun (a, w) => Frac.mul w (Dist.prob (f a) p)) ≤
      Frac.sum (d.map fun (a, w) => Frac.mul w (Dist.prob (g a) p)) := by
    apply Frac.sum_le_sum
    intro (a, w) ha
    exact Frac.mul_le_mul_left (h a (List.mem_map_of_mem Prod.fst ha))
  exact Frac.le_trans (Frac.le_of_equiv h1)
    (Frac.le_trans hsum (Frac.le_of_equiv (Frac.equiv_symm h2)))

/-- Probability of a cons distribution: the head contributes its
    weight iff it satisfies the predicate. -/
theorem Dist.prob_cons {α : Type} (a : α) (w : Frac) (rest : Dist α)
    (p : α → Bool) :
    Dist.prob ((a, w) :: rest) p =
      if p a then Frac.add w (Dist.prob rest p) else Dist.prob rest p := by
  cases hp : p a with
  | true => simp only [Dist.prob, List.filter_cons, List.foldr_cons, ↓reduceIte, hp]
  | false => simp only [Dist.prob, List.filter_cons, List.foldr_cons, ↓reduceIte, hp]

/-- Probability of a bind with a pure continuation is the
    probability of the predicate. -/
theorem Dist.prob_bind_pure {α : Type} {d : Dist α} {q : α → Bool} :
    Dist.prob (Dist.bind d (fun a => Dist.pure (q a))) (fun b => b) =
      Dist.prob d q := by
  have hbind : ∀ (a : α) (w : Frac) (rest : Dist α),
      Dist.bind ((a, w) :: rest) (fun a => Dist.pure (q a)) =
        (q a, w) :: Dist.bind rest (fun a => Dist.pure (q a)) := by
    intro a w rest
    simp only [Dist.bind, List.bind_cons, Dist.pure, List.map_cons, List.map_nil,
      Frac.mul_one, List.cons_append, List.nil_append]
  induction d with
  | nil => rfl
  | cons x rest ih =>
      obtain ⟨a, w⟩ := x
      cases hq : q a with
      | true =>
          rw [hbind, Dist.prob_cons, Dist.prob_cons]
          simp only [hq, ih, ↓reduceIte]
      | false =>
          rw [hbind, Dist.prob_cons, Dist.prob_cons]
          simp only [hq, ih, ↓reduceIte]

/-- Sums distribute over pointwise addition. -/
theorem Frac.sum_add_distrib {α : Type} (l : List α) (f g : α → Frac) :
    Frac.sum (l.map fun a => Frac.add (f a) (g a)) =
      Frac.add (Frac.sum (l.map f)) (Frac.sum (l.map g)) := by
  induction l with
  | nil => simp [Frac.sum_nil, Frac.add_zero]
  | cons a l ih =>
      show Frac.add (Frac.add (f a) (g a))
            (Frac.sum (l.map fun x => Frac.add (f x) (g x))) =
          Frac.add (Frac.add (f a) (Frac.sum (l.map f)))
            (Frac.add (g a) (Frac.sum (l.map g)))
      rw [ih]
      exact Frac.add_add_swap _ _ _ _

/-- One-sided absolute difference: `a` is at most `b` plus the
    absolute difference. This is what turns the two-sided
    negligible bound of the hybrid into the one-sided
    `LayerTrackingForgers` direction. -/
theorem Frac.le_add_absDiff (a b : Frac) : a ≤ Frac.add b (Frac.absDiff a b) := by
  by_cases h : a ≤ b
  · have h2 : b ≤ Frac.add b (Frac.absDiff a b) := by
      unfold Frac.absDiff
      rw [if_pos (show a.num * b.den ≤ b.num * a.den from h)]
      exact Frac.le_add_left
    exact Frac.le_trans h h2
  · have hba : b ≤ a := Nat.le_of_not_ge h
    have e : Frac.add b (Frac.absDiff a b) ≈ a := by
      unfold Frac.absDiff
      rw [if_neg (show ¬ (a.num * b.den ≤ b.num * a.den) from h)]
      exact Frac.add_sub_cancel_of_le hba
    exact Frac.le_of_equiv (Frac.equiv_symm e)

theorem Frac.sum_mul_zero {α : Type} (l : List (α × Frac)) :
    Frac.sum (l.map fun (_, w) => Frac.mul w Frac.zero) ≈ Frac.zero := by
  induction l with
  | nil =>
      simp only [List.map_nil, Frac.sum_nil]
      exact Frac.equiv_refl _
  | cons x xs ih =>
      obtain ⟨a, w⟩ := x
      simp only [List.map_cons, Frac.sum_cons]
      exact Frac.equiv_trans (Frac.add_congr (Frac.mul_zero_equiv w) ih)
        (Frac.equiv_of_eq (Frac.add_zero _))

theorem Frac.mul_sum {α : Type} (w : Frac) (l : List α) (h : α → Frac) :
    Frac.mul w (Frac.sum (l.map h)) ≈ Frac.sum (l.map fun a => Frac.mul w (h a)) := by
  induction l with
  | nil =>
      simp only [List.map_nil, Frac.sum_nil]
      exact Frac.mul_zero_equiv w
  | cons a l ih =>
      simp only [List.map_cons, Frac.sum_cons]
      exact Frac.equiv_trans (Frac.mul_add_equiv w (h a) (Frac.sum (l.map h)))
        (Frac.add_congr (Frac.equiv_refl _) ih)

theorem Frac.sum_mul_swap {α β : Type} (l : List (α × Frac)) (m : List (β × Frac))
    (f : α → β → Frac) :
    Frac.sum (l.map fun (a, w) => Frac.mul w (Frac.sum (m.map fun (b, v) => Frac.mul v (f a b)))) ≈
      Frac.sum (m.map fun (b, v) => Frac.mul v (Frac.sum (l.map fun (a, w) => Frac.mul w (f a b)))) := by
  induction l with
  | nil =>
      simp only [List.map_nil, Frac.sum_nil]
      exact Frac.equiv_symm (Frac.sum_mul_zero m)
  | cons x xs ih =>
      obtain ⟨a, w⟩ := x
      simp only [List.map_cons, Frac.sum_cons]
      have hstep : Frac.sum (m.map fun (b, v) => Frac.mul v (Frac.sum (((a, w) :: xs).map fun (a', w') => Frac.mul w' (f a' b)))) ≈
          Frac.add (Frac.mul w (Frac.sum (m.map fun (b, v) => Frac.mul v (f a b))))
            (Frac.sum (m.map fun (b, v) => Frac.mul v (Frac.sum (xs.map fun (a', w') => Frac.mul w' (f a' b))))) := by
        have h1 : Frac.sum (m.map fun (b, v) => Frac.mul v (Frac.sum (((a, w) :: xs).map fun (a', w') => Frac.mul w' (f a' b)))) ≈
            Frac.sum (m.map fun (b, v) => Frac.add (Frac.mul v (Frac.mul w (f a b)))
              (Frac.mul v (Frac.sum (xs.map fun (a', w') => Frac.mul w' (f a' b))))) := by
          apply Frac.sum_congr
          intro (b, v) _
          show Frac.mul v (Frac.sum (((a, w) :: xs).map fun (a', w') => Frac.mul w' (f a' b))) ≈ _
          rw [List.map_cons, Frac.sum_cons]
          exact Frac.mul_add_equiv v (Frac.mul w (f a b))
            (Frac.sum (xs.map fun (a', w') => Frac.mul w' (f a' b)))
        have h2 : Frac.sum (m.map fun (b, v) => Frac.add (Frac.mul v (Frac.mul w (f a b)))
              (Frac.mul v (Frac.sum (xs.map fun (a', w') => Frac.mul w' (f a' b))))) =
            Frac.add (Frac.sum (m.map fun (b, v) => Frac.mul v (Frac.mul w (f a b))))
              (Frac.sum (m.map fun (b, v) => Frac.mul v (Frac.sum (xs.map fun (a', w') => Frac.mul w' (f a' b))))) :=
          Frac.sum_add_distrib _ _ _
        have h3 : Frac.sum (m.map fun (b, v) => Frac.mul v (Frac.mul w (f a b))) ≈
            Frac.mul w (Frac.sum (m.map fun (b, v) => Frac.mul v (f a b))) := by
          have h3a : Frac.sum (m.map fun (b, v) => Frac.mul v (Frac.mul w (f a b))) ≈
              Frac.sum (m.map fun (b, v) => Frac.mul w (Frac.mul v (f a b))) := by
            apply Frac.sum_congr
            intro (b, v) _
            show Frac.mul v (Frac.mul w (f a b)) ≈ Frac.mul w (Frac.mul v (f a b))
            exact Frac.equiv_of_eq (by
              show Frac.mul v (Frac.mul w (f a b)) = Frac.mul w (Frac.mul v (f a b))
              rw [← Frac.mul_assoc, Frac.mul_comm v w, Frac.mul_assoc])
          exact Frac.equiv_trans h3a (Frac.equiv_symm (Frac.mul_sum w m (fun (b, v) => Frac.mul v (f a b))))
        exact Frac.equiv_trans h1 (Frac.equiv_trans (Frac.equiv_of_eq h2)
          (Frac.add_congr h3 (Frac.equiv_refl _)))
      exact Frac.equiv_trans (Frac.add_congr (Frac.equiv_refl _) ih) (Frac.equiv_symm hstep)

/-- Independent binds commute at
    the level of event probability:
    sampling two independent
    distributions in either order
    gives the same mass.  The
    hybrid step that reorders a
    head encryption past the tail. -/
theorem prob_bind_comm2216
    {α β : Type} (d : Dist α)
    (e : Dist β)
    (K : α → β → Dist Bool) :
    Dist.prob
        (Dist.bind d fun a =>
          Dist.bind e fun b => K a b)
        (fun b => b) ≈
      Dist.prob
        (Dist.bind e fun b =>
          Dist.bind d fun a => K a b)
        (fun b => b) := by
  have expand : ∀ {γ δ : Type}
      (d : Dist γ) (e : Dist δ)
      (K : γ → δ → Dist Bool),
      Dist.prob
          (Dist.bind d fun a =>
            Dist.bind e fun b => K a b)
          (fun b => b) ≈
        Frac.sum (d.map fun (a, w) =>
          Frac.mul w (Frac.sum
            (e.map fun (b, v) =>
              Frac.mul v
                (Dist.prob (K a b)
                  (fun b => b))))) := by
    intro γ δ d e K
    refine Frac.equiv_trans
      (Dist.prob_bind d _ _) ?_
    apply Frac.sum_congr
    intro (a, w) _
    exact Frac.mul_congr
      (Frac.equiv_refl _)
      (Dist.prob_bind e _ _)
  refine Frac.equiv_trans
    (expand d e K) ?_
  refine Frac.equiv_trans
    (Frac.sum_mul_swap d e
      (fun a b =>
        Dist.prob (K a b) (fun b => b)))
    ?_
  exact Frac.equiv_symm
    (expand e d (fun b a => K a b))
