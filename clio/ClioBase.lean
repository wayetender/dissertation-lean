/-
  Clio base library: exact rationals `Frac`, weighted distributions
  `Dist`, negligible functions, the `Cryptosystem` interface, DC labels,
  keystores, and the LIO term language with its small-step semantics.

  Extracted from the former `CTAGame.lean` (1.9M lines, then 54k) by
  dependency closure from the rebuilt development; that file's own
  game definitions and headline statements were removed (see git
  history and DESIGN.md).  Some remaining declarations are unused by
  the rebuild but kept by the syntactic closure.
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


/-! ### `≤` on fractions, the triangle inequality, and negligibility closure

    The last piece of the probability plumbing: `CompIndist` should be
    an equivalence relation, and transitivity is the part that needs
    real work — a triangle inequality for `Frac.absDiff` (proved
    here, via the integer triangle inequality after clearing
    denominators) plus negligibility closed under addition. -/



/-- `a ≤ b` by cross-multiplication, the `≤` companion of the `<`
    instance above. -/
instance : LE Frac where
  le a b := a.num * b.den ≤ b.num * a.den

theorem le_refl (a : Frac) : a ≤ a := Nat.le_refl _

theorem le_of_lt {a b : Frac} (h : a < b) : a ≤ b := Nat.le_of_lt h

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

/-- Two families of distributions over `Bool` are *computationally
    indistinguishable* (`{X_n} ≈ {Y_n}` in the paper, §5.1) if no
    distinguisher can tell them apart except negligibly often: for every
    distinguisher `D` (a probabilistic program from a sample to a bit),
    the function `n ↦ |Pr[D(x) = 1 | x ← X_n] − Pr[D(y) = 1 | y ← Y_n]|`
    is negligible. Note the abstraction flagged in the header: the paper
    quantifies over non-uniform *ppt* distinguishers; here, since
    polynomial time is not modelled, the quantifier ranges over *all*
    distinguishers in the model. -/
def CompIndist (X Y : Nat → Dist Bool) : Prop :=
  ∀ D : Bool → Dist Bool,
    Negligible fun n => Frac.absDiff
      (Dist.prob (Dist.bind (X n) D) (fun b => b))
      (Dist.prob (Dist.bind (Y n) D) (fun b => b))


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

/-- Everything the games need from the Clio language and store,
    packaged as one structure parameterised by the cryptosystem Π —
    the paper's footnote 9 made explicit: the games and the semantics
    are parameterised on Π, and Π is used implicitly to generate keys,
    encrypt, decrypt, sign and verify. The fields are the paper's
    operations with their computational content abstracted:
    * `genKeystore p̃ n` is `Gen(p̃, 1^n)` (§5.1): a fresh keystore with
      private keys for each principal in `p̃`, built with Π's `gen`.
    * `combine` is the keystore union `P0 ⊎ P′`.
    * `pub` is `pub(P)`: all public keys of a keystore.
    * `authorityOf` is `authorityOf(P0)`: the store level ℓ.
    * `startLabel` is `Start(P)`: the starting current label.
    * `lowEquiv` is confidentiality-only low equivalence `=Cℓ`
      (App. A.5): two labeled values that may differ only on secrets,
      relative to the store level `ℓ` — the paper's `=Cℓ` is
      ℓ-parameterized, so the field takes `ℓ` as its first argument.
    * `applyTerm` is application `(t v)`.
    * `step` is the step metafunction `step^ℓ_P` (§4.2, Fig. 7): run
      the term for `j` low steps under store level `ℓ`, with the
      adversary's strategy `S` driving the store. It returns a
      distribution over *distributions* over interaction traces —
      exactly as the paper's step returns `⟨c, ℛ, V′⟩` and the game
      then samples `R ← ℛ`. The configuration's clearance `Clr(P)` is
      not tracked (see header). The concrete interaction datatype
      (Fig. 5) is abstracted to the opaque type `Trace`.
    * `freshHighValue` abbreviates the §5.2 win check for principal
      `p`: `Values_P(R′)` contains a valid labeled bitstring
      `⟨b : l1⟩` with `I(l1) ⊑I p` that is not in `Values_P(R)`.
      (`Values_P` extracts the set of valid — correctly deserialisable
      — labeled bitstrings from a trace, using the keystore's category
      keys.) -/
structure ClioModel (Msg Cipher Signature PubKey PrivKey : Type)
    (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) where
  Label : Type
  Term : Type
  LabeledValue : Type
  Strategy : Type
  Trace : Type
  Keystore : Type
  genKeystore : List String → Nat → Dist Keystore
  combine : Keystore → Keystore → Keystore
  pub : Keystore → List PubKey
  authorityOf : Keystore → Label
  startLabel : Keystore → Label
  lowEquiv : Label → LabeledValue → LabeledValue → Prop
  applyTerm : Term → LabeledValue → Term
  step : Keystore → Label → Label → Term → Strategy → Nat → Dist (Dist Trace)
  freshHighValue : Keystore → String → Trace → Trace → Bool

/-! ### Part 5 — The CTA game (Definition 5.2) -/



/-- One adversary choice in the CTA game: the program `t`, the two
    low-equivalent inputs `v0`, `v1`, the store strategy `S`, and the
    guess continuation `A2`, which maps the observed interaction trace
    to a distribution over the guessed bit. (Paper §5.1: the adversary
    "returns three well-typed Clio terms: a function `t`, and two program
    inputs to the function `v0` and `v1` ... It also returns a strategy
    `S` that models the behavior of the adversary on the store while the
    computation is running" — and the continuation `A2` that guesses
    from the trace `R_b`.) -/
abbrev CTAChoice {cs : Cryptosystem Msg Cipher Signature PubKey PrivKey} (M : ClioModel Msg Cipher Signature PubKey PrivKey cs) :=
  M.Term × M.LabeledValue × M.LabeledValue × M.Strategy × (M.Trace → Dist Bool)

/-- The statable part of the paper's side conditions on the adversary's
    choice: `v0 =Cℓ v1` (Def. 5.2). The typing conditions
    (`⊢ t : Labeled τ → LIO τ′`, `⊢ v0, v1 : Labeled τ`) are judgments
    of the full LIO term language and are not modelled here; the store
    level condition `ℓ = authorityOf(P0)` is not a check on the choice
    at all — it is how the game *sets* ℓ, in `ctaExperiment` below. -/
def CTAChoice.valid {cs : Cryptosystem Msg Cipher Signature PubKey PrivKey} (M : ClioModel Msg Cipher Signature PubKey PrivKey cs) (ell : M.Label) (c : CTAChoice M) : Prop :=
  M.lowEquiv ell c.2.1 c.2.2.1

/-- A CTA adversary: given all public keys of the (combined) keystore,
    it returns a distribution over choices. The adversary is a
    probabilistic program in the model; polynomial time is not modelled
    (see header). -/
abbrev CTAAdversary {cs : Cryptosystem Msg Cipher Signature PubKey PrivKey} (M : ClioModel Msg Cipher Signature PubKey PrivKey cs) :=
  List PubKey → Dist (CTAChoice M)

/-- The CTA experiment `IND_b(P, A, p̃, j, n)` (Definition 5.2), as a
    distribution over the adversary's guessed bit. The phases, in the
    paper's order: fresh keys for the protected principals; the combined
    keystore; the adversary's choice from the public keys; the run of
    `(t v_b)` for `j` low steps under the store level
    `ℓ = authorityOf(P0)` with strategy `S`; sampling the interaction
    trace `R` from the resulting distribution `ℛ`; the guess `A2(R)`.
    Note that the adversary's choice is *not* checked for validity
    inside the experiment — the validity side condition lives in
    `CTA_secure`, where the quantifier over adversaries is restricted
    to those whose every possible choice is low-equivalent, exactly as
    Def. 5.2 restricts the adversary's return. -/
def ctaExperiment {cs : Cryptosystem Msg Cipher Signature PubKey PrivKey} (M : ClioModel Msg Cipher Signature PubKey PrivKey cs) (P0 : M.Keystore)
    (A : CTAAdversary M) (ps : List String) (j n : Nat) (b : Bool) : Dist Bool := do
  let P' ← M.genKeystore ps n
  let P := M.combine P0 P'
  let (t, v0, v1, S, A2) ← A (M.pub P)
  let Rdist ← M.step P (M.startLabel P) (M.authorityOf P0)
    (M.applyTerm t (if b then v1 else v0)) S j
  let R ← Rdist
  A2 R

/-! ### Part 6 — The CPA game (Definition 5.1), the reduction target -/



/-- A CPA adversary: given the public key, it returns a distribution over
    two messages and a guess continuation that maps the challenge
    ciphertext to a distribution over the guessed bit. -/
abbrev CPAAdversary (Msg Cipher PubKey : Type) :=
  PubKey → Dist (Msg × Msg × (Cipher → Dist Bool))

/-- The CPA experiment `IND_b(A, n)` (Definition 5.1): generate a key
    pair, let the adversary choose two messages, encrypt one of them
    under the hidden bit `b`, and let the continuation guess. -/
def cpaExperiment (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) (A : CPAAdversary Msg Cipher PubKey) (n : Nat) (b : Bool) :
    Dist Bool := do
  let (pk, _sk) ← cs.gen n
  let (m0, m1, A2) ← A pk
  let c ← cs.enc pk (if b then m1 else m0)
  A2 c

/-- The CPA advantage of `A` at security parameter `n`:
    `|Pr[IND_0 = 1] − Pr[IND_1 = 1]|`. -/
def cpaAdvantage (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) (A : CPAAdversary Msg Cipher PubKey) (n : Nat) : Frac :=
  Frac.absDiff
    (Dist.prob (cpaExperiment cs A n false) (fun b => b))
    (Dist.prob (cpaExperiment cs A n true) (fun b => b))

/-- CPA security (Definition 5.1): for all adversaries `A`, if every
    pair of messages `A` can return has equal length, then the two
    experiments are computationally indistinguishable:
    `{IND_0(A, n)}_n ≈ {IND_1(A, n)}_n`. A `def`, not a theorem. -/
def CPA_secure (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) : Prop :=
  ∀ A : CPAAdversary Msg Cipher PubKey,
    (∀ (pk : PubKey) (m0 m1 : Msg) (A2 : Cipher → Dist Bool),
      (m0, m1, A2) ∈ (A pk).map Prod.fst → cs.len m0 = cs.len m1) →
    CompIndist (fun n => cpaExperiment cs A n false)
      (fun n => cpaExperiment cs A n true)

/-! ### Part 7 — The EUF-CMA game (signature security), the other reduction target -/



/-- An EUF-CMA adversary: given the challenge public key *and* a
    *signing oracle* (a probabilistic program that signs any message
    of the adversary's choice with the secret key), it returns a
    distribution over a forgery attempt — a message, a signature, and
    the list of messages it asked the oracle to sign. The adaptivity
    (the choice of each query may depend on previous signatures) is
    inside the adversary function itself: it receives the oracle as an
    argument and may call it as it likes while computing its answer.
    The public key is given explicitly — the standard textbook game
    does this, and the EUF wrapper of §16 needs it to embed the
    challenge key in its simulated keystore (before §16 the type
    omitted `pk`; see §15.4, gap (1), now closed). -/
abbrev EUFAdversary (Msg Signature PubKey : Type) :=
  PubKey → (Msg → Dist Signature) → Dist (Msg × Signature × List Msg)

/-- The EUF-CMA experiment: generate a key pair, run the adversary with
    the public key and the signing oracle, and output `true` iff the
    adversary's signature verifies *and* the message was never queried
    to the oracle. -/
def eufExperiment (cs : Cryptosystem Msg Cipher Signature PubKey PrivKey) (A : EUFAdversary Msg Signature PubKey) (n : Nat) : Dist Bool := do
  let (pk, sk) ← cs.gen n
  let (m, σ, queried) ← A pk (cs.sign sk)
  pure (cs.verify pk m σ && decide (m ∉ queried))

/-! ### Part 8 — The leveraged-forgery game (Theorem 5.4) -/



/-- A leveraged-forgery adversary: given all public keys, it returns a
    distribution over a first-phase term `t`, a strategy `S`, and a
    second-phase continuation `A2` that maps the first run's trace to a
    distribution over a new term `t′` and strategy `S′`. (Paper §5.2:
    "an adversary chooses a term `t` and strategy `S` that will be run
    with high integrity ... With that information, the adversary
    constructs a new term `t′` and new strategy `S′` that will be run
    with low integrity.") -/
abbrev LFAdversary {cs : Cryptosystem Msg Cipher Signature PubKey PrivKey} (M : ClioModel Msg Cipher Signature PubKey PrivKey cs) :=
  List PubKey → Dist (M.Term × M.Strategy × (M.Trace → Dist (M.Term × M.Strategy)))

/-! ### Part 9 — Theorem 5.3 (CTA Security), stated, not proved -/



/-! ### Part 10 — Toy instances: the definitions are not vacuous -/



/-! ### Part 11 — Feasibility audit: the theorems as stated are FALSE

  This part is the audit, not a proof attempt. Its conclusion, proved
  below with no `sorry` and no extra assumptions, is that the two
  statements as defined in this file are FALSE — so there is no proof
  of them to find in this framework, and the work stops here rather
  than forcing one.

  The precise findings (see also the README's "Proof status" section):

  (1) The implication is false. `ctaSecurityTheorem_false` and
  `leveragedForgeryTheorem_false` exhibit a cryptosystem and a model
  over it with `CPA_secure` / `EUF_CMA_secure` holding and `CTA_secure`
  / `LF_secure` failing. The cryptosystem is `emptyCryptosystem`: it
  never generates keys, so the CPA and EUF-CMA experiments are the
  empty distribution, their advantages are the zero weight, and
  security holds — vacuously. The model is `hostileModel`: its `step`
  returns the applied term itself as the interaction trace, its
  `lowEquiv` is trivially true, and its `freshHighValue` is always
  true — so the leaking adversary guesses the hidden bit perfectly
  and the forging adversary always "forges", both with advantage the
  constant weight `1` (`not_cta_secure_hostile`,
  `not_lf_secure_hostile`).

  (2) Why the structural-reduction intuition fails. The paper's proof
  works because `step` is the real LIO/store semantics: traces contain
  only serialized, encrypted and signed bitstrings, low equivalence is
  preserved by stepping, and the ≍ relation (Step 1) plus the
  step-metafunction indistinguishability (Step 3) are facts about that
  semantics. In this sketch `ClioModel.step` is an arbitrary function
  with no connection to `cs` at all — it need not encrypt, sign, or
  preserve anything. The model is too thin to carry the reduction: the
  theorem's content was abstracted away together with the semantics.
  No proof can exist until the model says what `step` does.

  (3) FIXED 2026-11-30 — Representation bug: `CompIndist` was not
  reflexive. The original `Frac` was a bare pair `(num, den)` and
  admitted junk weights with `den = 0`; `⟨0, 0⟩` is `<` nothing
  (`0 * _ < _ * 0` is `0 < 0`), so a distribution could fail to be
  indistinguishable from itself (`compIndist_not_refl`, now REMOVED)
  and `CPA_secure` was unsatisfiable for every scheme with non-empty
  key generation — proved for the constant scheme
  (`not_cpa_secure_const`, now REMOVED), the one scheme that *should*
  be CPA secure, since its ciphertext carries no information at all.
  A junk-weight adversary made the advantage the junk weight `⟨0, 0⟩`,
  which is negligible for no `c`.
  The fix (Part 1): `Frac` is now a structure carrying `0 < den` in
  the field `den_pos`, so a junk weight is unrepresentable; weight
  identities are stated up to the cross-multiplication relation `≈`;
  `Negligible` is bounded by `1 / (n+1)^c` (`Frac.invSuccPow`).
  The two removed theorems were artifacts of the broken
  representation and are false under the fix: `CompIndist` is now
  reflexive and symmetric (`compIndist_refl`, `compIndist_symm`,
  Part 3), `bind` preserves total weight 1 up to `≈`
  (`Dist.totalWeight_bind_eq_one`, Part 2), and the constant scheme
  IS CPA secure (its encryption is
  constant, so the two experiments are the same distribution and
  reflexivity closes it). The other audit theorems in this part
  survive unchanged: they only ever use the well-formed weights
  `0` and `1`.

  (4) The two obstructions were independent. Fixing the fractions
  (now done — see (3)) made constant encryption CPA secure, but the
  leaking model still refutes the implication. Conversely,
  constraining the model would not have fixed the fractions. The
  model-thinness obstruction (1)–(2) is the one that survives.

  (5) The all-adversaries quantification is load-bearing. Even with
  (3) fixed, `CPA_secure` as defined here — quantifying over *all*
  adversaries, since ppt is not modelled — is satisfiable only by
  degenerate schemes: an unbounded adversary can brute-force keys
  (`Dist` is a finite list, so `gen` has finite support) and decrypt.
  The paper's ppt restriction is not incidental. Note also that
  `Cryptosystem` has no correctness field (no `dec ∘ enc = id`), so
  "a correct scheme" is not even expressible in the sketch.

  What would have to change (the representation item is now done;
  the other two remain, explicitly):
  (a) DONE 2026-11-30 — Fix the probability representation:
  well-formed fractions (`0 < den` carried in the type), the
  cross-multiplication equality `≈`, a total-weight-1 invariant on
  distributions proved for `pure`/`bind` (`Dist.totalWeight_pure`,
  `Dist.totalWeight_bind_eq_one`), and the probability-of-a-bind
  lemma (`Dist.prob_bind`). `CompIndist` reflexivity and symmetry
  are proved; transitivity is NOT proved (it needs a triangle
  inequality for `absDiff` plus negligibility closed under addition)
  and stays open.
  (b) Constrain the model — add assumption fields to `ClioModel`
  linking `step` to `cs`: traces built only from `enc`/`sign`
  outputs, low-equivalence preservation by `step`, the floor
  invariant connecting `Clio.lean`'s label-level steps — i.e. the
  content of Steps 1–3 as hypotheses. But note: assuming the key
  lemmas makes the theorem nearly tautological; the real work is
  proving those lemmas for the actual semantics, which needs the
  full LIO term language (App. A.5 low equivalence, Lemma B.6) and
  a real probability library.
  (c) Model ppt — a model of computation with a polynomial-time
  class — so the adversary quantifier matches the paper's; without
  it, any repaired implication is vacuous for real schemes.

  What this does NOT say: the paper's Theorems 5.3 and 5.4 are not
  impugned. They are about the real Clio semantics, where `step` is
  the actual LIO/store semantics. What is false is this sketch's
  formal statement of them, because the sketch abstracts away exactly
  the content their proofs use. The deterministic core proved in
  `Clio.lean` is unaffected. -/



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

/-- The small-step relation `⟨lcur, lclr | t⟩ —α→ ⟨lcur', lclr' | t'⟩`
    (Fig. 3, Fig. 4, App. A.4), parameterized by the store level `ℓ`
    (only the store/fetch rules use it). The congruence rule propagates
    the full configuration through the context — App. A.4's extraction
    shows the inner step with unchanged labels, but that cannot be
    right for `unlabel` under a context, and the original LIO semantics
    propagates the configuration; the rule here does the same. -/
inductive LIOStep (ell : Label) : LIOCfg → Event → LIOCfg → Prop
  | beta {lcur lclr : Label} {t1 t2 : Term} (hv : isValue t2 = true) :
      LIOStep ell ⟨lcur, lclr, .app (.lam t1) t2⟩ .skip
        ⟨lcur, lclr, Term.subst t1 0 t2⟩
  | fix {lcur lclr : Label} {t : Term} :
      LIOStep ell ⟨lcur, lclr, .fix (.lam t)⟩ .skip
        ⟨lcur, lclr, Term.subst t 0 (.fix (.lam t))⟩
  | ifTrue {lcur lclr : Label} {t2 t3 : Term} :
      LIOStep ell ⟨lcur, lclr, .if_ (.val (.bool true)) t2 t3⟩ .skip
        ⟨lcur, lclr, t2⟩
  | ifFalse {lcur lclr : Label} {t2 t3 : Term} :
      LIOStep ell ⟨lcur, lclr, .if_ (.val (.bool false)) t2 t3⟩ .skip
        ⟨lcur, lclr, t3⟩
  | retStep {lcur lclr : Label} {v : Term} (hv : isValue v = true) :
      LIOStep ell ⟨lcur, lclr, .ret v⟩ .skip ⟨lcur, lclr, .done v⟩
  | bind {lcur lclr : Label} {v t2 : Term} :
      LIOStep ell ⟨lcur, lclr, .bind (.done v) t2⟩ .skip
        ⟨lcur, lclr, .app t2 v⟩
  | label {lcur lclr : Label} {l1 : Label} {v : Val}
      (h1 : labelLe lcur l1) (h2 : labelLe l1 lclr) :
      LIOStep ell ⟨lcur, lclr, .label (.labLit l1) (.val v)⟩ .skip
        ⟨lcur, lclr, .ret (.val (.labeled v l1))⟩
  | labelOf {lcur lclr : Label} {v : Val} {l : Label} :
      LIOStep ell ⟨lcur, lclr, .labelOf (.val (.labeled v l))⟩ .skip
        ⟨lcur, lclr, .ret (.labLit l)⟩
  | unlabel {lcur lclr : Label} {v : Val} {l : Label}
      (h : labelLe (labelJoin lcur l) lclr) :
      LIOStep ell ⟨lcur, lclr, .unlabel (.val (.labeled v l))⟩ .skip
        ⟨labelJoin lcur l, lclr, .ret (.val v)⟩
  | getLabel {lcur lclr : Label} :
      LIOStep ell ⟨lcur, lclr, .getLabel⟩ .skip
        ⟨lcur, lclr, .ret (.labLit lcur)⟩
  | getClearance {lcur lclr : Label} :
      LIOStep ell ⟨lcur, lclr, .getClearance⟩ .skip
        ⟨lcur, lclr, .ret (.labLit lclr)⟩
  | lowerClearance {lcur lclr : Label} {l1 : Label}
      (h1 : labelLe lcur l1) (h2 : labelLe l1 lclr) :
      LIOStep ell ⟨lcur, lclr, .lowerClearance (.labLit l1)⟩ .skip
        ⟨lcur, l1, .ret (.val .unit)⟩
  | labelJoinOp {lcur lclr : Label} {l1 l2 : Label} :
      LIOStep ell ⟨lcur, lclr, .joinOp (.labLit l1) (.labLit l2)⟩ .skip
        ⟨lcur, lclr, .labLit (labelJoin l1 l2)⟩
  | labelMeetOp {lcur lclr : Label} {l1 l2 : Label} :
      LIOStep ell ⟨lcur, lclr, .meetOp (.labLit l1) (.labLit l2)⟩ .skip
        ⟨lcur, lclr, .labLit (labelMeet l1 l2)⟩
  | toLabeled {lcur lclr : Label} {l1 : Label} {t : Term}
      (h1 : labelLe lcur l1) (h2 : labelLe l1 lclr) :
      LIOStep ell ⟨lcur, lclr, .toLabeled (.labLit l1) t⟩ .skip
        ⟨lcur, lclr, .comp lcur lclr l1 t⟩
  | reset {lcur lclr : Label} {l1 l3 l2 : Label} {v : Term}
      (h : labelLe lcur l2) :
      LIOStep ell ⟨lcur, lclr, .comp l1 l3 l2 (.done v)⟩ .skip
        ⟨l1, l3, .label (.labLit l2) v⟩
  | store {lcur lclr : Label} {k : Val} {v : Val} {l1 : Label}
      (h1 : labelLe lcur ell) (h2 : labelLe lcur l1) :
      LIOStep ell ⟨lcur, lclr, .store (.val k) (.val (.labeled v l1))⟩
        (.put v l1 k) ⟨lcur, lclr, .ret (.val .unit)⟩
  | fetchValid {lcur lclr : Label} {k : Val} {vd : Val} {ld : Label}
      {v : Val} {l : Label}
      (hA : availLe ell.A ld.A) (h : labelLe l ld) :
      LIOStep ell ⟨lcur, lclr, .fetch (.val k) (.val (.labeled vd ld))⟩
        (.got v l k) ⟨lcur, lclr, .ret (.val (.labeled v l))⟩
  | fetchInvalidNothing {lcur lclr : Label} {k : Val} {vd : Val} {ld : Label}
      (hA : availLe ell.A ld.A) :
      LIOStep ell ⟨lcur, lclr, .fetch (.val k) (.val (.labeled vd ld))⟩
        (.nothing k) ⟨lcur, lclr, .ret (.val (.labeled vd ld))⟩
  | fetchInvalidLabel {lcur lclr : Label} {k : Val} {vd : Val} {ld : Label}
      {v : Val} {l : Label}
      (hA : availLe ell.A ld.A) (h : ¬ labelLe l ld) :
      LIOStep ell ⟨lcur, lclr, .fetch (.val k) (.val (.labeled vd ld))⟩
        (.got v l k) ⟨lcur, lclr, .ret (.val (.labeled vd ld))⟩
  | ctx {lcur lclr lcur' lclr' : Label} {t t' : Term} {E : ECtx}
      {α : Event} (hok : E.ok = true)
      (h : LIOStep ell ⟨lcur, lclr, t⟩ α ⟨lcur', lclr', t'⟩) :
      LIOStep ell ⟨lcur, lclr, plug E t⟩ α ⟨lcur', lclr', plug E t'⟩

/-- Reachability: the reflexive-transitive closure of `LIOStep`. -/
inductive LIOReach (ell : Label) : LIOCfg → LIOCfg → Prop
  | refl {c : LIOCfg} : LIOReach ell c c
  | step {c c' c'' : LIOCfg} {α : Event} (h1 : LIOStep ell c α c')
      (h2 : LIOReach ell c' c'') : LIOReach ell c c''

/-- The ideal store `σ : key → labeled value or ⊥` (§3.1). -/
abbrev IdealStore := Val → Option (Val × Label)

/-- Update an ideal store at one key. (This Lean 4.10.0 core has no
    `Function.update`; this is the same definition.) -/
def storeUpdate (σ : IdealStore) (k : Val) (x : Val × Label) : IdealStore :=
  fun k' => if k' = k then some x else σ k'

/-- An ideal step `⟨c, σ⟩ ⇝ ⟨c′, σ′⟩` (§3.1): a pure step whose event
    is realized against the ideal store. The `fetchValid` /
    `fetchInvalidLabel` distinction lives in the underlying `LIOStep`
    derivation (which label the step returns); both consult the same
    stored entry. -/
inductive IdealStep (ell : Label) : LIOCfg × IdealStore → LIOCfg × IdealStore → Prop
  | internal {c c' : LIOCfg} {σ : IdealStore}
      (h : LIOStep ell c .skip c') :
      IdealStep ell (c, σ) (c', σ)
  | store {c c' : LIOCfg} {σ : IdealStore} {k : Val} {v : Val} {l : Label}
      (h : LIOStep ell c (.put v l k) c') :
      IdealStep ell (c, σ) (c', storeUpdate σ k (v, l))
  | fetchValid {c c' : LIOCfg} {σ : IdealStore} {k : Val} {v : Val} {l : Label}
      (hσ : σ k = some (v, l))
      (h : LIOStep ell c (.got v l k) c') :
      IdealStep ell (c, σ) (c', σ)
  | fetchInvalidNothing {c c' : LIOCfg} {σ : IdealStore} {k : Val}
      (hσ : σ k = none)
      (h : LIOStep ell c (.nothing k) c') :
      IdealStep ell (c, σ) (c', σ)
  | fetchInvalidLabel {c c' : LIOCfg} {σ : IdealStore} {k : Val} {v : Val} {l : Label}
      (hσ : σ k = some (v, l))
      (h : LIOStep ell c (.got v l k) c') :
      IdealStep ell (c, σ) (c', σ)

/-- Adversary interactions (§3.2): `skip`, `put ⟨v : l⟩ at k` (the
    adversary writes a labeled value it constructed), `corrupt v₁ … vₙ`
    (the adversary deletes keys). -/
inductive AdvInt where
  | skip : AdvInt
  | put : Val → Label → Val → AdvInt
  | corrupt : List Val → AdvInt
  deriving DecidableEq, Repr

/-- A high excursion: a chain of ideal steps starting from a high
    configuration and ending at a low one (§3.2, Low-to-High-to-Low-Step). -/
inductive HighSteps (ell : Label) : LIOCfg × IdealStore → LIOCfg × IdealStore → Prop
  | last {c c' : LIOCfg} {σ σ' : IdealStore}
      (hhigh : ¬ labelLe c.lcur ell) (hlow : labelLe c'.lcur ell)
      (h : IdealStep ell (c, σ) (c', σ')) :
      HighSteps ell (c, σ) (c', σ')
  | cons {c c' c'' : LIOCfg} {σ σ' σ'' : IdealStore}
      (hhigh : ¬ labelLe c.lcur ell)
      (h : IdealStep ell (c, σ) (c', σ'))
      (h2 : HighSteps ell (c', σ') (c'', σ'')) :
      HighSteps ell (c, σ) (c'', σ'')

/-- A key pair produced by `gen`: the pair `(pk, sk)` occurs among the
    outcomes of `gen n` for some `n`. -/
def KeyPair {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (pk : PubKey) (sk : PrivKey) : Prop :=
  ∃ n, (pk, sk) ∈ (cs.gen n).map Prod.fst

/-- Correctness of a cryptosystem, as a predicate (not a structure
    field: adding a field would break the audit's `emptyCryptosystem`
    and `constCryptosystem`). Decryption inverts encryption and
    verification accepts genuine signatures, for every generated key
    pair and every outcome of the probabilistic operations. -/
def CryptoCorrect {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey) : Prop :=
  (∀ pk sk, KeyPair cs pk sk →
    ∀ m, ∀ c ∈ (cs.enc pk m).map Prod.fst, cs.dec sk c = m) ∧
  (∀ pk sk, KeyPair cs pk sk →
    ∀ m, ∀ s ∈ (cs.sign sk m).map Prod.fst, cs.verify pk m s = true)

/-- The category key for one confidentiality/integrity category
    (a clause of a label component): the first principal in the clause
    that holds a private key in the keystore (§4.1, App. A.7). The
    paper's lazy `create_ck`/`fetch_ck` machinery is abstracted away:
    keys are resolved directly from the keystore. -/
def catKey {PubKey PrivKey : Type} (P : Keystore PubKey PrivKey)
    (cl : Clause) : Option (PubKey × PrivKey) :=
  match cl with
  | [] => none
  | p :: rest =>
      match P.lookup p with
      | some (pk, some sk) => some (pk, sk)
      | _ => catKey P rest

/-- The category keys for a list of clauses, in order, skipping
    clauses with no resolvable key (§4.1). -/
def catKeys {PubKey PrivKey : Type} (P : Keystore PubKey PrivKey)
    (cls : List Clause) : List (PubKey × PrivKey) :=
  cls.filterMap (catKey P)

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

/-- The label-level wrappers: encryption/decryption over the
    confidentiality categories, signing/verification over the integrity
    categories (§4.1). -/
def encForLabel {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey) (l : Label) : Msg → Dist Msg :=
  encLayers cs (catKeys P l.C)

def decForLabel {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey) (l : Label) : Msg → Msg :=
  decLayers cs (catKeys P l.C)

def signForLabel {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey) (l : Label) : Msg → Dist (List Signature) :=
  signLayers cs (catKeys P l.I)

def verifyForLabel {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey) (l : Label) : Msg → List Signature → Bool :=
  verifyLayers cs (catKeys P l.I)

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

/-- Serialize (§4.1): sign the encoded payload per integrity category,
    bundle the payload with its signatures, then encrypt per
    confidentiality category. -/
def serialize {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey) (l : Label)
    (v : Val) (k : Val) (n : Nat) : Dist Msg :=
  Dist.bind (signForLabel cs P l (codec.encode (v, k, n))) fun sigs =>
    encForLabel cs P l (codec.bundle (codec.encode (v, k, n)) sigs)

/-- Deserialize (§4.1): decrypt per confidentiality category, unbundle,
    decode, and check the embedded key, the version against the last
    seen version, and the integrity signatures. Returns the labeled
    value on success, `none` on any failure (missing/corrupt entry,
    replay, wrong key, bad signature). -/
def deserialize {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey) (l : Label)
    (c : Msg) (k : Val) (n : Nat) : Option (Val × Label) :=
  match codec.unbundle (decForLabel cs P l c) with
  | none => none
  | some (m, sigs) =>
      match codec.decode m with
      | none => none
      | some (v, k', n') =>
          if k' = k then
            if n ≤ n' then
              if verifyForLabel cs P l m sigs = true then some (v, l)
              else none
            else none
          else none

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

/-- Real (cryptographic) interactions: `skip`, or `put` of a ciphertext
    at a key with its label (§4, Fig. 6). The adversary's interactions
    are ciphertext puts (via the strategy) and the store's own puts. -/
inductive RealInt (Msg : Type) where
  | skip : RealInt Msg
  | putBits : Msg → Label → Val → RealInt Msg
  deriving DecidableEq, Repr

/-- A real configuration `⟨c, ℛ, V⟩` (Fig. 6): the LIO configuration,
    the distribution over interaction histories, the version map, and
    the keystore. -/
structure RealCfg (Msg PubKey PrivKey : Type) where
  cfg : LIOCfg
  inters : Dist (List (RealInt Msg))
  versions : Val → Nat
  keystore : Keystore PubKey PrivKey

/-- Map a function over the outcomes of a distribution (weights
    unchanged). -/
def distMap {α β : Type} (f : α → β) (d : Dist α) : Dist β :=
  d.map fun (a, w) => (f a, w)

/-- Store update for the real store: `Val → Option (Msg × Label)`. -/
def realUpdate {Msg : Type} (σ : Val → Option (Msg × Label)) (k : Val)
    (x : Msg × Label) : Val → Option (Msg × Label) :=
  fun k' => if k' = k then some x else σ k'

/-- The real store derived from an interaction history (§4.1, App.
    A.8): the last `putBits` at each key wins; `skip` changes nothing. -/
def realStoreOf {Msg : Type} (inters : List (RealInt Msg)) :
    Val → Option (Msg × Label) :=
  inters.foldl (fun σ i =>
    match i with
    | .skip => σ
    | .putBits c l k => realUpdate σ k (c, l)) (fun _ => none)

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

/-- One real step `⟨c, ℛ, V⟩ ⇝p ⟨c′, ℛ′, V′⟩` (Fig. 6): find the
    redex; a store redex serializes and appends a `putBits`; a fetch
    redex consults the store derived from each history `R ∈ ℛ`; an
    internal redex steps purely. A stuck configuration (no redex, or a
    failed premise) steps to itself, so the excursion idles there. -/
def realStepFn {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (ell : Label)
    (rc : RealCfg Msg PubKey PrivKey) : Dist (RealCfg Msg PubKey PrivKey) :=
  match findRedex rc.cfg.term with
  | none => Dist.pure rc
  | some (E, r) =>
      match r with
      | .store (.val k) (.val (.labeled v l1)) =>
          if labelLeDec rc.cfg.lcur ell && labelLeDec rc.cfg.lcur l1 then
            let n := rc.versions k + 1
            Dist.bind (serialize cs codec rc.keystore l1 v k n) fun c =>
              Dist.pure
                { cfg := ⟨rc.cfg.lcur, rc.cfg.lclr,
                    plug E (.ret (.val .unit))⟩,
                  inters := distMap (fun R => R ++ [.putBits c l1 k]) rc.inters,
                  versions := fun k' => if k' = k then n else rc.versions k',
                  keystore := rc.keystore }
          else Dist.pure rc
      | .fetch (.val k) (.val (.labeled vd ld)) =>
          if impDec ell.A ld.A then
            Dist.bind rc.inters fun R =>
              let σ := realStoreOf R
              match σ k with
              | none =>
                  Dist.pure { rc with cfg :=
                    ⟨rc.cfg.lcur, rc.cfg.lclr, plug E (.ret (.val (.labeled vd ld)))⟩ }
              | some (c, _l) =>
                  match deserialize cs codec rc.keystore ld c k (rc.versions k) with
                  | none =>
                      Dist.pure { rc with cfg :=
                        ⟨rc.cfg.lcur, rc.cfg.lclr, plug E (.ret (.val (.labeled vd ld)))⟩ }
                  | some (v, l') =>
                      if labelLeDec l' ld then
                        Dist.pure { rc with cfg :=
                          ⟨rc.cfg.lcur, rc.cfg.lclr, plug E (.ret (.val (.labeled v l')))⟩ }
                      else
                        Dist.pure { rc with cfg :=
                          ⟨rc.cfg.lcur, rc.cfg.lclr, plug E (.ret (.val (.labeled vd ld)))⟩ }
          else Dist.pure rc
      | _ =>
          match pureStep ell rc.cfg r with
          | some (c', .skip) =>
              Dist.pure { rc with cfg := ⟨c'.lcur, c'.lclr, plug E c'.term⟩ }
          | _ => Dist.pure rc

/-- Run real steps until the configuration is low again, or the fuel
    runs out (Fig. 5's "until low"; the fuel is a bound the paper does
    not give — it assumes programs always take `j` low steps, so the
    excursion always returns to low). If the fuel runs out first, the
    current configuration is returned as-is. -/
def runUntilLow {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (ell : Label) :
    Nat → RealCfg Msg PubKey PrivKey → Dist (RealCfg Msg PubKey PrivKey)
  | 0, rc => Dist.pure rc
  | fuel + 1, rc =>
      if labelLeDec rc.cfg.lcur ell then Dist.pure rc
      else Dist.bind (realStepFn cs codec ell rc) (runUntilLow cs codec ell fuel)

/-- One low step `↷p` (Fig. 5): apply the strategy to the interaction
    distribution, take one real step, then run until low again. -/
def lowStepFn {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (ell : Label)
    (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg)))
    (fuel : Nat) (rc : RealCfg Msg PubKey PrivKey) :
    Dist (RealCfg Msg PubKey PrivKey) :=
  Dist.bind (realStepFn cs codec ell { rc with inters := S rc.inters })
    (runUntilLow cs codec ell fuel)

/-- `j` low steps, as a distribution transformer (helper for `stepP`). -/
def stepPGo {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (ell : Label)
    (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg)))
    (fuel : Nat) : Nat → Dist (RealCfg Msg PubKey PrivKey) →
      Dist (RealCfg Msg PubKey PrivKey)
  | 0, d => d
  | j' + 1, d => stepPGo cs codec ell S fuel j' (Dist.bind d (lowStepFn cs codec ell S fuel))

/-- `step^ℓ_P` (Fig. 7, §5): `j` low steps starting from
    `⟨lcur0, Clr(P) | t⟩` with the empty interaction history and all
    versions at 0, returning a distribution over interaction
    distributions — the shape the sketch's `ClioModel.step` already
    has. The fuel per low step is fixed at 1024, a bound the paper
    does not give. -/
def stepP {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey)
    (ell : Label) (lcur0 : Label) (t : Term)
    (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg))) (j : Nat) :
    Dist (Dist (List (RealInt Msg))) :=
  let init : RealCfg Msg PubKey PrivKey :=
    { cfg := ⟨lcur0, clearanceLabel P, t⟩,
      inters := Dist.pure [],
      versions := fun _ => 0,
      keystore := P }
  distMap (fun rc => rc.inters) (stepPGo cs codec ell S 1024 j (Dist.pure init))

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

/-- The labeled values obtainable from a trace (§5.2's `Values_P(R)`):
    deserialize each `putBits` entry with version floor 0. Replay
    protection via the version map is not tracked here — this is an
    approximation used only for the `freshHighValue` test. -/
def valuesOf {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey) :
    List (RealInt Msg) → List (Val × Label)
  | [] => []
  | .skip :: rest => valuesOf cs codec P rest
  | .putBits c l k :: rest =>
      match deserialize cs codec P l c k 0 with
      | some (v, l') => (v, l') :: valuesOf cs codec P rest
      | none => valuesOf cs codec P rest

/-- Does the trace `R'` contain a valid high value for principal `p`
    (its integrity implies `p`) that the trace `R` does not? (§5.2's
    `freshHighValue`.) -/
def hasFreshHighValue {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey)
    (p : String) (R R' : List (RealInt Msg)) : Bool :=
  let vals := valuesOf cs codec P R
  let vals' := valuesOf cs codec P R'
  vals'.any fun (b, l₁) =>
    impDec l₁.I [[p]] &&
      !(vals.any fun (b', l₁') => (b' == b) && (l₁' == l₁))

/-- The concrete LIO model: the sketch's `ClioModel` with the term
    language, the LIO semantics, and the cryptographic store. This is
    the re-wiring the audit's first obstruction demands: `step` is no
    longer an arbitrary function but the real LIO semantics
    (`step^ℓ_P`), parameterised by the keystore and the store level
    `ℓ = authorityOf(P0)`. -/
def lioModel {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) :
    ClioModel Msg Msg Signature PubKey PrivKey cs where
  Label := Label
  Term := Term
  LabeledValue := Val × Label
  Strategy := Dist (List (RealInt Msg)) → Dist (List (RealInt Msg))
  Trace := List (RealInt Msg)
  Keystore := Keystore PubKey PrivKey
  genKeystore := genKeystoreOf cs
  combine := fun P1 P2 => P1 ++ P2
  pub := fun P => P.map fun (_, (pk, _)) => pk
  authorityOf := authorityLabel
  startLabel := startLabel
  lowEquiv := lowEquivC
  applyTerm := fun t (v, l) => Term.app t (.val (.labeled v l))
  step := fun P lcur0 ell t S j => stepP cs codec P ell lcur0 t S j
  freshHighValue := fun P p R R' => hasFreshHighValue cs codec P p R R'

/-- Toy message type: a plain payload or a bundled (payload,
    signatures) pair. -/
inductive ToyMsg where
  | plain : Val × Val × Nat → ToyMsg
  | bundled : Val × Val × Nat → List String → ToyMsg
  deriving DecidableEq, Repr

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

/-- Membership in a point mass. -/
theorem mem_dist_pure {α : Type} {x y : α} :
    x ∈ (Dist.pure y).map Prod.fst ↔ x = y := by
  simp [Dist.pure]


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

/-- Configuration low equivalence `=Cℓ` (App. A.5): the low clause
    (equal labels, low-equivalent terms) and the both-high clause
    (all four labels' confidentiality above `ℓ`'s; terms unconstrained). -/
inductive cfgLowEquiv (ell : Label) : LIOCfg → LIOCfg → Prop
  | low {lcur lclr : Label} {t t' : Term} (h : termLowEquivC ell t t') :
      cfgLowEquiv ell ⟨lcur, lclr, t⟩ ⟨lcur, lclr, t'⟩
  | high {lcur lclr lcur' lclr' : Label} {t t' : Term}
      (h1 : ¬ confLe lcur.C ell.C) (h2 : ¬ confLe lcur'.C ell.C)
      (h3 : ¬ confLe lclr.C ell.C) (h4 : ¬ confLe lclr'.C ell.C) :
      cfgLowEquiv ell ⟨lcur, lclr, t⟩ ⟨lcur', lclr', t'⟩

/-- Event low equivalence: `skip` with `skip`; `put`/`got` with the
    same key and label and low-equivalent labeled values; `nothing`
    with the same key. -/
inductive evLowEquivC (ell : Label) : Event → Event → Prop
  | skip : evLowEquivC ell .skip .skip
  | put {v v' : Val} {l : Label} {k : Val}
      (h : valLowEquivC ell (.labeled v l) (.labeled v' l)) :
      evLowEquivC ell (.put v l k) (.put v' l k)
  | got {v v' : Val} {l : Label} {k : Val}
      (h : valLowEquivC ell (.labeled v l) (.labeled v' l)) :
      evLowEquivC ell (.got v l k) (.got v' l k)
  | nothing {k : Val} : evLowEquivC ell (.nothing k) (.nothing k)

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

/-- The direct (non-congruence) step rules: `LIOStep` without `ctx`.
    The lock-step argument is first proved for these (where the redex
    is at the root), and the `ctx` case is reduced to it by the
    step decomposition `step_decomp`, which canonicalises every step
    as a direct step under a composed context. -/
inductive DirectStep (ell : Label) : LIOCfg → Event → LIOCfg → Prop
  | beta {lcur lclr : Label} {t1 t2 : Term} (hv : isValue t2 = true) :
      DirectStep ell ⟨lcur, lclr, .app (.lam t1) t2⟩ .skip
        ⟨lcur, lclr, Term.subst t1 0 t2⟩
  | fix {lcur lclr : Label} {t : Term} :
      DirectStep ell ⟨lcur, lclr, .fix (.lam t)⟩ .skip
        ⟨lcur, lclr, Term.subst t 0 (.fix (.lam t))⟩
  | ifTrue {lcur lclr : Label} {t2 t3 : Term} :
      DirectStep ell ⟨lcur, lclr, .if_ (.val (.bool true)) t2 t3⟩ .skip
        ⟨lcur, lclr, t2⟩
  | ifFalse {lcur lclr : Label} {t2 t3 : Term} :
      DirectStep ell ⟨lcur, lclr, .if_ (.val (.bool false)) t2 t3⟩ .skip
        ⟨lcur, lclr, t3⟩
  | retStep {lcur lclr : Label} {v : Term} (hv : isValue v = true) :
      DirectStep ell ⟨lcur, lclr, .ret v⟩ .skip ⟨lcur, lclr, .done v⟩
  | bind {lcur lclr : Label} {v t2 : Term} :
      DirectStep ell ⟨lcur, lclr, .bind (.done v) t2⟩ .skip
        ⟨lcur, lclr, .app t2 v⟩
  | label {lcur lclr : Label} {l1 : Label} {v : Val}
      (h1 : labelLe lcur l1) (h2 : labelLe l1 lclr) :
      DirectStep ell ⟨lcur, lclr, .label (.labLit l1) (.val v)⟩ .skip
        ⟨lcur, lclr, .ret (.val (.labeled v l1))⟩
  | labelOf {lcur lclr : Label} {v : Val} {l : Label} :
      DirectStep ell ⟨lcur, lclr, .labelOf (.val (.labeled v l))⟩ .skip
        ⟨lcur, lclr, .ret (.labLit l)⟩
  | unlabel {lcur lclr : Label} {v : Val} {l : Label}
      (h : labelLe (labelJoin lcur l) lclr) :
      DirectStep ell ⟨lcur, lclr, .unlabel (.val (.labeled v l))⟩ .skip
        ⟨labelJoin lcur l, lclr, .ret (.val v)⟩
  | getLabel {lcur lclr : Label} :
      DirectStep ell ⟨lcur, lclr, .getLabel⟩ .skip
        ⟨lcur, lclr, .ret (.labLit lcur)⟩
  | getClearance {lcur lclr : Label} :
      DirectStep ell ⟨lcur, lclr, .getClearance⟩ .skip
        ⟨lcur, lclr, .ret (.labLit lclr)⟩
  | lowerClearance {lcur lclr : Label} {l1 : Label}
      (h1 : labelLe lcur l1) (h2 : labelLe l1 lclr) :
      DirectStep ell ⟨lcur, lclr, .lowerClearance (.labLit l1)⟩ .skip
        ⟨lcur, l1, .ret (.val .unit)⟩
  | labelJoinOp {lcur lclr : Label} {l1 l2 : Label} :
      DirectStep ell ⟨lcur, lclr, .joinOp (.labLit l1) (.labLit l2)⟩ .skip
        ⟨lcur, lclr, .labLit (labelJoin l1 l2)⟩
  | labelMeetOp {lcur lclr : Label} {l1 l2 : Label} :
      DirectStep ell ⟨lcur, lclr, .meetOp (.labLit l1) (.labLit l2)⟩ .skip
        ⟨lcur, lclr, .labLit (labelMeet l1 l2)⟩
  | toLabeled {lcur lclr : Label} {l1 : Label} {t : Term}
      (h1 : labelLe lcur l1) (h2 : labelLe l1 lclr) :
      DirectStep ell ⟨lcur, lclr, .toLabeled (.labLit l1) t⟩ .skip
        ⟨lcur, lclr, .comp lcur lclr l1 t⟩
  | reset {lcur lclr : Label} {l1 l3 l2 : Label} {v : Term}
      (h : labelLe lcur l2) :
      DirectStep ell ⟨lcur, lclr, .comp l1 l3 l2 (.done v)⟩ .skip
        ⟨l1, l3, .label (.labLit l2) v⟩
  | store {lcur lclr : Label} {k : Val} {v : Val} {l1 : Label}
      (h1 : labelLe lcur ell) (h2 : labelLe lcur l1) :
      DirectStep ell ⟨lcur, lclr, .store (.val k) (.val (.labeled v l1))⟩
        (.put v l1 k) ⟨lcur, lclr, .ret (.val .unit)⟩
  | fetchValid {lcur lclr : Label} {k : Val} {vd : Val} {ld : Label}
      {v : Val} {l : Label}
      (hA : availLe ell.A ld.A) (h : labelLe l ld) :
      DirectStep ell ⟨lcur, lclr, .fetch (.val k) (.val (.labeled vd ld))⟩
        (.got v l k) ⟨lcur, lclr, .ret (.val (.labeled v l))⟩
  | fetchInvalidNothing {lcur lclr : Label} {k : Val} {vd : Val} {ld : Label}
      (hA : availLe ell.A ld.A) :
      DirectStep ell ⟨lcur, lclr, .fetch (.val k) (.val (.labeled vd ld))⟩
        (.nothing k) ⟨lcur, lclr, .ret (.val (.labeled vd ld))⟩
  | fetchInvalidLabel {lcur lclr : Label} {k : Val} {vd : Val} {ld : Label}
      {v : Val} {l : Label}
      (hA : availLe ell.A ld.A) (h : ¬ labelLe l ld) :
      DirectStep ell ⟨lcur, lclr, .fetch (.val k) (.val (.labeled vd ld))⟩
        (.got v l k) ⟨lcur, lclr, .ret (.val (.labeled vd ld))⟩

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

/-- The CTA experiment's trace distribution: everything in
    `ctaExperiment` before sampling the trace `R` and guessing —
    the distribution over interaction distributions `ℛ`. The hybrid
    count below ranges over its support, so the trace distribution
    is exposed here as its own definition. -/
def ctaTraceDist {cs : Cryptosystem Msg Cipher Signature PubKey PrivKey}
    (M : ClioModel Msg Cipher Signature PubKey PrivKey cs) (P0 : M.Keystore)
    (A : CTAAdversary M) (ps : List String) (j n : Nat) (b : Bool) :
    Dist (Dist M.Trace) := do
  let P' ← M.genKeystore ps n
  let P := M.combine P0 P'
  let (t, v0, v1, S, _A2) ← A (M.pub P)
  M.step P (M.startLabel P) (M.authorityOf P0)
    (M.applyTerm t (if b then v1 else v0)) S j

/-- The secret `putBits` entries of a trace, in order, as
    `(label, key, ciphertext)` triples. -/
def secretPuts {Msg : Type} (ell : Label) (R : List (RealInt Msg)) :
    List (Label × Val × Msg) :=
  R.filterMap fun i => match i with
    | .skip => none
    | .putBits c l k => if impDec ell.C l.C then none else some (l, k, c)

/-- The number of (put, layer) hybrid positions in a trace: for each
    secret `putBits` with label `l`, the number of confidentiality
    clauses of `l`. That is an upper bound on the number of encryption
    layers `serialize` actually applies — `catKeys P l.C` is a
    `filterMap` of `l.C`, so it can only be shorter — and it is stated
    with the clause count so the hybrid count below does not depend on
    the sampled keystore. -/
def hybridPositions {Msg : Type} (ell : Label) (R : List (RealInt Msg)) : Nat :=
  R.foldr (fun i acc => match i with
    | .skip => acc
    | .putBits _ l _ => if impDec ell.C l.C then acc else acc + l.C.length) 0

/-- The maximum number of hybrid positions over all traces in the
    support of a distribution over interaction distributions. -/
def maxHybridPositions {Msg : Type} (ell : Label)
    (D : Dist (Dist (List (RealInt Msg)))) : Nat :=
  D.foldr (fun (Rd, _) acc =>
    max acc (Rd.foldr (fun (R, _) acc2 => max acc2 (hybridPositions ell R)) 0)) 0

/-- The hybrid count `q(A, P0, p̃, j, n)`: the maximum number of
    (put, layer) hybrid positions over all traces in the support of
    either CTA trace distribution (the `b = false` run and the
    `b = true` run). The bound of §15.5 sums one CPA advantage per
    hybrid position, so `q` is the number of hybrid steps. -/
def hybridCount {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n : Nat) : Nat :=
  max (maxHybridPositions ((lioModel cs codec).authorityOf P0)
        (ctaTraceDist (lioModel cs codec) P0 A ps j n false))
    (maxHybridPositions ((lioModel cs codec).authorityOf P0)
        (ctaTraceDist (lioModel cs codec) P0 A ps j n true))

/-- The `(put-index, layer, label, key, ciphertext)` of the `i`-th
    hybrid position in a trace, walking the secret puts in order and
    counting encryption layers (`catKeys P l.C` per put). The layer
    is 1-based: layer 1 is the innermost encryption. `none` if `i`
    is out of range (fewer (put, layer) pairs than `i + 1`). -/
def nthHybridPositionGo {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey)
    (puts : List (Label × Val × Msg)) (i : Nat) :
    Option (Nat × Nat × Label × Val × Msg) :=
  match puts with
  | [] => none
  | (l, k, c) :: rest =>
      let layers := (catKeys P l.C).length
      if i < layers then some (0, i + 1, l, k, c)
      else match nthHybridPositionGo cs P rest (i - layers) with
        | none => none
        | some (p, layer, l', k', c') => some (p + 1, layer, l', k', c')

/-- The `i`-th hybrid position of a trace, as
    `(put-index, layer, label, key, ciphertext)`. -/
def nthHybridPosition {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey) (ell : Label) (R : List (RealInt Msg))
    (i : Nat) : Option (Nat × Nat × Label × Val × Msg) :=
  nthHybridPositionGo cs P (secretPuts ell R) i

/-- An instrumented real configuration: a real configuration plus
    the oracle query log — the messages this run's `serializeOracle`
    calls routed through the oracle (§16 header, gap (3)). The log
    is the origin record: a `putBits` whose encoded message is in
    it was signed by the program; one whose message is not in it,
    and whose `p`-category signature verifies, is a forgery. -/
structure RealCfgI (Msg PubKey PrivKey : Type) where
  rc : RealCfg Msg PubKey PrivKey
  queried : List Msg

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

/-- The hybrid trace, walking `R0` (the `v0` run's trace) and taking
    secret puts before the put `p` containing hybrid position `i`
    from `R1` (the `v1` run's trace); put `p` itself and everything
    after it come from `R0`. Readable puts and `skip`s always come
    from `R0`. If the runs misalign (different secret-put sequences,
    or `R1` runs out of secret puts), the splice falls back to `R0`'s
    entry at the offending position — the same fallback as
    `spliceTracesGo` (§15.3); the bound's truth relies on alignment
    (Step 2). -/
def hybridTraceGo {Msg : Type} (ell : Label)
    (r0 : List (RealInt Msg)) (r1secrets : List (Label × Val × Msg))
    (idx p : Nat) (acc : List (RealInt Msg)) : List (RealInt Msg) :=
  match r0 with
  | [] => acc.reverse
  | .skip :: rest =>
      hybridTraceGo ell rest r1secrets idx p (.skip :: acc)
  | .putBits c0 l0 k0 :: rest =>
      if impDec ell.C l0.C then
        hybridTraceGo ell rest r1secrets idx p (.putBits c0 l0 k0 :: acc)
      else if idx < p then
        match r1secrets with
        | [] => hybridTraceGo ell rest [] (idx + 1) p (.putBits c0 l0 k0 :: acc)
        | (l1, k1, c1) :: r1rest =>
            hybridTraceGo ell rest r1rest (idx + 1) p (.putBits c1 l1 k1 :: acc)
      else
        hybridTraceGo ell rest r1secrets (idx + 1) p (.putBits c0 l0 k0 :: acc)

/-- The `i`-th hybrid trace for the pair of runs `(R0, R1)`: the
    first `i` hybrid positions switched from the `v0` encryption to
    the `v1` encryption. Concretely, let `(p, layer)` be the `i`-th
    (put, layer) hybrid position of `R0` (`nthHybridPosition`,
    §15.3); the hybrid trace takes secret puts before put `p` from
    `R1` and the rest from `R0`. If `i` is out of range (no `i`-th
    position — the trace has fewer hybrid positions than `i + 1`),
    the hybrid trace is `R1` itself: every position has been
    switched. So `H_0` is `R0` whenever the trace has a secret put
    at all (position 0 is in put 0, nothing is taken from `R1`); if
    the trace has no secret puts there is nothing to switch and the
    fallback gives `R1`.

    Granularity (see the §17 header): the switch is at put
    granularity — the whole put containing position `i` is the
    frontier, so `hybridTrace` is constant as `i` ranges over one
    put's layers. -/
def hybridTrace {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey) (ell : Label)
    (R0 R1 : List (RealInt Msg)) (i : Nat) : List (RealInt Msg) :=
  match nthHybridPosition cs P ell R0 i with
  | none => R1
  | some (p, _, _, _, _) => hybridTraceGo ell R0 (secretPuts ell R1) 0 p []

/-- The `i`-th hybrid step distribution over traces, for a fixed
    pair of run distributions `D0`, `D1`: sample a trace from each
    run and take their `i`-th hybrid trace. -/
def hybridStepDist {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey) (ell : Label)
    (D0 D1 : Dist (List (RealInt Msg))) (i : Nat) :
    Dist (List (RealInt Msg)) :=
  Dist.bind D0 fun R0 =>
    Dist.bind D1 fun R1 =>
      Dist.pure (hybridTrace cs P ell R0 R1 i)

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

/-- The absolute difference of a fraction from itself is `≈ 0`. -/
theorem Frac.absDiff_self_equiv_zero (a : Frac) :
    Frac.absDiff a a ≈ Frac.zero := by
  have hnum : (Frac.absDiff a a).num = 0 := by
    rw [Frac.absDiff_num, Nat.sub_self, Nat.add_zero]
  show (Frac.absDiff a a).num * Frac.zero.den =
    Frac.zero.num * (Frac.absDiff a a).den
  rw [hnum]
  simp [Frac.zero]

/-- The absolute difference of a fraction from itself is `≤ 0`. -/
theorem Frac.absDiff_self_le_zero (a : Frac) :
    Frac.absDiff a a ≤ Frac.zero :=
  Frac.le_of_equiv (Frac.absDiff_self_equiv_zero a)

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

/-- The finite triangle inequality (telescoping): the absolute
    difference across a chain is at most the sum of the adjacent
    gaps. -/
theorem Frac.absDiff_chain_le_sum (p : Nat → Frac) (q : Nat) :
    Frac.absDiff (p 0) (p q) ≤
      Frac.sum ((List.range q).map fun i => Frac.absDiff (p i) (p (i + 1))) := by
  induction q with
  | zero =>
      simp only [List.range_zero, List.map_nil, Frac.sum_nil]
      exact Frac.absDiff_self_le_zero _
  | succ q ih =>
      have h1 : Frac.absDiff (p 0) (p (q + 1)) ≤
          Frac.add (Frac.absDiff (p 0) (p q))
            (Frac.absDiff (p q) (p (q + 1))) :=
        Frac.absDiff_triangle _ _ _
      have h2 : Frac.add (Frac.absDiff (p 0) (p q))
            (Frac.absDiff (p q) (p (q + 1))) ≤
          Frac.add (Frac.sum ((List.range q).map
              fun i => Frac.absDiff (p i) (p (i + 1))))
            (Frac.absDiff (p q) (p (q + 1))) :=
        Frac.add_le_add ih (Frac.le_refl _)
      have h3 : Frac.add (Frac.sum ((List.range q).map
              fun i => Frac.absDiff (p i) (p (i + 1))))
            (Frac.absDiff (p q) (p (q + 1))) =
          Frac.sum ((List.range (q + 1)).map
            fun i => Frac.absDiff (p i) (p (i + 1))) := by
        simp only [list_range_succ, List.map_append, Frac.sum_append,
          List.map_cons, List.map_nil, Frac.sum_cons, Frac.sum_nil,
          Frac.add_zero]
      rw [← h3]
      exact Frac.le_trans h1 h2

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

/-- The secret-put skeleton of a trace: the (label, key) pairs of its
    secret `putBits` entries, in order. Ciphertexts are forgotten:
    alignment is about *where* the runs store, not what they store. -/
def traceSkel {Msg : Type} (ell : Label) (R : List (RealInt Msg)) :
    List (Label × Val) :=
  (secretPuts ell R).map fun (l, k, _) => (l, k)

/-- Two trace distributions are *aligned* (Step 2's requirement) if
    every pair of traces in their supports has the same secret-put
    skeleton — the same sequence of (label, key) pairs, so that the
    `i`-th hybrid position is the same put and layer in both runs. -/
def TracesAligned {Msg : Type} (ell : Label)
    (D0 D1 : Dist (List (RealInt Msg))) : Prop :=
  ∀ R0 ∈ D0.map Prod.fst, ∀ R1 ∈ D1.map Prod.fst,
    traceSkel ell R0 = traceSkel ell R1

/-- A store/fetch key whose low equivalence is equality: a ground
    string key. The paper's typed language has keys of a key type;
    in this untyped framework the hypothesis that keys are strings
    is what the paper's Step 2 key-equality claim needs (see
    `runAlignment_counterexample` below). -/
def IsKeyVal (v : Val) : Prop := ∃ s : String, v = .str s

/-- Step-key agreement: the typing hypothesis the paper's Step 2
    key-equality claim needs. In any two low-equivalent configurations
    taking store steps (resp. fetch steps), the keys are equal ground
    strings. This is FALSE without it (`runAlignment_counterexample`
    above: high labeled keys differ across low-equivalent runs), and
    it follows from typing in the paper's typed language, where keys
    are ground string keys. The fetch clauses cover both fetch
    outcomes (`.got`, hit; `.nothing`, miss); a mixed hit/miss pair
    cannot arise under `lowEquiv_step`, whose `hα` hypothesis
    (`evLowEquivC`) has no mixed constructor. -/
def StepKeysAgree (ell : Label) : Prop :=
  ∀ (c1 c2 c1' c2' : LIOCfg) (α1 α2 : Event),
    cfgLowEquiv ell c1 c2 → LIOStep ell c1 α1 c1' → LIOStep ell c2 α2 c2' →
    (∀ (v v' : Val) (l : Label) (k1 k2 : Val),
      α1 = .put v l k1 → α2 = .put v' l k2 → k1 = k2 ∧ IsKeyVal k1) ∧
    (∀ (v v' : Val) (l : Label) (k1 k2 : Val),
      α1 = .got v l k1 → α2 = .got v' l k2 → k1 = k2 ∧ IsKeyVal k1) ∧
    (∀ (k1 k2 : Val),
      α1 = .nothing k1 → α2 = .nothing k2 → k1 = k2 ∧ IsKeyVal k1)

/-- The put index of the `i`-th hybrid position, computed directly
    from the secret-put list: the index of the put whose layers
    contain `i` (layers counted per put by `(catKeys P l.C).length`).
    This is the put component of `nthHybridPositionGo`, factored out
    so that its dependence on the label sequence alone is visible
    (`putIndexOfGo_eq_of_label_eq` below); the bridge to
    `nthHybridPosition` is `putIndexOfGo_eq_nthHybridPositionGo`. -/
def putIndexOfGo {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey)
    (puts : List (Label × Val × Msg)) (i : Nat) : Option Nat :=
  match puts with
  | [] => none
  | (l, _, _) :: rest =>
      let layers := (catKeys P l.C).length
      if i < layers then some 0
      else match putIndexOfGo cs P rest (i - layers) with
        | none => none
        | some p => some (p + 1)

/-- The put index of the `i`-th hybrid position of a trace. -/
def putIndexOf {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (P : Keystore PubKey PrivKey) (ell : Label) (R : List (RealInt Msg))
    (i : Nat) : Option Nat :=
  putIndexOfGo cs P (secretPuts ell R) i

/-- The put index of hybrid position `i` is constantly `p` across the
    sampled runs: for every sampled keystore, choice and `v0`-run
    trace distribution, every trace has its `i`-th hybrid position in
    put `p`. This is the constancy the boundary identification needs;
    §19.1's alignment (`putIndex_const_of_aligned`) is what discharges
    it — the put index depends only on the secret-put label sequence,
    which alignment fixes. -/
def PutIndexConst {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n i p : Nat) : Prop :=
  ∀ (P' : Keystore PubKey PrivKey),
    P' ∈ ((lioModel cs codec).genKeystore ps n).map Prod.fst →
    ∀ (t : Term) (v0 v1 : Val × Label)
      (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg)))
      (A2 : List (RealInt Msg) → Dist Bool),
    (t, v0, v1, S, A2) ∈
      (A ((lioModel cs codec).pub (P0 ++ P'))).map Prod.fst →
    ∀ (D0 : Dist (List (RealInt Msg))),
    D0 ∈ ((lioModel cs codec).step (P0 ++ P')
      ((lioModel cs codec).startLabel (P0 ++ P'))
      ((lioModel cs codec).authorityOf P0)
      ((lioModel cs codec).applyTerm t v0) S j).map Prod.fst →
    ∀ (R0 : List (RealInt Msg)), R0 ∈ D0.map Prod.fst →
    putIndexOf cs (P0 ++ P') ((lioModel cs codec).authorityOf P0) R0 i = some p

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

/-- Two traces have agreeing put histories: agreeing secret-put
    skeletons (so the `i`-th hybrid position is the same put in both
    runs), and for each key the most recent put agrees on label and
    is a `serialize` outcome of low-equivalent labeled values at the
    same version. This is the store invariant §19.2's `AlignedPut`
    needs, stated for whole traces rather than one hybrid position. -/
def PutHistAgree {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey)
    (ell : Label) (R0 R1 : List (RealInt Msg)) : Prop :=
  (traceSkel ell R0 = traceSkel ell R1) ∧
  (∀ k, (realStoreOf R0 k = none ↔ realStoreOf R1 k = none) ∧
    ∀ (c0 c1 : Msg) (l0 l1 : Label),
      realStoreOf R0 k = some (c0, l0) → realStoreOf R1 k = some (c1, l1) →
      l0 = l1 ∧ ∃ (v0 v1 : Val) (n : Nat),
        valLowEquivC ell (.labeled v0 l0) (.labeled v1 l1) ∧
        c0 ∈ (serialize cs codec P l0 v0 k n).map Prod.fst ∧
        c1 ∈ (serialize cs codec P l1 v1 k n).map Prod.fst)

/-- Two real configurations are aligned: low-equivalent LIO
    configurations, agreeing put histories in their interaction
    distributions, equal version functions, and the keystore `P`
    (the store invariant's `serialize` outcomes are stated w.r.t.
    `P`, and `realStepFn` never changes the keystore). -/
def AlignedRealCfg {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey)
    (ell : Label) (rc0 rc1 : RealCfg Msg PubKey PrivKey) : Prop :=
  cfgLowEquiv ell rc0.cfg rc1.cfg ∧
  (∀ R0 ∈ rc0.inters.map Prod.fst, ∀ R1 ∈ rc1.inters.map Prod.fst,
    PutHistAgree cs codec P ell R0 R1) ∧
  rc0.versions = rc1.versions ∧
  rc0.keystore = P ∧ rc1.keystore = P

/-- A strategy preserves put histories (the analogue of
    `StrategySkeletonPreserving` for the full put history, which the
    fetch agreement needs — `S` must not scramble the store history
    the fetch rule reads). -/
def StrategyPutPreserving {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey)
    (ell : Label)
    (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg))) : Prop :=
  ∀ d0 d1 : Dist (List (RealInt Msg)),
    (∀ R0 ∈ d0.map Prod.fst, ∀ R1 ∈ d1.map Prod.fst,
      PutHistAgree cs codec P ell R0 R1) →
    ∀ R0' ∈ (S d0).map Prod.fst, ∀ R1' ∈ (S d1).map Prod.fst,
      PutHistAgree cs codec P ell R0' R1'

/-- Deserialize label-binding (a crypto/codec hypothesis, in the
    spirit of `CodecLength`): decrypting a `serialize` outcome under
    a different label fails. `CryptoCorrect` says nothing about
    mismatched labels, and without this a fetch of a high-labeled
    stored value under a low fetch label could return different
    garbage in the two runs. -/
def DeserializeLabelBinding {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey) : Prop :=
  ∀ (l0 ld : Label) (v : Val) (k : Val) (n n' : Nat) (c : Msg),
    l0 ≠ ld →
    c ∈ (serialize cs codec P l0 v k n).map Prod.fst →
    deserialize cs codec P ld c k n' = none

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

/-- Well-typed LIO terms (minimal): structural everywhere, except
    store/fetch keys must be literal ground strings and compartments
    must satisfy the label ordering `l1 ⊑ l2 ⊑ l3`. -/
inductive WellTyped : Term → Prop
  | val {v : Val} : WellTyped (.val v)
  | var {n : Nat} : WellTyped (.var n)
  | lam {t : Term} (h : WellTyped t) : WellTyped (.lam t)
  | app {t1 t2 : Term} (h1 : WellTyped t1) (h2 : WellTyped t2) :
      WellTyped (.app t1 t2)
  | fix {t : Term} (h : WellTyped t) : WellTyped (.fix t)
  | if_ {t1 t2 t3 : Term} (h1 : WellTyped t1) (h2 : WellTyped t2)
      (h3 : WellTyped t3) : WellTyped (.if_ t1 t2 t3)
  | ret {t : Term} (h : WellTyped t) : WellTyped (.ret t)
  | done {t : Term} (h : WellTyped t) : WellTyped (.done t)
  | bind {t1 t2 : Term} (h1 : WellTyped t1) (h2 : WellTyped t2) :
      WellTyped (.bind t1 t2)
  | label {t1 t2 : Term} (h1 : WellTyped t1) (h2 : WellTyped t2) :
      WellTyped (.label t1 t2)
  | labelOf {t : Term} (h : WellTyped t) : WellTyped (.labelOf t)
  | unlabel {t : Term} (h : WellTyped t) : WellTyped (.unlabel t)
  | getLabel : WellTyped .getLabel
  | getClearance : WellTyped .getClearance
  | lowerClearance {t : Term} (h : WellTyped t) :
      WellTyped (.lowerClearance t)
  | toLabeled {t1 t2 : Term} (h1 : WellTyped t1) (h2 : WellTyped t2) :
      WellTyped (.toLabeled t1 t2)
  | comp {l1 l3 l2 : Label} {t : Term} (h : WellTyped t)
      (h1 : labelLe l1 l2) (h2 : labelLe l2 l3) :
      WellTyped (.comp l1 l3 l2 t)
  | store {t1 t2 : Term} (hKey : ∃ s : String, t1 = .val (.str s))
      (h2 : WellTyped t2) : WellTyped (.store t1 t2)
  | fetch {t1 t2 : Term} (hKey : ∃ s : String, t1 = .val (.str s))
      (h2 : WellTyped t2) : WellTyped (.fetch t1 t2)
  | labLit {l : Label} : WellTyped (.labLit l)
  | joinOp {t1 t2 : Term} (h1 : WellTyped t1) (h2 : WellTyped t2) :
      WellTyped (.joinOp t1 t2)
  | meetOp {t1 t2 : Term} (h1 : WellTyped t1) (h2 : WellTyped t2) :
      WellTyped (.meetOp t1 t2)

/-- A compartment entry: the labels saved when a `toLabeled` step
    created a compartment, and whether the creating step ran at a
    low current label. -/
structure CompEntry where
  savedCur : Label
  savedClr : Label
  target : Label
  createdLow : Bool
  deriving DecidableEq, Repr

/-- The entries created by one direct step, as a relation. A
    function cannot be defined by matching on a step proof (a
    `Prop`) into `Type`, so the extraction is an inductive
    predicate, one constructor per step rule: `toLabeled` creates
    exactly one entry; every other rule creates none. It is
    stated over `DirectStep`, not `LIOStep`: the `LIOStep` version
    has a `ctx` constructor whose indices contain `plug E t`, and
    `cases` on a derivation for a non-`ctx` step then fails —
    dependent elimination cannot solve `.toLabeled ... = plug E t`
    (the equation is satisfiable, with `E = .hole`, so it is not
    refutable; only the step argument discriminates, and `cases`
    unifies the configuration indices first). Over `DirectStep`
    there is no context constructor, so every index is a
    constructor term and `cases` discharges mismatches by
    no-confusion (`stepEntriesD_functional`). -/
inductive StepEntriesD (ell : Label) : ∀ {c c' : LIOCfg} {α : Event},
    DirectStep ell c α c' → List CompEntry → Prop
  | toLabeled {lcur lclr : Label} {l1 : Label} {t : Term}
      (h1 : labelLe lcur l1) (h2 : labelLe l1 lclr) :
      StepEntriesD ell (@DirectStep.toLabeled ell lcur lclr l1 t h1 h2)
        [{ savedCur := lcur, savedClr := lclr, target := l1,
           createdLow := labelLeDec lcur ell }]
  | beta {lcur lclr : Label} {t1 t2 : Term} (hv : isValue t2 = true) :
      StepEntriesD ell (@DirectStep.beta ell lcur lclr t1 t2 hv) []
  | fix {lcur lclr : Label} {t : Term} :
      StepEntriesD ell (@DirectStep.fix ell lcur lclr t) []
  | ifTrue {lcur lclr : Label} {t2 t3 : Term} :
      StepEntriesD ell (@DirectStep.ifTrue ell lcur lclr t2 t3) []
  | ifFalse {lcur lclr : Label} {t2 t3 : Term} :
      StepEntriesD ell (@DirectStep.ifFalse ell lcur lclr t2 t3) []
  | retStep {lcur lclr : Label} {v : Term} (hv : isValue v = true) :
      StepEntriesD ell (@DirectStep.retStep ell lcur lclr v hv) []
  | bind {lcur lclr : Label} {v t2 : Term} :
      StepEntriesD ell (@DirectStep.bind ell lcur lclr v t2) []
  | label {lcur lclr : Label} {l1 : Label} {v : Val}
      (h1 : labelLe lcur l1) (h2 : labelLe l1 lclr) :
      StepEntriesD ell (@DirectStep.label ell lcur lclr l1 v h1 h2) []
  | labelOf {lcur lclr : Label} {v : Val} {l : Label} :
      StepEntriesD ell (@DirectStep.labelOf ell lcur lclr v l) []
  | unlabel {lcur lclr : Label} {v : Val} {l : Label}
      (h : labelLe (labelJoin lcur l) lclr) :
      StepEntriesD ell (@DirectStep.unlabel ell lcur lclr v l h) []
  | getLabel {lcur lclr : Label} :
      StepEntriesD ell (@DirectStep.getLabel ell lcur lclr) []
  | getClearance {lcur lclr : Label} :
      StepEntriesD ell (@DirectStep.getClearance ell lcur lclr) []
  | lowerClearance {lcur lclr : Label} {l1 : Label}
      (h1 : labelLe lcur l1) (h2 : labelLe l1 lclr) :
      StepEntriesD ell (@DirectStep.lowerClearance ell lcur lclr l1 h1 h2) []
  | labelJoinOp {lcur lclr : Label} {l1 l2 : Label} :
      StepEntriesD ell (@DirectStep.labelJoinOp ell lcur lclr l1 l2) []
  | labelMeetOp {lcur lclr : Label} {l1 l2 : Label} :
      StepEntriesD ell (@DirectStep.labelMeetOp ell lcur lclr l1 l2) []
  | reset {lcur lclr : Label} {l1 l3 l2 : Label} {v : Term}
      (h : labelLe lcur l2) :
      StepEntriesD ell (@DirectStep.reset ell lcur lclr l1 l3 l2 v h) []
  | store {lcur lclr : Label} {k : Val} {v : Val} {l1 : Label}
      (h1 : labelLe lcur ell) (h2 : labelLe lcur l1) :
      StepEntriesD ell (@DirectStep.store ell lcur lclr k v l1 h1 h2) []
  | fetchValid {lcur lclr : Label} {k : Val} {vd : Val} {ld : Label}
      {v : Val} {l : Label}
      (hA : availLe ell.A ld.A) (h : labelLe l ld) :
      StepEntriesD ell (@DirectStep.fetchValid ell lcur lclr k vd ld v l hA h) []
  | fetchInvalidNothing {lcur lclr : Label} {k : Val} {vd : Val} {ld : Label}
      (hA : availLe ell.A ld.A) :
      StepEntriesD ell (@DirectStep.fetchInvalidNothing ell lcur lclr k vd ld hA) []
  | fetchInvalidLabel {lcur lclr : Label} {k : Val} {vd : Val} {ld : Label}
      {v : Val} {l : Label}
      (hA : availLe ell.A ld.A) (h : ¬ labelLe l ld) :
      StepEntriesD ell
        (@DirectStep.fetchInvalidLabel ell lcur lclr k vd ld v l hA h) []

/-- The compartment-creation history of a run: `CompHist ell c0 c H`
    says that along some run from `c0` to `c`, the compartments
    created (in order) are exactly `H`. Each step contributes the
    entries of its direct step, via the canonical decomposition
    (`step_decomp`): the `LIOStep` version of the extraction cannot
    be made functional, so the history stores the direct step `d`
    explicitly. -/
inductive CompHist (ell : Label) : LIOCfg → LIOCfg → List CompEntry → Prop
  | refl {c : LIOCfg} : CompHist ell c c []
  | step {c c' c'' : LIOCfg} {α : Event} {H e : List CompEntry}
      {E : ECtx} {r r' : Term}
      (h : LIOStep ell c α c')
      (hsrc : c.term = plug E r) (htgt : c'.term = plug E r')
      (hok : E.ok = true)
      (d : DirectStep ell ⟨c.lcur, c.lclr, r⟩ α ⟨c'.lcur, c'.lclr, r'⟩)
      (he : StepEntriesD ell d e)
      (hH : CompHist ell c' c'' H) :
      CompHist ell c c'' (e ++ H)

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

/-- A context is clean when every stored subterm has no compartment
    triples: no compartment sits in a position `findRedex` never
    descends into (an `if_` branch, a `bind`/`toLabeled` second
    argument, a value stored in a right frame). -/
def ECtxClean : ECtx → Bool
  | .hole => true
  | .appL E t2 => ECtxClean E && (compTriples t2).isEmpty
  | .appR v E => (compTriples v).isEmpty && ECtxClean E
  | .ifC E t2 t3 => ECtxClean E && (compTriples t2).isEmpty && (compTriples t3).isEmpty
  | .bindL E t2 => ECtxClean E && (compTriples t2).isEmpty
  | .labelL E t2 => ECtxClean E && (compTriples t2).isEmpty
  | .labelR v E => (compTriples v).isEmpty && ECtxClean E
  | .labelOfC E => ECtxClean E
  | .unlabelC E => ECtxClean E
  | .lowerClearanceC E => ECtxClean E
  | .toLabeledL E t2 => ECtxClean E && (compTriples t2).isEmpty
  | .compC _ _ _ E => ECtxClean E
  | .storeL E t2 => ECtxClean E && (compTriples t2).isEmpty
  | .storeR v E => (compTriples v).isEmpty && ECtxClean E
  | .fetchL E t2 => ECtxClean E && (compTriples t2).isEmpty
  | .fetchR v E => (compTriples v).isEmpty && ECtxClean E
  | .joinL E t2 => ECtxClean E && (compTriples t2).isEmpty
  | .joinR v E => (compTriples v).isEmpty && ECtxClean E
  | .meetL E t2 => ECtxClean E && (compTriples t2).isEmpty
  | .meetR v E => (compTriples v).isEmpty && ECtxClean E

/-- The compartment-path invariant: the redex context is clean
    (every stored subterm compartment-free) and the redex itself
    carries at most one compartment — its own completion, as
    `.comp l1 l3 l2 (.done v)` with a compartment-free result.
    (The second disjunct's `compTriples v = []` is what makes the
    reset case of `stack_oneStep` read off the ending triple.) -/
def PathClean (t : Term) : Prop :=
  ∀ E r, findRedex t = some (E, r) →
    ECtxClean E = true ∧
      (compTriples r = [] ∨ ∃ l1 l3 l2 v, r = .comp l1 l3 l2 (.done v) ∧ compTriples v = [])

/-- A findRedex-driven step: the step is taken at the redex
    `findRedex` returns, by a `DirectStep`, and the new term is
    the old context plugged with the step result. (The actual runs
    — `realStepFn`, `stepP` — are findRedex-driven; an arbitrary
    `LIOStep` may step at a different context, which is why the
    stack discipline is stated here and not over `LIOStep`.) -/
def FRStep (ell : Label) (c : LIOCfg) (α : Event) (c' : LIOCfg) : Prop :=
  ∃ E r r', findRedex c.term = some (E, r) ∧
    DirectStep ell ⟨c.lcur, c.lclr, r⟩ α ⟨c'.lcur, c'.lclr, r'⟩ ∧
    c'.term = plug E r'

/-- FindRedex-driven reachability (transitive closure of `FRStep`). -/
inductive FRReach (ell : Label) : LIOCfg → LIOCfg → Prop
  | refl {c : LIOCfg} : FRReach ell c c
  | step {c c' c'' : LIOCfg} {α : Event} (h : FRStep ell c α c')
      (h2 : FRReach ell c' c'') : FRReach ell c c''

/-- A high excursion, findRedex-driven: steps at a high current
    label until a step restores a low current label. This mirrors
    `HighSteps` (which is `IdealStep`-based); the bridge from an
    `IdealStep` excursion to this form — every step of an actual
    run is at the `findRedex` redex — belongs to the `runAlignment`
    induction, not to this section. -/
inductive HighFRExcursion (ell : Label) : LIOCfg → LIOCfg → Prop
  | last {c c' : LIOCfg} {α : Event}
      (hhigh : ¬ labelLe c.lcur ell) (hlow : labelLe c'.lcur ell)
      (h : FRStep ell c α c') : HighFRExcursion ell c c'
  | cons {c c' c'' : LIOCfg} {α : Event}
      (hhigh : ¬ labelLe c.lcur ell)
      (h : FRStep ell c α c')
      (h2 : HighFRExcursion ell c' c'') : HighFRExcursion ell c c''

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

/-- The boundary invariant between low steps: either aligned
    (low, `AlignedRealCfg`, path-clean) or post-reset (both
    configurations are `⟨l1, l3, plug E (.label (.labLit l2)
    (.val w))⟩` with agreeing contexts, type-tag, high `l2`, and
    agreeing put histories / versions / keystore). -/
inductive BoundaryAlign {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey)
    (ell : Label) (rc0 rc1 : RealCfg Msg PubKey PrivKey) : Prop
  | aligned (hA : AlignedRealCfg cs codec P ell rc0 rc1)
      (hLow : labelLeDec rc0.cfg.lcur ell = true)
      (hP0 : PathClean rc0.cfg.term) (hP1 : PathClean rc1.cfg.term) :
      BoundaryAlign cs codec P ell rc0 rc1
  | postReset {l1 l3 l2 : Label} {E0 E1 : ECtx} {w0 w1 : Val}
      (hT0 : rc0.cfg = ⟨l1, l3, plug E0 (.label (.labLit l2) (.val w0))⟩)
      (hT1 : rc1.cfg = ⟨l1, l3, plug E1 (.label (.labLit l2) (.val w1))⟩)
      (hOk0 : E0.ok = true) (hOk1 : E1.ok = true)
      (hCtx : ctxLowEquivC ell E0 E1)
      (hType : valType w0 = valType w1)
      (h2high : ¬ confLe l2.C ell.C)
      (hLow1 : labelLeDec l1 ell = true)
      (hPut : ∀ R0 ∈ rc0.inters.map Prod.fst, ∀ R1 ∈ rc1.inters.map Prod.fst,
        PutHistAgree cs codec P ell R0 R1)
      (hVer : rc0.versions = rc1.versions)
      (hKs0 : rc0.keystore = P) (hKs1 : rc1.keystore = P)
      (hP0 : PathClean rc0.cfg.term) (hP1 : PathClean rc1.cfg.term) :
      BoundaryAlign cs codec P ell rc0 rc1

/-- `Dist.bind_pure_left` in `Dist.bind` form, for `simp`/`rw` on
    goals written with `Dist.bind` (the lemma itself is stated with
    `>>=`, i.e. `Bind.bind`, which does not match `Dist.bind`
    syntactically). -/
theorem Dist.bind_pure_left_dist {α β : Type} (a : α) (f : α → Dist β) :
    Dist.bind (Dist.pure a) f = f a := Dist.bind_pure_left a f

/-- The two runs' traces are skeleton-aligned for every sampled
    keystore and choice: the experiment-level form of `TracesAligned`,
    as `runAlignment_cond` (§27) delivers it. Carried as a named
    hypothesis so the gap bound's alignment requirement is explicit
    and dischargeable (`runsAligned_of_runAlignment`). -/
def RunsAligned {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n : Nat) : Prop :=
  ∀ (P' : Keystore PubKey PrivKey),
    P' ∈ ((lioModel cs codec).genKeystore ps n).map Prod.fst →
    ∀ (t : Term) (v0 v1 : Val × Label)
      (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg)))
      (A2 : List (RealInt Msg) → Dist Bool),
    (t, v0, v1, S, A2) ∈ (A ((lioModel cs codec).pub (P0 ++ P'))).map Prod.fst →
    ∀ (D0 D1 : Dist (List (RealInt Msg))),
    D0 ∈ ((lioModel cs codec).step (P0 ++ P')
      ((lioModel cs codec).startLabel (P0 ++ P'))
      ((lioModel cs codec).authorityOf P0)
      ((lioModel cs codec).applyTerm t v0) S j).map Prod.fst →
    D1 ∈ ((lioModel cs codec).step (P0 ++ P')
      ((lioModel cs codec).startLabel (P0 ++ P'))
      ((lioModel cs codec).authorityOf P0)
      ((lioModel cs codec).applyTerm t v1) S j).map Prod.fst →
    TracesAligned ((lioModel cs codec).authorityOf P0) D0 D1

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

/-- The put index of hybrid position `i` is constantly `p`, and of
    `i + 1` constantly `p` or `p + 1`, for every in-range `i`
    (`1 ≤ i`, `i + 1 < q`). This is the constancy the in-range gap
    bound (`hybridGap_le_cpa_in_range_B`, §30) needs, packaged as
    one hypothesis over the whole range. Dischargeable per position
    from `RunsAligned` via `putIndexConst_of_runsAligned` (§28),
    modulo the uniformity gap recorded there: the same `p` must
    work for all choices. -/
def GapConstInRange {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec)) (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j n : Nat) : Prop :=
  ∀ i, 1 ≤ i → i + 1 < hybridCount cs codec A P0 ps j n →
    ∃ p, PutIndexConst cs codec A P0 ps j n i p ∧
      (PutIndexConst cs codec A P0 ps j n (i + 1) p ∨
       PutIndexConst cs codec A P0 ps j n (i + 1) (p + 1))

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

/-- Multiplication is monotone in the left argument. -/
theorem Frac.mul_le_mul_right {w a b : Frac} (h : a ≤ b) :
    Frac.mul a w ≤ Frac.mul b w := by
  show a.num * w.num * (b.den * w.den) ≤ b.num * w.num * (a.den * w.den)
  calc a.num * w.num * (b.den * w.den)
      = (w.num * w.den) * (a.num * b.den) := by ac_rfl
    _ ≤ (w.num * w.den) * (b.num * a.den) :=
        Nat.mul_le_mul (Nat.le_refl _) h
    _ = b.num * w.num * (a.den * w.den) := by ac_rfl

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

/-- Types for the LIO term language: ground types (`unit`, `bool`,
    `str`, `pair`, `labeled`), label literals, functions, and
    computations. -/
inductive Ty where
  | unit : Ty
  | bool : Ty
  | str : Ty
  | pair : Ty → Ty → Ty
  | labeled : Ty → Ty
  | label : Ty
  | fn : Ty → Ty → Ty
  | lio : Ty → Ty
  deriving DecidableEq, Repr

/-- The type of a ground value. -/
def valTy : Val → Ty
  | .unit => .unit
  | .bool _ => .bool
  | .str _ => .str
  | .pair v1 v2 => .pair (valTy v1) (valTy v2)
  | .labeled v _ => .labeled (valTy v)

/-- Ground types: the types that may cross a compartment boundary
    (returned by a `toLabeled` body). Functions, labels, and
    computations are not ground. -/
inductive Ground : Ty → Prop
  | unit : Ground .unit
  | bool : Ground .bool
  | str : Ground .str
  | pair {τ1 τ2 : Ty} (h1 : Ground τ1) (h2 : Ground τ2) :
      Ground (.pair τ1 τ2)
  | labeled {τ : Ty} (h : Ground τ) : Ground (.labeled τ)

/-- Typed LIO terms. -/
inductive Typed : List Ty → Term → Ty → Prop
  | val {Γ : List Ty} {v : Val} : Typed Γ (.val v) (valTy v)
  | var {Γ : List Ty} {n : Nat} {τ : Ty} (h : Γ[n]? = some τ) :
      Typed Γ (.var n) τ
  | lam {Γ : List Ty} {t : Term} {τ1 τ2 : Ty}
      (h : Typed (τ1 :: Γ) t τ2) : Typed Γ (.lam t) (.fn τ1 τ2)
  | app {Γ : List Ty} {t1 t2 : Term} {τ1 τ2 : Ty}
      (h1 : Typed Γ t1 (.fn τ1 τ2)) (h2 : Typed Γ t2 τ1) :
      Typed Γ (.app t1 t2) τ2
  | fix {Γ : List Ty} {t : Term} {τ : Ty}
      (h : Typed Γ t (.fn τ τ)) : Typed Γ (.fix t) τ
  | if_ {Γ : List Ty} {t1 t2 t3 : Term} {τ : Ty}
      (h1 : Typed Γ t1 .bool) (h2 : Typed Γ t2 τ) (h3 : Typed Γ t3 τ) :
      Typed Γ (.if_ t1 t2 t3) τ
  | ret {Γ : List Ty} {t : Term} {τ : Ty} (h : Typed Γ t τ) :
      Typed Γ (.ret t) (.lio τ)
  | done {Γ : List Ty} {t : Term} {τ : Ty} (h : Typed Γ t τ)
      (hv : isValue t = true) : Typed Γ (.done t) (.lio τ)
  | bind {Γ : List Ty} {t1 t2 : Term} {τ1 τ2 : Ty}
      (h1 : Typed Γ t1 (.lio τ1)) (h2 : Typed Γ t2 (.fn τ1 (.lio τ2))) :
      Typed Γ (.bind t1 t2) (.lio τ2)
  | label {Γ : List Ty} {t1 t2 : Term} {τ : Ty}
      (h1 : Typed Γ t1 .label) (h2 : Typed Γ t2 τ) :
      Typed Γ (.label t1 t2) (.lio (.labeled τ))
  | labelOf {Γ : List Ty} {t : Term} {τ : Ty}
      (h : Typed Γ t (.labeled τ)) : Typed Γ (.labelOf t) (.lio .label)
  | unlabel {Γ : List Ty} {t : Term} {τ : Ty}
      (h : Typed Γ t (.labeled τ)) : Typed Γ (.unlabel t) (.lio τ)
  | getLabel {Γ : List Ty} : Typed Γ .getLabel (.lio .label)
  | getClearance {Γ : List Ty} : Typed Γ .getClearance (.lio .label)
  | lowerClearance {Γ : List Ty} {t : Term}
      (h : Typed Γ t .label) : Typed Γ (.lowerClearance t) (.lio .unit)
  | toLabeled {Γ : List Ty} {t1 t2 : Term} {τ : Ty}
      (h1 : Typed Γ t1 .label) (h2 : Typed Γ t2 (.lio τ)) (hg : Ground τ) :
      Typed Γ (.toLabeled t1 t2) (.lio (.labeled τ))
  | comp {Γ : List Ty} {l1 l3 l2 : Label} {t : Term} {τ : Ty}
      (h : Typed Γ t (.lio τ)) (hg : Ground τ)
      (h1 : labelLe l1 l2) (h2 : labelLe l2 l3) :
      Typed Γ (.comp l1 l3 l2 t) (.lio (.labeled τ))
  | store {Γ : List Ty} {t1 t2 : Term} {τ : Ty}
      (hKey : ∃ s : String, t1 = .val (.str s))
      (h2 : Typed Γ t2 (.labeled τ)) :
      Typed Γ (.store t1 t2) (.lio .unit)
  | fetch {Γ : List Ty} {t1 t2 : Term} {τ : Ty}
      (hKey : ∃ s : String, t1 = .val (.str s))
      (h2 : Typed Γ t2 (.labeled τ)) :
      Typed Γ (.fetch t1 t2) (.lio (.labeled τ))
  | labLit {Γ : List Ty} {l : Label} : Typed Γ (.labLit l) .label
  | joinOp {Γ : List Ty} {t1 t2 : Term}
      (h1 : Typed Γ t1 .label) (h2 : Typed Γ t2 .label) :
      Typed Γ (.joinOp t1 t2) .label
  | meetOp {Γ : List Ty} {t1 t2 : Term}
      (h1 : Typed Γ t1 .label) (h2 : Typed Γ t2 .label) :
      Typed Γ (.meetOp t1 t2) .label

/-- Shifting preserves valuedness. -/
theorem isValue_shift {c : Nat} {t : Term} (h : isValue t = true) :
    isValue (Term.shift c t) = true := by
  cases t <;> simp [Term.shift, isValue] at h ⊢

/-- Substituting preserves valuedness. -/
theorem isValue_subst {t : Term} {n : Nat} {s : Term}
    (h : isValue t = true) : isValue (Term.subst t n s) = true := by
  cases t <;> simp [Term.subst, isValue] at h ⊢

/-- A side-type list is the list of the types of a side-term list
    (in the same context). -/
inductive SidesTyped : List Ty → List Term → List Ty → Prop
  | nil {Γ : List Ty} : SidesTyped Γ [] []
  | cons {Γ : List Ty} {t : Term} {τ : Ty} {ts : List Term} {ss : List Ty}
      (h : Typed Γ t τ) (hs : SidesTyped Γ ts ss) :
      SidesTyped Γ (t :: ts) (τ :: ss)

/-- A context has a structurally undetermined frame: `labelOfC`
    (the `labelOf` rule's argument type is unconstrained by its
    result type) or `storeR` (a `storeR` plug is a literal key).
    At such a frame the hole's type is not a function of the whole
    term's type at all, so `typed_plug_holeTy_exists` reports it
    instead of a computed hole type. -/
def HasUndetFrame : ECtx → Prop
  | .labelOfC _ => True
  | .storeR _ _ => True
  | .appL E _ => HasUndetFrame E
  | .appR _ E => HasUndetFrame E
  | .ifC E _ _ => HasUndetFrame E
  | .bindL E _ => HasUndetFrame E
  | .labelL E _ => HasUndetFrame E
  | .labelR _ E => HasUndetFrame E
  | .unlabelC E => HasUndetFrame E
  | .lowerClearanceC E => HasUndetFrame E
  | .toLabeledL E _ => HasUndetFrame E
  | .compC _ _ _ E => HasUndetFrame E
  | .storeL E _ => HasUndetFrame E
  | .fetchL E _ => HasUndetFrame E
  | .fetchR _ E => HasUndetFrame E
  | .joinL E _ => HasUndetFrame E
  | .joinR _ E => HasUndetFrame E
  | .meetL E _ => HasUndetFrame E
  | .meetR _ E => HasUndetFrame E
  | .hole => False


/-- `deserialize` returns the label it was given: the result label is
    the argument label. -/
theorem deserialize_label {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey)
    (l : Label) (c : Msg) (k : Val) (n : Nat)
    (v : Val) (l' : Label)
    (h : deserialize cs codec P l c k n = some (v, l')) : l' = l := by
  unfold deserialize at h
  cases hunb : codec.unbundle (decForLabel cs P l c) with
  | none => simp [hunb] at h
  | some ms =>
      obtain ⟨m, sigs⟩ := ms
      cases hdec : codec.decode m with
      | none => simp [hunb, hdec] at h
      | some x =>
          obtain ⟨v2, k2, n2⟩ := x
          by_cases hk : k2 = k
          · by_cases hn : n ≤ n2
            · by_cases hv : verifyForLabel cs P l m sigs = true
              · have heq : (v2, l) = (v, l') := by
                  apply Option.some.inj
                  simpa [hunb, hdec, hk, hn, hv] using h
                exact (congrArg Prod.snd heq).symm
              · simp [hunb, hdec, hk, hn, hv] at h
            · simp [hunb, hdec, hk, hn] at h
          · simp [hunb, hdec, hk] at h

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

/-- Store-typed LIO terms: `Typed` plus the store discipline. -/
inductive STyped (Sig : Val → Ty) : List Ty → Term → Ty → Prop
  | val {Γ : List Ty} {v : Val} : STyped Sig Γ (.val v) (valTy v)
  | var {Γ : List Ty} {n : Nat} {τ : Ty} (h : Γ[n]? = some τ) :
      STyped Sig Γ (.var n) τ
  | lam {Γ : List Ty} {t : Term} {τ1 τ2 : Ty}
      (h : STyped Sig (τ1 :: Γ) t τ2) : STyped Sig Γ (.lam t) (.fn τ1 τ2)
  | app {Γ : List Ty} {t1 t2 : Term} {τ1 τ2 : Ty}
      (h1 : STyped Sig Γ t1 (.fn τ1 τ2)) (h2 : STyped Sig Γ t2 τ1) :
      STyped Sig Γ (.app t1 t2) τ2
  | fix {Γ : List Ty} {t : Term} {τ : Ty}
      (h : STyped Sig Γ t (.fn τ τ)) : STyped Sig Γ (.fix t) τ
  | if_ {Γ : List Ty} {t1 t2 t3 : Term} {τ : Ty}
      (h1 : STyped Sig Γ t1 .bool) (h2 : STyped Sig Γ t2 τ) (h3 : STyped Sig Γ t3 τ) :
      STyped Sig Γ (.if_ t1 t2 t3) τ
  | ret {Γ : List Ty} {t : Term} {τ : Ty} (h : STyped Sig Γ t τ) :
      STyped Sig Γ (.ret t) (.lio τ)
  | done {Γ : List Ty} {t : Term} {τ : Ty} (h : STyped Sig Γ t τ)
      (hv : isValue t = true) : STyped Sig Γ (.done t) (.lio τ)
  | bind {Γ : List Ty} {t1 t2 : Term} {τ1 τ2 : Ty}
      (h1 : STyped Sig Γ t1 (.lio τ1)) (h2 : STyped Sig Γ t2 (.fn τ1 (.lio τ2))) :
      STyped Sig Γ (.bind t1 t2) (.lio τ2)
  | label {Γ : List Ty} {t1 t2 : Term} {τ : Ty}
      (h1 : STyped Sig Γ t1 .label) (h2 : STyped Sig Γ t2 τ) :
      STyped Sig Γ (.label t1 t2) (.lio (.labeled τ))
  | labelOf {Γ : List Ty} {t : Term} {τ : Ty}
      (h : STyped Sig Γ t (.labeled τ)) : STyped Sig Γ (.labelOf t) (.lio .label)
  | unlabel {Γ : List Ty} {t : Term} {τ : Ty}
      (h : STyped Sig Γ t (.labeled τ)) : STyped Sig Γ (.unlabel t) (.lio τ)
  | getLabel {Γ : List Ty} : STyped Sig Γ .getLabel (.lio .label)
  | getClearance {Γ : List Ty} : STyped Sig Γ .getClearance (.lio .label)
  | lowerClearance {Γ : List Ty} {t : Term}
      (h : STyped Sig Γ t .label) : STyped Sig Γ (.lowerClearance t) (.lio .unit)
  | toLabeled {Γ : List Ty} {t1 t2 : Term} {τ : Ty}
      (h1 : STyped Sig Γ t1 .label) (h2 : STyped Sig Γ t2 (.lio τ)) (hg : Ground τ) :
      STyped Sig Γ (.toLabeled t1 t2) (.lio (.labeled τ))
  | comp {Γ : List Ty} {l1 l3 l2 : Label} {t : Term} {τ : Ty}
      (h : STyped Sig Γ t (.lio τ)) (hg : Ground τ)
      (h1 : labelLe l1 l2) (h2 : labelLe l2 l3) :
      STyped Sig Γ (.comp l1 l3 l2 t) (.lio (.labeled τ))
  | store {Γ : List Ty} {t1 t2 : Term} {τ : Ty}
      (hKey : ∃ s : String, t1 = .val (.str s) ∧ τ = Sig (.str s))
      (h2 : STyped Sig Γ t2 (.labeled τ)) :
      STyped Sig Γ (.store t1 t2) (.lio .unit)
  | fetch {Γ : List Ty} {t1 t2 : Term} {τ : Ty}
      (hKey : ∃ s : String, t1 = .val (.str s) ∧ τ = Sig (.str s))
      (h2 : STyped Sig Γ t2 (.labeled τ)) :
      STyped Sig Γ (.fetch t1 t2) (.lio (.labeled τ))
  | labLit {Γ : List Ty} {l : Label} : STyped Sig Γ (.labLit l) .label
  | joinOp {Γ : List Ty} {t1 t2 : Term}
      (h1 : STyped Sig Γ t1 .label) (h2 : STyped Sig Γ t2 .label) :
      STyped Sig Γ (.joinOp t1 t2) .label
  | meetOp {Γ : List Ty} {t1 t2 : Term}
      (h1 : STyped Sig Γ t1 .label) (h2 : STyped Sig Γ t2 .label) :
      STyped Sig Γ (.meetOp t1 t2) .label

/-- Two terms with structurally agreeing typing derivations at
    the same type: the relational form of `Typed`. -/
inductive TypedAgree : List Ty → Term → Term → Ty → Prop
  | val {Γ : List Ty} {v v' : Val} (h : valTy v = valTy v') :
      TypedAgree Γ (.val v) (.val v') (valTy v)
  | var {Γ : List Ty} {n : Nat} {τ : Ty} (h : Γ[n]? = some τ) :
      TypedAgree Γ (.var n) (.var n) τ
  | lam {Γ : List Ty} {t t' : Term} {τ1 τ2 : Ty}
      (h : TypedAgree (τ1 :: Γ) t t' τ2) :
      TypedAgree Γ (.lam t) (.lam t') (.fn τ1 τ2)
  | app {Γ : List Ty} {t1 t2 t1' t2' : Term} {τ1 τ2 : Ty}
      (h1 : TypedAgree Γ t1 t1' (.fn τ1 τ2)) (h2 : TypedAgree Γ t2 t2' τ1) :
      TypedAgree Γ (.app t1 t2) (.app t1' t2') τ2
  | fix {Γ : List Ty} {t t' : Term} {τ : Ty}
      (h : TypedAgree Γ t t' (.fn τ τ)) :
      TypedAgree Γ (.fix t) (.fix t') τ
  | if_ {Γ : List Ty} {t1 t2 t3 t1' t2' t3' : Term} {τ : Ty}
      (h1 : TypedAgree Γ t1 t1' .bool) (h2 : TypedAgree Γ t2 t2' τ)
      (h3 : TypedAgree Γ t3 t3' τ) :
      TypedAgree Γ (.if_ t1 t2 t3) (.if_ t1' t2' t3') τ
  | ret {Γ : List Ty} {t t' : Term} {τ : Ty} (h : TypedAgree Γ t t' τ) :
      TypedAgree Γ (.ret t) (.ret t') (.lio τ)
  | done {Γ : List Ty} {t t' : Term} {τ : Ty} (h : TypedAgree Γ t t' τ)
      (hv : isValue t = true) (hv' : isValue t' = true) :
      TypedAgree Γ (.done t) (.done t') (.lio τ)
  | bind {Γ : List Ty} {t1 t2 t1' t2' : Term} {τ1 τ2 : Ty}
      (h1 : TypedAgree Γ t1 t1' (.lio τ1))
      (h2 : TypedAgree Γ t2 t2' (.fn τ1 (.lio τ2))) :
      TypedAgree Γ (.bind t1 t2) (.bind t1' t2') (.lio τ2)
  | label {Γ : List Ty} {t1 t2 t1' t2' : Term} {τ : Ty}
      (h1 : TypedAgree Γ t1 t1' .label) (h2 : TypedAgree Γ t2 t2' τ) :
      TypedAgree Γ (.label t1 t2) (.label t1' t2') (.lio (.labeled τ))
  | labelOf {Γ : List Ty} {t t' : Term} {τ : Ty}
      (h : TypedAgree Γ t t' (.labeled τ)) :
      TypedAgree Γ (.labelOf t) (.labelOf t') (.lio .label)
  | unlabel {Γ : List Ty} {t t' : Term} {τ : Ty}
      (h : TypedAgree Γ t t' (.labeled τ)) :
      TypedAgree Γ (.unlabel t) (.unlabel t') (.lio τ)
  | getLabel {Γ : List Ty} : TypedAgree Γ .getLabel .getLabel (.lio .label)
  | getClearance {Γ : List Ty} :
      TypedAgree Γ .getClearance .getClearance (.lio .label)
  | lowerClearance {Γ : List Ty} {t t' : Term}
      (h : TypedAgree Γ t t' .label) :
      TypedAgree Γ (.lowerClearance t) (.lowerClearance t') (.lio .unit)
  | toLabeled {Γ : List Ty} {t1 t2 t1' t2' : Term} {τ : Ty}
      (h1 : TypedAgree Γ t1 t1' .label) (h2 : TypedAgree Γ t2 t2' (.lio τ))
      (hg : Ground τ) :
      TypedAgree Γ (.toLabeled t1 t2) (.toLabeled t1' t2') (.lio (.labeled τ))
  | comp {Γ : List Ty} {l1 l3 l2 : Label} {t t' : Term} {τ : Ty}
      (h : TypedAgree Γ t t' (.lio τ)) (hg : Ground τ)
      (h1 : labelLe l1 l2) (h2 : labelLe l2 l3) :
      TypedAgree Γ (.comp l1 l3 l2 t) (.comp l1 l3 l2 t') (.lio (.labeled τ))
  | store {Γ : List Ty} {t1 t2 t1' t2' : Term} {τ : Ty}
      (hKey1 : ∃ s : String, t1 = .val (.str s))
      (hKey2 : ∃ s : String, t1' = .val (.str s))
      (h2 : TypedAgree Γ t2 t2' (.labeled τ)) :
      TypedAgree Γ (.store t1 t2) (.store t1' t2') (.lio .unit)
  | fetch {Γ : List Ty} {t1 t2 t1' t2' : Term} {τ : Ty}
      (hKey1 : ∃ s : String, t1 = .val (.str s))
      (hKey2 : ∃ s : String, t1' = .val (.str s))
      (h2 : TypedAgree Γ t2 t2' (.labeled τ)) :
      TypedAgree Γ (.fetch t1 t2) (.fetch t1' t2') (.lio (.labeled τ))
  | labLit {Γ : List Ty} {l : Label} : TypedAgree Γ (.labLit l) (.labLit l) .label
  | joinOp {Γ : List Ty} {t1 t2 t1' t2' : Term}
      (h1 : TypedAgree Γ t1 t1' .label) (h2 : TypedAgree Γ t2 t2' .label) :
      TypedAgree Γ (.joinOp t1 t2) (.joinOp t1' t2') .label
  | meetOp {Γ : List Ty} {t1 t2 t1' t2' : Term}
      (h1 : TypedAgree Γ t1 t1' .label) (h2 : TypedAgree Γ t2 t2' .label) :
      TypedAgree Γ (.meetOp t1 t2) (.meetOp t1' t2') .label

/-- A side-type list is the list of the store-types of a
    side-term list (in the same context). The `STyped` mirror of
    `SidesTyped` (§36.3). -/
inductive SidesSTyped (Sig : Val → Ty) : List Ty → List Term → List Ty → Prop
  | nil {Γ : List Ty} : SidesSTyped Sig Γ [] []
  | cons {Γ : List Ty} {t : Term} {τ : Ty} {ts : List Term} {ss : List Ty}
      (h : STyped Sig Γ t τ) (hs : SidesSTyped Sig Γ ts ss) :
      SidesSTyped Sig Γ (t :: ts) (τ :: ss)


/-- Side-term type agreement along two low-equivalent contexts:
    the `STyped` derivation and the `TypedAgree` derivation
    assign the same type to every side term. At consuming frames
    (`appL`, `appR`, `bindL`) this is two universal clauses, one
    per side's `STyped` typing; at every other frame the
    agreement recurses with no side condition. -/
def SidesAgree (Sig : Val → Ty) (Γ : List Ty) : ECtx → ECtx → Prop
  | .hole, .hole => True
  | .appL E1 t2, .appL E2 t2' =>
      SidesAgree Sig Γ E1 E2 ∧
      (∀ {σ σ' : Ty}, STyped Sig Γ t2 σ → TypedAgree Γ t2 t2' σ' → σ = σ') ∧
      (∀ {σ σ' : Ty}, STyped Sig Γ t2' σ → TypedAgree Γ t2 t2' σ' → σ = σ')
  | .appR v E1, .appR v' E2 =>
      SidesAgree Sig Γ E1 E2 ∧
      (∀ {σ σ' : Ty}, STyped Sig Γ v σ → TypedAgree Γ v v' σ' → σ = σ') ∧
      (∀ {σ σ' : Ty}, STyped Sig Γ v' σ → TypedAgree Γ v v' σ' → σ = σ')
  | .ifC E1 _ _, .ifC E2 _ _ => SidesAgree Sig Γ E1 E2
  | .bindL E1 t2, .bindL E2 t2' =>
      SidesAgree Sig Γ E1 E2 ∧
      (∀ {σ σ' : Ty}, STyped Sig Γ t2 σ → TypedAgree Γ t2 t2' σ' → σ = σ') ∧
      (∀ {σ σ' : Ty}, STyped Sig Γ t2' σ → TypedAgree Γ t2 t2' σ' → σ = σ')
  | .labelL E1 _, .labelL E2 _ => SidesAgree Sig Γ E1 E2
  | .labelR _ E1, .labelR _ E2 => SidesAgree Sig Γ E1 E2
  | .labelOfC E1, .labelOfC E2 => SidesAgree Sig Γ E1 E2
  | .unlabelC E1, .unlabelC E2 => SidesAgree Sig Γ E1 E2
  | .lowerClearanceC E1, .lowerClearanceC E2 => SidesAgree Sig Γ E1 E2
  | .toLabeledL E1 _, .toLabeledL E2 _ => SidesAgree Sig Γ E1 E2
  | .compC _ _ _ E1, .compC _ _ _ E2 => SidesAgree Sig Γ E1 E2
  | .storeL E1 _, .storeL E2 _ => SidesAgree Sig Γ E1 E2
  | .storeR _ E1, .storeR _ E2 => SidesAgree Sig Γ E1 E2
  | .fetchL E1 _, .fetchL E2 _ => SidesAgree Sig Γ E1 E2
  | .fetchR _ E1, .fetchR _ E2 => SidesAgree Sig Γ E1 E2
  | .joinL E1 _, .joinL E2 _ => SidesAgree Sig Γ E1 E2
  | .joinR _ E1, .joinR _ E2 => SidesAgree Sig Γ E1 E2
  | .meetL E1 _, .meetL E2 _ => SidesAgree Sig Γ E1 E2
  | .meetR _ E1, .meetR _ E2 => SidesAgree Sig Γ E1 E2
  | _, _ => False

/-- Derivation compatibility at the run starts: the `STyped`
    derivations of the two run starts agree with the `TypedAgree`
    derivation on the side-term types along the outer contexts
    (the frames the §43.3 peel traverses) and along the inner
    contexts (the frames the compC rebuild traverses). The side
    terms are subterms of the program, so their types come from
    the program's typing derivation, fixed at the starts. -/
def RunStartsCompat (Sig : Val → Ty) (Γ : List Ty)
    (E1 E2 E_mid1 E_mid2 : ECtx) : Prop :=
  SidesAgree Sig Γ E1 E2 ∧ SidesAgree Sig Γ E_mid1 E_mid2

/-- A budget: the five observable cost quantities of §1 of
    `DESIGN.md`, at one security parameter. -/
structure Budget where
  steps : Nat
  queries : Nat
  outSupport : Nat
  traceLen : Nat
  cryptoCalls : Nat

namespace Budget

/-- The zero budget. -/
def zero : Budget := ⟨0, 0, 0, 0, 0⟩

/-- Pointwise addition. -/
def add (A B : Budget) : Budget :=
  ⟨A.steps + B.steps, A.queries + B.queries, A.outSupport + B.outSupport,
    A.traceLen + B.traceLen, A.cryptoCalls + B.cryptoCalls⟩

/-- Pointwise max. -/
def max (A B : Budget) : Budget :=
  ⟨Nat.max A.steps B.steps, Nat.max A.queries B.queries,
    Nat.max A.outSupport B.outSupport, Nat.max A.traceLen B.traceLen,
    Nat.max A.cryptoCalls B.cryptoCalls⟩

/-- Pointwise `≤`. -/
def le (A B : Budget) : Prop :=
  A.steps ≤ B.steps ∧ A.queries ≤ B.queries ∧ A.outSupport ≤ B.outSupport ∧
    A.traceLen ≤ B.traceLen ∧ A.cryptoCalls ≤ B.cryptoCalls

instance : Add Budget := ⟨Budget.add⟩

instance : LE Budget := ⟨Budget.le⟩

/-- Constructor for `≤` from the five field inequalities. -/
theorem le_of {A B : Budget}
    (hs : A.steps ≤ B.steps) (hq : A.queries ≤ B.queries)
    (ho : A.outSupport ≤ B.outSupport) (ht : A.traceLen ≤ B.traceLen)
    (hc : A.cryptoCalls ≤ B.cryptoCalls) : A ≤ B :=
  ⟨hs, hq, ho, ht, hc⟩


theorem le_refl (B : Budget) : B ≤ B :=
  le_of (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

theorem le_trans {A B C : Budget} (h₁ : A ≤ B) (h₂ : B ≤ C) : A ≤ C := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h₁
  obtain ⟨b1, b2, b3, b4, b5⟩ := h₂
  exact le_of (Nat.le_trans a1 b1) (Nat.le_trans a2 b2) (Nat.le_trans a3 b3)
    (Nat.le_trans a4 b4) (Nat.le_trans a5 b5)

theorem zero_le (B : Budget) : Budget.zero ≤ B :=
  le_of (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    (Nat.zero_le _)

theorem add_le_add {A B C D : Budget} (h₁ : A ≤ B) (h₂ : C ≤ D) :
    A + C ≤ B + D := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h₁
  obtain ⟨b1, b2, b3, b4, b5⟩ := h₂
  exact le_of (Nat.add_le_add a1 b1) (Nat.add_le_add a2 b2)
    (Nat.add_le_add a3 b3) (Nat.add_le_add a4 b4) (Nat.add_le_add a5 b5)

/-- Extensionality for budgets. -/
theorem ext {A B : Budget} (hs : A.steps = B.steps) (hq : A.queries = B.queries)
    (ho : A.outSupport = B.outSupport) (ht : A.traceLen = B.traceLen)
    (hc : A.cryptoCalls = B.cryptoCalls) : A = B := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := A
  obtain ⟨b1, b2, b3, b4, b5⟩ := B
  simp only [] at hs hq ho ht hc
  subst hs; subst hq; subst ho; subst ht; subst hc
  rfl

theorem add_zero (A : Budget) : A + Budget.zero = A :=
  ext rfl rfl rfl rfl rfl

theorem zero_add (A : Budget) : Budget.zero + A = A :=
  ext (Nat.zero_add _) (Nat.zero_add _) (Nat.zero_add _) (Nat.zero_add _)
    (Nat.zero_add _)

theorem add_comm (A B : Budget) : A + B = B + A :=
  ext (Nat.add_comm _ _) (Nat.add_comm _ _) (Nat.add_comm _ _)
    (Nat.add_comm _ _) (Nat.add_comm _ _)

theorem add_assoc (A B C : Budget) : A + B + C = A + (B + C) :=
  ext (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)
    (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)


/-- A budget is bounded by itself plus anything. -/
theorem le_add_left (A B : Budget) : A ≤ A + B :=
  le_of (Nat.le_add_right _ _) (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    (Nat.le_add_right _ _) (Nat.le_add_right _ _)

/-- A budget is bounded by anything plus itself. -/
theorem le_add_right (A B : Budget) : B ≤ A + B :=
  le_of (Nat.le_add_left _ _) (Nat.le_add_left _ _) (Nat.le_add_left _ _)
    (Nat.le_add_left _ _) (Nat.le_add_left _ _)

end Budget

/-- The polynomial budget: every field `(n+1)^d`. -/
def polyBudget (d n : Nat) : Budget :=
  ⟨(n + 1) ^ d, (n + 1) ^ d, (n + 1) ^ d, (n + 1) ^ d, (n + 1) ^ d⟩

/-- A budget family is ppt if it is eventually bounded by a
    polynomial budget. The `∃ N` is load-bearing: with a
    non-asymptotic bound, addition would fail at `n = 0`
    (two fields of `1` sum to `2`, but `(0+1)^d = 1`). -/
def PPT (B : Nat → Budget) : Prop :=
  ∃ d N : Nat, ∀ n : Nat, N ≤ n → B n ≤ polyBudget d n

/-- Sum of two polynomial budgets is polynomial (needs `n ≥ 1`,
    so the factor `2` is absorbed by one more power). -/
theorem polyBudget_add_le {d e n : Nat} (hn : 1 ≤ n) :
    polyBudget d n + polyBudget e n ≤ polyBudget (Nat.max d e + 1) n := by
  have h1 : (n + 1) ^ d ≤ (n + 1) ^ Nat.max d e :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have h2 : (n + 1) ^ e ≤ (n + 1) ^ Nat.max d e :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
  have h4 : 2 * (n + 1) ^ Nat.max d e ≤ (n + 1) * (n + 1) ^ Nat.max d e :=
    Nat.mul_le_mul (by omega) (Nat.le_refl _)
  have h5 : (n + 1) * (n + 1) ^ Nat.max d e = (n + 1) ^ (Nat.max d e + 1) := by
    rw [Nat.pow_succ]; exact Nat.mul_comm _ _
  apply Budget.le_of <;> show (n + 1) ^ d + (n + 1) ^ e ≤ (n + 1) ^ (Nat.max d e + 1) <;>
    omega

/-- A constant budget family is ppt. -/
theorem ppt_const (c : Budget) : PPT (fun _ => c) := by
  refine ⟨1, c.steps + c.queries + c.outSupport + c.traceLen + c.cryptoCalls,
    fun n hn => ?_⟩
  refine Budget.le_of ?_ ?_ ?_ ?_ ?_
  · show c.steps ≤ (n + 1) ^ 1
    rw [Nat.pow_one]; omega
  · show c.queries ≤ (n + 1) ^ 1
    rw [Nat.pow_one]; omega
  · show c.outSupport ≤ (n + 1) ^ 1
    rw [Nat.pow_one]; omega
  · show c.traceLen ≤ (n + 1) ^ 1
    rw [Nat.pow_one]; omega
  · show c.cryptoCalls ≤ (n + 1) ^ 1
    rw [Nat.pow_one]; omega

/-- PPT is closed under pointwise addition. -/
theorem ppt_add {B₁ B₂ : Nat → Budget} (h₁ : PPT B₁) (h₂ : PPT B₂) :
    PPT (fun n => B₁ n + B₂ n) := by
  obtain ⟨d₁, N₁, h₁⟩ := h₁
  obtain ⟨d₂, N₂, h₂⟩ := h₂
  refine ⟨Nat.max d₁ d₂ + 1, Nat.max (Nat.max N₁ N₂) 1, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hn2 : N₂ ≤ n :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hn1' : 1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  exact Budget.le_trans (Budget.add_le_add (h₁ n hn1) (h₂ n hn2))
    (polyBudget_add_le hn1')

/-- PPT is monotone in the budget. -/
theorem ppt_mono {B C : Nat → Budget} (h : ∀ n, B n ≤ C n) (hC : PPT C) :
    PPT B := by
  obtain ⟨d, N, hC⟩ := hC
  exact ⟨d, N, fun n hn => Budget.le_trans (h n) (hC n hn)⟩

/-- Recursive sum of budgets `B 0 + … + B (k-1)`. -/
def Budget.sum (B : Nat → Budget) : Nat → Budget
  | 0 => Budget.zero
  | k + 1 => Budget.sum B k + B k

/-- The cost model (§2.1 of `DESIGN.md`): an *assignment* of an
    observable budget to any adversary function, plus the charging
    rules. The assignment is stipulated (a field), not computed. -/
structure CostModel where
  budget : {In Out : Type} → (In → Dist Out) → Nat → Budget
  /-- The functions this model accounts for (adversary functions
      and their binds). Model functions are not accounted. -/
  accounts : {In Out : Type} → (In → Dist Out) → Prop
  /-- Point distributions are accounted. -/
  accounts_pure : ∀ {In Out : Type} (x : Out),
    accounts (fun _ : In => Dist.pure x)
  /-- Binds of accounted functions are accounted. -/
  accounts_bind : ∀ {In Mid Out : Type} (f : In → Dist Mid) (g : Mid → Dist Out),
    accounts f → accounts g → accounts (fun a => Dist.bind (f a) g)
  /-- Returning a point distribution costs at most one unit of
      `outSupport` (the single outcome) and nothing else. -/
  budget_pure : ∀ {In Out : Type} (x : Out) (n : Nat),
    budget (fun _ : In => Dist.pure x) n ≤ ⟨0, 0, 1, 0, 0⟩
  /-- Bind costs the sum plus the support product (rule C3). The
      product is the outSupport of the returned distribution
      (`Dist.bind_length_le`); it is ppt when both sides are,
      since both supports are then polynomially bounded. -/
  budget_bind : ∀ {In Mid Out : Type} (f : In → Dist Mid) (g : Mid → Dist Out)
      (n : Nat), accounts f → accounts g →
    budget (fun a => Dist.bind (f a) g) n ≤
      budget f n + (budget g n +
        ⟨0, 0, (budget f n).outSupport * (budget g n).outSupport, 0, 0⟩)
  /-- The assigned budget covers the output support sizes: any
      output the function produces has support ≤ the budget's
      `outSupport` field. This is what makes the support-size
      charging rule (C4) meaningful for adversary functions —
      enumerating a distribution costs at least its size. -/
  budget_support : ∀ {In Out : Type} (f : In → Dist Out) (a : In) (n : Nat),
    accounts f → (f a).length ≤ (budget f n).outSupport
  /-- Crypto charging (rule C4), in its statable form: a nullary
      distribution producer — a crypto operation with fixed
      inputs, e.g. `fun _ => cs.enc pk m` or `fun _ => cs.gen n`
      — is charged at least its output's support size in
      `cryptoCalls`. So *enumerating* an encryption
      distribution's support is not ppt for real schemes (whose
      support is exponential in `n`); *sampling* one outcome
      from it costs one call. The bridge from this field (about
      the operation) to a caller that enumerates the support
      (the §30 distinguisher) is the stipulation's faithfulness,
      not a lemma — see the exclusion lemmas below. -/
  budget_crypto : ∀ {X : Type} (c : Unit → Dist X) (n : Nat),
    accounts c → (c ()).length ≤ (budget c n).cryptoCalls

/-- Efficiency, relative to a cost model: the assigned budget is
    polynomial. The stipulation lives in `CostModel.budget`; this
    predicate is where it is *used*. -/
def Efficient (cm : CostModel) {In Out : Type} (f : In → Dist Out) : Prop :=
  PPT (fun n => cm.budget f n)

/-- Point distributions are efficient. -/
theorem Efficient.pure (cm : CostModel) {In Out : Type} (x : Out) :
    Efficient cm (fun _ : In => Dist.pure x) :=
  ppt_mono (fun n => cm.budget_pure x n) (ppt_const ⟨0, 0, 1, 0, 0⟩)

/-- Efficiency is closed under bind, given the accounting rule.
    The overhead is the support product, which is ppt because
    both supports are polynomially bounded (from the two PPT
    hypotheses). -/
theorem Efficient.bind (cm : CostModel) {In Mid Out : Type}
    (f : In → Dist Mid) (g : Mid → Dist Out)
    (hf : Efficient cm f) (hg : Efficient cm g)
    (haf : cm.accounts f) (hag : cm.accounts g) :
    Efficient cm (fun a => Dist.bind (f a) g) := by
  have hf' := hf
  have hg' := hg
  obtain ⟨d₁, N₁, h₁⟩ := hf
  obtain ⟨d₂, N₂, h₂⟩ := hg
  have hov : PPT (fun n =>
      (⟨0, 0, (cm.budget f n).outSupport * (cm.budget g n).outSupport, 0, 0⟩ :
        Budget)) := by
    refine ⟨d₁ + d₂, Nat.max N₁ N₂, fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hn2 : N₂ ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    obtain ⟨_, _, o1, _, _⟩ := h₁ n hn1
    obtain ⟨_, _, o2, _, _⟩ := h₂ n hn2
    have h : (cm.budget f n).outSupport * (cm.budget g n).outSupport ≤
        (n + 1) ^ d₁ * (n + 1) ^ d₂ := Nat.mul_le_mul o1 o2
    have h5 : (n + 1) ^ d₁ * (n + 1) ^ d₂ = (n + 1) ^ (d₁ + d₂) :=
      (Nat.pow_add (n + 1) d₁ d₂).symm
    refine Budget.le_of ?_ ?_ ?_ ?_ ?_
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.le_trans h (Nat.le_of_eq h5)
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  apply ppt_mono (fun n => cm.budget_bind f g n haf hag)
  exact ppt_add hf' (ppt_add hg' hov)

/-- A budgeted function: a function paired with a proof that it is
    accounted and efficient relative to a cost model. This is the
    "strategy-with-budget" type: a store strategy is
    `Budgeted cm (Dist X) X`. -/
structure Budgeted (cm : CostModel) (In Out : Type) where
  fn : In → Dist Out
  acc : cm.accounts fn
  poly : Efficient cm fn

namespace Budgeted

/-- Point distributions are budgeted. -/
def pure (cm : CostModel) {In Out : Type} (x : Out) : Budgeted cm In Out :=
  ⟨fun _ => Dist.pure x, cm.accounts_pure x, Efficient.pure cm x⟩

/-- Budgeted functions compose. -/
def bind (cm : CostModel) {In Mid Out : Type} (f : Budgeted cm In Mid)
    (g : Budgeted cm Mid Out) : Budgeted cm In Out :=
  ⟨fun a => Dist.bind (f.fn a) g.fn,
    cm.accounts_bind f.fn g.fn f.acc g.acc,
    Efficient.bind cm f.fn g.fn f.poly g.poly f.acc g.acc⟩

end Budgeted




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


/-- A side-type list for a `TypedAgree` pair: the list of the
    shared types of a list of side-term pairs. -/
inductive SidesAgreeTyped (Γ : List Ty) : List Term → List Term → List Ty → Prop
  | nil : SidesAgreeTyped Γ [] [] []
  | cons {t t' : Term} {τ : Ty} {ts ts' : List Term} {ss : List Ty}
      (h : TypedAgree Γ t t' τ) (hs : SidesAgreeTyped Γ ts ts' ss) :
      SidesAgreeTyped Γ (t :: ts) (t' :: ts') (τ :: ss)

/-- A minimal cryptosystem for the counterexample: identity
    encryption, constant signatures. -/
inductive Msg47 where
  | enc : Val → Val → Nat → Msg47
  | bnd : Msg47 → List String → Msg47
  deriving DecidableEq, Repr

/-- **Term clearance agreement**: two terms are equal except that
    `.comp` saved clearances may be equal or `(clP, clQ)`. This is
    the agreement the two runs' terms maintain: `.toLabeled`
    creates `(clP, clQ)` pairs, literal `.comp`s are equal, and no
    step creates a swapped `(clQ, clP)` pair. -/
inductive TermClrAgree (clP clQ : Label) : Term → Term → Prop where
  | var (n : Nat) : TermClrAgree clP clQ (.var n) (.var n)
  | lam {t1 t2 : Term} (h : TermClrAgree clP clQ t1 t2) :
      TermClrAgree clP clQ (.lam t1) (.lam t2)
  | app {a1 a2 b1 b2 : Term} (ha : TermClrAgree clP clQ a1 a2)
      (hb : TermClrAgree clP clQ b1 b2) :
      TermClrAgree clP clQ (.app a1 b1) (.app a2 b2)
  | fix {t1 t2 : Term} (h : TermClrAgree clP clQ t1 t2) :
      TermClrAgree clP clQ (.fix t1) (.fix t2)
  | if_ {a1 a2 b1 b2 c1 c2 : Term} (ha : TermClrAgree clP clQ a1 a2)
      (hb : TermClrAgree clP clQ b1 b2) (hc : TermClrAgree clP clQ c1 c2) :
      TermClrAgree clP clQ (.if_ a1 b1 c1) (.if_ a2 b2 c2)
  | ret {t1 t2 : Term} (h : TermClrAgree clP clQ t1 t2) :
      TermClrAgree clP clQ (.ret t1) (.ret t2)
  | done {t1 t2 : Term} (h : TermClrAgree clP clQ t1 t2) :
      TermClrAgree clP clQ (.done t1) (.done t2)
  | bind {a1 a2 b1 b2 : Term} (ha : TermClrAgree clP clQ a1 a2)
      (hb : TermClrAgree clP clQ b1 b2) :
      TermClrAgree clP clQ (.bind a1 b1) (.bind a2 b2)
  | label {a1 a2 b1 b2 : Term} (ha : TermClrAgree clP clQ a1 a2)
      (hb : TermClrAgree clP clQ b1 b2) :
      TermClrAgree clP clQ (.label a1 b1) (.label a2 b2)
  | labelOf {t1 t2 : Term} (h : TermClrAgree clP clQ t1 t2) :
      TermClrAgree clP clQ (.labelOf t1) (.labelOf t2)
  | unlabel {t1 t2 : Term} (h : TermClrAgree clP clQ t1 t2) :
      TermClrAgree clP clQ (.unlabel t1) (.unlabel t2)
  | getLabel : TermClrAgree clP clQ .getLabel .getLabel
  | getClearance : TermClrAgree clP clQ .getClearance .getClearance
  | lowerClearance {t1 t2 : Term} (h : TermClrAgree clP clQ t1 t2) :
      TermClrAgree clP clQ (.lowerClearance t1) (.lowerClearance t2)
  | toLabeled {a1 a2 b1 b2 : Term} (ha : TermClrAgree clP clQ a1 a2)
      (hb : TermClrAgree clP clQ b1 b2) :
      TermClrAgree clP clQ (.toLabeled a1 b1) (.toLabeled a2 b2)
  | comp {l1 l2 : Label} {l3a l3b : Label} {t1 t2 : Term}
      (h3 : l3a = l3b ∨ (l3a = clP ∧ l3b = clQ))
      (ht : TermClrAgree clP clQ t1 t2) :
      TermClrAgree clP clQ (.comp l1 l3a l2 t1) (.comp l1 l3b l2 t2)
  | store {a1 a2 b1 b2 : Term} (ha : TermClrAgree clP clQ a1 a2)
      (hb : TermClrAgree clP clQ b1 b2) :
      TermClrAgree clP clQ (.store a1 b1) (.store a2 b2)
  | fetch {a1 a2 b1 b2 : Term} (ha : TermClrAgree clP clQ a1 a2)
      (hb : TermClrAgree clP clQ b1 b2) :
      TermClrAgree clP clQ (.fetch a1 b1) (.fetch a2 b2)
  | labLit (l : Label) : TermClrAgree clP clQ (.labLit l) (.labLit l)
  | joinOp {a1 a2 b1 b2 : Term} (ha : TermClrAgree clP clQ a1 a2)
      (hb : TermClrAgree clP clQ b1 b2) :
      TermClrAgree clP clQ (.joinOp a1 b1) (.joinOp a2 b2)
  | meetOp {a1 a2 b1 b2 : Term} (ha : TermClrAgree clP clQ a1 a2)
      (hb : TermClrAgree clP clQ b1 b2) :
      TermClrAgree clP clQ (.meetOp a1 b1) (.meetOp a2 b2)
  | val (v : Val) : TermClrAgree clP clQ (.val v) (.val v)

/-- **Context clearance agreement**: the same relation on
    evaluation contexts (`.compC` saved clearances may be equal or
    `(clP, clQ)`; side terms agree). -/
inductive ECtxClrAgree (clP clQ : Label) : ECtx → ECtx → Prop where
  | hole : ECtxClrAgree clP clQ .hole .hole
  | appL {E1 E2 : ECtx} {t1 t2 : Term} (hE : ECtxClrAgree clP clQ E1 E2)
      (ht : TermClrAgree clP clQ t1 t2) :
      ECtxClrAgree clP clQ (.appL E1 t1) (.appL E2 t2)
  | appR {t1 t2 : Term} {E1 E2 : ECtx} (ht : TermClrAgree clP clQ t1 t2)
      (hE : ECtxClrAgree clP clQ E1 E2) :
      ECtxClrAgree clP clQ (.appR t1 E1) (.appR t2 E2)
  | ifC {E1 E2 : ECtx} {a1 a2 b1 b2 : Term} (hE : ECtxClrAgree clP clQ E1 E2)
      (ha : TermClrAgree clP clQ a1 a2) (hb : TermClrAgree clP clQ b1 b2) :
      ECtxClrAgree clP clQ (.ifC E1 a1 b1) (.ifC E2 a2 b2)
  | bindL {E1 E2 : ECtx} {t1 t2 : Term} (hE : ECtxClrAgree clP clQ E1 E2)
      (ht : TermClrAgree clP clQ t1 t2) :
      ECtxClrAgree clP clQ (.bindL E1 t1) (.bindL E2 t2)
  | labelL {E1 E2 : ECtx} {t1 t2 : Term} (hE : ECtxClrAgree clP clQ E1 E2)
      (ht : TermClrAgree clP clQ t1 t2) :
      ECtxClrAgree clP clQ (.labelL E1 t1) (.labelL E2 t2)
  | labelR {t1 t2 : Term} {E1 E2 : ECtx} (ht : TermClrAgree clP clQ t1 t2)
      (hE : ECtxClrAgree clP clQ E1 E2) :
      ECtxClrAgree clP clQ (.labelR t1 E1) (.labelR t2 E2)
  | labelOfC {E1 E2 : ECtx} (hE : ECtxClrAgree clP clQ E1 E2) :
      ECtxClrAgree clP clQ (.labelOfC E1) (.labelOfC E2)
  | unlabelC {E1 E2 : ECtx} (hE : ECtxClrAgree clP clQ E1 E2) :
      ECtxClrAgree clP clQ (.unlabelC E1) (.unlabelC E2)
  | lowerClearanceC {E1 E2 : ECtx} (hE : ECtxClrAgree clP clQ E1 E2) :
      ECtxClrAgree clP clQ (.lowerClearanceC E1) (.lowerClearanceC E2)
  | toLabeledL {E1 E2 : ECtx} {t1 t2 : Term} (hE : ECtxClrAgree clP clQ E1 E2)
      (ht : TermClrAgree clP clQ t1 t2) :
      ECtxClrAgree clP clQ (.toLabeledL E1 t1) (.toLabeledL E2 t2)
  | compC {l1 l2 : Label} {l3a l3b : Label} {E1 E2 : ECtx}
      (h3 : l3a = l3b ∨ (l3a = clP ∧ l3b = clQ))
      (hE : ECtxClrAgree clP clQ E1 E2) :
      ECtxClrAgree clP clQ (.compC l1 l3a l2 E1) (.compC l1 l3b l2 E2)
  | storeL {E1 E2 : ECtx} {t1 t2 : Term} (hE : ECtxClrAgree clP clQ E1 E2)
      (ht : TermClrAgree clP clQ t1 t2) :
      ECtxClrAgree clP clQ (.storeL E1 t1) (.storeL E2 t2)
  | storeR {t1 t2 : Term} {E1 E2 : ECtx} (ht : TermClrAgree clP clQ t1 t2)
      (hE : ECtxClrAgree clP clQ E1 E2) :
      ECtxClrAgree clP clQ (.storeR t1 E1) (.storeR t2 E2)
  | fetchL {E1 E2 : ECtx} {t1 t2 : Term} (hE : ECtxClrAgree clP clQ E1 E2)
      (ht : TermClrAgree clP clQ t1 t2) :
      ECtxClrAgree clP clQ (.fetchL E1 t1) (.fetchL E2 t2)
  | fetchR {t1 t2 : Term} {E1 E2 : ECtx} (ht : TermClrAgree clP clQ t1 t2)
      (hE : ECtxClrAgree clP clQ E1 E2) :
      ECtxClrAgree clP clQ (.fetchR t1 E1) (.fetchR t2 E2)
  | joinL {E1 E2 : ECtx} {t1 t2 : Term} (hE : ECtxClrAgree clP clQ E1 E2)
      (ht : TermClrAgree clP clQ t1 t2) :
      ECtxClrAgree clP clQ (.joinL E1 t1) (.joinL E2 t2)
  | joinR {t1 t2 : Term} {E1 E2 : ECtx} (ht : TermClrAgree clP clQ t1 t2)
      (hE : ECtxClrAgree clP clQ E1 E2) :
      ECtxClrAgree clP clQ (.joinR t1 E1) (.joinR t2 E2)
  | meetL {E1 E2 : ECtx} {t1 t2 : Term} (hE : ECtxClrAgree clP clQ E1 E2)
      (ht : TermClrAgree clP clQ t1 t2) :
      ECtxClrAgree clP clQ (.meetL E1 t1) (.meetL E2 t2)
  | meetR {t1 t2 : Term} {E1 E2 : ECtx} (ht : TermClrAgree clP clQ t1 t2)
      (hE : ECtxClrAgree clP clQ E1 E2) :
      ECtxClrAgree clP clQ (.meetR t1 E1) (.meetR t2 E2)

/-- A type with no `.fn` constructor anywhere in it. -/
inductive NoFn : Ty → Prop
  | unit : NoFn .unit
  | bool : NoFn .bool
  | str : NoFn .str
  | label : NoFn .label
  | pair {τ1 τ2 : Ty} (h1 : NoFn τ1) (h2 : NoFn τ2) : NoFn (.pair τ1 τ2)
  | labeled {τ : Ty} (h : NoFn τ) : NoFn (.labeled τ)
  | lio {τ : Ty} (h : NoFn τ) : NoFn (.lio τ)

/-- Types agree up to `.fn` domains: equal except that the
    domain of a `.fn` type may differ arbitrarily (the codomain
    must still agree). This is the relation the lam-domain
    freedom respects — and it is exactly what fails for
    `.lam (.var 0)` (whose codomain depends on the domain), so
    it is a statement about types, not a uniqueness lemma about
    terms. -/
inductive TyAgreeNF : Ty → Ty → Prop
  | unit : TyAgreeNF .unit .unit
  | bool : TyAgreeNF .bool .bool
  | str : TyAgreeNF .str .str
  | label : TyAgreeNF .label .label
  | pair {τ1 τ1' τ2 τ2' : Ty} (h1 : TyAgreeNF τ1 τ1') (h2 : TyAgreeNF τ2 τ2') :
      TyAgreeNF (.pair τ1 τ2) (.pair τ1' τ2')
  | labeled {τ τ' : Ty} (h : TyAgreeNF τ τ') : TyAgreeNF (.labeled τ) (.labeled τ')
  | lio {τ τ' : Ty} (h : TyAgreeNF τ τ') : TyAgreeNF (.lio τ) (.lio τ')
  | fn {τ1 τ1' τ2 τ2' : Ty} (h2 : TyAgreeNF τ2 τ2') :
      TyAgreeNF (.fn τ1 τ2) (.fn τ1' τ2')

/-- A term with no `.fix` subterm anywhere. The `fix` rule is
    the only one that leaks lam-domain freedom into a `NoFn`
    type (an application pins the domain; `fix` does not), so
    the corrected forms of §59.3 are conditioned on it. -/
inductive NoFix : Term → Prop
  | val {v : Val} : NoFix (.val v)
  | var {n : Nat} : NoFix (.var n)
  | lam {t : Term} (h : NoFix t) : NoFix (.lam t)
  | app {t1 t2 : Term} (h1 : NoFix t1) (h2 : NoFix t2) : NoFix (.app t1 t2)
  | if_ {t1 t2 t3 : Term} (h1 : NoFix t1) (h2 : NoFix t2) (h3 : NoFix t3) :
      NoFix (.if_ t1 t2 t3)
  | ret {t : Term} (h : NoFix t) : NoFix (.ret t)
  | done {t : Term} (h : NoFix t) : NoFix (.done t)
  | bind {t1 t2 : Term} (h1 : NoFix t1) (h2 : NoFix t2) : NoFix (.bind t1 t2)
  | label {t1 t2 : Term} (h1 : NoFix t1) (h2 : NoFix t2) : NoFix (.label t1 t2)
  | labelOf {t : Term} (h : NoFix t) : NoFix (.labelOf t)
  | unlabel {t : Term} (h : NoFix t) : NoFix (.unlabel t)
  | getLabel : NoFix .getLabel
  | getClearance : NoFix .getClearance
  | lowerClearance {t : Term} (h : NoFix t) : NoFix (.lowerClearance t)
  | toLabeled {t1 t2 : Term} (h1 : NoFix t1) (h2 : NoFix t2) :
      NoFix (.toLabeled t1 t2)
  | comp {l1 l3 l2 : Label} {t : Term} (h : NoFix t) : NoFix (.comp l1 l3 l2 t)
  | store {t1 t2 : Term} (h1 : NoFix t1) (h2 : NoFix t2) : NoFix (.store t1 t2)
  | fetch {t1 t2 : Term} (h1 : NoFix t1) (h2 : NoFix t2) : NoFix (.fetch t1 t2)
  | labLit {l : Label} : NoFix (.labLit l)
  | joinOp {t1 t2 : Term} (h1 : NoFix t1) (h2 : NoFix t2) : NoFix (.joinOp t1 t2)
  | meetOp {t1 t2 : Term} (h1 : NoFix t1) (h2 : NoFix t2) : NoFix (.meetOp t1 t2)

def ExcursionsReturnAligned {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey) (ell : Label)
    (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg))) : Prop :=
  ∀ {rc0 rc1 : RealCfg Msg PubKey PrivKey},
    AlignedRealCfg cs codec P ell rc0 rc1 →
    labelLeDec rc0.cfg.lcur ell = true →
    PathClean rc0.cfg.term → PathClean rc1.cfg.term →
    (∀ rc0' ∈ (lowStepFn cs codec ell S 1024 rc0).map Prod.fst,
      labelLeDec rc0'.cfg.lcur ell = true) ∧
    (∀ rc1' ∈ (lowStepFn cs codec ell S 1024 rc1).map Prod.fst,
      labelLeDec rc1'.cfg.lcur ell = true)

/-- The corrected hypothesis: along the chain from `c` to `cMid`,
    every unlabelled label and every reset-restored saved label is
    I/A-bounded by `ell`. -/
def LabelsBoundedToEll (ell : Label) (c cMid : LIOCfg) : Prop :=
  (∀ d d' α, FRReach ell c d → FRStep ell d α d' → FRReach ell d' cMid →
    ∀ (E : ECtx) {v : Val} {l : Label},
      findRedex d.term = some (E, .unlabel (.val (.labeled v l))) →
      intLe l.I ell.I ∧ availLe l.A ell.A) ∧
  (∀ d d' α, FRReach ell c d → FRStep ell d α d' → FRReach ell d' cMid →
    ∀ (E : ECtx) {l1 l3 l2 : Label} {v : Term},
      findRedex d.term = some (E, .comp l1 l3 l2 (.done v)) →
      intLe l1.I ell.I ∧ availLe l1.A ell.A)

/-- The trace-based fetch hypothesis: a predicate on the actual
    `FRReach` derivation, saying every `.got` event in the exhibited
    chain is type-correct. The `gotStep` case records the hypothesis
    for the actual step's event only — never for counterfactual
    steps, which is what made the ∀-form unsatisfiable. -/
inductive FRReachGotTyped {ell : Label} (Sig : Val → Ty) :
    ∀ {c c' : LIOCfg}, FRReach ell c c' → Prop
  | gotRefl {c : LIOCfg} : FRReachGotTyped Sig (FRReach.refl (ell := ell) (c := c))
  | gotStep {c c' c'' : LIOCfg} {α : Event} (h : FRStep ell c α c')
      (h2 : FRReach ell c' c'') (hGot : ∀ k v l, α = .got v l k → valTy v = Sig k)
      (ht : FRReachGotTyped Sig h2) : FRReachGotTyped Sig (FRReach.step h h2)

/-- The §68 IA bundle in trace form: the §65 trace bundle with
    its final conjunct (assumed C-highness) replaced by the IA
    inputs `hStart1` (boundedness at the excursion start) and
    `hLB1` (`LabelsBoundedToEll` along the chain), as in §68.
    `hLastHigh` stays out of the bundle — a geometric fact
    supplied at the site from `bothHigh_clause_final_reach`. -/
def BothHighExcursionHypsIATrace {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey) (ell : Label)
    (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg))) : Prop :=
  ∀ {rc0 rc1 : RealCfg Msg PubKey PrivKey}
    {m0 m1 : RealCfg Msg PubKey PrivKey}
    {E0s E1s E1r E2r : ECtx} {r0s r1s : Term}
    {cMid0 cMid1 : LIOCfg} {l1 l3 l2 : Label} {v1 v2 : Term}
    {αr0 : Event} {cMid0' : LIOCfg},
    AlignedRealCfg cs codec P ell { rc0 with inters := S rc0.inters }
      { rc1 with inters := S rc1.inters } →
    labelLeDec rc0.cfg.lcur ell = true →
    PathClean rc0.cfg.term → PathClean rc1.cfg.term →
    m0 ∈ (realStepFn cs codec ell { rc0 with inters := S rc0.inters }).map Prod.fst →
    m1 ∈ (realStepFn cs codec ell { rc1 with inters := S rc1.inters }).map Prod.fst →
    ¬ labelLe m0.cfg.lcur ell → ¬ labelLe m1.cfg.lcur ell →
    findRedex m0.cfg.term = some (E0s, r0s) →
    findRedex m1.cfg.term = some (E1s, r1s) →
    ctxLowEquivC ell E0s E1s →
    findRedex cMid0.term = some (E1r, .comp l1 l3 l2 (.done v1)) →
    findRedex cMid1.term = some (E2r, .comp l1 l3 l2 (.done v2)) →
    ctxLowEquivC ell E1r E2r →
    FRStep ell cMid0 αr0 cMid0' →
    ∃ (Sig : Val → Ty) (Γ : List Ty) (τ : Ty) (E_mid1 E_mid2 : ECtx)
      (hReach0 : FRReach ell m0.cfg cMid0) (hReach1 : FRReach ell m1.cfg cMid1),
      STyped Sig Γ m0.cfg.term τ ∧ STyped Sig Γ m1.cfg.term τ ∧
      TypedAgree Γ m0.cfg.term m1.cfg.term τ ∧
      E0s = ECtx.comp E1r E_mid1 ∧ E1s = ECtx.comp E2r E_mid2 ∧
      ((E_mid1 = .hole ∧ r0s = .comp l1 l3 l2 (.done v1)) ∨
        ∃ E_in, E_mid1 = ECtx.comp (.compC l1 l3 l2 .hole) E_in) ∧
      ((E_mid2 = .hole ∧ r1s = .comp l1 l3 l2 (.done v2)) ∨
        ∃ E_in, E_mid2 = ECtx.comp (.compC l1 l3 l2 .hole) E_in) ∧
      ¬ HasUndetFrame E1r ∧
      RunStartsCompat Sig Γ E1r E2r E_mid1 E_mid2 ∧
      NoFix m0.cfg.term ∧ NoFix m1.cfg.term ∧
      (∀ {E_in1 E_in2 : ECtx},
        E_mid1 = ECtx.comp (.compC l1 l3 l2 .hole) E_in1 →
        E_mid2 = ECtx.comp (.compC l1 l3 l2 .hole) E_in2 →
        ctxLowEquivC ell E_in1 E_in2) ∧
      (∀ d d' α, FRReach ell m0.cfg d → FRStep ell d α d' → FRReach ell d' cMid0 →
        ∃ E' r, findRedex d.term = some (ECtx.comp E1r E', r)) ∧
      (∀ d d' α, FRReach ell m1.cfg d → FRStep ell d α d' → FRReach ell d' cMid1 →
        ∃ E' r, findRedex d.term = some (ECtx.comp E2r E', r)) ∧
      FRReachGotTyped Sig hReach0 ∧ FRReachGotTyped Sig hReach1 ∧
      (intLe m0.cfg.lcur.I ell.I ∧ availLe m0.cfg.lcur.A ell.A) ∧
      LabelsBoundedToEll ell m0.cfg cMid0

/-- The puts recorded by one event: a single entry for a `.put`,
    nothing otherwise. -/
def putsOfEvent : Event → List (Val × Label × Val)
  | .put v l k => [(v, l, k)]
  | _ => []

/-- The trace-based fetch-store correspondence: an inductive
    predicate on the chain, carrying the puts seen so far. The
    `gotStep` case records the correspondence for the actual step's
    event only — never for counterfactual steps, which is what made
    the ∀-form unsatisfiable (§69.3). -/
inductive FRReachTraceStored {ell : Label} :
    List (Val × Label × Val) → ∀ {c c' : LIOCfg}, FRReach ell c c' → Prop
  | storedRefl {c : LIOCfg} {puts : List (Val × Label × Val)} :
      FRReachTraceStored puts (FRReach.refl (ell := ell) (c := c))
  | storedStep {c c' c'' : LIOCfg} {puts : List (Val × Label × Val)}
      (α : Event)
      (h : FRStep ell c α c') (h2 : FRReach ell c' c'')
      (hGot : ∀ v l k, α = .got v l k → (v, l, k) ∈ puts)
      (ht : FRReachTraceStored (puts ++ putsOfEvent α) h2) :
      FRReachTraceStored puts (FRReach.step h h2)

/-- A value's labelled subvalues are all I/A-bounded by `ell`. -/
def ValLabelsBounded (ell : Label) : Val → Prop
  | .unit => True
  | .bool _ => True
  | .str _ => True
  | .pair v1 v2 => ValLabelsBounded ell v1 ∧ ValLabelsBounded ell v2
  | .labeled v l => (intLe l.I ell.I ∧ availLe l.A ell.A) ∧ ValLabelsBounded ell v

/-- The store's history from a run start `c0`, threading the
    puts list explicitly: program steps append their `.put`
    event (with the fetch-correspondence field, as in
    `FRReachTraceStored`), adversary puts append their triple
    (with the boundedness field — the ideal form of the
    discipline; the bridge to `StrategyPutsValuesBounded` is
    §81.3). `c0` is a parameter so the start invariants name
    the actual run start. -/
inductive MixedStoreHistory (ell : Label) (c0 : LIOCfg) :
    List (Val × Label × Val) → LIOCfg → Prop
  | histStart : MixedStoreHistory ell c0 [] c0
  | histStep {puts : List (Val × Label × Val)} {c c' : LIOCfg} (α : Event)
      (h : FRStep ell c α c')
      (hGot : ∀ v l k, α = .got v l k → (v, l, k) ∈ puts)
      (hh : MixedStoreHistory ell c0 puts c) :
      MixedStoreHistory ell c0 (puts ++ putsOfEvent α) c'
  | histAdvPut {puts : List (Val × Label × Val)} {c : LIOCfg}
      (v k : Val) (l : Label)
      (hB : ValLabelsBounded ell v)
      (hh : MixedStoreHistory ell c0 puts c) :
      MixedStoreHistory ell c0 (puts ++ [(v, l, k)]) c

/-- A term is store-free when it contains no `.store` subterm. The
    inductive mirrors §59's `NoFix`: one constructor per `Term` form
    except `.store`, which has none. -/
inductive NoStore : Term → Prop
  | val {v : Val} : NoStore (.val v)
  | var {n : Nat} : NoStore (.var n)
  | lam {t : Term} (h : NoStore t) : NoStore (.lam t)
  | app {t1 t2 : Term} (h1 : NoStore t1) (h2 : NoStore t2) : NoStore (.app t1 t2)
  | fix {t : Term} (h : NoStore t) : NoStore (.fix t)
  | if_ {t1 t2 t3 : Term} (h1 : NoStore t1) (h2 : NoStore t2) (h3 : NoStore t3) :
      NoStore (.if_ t1 t2 t3)
  | ret {t : Term} (h : NoStore t) : NoStore (.ret t)
  | done {t : Term} (h : NoStore t) : NoStore (.done t)
  | bind {t1 t2 : Term} (h1 : NoStore t1) (h2 : NoStore t2) : NoStore (.bind t1 t2)
  | label {t1 t2 : Term} (h1 : NoStore t1) (h2 : NoStore t2) :
      NoStore (.label t1 t2)
  | labelOf {t : Term} (h : NoStore t) : NoStore (.labelOf t)
  | unlabel {t : Term} (h : NoStore t) : NoStore (.unlabel t)
  | getLabel : NoStore .getLabel
  | getClearance : NoStore .getClearance
  | lowerClearance {t : Term} (h : NoStore t) : NoStore (.lowerClearance t)
  | toLabeled {t1 t2 : Term} (h1 : NoStore t1) (h2 : NoStore t2) :
      NoStore (.toLabeled t1 t2)
  | comp {l1 l3 l2 : Label} {t : Term} (h : NoStore t) : NoStore (.comp l1 l3 l2 t)
  | fetch {t1 t2 : Term} (h1 : NoStore t1) (h2 : NoStore t2) :
      NoStore (.fetch t1 t2)
  | labLit {l : Label} : NoStore (.labLit l)
  | joinOp {t1 t2 : Term} (h1 : NoStore t1) (h2 : NoStore t2) :
      NoStore (.joinOp t1 t2)
  | meetOp {t1 t2 : Term} (h1 : NoStore t1) (h2 : NoStore t2) :
      NoStore (.meetOp t1 t2)

/-- Corrected cost model: as `CostModel`, but rule C4 charges only
    non-point nullary producers. -/
structure CostModelC where
  budget : {In Out : Type} → (In → Dist Out) → Nat → Budget
  accounts : {In Out : Type} → (In → Dist Out) → Prop
  accounts_pure : ∀ {In Out : Type} (x : Out),
    accounts (fun _ : In => Dist.pure x)
  accounts_bind : ∀ {In Mid Out : Type} (f : In → Dist Mid) (g : Mid → Dist Out),
    accounts f → accounts g → accounts (fun a => Dist.bind (f a) g)
  budget_pure : ∀ {In Out : Type} (x : Out) (n : Nat),
    budget (fun _ : In => Dist.pure x) n ≤ ⟨0, 0, 1, 0, 0⟩
  budget_bind : ∀ {In Mid Out : Type} (f : In → Dist Mid) (g : Mid → Dist Out)
      (n : Nat), accounts f → accounts g →
    budget (fun a => Dist.bind (f a) g) n ≤
      budget f n + (budget g n +
        ⟨0, 0, (budget f n).outSupport * (budget g n).outSupport, 0, 0⟩)
  budget_support : ∀ {In Out : Type} (f : In → Dist Out) (a : In) (n : Nat),
    accounts f → (f a).length ≤ (budget f n).outSupport
  budget_crypto : ∀ {X : Type} (c : Unit → Dist X) (n : Nat),
    accounts c → (∀ x : X, c () ≠ Dist.pure x) →
    (c ()).length ≤ (budget c n).cryptoCalls

/-- Corrected cost model: as `CostModelC`, but `budget_bind` charges
    the bind's crypto work multiplicatively — the product term
    appears in the `cryptoCalls` slot as well as in `outSupport`.
    Stated, not proved inhabited. -/
structure CostModelM where
  budget : {In Out : Type} → (In → Dist Out) → Nat → Budget
  accounts : {In Out : Type} → (In → Dist Out) → Prop
  accounts_pure : ∀ {In Out : Type} (x : Out),
    accounts (fun _ : In => Dist.pure x)
  accounts_bind : ∀ {In Mid Out : Type} (f : In → Dist Mid) (g : Mid → Dist Out),
    accounts f → accounts g → accounts (fun a => Dist.bind (f a) g)
  budget_pure : ∀ {In Out : Type} (x : Out) (n : Nat),
    budget (fun _ : In => Dist.pure x) n ≤ ⟨0, 0, 1, 0, 0⟩
  budget_bind : ∀ {In Mid Out : Type} (f : In → Dist Mid) (g : Mid → Dist Out)
      (n : Nat), accounts f → accounts g →
    budget (fun a => Dist.bind (f a) g) n ≤
      budget f n + (budget g n +
        ⟨0, 0, (budget f n).outSupport * (budget g n).outSupport, 0,
          (budget f n).outSupport * (budget g n).outSupport⟩)
  budget_support : ∀ {In Out : Type} (f : In → Dist Out) (a : In) (n : Nat),
    accounts f → (f a).length ≤ (budget f n).outSupport
  budget_crypto : ∀ {X : Type} (c : Unit → Dist X) (n : Nat),
    accounts c → (∀ x : X, c () ≠ Dist.pure x) →
    (c ()).length ≤ (budget c n).cryptoCalls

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

/-- Prefix of lists (this core has no `List.IsPrefix`): `l₁` is a
    prefix of `l₂` iff `l₂ = l₁ ++ t` for some tail `t`. -/
def ListPrefix {α : Type} (l₁ l₂ : List α) : Prop := ∃ t, l₁ ++ t = l₂

theorem ListPrefix.refl {α : Type} (l : List α) : ListPrefix l l :=
  ⟨[], List.append_nil _⟩

theorem ListPrefix.trans {α : Type} {l₁ l₂ l₃ : List α} :
    ListPrefix l₁ l₂ → ListPrefix l₂ l₃ → ListPrefix l₁ l₃ := by
  intro ⟨t1, h1⟩ ⟨t2, h2⟩
  exact ⟨t1 ++ t2, by rw [← List.append_assoc, h1, h2]⟩

/-- Weight-splitting between distributions: `d'` is `d` with some
    entries split into two entries of the same value whose weights
    sum (up to `≈`) to the original. -/
inductive DistSplit {α : Type} : Dist α → Dist α → Prop
  | nil : DistSplit [] []
  | cons {a : α} {w : Frac} {d d' : Dist α} (h : DistSplit d d') :
      DistSplit ((a, w) :: d) ((a, w) :: d')
  | split {a : α} {w w1 w2 : Frac} {d d' : Dist α}
      (hw : Frac.add w1 w2 ≈ w) (h : DistSplit d d') :
      DistSplit ((a, w) :: d) ((a, w1) :: (a, w2) :: d')

theorem DistSplit.refl {α : Type} (d : Dist α) : DistSplit d d := by
  induction d with
  | nil => exact .nil
  | cons p rest ih =>
      obtain ⟨a, w⟩ := p
      exact .cons ih

/-- N-ary split: `d'` is `d` with some entries split into finite
    lists of same-valued entries whose weights sum (up to `≈`) to
    the original. Binary `DistSplit` is the two-piece case. -/
inductive DistSplitN {α : Type} : Dist α → Dist α → Prop
  | nil : DistSplitN [] []
  | cons {a : α} {w : Frac} {d d' : Dist α} (h : DistSplitN d d') :
      DistSplitN ((a, w) :: d) ((a, w) :: d')
  | split {a : α} {w : Frac} {ws : List Frac} {d d' : Dist α}
      (hw : Frac.sum ws ≈ w) (h : DistSplitN d d') :
      DistSplitN ((a, w) :: d) ((ws.map fun w' => (a, w')) ++ d')

theorem DistSplitN.refl {α : Type} (d : Dist α) : DistSplitN d d := by
  induction d with
  | nil => exact .nil
  | cons p rest ih =>
      obtain ⟨a, w⟩ := p
      exact .cons ih

/-- Classical equality on real configurations (function fields, so no
    computable `DecidableEq`): needed for the per-value filter. -/
noncomputable instance {Msg PubKey PrivKey : Type} :
    DecidableEq (RealCfg Msg PubKey PrivKey) :=
  Classical.typeDecidableEq _

/-- Classical equality on interaction histories (needed for the
    per-value filter over `inters`); parallel to the `RealCfg`
    instance already in the file. -/
noncomputable instance {Msg : Type} : DecidableEq (List (RealInt Msg)) :=
  Classical.typeDecidableEq _

/-- Constructor-count size of a term: every node counts 1, so every
    term has size ≥ 1. -/
def Term.size : Term → Nat
  | .var _ => 1
  | .lam t => 1 + Term.size t
  | .app t1 t2 => 1 + Term.size t1 + Term.size t2
  | .fix t => 1 + Term.size t
  | .if_ t1 t2 t3 => 1 + Term.size t1 + Term.size t2 + Term.size t3
  | .ret t => 1 + Term.size t
  | .done t => 1 + Term.size t
  | .bind t1 t2 => 1 + Term.size t1 + Term.size t2
  | .label t1 t2 => 1 + Term.size t1 + Term.size t2
  | .labelOf t => 1 + Term.size t
  | .unlabel t => 1 + Term.size t
  | .getLabel => 1
  | .getClearance => 1
  | .lowerClearance t => 1 + Term.size t
  | .toLabeled t1 t2 => 1 + Term.size t1 + Term.size t2
  | .comp _ _ _ t => 1 + Term.size t
  | .store t1 t2 => 1 + Term.size t1 + Term.size t2
  | .fetch t1 t2 => 1 + Term.size t1 + Term.size t2
  | .labLit _ => 1
  | .joinOp t1 t2 => 1 + Term.size t1 + Term.size t2
  | .meetOp t1 t2 => 1 + Term.size t1 + Term.size t2
  | .val _ => 1

/-- The syntactic subterm relation: `s` occurs in `t`, including `t`
    itself (`refl`). One constructor per subterm position. -/
inductive Term.Subterm : Term → Term → Prop where
  | refl {t : Term} : Term.Subterm t t
  | lam {s t : Term} : Term.Subterm s t → Term.Subterm s (.lam t)
  | appL {s t1 t2 : Term} : Term.Subterm s t1 → Term.Subterm s (.app t1 t2)
  | appR {s t1 t2 : Term} : Term.Subterm s t2 → Term.Subterm s (.app t1 t2)
  | fix {s t : Term} : Term.Subterm s t → Term.Subterm s (.fix t)
  | if1 {s t1 t2 t3 : Term} : Term.Subterm s t1 → Term.Subterm s (.if_ t1 t2 t3)
  | if2 {s t1 t2 t3 : Term} : Term.Subterm s t2 → Term.Subterm s (.if_ t1 t2 t3)
  | if3 {s t1 t2 t3 : Term} : Term.Subterm s t3 → Term.Subterm s (.if_ t1 t2 t3)
  | ret {s t : Term} : Term.Subterm s t → Term.Subterm s (.ret t)
  | done {s t : Term} : Term.Subterm s t → Term.Subterm s (.done t)
  | bindL {s t1 t2 : Term} : Term.Subterm s t1 → Term.Subterm s (.bind t1 t2)
  | bindR {s t1 t2 : Term} : Term.Subterm s t2 → Term.Subterm s (.bind t1 t2)
  | labelL {s t1 t2 : Term} : Term.Subterm s t1 → Term.Subterm s (.label t1 t2)
  | labelR {s t1 t2 : Term} : Term.Subterm s t2 → Term.Subterm s (.label t1 t2)
  | labelOf {s t : Term} : Term.Subterm s t → Term.Subterm s (.labelOf t)
  | unlabel {s t : Term} : Term.Subterm s t → Term.Subterm s (.unlabel t)
  | lowerClearance {s t : Term} : Term.Subterm s t → Term.Subterm s (.lowerClearance t)
  | toLabeledL {s t1 t2 : Term} : Term.Subterm s t1 → Term.Subterm s (.toLabeled t1 t2)
  | toLabeledR {s t1 t2 : Term} : Term.Subterm s t2 → Term.Subterm s (.toLabeled t1 t2)
  | comp {s : Term} {l1 l3 l2 : Label} {t : Term} : Term.Subterm s t → Term.Subterm s (.comp l1 l3 l2 t)
  | storeL {s t1 t2 : Term} : Term.Subterm s t1 → Term.Subterm s (.store t1 t2)
  | storeR {s t1 t2 : Term} : Term.Subterm s t2 → Term.Subterm s (.store t1 t2)
  | fetchL {s t1 t2 : Term} : Term.Subterm s t1 → Term.Subterm s (.fetch t1 t2)
  | fetchR {s t1 t2 : Term} : Term.Subterm s t2 → Term.Subterm s (.fetch t1 t2)
  | joinL {s t1 t2 : Term} : Term.Subterm s t1 → Term.Subterm s (.joinOp t1 t2)
  | joinR {s t1 t2 : Term} : Term.Subterm s t2 → Term.Subterm s (.joinOp t1 t2)
  | meetL {s t1 t2 : Term} : Term.Subterm s t1 → Term.Subterm s (.meetOp t1 t2)
  | meetR {s t1 t2 : Term} : Term.Subterm s t2 → Term.Subterm s (.meetOp t1 t2)

/-- A subterm is no bigger than its superterm; a proper subterm is
    strictly smaller. -/
theorem Term.Subterm.size_le {s t : Term} (h : Term.Subterm s t) :
    Term.size s ≤ Term.size t := by
  induction h with
  | refl => exact Nat.le_refl _
  | lam _ ih => simp only [Term.size]; omega
  | appL _ ih => simp only [Term.size]; omega
  | appR _ ih => simp only [Term.size]; omega
  | fix _ ih => simp only [Term.size]; omega
  | if1 _ ih => simp only [Term.size]; omega
  | if2 _ ih => simp only [Term.size]; omega
  | if3 _ ih => simp only [Term.size]; omega
  | ret _ ih => simp only [Term.size]; omega
  | done _ ih => simp only [Term.size]; omega
  | bindL _ ih => simp only [Term.size]; omega
  | bindR _ ih => simp only [Term.size]; omega
  | labelL _ ih => simp only [Term.size]; omega
  | labelR _ ih => simp only [Term.size]; omega
  | labelOf _ ih => simp only [Term.size]; omega
  | unlabel _ ih => simp only [Term.size]; omega
  | lowerClearance _ ih => simp only [Term.size]; omega
  | toLabeledL _ ih => simp only [Term.size]; omega
  | toLabeledR _ ih => simp only [Term.size]; omega
  | comp _ ih => simp only [Term.size]; omega
  | storeL _ ih => simp only [Term.size]; omega
  | storeR _ ih => simp only [Term.size]; omega
  | fetchL _ ih => simp only [Term.size]; omega
  | fetchR _ ih => simp only [Term.size]; omega
  | joinL _ ih => simp only [Term.size]; omega
  | joinR _ ih => simp only [Term.size]; omega
  | meetL _ ih => simp only [Term.size]; omega
  | meetR _ ih => simp only [Term.size]; omega

/-- The subterm relation is transitive. -/
theorem Term.Subterm.trans {s t u : Term}
    (h1 : Term.Subterm s t) (h2 : Term.Subterm t u) : Term.Subterm s u := by
  revert h1
  induction h2 with
  | refl => exact id
  | lam _ ih => exact fun h1 => Term.Subterm.lam (ih h1)
  | appL _ ih => exact fun h1 => Term.Subterm.appL (ih h1)
  | appR _ ih => exact fun h1 => Term.Subterm.appR (ih h1)
  | fix _ ih => exact fun h1 => Term.Subterm.fix (ih h1)
  | if1 _ ih => exact fun h1 => Term.Subterm.if1 (ih h1)
  | if2 _ ih => exact fun h1 => Term.Subterm.if2 (ih h1)
  | if3 _ ih => exact fun h1 => Term.Subterm.if3 (ih h1)
  | ret _ ih => exact fun h1 => Term.Subterm.ret (ih h1)
  | done _ ih => exact fun h1 => Term.Subterm.done (ih h1)
  | bindL _ ih => exact fun h1 => Term.Subterm.bindL (ih h1)
  | bindR _ ih => exact fun h1 => Term.Subterm.bindR (ih h1)
  | labelL _ ih => exact fun h1 => Term.Subterm.labelL (ih h1)
  | labelR _ ih => exact fun h1 => Term.Subterm.labelR (ih h1)
  | labelOf _ ih => exact fun h1 => Term.Subterm.labelOf (ih h1)
  | unlabel _ ih => exact fun h1 => Term.Subterm.unlabel (ih h1)
  | lowerClearance _ ih => exact fun h1 => Term.Subterm.lowerClearance (ih h1)
  | toLabeledL _ ih => exact fun h1 => Term.Subterm.toLabeledL (ih h1)
  | toLabeledR _ ih => exact fun h1 => Term.Subterm.toLabeledR (ih h1)
  | comp _ ih => exact fun h1 => Term.Subterm.comp (ih h1)
  | storeL _ ih => exact fun h1 => Term.Subterm.storeL (ih h1)
  | storeR _ ih => exact fun h1 => Term.Subterm.storeR (ih h1)
  | fetchL _ ih => exact fun h1 => Term.Subterm.fetchL (ih h1)
  | fetchR _ ih => exact fun h1 => Term.Subterm.fetchR (ih h1)
  | joinL _ ih => exact fun h1 => Term.Subterm.joinL (ih h1)
  | joinR _ ih => exact fun h1 => Term.Subterm.joinR (ih h1)
  | meetL _ ih => exact fun h1 => Term.Subterm.meetL (ih h1)
  | meetR _ ih => exact fun h1 => Term.Subterm.meetR (ih h1)

inductive Term.InstOf : Term → Term → Prop where
  | refl {t : Term} : Term.InstOf t t
  | subst {u v s : Term} {n : Nat} : Term.InstOf u v → Term.InstOf (Term.subst u n s) v
  | shift {u v : Term} {c : Nat} : Term.InstOf u v → Term.InstOf (Term.shift c u) v

theorem Term.InstOf.trans {a b c : Term} (h1 : Term.InstOf a b) (h2 : Term.InstOf b c) :
    Term.InstOf a c := by
  revert h2
  induction h1 with
  | refl => intro h2; exact h2
  | subst _ ih => intro h2; exact Term.InstOf.subst (ih h2)
  | shift _ ih => intro h2; exact Term.InstOf.shift (ih h2)

/-- Subterm is preserved by plugging: every subterm of `t` is a
    subterm of `plug E t`. -/
theorem Term.Subterm.plug {s t : Term} (h : Term.Subterm s t) (E : ECtx) :
    Term.Subterm s (plug E t) := by
  induction E with
  | hole => exact h
  | appL E t2 ih => exact Term.Subterm.appL ih
  | appR v E ih => exact Term.Subterm.appR ih
  | ifC E t2 t3 ih => exact Term.Subterm.if1 ih
  | bindL E t2 ih => exact Term.Subterm.bindL ih
  | labelL E t2 ih => exact Term.Subterm.labelL ih
  | labelR v E ih => exact Term.Subterm.labelR ih
  | labelOfC E ih => exact Term.Subterm.labelOf ih
  | unlabelC E ih => exact Term.Subterm.unlabel ih
  | lowerClearanceC E ih => exact Term.Subterm.lowerClearance ih
  | toLabeledL E t2 ih => exact Term.Subterm.toLabeledL ih
  | compC l1 l3 l2 E ih => exact Term.Subterm.comp ih
  | storeL E t2 ih => exact Term.Subterm.storeL ih
  | storeR v E ih => exact Term.Subterm.storeR ih
  | fetchL E t2 ih => exact Term.Subterm.fetchL ih
  | fetchR v E ih => exact Term.Subterm.fetchR ih
  | joinL E t2 ih => exact Term.Subterm.joinL ih
  | joinR v E ih => exact Term.Subterm.joinR ih
  | meetL E t2 ih => exact Term.Subterm.meetL ih
  | meetR v E ih => exact Term.Subterm.meetR ih

/-- Origin closure of a base term: built from subterms of `base`
    by substitution, term formers, and taking subterms. -/
inductive Term.Origin (base : Term) : Term → Prop where
  | sub {t : Term} : Term.Subterm t base → Term.Origin base t
  | subst {b v : Term} :
      Term.Origin base b → Term.Origin base v →
      Term.Origin base (Term.subst b 0 v)
  | lam {t : Term} : Term.Origin base t → Term.Origin base (.lam t)
  | app {a b : Term} :
      Term.Origin base a → Term.Origin base b → Term.Origin base (.app a b)
  | fix {t : Term} : Term.Origin base t → Term.Origin base (.fix t)
  | if_ {a b c : Term} :
      Term.Origin base a → Term.Origin base b → Term.Origin base c →
      Term.Origin base (.if_ a b c)
  | ret {t : Term} : Term.Origin base t → Term.Origin base (.ret t)
  | done {t : Term} : Term.Origin base t → Term.Origin base (.done t)
  | bind {a b : Term} :
      Term.Origin base a → Term.Origin base b → Term.Origin base (.bind a b)
  | label {a b : Term} :
      Term.Origin base a → Term.Origin base b → Term.Origin base (.label a b)
  | labelOf {t : Term} : Term.Origin base t → Term.Origin base (.labelOf t)
  | unlabel {t : Term} : Term.Origin base t → Term.Origin base (.unlabel t)
  | lowerClearance {t : Term} :
      Term.Origin base t → Term.Origin base (.lowerClearance t)
  | toLabeled {a b : Term} :
      Term.Origin base a → Term.Origin base b →
      Term.Origin base (.toLabeled a b)
  | comp {l1 l3 l2 : Label} {t : Term} :
      Term.Origin base t → Term.Origin base (.comp l1 l3 l2 t)
  | store {a b : Term} :
      Term.Origin base a → Term.Origin base b → Term.Origin base (.store a b)
  | fetch {a b : Term} :
      Term.Origin base a → Term.Origin base b → Term.Origin base (.fetch a b)
  | joinOp {a b : Term} :
      Term.Origin base a → Term.Origin base b → Term.Origin base (.joinOp a b)
  | meetOp {a b : Term} :
      Term.Origin base a → Term.Origin base b → Term.Origin base (.meetOp a b)
  | subterm {t u : Term} :
      Term.Origin base t → Term.Subterm u t → Term.Origin base u

/-- Base case: the post-leaving term is an origin term of itself. -/
theorem Term.Origin.base (base : Term) : Term.Origin base base :=
  Term.Origin.sub Term.Subterm.refl

/-- Depth-indexed var budget: every `.var k` at lam-depth `j`
    satisfies `k ≤ j + B`. Only `.lam` increments depth. -/
def Term.VarBudget (B : Nat) : Term → Prop
  | .var k => k ≤ B
  | .lam t => Term.VarBudget (B + 1) t
  | .fix t => Term.VarBudget B t
  | .app a b => Term.VarBudget B a ∧ Term.VarBudget B b
  | .if_ a b c =>
      Term.VarBudget B a ∧ Term.VarBudget B b ∧ Term.VarBudget B c
  | .ret t => Term.VarBudget B t
  | .done t => Term.VarBudget B t
  | .bind a b => Term.VarBudget B a ∧ Term.VarBudget B b
  | .label a b => Term.VarBudget B a ∧ Term.VarBudget B b
  | .labelOf t => Term.VarBudget B t
  | .unlabel t => Term.VarBudget B t
  | .lowerClearance t => Term.VarBudget B t
  | .toLabeled a b => Term.VarBudget B a ∧ Term.VarBudget B b
  | .comp _ _ _ t => Term.VarBudget B t
  | .store a b => Term.VarBudget B a ∧ Term.VarBudget B b
  | .fetch a b => Term.VarBudget B a ∧ Term.VarBudget B b
  | .joinOp a b => Term.VarBudget B a ∧ Term.VarBudget B b
  | .meetOp a b => Term.VarBudget B a ∧ Term.VarBudget B b
  | .getLabel => True
  | .getClearance => True
  | .labLit _ => True
  | .val _ => True

/-- Shifting at any cutoff raises the budget by at most one:
    free indices grow by one, lam-depth is unchanged. -/
theorem Term.VarBudget.shift {B c : Nat} :
    ∀ {t : Term}, Term.VarBudget B t →
      Term.VarBudget (B + 1) (Term.shift c t) := by
  intro t
  induction t generalizing B c with
  | var k =>
    intro h
    have hk : k ≤ B := h
    show Term.VarBudget (B + 1) (if k < c then .var k else .var (k + 1))
    split <;> show _ ≤ B + 1 <;> omega
  | lam t ih => intro h; exact ih h
  | app a b iha ihb => intro h; exact ⟨iha h.1, ihb h.2⟩
  | if_ a b c iha ihb ihc =>
    intro h; exact ⟨iha h.1, ihb h.2.1, ihc h.2.2⟩
  | bind a b iha ihb => intro h; exact ⟨iha h.1, ihb h.2⟩
  | label a b iha ihb => intro h; exact ⟨iha h.1, ihb h.2⟩
  | toLabeled a b iha ihb => intro h; exact ⟨iha h.1, ihb h.2⟩
  | store a b iha ihb => intro h; exact ⟨iha h.1, ihb h.2⟩
  | fetch a b iha ihb => intro h; exact ⟨iha h.1, ihb h.2⟩
  | joinOp a b iha ihb => intro h; exact ⟨iha h.1, ihb h.2⟩
  | meetOp a b iha ihb => intro h; exact ⟨iha h.1, ihb h.2⟩
  | fix t ih => intro h; exact ih h
  | ret t ih => intro h; exact ih h
  | done t ih => intro h; exact ih h
  | labelOf t ih => intro h; exact ih h
  | unlabel t ih => intro h; exact ih h
  | lowerClearance t ih => intro h; exact ih h
  | comp l1 l3 l2 t ih => intro h; exact ih h
  | getLabel => intro h; exact h
  | getClearance => intro h; exact h
  | labLit l => intro h; exact h
  | val v => intro h; exact h

/-- Budget under substitution: the value's variables are shifted
    by their binder depth in the body, and their lam-depth grows
    by the same amount, so the budget is preserved. This is the
    depth bookkeeping §233's candidate 1 lacked. -/
theorem Term.VarBudget.subst :
    ∀ {B j : Nat} {b v : Term}, Term.VarBudget (B + j) v →
      Term.VarBudget (B + j + 1) b →
      Term.VarBudget (B + j) (Term.subst b j v) := by
  intro B j b
  induction b generalizing B j with
  | var m =>
    intro v hv h
    have hm : m ≤ B + j + 1 := h
    show Term.VarBudget (B + j)
      (if m = j then v else if m > j then .var (m - 1) else .var m)
    split
    · exact hv
    · split <;> show _ ≤ B + j <;> omega
  | lam t ih =>
    intro v hv h
    show Term.VarBudget (B + j + 1) (Term.subst t (j + 1) (Term.shift 0 v))
    exact ih (j := j + 1) (Term.VarBudget.shift (c := 0) hv) h
  | app a b iha ihb => intro v hv h; exact ⟨iha hv h.1, ihb hv h.2⟩
  | if_ a b c iha ihb ihc =>
    intro v hv h; exact ⟨iha hv h.1, ihb hv h.2.1, ihc hv h.2.2⟩
  | bind a b iha ihb => intro v hv h; exact ⟨iha hv h.1, ihb hv h.2⟩
  | label a b iha ihb => intro v hv h; exact ⟨iha hv h.1, ihb hv h.2⟩
  | toLabeled a b iha ihb => intro v hv h; exact ⟨iha hv h.1, ihb hv h.2⟩
  | store a b iha ihb => intro v hv h; exact ⟨iha hv h.1, ihb hv h.2⟩
  | fetch a b iha ihb => intro v hv h; exact ⟨iha hv h.1, ihb hv h.2⟩
  | joinOp a b iha ihb => intro v hv h; exact ⟨iha hv h.1, ihb hv h.2⟩
  | meetOp a b iha ihb => intro v hv h; exact ⟨iha hv h.1, ihb hv h.2⟩
  | fix t ih => intro v hv h; exact ih hv h
  | ret t ih => intro v hv h; exact ih hv h
  | done t ih => intro v hv h; exact ih hv h
  | labelOf t ih => intro v hv h; exact ih hv h
  | unlabel t ih => intro v hv h; exact ih hv h
  | lowerClearance t ih => intro v hv h; exact ih hv h
  | comp l1 l3 l2 t ih => intro v hv h; exact ih hv h
  | getLabel => intro v hv h; exact h
  | getClearance => intro v hv h; exact h
  | labLit l => intro v hv h; exact h
  | val w => intro v hv h; exact h

/-- The fourth candidate clause: depth-indexed Origin. -/
def Term.OriginD (base : Term) (B : Nat) (t : Term) : Prop :=
  Term.Origin base t ∧ Term.VarBudget B t

/-- Base case: the post-leaving term satisfies the clause at its
    own budget. -/
theorem Term.OriginD.base {E' : ECtx} {S : Term} {B : Nat}
    (hB : Term.VarBudget B (plug E' S)) :
    Term.OriginD (plug E' S) B (plug E' S) :=
  ⟨Term.Origin.base _, hB⟩

/-- Non-occurrence-local clause candidate: every var-containing
    subterm of `t` has size at most `B`. -/
def Term.VarSubBound (B : Nat) (t : Term) : Prop :=
  ∀ u : Term, Term.Subterm u t →
    (∃ k : Nat, Term.Subterm (.var k) u) → Term.size u ≤ B

/-- Base case: the bound holds at budget `size t`, in particular
    at the post-leaving term `plug E' S`. -/
theorem Term.VarSubBound.base (t : Term) :
    Term.VarSubBound (Term.size t) t :=
  fun u hu _ => Term.Subterm.size_le hu

/-- Head-free terms: not lambda/done/val/labLit-headed. Every
    frame-headed or app-headed term is head-free, hence a
    non-value that cannot supply the head of a redex at a
    surrounding frame. -/
def Term.HeadFree : Term → Prop
  | .lam _ => False
  | .done _ => False
  | .val _ => False
  | .labLit _ => False
  | _ => True

theorem Term.HeadFree.app (a b : Term) : Term.HeadFree (.app a b) :=
  trivial

/-- Syntactic no-high-subvalue discipline: every labeled subvalue
    carries a label low w.r.t. `ell`. -/
inductive NoHighSubvalue330 (ell : Label) : Val → Prop
  | unit : NoHighSubvalue330 ell .unit
  | bool (b : Bool) : NoHighSubvalue330 ell (.bool b)
  | str (s : String) : NoHighSubvalue330 ell (.str s)
  | pair {a b : Val} (ha : NoHighSubvalue330 ell a)
      (hb : NoHighSubvalue330 ell b) :
      NoHighSubvalue330 ell (.pair a b)
  | labeled {v : Val} {l : Label} (hlow : confLe l.C ell.C)
      (hv : NoHighSubvalue330 ell v) :
      NoHighSubvalue330 ell (.labeled v l)

/-- Term-level no-high invariant: every occurring value is
    `NoHighSubvalue330`, every label literal is low, and every
    compartment's saved labels are low. -/
inductive TermNoHigh333 (ell : Label) : Term → Prop
  | var (n : Nat) : TermNoHigh333 ell (.var n)
  | lam {t : Term} (h : TermNoHigh333 ell t) :
      TermNoHigh333 ell (.lam t)
  | app {t1 t2 : Term} (h1 : TermNoHigh333 ell t1)
      (h2 : TermNoHigh333 ell t2) : TermNoHigh333 ell (.app t1 t2)
  | fix {t : Term} (h : TermNoHigh333 ell t) :
      TermNoHigh333 ell (.fix t)
  | if_ {t1 t2 t3 : Term} (h1 : TermNoHigh333 ell t1)
      (h2 : TermNoHigh333 ell t2) (h3 : TermNoHigh333 ell t3) :
      TermNoHigh333 ell (.if_ t1 t2 t3)
  | ret {t : Term} (h : TermNoHigh333 ell t) :
      TermNoHigh333 ell (.ret t)
  | done {t : Term} (h : TermNoHigh333 ell t) :
      TermNoHigh333 ell (.done t)
  | bind {t1 t2 : Term} (h1 : TermNoHigh333 ell t1)
      (h2 : TermNoHigh333 ell t2) : TermNoHigh333 ell (.bind t1 t2)
  | label {t1 t2 : Term} (h1 : TermNoHigh333 ell t1)
      (h2 : TermNoHigh333 ell t2) : TermNoHigh333 ell (.label t1 t2)
  | labelOf {t : Term} (h : TermNoHigh333 ell t) :
      TermNoHigh333 ell (.labelOf t)
  | unlabel {t : Term} (h : TermNoHigh333 ell t) :
      TermNoHigh333 ell (.unlabel t)
  | getLabel : TermNoHigh333 ell .getLabel
  | getClearance : TermNoHigh333 ell .getClearance
  | lowerClearance {t : Term} (h : TermNoHigh333 ell t) :
      TermNoHigh333 ell (.lowerClearance t)
  | toLabeled {t1 t2 : Term} (h1 : TermNoHigh333 ell t1)
      (h2 : TermNoHigh333 ell t2) :
      TermNoHigh333 ell (.toLabeled t1 t2)
  | comp {l1 l3 l2 : Label} {t : Term}
      (h1 : confLe l1.C ell.C) (h3 : confLe l3.C ell.C)
      (h2 : confLe l2.C ell.C) (h : TermNoHigh333 ell t) :
      TermNoHigh333 ell (.comp l1 l3 l2 t)
  | store {t1 t2 : Term} (h1 : TermNoHigh333 ell t1)
      (h2 : TermNoHigh333 ell t2) : TermNoHigh333 ell (.store t1 t2)
  | fetch {t1 t2 : Term} (h1 : TermNoHigh333 ell t1)
      (h2 : TermNoHigh333 ell t2) : TermNoHigh333 ell (.fetch t1 t2)
  | labLit {l : Label} (h : confLe l.C ell.C) :
      TermNoHigh333 ell (.labLit l)
  | joinOp {t1 t2 : Term} (h1 : TermNoHigh333 ell t1)
      (h2 : TermNoHigh333 ell t2) :
      TermNoHigh333 ell (.joinOp t1 t2)
  | meetOp {t1 t2 : Term} (h1 : TermNoHigh333 ell t1)
      (h2 : TermNoHigh333 ell t2) :
      TermNoHigh333 ell (.meetOp t1 t2)
  | val {v : Val} (h : NoHighSubvalue330 ell v) :
      TermNoHigh333 ell (.val v)

/-- The redex of `a` sits under the entry context `E01`. -/
def Under338 (E01 : ECtx) (a : LIOCfg) : Prop :=
  ∃ E' r, findRedex a.term = some (ECtx.comp E01 E', r)

/-- Path-local all-under reachability: every step on the path
    starts under `E01`. -/
inductive AllUnderReach338 (ell : Label) (E01 : ECtx) :
    LIOCfg → LIOCfg → Prop
  | refl {c : LIOCfg} : AllUnderReach338 ell E01 c c
  | step {c c' d : LIOCfg} {α : Event}
      (hUnder : Under338 E01 c) (hStep : FRStep ell c α c')
      (hRest : AllUnderReach338 ell E01 c' d) :
      AllUnderReach338 ell E01 c d

/-- Full one-hole term contexts: the hole may sit
    in any subterm position, including under a
    lambda and in `if` branches, where `ECtx`
    cannot put it. Self-embedding (§352) needs
    exactly those positions. -/
inductive Ctx355 where
  | hole : Ctx355
  | lam : Ctx355 → Ctx355
  | appL : Ctx355 → Term → Ctx355
  | appR : Term → Ctx355 → Ctx355
  | fix : Ctx355 → Ctx355
  | ifC : Ctx355 → Term → Term → Ctx355
  | ifThen : Term → Ctx355 → Term → Ctx355
  | ifElse : Term → Term → Ctx355 → Ctx355
  | ret : Ctx355 → Ctx355
  | done : Ctx355 → Ctx355
  | bindL : Ctx355 → Term → Ctx355
  | bindR : Term → Ctx355 → Ctx355
  | labelL : Ctx355 → Term → Ctx355
  | labelR : Term → Ctx355 → Ctx355
  | labelOf : Ctx355 → Ctx355
  | unlabel : Ctx355 → Ctx355
  | lowerClearance : Ctx355 → Ctx355
  | toLabeledL : Ctx355 → Term → Ctx355
  | toLabeledR : Term → Ctx355 → Ctx355
  | comp : Label → Label → Label → Ctx355 → Ctx355
  | storeL : Ctx355 → Term → Ctx355
  | storeR : Term → Ctx355 → Ctx355
  | fetchL : Ctx355 → Term → Ctx355
  | fetchR : Term → Ctx355 → Ctx355
  | joinL : Ctx355 → Term → Ctx355
  | joinR : Term → Ctx355 → Ctx355
  | meetL : Ctx355 → Term → Ctx355
  | meetR : Term → Ctx355 → Ctx355

/-- Plug a term into a full context's hole. -/
def plug355 : Ctx355 → Term → Term
  | .hole, t => t
  | .lam C, t => .lam (plug355 C t)
  | .appL C t2, t => .app (plug355 C t) t2
  | .appR t1 C, t => .app t1 (plug355 C t)
  | .fix C, t => .fix (plug355 C t)
  | .ifC C t2 t3, t => .if_ (plug355 C t) t2 t3
  | .ifThen t1 C t3, t => .if_ t1 (plug355 C t) t3
  | .ifElse t1 t2 C, t => .if_ t1 t2 (plug355 C t)
  | .ret C, t => .ret (plug355 C t)
  | .done C, t => .done (plug355 C t)
  | .bindL C t2, t => .bind (plug355 C t) t2
  | .bindR t1 C, t => .bind t1 (plug355 C t)
  | .labelL C t2, t => .label (plug355 C t) t2
  | .labelR t1 C, t => .label t1 (plug355 C t)
  | .labelOf C, t => .labelOf (plug355 C t)
  | .unlabel C, t => .unlabel (plug355 C t)
  | .lowerClearance C, t =>
    .lowerClearance (plug355 C t)
  | .toLabeledL C t2, t =>
    .toLabeled (plug355 C t) t2
  | .toLabeledR t1 C, t =>
    .toLabeled t1 (plug355 C t)
  | .comp l1 l3 l2 C, t =>
    .comp l1 l3 l2 (plug355 C t)
  | .storeL C t2, t => .store (plug355 C t) t2
  | .storeR t1 C, t => .store t1 (plug355 C t)
  | .fetchL C t2, t => .fetch (plug355 C t) t2
  | .fetchR t1 C, t => .fetch t1 (plug355 C t)
  | .joinL C t2, t => .joinOp (plug355 C t) t2
  | .joinR t1 C, t => .joinOp t1 (plug355 C t)
  | .meetL C t2, t => .meetOp (plug355 C t) t2
  | .meetR t1 C, t => .meetOp t1 (plug355 C t)

/-- General term reduction: one `DirectStep` in an
    arbitrary full context, labels existentially
    quantified. -/
def Step355 (t t' : Term) : Prop :=
  ∃ (ell lcur lclr lcur' lclr' : Label)
    (C : Ctx355) (r r' : Term) (α : Event),
    t = plug355 C r ∧
    DirectStep ell ⟨lcur, lclr, r⟩ α
      ⟨lcur', lclr', r'⟩ ∧
    t' = plug355 C r'

/-- Reflexive-transitive closure of `Step355`. -/
inductive Reach355 : Term → Term → Prop where
  | refl {t : Term} : Reach355 t t
  | step {t t' t'' : Term} (h : Step355 t t')
      (h2 : Reach355 t' t'') : Reach355 t t''

/-- Message type for the tagged-layer scheme: a payload with
    its signature list and the stack of encryption keys
    applied to it (outermost first), or junk. -/
inductive Msg362 where
  | msg : List Nat → Val × Val × Nat → List String → Msg362
  | junk : Msg362
  deriving DecidableEq, Repr

/-- Configurations reachable from an initial configuration
    under the step consumer's moves: real-step outcomes and
    strategy inters-replacement. -/
inductive Reach371 {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (ell : Label)
    (S : Dist (List (RealInt Msg)) → Dist (List (RealInt Msg))) :
    RealCfg Msg PubKey PrivKey → RealCfg Msg PubKey PrivKey →
    Prop where
  | refl (rc : RealCfg Msg PubKey PrivKey) :
      Reach371 cs codec ell S rc rc
  | step {rc rc1 rc2 : RealCfg Msg PubKey PrivKey} :
      Reach371 cs codec ell S rc rc1 →
      rc2 ∈ (realStepFn cs codec ell rc1).map Prod.fst →
      Reach371 cs codec ell S rc rc2
  | strat {rc rc1 : RealCfg Msg PubKey PrivKey} :
      Reach371 cs codec ell S rc rc1 →
      Reach371 cs codec ell S rc
        { rc1 with inters := S rc1.inters }

/-- Messages enc is actually called on by serialize: a
    bundled encoded payload, or an outcome of encrypting
    such a message (the next layer's input). -/
inductive ArisingEncMsg379 {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) : Msg → Prop where
  | bundle (x : Val × Val × Nat) (sigs : List Signature) :
      ArisingEncMsg379 cs codec
        (codec.bundle (codec.encode x) sigs)
  | step {pk : PubKey} {m m' : Msg} :
      ArisingEncMsg379 cs codec m →
      m' ∈ (cs.enc pk m).map Prod.fst →
      ArisingEncMsg379 cs codec m'

/-- Reachable arising messages by enc depth: depth `0` is
    a bundled encoded payload whose signature list is an
    actual `signLayers` outcome; depth `d+1` is an enc
    outcome of a depth-`d` message. -/
inductive ArisingAt380 {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) : Nat → Msg → Prop where
  | bundle (x : Val × Val × Nat)
      (ks : List (PubKey × PrivKey)) (sigs : List Signature) :
      sigs ∈ (signLayers cs ks (codec.encode x)).map
        Prod.fst →
      ArisingAt380 cs codec 0
        (codec.bundle (codec.encode x) sigs)
  | step {d : Nat} {pk : PubKey} {sk : PrivKey}
      {m m' : Msg} :
      ArisingAt380 cs codec d m →
      m' ∈ (cs.enc pk m).map Prod.fst →
      ArisingAt380 cs codec (d + 1) m'

/-- Reachable arising messages at enc depth `d` whose
    bundle was signed by at most `n` integrity keys. -/
inductive ArisingAtSig381 {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (n : Nat) :
    Nat → Msg → Prop where
  | bundle (x : Val × Val × Nat)
      (ks : List (PubKey × PrivKey)) (sigs : List Signature) :
      ks.length ≤ n →
      sigs ∈ (signLayers cs ks (codec.encode x)).map
        Prod.fst →
      ArisingAtSig381 cs codec n 0
        (codec.bundle (codec.encode x) sigs)
  | step {d : Nat} {pk : PubKey} {sk : PrivKey}
      {m m' : Msg} :
      ArisingAtSig381 cs codec n d m →
      m' ∈ (cs.enc pk m).map Prod.fst →
      ArisingAtSig381 cs codec n (d + 1) m'

variable {Msg Signature PubKey PrivKey : Type}

variable {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}

variable {codec : Codec Msg Signature}

variable {P : Keystore PubKey PrivKey} {ell : Label}

/-- A selection of the four enc pieces. -/
structure Sel414 where
  base : Bool
  row : Bool
  col : Bool
  corner : Bool

variable {Msg Signature PubKey PrivKey : Type}

variable {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}

variable {codec : Codec Msg Signature}

variable {P : Keystore PubKey PrivKey} {ell : Label}

variable {Msg Signature PubKey PrivKey : Type}

variable {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}

variable {codec : Codec Msg Signature}

variable {P : Keystore PubKey PrivKey} {ell : Label}

variable {Msg Signature PubKey PrivKey : Type}

variable {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}

variable {codec : Codec Msg Signature}

variable {P : Keystore PubKey PrivKey} {ell : Label}

variable {Msg Signature PubKey PrivKey : Type}

variable {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}

variable {codec : Codec Msg Signature}

variable {P : Keystore PubKey PrivKey} {ell : Label}

variable {Msg Signature PubKey PrivKey : Type}

variable {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}

variable {codec : Codec Msg Signature}

variable {P : Keystore PubKey PrivKey} {ell : Label}

variable {Msg Signature PubKey PrivKey : Type}

variable {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}

variable {codec : Codec Msg Signature}

variable {P : Keystore PubKey PrivKey} {ell : Label}

variable {Msg Signature PubKey PrivKey : Type}

variable {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}

variable {codec : Codec Msg Signature}

variable {P : Keystore PubKey PrivKey} {ell : Label}

variable {Msg Signature PubKey PrivKey : Type}

variable {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}

variable {codec : Codec Msg Signature}

variable {P : Keystore PubKey PrivKey} {ell : Label}

variable {Msg Signature PubKey PrivKey : Type}

variable {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}

variable {codec : Codec Msg Signature}

variable {P : Keystore PubKey PrivKey} {ell : Label}

variable {Msg Signature PubKey PrivKey : Type}

variable {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}

variable {codec : Codec Msg Signature}

variable {P : Keystore PubKey PrivKey} {ell : Label}

variable {Msg Signature PubKey PrivKey : Type}

variable {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}

variable {codec : Codec Msg Signature}

variable {P : Keystore PubKey PrivKey} {ell : Label}

variable {Msg Signature PubKey PrivKey : Type}

variable {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}

variable {codec : Codec Msg Signature}

variable {P : Keystore PubKey PrivKey} {ell : Label}

variable {Msg Signature PubKey PrivKey : Type}

variable {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}

variable {codec : Codec Msg Signature}

variable {P : Keystore PubKey PrivKey} {ell : Label}

variable {Msg Signature PubKey PrivKey : Type}

variable {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}

variable {codec : Codec Msg Signature}

variable {P : Keystore PubKey PrivKey} {ell : Label}

variable {Msg Signature PubKey PrivKey : Type}

variable {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}

variable {codec : Codec Msg Signature}

variable {P : Keystore PubKey PrivKey} {ell : Label}

variable {Msg Signature PubKey PrivKey : Type}

variable {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}

variable {codec : Codec Msg Signature}

variable {P : Keystore PubKey PrivKey} {ell : Label}

variable {Msg Signature PubKey PrivKey : Type}

variable {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}

variable {codec : Codec Msg Signature}

variable {P : Keystore PubKey PrivKey} {ell : Label}

/-- `Typed` with ground leaves relaxed: a
    literal may be typed at any ground type.
    This is exactly the typing damage a fetch
    mismatch can do, since fetches return
    ground values. -/
inductive GTyped473 : List Ty → Term → Ty → Prop
  | val {Γ : List Ty} {v : Val} {τ : Ty}
      (hg : Ground τ) : GTyped473 Γ (.val v) τ
  | var {Γ : List Ty} {n : Nat} {τ : Ty}
      (h : Γ[n]? = some τ) :
      GTyped473 Γ (.var n) τ
  | lam {Γ : List Ty} {t : Term} {τ1 τ2 : Ty}
      (h : GTyped473 (τ1 :: Γ) t τ2) :
      GTyped473 Γ (.lam t) (.fn τ1 τ2)
  | app {Γ : List Ty} {t1 t2 : Term} {τ1 τ2 : Ty}
      (h1 : GTyped473 Γ t1 (.fn τ1 τ2))
      (h2 : GTyped473 Γ t2 τ1) :
      GTyped473 Γ (.app t1 t2) τ2
  | fix {Γ : List Ty} {t : Term} {τ : Ty}
      (h : GTyped473 Γ t (.fn τ τ)) :
      GTyped473 Γ (.fix t) τ
  | if_ {Γ : List Ty} {t1 t2 t3 : Term} {τ : Ty}
      (h1 : GTyped473 Γ t1 .bool)
      (h2 : GTyped473 Γ t2 τ)
      (h3 : GTyped473 Γ t3 τ) :
      GTyped473 Γ (.if_ t1 t2 t3) τ
  | ret {Γ : List Ty} {t : Term} {τ : Ty}
      (h : GTyped473 Γ t τ) :
      GTyped473 Γ (.ret t) (.lio τ)
  | done {Γ : List Ty} {t : Term} {τ : Ty}
      (h : GTyped473 Γ t τ)
      (hv : isValue t = true) :
      GTyped473 Γ (.done t) (.lio τ)
  | bind {Γ : List Ty} {t1 t2 : Term} {τ1 τ2 : Ty}
      (h1 : GTyped473 Γ t1 (.lio τ1))
      (h2 : GTyped473 Γ t2 (.fn τ1 (.lio τ2))) :
      GTyped473 Γ (.bind t1 t2) (.lio τ2)
  | label {Γ : List Ty} {t1 t2 : Term} {τ : Ty}
      (h1 : GTyped473 Γ t1 .label)
      (h2 : GTyped473 Γ t2 τ) :
      GTyped473 Γ (.label t1 t2) (.lio (.labeled τ))
  | labelOf {Γ : List Ty} {t : Term} {τ : Ty}
      (h : GTyped473 Γ t (.labeled τ)) :
      GTyped473 Γ (.labelOf t) (.lio .label)
  | unlabel {Γ : List Ty} {t : Term} {τ : Ty}
      (h : GTyped473 Γ t (.labeled τ)) :
      GTyped473 Γ (.unlabel t) (.lio τ)
  | getLabel {Γ : List Ty} :
      GTyped473 Γ .getLabel (.lio .label)
  | getClearance {Γ : List Ty} :
      GTyped473 Γ .getClearance (.lio .label)
  | lowerClearance {Γ : List Ty} {t : Term}
      (h : GTyped473 Γ t .label) :
      GTyped473 Γ (.lowerClearance t) (.lio .unit)
  | toLabeled {Γ : List Ty} {t1 t2 : Term} {τ : Ty}
      (h1 : GTyped473 Γ t1 .label)
      (h2 : GTyped473 Γ t2 (.lio τ)) (hg : Ground τ) :
      GTyped473 Γ (.toLabeled t1 t2)
        (.lio (.labeled τ))
  | comp {Γ : List Ty} {l1 l3 l2 : Label}
      {t : Term} {τ : Ty}
      (h : GTyped473 Γ t (.lio τ)) (hg : Ground τ)
      (h1 : labelLe l1 l2) (h2 : labelLe l2 l3) :
      GTyped473 Γ (.comp l1 l3 l2 t)
        (.lio (.labeled τ))
  | store {Γ : List Ty} {t1 t2 : Term} {τ : Ty}
      (hKey : ∃ s : String, t1 = .val (.str s))
      (h2 : GTyped473 Γ t2 (.labeled τ)) :
      GTyped473 Γ (.store t1 t2) (.lio .unit)
  | fetch {Γ : List Ty} {t1 t2 : Term} {τ : Ty}
      (hKey : ∃ s : String, t1 = .val (.str s))
      (h2 : GTyped473 Γ t2 (.labeled τ)) :
      GTyped473 Γ (.fetch t1 t2)
        (.lio (.labeled τ))
  | labLit {Γ : List Ty} {l : Label} :
      GTyped473 Γ (.labLit l) .label
  | joinOp {Γ : List Ty} {t1 t2 : Term}
      (h1 : GTyped473 Γ t1 .label)
      (h2 : GTyped473 Γ t2 .label) :
      GTyped473 Γ (.joinOp t1 t2) .label
  | meetOp {Γ : List Ty} {t1 t2 : Term}
      (h1 : GTyped473 Γ t1 .label)
      (h2 : GTyped473 Γ t2 .label) :
      GTyped473 Γ (.meetOp t1 t2) .label

/-- Types equal modulo ground leaves: the exact
    ambiguity `GTyped473` introduces. -/
inductive TyRel475 : Ty → Ty → Prop
  | ground {τ1 τ2 : Ty} (h1 : Ground τ1)
      (h2 : Ground τ2) : TyRel475 τ1 τ2
  | label : TyRel475 .label .label
  | pair {τ1 τ2 σ1 σ2 : Ty}
      (h1 : TyRel475 τ1 σ1)
      (h2 : TyRel475 τ2 σ2) :
      TyRel475 (.pair τ1 τ2) (.pair σ1 σ2)
  | labeled {τ σ : Ty} (h : TyRel475 τ σ) :
      TyRel475 (.labeled τ) (.labeled σ)
  | fn {τ1 τ2 σ1 σ2 : Ty}
      (h1 : TyRel475 τ1 σ1)
      (h2 : TyRel475 τ2 σ2) :
      TyRel475 (.fn τ1 τ2) (.fn σ1 σ2)
  | lio {τ σ : Ty} (h : TyRel475 τ σ) :
      TyRel475 (.lio τ) (.lio σ)

/-- Constructor skeleton: `t` matches `L`
    constructor-by-constructor, except that a
    variable leaf of `L` matches any `t`. This
    is exactly what substitution and shifting
    preserve. -/
inductive Skel477 : Term → Term → Prop where
  | varR {t : Term} {n : Nat} :
      Skel477 t (.var n)
  | lam {t u : Term} (h : Skel477 t u) :
      Skel477 (.lam t) (.lam u)
  | app {t1 t2 u1 u2 : Term}
      (h1 : Skel477 t1 u1) (h2 : Skel477 t2 u2) :
      Skel477 (.app t1 t2) (.app u1 u2)
  | fix {t u : Term} (h : Skel477 t u) :
      Skel477 (.fix t) (.fix u)
  | if_ {t1 t2 t3 u1 u2 u3 : Term}
      (h1 : Skel477 t1 u1) (h2 : Skel477 t2 u2)
      (h3 : Skel477 t3 u3) :
      Skel477 (.if_ t1 t2 t3) (.if_ u1 u2 u3)
  | ret {t u : Term} (h : Skel477 t u) :
      Skel477 (.ret t) (.ret u)
  | done {t u : Term} (h : Skel477 t u) :
      Skel477 (.done t) (.done u)
  | bind {t1 t2 u1 u2 : Term}
      (h1 : Skel477 t1 u1) (h2 : Skel477 t2 u2) :
      Skel477 (.bind t1 t2) (.bind u1 u2)
  | label {t1 t2 u1 u2 : Term}
      (h1 : Skel477 t1 u1) (h2 : Skel477 t2 u2) :
      Skel477 (.label t1 t2) (.label u1 u2)
  | labelOf {t u : Term} (h : Skel477 t u) :
      Skel477 (.labelOf t) (.labelOf u)
  | unlabel {t u : Term} (h : Skel477 t u) :
      Skel477 (.unlabel t) (.unlabel u)
  | getLabel : Skel477 .getLabel .getLabel
  | getClearance :
      Skel477 .getClearance .getClearance
  | lowerClearance {t u : Term}
      (h : Skel477 t u) :
      Skel477 (.lowerClearance t)
        (.lowerClearance u)
  | toLabeled {t1 t2 u1 u2 : Term}
      (h1 : Skel477 t1 u1) (h2 : Skel477 t2 u2) :
      Skel477 (.toLabeled t1 t2)
        (.toLabeled u1 u2)
  | comp {l1 l3 l2 : Label} {t u : Term}
      (h : Skel477 t u) :
      Skel477 (.comp l1 l3 l2 t)
        (.comp l1 l3 l2 u)
  | store {t1 t2 u1 u2 : Term}
      (h1 : Skel477 t1 u1) (h2 : Skel477 t2 u2) :
      Skel477 (.store t1 t2) (.store u1 u2)
  | fetch {t1 t2 u1 u2 : Term}
      (h1 : Skel477 t1 u1) (h2 : Skel477 t2 u2) :
      Skel477 (.fetch t1 t2) (.fetch u1 u2)
  | labLit {l : Label} :
      Skel477 (.labLit l) (.labLit l)
  | joinOp {t1 t2 u1 u2 : Term}
      (h1 : Skel477 t1 u1) (h2 : Skel477 t2 u2) :
      Skel477 (.joinOp t1 t2) (.joinOp u1 u2)
  | meetOp {t1 t2 u1 u2 : Term}
      (h1 : Skel477 t1 u1) (h2 : Skel477 t2 u2) :
      Skel477 (.meetOp t1 t2) (.meetOp u1 u2)
  | val {v : Val} : Skel477 (.val v) (.val v)

/-- §482: value low equivalence strengthened to `valTy` agreement
    at labeled values (ordinary `valLowEquivC` only asks for the
    coarse `valType` tag, which is not injective on pairs). -/
inductive ValLowEquivTy482 (ell : Label) : Val → Val → Prop
  | unit : ValLowEquivTy482 ell .unit .unit
  | bool {b : Bool} : ValLowEquivTy482 ell (.bool b) (.bool b)
  | str {s : String} : ValLowEquivTy482 ell (.str s) (.str s)
  | pair {v1 v2 v1' v2' : Val}
      (h1 : ValLowEquivTy482 ell v1 v1')
      (h2 : ValLowEquivTy482 ell v2 v2') :
      ValLowEquivTy482 ell (.pair v1 v2) (.pair v1' v2')
  | labeled {v v' : Val} {l : Label}
      (hLow : confLe l.C ell.C → ValLowEquivTy482 ell v v')
      (hTy : valTy v = valTy v') :
      ValLowEquivTy482 ell (.labeled v l) (.labeled v' l)

/-- §482: term low equivalence with the strengthened value case —
    `termLowEquivC` plus `valTy` agreement at values. -/
inductive TermLowEquivTy482 (ell : Label) : Term → Term → Prop
  | var {n : Nat} : TermLowEquivTy482 ell (.var n) (.var n)
  | lam {t t' : Term} (h : TermLowEquivTy482 ell t t') :
      TermLowEquivTy482 ell (.lam t) (.lam t')
  | app {t1 t2 t1' t2' : Term}
      (h1 : TermLowEquivTy482 ell t1 t1')
      (h2 : TermLowEquivTy482 ell t2 t2') :
      TermLowEquivTy482 ell (.app t1 t2) (.app t1' t2')
  | fix {t t' : Term} (h : TermLowEquivTy482 ell t t') :
      TermLowEquivTy482 ell (.fix t) (.fix t')
  | if_ {t1 t2 t3 t1' t2' t3' : Term}
      (h1 : TermLowEquivTy482 ell t1 t1')
      (h2 : TermLowEquivTy482 ell t2 t2')
      (h3 : TermLowEquivTy482 ell t3 t3') :
      TermLowEquivTy482 ell (.if_ t1 t2 t3) (.if_ t1' t2' t3')
  | ret {t t' : Term} (h : TermLowEquivTy482 ell t t') :
      TermLowEquivTy482 ell (.ret t) (.ret t')
  | done {t t' : Term} (h : TermLowEquivTy482 ell t t') :
      TermLowEquivTy482 ell (.done t) (.done t')
  | bind {t1 t2 t1' t2' : Term}
      (h1 : TermLowEquivTy482 ell t1 t1')
      (h2 : TermLowEquivTy482 ell t2 t2') :
      TermLowEquivTy482 ell (.bind t1 t2) (.bind t1' t2')
  | label {t1 t2 t1' t2' : Term}
      (h1 : TermLowEquivTy482 ell t1 t1')
      (h2 : TermLowEquivTy482 ell t2 t2') :
      TermLowEquivTy482 ell (.label t1 t2) (.label t1' t2')
  | labelOf {t t' : Term} (h : TermLowEquivTy482 ell t t') :
      TermLowEquivTy482 ell (.labelOf t) (.labelOf t')
  | unlabel {t t' : Term} (h : TermLowEquivTy482 ell t t') :
      TermLowEquivTy482 ell (.unlabel t) (.unlabel t')
  | getLabel : TermLowEquivTy482 ell .getLabel .getLabel
  | getClearance : TermLowEquivTy482 ell .getClearance .getClearance
  | lowerClearance {t t' : Term} (h : TermLowEquivTy482 ell t t') :
      TermLowEquivTy482 ell (.lowerClearance t) (.lowerClearance t')
  | toLabeled {t1 t2 t1' t2' : Term}
      (h1 : TermLowEquivTy482 ell t1 t1')
      (h2 : TermLowEquivTy482 ell t2 t2') :
      TermLowEquivTy482 ell (.toLabeled t1 t2) (.toLabeled t1' t2')
  | comp {l1 l3 l2 : Label} {t t' : Term}
      (h : TermLowEquivTy482 ell t t') :
      TermLowEquivTy482 ell (.comp l1 l3 l2 t) (.comp l1 l3 l2 t')
  | store {t1 t2 t1' t2' : Term}
      (h1 : TermLowEquivTy482 ell t1 t1')
      (h2 : TermLowEquivTy482 ell t2 t2') :
      TermLowEquivTy482 ell (.store t1 t2) (.store t1' t2')
  | fetch {t1 t2 t1' t2' : Term}
      (h1 : TermLowEquivTy482 ell t1 t1')
      (h2 : TermLowEquivTy482 ell t2 t2') :
      TermLowEquivTy482 ell (.fetch t1 t2) (.fetch t1' t2')
  | labLit {l : Label} : TermLowEquivTy482 ell (.labLit l) (.labLit l)
  | joinOp {t1 t2 t1' t2' : Term}
      (h1 : TermLowEquivTy482 ell t1 t1')
      (h2 : TermLowEquivTy482 ell t2 t2') :
      TermLowEquivTy482 ell (.joinOp t1 t2) (.joinOp t1' t2')
  | meetOp {t1 t2 t1' t2' : Term}
      (h1 : TermLowEquivTy482 ell t1 t1')
      (h2 : TermLowEquivTy482 ell t2 t2') :
      TermLowEquivTy482 ell (.meetOp t1 t2) (.meetOp t1' t2')
  | val {v v' : Val} (h : ValLowEquivTy482 ell v v') :
      TermLowEquivTy482 ell (.val v) (.val v')

/-- §487: event agreement strengthened to `valTy` agreement at
    `put`/`got` values. -/
inductive EvLowEquivTy487 (ell : Label) : Event → Event → Prop
  | skip : EvLowEquivTy487 ell .skip .skip
  | put {v v' : Val} {l : Label} {k : Val}
      (h : ValLowEquivTy482 ell (.labeled v l) (.labeled v' l)) :
      EvLowEquivTy487 ell (.put v l k) (.put v' l k)
  | got {v v' : Val} {l : Label} {k : Val}
      (h : ValLowEquivTy482 ell (.labeled v l) (.labeled v' l)) :
      EvLowEquivTy487 ell (.got v l k) (.got v' l k)
  | nothing {k : Val} : EvLowEquivTy487 ell (.nothing k) (.nothing k)

/-- §487: configuration agreement with the low clause strengthened
    to `TermLowEquivTy482`; both-high clause unchanged. -/
inductive CfgLowEquivTy487 (ell : Label) : LIOCfg → LIOCfg → Prop
  | low {lcur lclr : Label} {t t' : Term}
      (h : TermLowEquivTy482 ell t t') :
      CfgLowEquivTy487 ell ⟨lcur, lclr, t⟩ ⟨lcur, lclr, t'⟩
  | high {lcur lclr lcur' lclr' : Label} {t t' : Term}
      (h1 : ¬ confLe lcur.C ell.C) (h2 : ¬ confLe lcur'.C ell.C)
      (h3 : ¬ confLe lclr.C ell.C) (h4 : ¬ confLe lclr'.C ell.C) :
      CfgLowEquivTy487 ell ⟨lcur, lclr, t⟩ ⟨lcur', lclr', t'⟩

/-- §491: fetch-typing of an event at a signature — the per-event
    form of `Rest479`'s `hGot` facts. -/
def GotTyped491 (Sig : Val → Ty) (α : Event) : Prop :=
  ∀ k v l, α = .got v l k → valTy v = Sig k

/-- §497: context agreement with side terms strengthened to
    `TermLowEquivTy482` — the mirror of `ctxLowEquivC`. -/
inductive CtxLowEquivTy497 (ell : Label) : ECtx → ECtx → Prop
  | hole : CtxLowEquivTy497 ell .hole .hole
  | appL {E E' : ECtx} {t t' : Term}
      (hE : CtxLowEquivTy497 ell E E')
      (ht : TermLowEquivTy482 ell t t') :
      CtxLowEquivTy497 ell (.appL E t) (.appL E' t')
  | appR {v v' : Term} {E E' : ECtx}
      (hv : TermLowEquivTy482 ell v v')
      (hE : CtxLowEquivTy497 ell E E') :
      CtxLowEquivTy497 ell (.appR v E) (.appR v' E')
  | ifC {E E' : ECtx} {t2 t3 t2' t3' : Term}
      (hE : CtxLowEquivTy497 ell E E')
      (h2 : TermLowEquivTy482 ell t2 t2')
      (h3 : TermLowEquivTy482 ell t3 t3') :
      CtxLowEquivTy497 ell (.ifC E t2 t3) (.ifC E' t2' t3')
  | bindL {E E' : ECtx} {t t' : Term}
      (hE : CtxLowEquivTy497 ell E E')
      (ht : TermLowEquivTy482 ell t t') :
      CtxLowEquivTy497 ell (.bindL E t) (.bindL E' t')
  | labelL {E E' : ECtx} {t t' : Term}
      (hE : CtxLowEquivTy497 ell E E')
      (ht : TermLowEquivTy482 ell t t') :
      CtxLowEquivTy497 ell (.labelL E t) (.labelL E' t')
  | labelR {v v' : Term} {E E' : ECtx}
      (hv : TermLowEquivTy482 ell v v')
      (hE : CtxLowEquivTy497 ell E E') :
      CtxLowEquivTy497 ell (.labelR v E) (.labelR v' E')
  | labelOfC {E E' : ECtx} (hE : CtxLowEquivTy497 ell E E') :
      CtxLowEquivTy497 ell (.labelOfC E) (.labelOfC E')
  | unlabelC {E E' : ECtx} (hE : CtxLowEquivTy497 ell E E') :
      CtxLowEquivTy497 ell (.unlabelC E) (.unlabelC E')
  | lowerClearanceC {E E' : ECtx}
      (hE : CtxLowEquivTy497 ell E E') :
      CtxLowEquivTy497 ell (.lowerClearanceC E) (.lowerClearanceC E')
  | toLabeledL {E E' : ECtx} {t t' : Term}
      (hE : CtxLowEquivTy497 ell E E')
      (ht : TermLowEquivTy482 ell t t') :
      CtxLowEquivTy497 ell (.toLabeledL E t) (.toLabeledL E' t')
  | compC {l1 l3 l2 : Label} {E E' : ECtx}
      (hE : CtxLowEquivTy497 ell E E') :
      CtxLowEquivTy497 ell (.compC l1 l3 l2 E) (.compC l1 l3 l2 E')
  | storeL {E E' : ECtx} {t t' : Term}
      (hE : CtxLowEquivTy497 ell E E')
      (ht : TermLowEquivTy482 ell t t') :
      CtxLowEquivTy497 ell (.storeL E t) (.storeL E' t')
  | storeR {v v' : Term} {E E' : ECtx}
      (hv : TermLowEquivTy482 ell v v')
      (hE : CtxLowEquivTy497 ell E E') :
      CtxLowEquivTy497 ell (.storeR v E) (.storeR v' E')
  | fetchL {E E' : ECtx} {t t' : Term}
      (hE : CtxLowEquivTy497 ell E E')
      (ht : TermLowEquivTy482 ell t t') :
      CtxLowEquivTy497 ell (.fetchL E t) (.fetchL E' t')
  | fetchR {v v' : Term} {E E' : ECtx}
      (hv : TermLowEquivTy482 ell v v')
      (hE : CtxLowEquivTy497 ell E E') :
      CtxLowEquivTy497 ell (.fetchR v E) (.fetchR v' E')
  | joinL {E E' : ECtx} {t t' : Term}
      (hE : CtxLowEquivTy497 ell E E')
      (ht : TermLowEquivTy482 ell t t') :
      CtxLowEquivTy497 ell (.joinL E t) (.joinL E' t')
  | joinR {v v' : Term} {E E' : ECtx}
      (hv : TermLowEquivTy482 ell v v')
      (hE : CtxLowEquivTy497 ell E E') :
      CtxLowEquivTy497 ell (.joinR v E) (.joinR v' E')
  | meetL {E E' : ECtx} {t t' : Term}
      (hE : CtxLowEquivTy497 ell E E')
      (ht : TermLowEquivTy482 ell t t') :
      CtxLowEquivTy497 ell (.meetL E t) (.meetL E' t')
  | meetR {v v' : Term} {E E' : ECtx}
      (hv : TermLowEquivTy482 ell v v')
      (hE : CtxLowEquivTy497 ell E E') :
      CtxLowEquivTy497 ell (.meetR v E) (.meetR v' E')

/-- §497: a low-phase paired chain — paired findRedex steps
    from a strengthened-agreeing, commonly store-typed entry
    pair, each step landing at a low current label, with
    got-agreement and got-typing assumed per step (the exact
    external data `frStep497_transport` isolates). -/
inductive PairedLowReach497 (ell : Label) (Sig : Val → Ty)
    (Γ : List Ty) (τ : Ty) : LIOCfg → LIOCfg → Prop
  | refl {lcur lclr : Label} {t1 t2 : Term}
      (hTy : TermLowEquivTy482 ell t1 t2)
      (hS1 : STyped Sig Γ t1 τ) (hS2 : STyped Sig Γ t2 τ) :
      PairedLowReach497 ell Sig Γ τ ⟨lcur, lclr, t1⟩ ⟨lcur, lclr, t2⟩
  | step {c1 c2 c1' c2' : LIOCfg} {α1 α2 : Event}
      (hReach : PairedLowReach497 ell Sig Γ τ c1 c2)
      (s1 : FRStep ell c1 α1 c1') (s2 : FRStep ell c2 α2 c2')
      (hGotEv : (∃ v l k, α1 = .got v l k) ∨
          (∃ v l k, α2 = .got v l k) → evLowEquivC ell α1 α2)
      (hGot1 : GotTyped491 Sig α1) (hGot2 : GotTyped491 Sig α2)
      (hLow' : confLe c1'.lcur.C ell.C) :
      PairedLowReach497 ell Sig Γ τ c1' c2'

/-- §501: the two events of a paired step are backed by a paired
    real fetch: same key and default label, store entries in
    histories from both distributions, events equal to the
    `deserialize` outcomes at each side's version. -/
def FetchBacked501 {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey)
    (rc0 rc1 : RealCfg Msg PubKey PrivKey) (α1 α2 : Event) : Prop :=
  ∃ (k : Val) (ld : Label) (R0 R1 : List (RealInt Msg))
    (c0 c1 : Msg) (l0 l1 : Label),
    R0 ∈ rc0.inters.map Prod.fst ∧ R1 ∈ rc1.inters.map Prod.fst ∧
    realStoreOf R0 k = some (c0, l0) ∧
    realStoreOf R1 k = some (c1, l1) ∧
    ((deserialize cs codec P ld c0 k (rc0.versions k) = none ∧
        α1 = .nothing k ∧
        deserialize cs codec P ld c1 k (rc1.versions k) = none ∧
        α2 = .nothing k) ∨
      ∃ (v0 v1 : Val),
        deserialize cs codec P ld c0 k (rc0.versions k) =
          some (v0, ld) ∧
        α1 = .got v0 ld k ∧
        deserialize cs codec P ld c1 k (rc1.versions k) =
          some (v1, ld) ∧
        α2 = .got v1 ld k)

/-- §501: the paired low chain over real configurations,
    carrying `AlignedRealCfg` in its state. §497's assumed
    got-agreement is replaced by fetch backing; alignment at
    each new state is supplied by `aligned501_cfg_update`
    (cfg-only steps) or `realStep_align_low360` (real steps). -/
inductive PairedRealReach501 {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey)
    (ell : Label) (Sig : Val → Ty) (Γ : List Ty) (τ : Ty) :
    RealCfg Msg PubKey PrivKey → RealCfg Msg PubKey PrivKey → Prop
  | refl {rc0 rc1 : RealCfg Msg PubKey PrivKey}
      (hAlign : AlignedRealCfg cs codec P ell rc0 rc1)
      (hLcur : rc0.cfg.lcur = rc1.cfg.lcur)
      (hLclr : rc0.cfg.lclr = rc1.cfg.lclr)
      (hTy : TermLowEquivTy482 ell rc0.cfg.term rc1.cfg.term)
      (hS0 : STyped Sig Γ rc0.cfg.term τ)
      (hS1 : STyped Sig Γ rc1.cfg.term τ) :
      PairedRealReach501 cs codec P ell Sig Γ τ rc0 rc1
  | step {rc0 rc1 rc0' rc1' : RealCfg Msg PubKey PrivKey}
      {α1 α2 : Event} {c1' c2' : LIOCfg}
      (hReach : PairedRealReach501 cs codec P ell Sig Γ τ rc0 rc1)
      (s1 : FRStep ell rc0.cfg α1 c1') (s2 : FRStep ell rc1.cfg α2 c2')
      (hCfg0 : rc0'.cfg = c1') (hCfg1 : rc1'.cfg = c2')
      (hAlign' : AlignedRealCfg cs codec P ell rc0' rc1')
      (hBack : (∃ v l k, α1 = .got v l k) ∨
          (∃ v l k, α2 = .got v l k) →
        FetchBacked501 cs codec P rc0 rc1 α1 α2)
      (hGot1 : GotTyped491 Sig α1) (hGot2 : GotTyped491 Sig α2)
      (hLow' : confLe c1'.lcur.C ell.C) :
      PairedRealReach501 cs codec P ell Sig Γ τ rc0' rc1'

/-- Head constructors that a non-hole
    plug can have. -/
inductive PlugHead553 : Term → Prop where
  | app {a b : Term} :
      PlugHead553 (.app a b)
  | if_ {a b c : Term} :
      PlugHead553 (.if_ a b c)
  | bind {a b : Term} :
      PlugHead553 (.bind a b)
  | label {a b : Term} :
      PlugHead553 (.label a b)
  | labelOf {a : Term} :
      PlugHead553 (.labelOf a)
  | unlabel {a : Term} :
      PlugHead553 (.unlabel a)
  | lowerClearance {a : Term} :
      PlugHead553 (.lowerClearance a)
  | toLabeled {a b : Term} :
      PlugHead553 (.toLabeled a b)
  | comp {l1 l3 l2 : Label} {a : Term} :
      PlugHead553 (.comp l1 l3 l2 a)
  | store {a b : Term} :
      PlugHead553 (.store a b)
  | fetch {a b : Term} :
      PlugHead553 (.fetch a b)
  | joinOp {a b : Term} :
      PlugHead553 (.joinOp a b)
  | meetOp {a b : Term} :
      PlugHead553 (.meetOp a b)

/-- Messages serialization can ever encrypt: bundled
    payloads, closed under encryption outcomes. -/
inductive EncReach581 {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) : Msg → Prop where
  | bundle (x : Val × Val × Nat) (ss : List Signature) :
      EncReach581 cs codec (codec.bundle (codec.encode x) ss)
  | enc (pk : PubKey) {m c : Msg} :
      EncReach581 cs codec m →
      c ∈ (cs.enc pk m).map Prod.fst →
      EncReach581 cs codec c

/-- Messages serialization over `P` can ever encrypt:
    bundled payloads, closed under encryption outcomes
    at keys occurring in `P` with a secret present. -/
inductive EncReach586 {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (P : Keystore PubKey PrivKey) : Msg → Prop where
  | bundle (x : Val × Val × Nat) (ss : List Signature) :
      EncReach586 cs codec P (codec.bundle (codec.encode x) ss)
  | enc (pk : PubKey) (sk : PrivKey)
      (hlook : ∃ q, P.lookup q = some (pk, some sk)) {m c : Msg} :
      EncReach586 cs codec P m →
      c ∈ (cs.enc pk m).map Prod.fst →
      EncReach586 cs codec P c

/-- Messages serialization over `P` can ever encrypt:
    bundled payloads whose signature list came out of
    the sign layers over `P`, closed under encryption
    outcomes at keys occurring in `P`. -/
inductive EncReach591 {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (P : Keystore PubKey PrivKey) : Msg → Prop where
  | bundle (x : Val × Val × Nat) (ss : List Signature)
      (cls : List Clause)
      (hss : ss ∈ (signLayers cs (catKeys P cls)
        (codec.encode x)).map Prod.fst) :
      EncReach591 cs codec P (codec.bundle (codec.encode x) ss)
  | enc (pk : PubKey) (sk : PrivKey)
      (hlook : ∃ q, P.lookup q = some (pk, some sk)) {m c : Msg} :
      EncReach591 cs codec P m →
      c ∈ (cs.enc pk m).map Prod.fst →
      EncReach591 cs codec P c

/-- Messages serialization over `P` can ever encrypt:
    bundled payloads at a positive version index whose
    signature list came out of the sign layers over `P`,
    closed under encryption outcomes at keys occurring
    in `P`. -/
inductive EncReach595 {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature)
    (P : Keystore PubKey PrivKey) : Msg → Prop where
  | bundle (x : Val × Val × Nat) (ss : List Signature)
      (cls : List Clause) (hn : 1 ≤ x.2.2)
      (hss : ss ∈ (signLayers cs (catKeys P cls)
        (codec.encode x)).map Prod.fst) :
      EncReach595 cs codec P (codec.bundle (codec.encode x) ss)
  | enc (pk : PubKey) (sk : PrivKey)
      (hlook : ∃ q, P.lookup q = some (pk, some sk)) {m c : Msg} :
      EncReach595 cs codec P m →
      c ∈ (cs.enc pk m).map Prod.fst →
      EncReach595 cs codec P c

/-- A spine built only from
    `ifC` frames. -/
inductive IfCOnly630 : ECtx → Prop where
  | hole : IfCOnly630 .hole
  | ifC {E : ECtx} {a b : Term} :
      IfCOnly630 E →
      IfCOnly630 (.ifC E a b)

/-- A spine built only from
    `ifC` and no-side unary
    frames. -/
inductive Spine632 : ECtx → Prop where
  | hole : Spine632 .hole
  | ifC {E : ECtx} {a b : Term} :
      Spine632 E →
      Spine632 (.ifC E a b)
  | labelOfC {E : ECtx} :
      Spine632 E →
      Spine632 (.labelOfC E)
  | unlabelC {E : ECtx} :
      Spine632 E →
      Spine632 (.unlabelC E)
  | lowerClearanceC {E : ECtx} :
      Spine632 E →
      Spine632 (.lowerClearanceC E)

/-- A spine built only from
    descend-or-exit frames:
    `ifC`, no-side unary,
    `compC`, `toLabeledL`, right
    frames with value sides
    (`appR` also non-lambda),
    and left frames with
    redex-free sides. -/
inductive Spine636 : ECtx → Prop where
  | hole : Spine636 .hole
  | ifC {E : ECtx} {a b : Term} :
      Spine636 E →
      Spine636 (.ifC E a b)
  | labelOfC {E : ECtx} :
      Spine636 E →
      Spine636 (.labelOfC E)
  | unlabelC {E : ECtx} :
      Spine636 E →
      Spine636 (.unlabelC E)
  | lowerClearanceC {E : ECtx} :
      Spine636 E →
      Spine636 (.lowerClearanceC E)
  | compC {E : ECtx}
      {a b c : Label} :
      Spine636 E →
      Spine636 (.compC a b c E)
  | toLabeledL {E : ECtx}
      {s : Term} :
      Spine636 E →
      Spine636 (.toLabeledL E s)
  | labelR {E : ECtx} {v0 : Term}
      (hv : isValue v0 = true) :
      Spine636 E →
      Spine636 (.labelR v0 E)
  | storeR {E : ECtx} {v0 : Term}
      (hv : isValue v0 = true) :
      Spine636 E →
      Spine636 (.storeR v0 E)
  | fetchR {E : ECtx} {v0 : Term}
      (hv : isValue v0 = true) :
      Spine636 E →
      Spine636 (.fetchR v0 E)
  | joinR {E : ECtx} {v0 : Term}
      (hv : isValue v0 = true) :
      Spine636 E →
      Spine636 (.joinR v0 E)
  | meetR {E : ECtx} {v0 : Term}
      (hv : isValue v0 = true) :
      Spine636 E →
      Spine636 (.meetR v0 E)
  | appR {E : ECtx} {v0 : Term}
      (hv : isValue v0 = true)
      (hlam : ∀ b, v0 ≠ .lam b) :
      Spine636 E →
      Spine636 (.appR v0 E)
  | labelL {E : ECtx} {s : Term}
      (hs : findRedex s = none) :
      Spine636 E →
      Spine636 (.labelL E s)
  | storeL {E : ECtx} {s : Term}
      (hs : findRedex s = none) :
      Spine636 E →
      Spine636 (.storeL E s)
  | fetchL {E : ECtx} {s : Term}
      (hs : findRedex s = none) :
      Spine636 E →
      Spine636 (.fetchL E s)
  | joinL {E : ECtx} {s : Term}
      (hs : findRedex s = none) :
      Spine636 E →
      Spine636 (.joinL E s)
  | meetL {E : ECtx} {s : Term}
      (hs : findRedex s = none) :
      Spine636 E →
      Spine636 (.meetL E s)

/-- A spine built from `hole`,
    `ifC`, descend-or-exit frames
    (§636's `not636_unary`
    hypotheses, packaged), and
    stuck frames. -/
inductive Spine641 : ECtx → Prop where
  | hole : Spine641 .hole
  | ifC {E : ECtx} {a b : Term} :
      Spine641 E →
      Spine641 (.ifC E a b)
  | descend {E F : ECtx}
      {F' : ECtx → ECtx}
      {op : Term → Term}
      {Exit : Term → Prop}
      (hPlug : ∀ Z, plug F Z = op Z)
      (hPlug' : ∀ E Z,
        plug (F' E) Z =
          op (plug E Z))
      (hInner : ∀ Y,
        findRedexInner (op Y) =
          (if isRedex Y then
            some (.hole, Y)
          else findRedexInner Y).map
            fun p => (F' p.1, p.2))
      (hExit : ∀ (ell : Label)
        {Y : Term}
        {lcur lclr : Label}
        {β : Event} {c' : LIOCfg},
        DirectStep ell
          ⟨lcur, lclr, op Y⟩ β c' →
        Exit c'.term)
      (hExitStep : ∀ (ell : Label)
        {c c' : LIOCfg} {β : Event},
        FRStep ell c β c' →
        Exit c.term → Exit c'.term)
      (hExitNe : ∀ {t X : Term},
        Exit t → t ≠ op X)
      (hOpInj : ∀ {a b : Term},
        op a = op b → a = b)
      (hFrame : ∀ Z,
        plug (F' E) Z =
          plug F (plug E Z)) :
      Spine641 E → Spine641 (F' E)
  | stuck {E : ECtx}
      {F' : ECtx → ECtx}
      {op : Term → Term}
      (hPlug' : ∀ E Z,
        plug (F' E) Z =
          op (plug E Z))
      (hStuck : ∀ Z,
        findRedex (op Z) = none) :
      Spine641 E → Spine641 (F' E)

open Classical in

open Classical in

open Classical in

open Classical in

open Classical in

/-- Messages the serialize consumer can encrypt: bundles of
    encoded payloads, closed under encryption outcomes at
    clause-resolved keys of `P`. -/
inductive EncMsg832 {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey) :
    Msg → Prop where
  | bundle (x : Val × Val × Nat) (sigs : List Signature) :
      EncMsg832 cs codec P (codec.bundle (codec.encode x) sigs)
  | step {pk : PubKey} {sk : PrivKey} {m c : Msg}
      (hkey : ∃ cl, catKey P cl = some (pk, sk))
      (hm : EncMsg832 cs codec P m)
      (hc : c ∈ (cs.enc pk m).map Prod.fst) :
      EncMsg832 cs codec P c

/-- Messages the serialize consumer can encrypt:
    bundles of encoded payloads whose signature list
    is produced by signing at some clause list of the
    keystore, closed under encryption outcomes at
    clause-resolved keys of `P`. -/
inductive EncMsg902 {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
    (codec : Codec Msg Signature) (P : Keystore PubKey PrivKey) :
    Msg → Prop where
  | bundle (x : Val × Val × Nat) (cls : List Clause)
      (sigs : List Signature)
      (hsigs : sigs ∈ (signLayers cs (catKeys P cls)
        (codec.encode x)).map Prod.fst) :
      EncMsg902 cs codec P (codec.bundle (codec.encode x) sigs)
  | step {pk : PubKey} {sk : PrivKey} {m c : Msg}
      (hkey : ∃ cl, catKey P cl = some (pk, sk))
      (hm : EncMsg902 cs codec P m)
      (hc : c ∈ (cs.enc pk m).map Prod.fst) :
      EncMsg902 cs codec P c

variable {Msg Signature PubKey PrivKey : Type}
  (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
  (codec : Codec Msg Signature) (ell : Label)

section TraceLen974

variable {Msg Signature PubKey PrivKey : Type}
  (cs : Cryptosystem Msg Msg Signature PubKey PrivKey)
  (codec : Codec Msg Signature) (ell : Label)

end TraceLen974

/-- Serialize-arising messages: bundled encoded
    payloads, closed under encryption outputs at
    keys in `ks`.  These are exactly the messages
    `serialize`/`serializeOracle` encrypt under
    layer keys in `ks`. -/
inductive EncMsg1087 {Msg Signature PubKey PrivKey :
      Type}
    (cs : Cryptosystem Msg Msg Signature PubKey
      PrivKey) (codec : Codec Msg Signature)
    (ks : List PubKey) : Msg → Prop where
  | base (x : Val × Val × Nat)
      (sigs : List Signature) :
      EncMsg1087 cs codec ks
        (codec.bundle (codec.encode x) sigs)
  | step {pk : PubKey} {m c : Msg} :
      pk ∈ ks → EncMsg1087 cs codec ks m →
      c ∈ (cs.enc pk m).map Prod.fst →
      EncMsg1087 cs codec ks c

/-- Signature-arising messages: bundled encoded
    payloads whose signature list lies in the
    support of `signLayers` at some layer list,
    closed under encryption outputs at keys in
    `ks`.  These are exactly the messages
    `serialize`/`serializeOracle` encrypt under
    layer keys in `ks`. -/
inductive EncMsg1089 {Msg Signature PubKey PrivKey :
      Type}
    (cs : Cryptosystem Msg Msg Signature PubKey
      PrivKey) (codec : Codec Msg Signature)
    (ks : List PubKey) : Msg → Prop where
  | base (x : Val × Val × Nat)
      (sigs : List Signature)
      (layers : List (PubKey × PrivKey)) :
      sigs ∈ (signLayers cs layers
        (codec.encode x)).map Prod.fst →
      EncMsg1089 cs codec ks
        (codec.bundle (codec.encode x) sigs)
  | step {pk : PubKey} {m c : Msg} :
      pk ∈ ks → EncMsg1089 cs codec ks m →
      c ∈ (cs.enc pk m).map Prod.fst →
      EncMsg1089 cs codec ks c

/-- Held-pair signature-arising messages: bundled
    encoded payloads whose signature list lies in
    the support of `signLayers` at layers drawn
    from `pairs`, closed under encryption outputs
    at keys in `ks`.  These are exactly the
    messages `serialize`/`serializeOracle` encrypt
    under layer keys in `ks` when the signing
    layers resolve inside `pairs`. -/
inductive EncMsg1094 {Msg Signature PubKey PrivKey :
      Type}
    (cs : Cryptosystem Msg Msg Signature PubKey
      PrivKey) (codec : Codec Msg Signature)
    (ks : List PubKey)
    (pairs : List (PubKey × PrivKey)) : Msg → Prop where
  | base (x : Val × Val × Nat)
      (sigs : List Signature)
      (layers : List (PubKey × PrivKey)) :
      (∀ pair ∈ layers, pair ∈ pairs) →
      sigs ∈ (signLayers cs layers
        (codec.encode x)).map Prod.fst →
      EncMsg1094 cs codec ks pairs
        (codec.bundle (codec.encode x) sigs)
  | step {pk : PubKey} {m c : Msg} :
      pk ∈ ks → EncMsg1094 cs codec ks pairs m →
      c ∈ (cs.enc pk m).map Prod.fst →
      EncMsg1094 cs codec ks pairs c

/-- An interior gap-constant
    hybrid index: the exact site
    where the bridge conjuncts
    are spent. -/
def Interior1118
    {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j i n : Nat) :
    Prop :=
  1 ≤ i ∧
    i + 1 < hybridCount cs codec A P0
      ps j n ∧
    GapConstInRange cs codec A P0 ps j n

/-- Interior indices are decidable
    classically, for zeroing the
    hybrid family outside them. -/
noncomputable instance
    decidableInterior1118
    {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j i n : Nat) :
    Decidable (Interior1118 cs codec A
      P0 ps j i n) :=
  Classical.propDecidable _

/-- An aligned put-constant
    interior hybrid index: the
    exact site where the bridge
    conjuncts are spent. -/
def AlignedInterior1124
    {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j i n : Nat) :
    Prop :=
  Interior1118 cs codec A P0 ps j i n ∧
    RunsAligned cs codec A P0 ps j n ∧
    ∃ p : Nat, PutIndexConst cs codec A
      P0 ps j n i p

/-- Aligned indices are decidable
    classically, for zeroing the
    hybrid family outside them. -/
noncomputable instance
    decidableAlignedInterior1124
    {Msg Signature PubKey PrivKey : Type}
    [DecidableEq Msg]
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j i n : Nat) :
    Decidable (AlignedInterior1124 cs
      codec A P0 ps j i n) :=
  Classical.propDecidable _

/-- §1422: custom messages, `Unit`
    signature lists. -/
inductive Msg1422 where
  | plain : Val × Val × Nat → Msg1422
  | bundled : Val × Val × Nat →
      List Unit → Msg1422
  deriving DecidableEq, Repr

/-- §1475: messages, as §1422. -/
inductive Msg1475 where
  | plain : Val × Val × Nat → Msg1475
  | bundled : Val × Val × Nat →
      List Unit → Msg1475
  deriving DecidableEq, Repr

/-- §1454: messages, as §1422. -/
inductive Msg1454 where
  | plain : Val × Val × Nat → Msg1454
  | bundled : Val × Val × Nat →
      List Unit → Msg1454
  deriving DecidableEq, Repr

variable {Msg Signature PubKey PrivKey :
    Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {A : CTAAdversary (lioModel cs codec)}
  {P0 : Keystore PubKey PrivKey}
  {ps : List String} {j : Nat}

variable {Msg Signature PubKey PrivKey :
    Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {A : CTAAdversary (lioModel cs codec)}
  {P0 : Keystore PubKey PrivKey}
  {ps : List String} {j : Nat}

variable {Msg Signature PubKey PrivKey :
    Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {A : CTAAdversary (lioModel cs codec)}
  {P0 : Keystore PubKey PrivKey}
  {ps : List String} {j : Nat}

/-- Ideal configuration: a real
    configuration plus the table of the
    program's own stores. -/
structure IdealCfg1535
    (Msg PubKey PrivKey : Type) where
  rc : RealCfg Msg PubKey PrivKey
  table : Val → Option (Val × Label)

/-- One store of a schedule: the
    stored event, the number of
    post-store strategy
    applications, and the real and
    dummy values the store can
    carry. -/
structure Store1600 where
  ev : Val → List (RealInt ToyMsg)
  k : Nat
  real : Val
  dummy : Val

/-- Inductively ground values: the serializable values with
    no labeled node. -/
inductive GroundVal1601 : Val → Prop where
  | unit : GroundVal1601 .unit
  | bool (b : Bool) : GroundVal1601 (.bool b)
  | str (s : String) : GroundVal1601 (.str s)
  | pair {v w : Val} :
      GroundVal1601 v → GroundVal1601 w →
      GroundVal1601 (.pair v w)

/-- Ideal configuration: a real
    configuration plus the table of the
    program's own stores. -/
structure IdealCfg1607
    (Msg PubKey PrivKey : Type) where
  rc : RealCfg Msg PubKey PrivKey
  table : Val → Option (Val × Label)

/-- One store of a schedule at a
    general message type: the
    event storing a chosen value,
    the post-store application
    count, and the real and dummy
    values.  `Store1600` is the
    `ToyMsg` instance. -/
structure GenStore1624 (Msg : Type)
    where
  ev : Val → List (RealInt Msg)
  k : Nat
  real : Val
  dummy : Val

/-- Two schedules are consumer-
    related at two choices of stored
    values when they have the same
    stores in order, with equal
    counts and equal events at the
    chosen values.  Events at
    unchosen values are not
    compared. -/
inductive SchedRel1633
    (choose₁ choose₂ :
      Store1600 → Val) :
    List Store1600 →
    List Store1600 → Prop where
  | nil : SchedRel1633 choose₁
      choose₂ [] []
  | cons {s t : Store1600}
      {L₁ L₂ : List Store1600}
      (hk : s.k = t.k)
      (hev : s.ev (choose₁ s) =
        t.ev (choose₂ t))
      (h : SchedRel1633 choose₁
        choose₂ L₁ L₂) :
      SchedRel1633 choose₁ choose₂
        (s :: L₁) (t :: L₂)

open Classical in

open Classical in

open Classical in

open Classical in

/-- The corrected cost model: `CostModelM`
    restricted to trace-producing functions,
    with the pure rule charging the returned
    trace's length and an output-charging
    field. The restriction to list outputs
    is what makes output size statable; the
    changed pure rule is what the §1 clash
    forces. -/
structure TraceCostModel1657 where
  budget : {In α : Type} →
    (In → Dist (List α)) → Nat → Budget
  accounts : {In α : Type} →
    (In → Dist (List α)) → Prop
  accounts_pure : ∀ {In α : Type}
    (x : List α),
    accounts (fun _ : In => Dist.pure x)
  accounts_bind : ∀ {In α β : Type}
    (f : In → Dist (List α))
    (g : List α → Dist (List β)),
    accounts f → accounts g →
    accounts (fun a => Dist.bind (f a) g)
  budget_pure : ∀ {In α : Type}
    (x : List α) (n : Nat),
    budget (fun _ : In => Dist.pure x) n ≤
      ⟨0, 0, 1, x.length, 0⟩
  budget_bind : ∀ {In α β : Type}
    (f : In → Dist (List α))
    (g : List α → Dist (List β)) (n : Nat),
    accounts f → accounts g →
    budget (fun a => Dist.bind (f a) g) n ≤
      budget f n + (budget g n +
        ⟨0, 0,
          (budget f n).outSupport *
            (budget g n).outSupport, 0,
          (budget f n).outSupport *
            (budget g n).outSupport⟩)
  budget_support : ∀ {In α : Type}
    (f : In → Dist (List α)) (a : In)
    (n : Nat), accounts f →
    (f a).length ≤ (budget f n).outSupport
  budget_crypto : ∀ {α : Type}
    (c : Unit → Dist (List α)) (n : Nat),
    accounts c →
    (∀ x : List α, c () ≠ Dist.pure x) →
    (c ()).length ≤ (budget c n).cryptoCalls
  budget_output : ∀ {In α : Type}
    (f : In → Dist (List α)) (a : In)
    (n : Nat) (R : List α), accounts f →
    R ∈ (f a).map Prod.fst →
    R.length ≤ (budget f n).traceLen

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  (cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey)
  (codec : Codec Msg Signature)
  (A : CTAAdversary (lioModel cs codec))
  (P0 : Keystore PubKey PrivKey)
  (ps : List String) (j : Nat)

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  (cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey)
  (codec : Codec Msg Signature)
  (A : CTAAdversary (lioModel cs codec))
  (P0 : Keystore PubKey PrivKey)
  (ps : List String) (j : Nat)

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  (cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey)
  (codec : Codec Msg Signature)
  (A : CTAAdversary (lioModel cs codec))
  (P0 : Keystore PubKey PrivKey)
  (ps : List String) (j : Nat)

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  (cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey)
  (codec : Codec Msg Signature)
  (A : CTAAdversary (lioModel cs codec))
  (P0 : Keystore PubKey PrivKey)
  (ps : List String) (j : Nat)

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  (cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey)
  (codec : Codec Msg Signature)
  (A : CTAAdversary (lioModel cs codec))
  (P0 : Keystore PubKey PrivKey)
  (ps : List String) (j : Nat)

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  (cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey)
  (codec : Codec Msg Signature)
  (A : CTAAdversary (lioModel cs codec))
  (P0 : Keystore PubKey PrivKey)
  (ps : List String) (j : Nat)

/-- Cost-profile alignment: the two runs
    have the same entry-cost sequence.
    Same clause counts at every position,
    skips included — a statement about
    the executions, with no splice,
    truncation, or hybrid index. -/
def CostAligned1744 {α : Type}
    (f : α → Nat) (R0 R1 : List α) :
    Prop :=
  R0.map f = R1.map f

/-- The subject-reduction half of the
    invariant: both current terms are
    store-typed at the same type, under one
    store signature and context.  This is
    the part preserved by `STyped_step`,
    modulo fetched-value typing. -/
def TypedInvariant1745
    {Msg PubKey PrivKey : Type}
    (Sig : Val → Ty) (Γ : List Ty)
    (τ : Ty)
    (rc0 rc1 : RealCfg Msg PubKey PrivKey) :
    Prop :=
  STyped Sig Γ rc0.cfg.term τ ∧
    STyped Sig Γ rc1.cfg.term τ

/-- The exact hypotheses consumed by one
    fixed-strategy low step.  Reading them
    in order: crypto correctness; key
    coverage for every label clause;
    deserialize label-binding; step-key
    agreement; the strategy preserves put
    histories; corrected both-high excursion
    data; aligned excursion return.  The
    same strategy `S` occurs in both runs
    throughout; no hypothesis says the two
    sampled histories are equal. -/
def FixedStrategyHyp1745
    {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (P : Keystore PubKey PrivKey)
    (ell : Label)
    (S : Dist (List (RealInt Msg)) →
      Dist (List (RealInt Msg))) : Prop :=
  CryptoCorrect cs ∧
  (∀ (l : Label), ∀ cl ∈ l.C ++ l.I,
    ∃ pk sk, catKey P cl = some (pk, sk) ∧
      KeyPair cs pk sk) ∧
  DeserializeLabelBinding cs codec P ∧
  StepKeysAgree ell ∧
  StrategyPutPreserving cs codec P ell S ∧
  BothHighExcursionHypsIATrace cs codec
    P ell S ∧
  ExcursionsReturnAligned cs codec P ell S

/-- **A cost-profile simulation.**  An
    observable, a fixed strategy reading
    only the observable, a step
    function, and a low-equivalence
    relation on states.  Two
    obligations, exactly the appendix's:
    related states have equal
    observables — no secret-dependent
    value leaks to the strategy — and
    preservation: one step from related
    states, under the move the strategy
    chooses from the shared observable,
    emits cost-aligned entries and lands
    in related states.  In the paper,
    preservation is subject reduction;
    here it is the hypothesis a carry
    would name. -/
structure Simulation1753
    (S O M α : Type) (f : α → Nat) where
  obs : S → O
  strategy : O → M
  step : S → M → S × List α
  rel : S → S → Prop
  obs_eq : ∀ {s t : S}, rel s t →
    obs s = obs t
  preserve : ∀ {s t : S}, rel s t →
    CostAligned1744 f
        (step s (strategy (obs s))).2
        (step t (strategy (obs t))).2 ∧
      rel (step s (strategy (obs s))).1
        (step t (strategy (obs t))).1

/-- **The appendix boundary invariant.**
    At a low-step boundary the pair is
    either in aligned form or in the
    post-reset form recording a pending
    high `label` redex, and in either
    case both terms are store-typed at
    one type.  Typing is explicit here
    because the headline Lean adversary
    is not yet restricted to the
    paper's well-typed choices. -/
def AppendixInvariant1762
    {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (P : Keystore PubKey PrivKey)
    (ell : Label) (Sig : Val → Ty)
    (Γ : List Ty) (τ : Ty)
    (rc0 rc1 :
      RealCfg Msg PubKey PrivKey) : Prop :=
  BoundaryAlign cs codec P ell rc0 rc1 ∧
    TypedInvariant1745 Sig Γ τ rc0 rc1

/-- **An appendix simulation.**
    Scheme, codec, keystore, store
    level, one fixed strategy, typing
    data, initial configurations, the
    explicit fixed-strategy hypotheses,
    and the initial appendix invariant.
    This packages the foundation as one
    object, in the same spirit as
    §1753's abstract simulation but at
    the actual `RealCfg` level. -/
structure AppendixSimulation1762
    (Msg Signature PubKey PrivKey :
      Type) where
  cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey
  codec : Codec Msg Signature
  P : Keystore PubKey PrivKey
  ell : Label
  S : Dist (List (RealInt Msg)) →
    Dist (List (RealInt Msg))
  Sig : Val → Ty
  Γ : List Ty
  τ : Ty
  rc0 : RealCfg Msg PubKey PrivKey
  rc1 : RealCfg Msg PubKey PrivKey
  hyp : FixedStrategyHyp1745 cs codec P
    ell S
  invariant :
    AppendixInvariant1762 cs codec P ell
      Sig Γ τ rc0 rc1

/-- **Genuine typed arising.**  The
    ciphertext is a genuine `serialize`
    outcome, at this keystore and label,
    of a value already known to have the
    signature type at this string key,
    stored at a version at least the fetch
    version, with every category of the
    label resolving to a genuine key pair.
    This is the appendix's readable put:
    a well-typed stored value, genuinely
    serialized. -/
def GenuineTypedArising1779
    {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (Sig : Val → Ty)
    (P : Keystore PubKey PrivKey)
    (ld : Label) (c : Msg) (s : String)
    (n : Nat) : Prop :=
  ∃ v n', valTy v = Sig (.str s) ∧ n ≤ n' ∧
    c ∈ (serialize cs codec P ld v (.str s)
      n').map Prod.fst ∧
    ∀ cl ∈ ld.C ++ ld.I, ∃ pk sk,
      catKey P cl = some (pk, sk) ∧
        KeyPair cs pk sk

/-- Permutation of store sequences,
    defined here because core Lean
    has no `List.Perm` in this
    import-free environment: same
    stores, possibly reordered. -/
inductive StorePerm1780 :
    List Val → List Val → Prop where
  | nil : StorePerm1780 [] []
  | cons (k : Val) {ks ls : List Val} :
      StorePerm1780 ks ls →
      StorePerm1780 (k :: ks) (k :: ls)
  | swap (k l : Val) (ks : List Val) :
      StorePerm1780 (k :: l :: ks)
        (l :: k :: ks)
  | trans {ks ls ms : List Val} :
      StorePerm1780 ks ls →
      StorePerm1780 ls ms →
      StorePerm1780 ks ms

/-- **Stored-label arising invariant.**
    Every store hit `(c, l)` in every
    sampled interaction history is
    arising at the label `l` it was
    stored under, at the configuration's
    keystore and current version for that
    key.  This is the form Lemma 8's
    valid interactions supply: a readable
    put is a genuinely serialized
    well-typed value at its own label. -/
def StoredArising1784
    {Msg PubKey PrivKey : Type}
    (A : Keystore PubKey PrivKey → Label →
      Msg → String → Nat → Prop)
    (rc : RealCfg Msg PubKey PrivKey) :
    Prop :=
  ∀ R ∈ rc.inters.map Prod.fst,
    ∀ (c : Msg) (l : Label) (s : String),
      realStoreOf R (.str s) = some (c, l) →
        A rc.keystore l c s
          (rc.versions (.str s))

/-- **Stored-label assignment
    agreement.**  Every hit at key `s`
    in every sampled history is stored
    under the label `f s` assigned to
    that key: the program writes each
    key at the label it will read that
    key at.  §1791's
    `StoredLabelEq1784 ld` is the
    constant assignment `fun _ => ld`. -/
def StoredAssign1792
    {Msg PubKey PrivKey : Type}
    (f : String → Label)
    (rc : RealCfg Msg PubKey PrivKey) :
    Prop :=
  ∀ R ∈ rc.inters.map Prod.fst,
    ∀ (c : Msg) (l : Label) (s : String),
      realStoreOf R (.str s) = some (c, l) →
        l = f s

/-- **Simulation typing invariant under
    a label assignment.**  Stored-label
    arising plus assignment agreement:
    every hit arises at its stored
    label, and the stored label of a hit
    at `s` is `f s`. -/
def SimTypingInv1792
    {Msg PubKey PrivKey : Type}
    (A : Keystore PubKey PrivKey → Label →
      Msg → String → Nat → Prop)
    (f : String → Label)
    (rc : RealCfg Msg PubKey PrivKey) :
    Prop :=
  StoredArising1784 A rc ∧
    StoredAssign1792 f rc

open Classical

/-- **Fetch agreement under a label
    assignment.**  If the configuration's
    redex is a fetch of the string key
    `s` with default value `vd` at label
    `ld`, then `ld = f s`: the program
    fetches each key at its assigned
    label, which by §1792 is the label
    its hits were stored under.  This is
    the appendix's readable-fetch case,
    per key. -/
def FetchAgree1796
    {Msg PubKey PrivKey : Type}
    (f : String → Label)
    (rc : RealCfg Msg PubKey PrivKey) :
    Prop :=
  ∀ (E : ECtx) (s : String) (vd : Val)
    (ld : Label),
    findRedex rc.cfg.term =
        some (E, .fetch (.val (.str s))
          (.val (.labeled vd ld))) →
      ld = f s

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- **Refinement of phasings**,
    generated by splitting a head
    phase, inserting or erasing a
    zero-length head phase,
    congruence under a common head
    phase, and transitivity.  With
    §3, splits anywhere are
    refinements; this is the lattice
    of ways to phase the appendix
    induction at finer granularity
    without changing its total
    length. -/
inductive Refines1808 :
    List Nat → List Nat → Prop where
  | refl (ls : List Nat) :
      Refines1808 ls ls
  | split (a b : Nat) (ls : List Nat) :
      Refines1808 ((a + b) :: ls)
        (a :: b :: ls)
  | zeroInsert (ls : List Nat) :
      Refines1808 ls (0 :: ls)
  | zeroErase (ls : List Nat) :
      Refines1808 (0 :: ls) ls
  | cons (l : Nat) {ls ls' : List Nat} :
      Refines1808 ls ls' →
      Refines1808 (l :: ls) (l :: ls')
  | trans {ls₁ ls₂ ls₃ : List Nat} :
      Refines1808 ls₁ ls₂ →
      Refines1808 ls₂ ls₃ →
      Refines1808 ls₁ ls₃

/-- **Label-indexed store typing.**
    `STyped` with the fetch and store
    rules strengthened to literal
    matched form at the assigned
    label: a fetch of key `s` takes a
    literal default at `f s`, and a
    store under key `s` stores a
    literal value at `f s`, in both
    cases signature-typed at `s`.
    Every other rule is `STyped`'s.
    This is the label-aware judgment
    §1803 pointed at: `STyped`
    constrains the fetched/stored
    value's type, never its label, and
    that is exactly the gap the two
    static disciplines fill. -/
inductive LTyped1810 (Sig : Val → Ty)
    (f : String → Label) :
    List Ty → Term → Ty → Prop
  | val {Γ : List Ty} {v : Val} :
      LTyped1810 Sig f Γ (.val v) (valTy v)
  | var {Γ : List Ty} {n : Nat} {τ : Ty}
      (h : Γ[n]? = some τ) :
      LTyped1810 Sig f Γ (.var n) τ
  | lam {Γ : List Ty} {t : Term}
      {τ1 τ2 : Ty}
      (h : LTyped1810 Sig f (τ1 :: Γ) t τ2) :
      LTyped1810 Sig f Γ (.lam t)
        (.fn τ1 τ2)
  | app {Γ : List Ty} {t1 t2 : Term}
      {τ1 τ2 : Ty}
      (h1 : LTyped1810 Sig f Γ t1
        (.fn τ1 τ2))
      (h2 : LTyped1810 Sig f Γ t2 τ1) :
      LTyped1810 Sig f Γ (.app t1 t2) τ2
  | fix {Γ : List Ty} {t : Term} {τ : Ty}
      (h : LTyped1810 Sig f Γ t (.fn τ τ)) :
      LTyped1810 Sig f Γ (.fix t) τ
  | if_ {Γ : List Ty} {t1 t2 t3 : Term}
      {τ : Ty}
      (h1 : LTyped1810 Sig f Γ t1 .bool)
      (h2 : LTyped1810 Sig f Γ t2 τ)
      (h3 : LTyped1810 Sig f Γ t3 τ) :
      LTyped1810 Sig f Γ (.if_ t1 t2 t3) τ
  | ret {Γ : List Ty} {t : Term} {τ : Ty}
      (h : LTyped1810 Sig f Γ t τ) :
      LTyped1810 Sig f Γ (.ret t) (.lio τ)
  | done {Γ : List Ty} {t : Term} {τ : Ty}
      (h : LTyped1810 Sig f Γ t τ)
      (hv : isValue t = true) :
      LTyped1810 Sig f Γ (.done t) (.lio τ)
  | bind {Γ : List Ty} {t1 t2 : Term}
      {τ1 τ2 : Ty}
      (h1 : LTyped1810 Sig f Γ t1 (.lio τ1))
      (h2 : LTyped1810 Sig f Γ t2
        (.fn τ1 (.lio τ2))) :
      LTyped1810 Sig f Γ (.bind t1 t2)
        (.lio τ2)
  | label {Γ : List Ty} {t1 t2 : Term}
      {τ : Ty}
      (h1 : LTyped1810 Sig f Γ t1 .label)
      (h2 : LTyped1810 Sig f Γ t2 τ) :
      LTyped1810 Sig f Γ (.label t1 t2)
        (.lio (.labeled τ))
  | labelOf {Γ : List Ty} {t : Term}
      {τ : Ty}
      (h : LTyped1810 Sig f Γ t
        (.labeled τ)) :
      LTyped1810 Sig f Γ (.labelOf t)
        (.lio .label)
  | unlabel {Γ : List Ty} {t : Term}
      {τ : Ty}
      (h : LTyped1810 Sig f Γ t
        (.labeled τ)) :
      LTyped1810 Sig f Γ (.unlabel t)
        (.lio τ)
  | getLabel {Γ : List Ty} :
      LTyped1810 Sig f Γ .getLabel
        (.lio .label)
  | getClearance {Γ : List Ty} :
      LTyped1810 Sig f Γ .getClearance
        (.lio .label)
  | lowerClearance {Γ : List Ty}
      {t : Term}
      (h : LTyped1810 Sig f Γ t .label) :
      LTyped1810 Sig f Γ (.lowerClearance t)
        (.lio .unit)
  | toLabeled {Γ : List Ty} {t1 t2 : Term}
      {τ : Ty}
      (h1 : LTyped1810 Sig f Γ t1 .label)
      (h2 : LTyped1810 Sig f Γ t2 (.lio τ))
      (hg : Ground τ) :
      LTyped1810 Sig f Γ (.toLabeled t1 t2)
        (.lio (.labeled τ))
  | comp {Γ : List Ty} {l1 l3 l2 : Label}
      {t : Term} {τ : Ty}
      (h : LTyped1810 Sig f Γ t (.lio τ))
      (hg : Ground τ)
      (h1 : labelLe l1 l2)
      (h2 : labelLe l2 l3) :
      LTyped1810 Sig f Γ (.comp l1 l3 l2 t)
        (.lio (.labeled τ))
  | store {Γ : List Ty} {s : String}
      {v : Val}
      (hv : valTy v = Sig (.str s)) :
      LTyped1810 Sig f Γ
        (.store (.val (.str s))
          (.val (.labeled v (f s))))
        (.lio .unit)
  | fetch {Γ : List Ty} {s : String}
      {vd : Val}
      (hvd : valTy vd = Sig (.str s)) :
      LTyped1810 Sig f Γ
        (.fetch (.val (.str s))
          (.val (.labeled vd (f s))))
        (.lio (.labeled (Sig (.str s))))
  | labLit {Γ : List Ty} {l : Label} :
      LTyped1810 Sig f Γ (.labLit l) .label
  | joinOp {Γ : List Ty} {t1 t2 : Term}
      (h1 : LTyped1810 Sig f Γ t1 .label)
      (h2 : LTyped1810 Sig f Γ t2 .label) :
      LTyped1810 Sig f Γ (.joinOp t1 t2)
        .label
  | meetOp {Γ : List Ty} {t1 t2 : Term}
      (h1 : LTyped1810 Sig f Γ t1 .label)
      (h2 : LTyped1810 Sig f Γ t2 .label) :
      LTyped1810 Sig f Γ (.meetOp t1 t2)
        .label

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- **A sequence of excursions.**
    `Excursions1822 cs codec ell rc rc'`
    holds when `rc'` is reached from
    `rc` by finitely many excursions,
    each a sampled outcome of
    `runUntilLow` at its own fuel:
    the `j` low steps of Lemma 8's
    induction, with no bound on `j`
    and no fuel discipline imposed. -/
inductive Excursions1822
    {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (ell : Label) :
    RealCfg Msg PubKey PrivKey →
      RealCfg Msg PubKey PrivKey → Prop
  | refl (rc : RealCfg Msg PubKey
      PrivKey) :
      Excursions1822 cs codec ell rc rc
  | step {rc rc' rc'' :
        RealCfg Msg PubKey PrivKey}
      (fuel : Nat)
      (hmem : rc' ∈
        (runUntilLow cs codec ell fuel
          rc).map Prod.fst)
      (hrest : Excursions1822 cs codec ell
        rc' rc'') :
      Excursions1822 cs codec ell rc rc''

/-- **Occurring store keys.**  The
    literal string keys of the store
    nodes in a term, read off the
    program text: a store node whose
    key argument is the literal
    `.val (.str s)` contributes `s`;
    every constructor recurses.  Under
    the static store discipline every
    store node has this literal form,
    so this list names every key a
    store step of the program can
    write under. -/
def storeKeys1827 : Term → List String
  | .var _ => []
  | .lam t => storeKeys1827 t
  | .app t1 t2 =>
      storeKeys1827 t1 ++ storeKeys1827 t2
  | .fix t => storeKeys1827 t
  | .if_ t1 t2 t3 =>
      storeKeys1827 t1 ++ storeKeys1827 t2 ++
        storeKeys1827 t3
  | .ret t => storeKeys1827 t
  | .done t => storeKeys1827 t
  | .bind t1 t2 =>
      storeKeys1827 t1 ++ storeKeys1827 t2
  | .label t1 t2 =>
      storeKeys1827 t1 ++ storeKeys1827 t2
  | .labelOf t => storeKeys1827 t
  | .unlabel t => storeKeys1827 t
  | .getLabel => []
  | .getClearance => []
  | .lowerClearance t => storeKeys1827 t
  | .toLabeled t1 t2 =>
      storeKeys1827 t1 ++ storeKeys1827 t2
  | .comp _ _ _ t => storeKeys1827 t
  | .store t1 t2 =>
      (match t1 with
       | .val (.str s) => [s]
       | _ => []) ++
        storeKeys1827 t1 ++ storeKeys1827 t2
  | .fetch t1 t2 =>
      storeKeys1827 t1 ++ storeKeys1827 t2
  | .labLit _ => []
  | .joinOp t1 t2 =>
      storeKeys1827 t1 ++ storeKeys1827 t2
  | .meetOp t1 t2 =>
      storeKeys1827 t1 ++ storeKeys1827 t2
  | .val _ => []

/-- **Assigned-key genuineness on a
    list of keys.**  §1810's
    `AssignedKeys1810` restricted to
    the keys in `S`: every category of
    the assigned label of a listed key
    resolves in the keystore to a
    genuine key pair.  For
    `S = storeKeys1827 t` this is the
    finitary setup condition for the
    program `t`. -/
def AssignedKeysOn1827
    {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (f : String → Label)
    (P : Keystore PubKey PrivKey)
    (S : List String) : Prop :=
  ∀ s ∈ S, ∀ cl ∈ (f s).C ++ (f s).I,
    ∃ pk sk, catKey P cl = some (pk, sk) ∧
      KeyPair cs pk sk

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- **Occurring fetch keys.**  The
    literal string keys of the fetch
    nodes in a term, read off the
    program text: a fetch node whose
    key argument is the literal
    `.val (.str s)` contributes `s`;
    every constructor recurses.  Under
    the static fetch discipline every
    fetch node has this literal form
    with a literal default at the
    assigned label, so this list names
    every key a fetch step of the
    program can read.  The fetch-side
    analogue of §1827's
    `storeKeys1827`. -/
def fetchKeys1836 : Term → List String
  | .var _ => []
  | .lam t => fetchKeys1836 t
  | .app t1 t2 =>
      fetchKeys1836 t1 ++ fetchKeys1836 t2
  | .fix t => fetchKeys1836 t
  | .if_ t1 t2 t3 =>
      fetchKeys1836 t1 ++ fetchKeys1836 t2 ++
        fetchKeys1836 t3
  | .ret t => fetchKeys1836 t
  | .done t => fetchKeys1836 t
  | .bind t1 t2 =>
      fetchKeys1836 t1 ++ fetchKeys1836 t2
  | .label t1 t2 =>
      fetchKeys1836 t1 ++ fetchKeys1836 t2
  | .labelOf t => fetchKeys1836 t
  | .unlabel t => fetchKeys1836 t
  | .getLabel => []
  | .getClearance => []
  | .lowerClearance t => fetchKeys1836 t
  | .toLabeled t1 t2 =>
      fetchKeys1836 t1 ++ fetchKeys1836 t2
  | .comp _ _ _ t => fetchKeys1836 t
  | .store t1 t2 =>
      fetchKeys1836 t1 ++ fetchKeys1836 t2
  | .fetch t1 t2 =>
      (match t1 with
       | .val (.str s) => [s]
       | _ => []) ++
        fetchKeys1836 t1 ++ fetchKeys1836 t2
  | .labLit _ => []
  | .joinOp t1 t2 =>
      fetchKeys1836 t1 ++ fetchKeys1836 t2
  | .meetOp t1 t2 =>
      fetchKeys1836 t1 ++ fetchKeys1836 t2
  | .val _ => []

/-- **Occurring keys.**  Every key the
    program text can store under or
    fetch: §1827's store list followed
    by the fetch list.  This is the
    single finite list the keystore
    setup is stated on. -/
def occurringKeys1836 (t : Term) :
    List String :=
  storeKeys1827 t ++ fetchKeys1836 t

/-- **Counted excursion sequences.**
    §1822's `Excursions1822` with the
    number of excursions recorded:
    `ExcursionsN1844 cs codec ell j rc
    rc'` holds when `rc'` is reached
    from `rc` by exactly `j` sampled
    `runUntilLow` outcomes in
    sequence, each at its own fuel.
    This is the index Lemma 8's
    induction on low steps carries;
    the strategy application inside a
    low step is not part of an
    excursion and is not counted
    here. -/
inductive ExcursionsN1844
    {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (ell : Label) :
    Nat → RealCfg Msg PubKey PrivKey →
      RealCfg Msg PubKey PrivKey → Prop
  | refl (rc : RealCfg Msg PubKey
      PrivKey) :
      ExcursionsN1844 cs codec ell 0 rc rc
  | step {j : Nat}
      {rc rc' rc'' :
        RealCfg Msg PubKey PrivKey}
      (fuel : Nat)
      (hmem : rc' ∈
        (runUntilLow cs codec ell fuel
          rc).map Prod.fst)
      (hrest : ExcursionsN1844 cs codec
        ell j rc' rc'') :
      ExcursionsN1844 cs codec ell
        (j + 1) rc rc''

/-- One excursion is a counted
    sequence of length one. -/
theorem excursionsN_one1844
    {Msg Signature PubKey PrivKey : Type}
    {cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey}
    {codec : Codec Msg Signature}
    {ell : Label} {fuel : Nat}
    {rc rc' : RealCfg Msg PubKey PrivKey}
    (hmem : rc' ∈
      (runUntilLow cs codec ell fuel
        rc).map Prod.fst) :
    ExcursionsN1844 cs codec ell 1 rc rc' :=
  .step fuel hmem (.refl rc')

/-- Counted sequences compose, counts
    adding: `j` excursions followed by
    `k` excursions are `j + k`
    excursions. -/
theorem excursionsN_trans1844
    {Msg Signature PubKey PrivKey : Type}
    {cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey}
    {codec : Codec Msg Signature}
    {ell : Label} {j k : Nat}
    {rc rc' rc'' :
      RealCfg Msg PubKey PrivKey}
    (h1 : ExcursionsN1844 cs codec ell
      j rc rc')
    (h2 : ExcursionsN1844 cs codec ell
      k rc' rc'') :
    ExcursionsN1844 cs codec ell
      (j + k) rc rc'' := by
  induction h1 with
  | refl _ => simpa using h2
  | step fuel hmem _hrest ih =>
      rw [Nat.succ_add]
      exact .step fuel hmem (ih h2)

/-- Counted sequences split at any
    intermediate count: a sequence of
    `j + k` excursions passes through
    a midpoint reached in `j`
    excursions and reaching the end in
    `k` more.  This is what lets the
    transported package be asserted at
    stage `j` of Lemma 8's induction,
    not only at the end. -/
theorem excursionsN_split1844
    {Msg Signature PubKey PrivKey : Type}
    {cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey}
    {codec : Codec Msg Signature}
    {ell : Label}
    {rc rc'' : RealCfg Msg PubKey PrivKey} :
    ∀ (j k : Nat),
      ExcursionsN1844 cs codec ell
          (j + k) rc rc'' →
        ∃ rc' : RealCfg Msg PubKey
            PrivKey,
          ExcursionsN1844 cs codec ell
              j rc rc' ∧
            ExcursionsN1844 cs codec ell
              k rc' rc'' := by
  intro j
  induction j generalizing rc with
  | zero =>
      intro k h
      exact ⟨rc, .refl rc, by simpa using h⟩
  | succ j ih =>
      intro k h
      rw [Nat.succ_add] at h
      cases h with
      | step fuel hmem hrest =>
          obtain ⟨rc', h1, h2⟩ := ih k hrest
          exact ⟨rc', .step fuel hmem h1, h2⟩

/-- Every configuration reaches itself
    in any number of excursions, by
    zero-fuel padding. -/
theorem excursionsN_refl1844
    {Msg Signature PubKey PrivKey : Type}
    {cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey}
    {codec : Codec Msg Signature}
    {ell : Label}
    (rc : RealCfg Msg PubKey PrivKey) :
    ∀ k : Nat,
      ExcursionsN1844 cs codec ell
        k rc rc := by
  intro k
  induction k with
  | zero => exact .refl rc
  | succ k ih =>
      exact .step 0 (by
        show rc ∈
          (Dist.pure rc).map Prod.fst
        rw [mem_dist_pure]) ih

/-- **The appendix keystore setup.**
    Genuineness on the occurring keys
    of the program text `t` -- every
    key the program can store under or
    fetch, read off its initial text
    (§1836) -- under the label
    assignment `f`, in the keystore
    `P`.  This is the finitary form of
    the paper's setup, which creates
    every category key before use:
    here exactly the categories of the
    occurring keys are created, and
    no other key is ever consulted. -/
def AppendixSetup1844
    {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (f : String → Label)
    (P : Keystore PubKey PrivKey)
    (t : Term) : Prop :=
  AssignedKeysOn1827 cs f P
    (occurringKeys1836 t)

/-- **The transported package.**  The
    conclusion of §1836's both-runs
    transport, named: at a final
    configuration `rc'` of a run of
    the choice `c`, the term is
    label-typed at the common
    signature, assignment and output
    type; §1792's typing invariant and
    fetch agreement hold; final store,
    fetch and occurring keys are all
    among the program text's; and
    genuineness is maintained on the
    program's lists and on the final
    term's.  This is the typing half
    of Lemma 8's invariant at one
    stage of the induction, for one
    run. -/
def RunPackage1844
    {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (Sig : Val → Ty) (f : String → Label)
    (τ' : Ty)
    (c : CTAChoice (lioModel cs codec))
    (rc' : RealCfg Msg PubKey PrivKey) :
    Prop :=
  LTyped1810 Sig f [] rc'.cfg.term
      (.lio τ') ∧
    SimTypingInv1792
      (GenuineTypedArising1779 cs codec Sig)
      f rc' ∧
    FetchAgree1796 f rc' ∧
    AssignedKeysOn1827 cs f rc'.keystore
      (storeKeys1827 c.1) ∧
    (∀ s ∈ storeKeys1827 rc'.cfg.term,
      s ∈ storeKeys1827 c.1) ∧
    AssignedKeysOn1827 cs f rc'.keystore
      (storeKeys1827 rc'.cfg.term) ∧
    (∀ s ∈ fetchKeys1836 rc'.cfg.term,
      s ∈ fetchKeys1836 c.1) ∧
    (∀ s ∈ occurringKeys1836 rc'.cfg.term,
      s ∈ occurringKeys1836 c.1) ∧
    AppendixSetup1844 cs f rc'.keystore
      c.1 ∧
    AssignedKeysOn1827 cs f rc'.keystore
      (occurringKeys1836 rc'.cfg.term)

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- A schedule of either kind: a horizon
    schedule, checking cumulatively at
    scheduled horizons, or a step
    schedule, checking pointwise at
    scheduled steps.  Rows in this
    section may mix the two. -/
inductive Schedule1848 where
  | horizon (H : Nat → Prop)
  | step (J : Nat → Prop)

/-- **The paired package.**  §1844's
    package at both runs of the
    choice, at one signature,
    assignment and output type, with
    one common keystore: the typing
    half of Lemma 8's invariant for
    the pair at one stage of the
    induction. -/
def PairedPackage1849
    {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (Sig : Val → Ty) (f : String → Label)
    (τ' : Ty)
    (c : CTAChoice (lioModel cs codec))
    (rc0 rc1 :
      RealCfg Msg PubKey PrivKey) :
    Prop :=
  RunPackage1844 cs codec Sig f τ' c
      rc0 ∧
    RunPackage1844 cs codec Sig f τ' c
      rc1 ∧
    rc0.keystore = rc1.keystore

/-- **The stage relation of the
    induction.**  Stage `0` is the
    paired package at the initial
    configurations; stage `j + 1` is
    one further excursion on each
    side of a stage-`j` pair.  This
    is the skeleton of Lemma 8's
    induction on low steps with the
    strategy application removed:
    an excursion is the program-side
    half of a low step, and the
    paired package is the typing half
    of the invariant.  Scheme
    correctness is a parameter
    because maintaining the package
    across a stage spends it. -/
inductive PairedStage1849
    {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (ell : Label) (Sig : Val → Ty)
    (f : String → Label) (τ' : Ty)
    (c : CTAChoice (lioModel cs codec))
    (hCorrect : CryptoCorrect cs)
    (rc0Init rc1Init :
      RealCfg Msg PubKey PrivKey) :
    Nat → RealCfg Msg PubKey PrivKey →
      RealCfg Msg PubKey PrivKey → Prop
  | zero
      (hPair : PairedPackage1849 cs codec
        Sig f τ' c rc0Init rc1Init) :
      PairedStage1849 cs codec ell Sig f
        τ' c hCorrect rc0Init rc1Init 0
        rc0Init rc1Init
  | succ {j : Nat}
      {rc0 rc0' rc1 rc1' :
        RealCfg Msg PubKey PrivKey}
      (hStage : PairedStage1849 cs codec
        ell Sig f τ' c hCorrect rc0Init
        rc1Init j rc0 rc1)
      {fuel0 fuel1 : Nat}
      (hmem0 : rc0' ∈
        (runUntilLow cs codec ell fuel0
          rc0).map Prod.fst)
      (hmem1 : rc1' ∈
        (runUntilLow cs codec ell fuel1
          rc1).map Prod.fst) :
      PairedStage1849 cs codec ell Sig f
        τ' c hCorrect rc0Init rc1Init
        (j + 1) rc0' rc1'

/-- **Stages are exactly counted
    endpoints over a paired start.**
    A pair is at stage `j` iff the
    initials carry the paired package
    and each side is reached from its
    initial by `j` counted
    excursions.  The stage relation
    therefore adds no content beyond
    the package and the counts; what
    it records is the induction
    structure itself. -/
theorem pairedStage_iff1849
    {Msg Signature PubKey PrivKey : Type}
    {cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey}
    {codec : Codec Msg Signature}
    {ell : Label} {Sig : Val → Ty}
    {f : String → Label} {τ' : Ty}
    {c : CTAChoice (lioModel cs codec)}
    {hCorrect : CryptoCorrect cs}
    {rc0Init rc1Init rc0 rc1 :
      RealCfg Msg PubKey PrivKey}
    {j : Nat} :
    PairedStage1849 cs codec ell Sig f τ'
        c hCorrect rc0Init rc1Init j rc0
        rc1 ↔
      PairedPackage1849 cs codec Sig f
          τ' c rc0Init rc1Init ∧
        ExcursionsN1844 cs codec ell j
            rc0Init rc0 ∧
          ExcursionsN1844 cs codec ell j
            rc1Init rc1 := by
  constructor
  · intro hStage
    induction hStage with
    | zero hPair =>
        exact ⟨hPair, .refl _, .refl _⟩
    | succ _hStage hmem0 hmem1 ih =>
        obtain ⟨hPair, hSeq0, hSeq1⟩ := ih
        exact ⟨hPair,
          excursionsN_trans1844 hSeq0
            (excursionsN_one1844 hmem0),
          excursionsN_trans1844 hSeq1
            (excursionsN_one1844 hmem1)⟩
  · intro h
    obtain ⟨hPair, hSeq0, hSeq1⟩ := h
    induction j generalizing rc0 rc1 with
    | zero =>
        cases hSeq0
        cases hSeq1
        exact .zero hPair
    | succ j ih =>
        obtain ⟨rc0Mid, hSeq0a, hSeq0b⟩ :=
          excursionsN_split1844 j 1 hSeq0
        obtain ⟨rc1Mid, hSeq1a, hSeq1b⟩ :=
          excursionsN_split1844 j 1 hSeq1
        cases hSeq0b with
        | step fuel0 hmem0 hrest0 =>
            cases hrest0
            cases hSeq1b with
            | step fuel1 hmem1 hrest1 =>
                cases hrest1
                exact .succ
                  (ih hSeq0a hSeq1a) hmem0
                  hmem1

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- **Stages append.**  A stage at `j`
    followed by `k` further excursions on
    each side is a stage at `j + k` from
    the same initials. -/
theorem pairedStage_append1854
    {Msg Signature PubKey PrivKey : Type}
    {cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey}
    {codec : Codec Msg Signature}
    {ell : Label} {Sig : Val → Ty}
    {f : String → Label} {τ' : Ty}
    {c : CTAChoice (lioModel cs codec)}
    {hCorrect : CryptoCorrect cs}
    {rc0Init rc1Init rc0 rc1 rc0' rc1' :
      RealCfg Msg PubKey PrivKey}
    {j k : Nat}
    (hStage : PairedStage1849 cs codec ell
      Sig f τ' c hCorrect rc0Init rc1Init j
      rc0 rc1)
    (hSeq0 : ExcursionsN1844 cs codec ell k
      rc0 rc0')
    (hSeq1 : ExcursionsN1844 cs codec ell k
      rc1 rc1') :
    PairedStage1849 cs codec ell Sig f τ' c
      hCorrect rc0Init rc1Init (j + k) rc0'
      rc1' := by
  obtain ⟨hPair, hSeq0Init, hSeq1Init⟩ :=
    pairedStage_iff1849.1 hStage
  exact pairedStage_iff1849.2
    ⟨hPair,
      excursionsN_trans1844 hSeq0Init hSeq0,
      excursionsN_trans1844 hSeq1Init hSeq1⟩

/-- **Stage counts pad.**  The endpoints
    of a stage at `j` are endpoints of a
    stage at `j + k` for every `k`, by
    zero-fuel identity excursions.  The
    count is a decomposition of the route,
    not a property of the endpoint pair. -/
theorem pairedStage_pad1854
    {Msg Signature PubKey PrivKey : Type}
    {cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey}
    {codec : Codec Msg Signature}
    {ell : Label} {Sig : Val → Ty}
    {f : String → Label} {τ' : Ty}
    {c : CTAChoice (lioModel cs codec)}
    {hCorrect : CryptoCorrect cs}
    {rc0Init rc1Init rc0 rc1 :
      RealCfg Msg PubKey PrivKey}
    {j : Nat}
    (hStage : PairedStage1849 cs codec ell
      Sig f τ' c hCorrect rc0Init rc1Init j
      rc0 rc1)
    (k : Nat) :
    PairedStage1849 cs codec ell Sig f τ' c
      hCorrect rc0Init rc1Init (j + k) rc0
      rc1 :=
  pairedStage_append1854 hStage
    (excursionsN_refl1844 rc0 k)
    (excursionsN_refl1844 rc1 k)

/-- Padding in monotone form: endpoints
    at stage `j` are endpoints at every
    larger stage count.  Matching the two
    runs at a common count is therefore
    free, and no alignment content should
    be read into the count itself. -/
theorem pairedStage_mono1854
    {Msg Signature PubKey PrivKey : Type}
    {cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey}
    {codec : Codec Msg Signature}
    {ell : Label} {Sig : Val → Ty}
    {f : String → Label} {τ' : Ty}
    {c : CTAChoice (lioModel cs codec)}
    {hCorrect : CryptoCorrect cs}
    {rc0Init rc1Init rc0 rc1 :
      RealCfg Msg PubKey PrivKey}
    {j k : Nat}
    (hStage : PairedStage1849 cs codec ell
      Sig f τ' c hCorrect rc0Init rc1Init j
      rc0 rc1)
    (hjk : j ≤ k) :
    PairedStage1849 cs codec ell Sig f τ' c
      hCorrect rc0Init rc1Init k rc0 rc1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  exact pairedStage_pad1854 hStage d

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- **Stage reachability.**  Some stage
    of the induction reaches the endpoint
    pair from the initials.  The count is
    existentially quantified because, by
    padding (§1854), any larger count
    presents the same pair. -/
def StageReach1857
    {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (ell : Label) (Sig : Val → Ty)
    (f : String → Label) (τ' : Ty)
    (c : CTAChoice (lioModel cs codec))
    (hCorrect : CryptoCorrect cs)
    (rc0Init rc1Init rc0 rc1 :
      RealCfg Msg PubKey PrivKey) : Prop :=
  ∃ j : Nat,
    PairedStage1849 cs codec ell Sig f τ' c
      hCorrect rc0Init rc1Init j rc0 rc1

/-- **Every reachable pair has a least
    stage.**  Padding presents the pair at
    every larger count, so the least count
    is the canonical presentation; no
    smaller count reaches the pair. -/
theorem stageReach_least1857
    {Msg Signature PubKey PrivKey : Type}
    {cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey}
    {codec : Codec Msg Signature}
    {ell : Label} {Sig : Val → Ty}
    {f : String → Label} {τ' : Ty}
    {c : CTAChoice (lioModel cs codec)}
    {hCorrect : CryptoCorrect cs}
    {rc0Init rc1Init rc0 rc1 :
      RealCfg Msg PubKey PrivKey}
    (h : StageReach1857 cs codec ell Sig f
      τ' c hCorrect rc0Init rc1Init rc0
      rc1) :
    ∃ j : Nat,
      PairedStage1849 cs codec ell Sig f τ'
          c hCorrect rc0Init rc1Init j rc0
          rc1 ∧
        ∀ k : Nat,
          PairedStage1849 cs codec ell Sig f
              τ' c hCorrect rc0Init rc1Init
              k rc0 rc1 →
            j ≤ k := by
  obtain ⟨j, hStage⟩ := h
  induction j with
  | zero =>
      exact ⟨0, hStage, fun k _ =>
        Nat.zero_le k⟩
  | succ j ih =>
      obtain hEx | hEx := Classical.em
        (∃ k : Nat, k ≤ j ∧
          PairedStage1849 cs codec ell Sig
            f τ' c hCorrect rc0Init rc1Init
            k rc0 rc1)
      · obtain ⟨k, hkj, hk⟩ := hEx
        exact ih (pairedStage_mono1854 hk hkj)
      · refine ⟨j + 1, hStage, fun k hk => ?_⟩
        obtain hlt | hge := Nat.lt_or_ge k
          (j + 1)
        · exact absurd ⟨k, by omega, hk⟩ hEx
        · exact hge

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- **The least stage** of an endpoint
    pair from the initials: the least
    presenting count (§1865) when the pair
    is stage-reachable, and `0` by
    convention when it is not.  The
    convention is bookkeeping only; it is
    not a presentation. -/
noncomputable def LeastStage1870
    {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (ell : Label) (Sig : Val → Ty)
    (f : String → Label) (τ' : Ty)
    (c : CTAChoice (lioModel cs codec))
    (hCorrect : CryptoCorrect cs)
    (rc0Init rc1Init rc0 rc1 :
      RealCfg Msg PubKey PrivKey) : Nat :=
  letI : Decidable (StageReach1857 cs codec
      ell Sig f τ' c hCorrect rc0Init rc1Init
      rc0 rc1) :=
    Classical.propDecidable _
  if h : StageReach1857 cs codec ell Sig f
      τ' c hCorrect rc0Init rc1Init rc0
      rc1 then
    Classical.choose (stageReach_least1857 h)
  else
    0

/-- Permutation of lists, defined
    here because core Lean has no
    `List.Perm` in this
    import-free environment
    (§1780): same components,
    possibly reordered. -/
inductive MixPerm1868 {α : Type} :
    List α → List α → Prop where
  | nil : MixPerm1868 [] []
  | cons (x : α) {l m : List α} :
      MixPerm1868 l m →
      MixPerm1868 (x :: l) (x :: m)
  | swap (x y : α) (l : List α) :
      MixPerm1868 (x :: y :: l)
        (y :: x :: l)
  | trans {l m n : List α} :
      MixPerm1868 l m →
      MixPerm1868 m n →
      MixPerm1868 l n

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- **A paired route**: a finite sequence
    of intermediate pairs from a packaged
    starting pair, each step one counted
    excursion on each side.  The length
    index counts the steps.  Scheme
    correctness is not a parameter of the
    route itself; it is spent when the
    package is transported along it. -/
inductive PairRoute1878
    {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (ell : Label) (Sig : Val → Ty)
    (f : String → Label) (τ' : Ty)
    (c : CTAChoice (lioModel cs codec))
    (rc0Init rc1Init :
      RealCfg Msg PubKey PrivKey) :
    Nat → RealCfg Msg PubKey PrivKey →
      RealCfg Msg PubKey PrivKey → Prop
  | nil
      (hPair : PairedPackage1849 cs codec
        Sig f τ' c rc0Init rc1Init) :
      PairRoute1878 cs codec ell Sig f τ'
        c rc0Init rc1Init 0 rc0Init
        rc1Init
  | step {n : Nat}
      {rc0Mid rc1Mid rc0 rc1 :
        RealCfg Msg PubKey PrivKey}
      (hRoute : PairRoute1878 cs codec ell
        Sig f τ' c rc0Init rc1Init n
        rc0Mid rc1Mid)
      (hSeq0 : ExcursionsN1844 cs codec
        ell 1 rc0Mid rc0)
      (hSeq1 : ExcursionsN1844 cs codec
        ell 1 rc1Mid rc1) :
      PairRoute1878 cs codec ell Sig f τ'
        c rc0Init rc1Init (n + 1) rc0 rc1

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

open Classical in

open Classical in

open Classical in

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

section RoutePadding1887

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0Init rc1Init rc0Mid rc1Mid rc0 rc1 :
    RealCfg Msg PubKey PrivKey}
  {n m k : Nat}

end RoutePadding1887

/-- Deleting a step from a finite list,
    everywhere it occurs. -/
def Delete1886 (S : List Nat) (a : Nat) :
    List Nat :=
  S.filter (fun j => decide (j ≠ a))

/-- Membership in a deletion: listed, and
    not the deleted step. -/
theorem mem_delete1886 {S : List Nat}
    {a j : Nat} :
    j ∈ Delete1886 S a ↔ j ∈ S ∧ j ≠ a := by
  constructor
  · intro hj
    have h := List.mem_filter.mp hj
    exact ⟨h.1, by simpa using h.2⟩
  · rintro ⟨hjS, hja⟩
    exact List.mem_filter.mpr
      ⟨hjS, by simpa using hja⟩

/-- Deleting a listed step strictly
    shortens the list: the fuel for every
    shrinking argument below. -/
theorem length_delete_lt1886 {S : List Nat}
    {a : Nat} (ha : a ∈ S) :
    (Delete1886 S a).length < S.length := by
  induction S with
  | nil => cases ha
  | cons b S ih =>
      by_cases hba : b = a
      · subst hba
        have hdel : Delete1886 (b :: S) b =
            Delete1886 S b := by
          simp [Delete1886]
        rw [hdel]
        have hle := List.length_filter_le
          (fun j => decide (j ≠ b)) S
        show (S.filter
            (fun j => decide (j ≠ b))).length <
          S.length + 1
        omega
      · have haS : a ∈ S := by
          cases ha with
          | head => exact absurd rfl hba
          | tail _ h => exact h
        have hdel : Delete1886 (b :: S) a =
            b :: Delete1886 S a := by
          simp [Delete1886, hba]
        rw [hdel]
        simp [List.length_cons]
        have hlt := ih haS
        omega

/-- Sublists, defined here since the
    import-free environment has no
    `List.Sublist` in the form spent:
    keep or skip each step of the larger
    list, in order. -/
inductive Sublist1886 :
    List Nat → List Nat → Prop where
  | nil (L : List Nat) :
      Sublist1886 [] L
  | cons (a : Nat) {S L : List Nat} :
      Sublist1886 S L →
      Sublist1886 (a :: S) (a :: L)
  | skip (a : Nat) {S L : List Nat} :
      Sublist1886 S L →
      Sublist1886 S (a :: L)

/-- Every list is a sublist of itself. -/
theorem sublist_refl1886 :
    ∀ S : List Nat, Sublist1886 S S
  | [] => .nil []
  | _ :: S => .cons _ (sublist_refl1886 S)

/-- A sublist's steps are listed in the
    larger list. -/
theorem sublist_subset1886
    {S L : List Nat}
    (h : Sublist1886 S L) :
    ∀ j, j ∈ S → j ∈ L := by
  induction h with
  | nil L => intro j hj; cases hj
  | cons a _ ih =>
      intro j hj
      cases hj with
      | head => exact List.Mem.head _
      | tail _ hj =>
          exact List.mem_cons_of_mem a (ih j hj)
  | skip a _ ih =>
      intro j hj
      exact List.mem_cons_of_mem a (ih j hj)

/-- Sublists compose. -/
theorem sublist_trans1886
    {S T L : List Nat}
    (h₁ : Sublist1886 S T)
    (h₂ : Sublist1886 T L) :
    Sublist1886 S L := by
  induction h₂ generalizing S with
  | nil L =>
      cases h₁ with
      | nil _ => exact .nil L
  | cons a _ ih =>
      cases h₁ with
      | nil _ => exact .nil _
      | cons _ h => exact .cons a (ih h)
      | skip _ h => exact .skip a (ih h)
  | skip a _ ih => exact .skip a (ih h₁)

/-- Filtering produces a sublist: the
    shrinking steps below never leave the
    sublist relation. -/
theorem filter_sublist1886
    (q : Nat → Bool) :
    ∀ S : List Nat,
      Sublist1886 (S.filter q) S
  | [] => .nil []
  | a :: S => by
      by_cases hq : q a = true
      · have hfil : (a :: S).filter q =
            a :: S.filter q := by
          simp [List.filter, hq]
        rw [hfil]
        exact .cons a (filter_sublist1886 q S)
      · have hfil : (a :: S).filter q =
            S.filter q := by
          simp [List.filter, hq]
        rw [hfil]
        exact .skip a (filter_sublist1886 q S)

open Classical in

open Classical in

open Classical in

open Classical in

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

section VertexSlack1894

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0Init rc1Init rc0Mid rc1Mid rc0 rc1 :
    RealCfg Msg PubKey PrivKey}
  {n k m : Nat}

/-- **Vertex slack**: the excess of the
    least stages through the midpoint
    over the least stage of the endpoints.
    For a genuine vertex subadditivity
    makes the subtraction exact
    (`vertex_slack_spec1894`); away from
    vertices the value is bookkeeping. -/
noncomputable def VertexSlack1894
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (ell : Label) (Sig : Val → Ty)
    (f : String → Label) (τ' : Ty)
    (c : CTAChoice (lioModel cs codec))
    (hCorrect : CryptoCorrect cs)
    (rc0Init rc1Init rc0 rc1 rc0Mid
      rc1Mid : RealCfg Msg PubKey
        PrivKey) : Nat :=
  (LeastStage1870 cs codec ell Sig f τ' c
        hCorrect rc0Init rc1Init rc0Mid
        rc1Mid +
      LeastStage1870 cs codec ell Sig f
        τ' c hCorrect rc0Mid rc1Mid rc0
        rc1) -
    LeastStage1870 cs codec ell Sig f τ' c
      hCorrect rc0Init rc1Init rc0 rc1

end VertexSlack1894

open Classical in

open Classical in

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

section VertexChain1903

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0Init rc1Init rc0A rc1A rc0B rc1B
    rc0 rc1 : RealCfg Msg PubKey PrivKey}
  {n k m l : Nat}

/-- **A two-vertex chain**: two
    intermediate pairs in route order.
    Legs join the initials to the first
    vertex, the first to the second,
    and the second to the endpoints;
    leg lengths are presentation, as
    for one vertex, since padding any
    leg presents the same chain. -/
def VertexChain1903
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (ell : Label) (Sig : Val → Ty)
    (f : String → Label) (τ' : Ty)
    (c : CTAChoice (lioModel cs codec))
    (rc0Init rc1Init rc0 rc1 rc0A rc1A
      rc0B rc1B : RealCfg Msg PubKey
        PrivKey) : Prop :=
  ∃ k m l : Nat, PairRoute1878 cs codec ell Sig f τ' c
    rc0Init rc1Init k rc0A rc1A ∧
    PairRoute1878 cs codec ell Sig f τ' c rc0A rc1A m
      rc0B rc1B ∧ PairRoute1878 cs codec ell Sig f τ' c
      rc0B rc1B l rc0 rc1

end VertexChain1903

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

open Classical in

/-- Duplicate-free lists, defined here
    since the import-free environment
    has no such predicate in the form
    spent. -/
inductive NoDup1908 {α : Type} :
    List α → Prop where
  | nil : NoDup1908 []
  | cons {a : α} {S : List α} :
      a ∉ S → NoDup1908 S →
      NoDup1908 (a :: S)

section ListVertexChain1912

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0Init rc1Init rc0 rc1 rc0A rc1A
    rc0B rc1B : RealCfg Msg PubKey
      PrivKey}
  {verts verts1 verts2 : List (RealCfg Msg PubKey PrivKey × RealCfg Msg PubKey PrivKey)}
  {v : RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey}

end ListVertexChain1912

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- A minimal `Q` list: it has `Q`, and
    deleting any listed step loses `Q`.
    For a hitting family this is
    `MinHitsAll1905` on the nose. -/
def MinQ1922
    (Q : List Nat → Prop)
    (S : List Nat) : Prop :=
  Q S ∧
    ∀ a, a ∈ S →
      ¬ Q (Delete1886 S a)

/-- A terminal list for the deletion
    process: no listed step can be
    deleted while keeping `Q`.  The
    definition is minimality itself;
    the content is that the process
    reaches exactly these lists. -/
def Terminal1922
    (Q : List Nat → Prop)
    (S : List Nat) : Prop :=
  MinQ1922 Q S

/-- One deletion step: delete a listed
    step, everywhere it occurs, and keep
    `Q`. -/
def DeleteStep1922
    (Q : List Nat → Prop)
    (S T : List Nat) : Prop :=
  ∃ a, a ∈ S ∧ T = Delete1886 S a ∧ Q T

/-- A deletion run: finitely many
    deletion steps, each keeping `Q`.
    The empty run deletes nothing. -/
inductive DeleteRun1922
    (Q : List Nat → Prop) :
    List Nat → List Nat → Prop where
  | refl (S : List Nat) :
      DeleteRun1922 Q S S
  | step {S T U : List Nat} :
      DeleteStep1922 Q S T →
      DeleteRun1922 Q T U →
      DeleteRun1922 Q S U

/-- A greedy outcome: a terminal list
    reached by a deletion run. -/
def Outcome1922
    (Q : List Nat → Prop)
    (S T : List Nat) : Prop :=
  DeleteRun1922 Q S T ∧ Terminal1922 Q T

/-- A deletion step lands on a sublist. -/
theorem deleteStep_sublist1922
    {Q : List Nat → Prop}
    {S T : List Nat}
    (hstep : DeleteStep1922 Q S T) :
    Sublist1886 T S := by
  obtain ⟨a, _ha, rfl, _hQ⟩ := hstep
  exact filter_sublist1886 _ S

/-- A run lands on a sublist of its
    starting list. -/
theorem run_sublist1922
    {Q : List Nat → Prop}
    {S T : List Nat}
    (hrun : DeleteRun1922 Q S T) :
    Sublist1886 T S := by
  induction hrun with
  | refl S => exact sublist_refl1886 S
  | step hstep _hrun ih =>
      exact sublist_trans1886 ih
        (deleteStep_sublist1922 hstep)

/-- A run only deletes: surviving steps
    were listed at the start. -/
theorem run_subset1922
    {Q : List Nat → Prop}
    {S T : List Nat}
    (hrun : DeleteRun1922 Q S T) :
    ∀ j, j ∈ T → j ∈ S :=
  sublist_subset1886
    (run_sublist1922 hrun)

/-- Shrinking, with fuel: a `Q` list has
    a greedy outcome.  Delete any
    deletable step and recurse on the
    strictly shorter list; when nothing
    is deletable the list is terminal.
    No structure on `Q` is spent, not
    even upward closure. -/
theorem exists_outcome_aux1922
    {Q : List Nat → Prop} :
    ∀ (n : Nat) (S : List Nat),
      S.length ≤ n → Q S →
      ∃ T : List Nat, Outcome1922 Q S T := by
  intro n
  induction n with
  | zero =>
      intro S hlen hQS
      have hS : S = [] := by
        cases S with
        | nil => rfl
        | cons a S => simp at hlen
      subst hS
      exact ⟨[], DeleteRun1922.refl [],
        hQS, fun a ha => by cases ha⟩
  | succ n ih =>
      intro S hlen hQS
      by_cases hex : ∃ a, a ∈ S ∧
          Q (Delete1886 S a)
      · obtain ⟨a, ha, hdel⟩ := hex
        obtain ⟨T, hrun, hterm⟩ :=
          ih (Delete1886 S a)
            (by have hlt :=
                  length_delete_lt1886 ha
                omega) hdel
        exact ⟨T,
          DeleteRun1922.step
            ⟨a, ha, rfl, hdel⟩ hrun,
          hterm⟩
      · refine ⟨S, DeleteRun1922.refl S,
          hQS, fun a ha hdel => ?_⟩
        exact hex ⟨a, ha, hdel⟩

/-- Every `Q` list has a greedy outcome:
    some deletion order terminates, and
    in fact every maximal one does. -/
theorem exists_outcome1922
    {Q : List Nat → Prop}
    {S : List Nat} (hQS : Q S) :
    ∃ T : List Nat, Outcome1922 Q S T :=
  exists_outcome_aux1922
    S.length S (Nat.le_refl _) hQS

section ListChainRefine1923

/-- **Sublist** (core Lean here has no
    `List.Sublist`): `l₁ <+ l₂` when
    `l₁` is obtained from `l₂` by
    deleting entries, order kept. -/
inductive Sublist1923 {α : Type} :
    List α → List α → Prop
  | nil : Sublist1923 [] []
  | cons (a : α) :
      Sublist1923 l₁ l₂ →
        Sublist1923 l₁ (a :: l₂)
  | cons₂ (a : α) :
      Sublist1923 l₁ l₂ →
        Sublist1923 (a :: l₁) (a :: l₂)

infixl:50 " <+ " => Sublist1923

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0Init rc1Init rc0 rc1 rc0A rc1A :
    RealCfg Msg PubKey PrivKey}
  {verts verts' verts1 verts2 :
    List (RealCfg Msg PubKey PrivKey ×
      RealCfg Msg PubKey PrivKey)}
  {n k : Nat}

end ListChainRefine1923

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- Union of two properties: either
    demand.  The choice-creating
    combination. -/
def Union1941
    (Q R : List Nat → Prop) :
    List Nat → Prop :=
  fun S => Q S ∨ R S

/-- The principal filter of a core
    list: the lists listing every core
    step.  §1934's representing form,
    named as a property. -/
def CoreFilter1941
    (C : List Nat) : List Nat → Prop :=
  fun S => ∀ j, j ∈ C → j ∈ S

/-- Membership inclusion of lists:
    every step of the first is listed
    in the second.  Duplicates and
    order are presentation. -/
def MemSub1941
    (C D : List Nat) : Prop :=
  ∀ j, j ∈ C → j ∈ D

/-- Membership inclusion is reflexive
    and transitive: a preorder on
    presentations of finite step
    sets. -/
theorem memSub_refl1941
    (C : List Nat) : MemSub1941 C C :=
  fun _j hj => hj

theorem memSub_trans1941
    {C D E : List Nat}
    (hCD : MemSub1941 C D)
    (hDE : MemSub1941 D E) :
    MemSub1941 C E :=
  fun j hj => hDE j (hCD j hj)

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- The Klein four-group of symmetries of the
supply-pattern plane: identity, coordinate
swap, duality, and their composition. -/
inductive Sym1940 where
  | id : Sym1940
  | swap : Sym1940
  | dual : Sym1940
  | comp : Sym1940
deriving DecidableEq

section ListChainInsert1927

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0Init rc1Init rc0 rc1 rc0A rc1A :
    RealCfg Msg PubKey PrivKey}
  {verts verts' verts1 verts2 :
    List (RealCfg Msg PubKey PrivKey ×
      RealCfg Msg PubKey PrivKey)}
  {v : RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey}
  {n k : Nat} {ks : List Nat}

end ListChainInsert1927

/-- A finite union of core filters: some
    listed core is contained in the list.
    The empty list of cores is the empty
    property; a singleton is §1941's core
    filter. -/
def UnionList1943
    (Cs : List (List Nat))
    (S : List Nat) : Prop :=
  ∃ C : List Nat, C ∈ Cs ∧
    CoreFilter1941 C S

/-- A minimal core: listed, and no listed
    core strictly undercuts it — any listed
    core it contains, it is contained in.
    These are the cores the deletion
    process can terminate at. -/
def MinimalCore1943
    (Cs : List (List Nat))
    (C : List Nat) : Prop :=
  C ∈ Cs ∧ ∀ D : List Nat, D ∈ Cs →
    MemSub1941 D C → MemSub1941 C D

/-- Appending core lists unions the
    unions. -/
theorem unionList_append1943
    (Cs Ds : List (List Nat))
    (S : List Nat) :
    UnionList1943 (Cs ++ Ds) S ↔
      Union1941 (UnionList1943 Cs)
        (UnionList1943 Ds) S := by
  constructor
  · rintro ⟨C, hC, hCS⟩
    cases List.mem_append.mp hC with
    | inl hCCs =>
        exact Or.inl ⟨C, hCCs, hCS⟩
    | inr hCDs =>
        exact Or.inr ⟨C, hCDs, hCS⟩
  · intro h
    cases h with
    | inl hCs =>
        obtain ⟨C, hC, hCS⟩ := hCs
        exact ⟨C,
          List.mem_append_left Ds hC, hCS⟩
    | inr hDs =>
        obtain ⟨C, hC, hCS⟩ := hDs
        exact ⟨C,
          List.mem_append_right Cs hC, hCS⟩

/-- The minimal lists of a finite union
    are exactly, up to membership, its
    minimal cores.  Forward: a minimal
    list contains a listed core and
    nothing more, since any extra step
    deletes while keeping that core; and
    that core is minimal, since a smaller
    listed core would survive deleting any
    step it lacks.  Backward: a list
    listing exactly a minimal core's steps
    satisfies the union, and deleting any
    step loses every listed core — a core
    surviving the deletion undercuts the
    minimal core, hence contains it,
    hence contains the deleted step. -/
theorem minQ_unionList_iff1943
    {Cs : List (List Nat)}
    {S : List Nat} :
    MinQ1922 (UnionList1943 Cs) S ↔
      ∃ C : List Nat,
        MinimalCore1943 Cs C ∧
          ∀ j : Nat, j ∈ S ↔ j ∈ C := by
  constructor
  · intro hmin
    obtain ⟨C, hC, hCS⟩ := hmin.1
    have hSC : ∀ j : Nat, j ∈ S → j ∈ C := by
      intro j hjS
      by_cases hjC : j ∈ C
      · exact hjC
      · exfalso
        apply hmin.2 j hjS
        exact ⟨C, hC, fun x hxC =>
          mem_delete1886.mpr
            ⟨hCS x hxC,
              fun hxj => hjC (hxj ▸ hxC)⟩⟩
    refine ⟨C, ⟨hC, fun D hD hDC => ?_⟩,
      fun j => ⟨hSC j, hCS j⟩⟩
    intro j hjC
    by_cases hjD : j ∈ D
    · exact hjD
    · exfalso
      apply hmin.2 j (hCS j hjC)
      exact ⟨D, hD, fun x hxD =>
        mem_delete1886.mpr
          ⟨hCS x (hDC x hxD),
            fun hxj => hjD (hxj ▸ hxD)⟩⟩
  · rintro ⟨C, hCmin, hmem⟩
    constructor
    · exact ⟨C, hCmin.1,
        fun j hjC => (hmem j).mpr hjC⟩
    · intro a haS hdel
      obtain ⟨D, hD, hDdel⟩ := hdel
      have hDC : MemSub1941 D C :=
        fun j hjD =>
          (hmem j).mp
            (mem_delete1886.mp
              (hDdel j hjD)).1
      have haC : a ∈ C := (hmem a).mp haS
      have haD : a ∈ D :=
        hCmin.2 D hD hDC a haC
      exact (mem_delete1886.mp
        (hDdel a haD)).2 rfl

/-- Every outcome of a finite union lists
    exactly the steps of a minimal core:
    the process terminates by choosing one
    minimal core, and lists nothing else. -/
theorem outcome_unionList1943
    {Cs : List (List Nat)}
    {S T : List Nat}
    (hout : Outcome1922
      (UnionList1943 Cs) S T) :
    ∃ C : List Nat,
      MinimalCore1943 Cs C ∧
        ∀ j : Nat, j ∈ T ↔ j ∈ C :=
  minQ_unionList_iff1943.mp hout.2

/-- Every satisfying start has an outcome
    listing a minimal core's steps: some
    minimal core is contained in the start
    and is reached, up to membership, by
    greedy deletion. -/
theorem exists_outcome_unionList1943
    {Cs : List (List Nat)}
    {S : List Nat}
    (hS : UnionList1943 Cs S) :
    ∃ (T C : List Nat),
      Outcome1922 (UnionList1943 Cs) S T ∧
        MinimalCore1943 Cs C ∧
          ∀ j : Nat, j ∈ T ↔ j ∈ C := by
  obtain ⟨T, hout⟩ := exists_outcome1922 hS
  obtain ⟨C, hCmin, hmem⟩ :=
    outcome_unionList1943 hout
  exact ⟨T, C, hout, hCmin, hmem⟩

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- An index is positively weighted
    by an outer weighting when some
    listed entry at that index has
    nonzero numerator.  These are
    exactly the indices one
    substituted mixture can see:
    §1860's component pricing makes
    zero-weight components
    invisible, at either level of
    the nesting. -/
def PosWeighted1952 {α : Type}
    (L : List (Frac × α)) (a : α) :
    Prop :=
  ∃ p ∈ L, p.2 = a ∧ p.1.num ≠ 0

/-- An index is positively weighted
    by a family of outer weightings
    when some member weighting
    positively weights it (§1952).
    The union of the members'
    positive supports is exactly
    what the family can see. -/
def PosWeightedFam1955 {α : Type}
    (F : List (List (Frac × α)))
    (a : α) : Prop :=
  ∃ L ∈ F, PosWeighted1952 L a

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- Membership equality of cores: each
    lists exactly the other's steps.
    Duplicates and order are presentation. -/
def MemEq1948
    (C D : List Nat) : Prop :=
  MemSub1941 C D ∧ MemSub1941 D C

/-- An antichain of cores: no listed core
    strictly undercuts another.  These are
    exactly the pruned core lists. -/
def Antichain1948
    (Cs : List (List Nat)) : Prop :=
  ∀ C : List Nat, C ∈ Cs →
    ∀ D : List Nat, D ∈ Cs →
      MemSub1941 C D → MemSub1941 D C

theorem memEq_refl1948
    (C : List Nat) :
    MemEq1948 C C :=
  ⟨memSub_refl1941 C, memSub_refl1941 C⟩

theorem memEq_symm1948
    {C D : List Nat}
    (h : MemEq1948 C D) :
    MemEq1948 D C :=
  ⟨h.2, h.1⟩

/-- A list all of whose cores are minimal
    is an antichain. -/
theorem antichain_of_all_minimal1948
    {Cs : List (List Nat)}
    (hmin : ∀ C : List Nat, C ∈ Cs →
      MinimalCore1943 Cs C) :
    Antichain1948 Cs :=
  fun C hC D hD hCD =>
    (hmin D hD).2 C hC hCD

/-- Computable membership inclusion of
    cores, so that pruning is a filter. -/
def SubB1948
    (C D : List Nat) : Bool :=
  C.all fun j => D.contains j

/-- The computable inclusion decides
    §1941's membership inclusion. -/
theorem subB_iff1948
    {C D : List Nat} :
    SubB1948 C D = true ↔
      MemSub1941 C D := by
  constructor
  · intro h j hj
    have hj' := List.all_eq_true.mp h j hj
    exact List.elem_iff.mp hj'
  · intro h
    apply List.all_eq_true.mpr
    intro j hj
    exact List.elem_iff.mpr (h j hj)

/-- Computable minimality of a core in a
    list: every listed core it contains
    contains it back. -/
def MinimalB1948
    (Cs : List (List Nat))
    (C : List Nat) : Bool :=
  Cs.all fun D =>
    !(SubB1948 D C) || SubB1948 C D

theorem minimalB_iff1948
    {Cs : List (List Nat)}
    {C : List Nat} :
    MinimalB1948 Cs C = true ↔
      ∀ D : List Nat, D ∈ Cs →
        MemSub1941 D C → MemSub1941 C D := by
  constructor
  · intro h D hD hDC
    have hD' := List.all_eq_true.mp h D hD
    have hDCb : SubB1948 D C = true :=
      subB_iff1948.mpr hDC
    rw [hDCb] at hD'
    exact subB_iff1948.mp hD'
  · intro h
    apply List.all_eq_true.mpr
    intro D hD
    by_cases hDC : MemSub1941 D C
    · have hDCb : SubB1948 D C = true :=
        subB_iff1948.mpr hDC
      have hCDb : SubB1948 C D = true :=
        subB_iff1948.mpr (h D hD hDC)
      rw [hDCb, hCDb]
      rfl
    · have hDCb : SubB1948 D C = false := by
        cases hb : SubB1948 D C with
        | true =>
          exact absurd
            (subB_iff1948.mp hb) hDC
        | false => rfl
      rw [hDCb]
      rfl

/-- Pruning: keep exactly the minimal
    cores.  The deletion process of §1943
    can terminate only at these, and this
    section shows they already represent
    the whole property. -/
def Prune1948
    (Cs : List (List Nat)) :
    List (List Nat) :=
  Cs.filter (MinimalB1948 Cs)

/-- The pruned list lists exactly the
    minimal cores. -/
theorem mem_prune_iff1948
    {Cs : List (List Nat)}
    {C : List Nat} :
    C ∈ Prune1948 Cs ↔
      MinimalCore1943 Cs C := by
  constructor
  · intro h
    have h' := List.mem_filter.mp h
    exact ⟨h'.1,
      minimalB_iff1948.mp h'.2⟩
  · intro h
    apply List.mem_filter.mpr
    exact ⟨h.1,
      minimalB_iff1948.mpr h.2⟩

theorem prune_subset1948
    {Cs : List (List Nat)}
    {C : List Nat}
    (hC : C ∈ Prune1948 Cs) :
    C ∈ Cs :=
  (mem_prune_iff1948.mp hC).1

/-- The pruned list is an antichain: a
    listed core undercutting a minimal core
    contains it back, and the undercut core
    is itself minimal. -/
theorem antichain_prune1948
    (Cs : List (List Nat)) :
    Antichain1948 (Prune1948 Cs) := by
  apply antichain_of_all_minimal1948
  intro C hC
  have hCmin : MinimalCore1943 Cs C :=
    mem_prune_iff1948.mp hC
  refine ⟨hC, fun D hD hDC => ?_⟩
  exact hCmin.2 D (prune_subset1948 hD) hDC

/-- Every listed core contains a minimal
    listed core: run §1943's deletion
    process on the core itself; its outcome
    lists a minimal core's steps and nothing
    outside the core. -/
theorem exists_minimalCore_sub1948
    {Cs : List (List Nat)}
    {C : List Nat} (hC : C ∈ Cs) :
    ∃ D : List Nat,
      MinimalCore1943 Cs D ∧
        MemSub1941 D C := by
  have hself : UnionList1943 Cs C :=
    ⟨C, hC, fun _j hj => hj⟩
  obtain ⟨T, D, hout, hDmin, hmem⟩ :=
    exists_outcome_unionList1943 hself
  refine ⟨D, hDmin, fun j hjD => ?_⟩
  exact run_subset1922 hout.1 j
    ((hmem j).mpr hjD)

/-- Pruning does not change the property:
    a satisfying list contains a listed
    core, which contains a minimal listed
    core, which it therefore contains. -/
theorem unionList_prune1948
    (Cs : List (List Nat))
    (S : List Nat) :
    UnionList1943 (Prune1948 Cs) S ↔
      UnionList1943 Cs S := by
  constructor
  · rintro ⟨C, hC, hCS⟩
    exact ⟨C, prune_subset1948 hC, hCS⟩
  · rintro ⟨C, hC, hCS⟩
    obtain ⟨D, hDmin, hDC⟩ :=
      exists_minimalCore_sub1948 hC
    exact ⟨D, mem_prune_iff1948.mpr hDmin,
      memSub_trans1941 hDC hCS⟩

/-- One direction of uniqueness: every core
    of an antichain representation contains
    a membership-equal core of any other
    representation of the same property.
    The core satisfies the other union, so
    some listed core there is contained in
    it; that core satisfies the first union,
    so some listed core here is contained
    in it; the antichain collapses the
    chain. -/
theorem antichain_matching1948
    {Cs Ds : List (List Nat)}
    (hanti : Antichain1948 Cs)
    (hrep : ∀ S : List Nat,
      UnionList1943 Cs S ↔
        UnionList1943 Ds S) :
    ∀ C : List Nat, C ∈ Cs →
      ∃ D : List Nat, D ∈ Ds ∧
        MemEq1948 C D := by
  intro C hC
  have hself : UnionList1943 Cs C :=
    ⟨C, hC, fun _j hj => hj⟩
  obtain ⟨D, hD, hDC⟩ := (hrep C).mp hself
  have hDself : UnionList1943 Ds D :=
    ⟨D, hD, fun _j hj => hj⟩
  obtain ⟨C', hC', hC'D⟩ :=
    (hrep D).mpr hDself
  have hC'C : MemSub1941 C' C :=
    memSub_trans1941 hC'D hDC
  have hCC' : MemSub1941 C C' :=
    hanti C' hC' C hC hC'C
  exact ⟨D, hD,
    ⟨memSub_trans1941 hCC' hC'D, hDC⟩⟩

/-- Two antichain representations of one
    property match core for core up to
    membership equality, in both
    directions. -/
theorem antichain_unique1948
    {Cs Ds : List (List Nat)}
    (hCs : Antichain1948 Cs)
    (hDs : Antichain1948 Ds)
    (hrep : ∀ S : List Nat,
      UnionList1943 Cs S ↔
        UnionList1943 Ds S) :
    (∀ C : List Nat, C ∈ Cs →
      ∃ D : List Nat, D ∈ Ds ∧
        MemEq1948 C D) ∧
      (∀ D : List Nat, D ∈ Ds →
        ∃ C : List Nat, C ∈ Cs ∧
          MemEq1948 D C) :=
  ⟨antichain_matching1948 hCs hrep,
    antichain_matching1948 hDs
      (fun S => (hrep S).symm)⟩

/-- The antichain representation of a
    finitary property is unique up to
    membership-equal matching of cores. -/
theorem finitary_normalForm_unique1948
    {Q : List Nat → Prop}
    {Cs Ds : List (List Nat)}
    (hCs : Antichain1948 Cs)
    (hDs : Antichain1948 Ds)
    (hrepC : ∀ S : List Nat,
      Q S ↔ UnionList1943 Cs S)
    (hrepD : ∀ S : List Nat,
      Q S ↔ UnionList1943 Ds S) :
    (∀ C : List Nat, C ∈ Cs →
      ∃ D : List Nat, D ∈ Ds ∧
        MemEq1948 C D) ∧
      (∀ D : List Nat, D ∈ Ds →
        ∃ C : List Nat, C ∈ Cs ∧
          MemEq1948 D C) :=
  antichain_unique1948 hCs hDs
    (fun S => (hrepC S).symm.trans (hrepD S))

section TightAtStagesRefine1946

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0Init rc1Init rc0 rc1 rc0A rc1A :
    RealCfg Msg PubKey PrivKey}
  {verts verts' verts1 verts2 :
    List (RealCfg Msg PubKey PrivKey ×
      RealCfg Msg PubKey PrivKey)}
  {v : RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey}
  {n k : Nat} {ks : List Nat}

/-- **Deleting stages repeatedly.**
    The closure of single-stage
    deletion: a stage list and vertex
    list obtained by deleting
    prescribed stages one at a time,
    each with its vertex. -/
inductive DeleteStages1946 :
    List Nat →
    List (RealCfg Msg PubKey PrivKey ×
      RealCfg Msg PubKey PrivKey) →
    List Nat →
    List (RealCfg Msg PubKey PrivKey ×
      RealCfg Msg PubKey PrivKey) → Prop
  | refl (ks : List Nat)
      (verts : List (RealCfg Msg PubKey
        PrivKey × RealCfg Msg PubKey
        PrivKey)) :
      DeleteStages1946 ks verts ks verts
  | step {ks1 ks2 : List Nat}
      {verts1 verts2 : List (RealCfg Msg
        PubKey PrivKey × RealCfg Msg
        PubKey PrivKey)}
      {k : Nat}
      {v : RealCfg Msg PubKey PrivKey ×
        RealCfg Msg PubKey PrivKey}
      {ks' : List Nat}
      {verts' : List (RealCfg Msg PubKey
        PrivKey × RealCfg Msg PubKey
        PrivKey)}
      (hLen1 : verts1.length = ks1.length)
      (hLen2 : verts2.length = ks2.length)
      (hDel : DeleteStages1946 (ks1 ++ ks2)
        (verts1 ++ verts2) ks' verts') :
      DeleteStages1946 (ks1 ++ k :: ks2)
        (verts1 ++ v :: verts2) ks' verts'

end TightAtStagesRefine1946

/-- Computable membership equality of
    cores: inclusion both ways, decided by
    §1948's computable inclusion. -/
def EqB1961
    (C D : List Nat) : Bool :=
  SubB1948 C D && SubB1948 D C

/-- The computable test decides §1948's
    membership equality. -/
theorem eqB_iff1961
    {C D : List Nat} :
    EqB1961 C D = true ↔
      MemEq1948 C D := by
  unfold EqB1961 MemEq1948
  rw [Bool.and_eq_true, subB_iff1948,
    subB_iff1948]

/-- The seen-list test: some already kept
    core is membership-equal to `C`. -/
theorem any_seen_iff1961
    {seen : List (List Nat)}
    {C : List Nat} :
    seen.any (fun Y => EqB1961 Y C) =
        true ↔
      ∃ Y : List Nat, Y ∈ seen ∧
        MemEq1948 Y C := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨Y, hY, hYC⟩
    exact ⟨Y, hY, eqB_iff1961.mp hYC⟩
  · rintro ⟨Y, hY, hYC⟩
    exact ⟨Y, hY, eqB_iff1961.mpr hYC⟩

/-- Deduplication with an accumulator of
    kept cores: a core is kept exactly when
    no already kept core is
    membership-equal to it.  First
    occurrences survive; later
    membership-equal cores are dropped. -/
def DedupAux1961
    (seen : List (List Nat)) :
    List (List Nat) → List (List Nat)
  | [] => []
  | C :: Cs =>
    if seen.any (fun Y => EqB1961 Y C)
    then DedupAux1961 seen Cs
    else C :: DedupAux1961 (C :: seen) Cs

/-- Deduplication from scratch: keep the
    first occurrence of each membership
    class. -/
def Dedup1961
    (Cs : List (List Nat)) :
    List (List Nat) :=
  DedupAux1961 [] Cs

/-- Separatedness of a core list, stated
    positionally: no listed core is
    membership-equal to a later listed
    core.  Exact duplicates are therefore
    not separated, unlike under the
    value-level reading. -/
inductive Separated1961 :
    List (List Nat) → Prop where
  | nil : Separated1961 []
  | cons {C : List Nat}
      {Cs : List (List Nat)} :
      (∀ D : List Nat, D ∈ Cs →
        ¬ MemEq1948 C D) →
      Separated1961 Cs →
      Separated1961 (C :: Cs)

/-- Deduplication only drops cores: every
    kept core was listed. -/
theorem mem_dedupAux_subset1961
    (seen : List (List Nat))
    (Cs : List (List Nat))
    {X : List Nat}
    (hX : X ∈ DedupAux1961 seen Cs) :
    X ∈ Cs := by
  induction Cs generalizing seen with
  | nil =>
    simp [DedupAux1961] at hX
  | cons C Cs ih =>
    by_cases hcond :
        seen.any (fun Y => EqB1961 Y C) =
          true
    · have haux :
          DedupAux1961 seen (C :: Cs) =
            DedupAux1961 seen Cs := by
        simp [DedupAux1961, hcond]
      rw [haux] at hX
      exact List.mem_cons_of_mem C
        (ih seen hX)
    · have haux :
          DedupAux1961 seen (C :: Cs) =
            C :: DedupAux1961 (C :: seen)
              Cs := by
        simp [DedupAux1961, hcond]
      rw [haux] at hX
      cases List.mem_cons.mp hX with
      | inl hXC =>
        rw [hXC]
        exact List.mem_cons_self C Cs
      | inr hX' =>
        exact List.mem_cons_of_mem C
          (ih (C :: seen) hX')

theorem mem_dedup_subset1961
    {Cs : List (List Nat)}
    {X : List Nat}
    (hX : X ∈ Dedup1961 Cs) :
    X ∈ Cs :=
  mem_dedupAux_subset1961 [] Cs hX

/-- Every listed core has a representative:
    either a kept core membership-equal to
    it, or an already seen core
    membership-equal to it.  The second
    alternative is exactly why a core may
    be dropped. -/
theorem exists_rep_dedupAux1961
    (seen : List (List Nat))
    (Cs : List (List Nat))
    {D : List Nat} (hD : D ∈ Cs) :
    (∃ X : List Nat,
      X ∈ DedupAux1961 seen Cs ∧
        MemEq1948 X D) ∨
      ∃ Y : List Nat, Y ∈ seen ∧
        MemEq1948 Y D := by
  induction Cs generalizing seen with
  | nil => cases hD
  | cons C Cs ih =>
    by_cases hcond :
        seen.any (fun Y => EqB1961 Y C) =
          true
    · have haux :
          DedupAux1961 seen (C :: Cs) =
            DedupAux1961 seen Cs := by
        simp [DedupAux1961, hcond]
      cases List.mem_cons.mp hD with
      | inl hDC =>
        rw [hDC]
        right
        exact any_seen_iff1961.mp hcond
      | inr hD' =>
        cases ih seen hD' with
        | inl hrep =>
          obtain ⟨X, hX, hXD⟩ := hrep
          left
          exact ⟨X, haux ▸ hX, hXD⟩
        | inr hrep => right; exact hrep
    · have haux :
          DedupAux1961 seen (C :: Cs) =
            C :: DedupAux1961 (C :: seen)
              Cs := by
        simp [DedupAux1961, hcond]
      cases List.mem_cons.mp hD with
      | inl hDC =>
        rw [hDC]
        left
        exact ⟨C, haux ▸
          List.mem_cons_self C _,
          memEq_refl1948 C⟩
      | inr hD' =>
        cases ih (C :: seen) hD' with
        | inl hrep =>
          obtain ⟨X, hX, hXD⟩ := hrep
          left
          exact ⟨X, haux ▸
            List.mem_cons_of_mem C hX, hXD⟩
        | inr hrep =>
          obtain ⟨Y, hY, hYD⟩ := hrep
          cases List.mem_cons.mp hY with
          | inl hYC =>
            rw [hYC] at hYD
            left
            exact ⟨C, haux ▸
              List.mem_cons_self C _, hYD⟩
          | inr hY' =>
            right
            exact ⟨Y, hY', hYD⟩

/-- From scratch there is nothing seen, so
    every listed core has a kept
    membership-equal representative. -/
theorem exists_rep_dedup1961
    {Cs : List (List Nat)}
    {D : List Nat} (hD : D ∈ Cs) :
    ∃ X : List Nat, X ∈ Dedup1961 Cs ∧
      MemEq1948 X D := by
  cases exists_rep_dedupAux1961 [] Cs hD with
  | inl hrep => exact hrep
  | inr hrep =>
    obtain ⟨Y, hY, _hYD⟩ := hrep
    cases hY

/-- No kept core is membership-equal to an
    already seen core: that is the test a
    core passes to be kept, and the
    accumulator only grows. -/
theorem not_memEq_seen_dedupAux1961
    (seen : List (List Nat))
    (Cs : List (List Nat))
    {X : List Nat}
    (hX : X ∈ DedupAux1961 seen Cs)
    {Y : List Nat} (hY : Y ∈ seen) :
    ¬ MemEq1948 X Y := by
  induction Cs generalizing seen with
  | nil =>
    simp [DedupAux1961] at hX
  | cons C Cs ih =>
    by_cases hcond :
        seen.any (fun Z => EqB1961 Z C) =
          true
    · have haux :
          DedupAux1961 seen (C :: Cs) =
            DedupAux1961 seen Cs := by
        simp [DedupAux1961, hcond]
      rw [haux] at hX
      exact ih seen hX hY
    · have haux :
          DedupAux1961 seen (C :: Cs) =
            C :: DedupAux1961 (C :: seen)
              Cs := by
        simp [DedupAux1961, hcond]
      rw [haux] at hX
      cases List.mem_cons.mp hX with
      | inl hXC =>
        rw [hXC]
        intro hXY
        apply hcond
        apply any_seen_iff1961.mpr
        exact ⟨Y, hY, memEq_symm1948 hXY⟩
      | inr hX' =>
        exact ih (C :: seen) hX'
          (List.mem_cons_of_mem C hY)

/-- The deduplicated list is separated:
    a kept core is not membership-equal to
    any later kept core, since later cores
    passed the test against it. -/
theorem separated_dedupAux1961
    (seen : List (List Nat))
    (Cs : List (List Nat)) :
    Separated1961
      (DedupAux1961 seen Cs) := by
  induction Cs generalizing seen with
  | nil =>
    simp [DedupAux1961]
    exact Separated1961.nil
  | cons C Cs ih =>
    by_cases hcond :
        seen.any (fun Y => EqB1961 Y C) =
          true
    · have haux :
          DedupAux1961 seen (C :: Cs) =
            DedupAux1961 seen Cs := by
        simp [DedupAux1961, hcond]
      rw [haux]
      exact ih seen
    · have haux :
          DedupAux1961 seen (C :: Cs) =
            C :: DedupAux1961 (C :: seen)
              Cs := by
        simp [DedupAux1961, hcond]
      rw [haux]
      apply Separated1961.cons _ (ih (C :: seen))
      intro D hD hCD
      exact not_memEq_seen_dedupAux1961
        (C :: seen) Cs hD
        (List.mem_cons_self C seen)
        (memEq_symm1948 hCD)

theorem separated_dedup1961
    (Cs : List (List Nat)) :
    Separated1961 (Dedup1961 Cs) :=
  separated_dedupAux1961 [] Cs

/-- Deduplication does not change the
    represented property: kept cores were
    listed, and every listed core has a
    kept membership-equal representative,
    which a satisfying list therefore
    contains. -/
theorem unionList_dedup1961
    (Cs : List (List Nat))
    (S : List Nat) :
    UnionList1943 (Dedup1961 Cs) S ↔
      UnionList1943 Cs S := by
  constructor
  · rintro ⟨C, hC, hCS⟩
    exact ⟨C, mem_dedup_subset1961 hC, hCS⟩
  · rintro ⟨C, hC, hCS⟩
    obtain ⟨X, hX, hXC⟩ :=
      exists_rep_dedup1961 hC
    exact ⟨X, hX,
      memSub_trans1941 hXC.1 hCS⟩

/-- Antichains are hereditary under taking
    sublists, so deduplicating a pruned
    list keeps it an antichain. -/
theorem antichain_subset1961
    {Cs Ds : List (List Nat)}
    (hanti : Antichain1948 Cs)
    (hsub : ∀ C : List Nat, C ∈ Ds →
      C ∈ Cs) :
    Antichain1948 Ds :=
  fun C hC D hD hCD =>
    hanti C (hsub C hC) D (hsub D hD) hCD

/-- The strong normal form: prune to
    minimal cores (§1948), then deduplicate
    membership-equal cores.  The result is
    a finite set of demands, each written
    once. -/
def NormalForm1961
    (Cs : List (List Nat)) :
    List (List Nat) :=
  Dedup1961 (Prune1948 Cs)

/-- The strong normal form represents the
    same property: neither pass changes
    it. -/
theorem unionList_normalForm1961
    (Cs : List (List Nat))
    (S : List Nat) :
    UnionList1943 (NormalForm1961 Cs) S ↔
      UnionList1943 Cs S :=
  (unionList_dedup1961 (Prune1948 Cs) S).trans
    (unionList_prune1948 Cs S)

theorem antichain_normalForm1961
    (Cs : List (List Nat)) :
    Antichain1948 (NormalForm1961 Cs) :=
  antichain_subset1961
    (antichain_prune1948 Cs)
    (fun _C hC => mem_dedup_subset1961 hC)

theorem separated_normalForm1961
    (Cs : List (List Nat)) :
    Separated1961 (NormalForm1961 Cs) :=
  separated_dedup1961 (Prune1948 Cs)

/-- Strong normal-form representations of
    one finitary property match core for
    core up to membership equality, in both
    directions, by §1948's uniqueness: the
    separatedness is what the matching
    cannot see past, since representatives
    of a membership class may be written
    differently. -/
theorem normalForm_unique1961
    {Q : List Nat → Prop}
    {Cs Ds : List (List Nat)}
    (hCs : Antichain1948 Cs ∧
      Separated1961 Cs)
    (hDs : Antichain1948 Ds ∧
      Separated1961 Ds)
    (hrepC : ∀ S : List Nat,
      Q S ↔ UnionList1943 Cs S)
    (hrepD : ∀ S : List Nat,
      Q S ↔ UnionList1943 Ds S) :
    (∀ C : List Nat, C ∈ Cs →
      ∃ D : List Nat, D ∈ Ds ∧
        MemEq1948 C D) ∧
      (∀ D : List Nat, D ∈ Ds →
        ∃ C : List Nat, C ∈ Cs ∧
          MemEq1948 D C) :=
  finitary_normalForm_unique1948
    hCs.1 hDs.1 hrepC hrepD

open Classical

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

section TightAtStagesRefine1964

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

/-- **Paired sublist.**  A stage list
    and vertex list obtained from
    another pair by deleting stages
    together with their vertices, order
    kept: `skip` deletes the head stage
    and its vertex, `keep` lists both. -/
inductive PairedSublist1964 :
    List Nat →
    List (RealCfg Msg PubKey PrivKey ×
      RealCfg Msg PubKey PrivKey) →
    List Nat →
    List (RealCfg Msg PubKey PrivKey ×
      RealCfg Msg PubKey PrivKey) → Prop
  | nil : PairedSublist1964 [] [] [] []
  | skip {ks ks' : List Nat}
      {verts verts' :
        List (RealCfg Msg PubKey PrivKey ×
          RealCfg Msg PubKey PrivKey)}
      (k : Nat)
      (v : RealCfg Msg PubKey PrivKey ×
        RealCfg Msg PubKey PrivKey) :
      PairedSublist1964 ks verts ks'
          verts' →
        PairedSublist1964 (k :: ks)
          (v :: verts) ks' verts'
  | keep {ks ks' : List Nat}
      {verts verts' :
        List (RealCfg Msg PubKey PrivKey ×
          RealCfg Msg PubKey PrivKey)}
      (k : Nat)
      (v : RealCfg Msg PubKey PrivKey ×
        RealCfg Msg PubKey PrivKey) :
      PairedSublist1964 ks verts ks'
          verts' →
        PairedSublist1964 (k :: ks)
          (v :: verts) (k :: ks')
          (v :: verts')

end TightAtStagesRefine1964

/-- The largest listed step of a core, or
    zero for the empty core. -/
def Bound1965
    (C : List Nat) : Nat :=
  C.foldr Nat.max 0

/-- Every listed step is at most the
    bound. -/
theorem le_bound1965
    {C : List Nat} {j : Nat}
    (hj : j ∈ C) :
    j ≤ Bound1965 C := by
  induction C with
  | nil => cases hj
  | cons a C ih =>
    have hbound :
        Bound1965 (a :: C) =
          Nat.max a (Bound1965 C) := rfl
    rw [hbound]
    cases List.mem_cons.mp hj with
    | inl hja =>
      rw [hja]
      exact Nat.le_max_left a _
    | inr hjC =>
      exact Nat.le_trans (ih hjC)
        (Nat.le_max_right a _)

/-- The bound is zero or is itself a
    listed step: the maximum of a list of
    naturals is attained, unless the list
    is empty or all zeros. -/
theorem bound_eq_zero_or_mem1965
    (C : List Nat) :
    Bound1965 C = 0 ∨ Bound1965 C ∈ C := by
  induction C with
  | nil => exact Or.inl rfl
  | cons a C ih =>
    have hbound :
        Bound1965 (a :: C) =
          Nat.max a (Bound1965 C) := rfl
    rw [hbound]
    by_cases hle : a ≤ Bound1965 C
    · rw [Nat.max_eq_max, Nat.max_eq_right hle]
      cases ih with
      | inl h0 => exact Or.inl h0
      | inr hmem =>
        exact Or.inr
          (List.mem_cons_of_mem a hmem)
    · have hge : Bound1965 C ≤ a :=
        Nat.le_of_lt (Nat.lt_of_not_le hle)
      rw [Nat.max_eq_max, Nat.max_eq_left hge]
      by_cases ha : a = 0
      · exact Or.inl ha
      · exact Or.inr
          (List.mem_cons_self a C)

/-- Membership inclusion bounds the bound:
    a core listing only steps of another
    has no larger maximum. -/
theorem bound_le_of_memSub1965
    {C D : List Nat}
    (h : MemSub1941 C D) :
    Bound1965 C ≤ Bound1965 D := by
  cases bound_eq_zero_or_mem1965 C with
  | inl h0 =>
    rw [h0]
    exact Nat.zero_le _
  | inr hmem =>
    exact le_bound1965 (h _ hmem)

/-- The bound is determined by the
    membership class: membership-equal
    cores have the same bound.  This is
    what makes the range in the canonical
    core below presentation-free. -/
theorem bound_eq_of_memEq1965
    {C D : List Nat}
    (h : MemEq1948 C D) :
    Bound1965 C = Bound1965 D :=
  Nat.le_antisymm
    (bound_le_of_memSub1965 h.1)
    (bound_le_of_memSub1965 h.2)

/-- Membership in a range, proved from
    §40's range successor equation (core
    Lean 4.10 has no `List.mem_range`). -/
theorem mem_range_iff1965
    {j n : Nat} :
    j ∈ List.range n ↔ j < n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [list_range_succ, List.mem_append, ih]
    constructor
    · rintro (h | h)
      · exact Nat.lt_succ_of_lt h
      · simp at h
        rw [h]
        exact Nat.lt_succ_self n
    · intro h
      by_cases hjn : j < n
      · exact Or.inl hjn
      · right
        simp
        omega

/-- The canonical writing of a core: its
    steps in increasing order, each once,
    computed by filtering the range up to
    the bound by membership. -/
def Canon1965
    (C : List Nat) : List Nat :=
  (List.range (Bound1965 C + 1)).filter
    (fun j => decide (j ∈ C))

/-- Membership in the canonical core is
    membership in the original: the range
    is long enough to reach every listed
    step, and the filter keeps exactly the
    listed ones. -/
theorem mem_canon1965
    {C : List Nat} {j : Nat} :
    j ∈ Canon1965 C ↔ j ∈ C := by
  simp only [Canon1965, List.mem_filter,
    mem_range_iff1965, decide_eq_true_eq]
  constructor
  · rintro ⟨_hjr, hjC⟩
    exact hjC
  · intro hjC
    exact ⟨Nat.lt_succ_of_le
      (le_bound1965 hjC), hjC⟩

/-- The canonical core is membership-equal
    to the original. -/
theorem memEq_canon1965
    (C : List Nat) :
    MemEq1948 (Canon1965 C) C :=
  ⟨fun _j hj => mem_canon1965.mp hj,
    fun _j hj => mem_canon1965.mpr hj⟩

/-- Filtering by pointwise-equal tests
    gives equal lists. -/
theorem filter_congr1965
    {p q : Nat → Bool}
    (h : ∀ j : Nat, p j = q j)
    (L : List Nat) :
    L.filter p = L.filter q := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.filter_cons, h a, ih]

/-- Membership-equal cores have literally
    equal canonical cores: the bound is
    determined by the membership class,
    and the filter tests agree pointwise.
    The representative of a membership
    class is no longer presentation. -/
theorem canon_eq_of_memEq1965
    {C D : List Nat}
    (h : MemEq1948 C D) :
    Canon1965 C = Canon1965 D := by
  unfold Canon1965
  rw [bound_eq_of_memEq1965 h]
  apply filter_congr1965
  intro j
  by_cases hjC : j ∈ C
  · simp [hjC, h.1 j hjC]
  · have hjD : ¬ j ∈ D :=
      fun hj => hjC (h.2 j hj)
    simp [hjC, hjD]

/-- Canonicalization is idempotent: the
    canonical core is membership-equal to
    the original, so it canonicalizes to
    itself. -/
theorem canon_idempotent1965
    (C : List Nat) :
    Canon1965 (Canon1965 C) = Canon1965 C :=
  canon_eq_of_memEq1965 (memEq_canon1965 C)

/-- No repeated entries, stated directly
    (core Lean 4.10 has no `List.Nodup` in
    this import-free setting). -/
inductive NoDup1965 :
    List (List Nat) → Prop where
  | nil : NoDup1965 []
  | cons {C : List Nat}
      {Cs : List (List Nat)} :
      C ∉ Cs → NoDup1965 Cs →
      NoDup1965 (C :: Cs)

/-- The same predicate for a core itself:
    no repeated step. -/
inductive NoDupCore1965 :
    List Nat → Prop where
  | nil : NoDupCore1965 []
  | cons {a : Nat} {C : List Nat} :
      a ∉ C → NoDupCore1965 C →
      NoDupCore1965 (a :: C)

/-- Filtering keeps a core duplicate-free. -/
theorem nodupCore_filter1965
    (p : Nat → Bool)
    {C : List Nat}
    (h : NoDupCore1965 C) :
    NoDupCore1965 (C.filter p) := by
  revert h
  induction C with
  | nil =>
    intro _h
    exact NoDupCore1965.nil
  | cons a C ih =>
    intro h
    cases h with
    | cons ha hC =>
      by_cases hp : p a = true
      · simp only [List.filter_cons, hp,
          if_true]
        exact NoDupCore1965.cons
          (fun hmem => ha
            (List.mem_filter.mp hmem).1)
          (ih hC)
      · simp only [List.filter_cons, hp,
          if_false]
        exact ih hC

/-- Appending a fresh step at the end
    keeps a core duplicate-free. -/
theorem nodupCore_append_singleton1965
    {C : List Nat} {a : Nat}
    (h : NoDupCore1965 C)
    (ha : a ∉ C) :
    NoDupCore1965 (C ++ [a]) := by
  revert h ha
  induction C with
  | nil =>
    intro _h _ha
    exact NoDupCore1965.cons
      (by simp) NoDupCore1965.nil
  | cons b C ih =>
    intro h ha
    cases h with
    | cons hb hC =>
      apply NoDupCore1965.cons
      · intro hmem
        cases List.mem_append.mp hmem with
        | inl hmem => exact hb hmem
        | inr hmem =>
          simp at hmem
          apply ha
          rw [← hmem]
          exact List.mem_cons_self b C
      · exact ih hC (fun hmem =>
          ha (List.mem_cons_of_mem b hmem))

/-- A range has no repeated step. -/
theorem nodupCore_range1965
    (n : Nat) :
    NoDupCore1965 (List.range n) := by
  induction n with
  | zero => exact NoDupCore1965.nil
  | succ n ih =>
    rw [list_range_succ]
    apply nodupCore_append_singleton1965 ih
    intro hmem
    have hlt := mem_range_iff1965.mp hmem
    exact Nat.lt_irrefl n hlt

/-- The canonical core has no repeated
    step: it is a filter of a range. -/
theorem nodup_canon1965
    (C : List Nat) :
    NoDupCore1965 (Canon1965 C) :=
  nodupCore_filter1965 _
    (nodupCore_range1965 _)

/-- The canonical form of a core list:
    strong-normalize (§1961), then write
    every remaining core canonically. -/
def CanonForm1965
    (Cs : List (List Nat)) :
    List (List Nat) :=
  (NormalForm1961 Cs).map Canon1965

/-- The listed canonical cores are exactly
    the canonical writings of the strong
    normal form's cores. -/
theorem mem_canonForm1965
    {Cs : List (List Nat)}
    {X : List Nat} :
    X ∈ CanonForm1965 Cs ↔
      ∃ C : List Nat,
        C ∈ NormalForm1961 Cs ∧
          Canon1965 C = X :=
  List.mem_map

/-- Canonicalizing every core of a list
    does not change the represented
    property: a satisfying list contains a
    core iff it contains that core's
    canonical writing, the two listing the
    same steps. -/
theorem unionList_map_canon1965
    (Cs : List (List Nat))
    (S : List Nat) :
    UnionList1943 (Cs.map Canon1965) S ↔
      UnionList1943 Cs S := by
  constructor
  · rintro ⟨X, hX, hXS⟩
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hX
    exact ⟨C, hC, fun j hj =>
      hXS j (mem_canon1965.mpr hj)⟩
  · rintro ⟨C, hC, hCS⟩
    exact ⟨Canon1965 C,
      List.mem_map.mpr ⟨C, hC, rfl⟩,
      fun j hj =>
        hCS j (mem_canon1965.mp hj)⟩

/-- The canonical form represents the same
    property: neither strong normalization
    nor canonicalization changes it. -/
theorem unionList_canonForm1965
    (Cs : List (List Nat))
    (S : List Nat) :
    UnionList1943 (CanonForm1965 Cs) S ↔
      UnionList1943 Cs S :=
  (unionList_map_canon1965
    (NormalForm1961 Cs) S).trans
    (unionList_normalForm1961 Cs S)

/-- Every listed core of the canonical
    form is canonical. -/
theorem canon_of_mem_canonForm1965
    {Cs : List (List Nat)}
    {X : List Nat}
    (hX : X ∈ CanonForm1965 Cs) :
    Canon1965 X = X := by
  obtain ⟨C, _hC, rfl⟩ :=
    mem_canonForm1965.mp hX
  exact canon_idempotent1965 C

/-- Uniqueness at the level of cores: two
    core lists representing one property
    have canonical forms listing exactly
    the same cores.  §1961's matching up to
    membership equality becomes literal
    membership, because matched cores
    canonicalize to the same list.  Only
    the order of the cores can differ. -/
theorem canonForm_unique_mem1965
    {Cs Ds : List (List Nat)}
    (h : ∀ S : List Nat,
      UnionList1943 Cs S ↔
        UnionList1943 Ds S) :
    ∀ X : List Nat,
      X ∈ CanonForm1965 Cs ↔
        X ∈ CanonForm1965 Ds := by
  have hmatch :=
    normalForm_unique1961
      (Q := UnionList1943 Cs)
      ⟨antichain_normalForm1961 Cs,
        separated_normalForm1961 Cs⟩
      ⟨antichain_normalForm1961 Ds,
        separated_normalForm1961 Ds⟩
      (fun S =>
        (unionList_normalForm1961 Cs S).symm)
      (fun S => (h S).trans
        (unionList_normalForm1961 Ds S).symm)
  intro X
  constructor
  · intro hX
    obtain ⟨C, hC, rfl⟩ :=
      mem_canonForm1965.mp hX
    obtain ⟨D, hD, hCD⟩ := hmatch.1 C hC
    exact mem_canonForm1965.mpr
      ⟨D, hD, (canon_eq_of_memEq1965 hCD).symm⟩
  · intro hX
    obtain ⟨D, hD, rfl⟩ :=
      mem_canonForm1965.mp hX
    obtain ⟨C, hC, hDC⟩ := hmatch.2 D hD
    exact mem_canonForm1965.mpr
      ⟨C, hC, (canon_eq_of_memEq1965 hDC).symm⟩

section TightAtStagesOrder1971

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

end TightAtStagesOrder1971

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- Filtering by tests that agree on the
    listed elements gives equal lists. -/
theorem filter_congr_on1973
    {α : Type} {p q : α → Bool}
    {l : List α}
    (h : ∀ x : α, x ∈ l → p x = q x) :
    l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih (fun x hx =>
      h x (List.mem_cons_of_mem a hx))
    simp only [List.filter_cons,
      h a (List.mem_cons_self a l), ih']

/-- A core listing only steps at most `n`
    has bound at most `n`. -/
theorem bound_le_of_forall1973
    {C : List Nat} {n : Nat}
    (h : ∀ j : Nat, j ∈ C → j ≤ n) :
    Bound1965 C ≤ n := by
  cases bound_eq_zero_or_mem1965 C with
  | inl h0 =>
    rw [h0]
    exact Nat.zero_le n
  | inr hmem => exact h _ hmem

/-- A core listing `n` and nothing above
    it has bound exactly `n`. -/
theorem bound_eq_of_mem_le1973
    {C : List Nat} {n : Nat}
    (hn : n ∈ C)
    (h : ∀ j : Nat, j ∈ C → j ≤ n) :
    Bound1965 C = n :=
  Nat.le_antisymm
    (bound_le_of_forall1973 h)
    (le_bound1965 hn)

/-- A filter of a range is already a
    canonical core: §1965's canonical
    writing of a core is itself a filter
    of a range, and every such filter is
    fixed by canonicalization.  At the
    top step the bound is that step, and
    the two filters of the same range
    test the same membership. -/
theorem filter_range_canonical1973
    (n : Nat) (p : Nat → Bool) :
    Canon1965 ((List.range n).filter p) =
      (List.range n).filter p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [list_range_succ, List.filter_append]
    by_cases hp : p n = true
    · have hsing :
          [n].filter p = [n] := by
        simp [hp]
      rw [hsing]
      have hbound :
          Bound1965
              ((List.range n).filter p ++
                [n]) = n := by
        apply bound_eq_of_mem_le1973
        · exact List.mem_append.mpr
            (Or.inr
              (List.mem_cons_self n []))
        · intro j hj
          cases List.mem_append.mp hj with
          | inl hjf =>
            have hjr :=
              (List.mem_filter.mp hjf).1
            have hjn :=
              mem_range_iff1965.mp hjr
            exact Nat.le_of_lt hjn
          | inr hj1 =>
            simp at hj1
            exact hj1 ▸ Nat.le_refl n
      show Canon1965
          ((List.range n).filter p ++ [n]) =
        (List.range n).filter p ++ [n]
      unfold Canon1965
      rw [hbound, list_range_succ,
        List.filter_append]
      have hsing2 :
          [n].filter
              (fun j => decide
                (j ∈ (List.range n).filter p ++
                  [n])) = [n] := by
        simp
      rw [hsing2]
      congr 1
      apply filter_congr_on1973
      intro j hjr
      have _hjn := mem_range_iff1965.mp hjr
      by_cases hpj : p j = true
      · have hjmem :
            j ∈ (List.range n).filter p ++
              [n] :=
          List.mem_append.mpr (Or.inl
            (List.mem_filter.mpr
              ⟨hjr, hpj⟩))
        simp [hjmem, hpj]
      · have hjnot :
            j ∉ (List.range n).filter p ++
              [n] := by
          intro hjmem
          cases List.mem_append.mp hjmem with
          | inl hjf =>
            exact hpj
              (List.mem_filter.mp hjf).2
          | inr hj1 =>
            simp at hj1
            rw [hj1] at hpj
            exact hpj hp
        simp [hjnot, hpj]
    · have hsing :
          [n].filter p = [] := by
        simp [hp]
      rw [hsing, List.append_nil]
      exact ih

/-- Canonical cores are determined by
    their membership: two canonical cores
    listing the same steps are literally
    equal. -/
theorem canonical_eq_of_memEq1973
    {C D : List Nat}
    (hC : Canon1965 C = C)
    (hD : Canon1965 D = D)
    (h : MemEq1948 C D) :
    C = D :=
  hC.symm.trans
    ((canon_eq_of_memEq1965 h).trans hD)

/-- Every canonical core with steps at
    most `B`, in one fixed order: first
    those not using `B`, then those using
    it, recursively.  No comparison of
    cores is defined; the order is the
    recursion's. -/
def AllCores1973 : Nat → List (List Nat)
  | 0 => [[], [0]]
  | B + 1 =>
    AllCores1973 B ++
      (AllCores1973 B).map
        (fun C => C ++ [B + 1])

theorem allCores_succ1973
    (B : Nat) :
    AllCores1973 (B + 1) =
      AllCores1973 B ++
        (AllCores1973 B).map
          (fun C => C ++ [B + 1]) :=
  rfl

/-- Every canonical core bounded by `B`
    occurs in the enumeration.  If the top
    step is unused the core already occurs
    one level down; if it is used, deleting
    it — filtering the range below it by
    membership — leaves a canonical core
    one level down, and the original core
    is that core with the top step appended,
    both sides being canonical with the
    same membership. -/
theorem mem_allCores_of_canonical1973
    {B : Nat} {C : List Nat}
    (hcanon : Canon1965 C = C)
    (hle : ∀ j : Nat, j ∈ C → j ≤ B) :
    C ∈ AllCores1973 B := by
  induction B generalizing C with
  | zero =>
    have hC : C = [] ∨ C = [0] := by
      cases C with
      | nil => exact Or.inl rfl
      | cons a C =>
        have ha : a = 0 :=
          Nat.eq_zero_of_le_zero
            (hle a (List.mem_cons_self a C))
        have hCnil : C = [] := by
          cases C with
          | nil => rfl
          | cons b C =>
            exfalso
            have hb : b = 0 :=
              Nat.eq_zero_of_le_zero
                (hle b
                  (List.mem_cons_of_mem a
                    (List.mem_cons_self b C)))
            have hnodup :
                NoDupCore1965 (a :: b :: C) := by
              have h := nodup_canon1965 (a :: b :: C)
              rw [hcanon] at h
              exact h
            cases hnodup with
            | cons hhead _htail =>
              apply hhead
              rw [ha, hb]
              exact List.mem_cons_self 0 C
        exact Or.inr (by rw [ha, hCnil])
    cases hC with
    | inl h0 =>
      rw [h0]
      exact List.mem_cons_self [] [[0]]
    | inr h1 =>
      rw [h1]
      exact List.mem_cons_of_mem []
        (List.mem_cons_self [0] [])
  | succ B ih =>
    by_cases htop : B + 1 ∈ C
    · -- Delete the top step.
      have hC'canon :
          Canon1965
              ((List.range (B + 1)).filter
                (fun j => decide (j ∈ C))) =
            (List.range (B + 1)).filter
              (fun j => decide (j ∈ C)) :=
        filter_range_canonical1973 _ _
      have hC'le :
          ∀ j : Nat,
            j ∈ (List.range (B + 1)).filter
                  (fun j => decide (j ∈ C)) →
              j ≤ B := by
        intro j hj
        have hjr := (List.mem_filter.mp hj).1
        have hjlt := mem_range_iff1965.mp hjr
        exact Nat.le_of_lt_succ hjlt
      have hC'mem :
          (List.range (B + 1)).filter
              (fun j => decide (j ∈ C)) ∈
            AllCores1973 B :=
        ih hC'canon hC'le
      have happcanon :
          Canon1965
              ((List.range (B + 1)).filter
                  (fun j => decide (j ∈ C)) ++
                [B + 1]) =
            (List.range (B + 1)).filter
                (fun j => decide (j ∈ C)) ++
              [B + 1] := by
        have heq :
            (List.range (B + 1)).filter
                  (fun j => decide (j ∈ C)) ++
                [B + 1] =
              (List.range (B + 1 + 1)).filter
                (fun j => decide (j ∈ C)) := by
          have hrange :
              List.range (B + 1 + 1) =
                List.range (B + 1) ++ [B + 1] :=
            list_range_succ (B + 1)
          have hsing :
              [B + 1].filter
                  (fun j => decide (j ∈ C)) =
                [B + 1] := by
            simp [htop]
          rw [hrange, List.filter_append,
            hsing]
        rw [heq]
        exact filter_range_canonical1973 _ _
      have hmemEq :
          MemEq1948 C
            ((List.range (B + 1)).filter
                  (fun j => decide (j ∈ C)) ++
              [B + 1]) := by
        constructor
        · intro j hj
          have hjle := hle j hj
          by_cases hjB : j ≤ B
          · exact List.mem_append.mpr
              (Or.inl
                (List.mem_filter.mpr
                  ⟨mem_range_iff1965.mpr
                      (Nat.lt_succ_of_le hjB),
                    by simp [hj]⟩))
          · have hjtop : j = B + 1 := by
              omega
            exact List.mem_append.mpr
              (Or.inr (by simp [hjtop]))
        · intro j hj
          cases List.mem_append.mp hj with
          | inl hjf =>
            have hdec :=
              (List.mem_filter.mp hjf).2
            simp only [decide_eq_true_eq] at hdec
            exact hdec
          | inr hj1 =>
            simp at hj1
            rw [hj1]
            exact htop
      have hEq :
          C =
            (List.range (B + 1)).filter
                  (fun j => decide (j ∈ C)) ++
              [B + 1] :=
        canonical_eq_of_memEq1973
          hcanon happcanon hmemEq
      rw [hEq, allCores_succ1973]
      exact List.mem_append.mpr
        (Or.inr
          (List.mem_map.mpr
            ⟨_, hC'mem, rfl⟩))
    · have hleB :
          ∀ j : Nat, j ∈ C → j ≤ B := by
        intro j hj
        have hjle := hle j hj
        by_cases hjB : j ≤ B
        · exact hjB
        · exfalso
          have hjtop : j = B + 1 := by
            omega
          exact htop (hjtop ▸ hj)
      rw [allCores_succ1973]
      exact List.mem_append.mpr
        (Or.inl (ih hcanon hleB))

/-- The largest step bound among the
    listed cores, or zero for the empty
    list: the level of the enumeration at
    which every listed canonical core
    occurs. -/
def GBound1973
    (Cs : List (List Nat)) : Nat :=
  Cs.foldr
    (fun C acc => Nat.max (Bound1965 C) acc)
    0

/-- A listed core's bound is at most the
    list's bound. -/
theorem bound_le_gbound1973
    {Cs : List (List Nat)}
    {C : List Nat}
    (hC : C ∈ Cs) :
    Bound1965 C ≤ GBound1973 Cs := by
  induction Cs with
  | nil => cases hC
  | cons D Cs ih =>
    have heq :
        GBound1973 (D :: Cs) =
          Nat.max (Bound1965 D)
            (GBound1973 Cs) := rfl
    rw [heq]
    cases List.mem_cons.mp hC with
    | inl hDC =>
      rw [hDC]
      exact Nat.le_max_left _ _
    | inr hC =>
      exact Nat.le_trans (ih hC)
        (Nat.le_max_right _ _)

/-- If every listed core's bound is at
    most `n`, so is the list's bound. -/
theorem gbound_le1973
    {Cs : List (List Nat)} {n : Nat}
    (h : ∀ C : List Nat, C ∈ Cs →
      Bound1965 C ≤ n) :
    GBound1973 Cs ≤ n := by
  induction Cs with
  | nil => exact Nat.zero_le n
  | cons D Cs ih =>
    have heq :
        GBound1973 (D :: Cs) =
          Nat.max (Bound1965 D)
            (GBound1973 Cs) := rfl
    rw [heq]
    exact Nat.max_le.mpr
      ⟨h D (List.mem_cons_self D Cs),
        ih (fun C hC => h C
          (List.mem_cons_of_mem D hC))⟩

/-- The step bound is determined by the
    listed cores: lists listing the same
    cores, in whatever order, have the
    same bound.  The enumeration level is
    therefore not presentation. -/
theorem gbound_eq_of_mem_iff1973
    {Cs Ds : List (List Nat)}
    (h : ∀ X : List Nat,
      X ∈ Cs ↔ X ∈ Ds) :
    GBound1973 Cs = GBound1973 Ds :=
  Nat.le_antisymm
    (gbound_le1973 (fun C hC =>
      bound_le_gbound1973 ((h C).mp hC)))
    (gbound_le1973 (fun C hC =>
      bound_le_gbound1973 ((h C).mpr hC)))

/-- The full form of a core list: filter
    the fixed enumeration of canonical
    cores, at the canonical form's step
    bound, down to the cores the canonical
    form lists.  The cores are read off in
    enumeration order, so the order they
    were written in is gone. -/
def FullForm1973
    (Cs : List (List Nat)) :
    List (List Nat) :=
  (AllCores1973
      (GBound1973 (CanonForm1965 Cs))).filter
    (fun X => decide (X ∈ CanonForm1965 Cs))

/-- The full form lists exactly the
    canonical form's cores: every listed
    canonical core occurs in the
    enumeration at the list's step bound,
    and filtering keeps exactly the listed
    ones. -/
theorem mem_fullForm1973
    {Cs : List (List Nat)}
    {X : List Nat} :
    X ∈ FullForm1973 Cs ↔
      X ∈ CanonForm1965 Cs := by
  constructor
  · intro hX
    have hdec :=
      (List.mem_filter.mp hX).2
    simp only [decide_eq_true_eq] at hdec
    exact hdec
  · intro hX
    apply List.mem_filter.mpr
    constructor
    · apply mem_allCores_of_canonical1973
        (canon_of_mem_canonForm1965 hX)
      intro j hj
      exact Nat.le_trans (le_bound1965 hj)
        (bound_le_gbound1973 hX)
    · simp [hX]

/-- The full form represents the same
    property: it lists the canonical
    form's cores, and the canonical form
    already represents the property. -/
theorem unionList_fullForm1973
    (Cs : List (List Nat))
    (S : List Nat) :
    UnionList1943 (FullForm1973 Cs) S ↔
      UnionList1943 Cs S := by
  constructor
  · rintro ⟨X, hX, hXS⟩
    exact (unionList_canonForm1965 Cs S).mp
      ⟨X, mem_fullForm1973.mp hX, hXS⟩
  · intro hS
    obtain ⟨X, hX, hXS⟩ :=
      (unionList_canonForm1965 Cs S).mpr hS
    exact ⟨X, mem_fullForm1973.mpr hX, hXS⟩

/-- Two core lists representing one
    property have literally equal full
    forms.  §1965 gives the same listed
    cores; the step bound is determined by
    the listed cores; and filtering one
    fixed enumeration by the same
    membership test gives one list.  Order
    was the only thing left that could
    differ, and it is gone. -/
theorem fullForm_eq_of_unionList_eq1973
    {Cs Ds : List (List Nat)}
    (h : ∀ S : List Nat,
      UnionList1943 Cs S ↔
        UnionList1943 Ds S) :
    FullForm1973 Cs = FullForm1973 Ds := by
  have hmem :=
    canonForm_unique_mem1965 h
  have hbound :
      GBound1973 (CanonForm1965 Cs) =
        GBound1973 (CanonForm1965 Ds) :=
    gbound_eq_of_mem_iff1973 hmem
  unfold FullForm1973
  rw [hbound]
  apply filter_congr_on1973
  intro X _hX
  by_cases hX : X ∈ CanonForm1965 Cs
  · have hXD : X ∈ CanonForm1965 Ds :=
      (hmem X).mp hX
    simp [hX, hXD]
  · have hXD : X ∉ CanonForm1965 Ds :=
      fun h => hX ((hmem X).mpr h)
    simp [hX, hXD]

/-- Full forms are equal iff the
    properties are: the representation of
    a finitary property by its full form
    loses nothing and adds nothing. -/
theorem fullForm_eq_iff1973
    {Cs Ds : List (List Nat)} :
    FullForm1973 Cs = FullForm1973 Ds ↔
      ∀ S : List Nat,
        UnionList1943 Cs S ↔
          UnionList1943 Ds S := by
  constructor
  · intro h S
    exact (unionList_fullForm1973 Cs S).symm.trans
      (h ▸ unionList_fullForm1973 Ds S)
  · intro h
    exact fullForm_eq_of_unionList_eq1973 h

/-- A list with distinct entries,
    stated inductively since this
    core library has no
    `List.Nodup`: the head occurs
    nowhere in the tail, and the
    tail is distinct. -/
inductive Distinct1972 {α : Type} :
    List α → Prop where
  | nil : Distinct1972 []
  | cons {a : α} {l : List α} :
      a ∉ l → Distinct1972 l →
      Distinct1972 (a :: l)

/-- A witness list for a family:
    one index per member, read
    from the head, each private
    against the tail that follows
    it.  This is the list §1966's
    private indices supply for an
    irredundant family; it is not
    required to be private against
    the members before it, and
    that asymmetry is priced at
    the end of the section. -/
inductive WitnessList1972 {α : Type} :
    List (List (Frac × α)) →
    List α → Prop where
  | nil : WitnessList1972 [] []
  | cons {L : List (Frac × α)}
      {F : List (List (Frac × α))}
      {a : α} {l : List α} :
      PosWeighted1952 L a →
      ¬ PosWeightedFam1955 F a →
      WitnessList1972 F l →
      WitnessList1972 (L :: F)
        (a :: l)

section TightAtStagesFull1975

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

end TightAtStagesFull1975

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

open Classical

section TightAtStagesFullSplit1980

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

end TightAtStagesFullSplit1980

/-- Appending core lists represents the
    disjunction, §1943's union in
    disjunctive form. -/
theorem unionList_append_or1979
    (Cs Ds : List (List Nat))
    (S : List Nat) :
    UnionList1943 (Cs ++ Ds) S ↔
      UnionList1943 Cs S ∨
        UnionList1943 Ds S := by
  rw [unionList_append1943]
  exact Iff.rfl

/-- The join of two core lists, as a full
    form: append, then read off the
    enumeration. -/
def JoinForm1979
    (Cs Ds : List (List Nat)) :
    List (List Nat) :=
  FullForm1973 (Cs ++ Ds)

/-- The join form represents the
    disjunction. -/
theorem unionList_joinForm1979
    (Cs Ds : List (List Nat))
    (S : List Nat) :
    UnionList1943 (JoinForm1979 Cs Ds) S ↔
      UnionList1943 Cs S ∨
        UnionList1943 Ds S := by
  unfold JoinForm1979
  rw [unionList_fullForm1973,
    unionList_append_or1979]

/-- Equal properties have literally equal
    full forms: §1973's uniqueness, named
    for the lattice laws below. -/
theorem form_eq_of_unionList1979
    {Cs Ds : List (List Nat)}
    (h : ∀ S : List Nat,
      UnionList1943 Cs S ↔
        UnionList1943 Ds S) :
    FullForm1973 Cs = FullForm1973 Ds :=
  fullForm_eq_of_unionList_eq1973 h

/-- The order on core lists: every list
    meeting a demand of the first meets a
    demand of the second.  The first
    property is contained in the second. -/
def Le1979
    (Cs Ds : List (List Nat)) : Prop :=
  ∀ S : List Nat,
    UnionList1943 Cs S →
      UnionList1943 Ds S

/-- The order is joining changing
    nothing: `Cs` is below `Ds` iff the
    join form is already the full form of
    `Ds`. -/
theorem le_iff_joinForm1979
    {Cs Ds : List (List Nat)} :
    Le1979 Cs Ds ↔
      JoinForm1979 Cs Ds =
        FullForm1973 Ds := by
  constructor
  · intro hle
    apply form_eq_of_unionList1979
    intro S
    simp only [unionList_append_or1979]
    constructor
    · rintro (h | h)
      · exact hle S h
      · exact h
    · intro h
      exact Or.inr h
  · intro h S hCs
    have hjoin :
        UnionList1943
          (JoinForm1979 Cs Ds) S :=
      (unionList_joinForm1979 Cs Ds S).mpr
        (Or.inl hCs)
    rw [h] at hjoin
    exact (unionList_fullForm1973 Ds S).mp
      hjoin

/-- The computable membership test: some
    listed core is contained in the list,
    §1948's computable inclusion iterated. -/
def MemB1979
    (Cs : List (List Nat))
    (S : List Nat) : Bool :=
  Cs.any fun C => SubB1948 C S

/-- The membership test is correct. -/
theorem memB_iff1979
    {Cs : List (List Nat)}
    {S : List Nat} :
    MemB1979 Cs S = true ↔
      UnionList1943 Cs S := by
  unfold MemB1979
  rw [List.any_eq_true]
  constructor
  · rintro ⟨C, hC, hsub⟩
    exact ⟨C, hC, subB_iff1948.mp hsub⟩
  · rintro ⟨C, hC, hCS⟩
    exact ⟨C, hC, subB_iff1948.mpr hCS⟩

/-- The computable order test: joining
    changes nothing. -/
def LeB1979
    (Cs Ds : List (List Nat)) : Bool :=
  decide (JoinForm1979 Cs Ds =
    FullForm1973 Ds)

/-- The order test is correct. -/
theorem leB_iff1979
    {Cs Ds : List (List Nat)} :
    LeB1979 Cs Ds = true ↔
      Le1979 Cs Ds := by
  unfold LeB1979
  rw [decide_eq_true_eq]
  exact le_iff_joinForm1979.symm

/-- Equality of represented properties is
    decidable. -/
instance decidableUnionListEq1979
    (Cs Ds : List (List Nat)) :
    Decidable
      (∀ S : List Nat,
        UnionList1943 Cs S ↔
          UnionList1943 Ds S) :=
  decidable_of_iff
    (FullForm1973 Cs = FullForm1973 Ds)
    fullForm_eq_iff1973

/-- Membership in a represented property
    is decidable. -/
instance decidableUnionListMem1979
    (Cs : List (List Nat))
    (S : List Nat) :
    Decidable (UnionList1943 Cs S) :=
  decidable_of_iff (MemB1979 Cs S = true)
    memB_iff1979

/-- The order on represented properties
    is decidable. -/
instance decidableLe1979
    (Cs Ds : List (List Nat)) :
    Decidable (Le1979 Cs Ds) :=
  decidable_of_iff (LeB1979 Cs Ds = true)
    leB_iff1979

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- A strong witness list for a
    family: one index per member,
    read from the head, each
    private against the whole rest
    of the family.  Against
    §1972's `WitnessList1972` the
    new clause is the third: the
    head member weights no later
    witness, so a later witness is
    private against the members
    before it as well as after it.
    That clause is exactly what
    §1972's counterexample lacks. -/
inductive StrongWitness1978
    {α : Type} :
    List (List (Frac × α)) →
    List α → Prop where
  | nil : StrongWitness1978 [] []
  | cons {L : List (Frac × α)}
      {F : List (List (Frac × α))}
      {a : α} {l : List α} :
      PosWeighted1952 L a →
      ¬ PosWeightedFam1955 F a →
      (∀ b ∈ l,
        ¬ PosWeighted1952 L b) →
      StrongWitness1978 F l →
      StrongWitness1978 (L :: F)
        (a :: l)

section TightAtStagesFullConcat1986

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

end TightAtStagesFullConcat1986

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- An index is private to a
    member of a family when that
    member positively weights it
    and no other member does.
    Membership is priced by
    inequality, so this is the
    member-level notion; at a
    strongly witnessed family the
    members are distinct (§1978),
    and member-level and
    occurrence-level privacy
    coincide there. -/
def PrivateIndex1989 {α : Type}
    (F : List (List (Frac × α)))
    (L : List (Frac × α)) (a : α) :
    Prop :=
  PosWeighted1952 L a ∧
    ∀ M ∈ F, M ≠ L →
      ¬ PosWeighted1952 M a

/-- Permutation of lists, named
    here: the import-free core this
    file is checked against does
    not carry `List.Perm`.  The
    constructors are the usual
    ones; only reflexivity,
    symmetry, membership, and the
    middle swap are spent below. -/
inductive Perm1989 {α : Type} :
    List α → List α → Prop where
  | nil : Perm1989 [] []
  | cons (a : α) {l1 l2 : List α} :
      Perm1989 l1 l2 →
      Perm1989 (a :: l1) (a :: l2)
  | swap (a b : α) (l : List α) :
      Perm1989 (b :: a :: l)
        (a :: b :: l)
  | trans {l1 l2 l3 : List α} :
      Perm1989 l1 l2 →
      Perm1989 l2 l3 →
      Perm1989 l1 l3

open Classical

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

section TightAtStagesFullSubinterval1991

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

/-- **A list with no repeated entry:**
    the head occurs nowhere in the
    tail, and the tail is distinct.
    Stated as an inductive because the
    import-free core has no
    `List.Nodup`. -/
inductive Distinct1991 {α : Type} :
    List α → Prop
  | nil : Distinct1991 []
  | cons {a : α} {l : List α} :
      a ∉ l → Distinct1991 l →
        Distinct1991 (a :: l)

end TightAtStagesFullSubinterval1991

open Classical

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

open Classical

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

section TightAtStagesFullStepChain1998

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

/-- **One step between listed
    vertices:** one counted excursion
    on each side.  This is the
    program-side half of a low step;
    the strategy application that
    completes the low step in Lemma 8
    is not part of the relation. -/
def StepPair1998
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (ell : Label)
    (u v : RealCfg Msg PubKey PrivKey ×
      RealCfg Msg PubKey PrivKey) :
    Prop :=
  ExcursionsN1844 cs codec ell 1 u.1
      v.1 ∧
    ExcursionsN1844 cs codec ell 1 u.2
      v.2

/-- **A step chain:** a list of
    vertices from the first to the
    last, consecutive vertices joined
    by one step.  The length index
    counts the steps, so a chain of
    length `L` lists `L + 1` vertices.
    No package, tightness, or
    reachability is built in: those
    are the clauses priced separately
    below. -/
inductive StepChain1998
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (ell : Label) :
    Nat →
    (RealCfg Msg PubKey PrivKey ×
      RealCfg Msg PubKey PrivKey) →
    (RealCfg Msg PubKey PrivKey ×
      RealCfg Msg PubKey PrivKey) →
    List (RealCfg Msg PubKey PrivKey ×
      RealCfg Msg PubKey PrivKey) →
    Prop
  | nil
      (v : RealCfg Msg PubKey PrivKey ×
        RealCfg Msg PubKey PrivKey) :
      StepChain1998 cs codec ell 0 v v [v]
  | cons {n : Nat}
      {u v w : RealCfg Msg PubKey
        PrivKey × RealCfg Msg PubKey
        PrivKey}
      {verts : List (RealCfg Msg PubKey
        PrivKey × RealCfg Msg PubKey
        PrivKey)}
      (hStep : StepPair1998 cs codec ell u v)
      (hTail : StepChain1998 cs codec ell n v w
        verts) :
      StepChain1998 cs codec ell (n + 1) u w
        (u :: verts)

end TightAtStagesFullStepChain1998

open Classical

/-- Prepend each step of a core to every
    choice list from the rest. -/
def PrependChoices2003 :
    List Nat → List (List Nat) →
      List (List Nat)
  | [], _ => []
  | a :: C, Ts =>
    (Ts.map fun T => a :: T) ++
      PrependChoices2003 C Ts

/-- The choice lists over a list of
    cores: one step picked from each. -/
def Choices2003 :
    List (List Nat) → List (List Nat)
  | [] => [[]]
  | C :: Fs =>
    PrependChoices2003 C (Choices2003 Fs)

section TightAtStagesStepChainAppend2009

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

end TightAtStagesStepChainAppend2009

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

section TightAtStagesPhases2014

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2014" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

/-- **Sum of phase lengths** (the
    import-free core has no
    `List.sum`). -/
def SumNat2014 : List Nat → Nat
  | [] => 0
  | a :: as => a + SumNat2014 as

/-- **A phase list:** phase lengths
    `as`, breakpoint vertices `bs`
    (one more than the phases), from
    the first breakpoint to the last,
    listing every vertex with shared
    breakpoints listed once.  Each
    phase is a step chain (§1998); no
    package, tightness, or
    reachability is built in. -/
inductive Phases2014
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (ell : Label) :
    List Nat → List Vtx2014 → Vtx2014 →
      Vtx2014 → List Vtx2014 → Prop
  | nil (v : Vtx2014) :
      Phases2014 cs codec ell [] [v] v v
        [v]
  | cons {a : Nat} {as : List Nat}
      {u v w : Vtx2014} {bs : List Vtx2014}
      {verts rest : List Vtx2014}
      (h : StepChain1998 cs codec ell a u
        v verts)
      (hRest : Phases2014 cs codec ell as
        (v :: bs) v w rest) :
      Phases2014 cs codec ell (a :: as)
        (u :: v :: bs) u w
        (verts ++ rest.drop 1)

end TightAtStagesPhases2014

open Classical

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

section TightAtStagesGrouping2020

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2020" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

/-- **Refinement of a grouping:** each
    coarse phase is a consecutive block
    of fine phases whose lengths sum to
    it, and zero-length phases may be
    inserted anywhere at the front of
    the remaining fine list. -/
inductive Refines2020 :
    List Nat → List Nat → Prop
  | nil : Refines2020 [] []
  | zero {fine coarse : List Nat}
      (h : Refines2020 fine coarse) :
      Refines2020 (0 :: fine) coarse
  | cons {a : Nat} {block rest coarse :
        List Nat}
      (hSum : (SumNat2014 block) = a)
      (h : Refines2020 rest coarse) :
      Refines2020 (block ++ rest)
        (a :: coarse)

end TightAtStagesGrouping2020

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

open Classical in

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

open Classical

section RefinementOrder2026

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2026" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

end RefinementOrder2026

section RefinementQuotient2035

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2035" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

/-- **The same grouping:** two
    groupings refining each other.
    By §2026 this is equality between
    zero-free groupings; in general it
    is equality up to zero phases. -/
def SameGrouping2035
    (as as' : List Nat) : Prop :=
  Refines2020 as as' ∧
    Refines2020 as' as

end RefinementQuotient2035

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

open Classical

/-- The minimal canonical choices:
    choices no other choice is properly
    contained in, containment tested on
    listed steps. -/
def MinimalChoices2033
    (Cs : List (List Nat)) :
    List (List Nat) :=
  (Choices2003 (FullForm1973 Cs)).filter
    fun X => decide
      (∀ Y : List Nat,
        Y ∈ Choices2003
            (FullForm1973 Cs) →
        (∀ a : Nat, a ∈ Y → a ∈ X) →
        ∀ a : Nat, a ∈ X → a ∈ Y)

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- A single swap: the second
    list has the membership of
    the first with one entry `a`
    replaced by an entry `b`
    outside the first.  §2023's
    exchange produces swaps
    between certificates; the
    relation itself is pure
    membership. -/
def SwapStep2034
    {α : Type}
    (l l' : List α) : Prop :=
  ∃ a b : α,
    a ∈ l ∧ b ∉ l ∧
      ∀ x : α, x ∈ l' ↔
        (x ∈ l ∧ x ≠ a) ∨ x = b

/-- Reachability in exactly `n`
    swaps, through certificates:
    zero swaps stay, and each
    further swap moves to a
    certificate one entry away. -/
inductive ReachableIn2034
    {α : Type}
    (F : List (List (Frac × α))) :
    Nat → List α → List α → Prop where
  | zero {l : List α} :
      StrongWitness1978 F l →
      ReachableIn2034 F 0 l l
  | succ {n : Nat} {l m m' : List α} :
      ReachableIn2034 F n l m →
      StrongWitness1978 F m' →
      SwapStep2034 m m' →
      ReachableIn2034 F (n + 1) l m'

open Classical in

open Classical in

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

open Classical

section RefinementBreakpoints2039

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2039" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

end RefinementBreakpoints2039

/-- Mutual containment: each clause
    lists every step the other lists.
    Duplicates and order are
    presentation; the support is the
    content. -/
def Mutual2040
    (X Y : List Nat) : Prop :=
  MemSub1941 X Y ∧ MemSub1941 Y X

/-- The mutual-containment test: every
    step of each clause is listed in
    the other. -/
def mutualB2048
    (X Y : List Nat) : Bool :=
  (X.all fun a => decide (a ∈ Y)) &&
    (Y.all fun a => decide (a ∈ X))

/-- First-occurrence selection, fueled:
    keep the head, discard everything
    mutual with it, and continue. -/
def FirstTransversalAux2048 :
    Nat → List (List Nat) →
      List (List Nat)
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, X :: Xs =>
      X :: FirstTransversalAux2048 n
        (Xs.filter
          fun Y => !mutualB2048 Y X)

/-- The first-occurrence transversal of
    a list of clauses: one kept value
    per mutual class, the first in the
    enumeration. -/
def FirstTransversal2048
    (Xs : List (List Nat)) :
    List (List Nat) :=
  FirstTransversalAux2048 Xs.length Xs

open Classical

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

section RefinementLattice2047

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2047" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

/-- **The prefix sums of a grouping:**
    zero, then the total length of each
    successive prefix — the breakpoints
    of §2039, listed in order. -/
def PrefixSums2047 : List Nat → List Nat
  | [] => [0]
  | a :: as =>
      0 :: (PrefixSums2047 as).map
        (fun j => a + j)

/-- **Split a grouping at count `k`:**
    the phase containing `k` is split
    into the part before `k` and the
    part after; beyond the total the
    grouping is returned unchanged. -/
def SplitAt2047 : List Nat → Nat →
    List Nat
  | [], _ => []
  | a :: as, k =>
      if k ≤ a then k :: (a - k) :: as
      else a :: SplitAt2047 as (k - a)

/-- **Add a list of breakpoints:** fold
    the split over the list, splitting
    the current grouping at each count
    in turn. -/
def AddBreakpoints2047 :
    List Nat → List Nat → List Nat
  | as, [] => as
  | as, k :: ks =>
      AddBreakpoints2047
        (SplitAt2047 as k) ks

/-- **The meet of two groupings:** the
    first grouping with every breakpoint
    of the second added. -/
def Meet2047 (as bs : List Nat) :
    List Nat :=
  AddBreakpoints2047 as
    (PrefixSums2047 bs)

/-- **The join of two groupings:** the
    singleton of the total, with exactly
    the common breakpoints added. -/
def Join2047 (as bs : List Nat) :
    List Nat :=
  AddBreakpoints2047 [SumNat2014 as]
    ((PrefixSums2047 as).filter
      (fun k => k ∈ PrefixSums2047 bs))

end RefinementLattice2047

section BooleanLattice2053

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2053" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

end BooleanLattice2053

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

section AtomsCoatoms2058

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2058" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

end AtomsCoatoms2058

/-- A representative choice: every
    minimal choice is sent to a
    minimal choice mutual with it,
    one representative per fiber. -/
def RepresentativeChoice2051
    (Cs : List (List Nat))
    (f : List Nat → List Nat) :
    Prop :=
  ∀ X : List Nat,
    X ∈ MinimalChoices2033 Cs →
    f X ∈ MinimalChoices2033 Cs ∧
      Mutual2040 (f X) X

/-- No repeated entries, at any type:
    §1965's predicate was stated for
    clause lists only, and the fiber
    list needs the same notion one
    level up. -/
inductive NoDup2051 {α : Type} :
    List α → Prop where
  | nil : NoDup2051 []
  | cons {x : α} {xs : List α} :
      x ∉ xs → NoDup2051 xs →
      NoDup2051 (x :: xs)

open Classical in

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

section RankCover2062

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2062" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

end RankCover2062

open Classical

/-- A list is owned by a family
    when the family and the list
    are distinct, every entry of
    the list is private to a
    member, and two entries
    private to one member are
    equal.  This is exactly the
    package §2060 verified for
    the median of three
    certificates, factored out so
    the counting, ordering, and
    defect arguments are proved
    once. -/
def Owned2065
    {α : Type}
    (F : List (List (Frac × α)))
    (w : List α) : Prop :=
  Distinct1972 F ∧
    Distinct1972 w ∧
    (∀ a ∈ w,
      ∃ L ∈ F,
        PrivateIndex1989 F L a) ∧
    ∀ L ∈ F, ∀ a ∈ w, ∀ b ∈ w,
      PrivateIndex1989 F L a →
      PrivateIndex1989 F L b →
      a = b

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

open Classical

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- An owned list is maximal when
    no owned list strictly
    extends its membership. -/
def MaximalOwned2070
    {α : Type}
    (F : List (List (Frac × α)))
    (w : List α) : Prop :=
  Owned2065 F w ∧
    ∀ x : List α,
      Owned2065 F x →
      (∀ a ∈ w, a ∈ x) →
      ∀ a ∈ x, a ∈ w

section Distance2066

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2066" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

end Distance2066

/-- The centers: the first-occurrence
    transversal, one center per
    fiber. -/
def Centers2063
    (Cs : List (List Nat)) :
    List (List Nat) :=
  FirstTransversal2048
    (MinimalChoices2033 Cs)

/-- Update a choice at one clause. -/
def Update2063
    (f : List Nat → List Nat)
    (U W : List Nat) :
    List Nat → List Nat :=
  fun X => if X = U then W else f X

/-- An exchange path: single-center
    updates, each new value a minimal
    choice in the center's fiber. -/
inductive ExchangePath2063
    (Cs : List (List Nat)) :
    (List Nat → List Nat) →
    (List Nat → List Nat) →
    Nat → Prop where
  | refl (f : List Nat → List Nat) :
      ExchangePath2063 Cs f f 0
  | step {f g : List Nat → List Nat}
      {U W : List Nat} {n : Nat} :
      RepresentativeChoice2051 Cs f →
      U ∈ Centers2063 Cs →
      W ∈ MinimalChoices2033 Cs →
      Mutual2040 W U →
      ExchangePath2063 Cs
        (Update2063 f U W) g n →
      ExchangePath2063 Cs f g (n + 1)

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

open Classical

section Median2075

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2075" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

/-- **The median grouping:** the union
    of the three pairwise common
    breakpoint sets, breaking exactly
    where at least two of the three
    groupings break. -/
def Maj2075 (as bs cs : List Nat) :
    List Nat :=
  Meet2047 (Join2047 as bs)
    (Meet2047 (Join2047 as cs)
      (Join2047 bs cs))

end Median2075

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- A three-valued column type, for the
separation of the two sides. -/
inductive Three2078 where
  | a : Three2078
  | b : Three2078
  | c : Three2078
  deriving DecidableEq

/-- Reachability in exactly `n`
    swaps, through maximal owned
    lists: zero swaps stay, and
    each further swap moves to a
    maximal owned list one entry
    away.  §2034's
    `ReachableIn2034` with
    maximal owned lists in place
    of certificates. -/
inductive ReachableMax2081
    {α : Type}
    (F : List (List (Frac × α))) :
    Nat → List α → List α → Prop where
  | zero {w : List α} :
      MaximalOwned2070 F w →
      ReachableMax2081 F 0 w w
  | succ {n : Nat}
      {w m m' : List α} :
      ReachableMax2081 F n w m →
      MaximalOwned2070 F m' →
      SwapStep2034 m m' →
      ReachableMax2081 F (n + 1)
        w m'

open Classical

section MedianAlgebra2083

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2083" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

end MedianAlgebra2083

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

open Classical

section MedianClosed2090

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2090" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

/-- **A set of groupings does not
    distinguish groupings breaking at
    the same counts.** -/
def SameInvariant2090
    (C : List Nat → Prop) : Prop :=
  ∀ xs ys : List Nat,
    SameGrouping2035 xs ys → C xs →
      C ys

/-- **Median-closed at total length
    `L`:** the median of two members
    and an arbitrary third grouping,
    all of total length `L`, is a
    member.  Two members are what
    convexity spends; closure under
    medians of three members alone is
    strictly weaker — the two ends of
    an interval are closed in that
    sense and not convex. -/
def MedianClosed2090 (L : Nat)
    (C : List Nat → Prop) : Prop :=
  ∀ xs ys zs : List Nat,
    SumNat2014 xs = L →
    SumNat2014 ys = L →
    SumNat2014 zs = L → C xs → C ys →
    C (Maj2075 xs ys zs)

end MedianClosed2090

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

open Classical

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

section MedianFamily2096

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2096" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

end MedianFamily2096

section HullForced2104

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2104" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

end HullForced2104

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

open Classical

section HullClosure2107

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2107" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

end HullClosure2107

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

section HullLattice2113

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2113" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

/-- **A closed set at total length
    `L`:** median-closed, not
    distinguishing groupings breaking
    at the same counts, and supported
    at `L`.  Support is named so that
    closed sets are fixed points of
    the hull outright, not only at
    members already summing to `L`. -/
def Closed2113 (L : Nat)
    (C : List Nat → Prop) : Prop :=
  SameInvariant2090 C ∧
    MedianClosed2090 L C ∧
    ∀ gs : List Nat, C gs →
      SumNat2014 gs = L

/-- **Containment at the total
    length,** the order on sets of
    groupings.  The hull sees only
    members summing to `L`, so the
    order is priced there. -/
abbrev Sub2113 (L : Nat)
    (C D : List Nat → Prop) : Prop :=
  ∀ xs : List Nat, SumNat2014 xs = L →
    C xs → D xs

/-- **Equality at the total length.** -/
abbrev Eq2113 (L : Nat)
    (C D : List Nat → Prop) : Prop :=
  ∀ xs : List Nat, SumNat2014 xs = L →
    (C xs ↔ D xs)

end HullLattice2113

open Classical

section HullComplete2117

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2117" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

end HullComplete2117

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

section HullAtoms2119

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2119" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

end HullAtoms2119

open Classical

section HullCoatoms2123

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2123" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

end HullCoatoms2123

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

section HullSpatial2127

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2127" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

end HullSpatial2127

open Classical

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

section HullDimension2135

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2135" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

/-- **A cover:** a closed set strictly
    below another closed set with no
    closed set strictly between. -/
def Cover2135 (L : Nat)
    (C D : List Nat → Prop) : Prop :=
  Closed2113 L C ∧ Closed2113 L D ∧
    Sub2113 L C D ∧ ¬ Eq2113 L C D ∧
    ∀ E : List Nat → Prop,
      Closed2113 L E → Sub2113 L C E →
      Sub2113 L E D →
      Eq2113 L E C ∨ Eq2113 L E D

end HullDimension2135

open Classical

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

section HullChains2141

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2141" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

/-- **A cover chain:** `n` covers in
    a row from `C` to `D`, with
    length zero allowed up to equality
    at the total length.  The smaller
    end of a length-zero chain is
    named closed, since equality at
    the total length does not transport
    closedness. -/
inductive Reach2141 (L : Nat) :
    Nat → (List Nat → Prop) →
      (List Nat → Prop) → Prop where
  | refl {C D : List Nat → Prop} :
      Closed2113 L C → Eq2113 L C D →
      Reach2141 L 0 C D
  | step {n : Nat}
      {C D E : List Nat → Prop} :
      Cover2135 L C D →
      Reach2141 L n D E →
      Reach2141 L (n + 1) C E

end HullChains2141

open Classical

open Classical

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

section HullIntervals2147

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2147" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

/-- **Strict containment** of closed
    sets. -/
def StrictSub2147 (L : Nat)
    (C D : List Nat → Prop) : Prop :=
  Closed2113 L C ∧ Closed2113 L D ∧
    Sub2113 L C D ∧ ¬ Eq2113 L C D

/-- **A strict chain:** `n` strict
    containments in a row, with length
    zero allowed up to equality at the
    total length. -/
inductive StrictReach2147 (L : Nat) :
    Nat → (List Nat → Prop) →
      (List Nat → Prop) → Prop where
  | refl {C D : List Nat → Prop} :
      Closed2113 L C → Eq2113 L C D →
      StrictReach2147 L 0 C D
  | step {n : Nat}
      {C D E : List Nat → Prop} :
      StrictSub2147 L C D →
      StrictReach2147 L n D E →
      StrictReach2147 L (n + 1) C E

end HullIntervals2147

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

open Classical in

open Classical in

open Classical in

open Classical in

open Classical in

open Classical in

open Classical in

open Classical in

open Classical in

open Classical in

open Classical

section IntervalComplements2157

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2157" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

end IntervalComplements2157

open Classical

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

section IntervalBoolean2174

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2174" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

end IntervalBoolean2174

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

open Classical in

open Classical in

open Classical

section IntervalImplDiff2182

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2182" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

end IntervalImplDiff2182

open Classical

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}


variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

open Classical in

open Classical in

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}


open Classical

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

open Classical

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}


variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature PubKey PrivKey}
  {codec : Codec Msg Signature}

section IntervalEquivTrans2189

variable {Msg Signature PubKey PrivKey :
    Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label} {Sig : Val → Ty}
  {f : String → Label} {τ' : Ty}
  {c : CTAChoice (lioModel cs codec)}
  {hCorrect : CryptoCorrect cs}
  {rc0 rc1 : RealCfg Msg PubKey PrivKey}

local notation "Vtx2189" =>
  (RealCfg Msg PubKey PrivKey ×
    RealCfg Msg PubKey PrivKey)

end IntervalEquivTrans2189

open Classical

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}


variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  (cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey)
  (codec : Codec Msg Signature)
  (A : CTAAdversary (lioModel cs codec))
  (P0 : Keystore PubKey PrivKey)
  (ps : List String) (j : Nat)

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}


/-- Pairwise equal-length secret
    plaintexts: the ≍ clause CPA
    security spends. -/
inductive EqualLen2216
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey) :
    List Msg → List Msg → Prop where
  | nil : EqualLen2216 cs [] []
  | cons {a0 a1 : Msg} {L0 L1 : List Msg} :
      cs.len a0 = cs.len a1 →
      EqualLen2216 cs L0 L1 →
      EqualLen2216 cs (a0 :: L0) (a1 :: L1)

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

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}


/-- One arising secret put:
    label, value, key, version. -/
abbrev PutSpec2226 :=
  Label × Val × Val × Nat


/-- The interaction history of a
    fixed list of arising serialize
    puts under keystore `P`. -/
def arisingPuts2226
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature)
    (P : Keystore PubKey PrivKey) :
    List PutSpec2226 →
      Dist (List (RealInt Msg))
  | [] => Dist.pure []
  | (l, v, k, n) :: rest =>
      Dist.bind
        (serialize cs codec P l v k n)
        fun c =>
          Dist.bind
            (arisingPuts2226 cs codec P rest)
            fun R =>
              Dist.pure
                (RealInt.putBits c l k :: R)

/-- Common context from the put
    skeleton: labels and keys are
    common, ciphertexts vary. -/
def ctx2226
    (skel : List (Label × Val)) :
    List Msg → List (RealInt Msg) :=
  fun cs' =>
    (skel.zip cs').map fun x =>
      RealInt.putBits x.2 x.1.1 x.1.2

/-- Secret plaintext of a put:
    bundled encoded payload, no
    signatures. -/
def payload2226
    (codec : Codec Msg Signature)
    (s : PutSpec2226) : Msg :=
  codec.bundle
    (codec.encode (s.2.1, s.2.2.1, s.2.2.2))
    []

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}


/-- Encrypt a list of payloads, each
    under the same list of category
    keys (nested layers). -/
def encLayersList2228
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (keys : List (PubKey × PrivKey)) :
    List Msg → Dist (List Msg)
  | [] => Dist.pure []
  | m :: ms =>
      Dist.bind (encLayers cs keys m)
        fun c =>
          Dist.bind
            (encLayersList2228 cs keys ms)
            fun cs' => Dist.pure (c :: cs')

/-- Sample `d` category key pairs
    by `gen` at parameter `n`. -/
def genKeys2228
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey) :
    Nat → Nat →
      Dist (List (PubKey × PrivKey))
  | 0, _ => Dist.pure []
  | d + 1, n =>
      Dist.bind (cs.gen n) fun k =>
        Dist.bind (genKeys2228 cs d n)
          fun ks => Dist.pure (k :: ks)

/-- **Multi-category template**:
    `d` gen-sampled category keys,
    secret plaintexts encrypted
    under all of them (nested),
    common context. -/
def MultiFamily2228
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (ctx : List Msg →
      List (RealInt Msg))
    (d : Nat) (L : List Msg) :
    Nat → Dist (List (RealInt Msg)) :=
  fun n =>
    Dist.bind (genKeys2228 cs d n)
      fun keys =>
        Dist.bind
          (encLayersList2228 cs keys L)
          fun cs' => Dist.pure (ctx cs')

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  (cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey)
  (codec : Codec Msg Signature)
  (A : CTAAdversary (lioModel cs codec))
  (P0 : Keystore PubKey PrivKey)
  (ps : List String) (j : Nat)

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  (cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey)
  (codec : Codec Msg Signature)
  (A : CTAAdversary (lioModel cs codec))
  (P0 : Keystore PubKey PrivKey)
  (ps : List String) (j : Nat)

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  (cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey)
  (codec : Codec Msg Signature)
  (A : CTAAdversary (lioModel cs codec))
  (P0 : Keystore PubKey PrivKey)
  (ps : List String) (j : Nat)

/-- Context agreement: the inductive mirror of `ECtx`
    with `TypedAgree` side terms, from hole type to
    whole type. -/
inductive CtxAgree2236 (Γ : List Ty) :
    ECtx → ECtx → Ty → Ty → Term → Term → Prop where
  | hole {τ : Ty} {r r' : Term} :
      CtxAgree2236 Γ .hole .hole τ τ r r'
  | appL {r r' : Term} {E E' : ECtx} {t2 t2' : Term} {τ1 τ2 : Ty}
      (hE : CtxAgree2236 Γ E E' τh (.fn τ1 τ2) r r')
      (h2 : TypedAgree Γ t2 t2' τ1) :
      CtxAgree2236 Γ (.appL E t2) (.appL E' t2') τh τ2 r r'
  | appR {r r' : Term} {v v' : Term} {E E' : ECtx} {τ1 τ2 : Ty}
      (h1 : TypedAgree Γ v v' (.fn τ1 τ2))
      (hE : CtxAgree2236 Γ E E' τh τ1 r r') :
      CtxAgree2236 Γ (.appR v E) (.appR v' E') τh τ2 r r'
  | ifC {r r' : Term} {E E' : ECtx} {t2 t3 t2' t3' : Term} {τ : Ty}
      (hE : CtxAgree2236 Γ E E' τh .bool r r')
      (h2 : TypedAgree Γ t2 t2' τ)
      (h3 : TypedAgree Γ t3 t3' τ) :
      CtxAgree2236 Γ (.ifC E t2 t3) (.ifC E' t2' t3') τh τ r r'
  | bindL {r r' : Term} {E E' : ECtx} {t2 t2' : Term} {τ1 τ2 : Ty}
      (hE : CtxAgree2236 Γ E E' τh (.lio τ1) r r')
      (h2 : TypedAgree Γ t2 t2' (.fn τ1 (.lio τ2))) :
      CtxAgree2236 Γ (.bindL E t2) (.bindL E' t2') τh (.lio τ2) r r'
  | labelL {r r' : Term} {E E' : ECtx} {t2 t2' : Term} {τ : Ty}
      (hE : CtxAgree2236 Γ E E' τh .label r r')
      (h2 : TypedAgree Γ t2 t2' τ) :
      CtxAgree2236 Γ (.labelL E t2) (.labelL E' t2') τh (.lio (.labeled τ)) r r'
  | labelR {r r' : Term} {v v' : Term} {E E' : ECtx} {τ : Ty}
      (h1 : TypedAgree Γ v v' .label)
      (hE : CtxAgree2236 Γ E E' τh τ r r') :
      CtxAgree2236 Γ (.labelR v E) (.labelR v' E') τh (.lio (.labeled τ)) r r'
  | labelOfC {r r' : Term} {E E' : ECtx} {τ : Ty}
      (hE : CtxAgree2236 Γ E E' τh (.labeled τ) r r') :
      CtxAgree2236 Γ (.labelOfC E) (.labelOfC E') τh (.lio .label) r r'
  | unlabelC {r r' : Term} {E E' : ECtx} {τ : Ty}
      (hE : CtxAgree2236 Γ E E' τh (.labeled τ) r r') :
      CtxAgree2236 Γ (.unlabelC E) (.unlabelC E') τh (.lio τ) r r'
  | lowerClearanceC {r r' : Term} {E E' : ECtx}
      (hE : CtxAgree2236 Γ E E' τh .label r r') :
      CtxAgree2236 Γ (.lowerClearanceC E) (.lowerClearanceC E') τh (.lio .unit) r r'
  | toLabeledL {r r' : Term} {E E' : ECtx} {t2 t2' : Term} {τ : Ty}
      (hE : CtxAgree2236 Γ E E' τh .label r r')
      (h2 : TypedAgree Γ t2 t2' (.lio τ)) (hg : Ground τ) :
      CtxAgree2236 Γ (.toLabeledL E t2) (.toLabeledL E' t2') τh
        (.lio (.labeled τ)) r r'
  | compC {r r' : Term} {l1 l3 l2 : Label} {E E' : ECtx} {τ : Ty}
      (hE : CtxAgree2236 Γ E E' τh (.lio τ) r r') (hg : Ground τ)
      (h1 : labelLe l1 l2) (h2 : labelLe l2 l3) :
      CtxAgree2236 Γ (.compC l1 l3 l2 E) (.compC l1 l3 l2 E') τh
        (.lio (.labeled τ)) r r'
  | storeL {r r' : Term} {E E' : ECtx} {t2 t2' : Term} {τ : Ty}
      (hE : CtxAgree2236 Γ E E' τh .str r r')
      (hk : ∃ s : String, plug E r = .val (.str s))
      (hk' : ∃ s : String, plug E' r' = .val (.str s))
      (h2 : TypedAgree Γ t2 t2' (.labeled τ)) :
      CtxAgree2236 Γ (.storeL E t2) (.storeL E' t2') τh (.lio .unit) r r'
  | storeR {r r' : Term} {v v' : Term} {E E' : ECtx} {τ : Ty}
      (h1 : ∃ s : String, v = .val (.str s))
      (h1' : ∃ s : String, v' = .val (.str s))
      (hE : CtxAgree2236 Γ E E' τh (.labeled τ) r r') :
      CtxAgree2236 Γ (.storeR v E) (.storeR v' E') τh (.lio .unit) r r'
  | fetchL {r r' : Term} {E E' : ECtx} {t2 t2' : Term} {τ : Ty}
      (hE : CtxAgree2236 Γ E E' τh .str r r')
      (hk : ∃ s : String, plug E r = .val (.str s))
      (hk' : ∃ s : String, plug E' r' = .val (.str s))
      (h2 : TypedAgree Γ t2 t2' (.labeled τ)) :
      CtxAgree2236 Γ (.fetchL E t2) (.fetchL E' t2') τh (.lio (.labeled τ)) r r'
  | fetchR {r r' : Term} {v v' : Term} {E E' : ECtx} {τ : Ty}
      (h1 : ∃ s : String, v = .val (.str s))
      (h1' : ∃ s : String, v' = .val (.str s))
      (hE : CtxAgree2236 Γ E E' τh (.labeled τ) r r') :
      CtxAgree2236 Γ (.fetchR v E) (.fetchR v' E') τh (.lio (.labeled τ)) r r'
  | joinL {r r' : Term} {E E' : ECtx} {t2 t2' : Term}
      (hE : CtxAgree2236 Γ E E' τh .label r r')
      (h2 : TypedAgree Γ t2 t2' .label) :
      CtxAgree2236 Γ (.joinL E t2) (.joinL E' t2') τh .label r r'
  | joinR {r r' : Term} {v v' : Term} {E E' : ECtx}
      (h1 : TypedAgree Γ v v' .label)
      (hE : CtxAgree2236 Γ E E' τh .label r r') :
      CtxAgree2236 Γ (.joinR v E) (.joinR v' E') τh .label r r'
  | meetL {r r' : Term} {E E' : ECtx} {t2 t2' : Term}
      (hE : CtxAgree2236 Γ E E' τh .label r r')
      (h2 : TypedAgree Γ t2 t2' .label) :
      CtxAgree2236 Γ (.meetL E t2) (.meetL E' t2') τh .label r r'
  | meetR {r r' : Term} {v v' : Term} {E E' : ECtx}
      (h1 : TypedAgree Γ v v' .label)
      (hE : CtxAgree2236 Γ E E' τh .label r r') :
      CtxAgree2236 Γ (.meetR v E) (.meetR v' E') τh .label r r'

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  (cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey)
  (codec : Codec Msg Signature)
  (A : CTAAdversary (lioModel cs codec))
  (P0 : Keystore PubKey PrivKey)
  (ps : List String) (j : Nat)

/-- The joint arising distribution at hybrid
    index `i`: §2231's arising history
    sampling, retaining the guesser sampled
    with the choice. -/
def JointHist2235 (n i : Nat) :
    Dist ((List (RealInt Msg) → Dist Bool) ×
      List (RealInt Msg)) :=
  let M := lioModel cs codec
  if i = 0 then
    Dist.bind (M.genKeystore ps n) fun P' =>
    Dist.bind (A (M.pub (M.combine P0 P')))
      fun (t, v0, _v1, S, A2) =>
    Dist.bind (M.step (M.combine P0 P')
      (M.startLabel (M.combine P0 P'))
      (M.authorityOf P0) (M.applyTerm t v0) S j)
      fun D0 =>
    Dist.bind D0 fun R => Dist.pure (A2, R)
  else
    Dist.bind (M.genKeystore ps n) fun P' =>
    Dist.bind (A (M.pub (M.combine P0 P')))
      fun (t, v0, v1, S, A2) =>
    Dist.bind (M.step (M.combine P0 P')
      (M.startLabel (M.combine P0 P'))
      (M.authorityOf P0) (M.applyTerm t v0) S j)
      fun D0 =>
    Dist.bind (M.step (M.combine P0 P')
      (M.startLabel (M.combine P0 P'))
      (M.authorityOf P0) (M.applyTerm t v1) S j)
      fun D1 =>
    Dist.bind (hybridStepDist cs
        (M.combine P0 P') (M.authorityOf P0)
        D0 D1 i)
      fun R => Dist.pure (A2, R)

/-- The evaluation test: run the sampled
    guesser on the sampled history. -/
def guessTest2235 :
    (List (RealInt Msg) → Dist Bool) ×
      List (RealInt Msg) → Dist Bool :=
  fun p => p.1 p.2

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- Constructor compat of events: the exact shape
    agreement paired direct steps at low-equivalent
    redexes can have. Fetch outcomes `got`/`nothing`
    are interchangeable (store hit vs miss). -/
inductive EvCompat2239 : Event → Event → Prop
  | skip : EvCompat2239 .skip .skip
  | put {v v' : Val} {l l' : Label} {k k' : Val} :
      EvCompat2239 (.put v l k) (.put v' l' k')
  | gotGot {v v' : Val} {l l' : Label} {k k' : Val} :
      EvCompat2239 (.got v l k) (.got v' l' k')
  | gotNothing {v : Val} {l : Label} {k k' : Val} :
      EvCompat2239 (.got v l k) (.nothing k')
  | nothingGot {v : Val} {l : Label} {k k' : Val} :
      EvCompat2239 (.nothing k) (.got v l k')
  | nothing {k k' : Val} :
      EvCompat2239 (.nothing k) (.nothing k')

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- **Coupling** of `d0` and `d1`: a
    joint distribution `C` whose
    marginals agree with `d0`, `d1` on
    every `Frac`-valued test.  The
    strong form is what step
    preservation spends: the test at a
    step is itself an expected value. -/
def Coupling2245 {α β : Type}
    (d0 : Dist α) (d1 : Dist β)
    (C : Dist (α × β)) : Prop :=
  (∀ f : α → Frac,
    Frac.sum (C.map fun (q, w) =>
        Frac.mul w (f q.1)) ≈
      Frac.sum (d0.map fun (a, w) =>
        Frac.mul w (f a))) ∧
  (∀ g : β → Frac,
    Frac.sum (C.map fun (q, w) =>
        Frac.mul w (g q.2)) ≈
      Frac.sum (d1.map fun (b, w) =>
        Frac.mul w (g b)))

/-- **Bad mass** of a coupling for a
    relation `R`: the probability the
    coupled pair is not `R`-related.
    Lemma 8's failure probability. -/
def badMass2245 {α β : Type}
    (C : Dist (α × β))
    (R : α → β → Bool) : Frac :=
  Dist.prob C (fun q => !R q.1 q.2)

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- One step of a run, presented for
    the slot induction: a common
    deterministic history extension,
    or a secret put encrypted under
    the run's public key, then a
    common extension using the
    ciphertext. -/
inductive Step2248 (Msg : Type) where
  | common2248 :
      (List (RealInt Msg) →
        List (RealInt Msg)) →
      Step2248 Msg
  | secret2248 : Msg →
      (Msg → List (RealInt Msg) →
        List (RealInt Msg)) →
      Step2248 Msg

/-- One step of a layered run:
    common extension, or a secret
    put layered over a key list. -/
inductive StepL2248
    (Msg PubKey PrivKey : Type) where
  | common2248 :
      (List (RealInt Msg) →
        List (RealInt Msg)) →
      StepL2248 Msg PubKey PrivKey
  | secret2248 :
      List (PubKey × PrivKey) → Msg →
      (Msg → List (RealInt Msg) →
        List (RealInt Msg)) →
      StepL2248 Msg PubKey PrivKey

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- The head case of `realStepFn`'s
    redex match. -/
inductive Case2252 where
  | stuck : Case2252
  | store : Case2252
  | fetch : Case2252
  | pure : Case2252
  deriving DecidableEq

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label}

variable [DecidableEq Msg]

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- Reachability from a seed configuration under
    real steps (support outcomes). -/
inductive ReachFrom2258
    {Msg Signature PubKey PrivKey : Type}
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey)
    (codec : Codec Msg Signature) (ell : Label)
    (rc0 : RealCfg Msg PubKey PrivKey) :
    RealCfg Msg PubKey PrivKey → Prop
  | refl : ReachFrom2258 cs codec ell rc0 rc0
  | step {rc rc' : RealCfg Msg PubKey PrivKey}
      (h : ReachFrom2258 cs codec ell rc0 rc)
      (hmem : rc' ∈ (realStepFn cs codec ell
        rc).map Prod.fst) :
      ReachFrom2258 cs codec ell rc0 rc'

/-- **First-order terms**: no `var`/`lam`/`app`/
    `fix`/`bind` — no substitution, no recursion,
    no higher-order sequencing. Every redex form
    strictly decreases `weight2258`. -/
inductive FirstOrder2258 : Term → Prop
  | val {v : Val} : FirstOrder2258 (.val v)
  | if_ {t1 t2 t3 : Term}
      (h1 : FirstOrder2258 t1)
      (h2 : FirstOrder2258 t2)
      (h3 : FirstOrder2258 t3) :
      FirstOrder2258 (.if_ t1 t2 t3)
  | ret {t : Term} (h : FirstOrder2258 t) :
      FirstOrder2258 (.ret t)
  | done {t : Term} (h : FirstOrder2258 t) :
      FirstOrder2258 (.done t)
  | label {t1 t2 : Term}
      (h1 : FirstOrder2258 t1)
      (h2 : FirstOrder2258 t2) :
      FirstOrder2258 (.label t1 t2)
  | labelOf {t : Term} (h : FirstOrder2258 t) :
      FirstOrder2258 (.labelOf t)
  | unlabel {t : Term} (h : FirstOrder2258 t) :
      FirstOrder2258 (.unlabel t)
  | getLabel : FirstOrder2258 .getLabel
  | getClearance : FirstOrder2258 .getClearance
  | lowerClearance {t : Term}
      (h : FirstOrder2258 t) :
      FirstOrder2258 (.lowerClearance t)
  | toLabeled {t1 t2 : Term}
      (h1 : FirstOrder2258 t1)
      (h2 : FirstOrder2258 t2) :
      FirstOrder2258 (.toLabeled t1 t2)
  | comp {l1 l3 l2 : Label} {t : Term}
      (h : FirstOrder2258 t) :
      FirstOrder2258 (.comp l1 l3 l2 t)
  | store {t1 t2 : Term}
      (h1 : FirstOrder2258 t1)
      (h2 : FirstOrder2258 t2) :
      FirstOrder2258 (.store t1 t2)
  | fetch {t1 t2 : Term}
      (h1 : FirstOrder2258 t1)
      (h2 : FirstOrder2258 t2) :
      FirstOrder2258 (.fetch t1 t2)
  | labLit {l : Label} : FirstOrder2258 (.labLit l)
  | joinOp {t1 t2 : Term}
      (h1 : FirstOrder2258 t1)
      (h2 : FirstOrder2258 t2) :
      FirstOrder2258 (.joinOp t1 t2)
  | meetOp {t1 t2 : Term}
      (h1 : FirstOrder2258 t1)
      (h2 : FirstOrder2258 t2) :
      FirstOrder2258 (.meetOp t1 t2)

variable {Msg Signature PubKey PrivKey : Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}
  {ell : Label}

variable [DecidableEq Msg]

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- Per-step dispatch case. -/
inductive Case2268 (Msg PubKey : Type) where
  | skip : Case2268 Msg PubKey
  | read : Msg → Label → Val →
      Case2268 Msg PubKey
  | secret : PubKey → Msg → Label → Val →
      Case2268 Msg PubKey

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- A mixed schedule step: a common
    step whose function depends only
    on the common datum, or a secret
    step (plaintext from the side
    datum, context from the common
    datum, supplied separately). -/
inductive Mix2269 (α Msg : Type) where
  | common2269 :
      (α → List (RealInt Msg) →
        List (RealInt Msg)) →
      Mix2269 α Msg
  | secret2269 : Mix2269 α Msg

variable {Msg Signature PubKey PrivKey : Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- Per-step dispatch case with an
    arbitrary secret slot
    distribution.  §2268's
    `Case2268.secret pk m l k` is
    `secret (cs.enc pk m) l k`;
    layered `serialize` is
    `secret (serialize …) l k`. -/
inductive CaseL2270 (Msg : Type) where
  | skip : CaseL2270 Msg
  | read : Msg → Label → Val →
      CaseL2270 Msg
  | secret : Dist Msg → Label → Val →
      CaseL2270 Msg

variable {Msg Signature PubKey PrivKey : Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- Per-step dispatch case: `idle`
    leaves the history unchanged
    (fetch/pure/stuck/guard-failed
    store), `skip` is the low-step
    observable, `put` is a store
    put with an arbitrary slot
    distribution at any label. -/
inductive Case2273 (Msg : Type) where
  | idle : Case2273 Msg
  | skip : Case2273 Msg
  | put : Dist Msg → Label → Val →
      Case2273 Msg

/-- Dispatch kind, forgetting the
    slot distribution and key. -/
inductive Kind2273 where
  | idle : Kind2273
  | skip : Kind2273
  | put : Label → Kind2273
  deriving DecidableEq

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- One step of a layered run: a
    common deterministic extension,
    or a secret put whose ciphertext
    is sampled from an arbitrary
    slot distribution — layered
    encryption over several
    confidentiality clauses
    included — then a common
    extension using the ciphertext.
    Generalizes `Step2248`, whose
    secret step is a single-key
    encryption. -/
inductive LayerStep2275 (Msg : Type)
    where
  | common2275 :
      (List (RealInt Msg) →
        List (RealInt Msg)) →
      LayerStep2275 Msg
  | secret2275 : Dist Msg →
      (Msg → List (RealInt Msg) →
        List (RealInt Msg)) →
      LayerStep2275 Msg

variable {Msg Signature PubKey PrivKey : Type}
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- Configuration dispatch case:
    §2273's derived dispatch with
    the redex data retained. -/
inductive CfgCase2274 where
  | store : ECtx → Val → Val → Label →
      CfgCase2274
  | fetch : ECtx → Val → Val → Label →
      CfgCase2274
  | other : ECtx → Term → CfgCase2274
  | none : CfgCase2274

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- **Scheme genuineness**: `gen` and
    `enc` return genuine distributions
    (total weight at most `1`).  The
    paper's ppt scheme discipline,
    made explicit. -/
def SchemeGenuine2279
    (cs : Cryptosystem Msg Msg Signature
      PubKey PrivKey) : Prop :=
  (∀ n,
    Dist.totalWeight (cs.gen n) ≤
      Frac.one) ∧
  ∀ pk m,
    Dist.totalWeight (cs.enc pk m) ≤
      Frac.one

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- **Two-keystore put-history
    agreement**: schedules agree,
    store presence and stored labels
    agree, and stored ciphertexts
    serialize low-equivalent values
    under *each side's own*
    keystore.  `PutHistAgree` is the
    diagonal case `P0 = P1`. -/
def PutHistAgree2288
    (P0 P1 : Keystore PubKey PrivKey)
    (ell : Label)
    (R0 R1 : List (RealInt Msg)) : Prop :=
  traceSkel ell R0 = traceSkel ell R1 ∧
    ∀ (k : Val),
      (realStoreOf R0 k = none ↔
        realStoreOf R1 k = none) ∧
        ∀ (c0 c1 : Msg) (l0 l1 : Label),
          realStoreOf R0 k = some (c0, l0) →
            realStoreOf R1 k =
              some (c1, l1) →
              l0 = l1 ∧
                ∃ v0 v1 n,
                  valLowEquivC ell
                      (v0.labeled l0)
                      (v1.labeled l1) ∧
                    c0 ∈ List.map Prod.fst
                      (serialize cs codec P0
                        l0 v0 k n) ∧
                    c1 ∈ List.map Prod.fst
                      (serialize cs codec P1
                        l1 v1 k n)

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- **Two-keystore aligned
    configurations**: `AlignedRealCfg`
    with each side pinned to its own
    keystore and put-history agreement
    at the two keystores. -/
def AlignedTwoKey2290
    (P0 P1 : Keystore PubKey PrivKey)
    (ell : Label)
    (a b : RealCfg Msg PubKey PrivKey) :
    Prop :=
  cfgLowEquiv ell a.cfg b.cfg ∧
  (∀ R0 ∈ a.inters.map Prod.fst,
    ∀ R1 ∈ b.inters.map Prod.fst,
      PutHistAgree2288 (cs := cs)
        (codec := codec) P0 P1 ell
        R0 R1) ∧
  a.versions = b.versions ∧
  a.keystore = P0 ∧ b.keystore = P1

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- **Two-keystore boundary
    invariant**: aligned, or post-reset
    after a high excursion with
    two-keystore put-history agreement
    and each side pinned to its own
    keystore. -/
inductive BoundaryTwoKey2291
    (P0 P1 : Keystore PubKey PrivKey)
    (ell : Label)
    (rc0 rc1 : RealCfg Msg PubKey
      PrivKey) : Prop
  | aligned
      (hA : AlignedTwoKey2290 (cs := cs)
        (codec := codec) P0 P1 ell rc0
        rc1)
      (hLow : labelLeDec rc0.cfg.lcur
        ell = true)
      (hP0 : PathClean rc0.cfg.term)
      (hP1 : PathClean rc1.cfg.term) :
      BoundaryTwoKey2291 P0 P1 ell rc0
        rc1
  | postReset {l1 l3 l2 : Label}
      {E0 E1 : ECtx} {w0 w1 : Val}
      (hT0 : rc0.cfg = ⟨l1, l3,
        plug E0 (.label (.labLit l2)
          (.val w0))⟩)
      (hT1 : rc1.cfg = ⟨l1, l3,
        plug E1 (.label (.labLit l2)
          (.val w1))⟩)
      (hOk0 : E0.ok = true)
      (hOk1 : E1.ok = true)
      (hCtx : ctxLowEquivC ell E0 E1)
      (hType : valType w0 = valType w1)
      (h2high : ¬ confLe l2.C ell.C)
      (hLow1 : labelLeDec l1 ell = true)
      (hPut : ∀ R0 ∈ rc0.inters.map
          Prod.fst,
        ∀ R1 ∈ rc1.inters.map Prod.fst,
          PutHistAgree2288 (cs := cs)
            (codec := codec) P0 P1 ell
            R0 R1)
      (hVer : rc0.versions = rc1.versions)
      (hKs0 : rc0.keystore = P0)
      (hKs1 : rc1.keystore = P1)
      (hP0 : PathClean rc0.cfg.term)
      (hP1 : PathClean rc1.cfg.term) :
      BoundaryTwoKey2291 P0 P1 ell rc0
        rc1

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- Equality relation as a `Bool`
    (classical: joint pairs contain
    guesser functions). -/
noncomputable def eqRel2294 {α : Type}
    (a b : α) : Bool :=
  @decide (a = b)
    (Classical.propDecidable (a = b))

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- **Multi-principal joint template**:
    §2228's multi-category family
    (`d + 1` gen-sampled category
    keys, nested encryption, common
    context) with a fixed guesser
    adjoined.  Generalizes the
    template side of §2294 beyond
    the single public key of
    `JointGen2241`; guesser, context
    and plaintext list are fixed. -/
def JointMulti2295
    (g : List (RealInt Msg) → Dist Bool)
    (ctx : List Msg → List (RealInt Msg))
    (d : Nat) (L : List Msg) :
    Nat → Dist ((List (RealInt Msg) →
        Dist Bool) × List (RealInt Msg)) :=
  fun n =>
    Dist.bind
      (MultiFamily2228 cs ctx (d + 1) L n)
      fun R => Dist.pure (g, R)

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- **Arising common sample** at
    general `ps`: fresh keystore for
    `ps` at security parameter `n`,
    then the adversary's choice from
    the public keys of the combined
    keystore.  The sample is
    `n`-dependent, where
    `Presentation2297`'s common
    distribution is fixed. -/
def ArisingCommon2297
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) (n : Nat) :
    Dist (Keystore PubKey PrivKey ×
      CTAChoice (lioModel cs codec)) :=
  Dist.bind
    ((lioModel cs codec).genKeystore
      ps n) fun P' =>
    Dist.bind
      (A ((lioModel cs codec).pub
        ((lioModel cs codec).combine
          P0 P'))) fun c =>
    Dist.pure (P', c)

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- Schedule context: skeleton puts
    (labels and keys common,
    ciphertexts from slots). -/
def scheduleCtx2300 {α : Type}
    (specs0 : α → List PutSpec2226) :
    α → List Msg → List (RealInt Msg) :=
  fun x => ctx2226
    ((specs0 x).map fun s => (s.1, s.2.2.1))

/-- Schedule slot plaintexts: bundled
    payloads of the side's put specs. -/
def schedulePlain2300 {α : Type}
    (specs : α → List PutSpec2226) :
    α → List Msg :=
  fun x => (specs x).map (payload2226 codec)

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- Arising joint kernel at a sample:
    arising puts under the sample
    keystore, sample guesser
    adjoined. -/
def arisingKernel2301 {α : Type}
    (G : α →
      List (RealInt Msg) → Dist Bool)
    (P : α → Keystore PubKey PrivKey)
    (specs : α → List PutSpec2226)
    (x : α) :
    Dist ((List (RealInt Msg) →
        Dist Bool) ×
      List (RealInt Msg)) :=
  Dist.bind
    (arisingPuts2226 cs codec (P x)
      (specs x))
    fun R => Dist.pure (G x, R)

/-- Slot plaintext specs for the four
    boundary slots: first pair
    `0, 1`, last pair `2, 3`. -/
def pairSpecs2301 {α : Type}
    (s0 s1 s2 s3 :
      α → List PutSpec2226) :
    Nat → α → List PutSpec2226
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | _ => s3

/-- Slot context specs: context is
    the first side's skeleton in each
    pair, as in
    `scheduleTemplate2300`. -/
def pairCtxSpecs2301 {α : Type}
    (s0 s2 : α → List PutSpec2226) :
    Nat → α → List PutSpec2226
  | 0 => s0
  | 1 => s0
  | _ => s2

/-- Per-sample schedule template
    kernel at a boundary slot: fresh
    category keys inside
    `JointMulti2295`, sample guesser,
    schedule context and plaintexts.
    Coupling to it must share sample
    randomness per the obstruction;
    supply is §2300's. -/
def pairTemplateKernel2301 {α : Type}
    (G : α →
      List (RealInt Msg) → Dist Bool)
    (s0 s1 s2 s3 :
      α → List PutSpec2226)
    (d k n : Nat) (x : α) :
    Dist ((List (RealInt Msg) →
        Dist Bool) ×
      List (RealInt Msg)) :=
  JointMulti2295 (cs := cs) (G x)
    (scheduleCtx2300
      (pairCtxSpecs2301 s0 s2 k) x)
    d
    (schedulePlain2300 (codec := codec)
      (pairSpecs2301 s0 s1 s2 s3 k) x)
    n

section PairAssembly2301

variable
  {A : CTAAdversary (lioModel cs codec)}
  {P0 : Keystore PubKey PrivKey}
  {ps : List String} {j : Nat}
  {α : Type} {X : Nat → Dist α}
  (hX : ∀ n,
    Dist.totalWeight (X n) ≈ Frac.one)
  {G : α →
    List (RealInt Msg) → Dist Bool}
  {s0 s1 s2 s3 :
    α → List PutSpec2226}
  {d sA sB : Nat}
  (dummy : Msg)
  (hCPA : CPA_secure cs)
  (hcs : SchemeGenuine2279 cs)
  (hEncEq : ∀ (pk : PubKey) (m : Msg),
    Dist.totalWeight (cs.enc pk m) ≈
      Frac.one)
  (hUniformA : ∀ x,
    (schedulePlain2300 (codec := codec)
        s0 x).length = sA ∧
    (schedulePlain2300 (codec := codec)
        s1 x).length = sA ∧
    ∀ k, ((schedulePlain2300
          (codec := codec) s0 x).map
        cs.len).get? k =
      ((schedulePlain2300
          (codec := codec) s1 x).map
        cs.len).get? k)
  (hUniformB : ∀ x,
    (schedulePlain2300 (codec := codec)
        s2 x).length = sB ∧
    (schedulePlain2300 (codec := codec)
        s3 x).length = sB ∧
    ∀ k, ((schedulePlain2300
          (codec := codec) s2 x).map
        cs.len).get? k =
      ((schedulePlain2300
          (codec := codec) s3 x).map
        cs.len).get? k)
  (hGenuine : ∀ x R,
    Dist.totalWeight (G x R) ≤ Frac.one)
  {F : Nat → Nat → α →
    Dist ((List (RealInt Msg) →
        Dist Bool) ×
      List (RealInt Msg))}
  (hFact0 : ∀ n,
    JointHist2235 cs codec A P0 ps j n 0 =
      Dist.bind (X n) (F 0 n))
  (hFact1 : ∀ n,
    JointHist2235 cs codec A P0 ps j n 1 =
      Dist.bind (X n) (F 1 n))
  (hFact2 : ∀ n,
    JointHist2235 cs codec A P0 ps j n
        (hybridCount cs codec A P0 ps
          j n - 1) =
      Dist.bind (X n) (F 2 n))
  (hFact3 : ∀ n,
    JointHist2235 cs codec A P0 ps j n
        (hybridCount cs codec A P0 ps
          j n - 1 + 1) =
      Dist.bind (X n) (F 3 n))
  {C : Nat → Nat → α →
    Dist (((List (RealInt Msg) →
        Dist Bool) ×
        List (RealInt Msg)) ×
      ((List (RealInt Msg) →
        Dist Bool) ×
        List (RealInt Msg)))}
  {ε : Nat → Nat → Frac}
  (hC : ∀ k n x, x ∈ (X n).map Prod.fst →
    Coupling2245 (F k n x)
      (pairTemplateKernel2301 (cs := cs)
        (codec := codec) G s0 s1 s2 s3
        d k n x)
      (C k n x))
  (hbad : ∀ k n x,
    x ∈ (X n).map Prod.fst →
    badMass2245 (C k n x) eqRel2294 ≤
      ε k n)
  (hW : ∀ k n x, x ∈ (X n).map Prod.fst →
    ∀ q ∈ (C k n x).map Prod.fst,
      Dist.totalWeight
          (guessTest2235 q.1) ≤
        Frac.one ∧
      Dist.totalWeight
          (guessTest2235 q.2) ≤
        Frac.one)
  (hε : ∀ k, Negligible (ε k))

end PairAssembly2301

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- **Per-sample arising kernel** at
    hybrid index `i`: the real step
    distribution (index `0`) or the
    hybrid step distribution, at the
    sample's combined keystore and
    choice, sample guesser adjoined. -/
def arisingKernelIdx2302
    (P0 : Keystore PubKey PrivKey)
    (j i : Nat) :
    Keystore PubKey PrivKey ×
      CTAChoice (lioModel cs codec) →
    Dist ((List (RealInt Msg) →
        Dist Bool) ×
      List (RealInt Msg)) :=
  fun (P', t, v0, v1, S, A2) =>
    if i = 0 then
      Dist.bind
        ((lioModel cs codec).step
          ((lioModel cs codec).combine
            P0 P')
          ((lioModel cs codec).startLabel
            ((lioModel cs codec).combine
              P0 P'))
          ((lioModel cs codec).authorityOf
            P0)
          ((lioModel cs codec).applyTerm
            t v0) S j)
        fun D0 =>
        Dist.bind D0 fun R =>
          Dist.pure (A2, R)
    else
      Dist.bind
        ((lioModel cs codec).step
          ((lioModel cs codec).combine
            P0 P')
          ((lioModel cs codec).startLabel
            ((lioModel cs codec).combine
              P0 P'))
          ((lioModel cs codec).authorityOf
            P0)
          ((lioModel cs codec).applyTerm
            t v0) S j)
        fun D0 =>
        Dist.bind
          ((lioModel cs codec).step
            ((lioModel cs codec).combine
              P0 P')
            ((lioModel cs codec).startLabel
              ((lioModel cs codec).combine
                P0 P'))
            ((lioModel cs codec).authorityOf
              P0)
            ((lioModel cs codec).applyTerm
              t v1) S j)
          fun D1 =>
          Dist.bind
            (hybridStepDist cs
              ((lioModel cs codec).combine
                P0 P')
              ((lioModel cs codec).authorityOf
                P0) D0 D1 i)
            fun R => Dist.pure (A2, R)

/-- **Arising-key template kernel**,
    separate context/plaintext
    schedules: slots are the
    plaintext schedule's payloads
    encrypted under the sample
    keystore's category keys, context
    from the context schedule's
    skeleton, sample guesser
    adjoined.  Generalizes
    `sampleTemplate2301` (context and
    plaintext schedules equal) to the
    pair form, where context is the
    first side's skeleton. -/
def arisingTemplate2302 {α : Type}
    (G : α →
      List (RealInt Msg) → Dist Bool)
    (P : α → Keystore PubKey PrivKey)
    (ctxSpecs plainSpecs :
      α → List PutSpec2226)
    (cls : List Clause) (x : α) :
    Dist ((List (RealInt Msg) →
        Dist Bool) ×
      List (RealInt Msg)) :=
  Dist.bind
    (encLayersList2228 cs
      (catKeys (P x) cls)
      (schedulePlain2300 (codec := codec)
        plainSpecs x))
    fun cs' =>
      Dist.pure
        (G x, scheduleCtx2300 (Msg := Msg) ctxSpecs x
          cs')

/-- Boundary slot indices: first pair
    `0, 1`, last pair
    `hybridCount - 1, hybridCount`. -/
def pairIndex2302
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j k n : Nat) :
    Nat :=
  match k with
  | 0 => 0
  | 1 => 1
  | 2 => hybridCount cs codec A P0 ps
      j n - 1
  | _ => hybridCount cs codec A P0 ps
      j n - 1 + 1

section BoundaryAssembly2302

variable
  {A : CTAAdversary (lioModel cs codec)}
  {P0 : Keystore PubKey PrivKey}
  {ps : List String} {j : Nat}
  (hX : ∀ n, Dist.totalWeight
    (ArisingCommon2297 (cs := cs)
      (codec := codec) A P0 ps n) ≈
    Frac.one)
  {s0 s1 s2 s3 :
    Keystore PubKey PrivKey ×
      CTAChoice (lioModel cs codec) →
      List PutSpec2226}
  {cls : List Clause}
  (hReal : ∀ (k : Nat) (n : Nat)
    (x : Keystore PubKey PrivKey ×
      CTAChoice (lioModel cs codec)),
    x ∈ (ArisingCommon2297 (cs := cs)
      (codec := codec) A P0 ps
      n).map Prod.fst →
    arisingKernelIdx2302 (cs := cs)
        (codec := codec) P0 j
        (pairIndex2302 A P0 ps j k n) x =
      arisingKernel2301 (cs := cs)
        (codec := codec)
        (fun x => x.2.2.2.2.2)
        (fun x => P0 ++ x.1)
        (pairSpecs2301 s0 s1 s2 s3 k) x)
  (hCls : ∀ (k : Nat) (n : Nat)
    (x : Keystore PubKey PrivKey ×
      CTAChoice (lioModel cs codec)),
    x ∈ (ArisingCommon2297 (cs := cs)
      (codec := codec) A P0 ps
      n).map Prod.fst →
    ∀ s ∈ pairSpecs2301 s0 s1 s2 s3 k x,
      s.1.I = [] ∧ s.1.C = cls)
  (hCtx : ∀ (k : Nat) (n : Nat)
    (x : Keystore PubKey PrivKey ×
      CTAChoice (lioModel cs codec)),
    x ∈ (ArisingCommon2297 (cs := cs)
      (codec := codec) A P0 ps
      n).map Prod.fst →
    scheduleCtx2300
        (pairCtxSpecs2301 s0 s2 k) x =
      scheduleCtx2300
        (pairSpecs2301 s0 s1 s2 s3 k) x)
  (hG : ∀ (n : Nat)
    (x : Keystore PubKey PrivKey ×
      CTAChoice (lioModel cs codec)),
    x ∈ (ArisingCommon2297 (cs := cs)
      (codec := codec) A P0 ps
      n).map Prod.fst →
    ∀ R, Dist.totalWeight
      (x.2.2.2.2.2 R) ≤ Frac.one)
  (hSupplyA : Negligible (fun n =>
    Frac.absDiff
      (Dist.prob
        (Dist.bind
          (Dist.bind
            (ArisingCommon2297 (cs := cs)
              (codec := codec) A P0 ps n)
            (arisingTemplate2302
              (cs := cs) (codec := codec)
              (fun x => x.2.2.2.2.2)
              (fun x => P0 ++ x.1)
              s0 s0 cls))
          guessTest2235) (fun b => b))
      (Dist.prob
        (Dist.bind
          (Dist.bind
            (ArisingCommon2297 (cs := cs)
              (codec := codec) A P0 ps n)
            (arisingTemplate2302
              (cs := cs) (codec := codec)
              (fun x => x.2.2.2.2.2)
              (fun x => P0 ++ x.1)
              s0 s1 cls))
          guessTest2235) (fun b => b))))
  (hSupplyB : Negligible (fun n =>
    Frac.absDiff
      (Dist.prob
        (Dist.bind
          (Dist.bind
            (ArisingCommon2297 (cs := cs)
              (codec := codec) A P0 ps n)
            (arisingTemplate2302
              (cs := cs) (codec := codec)
              (fun x => x.2.2.2.2.2)
              (fun x => P0 ++ x.1)
              s2 s2 cls))
          guessTest2235) (fun b => b))
      (Dist.prob
        (Dist.bind
          (Dist.bind
            (ArisingCommon2297 (cs := cs)
              (codec := codec) A P0 ps n)
              (arisingTemplate2302
                (cs := cs) (codec := codec)
                (fun x => x.2.2.2.2.2)
                (fun x => P0 ++ x.1)
                s2 s3 cls))
            guessTest2235) (fun b => b))))

end BoundaryAssembly2302

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

/-- **Schedule realization, per
    sample**: at every boundary slot
    `k`, parameter `n` and arising
    sample `x`, the arising kernel
    is the arising puts kernel of
    the slot schedule, the schedule
    has common clause list `cls`
    with no integrity, and context
    skeletons agree across the pair.
    Exactly §2302's three hypotheses
    as one predicate. -/
def ScheduleReal2303
    (A : CTAAdversary (lioModel cs codec))
    (P0 : Keystore PubKey PrivKey)
    (ps : List String) (j : Nat)
    (s0 s1 s2 s3 :
      Keystore PubKey PrivKey ×
        CTAChoice (lioModel cs codec) →
        List PutSpec2226)
    (cls : List Clause) : Prop :=
  (∀ (k n : Nat)
    (x : Keystore PubKey PrivKey ×
      CTAChoice (lioModel cs codec)),
    x ∈ (ArisingCommon2297 (cs := cs)
      (codec := codec) A P0 ps
      n).map Prod.fst →
    arisingKernelIdx2302 (cs := cs)
        (codec := codec) P0 j
        (pairIndex2302 A P0 ps j k n) x =
      arisingKernel2301 (cs := cs)
        (codec := codec)
        (fun x => x.2.2.2.2.2)
        (fun x => P0 ++ x.1)
        (pairSpecs2301 s0 s1 s2 s3 k) x) ∧
  (∀ (k n : Nat)
    (x : Keystore PubKey PrivKey ×
      CTAChoice (lioModel cs codec)),
    x ∈ (ArisingCommon2297 (cs := cs)
      (codec := codec) A P0 ps
      n).map Prod.fst →
    ∀ s ∈ pairSpecs2301 s0 s1 s2 s3 k x,
      s.1.I = [] ∧ s.1.C = cls) ∧
  (∀ (k n : Nat)
    (x : Keystore PubKey PrivKey ×
      CTAChoice (lioModel cs codec)),
    x ∈ (ArisingCommon2297 (cs := cs)
      (codec := codec) A P0 ps
      n).map Prod.fst →
    scheduleCtx2300 (Msg := Msg)
        (pairCtxSpecs2301 s0 s2 k) x =
      scheduleCtx2300 (Msg := Msg)
        (pairSpecs2301 s0 s1 s2 s3 k) x)

section BoundaryReal2303

variable
  {A : CTAAdversary (lioModel cs codec)}
  {P0 : Keystore PubKey PrivKey}
  {ps : List String} {j : Nat}
  (hX : ∀ n, Dist.totalWeight
    (ArisingCommon2297 (cs := cs)
      (codec := codec) A P0 ps n) ≈
    Frac.one)
  {s0 s1 s2 s3 :
    Keystore PubKey PrivKey ×
      CTAChoice (lioModel cs codec) →
      List PutSpec2226}
  {cls : List Clause}
  (hReal : ScheduleReal2303 (cs := cs)
    (codec := codec) A P0 ps j
    s0 s1 s2 s3 cls)
  (hG : ∀ (n : Nat)
    (x : Keystore PubKey PrivKey ×
      CTAChoice (lioModel cs codec)),
    x ∈ (ArisingCommon2297 (cs := cs)
      (codec := codec) A P0 ps
      n).map Prod.fst →
    ∀ R, Dist.totalWeight
      (x.2.2.2.2.2 R) ≤ Frac.one)
  (hSupplyA : Negligible (fun n =>
    Frac.absDiff
      (Dist.prob
        (Dist.bind
          (Dist.bind
            (ArisingCommon2297 (cs := cs)
              (codec := codec) A P0 ps n)
            (arisingTemplate2302
              (cs := cs) (codec := codec)
              (fun x => x.2.2.2.2.2)
              (fun x => P0 ++ x.1)
              s0 s0 cls))
          guessTest2235) (fun b => b))
      (Dist.prob
        (Dist.bind
          (Dist.bind
            (ArisingCommon2297 (cs := cs)
              (codec := codec) A P0 ps n)
            (arisingTemplate2302
              (cs := cs) (codec := codec)
              (fun x => x.2.2.2.2.2)
              (fun x => P0 ++ x.1)
              s0 s1 cls))
          guessTest2235) (fun b => b))))
  (hSupplyB : Negligible (fun n =>
    Frac.absDiff
      (Dist.prob
        (Dist.bind
          (Dist.bind
            (ArisingCommon2297 (cs := cs)
              (codec := codec) A P0 ps n)
            (arisingTemplate2302
              (cs := cs) (codec := codec)
              (fun x => x.2.2.2.2.2)
              (fun x => P0 ++ x.1)
              s2 s2 cls))
          guessTest2235) (fun b => b))
      (Dist.prob
        (Dist.bind
          (Dist.bind
            (ArisingCommon2297 (cs := cs)
              (codec := codec) A P0 ps n)
              (arisingTemplate2302
                (cs := cs) (codec := codec)
                (fun x => x.2.2.2.2.2)
                (fun x => P0 ++ x.1)
                s2 s3 cls))
            guessTest2235) (fun b => b))))

end BoundaryReal2303

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}

variable {Msg Signature PubKey PrivKey : Type}
  [DecidableEq Msg]
  {cs : Cryptosystem Msg Msg Signature
    PubKey PrivKey}
  {codec : Codec Msg Signature}


