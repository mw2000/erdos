import Research.Erdos.P0336.Statement

/-!
# Absorbing a length gap: large multiples of `d` get one uniform length

First reduction for a uniform upper bound on exact orders, after
Erdős and Graham, *On bases with an exact order*, Acta Arith. 37 (1980),
proof of Theorem 2, steps (8) to (15).

Let `A` have order at most `r`. Two steps:

1. **Length shift.** Some `m` is a sum of `c` elements and also of `r + 1`
   elements, with `1 ≤ c ≤ r`. Take `m = (r + 1) a` for a large `a ∈ A`.
   Put `d = r + 1 - c ≥ 1`.
2. **Absorption.** Mixing the two representations of `m` gives
   `u m` with every length `u c + i d`, `i ≤ u`. A short representation
   of `x` with `k ≤ r` summands, repeated `d` times, has length `d k`; we
   pad it to `d r` by choosing `i = r - k` in `u d m`. Hence every large
   multiple of `d` has a representation of the single length
   `d r + u d c`, once `u d ≥ r - 1`.

The length only depends on `r`, `c` and `d`, never on `A`; with the least
admissible `u` it is at most `(5 r² + 2 r + 1) / 4`. Covering the residues
modulo `d` with one more uniform length is the remaining step toward a
uniform bound on the exact order.
-/

namespace Erdos336

variable {A : BasisSet} {c d j k m n r x y : Nat}

/-! ## Arithmetic on representations -/

theorem Represents.single (member : A x) : Represents A 1 x :=
  ⟨[x], rfl, by simp, by simp [member]⟩

/-- Concatenating representations adds both lengths and sums. -/
theorem Represents.add (left : Represents A j x) (right : Represents A k y) :
    Represents A (j + k) (x + y) := by
  obtain ⟨xs, xsLength, xsSum, xsMembers⟩ := left
  obtain ⟨ys, ysLength, ysSum, ysMembers⟩ := right
  refine ⟨xs ++ ys, by simp [xsLength, ysLength], by simp [xsSum, ysSum], ?_⟩
  intro z member
  rcases List.mem_append.mp member with inXs | inYs
  · exact xsMembers z inXs
  · exact ysMembers z inYs

/-- Repeating one representation `t` times. -/
theorem Represents.repeat (rep : Represents A k x) (t : Nat) :
    Represents A (t * k) (t * x) := by
  induction t with
  | zero => exact ⟨[], by simp, by simp, by simp⟩
  | succ t ih =>
    have sum := ih.add rep
    rw [show (t + 1) * k = t * k + k by grind, show (t + 1) * x = t * x + x by grind]
    exact sum

/-- Only the empty list has length zero, so it represents only zero. -/
theorem Represents.length_pos (rep : Represents A k n) (positive : 0 < n) : 0 < k := by
  obtain ⟨xs, length, sum, _⟩ := rep
  cases xs with
  | nil => simp at sum; omega
  | cons _ _ => simp at length; omega

/-- With `x` from `A` at most `bound`, a sum of `k` summands is at most `k * bound`. -/
theorem Represents.le_mul {bound : Nat} (rep : Represents A k n) (small : ∀ x, A x → x ≤ bound) :
    n ≤ k * bound := by
  obtain ⟨xs, length, sum, members⟩ := rep
  subst length sum
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := small x (members x (by simp))
    have tail := ih (fun z inXs => members z (by simp [inXs]))
    simp only [List.sum_cons, List.length_cons]
    grind

/-- If `m` has `c` and `c + d` summands, then `p * m` has `p * c + i * d`
summands for every `i ≤ p`: use the longer representation `i` times. -/
theorem Represents.mix (low : Represents A c m) (high : Represents A (c + d) m)
    {i p : Nat} (atMost : i ≤ p) : Represents A (p * c + i * d) (p * m) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le atMost
  have mixed := (high.repeat i).add (low.repeat q)
  rw [show i * (c + d) + q * c = (i + q) * c + i * d by grind,
    show i * m + q * m = (i + q) * m by grind] at mixed
  exact mixed

/-! ## Step 1: a length shift -/

/-- A basis of order at most `r` is unbounded: otherwise its `r`-fold sums are bounded. -/
theorem OrderAtMost.unbounded (order : OrderAtMost A r) (floor : Nat) :
    ∃ a, A a ∧ floor ≤ a := by
  obtain ⟨N, cover⟩ := order
  refine Classical.byContradiction fun noLarge => ?_
  have small : ∀ x, A x → x ≤ floor := by
    intro x member
    refine Nat.le_of_not_lt fun large => noLarge ⟨x, member, ?_⟩
    omega
  obtain ⟨k, bound, rep⟩ := cover (N + r * floor + 1) (by omega)
  have sumBound := rep.le_mul small
  have lengthBound : k * floor ≤ r * floor := Nat.mul_le_mul_right floor bound
  omega

/-- Erdős–Graham (10): some `m` has `c ≤ r` summands and also `r + 1` summands. -/
theorem OrderAtMost.lengthShift (order : OrderAtMost A r) :
    ∃ c m, 1 ≤ c ∧ c ≤ r ∧ Represents A c m ∧ Represents A (r + 1) m := by
  obtain ⟨N, cover⟩ := order
  obtain ⟨a, member, large⟩ := OrderAtMost.unbounded ⟨N, cover⟩ (N + 1)
  have long : Represents A (r + 1) ((r + 1) * a) := by
    have rep := (Represents.single member).repeat (r + 1)
    rwa [Nat.mul_one] at rep
  have atLeast : N ≤ (r + 1) * a := by
    have : a ≤ (r + 1) * a := Nat.le_mul_of_pos_left a (by omega)
    omega
  obtain ⟨c, bound, short⟩ := cover ((r + 1) * a) atLeast
  have positive : 0 < (r + 1) * a := Nat.mul_pos (by omega) (by omega)
  exact ⟨c, (r + 1) * a, short.length_pos positive, bound, short, long⟩

/-! ## Step 2: absorbing the gap -/

/-- Erdős–Graham (14): with `m` of lengths `c` and `c + d` and `r ≤ u d + 1`,
every large multiple of `d` has exactly `d r + u d c` summands. -/
theorem OrderAtMost.absorb (order : OrderAtMost A r)
    (low : Represents A c m) (high : Represents A (c + d) m)
    (u : Nat) (enough : r ≤ u * d + 1) :
    ∃ N, ∀ x ≥ N, Represents A (d * r + u * d * c) (d * x) := by
  obtain ⟨N, cover⟩ := order
  refine ⟨N + 1 + u * m, fun x large => ?_⟩
  -- `x = y + u m` with `y ≥ N + 1`, so `y` has a short representation.
  obtain ⟨y, split, yLarge⟩ : ∃ y, x = y + u * m ∧ N + 1 ≤ y := ⟨x - u * m, by omega, by omega⟩
  obtain ⟨k, bound, short⟩ := cover y (by omega)
  have positive : 0 < k := short.length_pos (by omega)
  -- `d y` has `d k` summands; `u d m` makes up the missing `(r - k) d`.
  have spread := short.repeat d
  have filler := low.mix high (i := r - k) (p := u * d) (by omega)
  have total := spread.add filler
  have lengthEq : d * k + (u * d * c + (r - k) * d) = d * r + u * d * c := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le bound
    rw [show k + s - k = s by omega]
    grind
  have sumEq : d * y + u * d * m = d * x := by
    subst split
    grind
  rw [lengthEq, sumEq] at total
  exact total

/-- The least `u` with `r ≤ u d + 1`, written without truncated subtraction. -/
def gapRepeats (r d : Nat) : Nat := (r + d - 2) / d

theorem gapRepeats_enough (positive : 1 ≤ d) (rPositive : 1 ≤ r) :
    r ≤ gapRepeats r d * d + 1 := by
  have split := Nat.div_add_mod (r + d - 2) d
  have remainder := Nat.mod_lt (r + d - 2) (show 0 < d by omega)
  unfold gapRepeats
  rw [Nat.mul_comm]
  omega

theorem gapRepeats_mul_le : gapRepeats r d * d ≤ r + d - 2 := by
  unfold gapRepeats
  rw [Nat.mul_comm]
  exact Nat.mul_div_le (r + d - 2) d

/-- The absorbed length, with `c = r + 1 - d`. -/
def absorbedLength (r d : Nat) : Nat := d * r + gapRepeats r d * d * (r + 1 - d)

theorem signedSquare_nonneg (t : Int) : 0 ≤ t * t := by
  rcases Int.le_total 0 t with nonneg | nonpos
  · exact Int.mul_nonneg nonneg nonneg
  · exact Int.mul_nonneg_of_nonpos_of_nonpos nonpos nonpos

/-- The polynomial bound behind `absorbedLength_le`, over `Int` so that the
square `(2 d - r - 3)²` can stay signed:
`4 (d r + (r + d - 2)(r + 1 - d)) + (2 d - r - 3)² = 5 r² + 2 r + 1`. -/
theorem absorbedPolynomial_le (d r filler : Int)
    (fillerBound : filler ≤ (r + d - 2) * (r + 1 - d)) :
    4 * (d * r + filler) ≤ 5 * r ^ 2 + 2 * r + 1 := by
  have square := signedSquare_nonneg (2 * d - r - 3)
  grind

/-- Every absorbed length is at most `(5 r² + 2 r + 1) / 4`. Equality needs
`2 d = r + 3` and `d ∣ r - 2`; for example `r = 7`, `d = 5` gives `65`. -/
theorem absorbedLength_le (positive : 1 ≤ d) (atMost : d ≤ r) :
    4 * absorbedLength r d ≤ 5 * r ^ 2 + 2 * r + 1 := by
  have repeats := gapRepeats_mul_le (r := r) (d := d)
  unfold absorbedLength
  generalize gapRepeats r d * d = ud at repeats ⊢
  have natStep : ud * (r + 1 - d) ≤ (r + d - 2) * (r + 1 - d) :=
    Nat.mul_le_mul_right _ repeats
  have intStep := Int.ofNat_le.mpr natStep
  rw [Int.natCast_mul, Int.natCast_mul,
    show ((r + d - 2 : Nat) : Int) = (r : Int) + d - 2 by omega,
    show ((r + 1 - d : Nat) : Int) = (r : Int) + 1 - d by omega] at intStep
  have bound := absorbedPolynomial_le d r _ intStep
  apply Int.ofNat_le.mp
  push_cast [show ((r + 1 - d : Nat) : Int) = (r : Int) + 1 - d by omega]
  exact bound

/-- **First reduction.** A basis of order at most `r` has some `d` with
`1 ≤ d ≤ r` such that all large multiples of `d` are sums of exactly
`absorbedLength r d ≤ (5 r² + 2 r + 1) / 4` elements. -/
theorem OrderAtMost.multiplesUniform (order : OrderAtMost A r) :
    ∃ d, 1 ≤ d ∧ d ≤ r ∧ ∃ N, ∀ x ≥ N, Represents A (absorbedLength r d) (d * x) := by
  obtain ⟨c, m, cPositive, cAtMost, low, long⟩ := order.lengthShift
  refine ⟨r + 1 - c, by omega, by omega, ?_⟩
  have high : Represents A (c + (r + 1 - c)) m := by
    rwa [show c + (r + 1 - c) = r + 1 by omega]
  have absorbed := order.absorb low high (gapRepeats r (r + 1 - c))
    (gapRepeats_enough (by omega) (by omega))
  unfold absorbedLength
  rwa [show r + 1 - (r + 1 - c) = c by omega]

end Erdos336
