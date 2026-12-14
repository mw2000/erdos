import Erdos336.GapAbsorption

/-!
# A uniform upper bound on the exact order

`GapAbsorption` covers all large multiples of some `d ≤ r` with one length
`L ≤ (5 r² + 2 r + 1) / 4`. Here we cover the residues modulo `d` with one
more length `W < d² + d`, so every large integer is a sum of exactly
`L + W` elements. If `A` has exact order `k`, minimality gives `k ≤ L + W`,
hence `4 k + 3 ≤ 9 r² + 6 r` for every basis of order at most `r`.

Erdős and Graham (1980) cover residues by a chain of `gcd`s of at most
`log₂ d` steps, which yields their `5/4` constant. We instead shorten the
exact-order representation itself: among the prefixes of lengths
`0, d, 2 d, …, d²`, two have equal sums modulo `d` (pigeonhole), and
deleting the block between them keeps both the sum and the length modulo
`d`. This costs up to `d²` extra summands but needs no `gcd` theory.
Neither constant is near the conjectured `1/3`; the point is a bound that
depends on `r` alone.
-/

namespace Erdos336

variable {A : BasisSet} {d k n r : Nat}

/-! ## Pigeonhole and shortening -/

/-- `d + 1` values below `d` repeat. -/
theorem pigeonhole (f : Nat → Nat) (d : Nat) (below : ∀ i ≤ d, f i < d) :
    ∃ i j, i < j ∧ j ≤ d ∧ f i = f j := by
  induction d generalizing f with
  | zero => exact absurd (below 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | succ d ih =>
    by_cases repeatsLast : ∃ i, i ≤ d ∧ f i = f (d + 1)
    · obtain ⟨i, atMost, same⟩ := repeatsLast
      exact ⟨i, d + 1, by omega, Nat.le_refl _, same⟩
    · -- Close the gap at `f (d + 1)`: the other values fit below `d`.
      let g := fun i => if f i < f (d + 1) then f i else f i - 1
      have gBelow : ∀ i ≤ d, g i < d := by
        intro i atMost
        have differs : f i ≠ f (d + 1) := fun same => repeatsLast ⟨i, atMost, same⟩
        have fi := below i (by omega)
        have last := below (d + 1) (Nat.le_refl _)
        simp only [g]
        split <;> omega
      obtain ⟨i, j, lt, atMost, same⟩ := ih g gBelow
      have iDiffers : f i ≠ f (d + 1) := fun s => repeatsLast ⟨i, by omega, s⟩
      have jDiffers : f j ≠ f (d + 1) := fun s => repeatsLast ⟨j, atMost, s⟩
      refine ⟨i, j, lt, by omega, ?_⟩
      simp only [g] at same
      split at same <;> split at same <;> omega

/-- Cutting the block between two prefixes with equal sums modulo `d` keeps the
sum and the length modulo `d`. -/
theorem cutBlock (xs : List Nat) {p q : Nat} (before : p ≤ q) (inside : q ≤ xs.length)
    (sameSum : (xs.take p).sum % d = (xs.take q).sum % d) :
    let ys := xs.take p ++ xs.drop q
    ys.length + (q - p) = xs.length ∧ ys.sum % d = xs.sum % d ∧ ys.sum ≤ xs.sum := by
  obtain ⟨gap, rfl⟩ := Nat.exists_eq_add_of_le before
  have takeSplit : xs.take (p + gap) = xs.take p ++ (xs.drop p).take gap := List.take_add ..
  have dropSplit : xs.drop (p + gap) = (xs.drop p).drop gap := by simp [List.drop_drop]
  have whole : xs = xs.take p ++ ((xs.drop p).take gap ++ (xs.drop p).drop gap) := by
    rw [List.take_append_drop, List.take_append_drop]
  -- Name the three pieces: prefix, deleted block, suffix.
  generalize prefixDef : xs.take p = pre at *
  generalize blockDef : (xs.drop p).take gap = block at *
  generalize suffixDef : (xs.drop p).drop gap = suffix at *
  rw [takeSplit, List.sum_append] at sameSum
  rw [dropSplit]
  have lengths : pre.length + (block.length + suffix.length) = xs.length := by
    rw [whole]; simp
  have blockLength : block.length = gap := by
    rw [← blockDef, List.length_take, List.length_drop]; omega
  have sums : xs.sum = pre.sum + (block.sum + suffix.sum) := by
    rw [whole]; simp
  refine ⟨by simp; omega, ?_, by simp; omega⟩
  -- `pre + block ≡ pre`, so adding `suffix` to both sides keeps the congruence.
  rw [sums, List.sum_append, ← Nat.add_assoc, Nat.add_mod (pre.sum + block.sum),
    ← sameSum, ← Nat.add_mod]

/-- Any representation can be cut to at most `d²` summands while keeping the
sum and the length modulo `d`, and without increasing the sum. -/
theorem shorten (positive : 0 < d) (xs : List Nat) (members : ∀ x ∈ xs, A x) :
    ∃ ys : List Nat, (∀ y ∈ ys, A y) ∧ ys.length ≤ d * d ∧
      ys.length % d = xs.length % d ∧ ys.sum % d = xs.sum % d ∧ ys.sum ≤ xs.sum := by
  by_cases short : xs.length ≤ d * d
  · exact ⟨xs, members, short, rfl, rfl, Nat.le_refl _⟩
  · -- Prefixes of lengths `0, d, …, d · d` take `d + 1` residues below `d`.
    obtain ⟨i, j, lt, atMost, same⟩ :=
      pigeonhole (fun i => (xs.take (i * d)).sum % d) d (fun _ _ => Nat.mod_lt _ positive)
    have before : i * d ≤ j * d := Nat.mul_le_mul_right d (Nat.le_of_lt lt)
    have inside : j * d ≤ xs.length := by
      have := Nat.mul_le_mul_right d atMost
      omega
    have gapPositive : i * d < j * d := Nat.mul_lt_mul_of_pos_right lt positive
    obtain ⟨lengths, sums, smaller⟩ := cutBlock (d := d) xs before inside same
    have cutMembers : ∀ y ∈ xs.take (i * d) ++ xs.drop (j * d), A y := by
      intro y member
      rcases List.mem_append.mp member with inPrefix | inSuffix
      · exact members y (List.mem_of_mem_take inPrefix)
      · exact members y (List.mem_of_mem_drop inSuffix)
    obtain ⟨zs, zsMembers, zsShort, zsLength, zsSum, zsSmaller⟩ :=
      shorten positive _ cutMembers
    refine ⟨zs, zsMembers, zsShort, ?_, by rw [zsSum, sums], by omega⟩
    -- The deleted block has `(j - i) d` summands, a multiple of `d`.
    rw [zsLength, ← lengths, show j * d - i * d = (j - i) * d from (Nat.sub_mul ..).symm,
      Nat.add_mul_mod_self_right]
termination_by xs.length
decreasing_by
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

/-! ## Residues modulo `d` with one length -/

/-- Pad with copies of one element `a`; adding a multiple of `d` copies keeps
the sum modulo `d`. -/
theorem Represents.padMultiple {a ℓ s : Nat} (rep : Represents A ℓ s) (member : A a)
    (extra : Nat) : Represents A (ℓ + d * extra) (s + d * extra * a) := by
  have copies := (Represents.single member).repeat (d * extra)
  rw [Nat.mul_one] at copies
  exact rep.add copies

/-- An exact covering length `k` gives every residue modulo `d` a representative
with exactly `d * d + k % d` summands, all below one bound. -/
theorem CoversExactly.residues (covers : CoversExactly A k) (positive : 0 < d)
    {a : Nat} (member : A a) :
    ∃ bound, ∀ ρ < d, ∃ s, s ≤ bound ∧ s % d = ρ ∧ Represents A (d * d + k % d) s := by
  obtain ⟨N, cover⟩ := covers
  refine ⟨d * N + d + (d * d + d) * a, fun ρ below => ?_⟩
  have target : (d * N + ρ) % d = ρ := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt below]
  have atLeast : N ≤ d * N + ρ := by
    have := Nat.le_mul_of_pos_left N positive
    omega
  obtain ⟨xs, length, sum, members⟩ := cover (d * N + ρ) atLeast
  obtain ⟨ys, ysMembers, ysShort, ysLength, ysSum, ysSmaller⟩ := shorten positive xs members
  -- `ys` has `ℓ ≡ k` summands with `ℓ ≤ d²`; pad by a multiple of `d` up to `d² + k % d`.
  have split := Nat.div_add_mod ys.length d
  have kSplit := Nat.div_add_mod k d
  rw [length] at ysLength
  have quotient : ys.length / d ≤ d := by
    refine (Nat.div_le_iff_le_mul_add_pred positive).mpr ?_
    have : d * d ≤ d * d + (d - 1) := Nat.le_add_right _ _
    rw [Nat.mul_comm] at ysShort
    omega
  have padded := Represents.padMultiple (d := d) ⟨ys, rfl, rfl, ysMembers⟩ member
    (d - ys.length / d)
  have lengthEq : ys.length + d * (d - ys.length / d) = d * d + k % d := by
    rw [Nat.mul_sub, ← ysLength]
    have : d * (ys.length / d) ≤ d * d := Nat.mul_le_mul_left d quotient
    omega
  rw [lengthEq] at padded
  refine ⟨_, ?_, ?_, padded⟩
  · have extraBound : d * (d - ys.length / d) * a ≤ (d * d + d) * a := by
      apply Nat.mul_le_mul_right
      have : d * (d - ys.length / d) ≤ d * d := Nat.mul_le_mul_left d (Nat.sub_le _ _)
      omega
    omega
  · rw [Nat.mul_assoc, Nat.add_mul_mod_self_left, ysSum, sum, target]

/-! ## The uniform bound -/

/-- Every large integer is a sum of exactly `absorbedLength r d + (d * d + k % d)`
elements, for the `d` of `OrderAtMost.multiplesUniform`. -/
theorem OrderAtMost.coversUniform (order : OrderAtMost A r) (covers : CoversExactly A k) :
    ∃ d, 1 ≤ d ∧ d ≤ r ∧ CoversExactly A (absorbedLength r d + (d * d + k % d)) := by
  obtain ⟨d, positive, atMost, N, multiples⟩ := order.multiplesUniform
  obtain ⟨a, member, _⟩ := order.unbounded 0
  obtain ⟨bound, residues⟩ := covers.residues (d := d) (by omega) member
  refine ⟨d, positive, atMost, bound + d * N, fun n large => ?_⟩
  obtain ⟨s, small, sameResidue, rep⟩ := residues (n % d) (Nat.mod_lt n (by omega))
  -- `n - s` is a large multiple of `d`, covered with the absorbed length.
  have divides : d ∣ n - s := Nat.dvd_of_mod_eq_zero
    (Nat.sub_mod_eq_zero_of_mod_eq sameResidue.symm)
  have multipleLarge : N ≤ (n - s) / d := by
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    rw [Nat.mul_comm]
    omega
  have total := (multiples ((n - s) / d) multipleLarge).add rep
  rwa [Nat.mul_div_cancel' divides, Nat.sub_add_cancel (by omega)] at total

/-- **Uniform bound.** A basis of order at most `r` with exact order `k`
has `4 k + 3 ≤ 9 r² + 6 r`, so `h(r) ≤ (9 r² + 6 r - 3) / 4`. -/
theorem ExactOrder.uniformBound (exactOrder : ExactOrder A k) (order : OrderAtMost A r) :
    4 * k + 3 ≤ 9 * r ^ 2 + 6 * r := by
  obtain ⟨d, positive, atMost, covers⟩ := order.coversUniform exactOrder.1
  have notBelow : ¬ absorbedLength r d + (d * d + k % d) < k :=
    fun below => exactOrder.2 _ below covers
  have absorbed := absorbedLength_le positive atMost
  have residue := Nat.mod_lt k (show 0 < d by omega)
  have square : d * d ≤ r * r := Nat.mul_le_mul atMost atMost
  rw [Nat.pow_two] at absorbed ⊢
  omega

end Erdos336
