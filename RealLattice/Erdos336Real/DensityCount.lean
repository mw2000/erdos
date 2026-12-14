import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full-fiber counts in `ℤ × T`

This file sets up the counting used by `docs/density-growth.md`, §1. The group is `ℤ × T` with
`T` finite, and the *height* of `(n, t)` is `n`. Every count is over full fibers: a window of
heights `[n, n + R)` contains `R * |T|` elements.

* `fiber Y k` counts the elements of `Y` at height `k`.
* `count Y n R` counts the elements of `Y` with height in `[n, n + R)`.
* `window Y n R` is `count Y n R` divided by the size `R * |T|` of the window. It is the note's
  `Y(n, R)`.
-/

namespace Erdos336.Density

open Finset

variable {T : Type*} [Fintype T]

open Classical in
/-- The number of elements of `Y` at height `k`. -/
noncomputable def fiber (Y : Set (ℤ × T)) (k : ℤ) : ℕ :=
  (univ.filter fun t => (k, t) ∈ Y).card

/-- The number of elements of `Y` with height in `[n, n + R)`, counting whole fibers. -/
noncomputable def count (Y : Set (ℤ × T)) (n : ℤ) (R : ℕ) : ℕ :=
  ∑ i ∈ range R, fiber Y (n + i)

/-- The note's `Y(n, R)`: the proportion of the window `[n, n + R) × T` that lies in `Y`. -/
noncomputable def window (Y : Set (ℤ × T)) (n : ℤ) (R : ℕ) : ℝ :=
  count Y n R / ((R : ℝ) * Fintype.card T)

theorem fiber_le (Y : Set (ℤ × T)) (k : ℤ) : fiber Y k ≤ Fintype.card T := by
  classical
  unfold fiber
  exact (card_filter_le _ _).trans_eq card_univ

theorem fiber_mono {Y Y' : Set (ℤ × T)} (h : Y ⊆ Y') (k : ℤ) : fiber Y k ≤ fiber Y' k := by
  classical
  unfold fiber
  refine card_le_card fun t ht => ?_
  simp only [mem_filter] at ht ⊢
  exact ⟨ht.1, h ht.2⟩

theorem count_le (Y : Set (ℤ × T)) (n : ℤ) (R : ℕ) : count Y n R ≤ R * Fintype.card T := by
  unfold count
  calc ∑ i ∈ range R, fiber Y (n + i) ≤ ∑ _i ∈ range R, Fintype.card T :=
        sum_le_sum fun i _ => fiber_le Y _
    _ = R * Fintype.card T := by simp

theorem count_mono {Y Y' : Set (ℤ × T)} (h : Y ⊆ Y') (n : ℤ) (R : ℕ) :
    count Y n R ≤ count Y' n R :=
  sum_le_sum fun _ _ => fiber_mono h _

@[simp] theorem count_zero (Y : Set (ℤ × T)) (n : ℤ) : count Y n 0 = 0 := by
  simp [count]

/-- Splitting a window: `[n, n + R₁ + R₂)` is `[n, n + R₁)` followed by `[n + R₁, n + R₁ + R₂)`. -/
theorem count_add (Y : Set (ℤ × T)) (n : ℤ) (R₁ R₂ : ℕ) :
    count Y n (R₁ + R₂) = count Y n R₁ + count Y (n + R₁) R₂ := by
  unfold count
  rw [sum_range_add]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  congr 1
  push_cast
  ring

theorem count_le_count_add (Y : Set (ℤ × T)) (n : ℤ) (R s : ℕ) :
    count Y n R ≤ count Y n (R + s) := by
  rw [count_add]
  exact Nat.le_add_right _ _

/-- A window made of `q` consecutive blocks of length `R` has the sum of their counts. -/
theorem count_mul (Y : Set (ℤ × T)) (n : ℤ) (q R : ℕ) :
    count Y n (q * R) = ∑ j ∈ range q, count Y (n + j * R) R := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, count_add, ih, sum_range_succ]
    push_cast
    rfl

/-- The count as the size of a finite set: the elements `(i, t)` of `[0, R) × T` with
`(n + i, t) ∈ Y`. -/
theorem count_eq_card (Y : Set (ℤ × T)) (n : ℤ) (R : ℕ) [DecidablePred (· ∈ Y)] :
    count Y n R = ((range R ×ˢ (univ : Finset T)).filter
      fun p : ℕ × T => ((n + p.1, p.2) : ℤ × T) ∈ Y).card := by
  classical
  rw [card_filter, sum_product, count]
  refine sum_congr rfl fun i _ => ?_
  rw [fiber, card_filter]
  refine sum_congr rfl fun t _ => ?_
  dsimp only
  split_ifs <;> rfl

/-- A window contains every window inside it. -/
theorem count_le_of_subwindow (Y : Set (ℤ × T)) {n s : ℤ} {R R' : ℕ} (hns : n ≤ s)
    (hend : s + R' ≤ n + R) : count Y s R' ≤ count Y n R := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, s = n + a := ⟨(s - n).toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, R = a + R' + b := ⟨R - a - R', by omega⟩
  calc count Y (n + a) R' ≤ count Y n a + count Y (n + a) R' := Nat.le_add_left _ _
    _ = count Y n (a + R') := (count_add Y n a R').symm
    _ ≤ count Y n (a + R' + b) := count_le_count_add Y n _ b

@[simp] theorem fiber_univ (k : ℤ) : fiber (Set.univ : Set (ℤ × T)) k = Fintype.card T := by
  classical
  simp [fiber]

@[simp] theorem count_univ (n : ℤ) (R : ℕ) :
    count (Set.univ : Set (ℤ × T)) n R = R * Fintype.card T := by
  simp [count]

/-- Counts add over a pairwise disjoint finite family of sets. -/
theorem count_iUnion {ι : Type*} [Fintype ι] (S : ι → Set (ℤ × T))
    (hS : Pairwise fun i j => Disjoint (S i) (S j)) (n : ℤ) (R : ℕ) :
    count (⋃ i, S i) n R = ∑ i, count (S i) n R := by
  classical
  have hfiber : ∀ k, fiber (⋃ i, S i) k = ∑ i, fiber (S i) k := by
    intro k
    unfold fiber
    rw [← card_biUnion]
    · congr 1
      ext t
      simp
    · intro i _ j _ hij
      simp only [Function.onFun]
      rw [disjoint_left]
      intro t hti htj
      simp only [mem_filter, mem_univ, true_and] at hti htj
      exact Set.disjoint_left.mp (hS hij) hti htj
  unfold count
  simp_rw [hfiber]
  exact sum_comm

theorem window_nonneg (Y : Set (ℤ × T)) (n : ℤ) (R : ℕ) : 0 ≤ window Y n R := by
  unfold window
  positivity

theorem window_le_one (Y : Set (ℤ × T)) (n : ℤ) (R : ℕ) : window Y n R ≤ 1 := by
  unfold window
  rcases eq_or_ne ((R : ℝ) * Fintype.card T) 0 with h | h
  · simp [h]
  · rw [div_le_one₀ (lt_of_le_of_ne (by positivity) (Ne.symm h))]
    exact_mod_cast count_le Y n R

theorem window_mono {Y Y' : Set (ℤ × T)} (h : Y ⊆ Y') (n : ℤ) (R : ℕ) :
    window Y n R ≤ window Y' n R := by
  unfold window
  gcongr
  exact count_mono h n R

theorem le_window_iff {Y : Set (ℤ × T)} {n : ℤ} {R : ℕ} [Nonempty T] (hR : 0 < R) (x : ℝ) :
    x ≤ window Y n R ↔ x * (R * Fintype.card T) ≤ count Y n R := by
  unfold window
  rw [le_div_iff₀ (by positivity)]

theorem window_le_iff {Y : Set (ℤ × T)} {n : ℤ} {R : ℕ} [Nonempty T] (hR : 0 < R) (x : ℝ) :
    window Y n R ≤ x ↔ (count Y n R : ℝ) ≤ x * (R * Fintype.card T) := by
  unfold window
  rw [div_le_iff₀ (by positivity)]

end Erdos336.Density
