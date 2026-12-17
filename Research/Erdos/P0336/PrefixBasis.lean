import Research.Erdos.P0336.Prefix
import Research.Erdos.P0336.Statement

/-!
# From a basis to the sumsets of `B = A − min A`

§4 of `Research/Erdos/P0336/upper-bound.md` works with `B = A − a₀`, where `a₀ = min A`, so `0 ∈ B`.
A sum of `K` members of `A` is `K a₀` plus an element of `K • B`, and conversely.

* `represents_of_mem_nsmul` and `exists_mem_nsmul_of_represents`: the two directions.
* `exists_not_mem_nsmul`: if `A` does not cover with `K` summands, then `K • B` misses
  arbitrarily large integers. These are the note's bad integers `n ∉ KB`.
* `exists_gap_bound`: if `A` has order at most `r`, then `r • B` meets every window
  `[x, x + G)` with `x ≥ G`, for one length `G`. The note says that `rB` has bounded gaps.
-/

open Erdos336
open scoped Pointwise

namespace Erdos336Real

variable {A : BasisSet} {a₀ : ℕ}

/-- The set `B = A − a₀`. -/
def shiftSet (A : BasisSet) (a₀ : ℕ) : Set ℕ := {b | A (a₀ + b)}

theorem zero_mem_shiftSet (ha₀ : A a₀) : 0 ∈ shiftSet A a₀ := by
  simpa [shiftSet] using ha₀

/-- An element `m` of `K • B` gives a representation of `K a₀ + m` by `K` members of `A`. -/
theorem represents_of_mem_nsmul {K m : ℕ} (hm : m ∈ K • shiftSet A a₀) :
    Represents A K (K * a₀ + m) := by
  induction K generalizing m with
  | zero =>
    have : m = 0 := by simpa using hm
    exact ⟨[], rfl, by simp [this], by simp⟩
  | succ K ih =>
    rw [succ_nsmul] at hm
    obtain ⟨m₁, h₁, b, hb, rfl⟩ := Set.mem_add.1 hm
    obtain ⟨xs, len, sum, mem⟩ := ih h₁
    refine ⟨(a₀ + b) :: xs, by simp [len], ?_, ?_⟩
    · simp only [List.sum_cons, sum]
      ring
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hb
      · exact mem x hx

/-- A representation of `n` by `j` members of `A`, all at least `a₀`, is `j a₀` plus an
element of `j • B`. -/
theorem exists_mem_nsmul_of_represents (hmin : ∀ a, A a → a₀ ≤ a) {j n : ℕ}
    (rep : Represents A j n) : ∃ m ∈ j • shiftSet A a₀, n = j * a₀ + m := by
  obtain ⟨xs, rfl, rfl, mem⟩ := rep
  induction xs with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨m, hm, sum⟩ := ih fun y hy ↦ mem y (List.mem_cons_of_mem _ hy)
    have hx := mem x List.mem_cons_self
    have hle := hmin x hx
    refine ⟨(x - a₀) + m, ?_, ?_⟩
    · rw [List.length_cons, succ_nsmul']
      exact Set.add_mem_add (by simpa [shiftSet, Nat.add_sub_cancel' hle] using hx) hm
    · simp only [List.sum_cons, List.length_cons, sum]
      rw [Nat.succ_mul]
      omega

/-- **Bad integers.** If `A` does not cover with `K` summands, then `K • B` misses arbitrarily
large integers. -/
theorem exists_not_mem_nsmul {K : ℕ} (notCover : ¬ CoversExactly A K) (N : ℕ) :
    ∃ n, N ≤ n ∧ n ∉ K • shiftSet A a₀ := by
  by_contra! all
  refine notCover ⟨N + K * a₀, fun n hn ↦ ?_⟩
  have := represents_of_mem_nsmul (all (n - K * a₀) (by omega))
  rwa [Nat.add_sub_cancel' (by omega)] at this

/-- **`rB` has bounded gaps.** If `A` has order at most `r`, then some length `G` has
`r • B` meeting every window `[x, x + G)` with `x ≥ G`. -/
theorem exists_gap_bound {r : ℕ} (order : OrderAtMost A r) (ha₀ : A a₀)
    (hmin : ∀ a, A a → a₀ ≤ a) :
    ∃ G, ∀ x, G ≤ x → ∃ q ∈ r • shiftSet A a₀, x ≤ q ∧ q < x + G := by
  obtain ⟨N, cover⟩ := order
  refine ⟨N + r * a₀ + 1, fun x hx ↦ ?_⟩
  obtain ⟨j, hj, rep⟩ := cover (x + r * a₀) (by omega)
  obtain ⟨m, hm, sum⟩ := exists_mem_nsmul_of_represents hmin rep
  have : j * a₀ ≤ r * a₀ := Nat.mul_le_mul_right a₀ hj
  exact ⟨m, nsmul_subset_nsmul (zero_mem_shiftSet ha₀) hj hm, by omega, by omega⟩

end Erdos336Real
