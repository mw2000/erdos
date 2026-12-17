import Research.Erdos.P0336.Prefix

/-!
# A prefix set with a small increment

§4 of `Research/Erdos/P0336/upper-bound.md` chooses `t` with a small increment `|S_{t+1} \ S_t|`. With
`0 ∈ B` the prefix sets `S_t` grow with `t`, so over `m` consecutive values of `t` their
increments telescope to at most `|S_{t₀ + m}| ≤ h`. One of them is therefore at most `h / m`
(`exists_small_increment`). The note takes `m ≥ r²/100 − 2`, giving `η ≤ 200 / r²`.
-/

open Finset
open scoped Pointwise

namespace Erdos336Real

/-- **Pigeonhole over increments.** Among `m ≥ 1` consecutive steps of an increasing sequence
of subsets of a finite type `α`, some step adds at most `|α| / m` elements. -/
theorem exists_small_increment {α : Type*} [Fintype α] [DecidableEq α] (S : ℕ → Finset α)
    (mono : ∀ t, S t ⊆ S (t + 1)) (t₀ : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ t, t₀ ≤ t ∧ t < t₀ + m ∧ m * (S (t + 1) \ S t).card ≤ Fintype.card α := by
  have telescope : ∀ k, ∑ i ∈ range k, (S (t₀ + i + 1) \ S (t₀ + i)).card + (S t₀).card =
      (S (t₀ + k)).card := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, add_right_comm, ih, add_comm,
        card_sdiff_add_card_eq_card (mono _), add_assoc]
  by_contra! big
  have lower : ∑ i ∈ range m, Fintype.card α <
      ∑ i ∈ range m, m * (S (t₀ + i + 1) \ S (t₀ + i)).card :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.2 hm.ne') fun i hi ↦
      big (t₀ + i) (by omega) (by simp at hi; omega)
  rw [← mul_sum, sum_const, card_range, smul_eq_mul] at lower
  have upper := (telescope m).trans_le (card_le_univ _)
  have := Nat.mul_le_mul_left m (show ∑ i ∈ range m, (S (t₀ + i + 1) \ S (t₀ + i)).card ≤
    Fintype.card α by omega)
  omega

/-- The prefix sets of the sumsets `t • B` grow with `t` when `0 ∈ B`. -/
theorem prefixSet_nsmul_mono {B : Set ℕ} (h0 : 0 ∈ B) {h : ℕ} [NeZero h] (t : ℕ) :
    prefixSet (t • B) h ⊆ prefixSet ((t + 1) • B) h :=
  prefixSet_mono (nsmul_subset_nsmul h0 t.le_succ)

end Erdos336Real
