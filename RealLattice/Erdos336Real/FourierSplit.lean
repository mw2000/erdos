import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Splitting a spectral sum into low and high frequencies

This is the finite-sum core of the Fourier extraction, with no Fourier analysis.
Think of `a i` as a squared coefficient `‖f̂ i‖²` and `w i` as a squared multiplier
defect `‖1 - m i ²‖²`. The two hypotheses `∑ a² ≤ 1` and `∑ a ≤ 1` come from Parseval.

If the weighted sum `∑ a² w` is at least `β` and low frequencies, where `w ≤ ε²`,
contribute at most `ε²`, then some high frequency carries `a ≥ (β - ε²)/4`.
-/

open Finset

namespace Erdos336Real

/-- Some index with a large weight `w > ε²` has `a ≥ (β - ε²)/4`. -/
theorem exists_high_large {ι : Type*} [Fintype ι] (a w : ι → ℝ) (ε2 β : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hw4 : ∀ i, w i ≤ 4)
    (hsq : ∑ i, a i ^ 2 ≤ 1) (hsum : ∑ i, a i ≤ 1) (hε : 0 ≤ ε2)
    (hβ : β ≤ ∑ i, a i ^ 2 * w i) (hgap : ε2 < β) :
    ∃ i, ε2 < w i ∧ (β - ε2) / 4 ≤ a i := by
  classical
  set high := univ.filter fun i ↦ ε2 < w i
  rcases high.eq_empty_or_nonempty with empty | nonempty
  · -- Every frequency is low, so the sum is at most `ε²`.
    have low : ∀ i, w i ≤ ε2 := fun i ↦ by
      by_contra h
      have : i ∈ high := mem_filter.2 ⟨mem_univ _, lt_of_not_ge h⟩
      simp [empty] at this
    have : ∑ i, a i ^ 2 * w i ≤ ε2 := calc
      ∑ i, a i ^ 2 * w i ≤ ∑ i, a i ^ 2 * ε2 :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (low i) (sq_nonneg _)
      _ = ε2 * ∑ i, a i ^ 2 := by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ ε2 * 1 := mul_le_mul_of_nonneg_left hsq hε
      _ = ε2 := mul_one _
    linarith
  · obtain ⟨i, hi, largest⟩ := high.exists_max_image a nonempty
    have hwi : ε2 < w i := (mem_filter.1 hi).2
    refine ⟨i, hwi, ?_⟩
    -- Each term is at most `ε² a_j² + 4 a_i a_j`.
    have term : ∀ j, a j ^ 2 * w j ≤ ε2 * a j ^ 2 + 4 * a i * a j := by
      intro j
      by_cases hj : ε2 < w j
      · have hle : a j ≤ a i := largest j (mem_filter.2 ⟨mem_univ _, hj⟩)
        have : a j ^ 2 * w j ≤ a j ^ 2 * 4 := mul_le_mul_of_nonneg_left (hw4 j) (sq_nonneg _)
        have : a j ^ 2 ≤ a i * a j := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hle (ha j)
        nlinarith [sq_nonneg (a j), hε]
      · have : a j ^ 2 * w j ≤ a j ^ 2 * ε2 :=
          mul_le_mul_of_nonneg_left (le_of_not_gt hj) (sq_nonneg _)
        nlinarith [ha i, ha j]
    have total : ∑ j, a j ^ 2 * w j ≤ ε2 + 4 * a i := calc
      ∑ j, a j ^ 2 * w j ≤ ∑ j, (ε2 * a j ^ 2 + 4 * a i * a j) := sum_le_sum fun j _ ↦ term j
      _ = ε2 * ∑ j, a j ^ 2 + 4 * a i * ∑ j, a j := by
        rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ ε2 * 1 + 4 * a i * 1 := by
        gcongr
        · exact mul_nonneg (by norm_num) (ha i)
      _ = ε2 + 4 * a i := by ring
    linarith

end Erdos336Real
