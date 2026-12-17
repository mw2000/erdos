import Mathematics.Combinatorics.Additive.TailDensity.Lower
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt

/-!
# The correlation upper bound

This file formalizes Lemma 5 of `Research/Erdos/P0336/density-growth.md`: averaged over the band of lags
`[0, R) × T`, the correlation of `Y` in the window `[u, u + S)` is at most `a² + √V`, where `a`
is the density of `Y` in the window and `V` is the variance of its `R`-scale densities.

The proof has two steps.

* Double counting (`sum_count_inter_vadd`): each element of `Y` at height `n` is counted once
  for every lag `g` with `y - g ∈ Y`, and those `y - g` fill the window `[n + 1 - R, n + 1)`.
* Cauchy–Schwarz against the fiber densities, which lie in `[0, 1]`.

The variance here, `lagVariance`, averages over the window starts `u + k + 1 - R` for `k < S`,
which are exactly the windows the double counting produces. The note's `V` averages over the
starts in `[u, u + S - R]` and adds `R / S` for the `R - 1` starts that differ; this version
needs no such correction.
-/

namespace TailDensity

open Finset Pointwise

variable {T : Type*} [Fintype T] [AddCommGroup T]

/-- Summing over the lags `(i, f)` with `f ∈ T` multiplies two fibers. -/
theorem sum_fiber_inter_vadd (Y : Set (ℤ × T)) (i n : ℤ) :
    ∑ f : T, fiber (Y ∩ ((i, f) +ᵥ Y)) n = fiber Y n * fiber Y (n - i) := by
  classical
  simp only [fiber_eq_card, card_filter, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : (n, t) ∈ Y
  · simp only [Set.mem_inter_iff, mem_vadd_iff, Prod.mk_sub_mk, ht, true_and, if_true,
      one_mul]
    exact Fintype.sum_equiv (Equiv.subLeft t) _ _ fun f => rfl
  · simp [Set.mem_inter_iff, ht]

omit [AddCommGroup T] in
/-- The fibers at heights `n, n - 1, …, n - R + 1` fill the window `[n + 1 - R, n + 1)`. -/
theorem sum_fiber_sub (Y : Set (ℤ × T)) (n : ℤ) (R : ℕ) :
    ∑ i ∈ range R, fiber Y (n - i) = count Y (n + 1 - R) R := by
  rw [count]
  refine (sum_range_reflect (fun i => fiber Y (n - i)) R).symm.trans
    (sum_congr rfl fun j hj => ?_)
  rw [mem_range] at hj
  congr 1
  omega

/-- **Double counting.** The correlations over the band of lags `[0, R) × T` add up to the
fibers of `Y` in the window, each weighted by the count of `Y` in the `R` heights at or below
it. -/
theorem sum_count_inter_vadd (Y : Set (ℤ × T)) (u : ℤ) (S R : ℕ) :
    ∑ i ∈ range R, ∑ f : T, count (Y ∩ (((i : ℤ), f) +ᵥ Y)) u S =
      ∑ k ∈ range S, fiber Y (u + k) * count Y (u + k + 1 - R) R := by
  simp only [count]
  calc ∑ i ∈ range R, ∑ f : T, ∑ k ∈ range S, fiber (Y ∩ (((i : ℤ), f) +ᵥ Y)) (u + k)
      = ∑ i ∈ range R, ∑ k ∈ range S, ∑ f : T, fiber (Y ∩ (((i : ℤ), f) +ᵥ Y)) (u + k) :=
        sum_congr rfl fun i _ => sum_comm
    _ = ∑ k ∈ range S, ∑ i ∈ range R, ∑ f : T, fiber (Y ∩ (((i : ℤ), f) +ᵥ Y)) (u + k) :=
        sum_comm
    _ = ∑ k ∈ range S, fiber Y (u + k) * ∑ i ∈ range R, fiber Y (u + k - i) := by
        refine sum_congr rfl fun k _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun i _ => sum_fiber_inter_vadd Y i (u + k)
    _ = ∑ k ∈ range S, fiber Y (u + k) * ∑ i ∈ range R, fiber Y (u + k + 1 - R + i) := by
        refine sum_congr rfl fun k _ => ?_
        rw [← count, ← sum_fiber_sub]

/-- The variance of the `R`-scale densities of `Y` over the starts `u + k + 1 - R`, `k < S`,
around the density of `Y` in the window `[u, u + S)`. -/
noncomputable def lagVariance (Y : Set (ℤ × T)) (u : ℤ) (S R : ℕ) : ℝ :=
  (∑ k ∈ range S, (window Y (u + k + 1 - R) R - window Y u S) ^ 2) / S

omit [AddCommGroup T] in
theorem lagVariance_nonneg (Y : Set (ℤ × T)) (u : ℤ) (S R : ℕ) : 0 ≤ lagVariance Y u S R := by
  unfold lagVariance
  positivity

/-- **Lemma 5.** Averaged over the band of lags `[0, R) × T`, the correlation density of `Y` in
the window `[u, u + S)` is at most `a² + √V`. -/
theorem avg_corr_le [Nonempty T] (Y : Set (ℤ × T)) (u : ℤ) {S R : ℕ} (hS : 0 < S) (hR : 0 < R) :
    (∑ i ∈ range R, ∑ f : T, (count (Y ∩ (((i : ℤ), f) +ᵥ Y)) u S : ℝ)) /
        ((R * Fintype.card T) * (S * Fintype.card T)) ≤
      window Y u S ^ 2 + √(lagVariance Y u S R) := by
  set m : ℝ := (Fintype.card T : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  set a := window Y u S
  set b : ℕ → ℝ := fun k => fiber Y (u + k)
  set β : ℕ → ℝ := fun k => window Y (u + k + 1 - R) R
  set V := lagVariance Y u S R
  have hb0 : ∀ k, 0 ≤ b k := fun k => Nat.cast_nonneg _
  have hbm : ∀ k, b k ≤ m := fun k => Nat.cast_le.mpr (fiber_le Y (u + k))
  -- The sum of fibers is the window count.
  have hsumb : ∑ k ∈ range S, b k = a * (S * m) := by
    have : (count Y u S : ℝ) = a * (S * m) := by
      simp only [a, m, window]
      field_simp
    rw [← this, count]
    push_cast
    rfl
  -- Rewrite the left side through the double counting.
  have hcount : ∀ k : ℕ, (count Y (u + k + 1 - R) R : ℝ) = β k * (R * m) := fun k => by
    simp only [β, m, window]
    field_simp
  have hLHS : (∑ i ∈ range R, ∑ f : T, (count (Y ∩ (((i : ℤ), f) +ᵥ Y)) u S : ℝ)) =
      (R * m) * ∑ k ∈ range S, b k * β k := by
    have := sum_count_inter_vadd Y u S R
    have h' : (∑ i ∈ range R, ∑ f : T, (count (Y ∩ (((i : ℤ), f) +ᵥ Y)) u S : ℝ)) =
        ∑ k ∈ range S, b k * (count Y (u + k + 1 - R) R : ℝ) := by
      have h'' := congrArg (Nat.cast : ℕ → ℝ) this
      push_cast at h''
      exact h''
    rw [h', mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [hcount]
    ring
  -- Split off the mean and bound the rest by Cauchy–Schwarz.
  set Xs := ∑ k ∈ range S, b k * (β k - a)
  have hsplit : ∑ k ∈ range S, b k * β k = a * (a * (S * m)) + Xs := by
    simp only [Xs, mul_sub, sum_sub_distrib, ← sum_mul, hsumb]
    ring
  have hb2 : ∑ k ∈ range S, b k ^ 2 ≤ S * m ^ 2 := by
    calc ∑ k ∈ range S, b k ^ 2 ≤ ∑ _k ∈ range S, m ^ 2 :=
          sum_le_sum fun k _ => pow_le_pow_left₀ (hb0 k) (hbm k) 2
      _ = S * m ^ 2 := by simp
  have hV : ∑ k ∈ range S, (β k - a) ^ 2 = S * V := by
    simp only [V, lagVariance, β, a]
    field_simp
  have hCS : Xs ^ 2 ≤ (S * m) ^ 2 * V := by
    calc Xs ^ 2 ≤ (∑ k ∈ range S, b k ^ 2) * ∑ k ∈ range S, (β k - a) ^ 2 :=
          sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (S * m ^ 2) * (S * V) := by
          rw [hV]
          exact mul_le_mul_of_nonneg_right hb2 (by positivity [lagVariance_nonneg Y u S R])
      _ = (S * m) ^ 2 * V := by ring
  have hX : Xs ≤ S * m * √V := by
    have h1 := Real.abs_le_sqrt hCS
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at h1
    exact (le_abs_self _).trans h1
  rw [hLHS, hsplit, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hX (by positivity : (0 : ℝ) ≤ R * m)]

end TailDensity
