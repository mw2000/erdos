import Mathematics.Combinatorics.Additive.TailDensity.Upper
import Mathlib.Algebra.BigOperators.Field

/-!
# Variance is bounded by an energy drop

This file proves the single-layer estimate behind Lemma 7 of `Research/Erdos/P0336/density-growth.md`.

Fix a start `u₀` and `N` window starts `u₀, …, u₀ + N - 1`. The *energy* of `Y` at scale `R`
is `∑_{u < N} Y(u₀ + u, R)²`. All scales use the same `N` starts, so energies telescope over a
chain of scales.

`sum_lagVariance_le` bounds the total `lagVariance` (Lemma 5's variance, at lag `R` in windows of
length `S`) over the `N` starts by the energy drop from scale `R` to scale `S`, plus
`2 N R / S + (S + R)`.

The shifted starts are accounted for explicitly. `lagVariance Y u S R` averages over the starts
`u + k + 1 - R` for `k < S`, so its sum over `u` reads the scale-`R` energy at starts shifted
by `k + 1 - R`, where `|k + 1 - R| ≤ S + R`. Each shift costs at most `S + R` in total
(`abs_sum_shift_le`). The mean of the shifted windows differs from the window's own density by
at most `R / S` (`abs_sum_window_shift_sub_le`), which gives the `2 N R / S` term.
-/

namespace TailDensity

open Finset

variable {T : Type*} [Fintype T]

/-- The energy of `Y` at scale `R` over the starts `u₀, …, u₀ + N - 1`. -/
noncomputable def energy (Y : Set (ℤ × T)) (u₀ : ℤ) (N R : ℕ) : ℝ :=
  ∑ u ∈ range N, window Y (u₀ + u) R ^ 2

theorem energy_nonneg (Y : Set (ℤ × T)) (u₀ : ℤ) (N R : ℕ) : 0 ≤ energy Y u₀ N R := by
  unfold energy
  positivity

theorem energy_le (Y : Set (ℤ × T)) (u₀ : ℤ) (N R : ℕ) : energy Y u₀ N R ≤ N := by
  unfold energy
  calc ∑ u ∈ range N, window Y (u₀ + u) R ^ 2 ≤ ∑ _u ∈ range N, (1 : ℝ) :=
        sum_le_sum fun u _ => pow_le_one₀ (window_nonneg _ _ _) (window_le_one _ _ _)
    _ = N := by simp

omit [Fintype T] in
/-- Shifting a sum of `N` values in `[0, 1]` by `d` changes it by at most `|d|`. -/
theorem abs_sum_shift_le (f : ℤ → ℝ) (hf0 : ∀ t, 0 ≤ f t) (hf1 : ∀ t, f t ≤ 1) (a d : ℤ)
    (N : ℕ) : |∑ u ∈ range N, f (a + d + u) - ∑ u ∈ range N, f (a + u)| ≤ |d| := by
  wlog hd : 0 ≤ d generalizing a d
  · have := this (a + d) (-d) (by omega)
    rw [abs_sub_comm, abs_neg] at this
    simpa using this
  obtain ⟨e, rfl⟩ : ∃ e : ℕ, d = e := ⟨d.toNat, by omega⟩
  have hsum : ∀ (b : ℤ) (n : ℕ), 0 ≤ ∑ u ∈ range n, f (b + u) ∧ ∑ u ∈ range n, f (b + u) ≤ n :=
    fun b n => ⟨sum_nonneg fun u _ => hf0 _,
      (sum_le_sum fun (u : ℕ) _ => hf1 (b + (u : ℤ))).trans_eq (by simp : ∑ _u ∈ range n, (1 : ℝ) = n)⟩
  -- Both sums are pieces of the sum over `e + N = N + e` consecutive starts.
  have h1 := sum_range_add (fun u : ℕ => f (a + u)) e N
  have h2 := sum_range_add (fun u : ℕ => f (a + u)) N e
  rw [Nat.add_comm N e] at h2
  have s1 : ∑ x ∈ range N, f (a + ((e + x : ℕ) : ℤ)) = ∑ u ∈ range N, f (a + e + u) :=
    sum_congr rfl fun x _ => by push_cast; ring_nf
  have s2 : ∑ x ∈ range e, f (a + ((N + x : ℕ) : ℤ)) = ∑ u ∈ range e, f (a + N + u) :=
    sum_congr rfl fun x _ => by push_cast; ring_nf
  rw [s1] at h1
  rw [s2] at h2
  obtain ⟨p1, q1⟩ := hsum a e
  obtain ⟨p2, q2⟩ := hsum (a + N) e
  have he : ((|(e : ℤ)| : ℤ) : ℝ) = e := by simp
  rw [he, abs_sub_le_iff]
  constructor <;> linarith

/-- Sums of window counts can be read by rows or by columns. -/
theorem sum_count_comm (Y : Set (ℤ × T)) (b : ℤ) (S R : ℕ) :
    ∑ k ∈ range S, count Y (b + k) R = ∑ j ∈ range R, count Y (b + j) S := by
  simp only [count]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  congr 1
  ring

/-- The `S` shifted windows of length `R` used by `lagVariance` have, together, the count of
`R` copies of the window `[u, u + S)`, up to `R² |T|`. -/
theorem abs_sum_count_shift_sub_le (Y : Set (ℤ × T)) (u : ℤ) (S R : ℕ) :
    |(∑ k ∈ range S, (count Y (u + k + 1 - R) R : ℤ)) - R * count Y u S| ≤
      R * (R * Fintype.card T) := by
  have hcomm : ∑ k ∈ range S, (count Y (u + k + 1 - R) R : ℤ) =
      ∑ j ∈ range R, (count Y (u + 1 - R + j) S : ℤ) := by
    have := sum_count_comm Y (u + 1 - R) S R
    have h' : ∑ k ∈ range S, count Y (u + k + 1 - R) R =
        ∑ k ∈ range S, count Y (u + 1 - R + k) R :=
      sum_congr rfl fun k _ => by congr 1; ring
    rw [← h'] at this
    exact_mod_cast this
  rw [hcomm, show (R : ℤ) * count Y u S = ∑ _j ∈ range R, (count Y u S : ℤ) by simp,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ range R, |(count Y (u + 1 - R + j) S : ℤ) - count Y u S|
      ≤ ∑ _j ∈ range R, (R : ℤ) * Fintype.card T := by
        refine sum_le_sum fun j hj => ?_
        rw [mem_range] at hj
        refine (abs_count_sub_count_le Y u _ S).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        rw [abs_le]
        constructor <;> omega
    _ = R * (R * Fintype.card T) := by simp

/-- The mean of the shifted windows is within `R / S` of the window's density. -/
theorem abs_sum_window_shift_sub_le [Nonempty T] (Y : Set (ℤ × T)) (u : ℤ) {S R : ℕ}
    (hS : 0 < S) (hR : 0 < R) :
    |(∑ k ∈ range S, window Y (u + k + 1 - R) R) - S * window Y u S| ≤ R := by
  have hm : (0 : ℝ) < Fintype.card T := Nat.cast_pos.mpr Fintype.card_pos
  have hSr : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hRr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have key := abs_sum_count_shift_sub_le Y u S R
  have key' : |(∑ k ∈ range S, (count Y (u + k + 1 - R) R : ℝ)) - R * count Y u S| ≤
      R * (R * Fintype.card T) := by exact_mod_cast key
  have e : (∑ k ∈ range S, window Y (u + k + 1 - R) R) - S * window Y u S =
      ((∑ k ∈ range S, (count Y (u + k + 1 - R) R : ℝ)) - R * count Y u S) /
        (R * Fintype.card T) := by
    simp only [window]
    rw [← sum_div]
    field_simp
  rw [e, abs_div, abs_of_pos (show (0 : ℝ) < R * Fintype.card T by positivity),
    div_le_iff₀ (by positivity)]
  exact key'

/-- Pointwise: the variance is the mean square of the shifted windows minus the square of the
window's density, up to `2R / S`. -/
theorem lagVariance_le [Nonempty T] (Y : Set (ℤ × T)) (u : ℤ) {S R : ℕ} (hS : 0 < S)
    (hR : 0 < R) :
    lagVariance Y u S R ≤
      (∑ k ∈ range S, window Y (u + k + 1 - R) R ^ 2) / S - window Y u S ^ 2 + 2 * R / S := by
  have hSr : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  set a := window Y u S
  set w : ℕ → ℝ := fun k => window Y (u + k + 1 - R) R
  have ha0 : 0 ≤ a := window_nonneg _ _ _
  have ha1 : a ≤ 1 := window_le_one _ _ _
  set D := ∑ k ∈ range S, w k - S * a
  have hD := abs_le.mp (abs_sum_window_shift_sub_le Y u hS hR)
  have hexp : ∑ k ∈ range S, (w k - a) ^ 2 = ∑ k ∈ range S, w k ^ 2 - S * a ^ 2 - 2 * a * D := by
    have : ∀ k, (w k - a) ^ 2 = w k ^ 2 - 2 * a * w k + a ^ 2 := fun k => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range,
      nsmul_eq_mul, D]
    ring
  have hlin : -(2 * a * D) ≤ 2 * R := by nlinarith
  unfold lagVariance
  rw [show (∑ k ∈ range S, (window Y (u + k + 1 - R) R - a) ^ 2) =
      ∑ k ∈ range S, (w k - a) ^ 2 from rfl, hexp]
  rw [div_le_iff₀ hSr]
  have : ((∑ k ∈ range S, w k ^ 2) / S - a ^ 2 + 2 * R / S) * S =
      ∑ k ∈ range S, w k ^ 2 - S * a ^ 2 + 2 * R := by
    field_simp
  rw [this]
  linarith

/-- **Variance from energy.** Over the starts `u₀, …, u₀ + N - 1`, the total variance at lag `R`
in windows of length `S` is at most the energy drop from scale `R` to scale `S`, plus
`2 N R / S + (S + R)`. -/
theorem sum_lagVariance_le [Nonempty T] (Y : Set (ℤ × T)) (u₀ : ℤ) (N : ℕ) {S R : ℕ}
    (hS : 0 < S) (hR : 0 < R) :
    ∑ u ∈ range N, lagVariance Y (u₀ + u) S R ≤
      energy Y u₀ N R - energy Y u₀ N S + 2 * N * R / S + (S + R) := by
  have hSr : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  set f : ℤ → ℝ := fun t => window Y t R ^ 2
  have hf0 : ∀ t, 0 ≤ f t := fun t => by positivity
  have hf1 : ∀ t, f t ≤ 1 := fun t => pow_le_one₀ (window_nonneg _ _ _) (window_le_one _ _ _)
  -- Each shifted copy of the scale-`R` energy is within `S + R` of the energy itself.
  have hshift : ∀ k ∈ range S,
      ∑ u ∈ range N, f (u₀ + u + k + 1 - R) ≤ energy Y u₀ N R + (S + R) := by
    intro k hk
    rw [mem_range] at hk
    have h := abs_le.mp (abs_sum_shift_le f hf0 hf1 u₀ (k + 1 - R) N)
    have hd : |((k : ℤ) + 1 - R)| ≤ (S + R : ℤ) := by rw [abs_le]; constructor <;> omega
    have hd' : (|((k : ℤ) + 1 - R)| : ℝ) ≤ S + R := by exact_mod_cast hd
    have e : ∑ u ∈ range N, f (u₀ + u + k + 1 - R) = ∑ u ∈ range N, f (u₀ + (k + 1 - R) + u) :=
      sum_congr rfl fun u _ => by congr 1; ring
    rw [e]
    have : (|((k : ℤ) + 1 - R)| : ℝ) = ((|((k : ℤ) + 1 - R)| : ℤ) : ℝ) := by push_cast; rfl
    unfold energy
    linarith
  calc ∑ u ∈ range N, lagVariance Y (u₀ + u) S R
      ≤ ∑ u ∈ range N, ((∑ k ∈ range S, f (u₀ + u + k + 1 - R)) / S
          - window Y (u₀ + u) S ^ 2 + 2 * R / S) :=
        sum_le_sum fun u _ => lagVariance_le Y (u₀ + u) hS hR
    _ = (∑ k ∈ range S, ∑ u ∈ range N, f (u₀ + u + k + 1 - R)) / S
          - energy Y u₀ N S + 2 * N * R / S := by
        rw [sum_add_distrib, sum_sub_distrib, ← sum_div, sum_comm]
        simp only [energy, sum_const, card_range, nsmul_eq_mul]
        ring
    _ ≤ (∑ _k ∈ range S, (energy Y u₀ N R + (S + R))) / S
          - energy Y u₀ N S + 2 * N * R / S := by
        gcongr with k hk
        exact hshift k hk
    _ = energy Y u₀ N R - energy Y u₀ N S + 2 * N * R / S + (S + R) := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        field_simp
        ring

end TailDensity
