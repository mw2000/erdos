import Mathematics.Combinatorics.Additive.TailDensity.WindowEnergy

/-!
# One window homogeneous in every layer

This file formalizes Lemma 7 of `Research/Erdos/P0336/density-growth.md`: there is one scale `i` and one window
start `u` at which every layer has small `lagVariance` and the top layer is close to its
density.

The statement differs from the note in how the long window enters.

* The note takes the windows of length `S` inside a long window `V₀ = [u₀, u₀ + Λ)`. Here the
  starts are `u₀, …, u₀ + N - 1` for every scale, and the long window is `[u₀, u₀ + N + R_P)`,
  where `R_P` is the largest scale.
* The note derives the lower bound on every window from (P) and the upper bound on the long
  window from (Q). Here both are explicit hypotheses, `hlow` and `hhigh`, which a caller gets
  from `density_sub_le_window` and `frequently_window_le`.
* The note uses Markov's inequality twice, with fractions `1/4` and `3/8`. Here one weighted
  pigeonhole (`exists_both_le_of_sum_le`) gives both bounds at twice their averages.

The bounds are explicit: with `E = scaleError Rs N P`, the window has total variance at most
`2 L (N + E) / (P N)` over `L` layers, and the top layer has window density at most
`d + 3η + 2 R_P (d + η) / N`. Both error terms are small when `P` is large, consecutive scales
are far apart, and `N` is large compared with `R_P`.
-/

namespace TailDensity

open Finset

variable {T : Type*} [Fintype T]

/-- If two nonnegative sequences have sums at most `A > 0` and `B > 0` over `N` terms, some term
has both values at most twice their averages. -/
theorem exists_both_le_of_sum_le {N : ℕ} (hN : 0 < N) {f g : ℕ → ℝ} (hf : ∀ u < N, 0 ≤ f u)
    (hg : ∀ u < N, 0 ≤ g u) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hfA : ∑ u ∈ range N, f u ≤ A) (hgB : ∑ u ∈ range N, g u ≤ B) :
    ∃ u < N, f u ≤ 2 * A / N ∧ g u ≤ 2 * B / N := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum : ∑ u ∈ range N, (f u / A + g u / B) ≤ ∑ _u ∈ range N, (2 / N : ℝ) := by
    rw [sum_add_distrib, ← sum_div, ← sum_div]
    simp only [sum_const, card_range, nsmul_eq_mul]
    rw [show (N : ℝ) * (2 / N) = 2 by field_simp]
    have h1 : (∑ u ∈ range N, f u) / A ≤ 1 := (div_le_one₀ hA).mpr hfA
    have h2 : (∑ u ∈ range N, g u) / B ≤ 1 := (div_le_one₀ hB).mpr hgB
    linarith
  obtain ⟨u, hu, hle⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hN.ne') hsum
  rw [mem_range] at hu
  have hfa : 0 ≤ f u / A := div_nonneg (hf u hu) hA.le
  have hgb : 0 ≤ g u / B := div_nonneg (hg u hu) hB.le
  refine ⟨u, hu, ?_, ?_⟩
  · have h : f u / A ≤ 2 / N := by linarith
    rw [div_le_iff₀ hA] at h
    linarith [show 2 / (N : ℝ) * A = 2 * A / N by ring]
  · have h : g u / B ≤ 2 / N := by linarith
    rw [div_le_iff₀ hB] at h
    linarith [show 2 / (N : ℝ) * B = 2 * B / N by ring]

/-- The windows of length `S` starting at `u₀, …, u₀ + N - 1` have, together, at most the count
of the window `[u₀, u₀ + N + L)` for any `L ≥ S`. -/
theorem sum_window_le [Nonempty T] (Y : Set (ℤ × T)) (u₀ : ℤ) (N : ℕ) {S L : ℕ} (hS : 0 < S)
    (hSL : S ≤ L) :
    ∑ u ∈ range N, window Y (u₀ + u) S ≤ (N + L) * window Y u₀ (N + L) := by
  have hm : (0 : ℝ) < Fintype.card T := Nat.cast_pos.mpr Fintype.card_pos
  have hSr : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hle : ∑ j ∈ range S, count Y (u₀ + j) N ≤ S * count Y u₀ (N + L) := by
    calc ∑ j ∈ range S, count Y (u₀ + j) N ≤ ∑ _j ∈ range S, count Y u₀ (N + L) :=
          sum_le_sum fun j hj => by
            rw [mem_range] at hj
            exact count_le_of_subwindow Y (by omega) (by push_cast; omega)
      _ = S * count Y u₀ (N + L) := by simp
  have hc : (∑ u ∈ range N, (count Y (u₀ + u) S : ℝ)) ≤ S * count Y u₀ (N + L) := by
    have h := (sum_count_comm Y u₀ N S).trans_le hle
    exact_mod_cast h
  have hsum : ∑ u ∈ range N, window Y (u₀ + u) S =
      (∑ u ∈ range N, (count Y (u₀ + u) S : ℝ)) / (S * Fintype.card T) := by
    simp only [window]
    rw [sum_div]
  have hNL : (0 : ℝ) < ((N + L : ℕ) : ℝ) := by
    have : 0 < N + L := by omega
    exact_mod_cast this
  have hw : (N + L : ℝ) * window Y u₀ (N + L) = count Y u₀ (N + L) / Fintype.card T := by
    simp only [window]
    have e : ((N + L : ℕ) : ℝ) = N + L := by push_cast; rfl
    rw [← e]
    field_simp
  rw [hsum, hw, div_le_iff₀ (by positivity)]
  calc (∑ u ∈ range N, (count Y (u₀ + u) S : ℝ)) ≤ S * count Y u₀ (N + L) := hc
    _ = count Y u₀ (N + L) / Fintype.card T * (S * Fintype.card T) := by field_simp

/-- The error from a chain of scales `Rs 0, …, Rs P` over `N` starts. -/
noncomputable def scaleError (Rs : ℕ → ℕ) (N P : ℕ) : ℝ :=
  ∑ i ∈ range P, (2 * N * Rs i / Rs (i + 1) + (Rs (i + 1) + Rs i))

theorem scaleError_nonneg (Rs : ℕ → ℕ) (N P : ℕ) : 0 ≤ scaleError Rs N P := by
  unfold scaleError
  exact sum_nonneg fun i _ => by positivity

/-- **Energies telescope.** Over the chain of scales, one layer's variances add up to at most
`N + scaleError`. -/
theorem sum_scales_lagVariance_le [Nonempty T] (Y : Set (ℤ × T)) (u₀ : ℤ) (N P : ℕ)
    (Rs : ℕ → ℕ) (hRs : ∀ i, 0 < Rs i) :
    ∑ i ∈ range P, ∑ u ∈ range N, lagVariance Y (u₀ + u) (Rs (i + 1)) (Rs i) ≤
      N + scaleError Rs N P := by
  have ht := sum_range_sub' (fun i => energy Y u₀ N (Rs i)) P
  beta_reduce at ht
  calc ∑ i ∈ range P, ∑ u ∈ range N, lagVariance Y (u₀ + u) (Rs (i + 1)) (Rs i)
      ≤ ∑ i ∈ range P, (energy Y u₀ N (Rs i) - energy Y u₀ N (Rs (i + 1))
          + 2 * N * Rs i / Rs (i + 1) + (Rs (i + 1) + Rs i)) :=
        sum_le_sum fun i _ => sum_lagVariance_le Y u₀ N (hRs _) (hRs _)
    _ = (energy Y u₀ N (Rs 0) - energy Y u₀ N (Rs P)) + scaleError Rs N P := by
        rw [scaleError, ← ht, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
    _ ≤ N + scaleError Rs N P := by
        linarith [energy_le Y u₀ N (Rs 0), energy_nonneg Y u₀ N (Rs P)]

/-- **Lemma 7.** Let `Y 0, …, Y (L - 1)` be layers and `top` a set whose windows of every scale
at the starts `u₀, …, u₀ + N - 1` have density at least `d - η`, while the long window
`[u₀, u₀ + N + R_P)` has density at most `d + η`. Then one scale `i < P` and one start `u < N`
give a window `[u₀ + u, u₀ + u + Rs (i + 1))` in which, at lag scale `Rs i`,

* the layers' variances total at most `2 L (N + scaleError Rs N P) / (P N)`, and
* `top` has density at most `d + 3η + 2 R_P (d + η) / N`. -/
theorem exists_homogeneous_window [Nonempty T] (Y : ℕ → Set (ℤ × T)) {L : ℕ} (hL : 0 < L)
    (top : Set (ℤ × T)) {d η : ℝ} (hη : 0 < η) (u₀ : ℤ) {N P : ℕ} (hN : 0 < N) (hP : 0 < P)
    (Rs : ℕ → ℕ) (hRs : ∀ i, 0 < Rs i) (hmono : ∀ i < P, Rs (i + 1) ≤ Rs P)
    (hlow : ∀ i < P, ∀ u < N, d - η ≤ window top (u₀ + u) (Rs (i + 1)))
    (hhigh : window top u₀ (N + Rs P) ≤ d + η) :
    ∃ i < P, ∃ u < N,
      ∑ j ∈ range L, lagVariance (Y j) (u₀ + u) (Rs (i + 1)) (Rs i) ≤
          2 * L * (N + scaleError Rs N P) / (P * N) ∧
        window top (u₀ + u) (Rs (i + 1)) ≤ d + 3 * η + 2 * Rs P * (d + η) / N := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hPr : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hE := scaleError_nonneg Rs N P
  set E := scaleError Rs N P
  set F : ℕ → ℕ → ℝ := fun i u => ∑ j ∈ range L, lagVariance (Y j) (u₀ + u) (Rs (i + 1)) (Rs i)
  -- Choose the scale: summed over all layers, the variances total at most `L (N + E)`.
  have hall : ∑ i ∈ range P, ∑ u ∈ range N, F i u ≤ ∑ _i ∈ range P, L * (N + E) / P := by
    calc ∑ i ∈ range P, ∑ u ∈ range N, F i u
        = ∑ j ∈ range L, ∑ i ∈ range P, ∑ u ∈ range N,
            lagVariance (Y j) (u₀ + u) (Rs (i + 1)) (Rs i) := by
          simp only [F]
          calc ∑ i ∈ range P, ∑ u ∈ range N, ∑ j ∈ range L,
                lagVariance (Y j) (u₀ + u) (Rs (i + 1)) (Rs i)
              = ∑ i ∈ range P, ∑ j ∈ range L, ∑ u ∈ range N,
                  lagVariance (Y j) (u₀ + u) (Rs (i + 1)) (Rs i) :=
                sum_congr rfl fun i _ => sum_comm
            _ = _ := sum_comm
      _ ≤ ∑ _j ∈ range L, (N + E) :=
          sum_le_sum fun j _ => sum_scales_lagVariance_le (Y j) u₀ N P Rs hRs
      _ = ∑ _i ∈ range P, L * (N + E) / P := by
          simp only [sum_const, card_range, nsmul_eq_mul]
          field_simp
  obtain ⟨i, hi, hFi⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hP.ne') hall
  rw [mem_range] at hi
  -- Choose the start: both the variance and the excess density of `top` are small on average.
  set S := Rs (i + 1)
  set g : ℕ → ℝ := fun u => window top (u₀ + u) S - (d - η)
  have hd : 0 ≤ d + η := (window_nonneg top u₀ _).trans hhigh
  have hg0 : ∀ u < N, 0 ≤ g u := fun u hu => by
    simp only [g]
    linarith [hlow i hi u hu]
  have hF0 : ∀ u < N, 0 ≤ F i u := fun u _ =>
    sum_nonneg fun j _ => lagVariance_nonneg _ _ _ _
  -- The excess density totals at most `2 N η + R_P (d + η)`.
  have hgsum : ∑ u ∈ range N, g u ≤ 2 * N * η + Rs P * (d + η) := by
    have hw := sum_window_le top u₀ N (hRs (i + 1)) (hmono i hi)
    have hNP : (0 : ℝ) ≤ N + Rs P := by positivity
    have h2 := mul_le_mul_of_nonneg_left hhigh hNP
    simp only [g, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    nlinarith
  have hA : 0 < L * (N + E) / P := by positivity
  have hB : 0 < 2 * N * η + Rs P * (d + η) := by positivity
  obtain ⟨u, hu, hFu, hgu⟩ := exists_both_le_of_sum_le hN hF0 hg0 hA hB hFi hgsum
  refine ⟨i, hi, u, hu, ?_, ?_⟩
  · calc F i u ≤ 2 * (L * (N + E) / P) / N := hFu
      _ = 2 * L * (N + E) / (P * N) := by field_simp
  · have e : 2 * (2 * N * η + Rs P * (d + η)) / N = 4 * η + 2 * Rs P * (d + η) / N := by
      field_simp
      ring
    simp only [g] at hgu
    linarith

end TailDensity
