import Mathematics.Combinatorics.Additive.TailDensity.Upper

/-!
# The increment inside one window

This file formalizes Lemma 6 of `Research/Erdos/P0336/density-growth.md`. Inside a window where layer `Y` has
density `a`, the next layer gains `Δ ≥ δ₀/13 - ξ/(12 δ₀)`, provided the averaged correlation is
squeezed between the lower bound of Lemma 4, summed over a dense set of short lags, and the upper
bound `a² + ξ₃` of Lemma 5.

The algebra (`increment_ge`) follows the note's proof in three named steps.

* `increment_of_corr_neg`: the lower bound `q = a - 2MΔ - ξ₂` of Lemma 4 is negative. Then
  `Δ > δ₀/6 - ξ₂/6`, which is stronger than the claim.
* `mul_increment_ge`: `q ≥ 0`, so the bound applies to `q` itself. Then
  `(12 a²/δ₀) Δ ≥ (1 - δ₀/25) a² - ξ`, using the main-term bound `main_term_ge`.
* `increment_of_numerator`: dividing by `12 a²/δ₀`. The note treats a negative numerator
  `(1 - δ₀/25) a² - ξ` separately; here `Δ ≥ 0` absorbs that case in the previous step, where
  `2pM` is enlarged to `12 a²/δ₀` before any division.

`window_increment_ge` states Lemma 6 for the counts of a window `[u, u + S)` and a lag band
`[0, R) × T`. It applies Lemma 4 (`count_inter_vadd_ge`) at each lag of `U` in the band,
sums those lags with `count_mul_le_sum_corr`, and compares the sum with Lemma 5
(`avg_corr_le`). Its errors are `ξ₁` from the density of the lags, `ξ₂ = 20 M² C / S`, and
`ξ₃ = √V` for the lag variance `V`. The note's `ξ₂ = 7M(D + C)/S` changes form because the
formal Lemma 4 bounds its edge term by `5 ℓ² C |T|` with `ℓ ≤ 2M`. `exists_letters_bound_band`
supplies the letter height `C` for the lags of Lemma 3 (`exists_short_lags`).
-/

namespace TailDensity

section Algebra

/-- The main term of Lemma 6: `min(1, 2a)·a - a² ≥ (1 - δ₀/25) a²` for `a ≤ 1/2 + δ₀/100`. -/
theorem main_term_ge {δ₀ a : ℝ} (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1 / 2) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1 / 2 + δ₀ / 100) :
    (1 - δ₀ / 25) * a ^ 2 ≤ min 1 (2 * a) * a - a ^ 2 := by
  rcases le_total (2 * a) 1 with h | h
  · -- For `a ≤ 1/2` the main term is `a²`.
    rw [min_eq_right h]
    nlinarith [sq_nonneg a]
  · -- For `a > 1/2` it is `a (1 - a)`, which is large enough once `(2 - δ₀/25) a ≤ 1`.
    rw [min_eq_left h]
    have hx : 0 ≤ 2 - δ₀ / 25 := by linarith
    have hlin : (2 - δ₀ / 25) * a ≤ 1 := by
      calc (2 - δ₀ / 25) * a ≤ (2 - δ₀ / 25) * (1 / 2 + δ₀ / 100) :=
            mul_le_mul_of_nonneg_left ha1 hx
        _ = 1 - (δ₀ / 25) ^ 2 / 4 := by ring
        _ ≤ 1 := by nlinarith [sq_nonneg (δ₀ / 25)]
    have : 0 ≤ a * (1 - (2 - δ₀ / 25) * a) := mul_nonneg ha0 (by linarith)
    nlinarith

/-- Lemma 6 when the correlation lower bound `a - 2MΔ - ξ₂` is negative: then
`Δ > δ₀/6 - ξ₂/6`, using `M ≤ 3a/δ₀`. -/
theorem increment_of_corr_neg {δ₀ a Δ ξ₂ : ℝ} {M : ℕ} (hδ₀ : 0 < δ₀) (ha : δ₀ ≤ a)
    (hΔ : 0 ≤ Δ) (hξ₂ : 0 ≤ ξ₂) (hM : δ₀ * M ≤ 3 * a)
    (hq : a - 2 * M * Δ - ξ₂ < 0) : δ₀ / 6 - ξ₂ / 6 < Δ := by
  have ha0 : 0 < a := hδ₀.trans_le ha
  -- `δ₀ (a - ξ₂) < 2 δ₀ M Δ ≤ 6 a Δ`.
  have h1 : δ₀ * (a - ξ₂) < δ₀ * (2 * M * Δ) := mul_lt_mul_of_pos_left (by linarith) hδ₀
  have h2 : δ₀ * (2 * M * Δ) ≤ 6 * a * Δ := by nlinarith [mul_le_mul_of_nonneg_right hM hΔ]
  -- `a (δ₀ - ξ₂) ≤ δ₀ (a - ξ₂)` because `a ≥ δ₀` and `ξ₂ ≥ 0`.
  have h3 : a * (δ₀ - ξ₂) ≤ δ₀ * (a - ξ₂) := by nlinarith [mul_le_mul_of_nonneg_right ha hξ₂]
  have h4 : a * (δ₀ - ξ₂) < a * (6 * Δ) := by linarith
  have := lt_of_mul_lt_mul_left h4 ha0.le
  linarith

/-- Lemma 6 when the correlation bound reads `(min(1, 2a) - ξ₁) q ≤ a² + ξ₃` for
`q = a - 2MΔ - ξ₂`, which is the case `q ≥ 0`: then `(12 a²/δ₀) Δ ≥ (1 - δ₀/25) a² - ξ`,
written without division. Only `q ≤ 1` is used, so no sign hypothesis on `q` is needed. -/
theorem mul_increment_ge {δ₀ a Δ ξ₁ ξ₂ ξ₃ : ℝ} {M : ℕ} (hδ₀ : 0 < δ₀)
    (hδ₀1 : δ₀ ≤ 1 / 2) (ha : δ₀ ≤ a) (ha1 : a ≤ 1 / 2 + δ₀ / 100) (hΔ : 0 ≤ Δ)
    (hξ₁ : 0 ≤ ξ₁) (hξ₂ : 0 ≤ ξ₂) (hM : δ₀ * M ≤ 3 * a)
    (hcorr : (min 1 (2 * a) - ξ₁) * (a - 2 * M * Δ - ξ₂) ≤ a ^ 2 + ξ₃) :
    δ₀ * ((1 - δ₀ / 25) * a ^ 2 - (ξ₁ + ξ₂ + ξ₃)) ≤ 12 * a ^ 2 * Δ := by
  have ha0 : 0 < a := hδ₀.trans_le ha
  set p := min 1 (2 * a) with hp
  set q := a - 2 * M * Δ - ξ₂ with hqdef
  have hp1 : p ≤ 1 := min_le_left _ _
  have hp2 : p ≤ 2 * a := min_le_right _ _
  have hp0 : 0 ≤ p := le_min zero_le_one (by linarith)
  have hq1 : q ≤ 1 := by
    have : 0 ≤ (M : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg M) hΔ
    linarith
  -- `(p - ξ₁) q ≥ p a - 2pMΔ - ξ₁ - ξ₂`, since `0 ≤ q ≤ 1` and `p ≤ 1`.
  have hξ₁q : ξ₁ * q ≤ ξ₁ := by nlinarith
  have hpξ₂ : p * ξ₂ ≤ ξ₂ := by nlinarith
  have hstep : 2 * p * M * Δ ≥ p * a - a ^ 2 - (ξ₁ + ξ₂ + ξ₃) := by
    have : (p - ξ₁) * q = p * a - 2 * p * M * Δ - p * ξ₂ - ξ₁ * q := by
      simp only [hqdef]; ring
    linarith
  -- `2 p M ≤ 4 a M ≤ 12 a²/δ₀`, so `δ₀ · 2pMΔ ≤ 12 a² Δ`.
  have hpM : δ₀ * (2 * p * M) ≤ 12 * a ^ 2 := by
    have h1 : δ₀ * (2 * p * M) ≤ δ₀ * (2 * (2 * a) * M) := by
      have : 0 ≤ δ₀ * (M : ℝ) := mul_nonneg hδ₀.le (Nat.cast_nonneg M)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 4 * a)]
  have hmain := main_term_ge hδ₀ hδ₀1 ha0.le ha1
  calc δ₀ * ((1 - δ₀ / 25) * a ^ 2 - (ξ₁ + ξ₂ + ξ₃))
      ≤ δ₀ * (p * a - a ^ 2 - (ξ₁ + ξ₂ + ξ₃)) := by gcongr
    _ ≤ δ₀ * (2 * p * M * Δ) := by gcongr
    _ = δ₀ * (2 * p * M) * Δ := by ring
    _ ≤ 12 * a ^ 2 * Δ := mul_le_mul_of_nonneg_right hpM hΔ

/-- Dividing out `12 a²/δ₀`, then using `a ≥ δ₀` in the error term and `δ₀ ≤ 1/2` in the
constant.

The note splits off the case where the numerator `(1 - δ₀/25) a² - ξ` is negative, because it
divides `2pMΔ ≥ numerator` by `2pM` before enlarging `2pM` to `12 a²/δ₀`. Here the enlargement
comes first (`mul_increment_ge`), where `Δ ≥ 0` covers that case, so the division
below holds for a numerator of either sign. -/
theorem increment_of_numerator {δ₀ a Δ ξ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1 / 2)
    (ha : δ₀ ≤ a) (hξ : 0 ≤ ξ)
    (hmul : δ₀ * ((1 - δ₀ / 25) * a ^ 2 - ξ) ≤ 12 * a ^ 2 * Δ) :
    δ₀ / 13 - ξ / (12 * δ₀) ≤ Δ := by
  have ha0 : 0 < a := hδ₀.trans_le ha
  -- The note's constant: `(1 - δ₀/25)/12 ≥ 49/600 > 1/13`.
  have hconst : δ₀ / 13 ≤ (1 - δ₀ / 25) * δ₀ / 12 := by nlinarith
  -- `Δ ≥ δ₀ ((1 - δ₀/25) a² - ξ)/(12 a²)`.
  have hΔ' : (1 - δ₀ / 25) * δ₀ / 12 - ξ * δ₀ / (12 * a ^ 2) ≤ Δ := by
    have : (1 - δ₀ / 25) * δ₀ / 12 - ξ * δ₀ / (12 * a ^ 2) =
        δ₀ * ((1 - δ₀ / 25) * a ^ 2 - ξ) / (12 * a ^ 2) := by
      field_simp
    rw [this, div_le_iff₀ (by positivity)]
    linarith
  -- `ξ δ₀/(12 a²) ≤ ξ/(12 δ₀)` because `a² ≥ δ₀²`.
  have hδa : ξ * δ₀ / (12 * a ^ 2) ≤ ξ / (12 * δ₀) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : δ₀ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hδ₀.le ha 2
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 12 * ξ)]
  linarith

/-- **Lemma 6 (the increment, constant `δ₀/13`).** Suppose `0 < δ₀ ≤ 1/2`,
`δ₀ ≤ a ≤ 1/2 + δ₀/100`, `M ≤ 2a/δ₀ + 1`, and `Δ ≥ 0`. If the lags fill a proportion
`min(1, 2a) - ξ₁` of the band, each correlates to at least `a - 2MΔ - ξ₂`, and the average
correlation is at most `a² + ξ₃`, then `Δ ≥ δ₀/13 - ξ/(12 δ₀)` with `ξ = ξ₁ + ξ₂ + ξ₃`. -/
theorem increment_ge {δ₀ a Δ ξ₁ ξ₂ ξ₃ : ℝ} {M : ℕ} (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1 / 2)
    (ha : δ₀ ≤ a) (ha1 : a ≤ 1 / 2 + δ₀ / 100) (hM : (M : ℝ) ≤ 2 * a / δ₀ + 1)
    (hΔ : 0 ≤ Δ) (hξ₁ : 0 ≤ ξ₁) (hξ₂ : 0 ≤ ξ₂) (hξ₃ : 0 ≤ ξ₃)
    (hcorr : (min 1 (2 * a) - ξ₁) * max 0 (a - 2 * M * Δ - ξ₂) ≤ a ^ 2 + ξ₃) :
    δ₀ / 13 - (ξ₁ + ξ₂ + ξ₃) / (12 * δ₀) ≤ Δ := by
  -- `M ≤ 2a/δ₀ + 1 ≤ 3a/δ₀` because `a ≥ δ₀`.
  have hM3 : δ₀ * M ≤ 3 * a := by
    have := mul_le_mul_of_nonneg_left hM hδ₀.le
    rw [mul_add, mul_div_cancel₀ _ hδ₀.ne'] at this
    linarith
  rcases lt_or_ge (a - 2 * M * Δ - ξ₂) 0 with hq | hq
  · -- The lower bound is negative: `Δ > δ₀/6 - ξ₂/6`.
    have h := increment_of_corr_neg hδ₀ ha hΔ hξ₂ hM3 hq
    have hξ : ξ₂ / 6 ≤ (ξ₁ + ξ₂ + ξ₃) / (12 * δ₀) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith
  · rw [max_eq_right hq] at hcorr
    exact increment_of_numerator hδ₀ hδ₀1 ha (by positivity)
      (mul_increment_ge hδ₀ hδ₀1 ha ha1 hΔ hξ₁ hξ₂ hM3 hcorr)

/-- The note's choice `M = ⌈2a/δ₀⌉` satisfies `M ≤ 2a/δ₀ + 1`. -/
theorem ceil_le_add_one {δ₀ a : ℝ} (hδ₀ : 0 < δ₀) (ha : 0 ≤ a) :
    (⌈2 * a / δ₀⌉₊ : ℝ) ≤ 2 * a / δ₀ + 1 :=
  (Nat.ceil_lt_add_one (by positivity)).le

end Algebra

section Window

open Finset Pointwise

variable {T : Type*} [Fintype T] [AddCommGroup T]

/-- Lags of `U` in the band `[0, R) × T` whose correlation is each at least `q` contribute at
least `count U 0 R · q` to the correlation summed over the band. -/
theorem count_mul_le_sum_corr {Y U : Set (ℤ × T)} (u : ℤ) (S R : ℕ) {q : ℝ}
    (hU : ∀ g ∈ U, 0 ≤ g.1 → g.1 < R → q ≤ count (Y ∩ (g +ᵥ Y)) u S) :
    (count U 0 R : ℝ) * q ≤
      ∑ i ∈ range R, ∑ f : T, (count (Y ∩ (((i : ℤ), f) +ᵥ Y)) u S : ℝ) := by
  classical
  -- `count U 0 R` counts the lags `(i, f)` of the band that lie in `U`.
  have hcount : (count U 0 R : ℝ) =
      ∑ i ∈ range R, ∑ f : T, if ((i : ℤ), f) ∈ U then (1 : ℝ) else 0 := by
    rw [count]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [fiber_eq_card, card_filter]
    push_cast
    simp only [zero_add]
  rw [hcount, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [sum_mul]
  refine sum_le_sum fun f _ => ?_
  split_ifs with h
  · rw [one_mul]
    exact hU _ h (by simp) (by simpa using hi)
  · rw [zero_mul]
    exact Nat.cast_nonneg _

/-- The lags of `U ⊆ ℓ • (X - X)` in the band `[0, R) × T` share one bound `C` on the height of
their letters: the note's `C(R)`. With `ℓ = 2M - 1` this turns the lags of Lemma 3
(`exists_short_lags`) into the hypothesis `hU` of `window_increment_ge`. -/
theorem exists_letters_bound_band {X U : Set (ℤ × T)} {ℓ : ℕ}
    (hU : U ⊆ ℓ • (X - X)) (R : ℕ) :
    ∃ C : ℕ, ∀ g ∈ U, 0 ≤ g.1 → g.1 < R → g ∈ ℓ • (letters X C - letters X C) := by
  classical
  set band : Finset (ℤ × T) := (range R ×ˢ (univ : Finset T)).image fun p => ((p.1 : ℤ), p.2)
  obtain ⟨C, hC⟩ := exists_letters_bound_finset X ℓ (band.filter (· ∈ U))
    fun g hg => hU (mem_filter.mp hg).2
  refine ⟨C, fun g hg h0 hgR =>
    hC g (mem_filter.mpr ⟨mem_image.mpr ⟨(g.1.toNat, g.2), ?_, ?_⟩, hg⟩)⟩
  · simp only [mem_product, mem_range, mem_univ, and_true]
    omega
  · ext <;> simp [Int.toNat_of_nonneg h0]

/-- **Lemma 6 in a window.** Let `Y ⊆ Y'` with `x + Y ⊆ Y'` for `x ∈ X`, and let `a` and `a'`
be the densities of `Y` and `Y'` in the window `[u, u + S)`. Suppose every lag of `U` in the band
`[0, R) × T` is a word of length at most `2M` in letters of `X` of height at most `C`, and that
these lags fill a proportion `min(1, 2a) - ξ₁` of the band. If `0 < δ₀ ≤ 1/2`,
`δ₀ ≤ a ≤ 1/2 + δ₀/100`, and `M ≤ 2a/δ₀ + 1`, then
`a' - a ≥ δ₀/13 - (ξ₁ + 20 M² C/S + √V)/(12 δ₀)`, where `V` is the lag variance of Lemma 5. -/
theorem window_increment_ge [Nonempty T] {X Y Y' U : Set (ℤ × T)} (hYY' : Y ⊆ Y')
    (hXY : ∀ x ∈ X, x +ᵥ Y ⊆ Y') {C M : ℕ} {u : ℤ} {S R : ℕ} (hS : 0 < S) (hR : 0 < R)
    (hU : ∀ g ∈ U, 0 ≤ g.1 → g.1 < R → ∃ ℓ ≤ 2 * M, g ∈ ℓ • (letters X C - letters X C))
    {δ₀ ξ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1 / 2) (ha : δ₀ ≤ window Y u S)
    (ha1 : window Y u S ≤ 1 / 2 + δ₀ / 100) (hM : (M : ℝ) ≤ 2 * window Y u S / δ₀ + 1)
    (hξ₁ : 0 ≤ ξ₁)
    (hlags : (min 1 (2 * window Y u S) - ξ₁) * (R * Fintype.card T) ≤ count U 0 R) :
    δ₀ / 13 - (ξ₁ + 20 * M ^ 2 * C / S + √(lagVariance Y u S R)) / (12 * δ₀) ≤
      window Y' u S - window Y u S := by
  set m : ℝ := (Fintype.card T : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  set a := window Y u S
  set a' := window Y' u S
  set ξ₂ : ℝ := 20 * M ^ 2 * C / S
  set V := lagVariance Y u S R
  have hΔ : 0 ≤ a' - a := sub_nonneg.mpr (window_mono hYY' u S)
  have hcY : (count Y u S : ℝ) = a * (S * m) := by
    simp only [a, m, window]
    field_simp
  have hcY' : (count Y' u S : ℝ) = a' * (S * m) := by
    simp only [a', m, window]
    field_simp
  set q := a - 2 * M * (a' - a) - ξ₂
  -- Lemma 4 at each lag of `U` in the band, in densities: the correlation is at least `q`.
  have hlag : ∀ g ∈ U, 0 ≤ g.1 → g.1 < R →
      max 0 q * (S * m) ≤ count (Y ∩ (g +ᵥ Y)) u S := by
    intro g hg h0 hgR
    rcases le_total q 0 with hq | hq
    · rw [max_eq_left hq, zero_mul]
      exact Nat.cast_nonneg _
    rw [max_eq_right hq]
    obtain ⟨ℓ, hℓ, hgℓ⟩ := hU g hg h0 hgR
    have h4 : (count Y u S : ℝ) - ℓ * ((count Y' u S : ℝ) - count Y u S) -
        5 * ℓ ^ 2 * C * m ≤ count (Y ∩ (g +ᵥ Y)) u S := by
      have := (Int.cast_le (R := ℝ)).mpr (count_inter_vadd_ge hXY hgℓ u S)
      push_cast at this
      exact this
    have hℓr : (ℓ : ℝ) ≤ 2 * M := by exact_mod_cast hℓ
    have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
    -- At most `2M` window increments, since each is `a' - a ≥ 0`.
    have hinc : (ℓ : ℝ) * ((count Y' u S : ℝ) - count Y u S) ≤ 2 * M * (a' - a) * (S * m) := by
      rw [hcY, hcY']
      calc (ℓ : ℝ) * (a' * (S * m) - a * (S * m)) = ℓ * ((a' - a) * (S * m)) := by ring
        _ ≤ 2 * M * ((a' - a) * (S * m)) := by gcongr
        _ = 2 * M * (a' - a) * (S * m) := by ring
    -- The edge term `5 ℓ² C |T|` is at most `ξ₂ S |T|`.
    have hedge : 5 * (ℓ : ℝ) ^ 2 * C * m ≤ ξ₂ * (S * m) := by
      have hξ₂ : ξ₂ * (S * m) = 5 * (2 * M) ^ 2 * C * m := by
        simp only [ξ₂]
        field_simp
        ring
      rw [hξ₂]
      gcongr
    calc q * (S * m) = a * (S * m) - 2 * M * (a' - a) * (S * m) - ξ₂ * (S * m) := by ring
      _ ≤ count (Y ∩ (g +ᵥ Y)) u S := by linarith
  -- The lags of `U` against Lemma 5: `(min(1, 2a) - ξ₁) · max 0 q ≤ a² + √V`.
  have hcorr : (min 1 (2 * a) - ξ₁) * max 0 q ≤ a ^ 2 + √V := by
    have hsum := count_mul_le_sum_corr u S R hlag
    have h5 := avg_corr_le Y u hS hR
    rw [div_le_iff₀ (by positivity)] at h5
    have hscale : (min 1 (2 * a) - ξ₁) * max 0 q * ((R * m) * (S * m)) ≤
        (a ^ 2 + √V) * ((R * m) * (S * m)) :=
      calc (min 1 (2 * a) - ξ₁) * max 0 q * ((R * m) * (S * m))
          = (min 1 (2 * a) - ξ₁) * (R * m) * (max 0 q * (S * m)) := by ring
        _ ≤ count U 0 R * (max 0 q * (S * m)) :=
          mul_le_mul_of_nonneg_right hlags (by positivity)
        _ ≤ _ := hsum
        _ ≤ (a ^ 2 + √V) * ((R * m) * (S * m)) := h5
    exact le_of_mul_le_mul_right hscale (by positivity)
  exact increment_ge hδ₀ hδ₀1 ha ha1 hM hΔ hξ₁ (by positivity) (Real.sqrt_nonneg V) hcorr

end Window

end TailDensity
