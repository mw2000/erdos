import Mathematics.Combinatorics.Additive.TailDensity.Words

/-!
# The correlation lower bound

This file formalizes Lemma 4 of `Research/Erdos/P0336/density-growth.md`.

Fix layers `Y ⊆ Y'` with `x + Y ⊆ Y'` for every `x ∈ X`, and a window `[u, u + S) × T`. The
correlation of `Y` at a lag `g` is the count of `Y ∩ (g + Y)` in the window. Lemma 4 bounds it
below by the count of `Y`, minus `ℓ` times the window's increment `count Y' - count Y`, minus an
edge term, when `g` is a word of length `ℓ` in letters `x - x'` with `x, x' ∈ X` of height at
most `C`.

The proof differs from the note in one respect: it bounds only the part of `Y` that `g + Y`
misses, one letter at a time, instead of a symmetric difference. Moving by one letter `x - x'`
loses at most `count (Y' \ (x + Y))`, which is the window increment up to edges, because
`x' + Y ⊆ Y'`. The main term is then `ℓ` times the increment, matching the note's `2MΔ` at
`ℓ ≤ 2M`, and the edge term is `5 ℓ² C |T|`.
-/

namespace TailDensity

open Finset Pointwise

variable {T : Type*} [Fintype T] [AddCommGroup T]

/-- The elements of `X` of height at most `C`, used as letters of bounded height. -/
def letters (X : Set (ℤ × T)) (C : ℕ) : Set (ℤ × T) :=
  {x | x ∈ X ∧ |x.1| ≤ C}

omit [Fintype T] [AddCommGroup T] in
theorem letters_subset (X : Set (ℤ × T)) (C : ℕ) : letters X C ⊆ X := fun _ h => h.1

omit [Fintype T] [AddCommGroup T] in
theorem letters_mono (X : Set (ℤ × T)) {C C' : ℕ} (h : C ≤ C') : letters X C ⊆ letters X C' :=
  fun _ hx => ⟨hx.1, hx.2.trans (by exact_mod_cast h)⟩

omit [Fintype T] in
/-- Every word in `X - X` uses letters of some bounded height. -/
theorem exists_letters_bound (X : Set (ℤ × T)) :
    ∀ ℓ : ℕ, ∀ g ∈ ℓ • (X - X), ∃ C : ℕ, g ∈ ℓ • (letters X C - letters X C) := by
  intro ℓ
  induction ℓ with
  | zero => exact fun g hg => ⟨0, by simpa using hg⟩
  | succ ℓ ih =>
    intro g hg
    rw [succ_nsmul] at hg
    obtain ⟨h, hh, d, hd, rfl⟩ := Set.mem_add.mp hg
    obtain ⟨x, hx, x', hx', rfl⟩ := Set.mem_sub.mp hd
    obtain ⟨C, hC⟩ := ih h hh
    refine ⟨max C (max x.1.natAbs x'.1.natAbs), ?_⟩
    rw [succ_nsmul]
    refine Set.add_mem_add (Set.nsmul_subset_nsmul_left
      (Set.sub_subset_sub (letters_mono X (le_max_left _ _))
        (letters_mono X (le_max_left _ _))) hC) (Set.sub_mem_sub ⟨hx, ?_⟩ ⟨hx', ?_⟩)
    · rw [Int.abs_eq_natAbs]
      exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
    · rw [Int.abs_eq_natAbs]
      exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)

omit [Fintype T] in
/-- Finitely many words share one bound on the height of their letters: the note's `C(R)`. -/
theorem exists_letters_bound_finset (X : Set (ℤ × T)) (ℓ : ℕ) (F : Finset (ℤ × T))
    (hF : ∀ g ∈ F, g ∈ ℓ • (X - X)) :
    ∃ C : ℕ, ∀ g ∈ F, g ∈ ℓ • (letters X C - letters X C) := by
  classical
  choose! C hC using fun g hg => exists_letters_bound X ℓ g (hF g hg)
  refine ⟨F.sup C, fun g hg => Set.nsmul_subset_nsmul_left
    (Set.sub_subset_sub (letters_mono X (le_sup hg)) (letters_mono X (le_sup hg))) (hC g hg)⟩

omit [Fintype T] in
/-- A word of length `ℓ` in letters of height at most `C` has height at most `2 ℓ C`. -/
theorem abs_fst_le_of_mem_letters {X : Set (ℤ × T)} {C : ℕ} :
    ∀ ℓ : ℕ, ∀ g ∈ ℓ • (letters X C - letters X C), |g.1| ≤ 2 * ℓ * C := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro g hg
    rw [zero_nsmul, Set.mem_zero] at hg
    simp [hg]
  | succ ℓ ih =>
    intro g hg
    rw [succ_nsmul] at hg
    obtain ⟨h, hh, d, hd, rfl⟩ := Set.mem_add.mp hg
    obtain ⟨x, hx, x', hx', rfl⟩ := Set.mem_sub.mp hd
    have hh' := abs_le.mp (ih h hh)
    have h1 := abs_le.mp hx.2
    have h2 := abs_le.mp hx'.2
    simp only [Prod.fst_add, Prod.fst_sub]
    push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- One letter: moving `p + Y` by `x - x'` loses at most the count of `Y'` outside `x + Y`,
read in a shifted window. -/
theorem count_vadd_diff_step {Y Y' : Set (ℤ × T)} {x x' : ℤ × T} (hx : x +ᵥ Y ⊆ Y')
    (hx' : x' +ᵥ Y ⊆ Y') (p : ℤ × T) (w : ℤ) (S : ℕ) :
    (count ((p +ᵥ Y) \ ((p + (x - x')) +ᵥ Y)) w S : ℤ) ≤
      count Y' (w - p.1 + x'.1) S - count Y (w - p.1 + x'.1 - x.1) S := by
  have hset : (p +ᵥ Y) \ ((p + (x - x')) +ᵥ Y) = (p - x') +ᵥ ((x' +ᵥ Y) \ (x +ᵥ Y)) := by
    ext a
    simp only [Set.mem_sdiff, mem_vadd_iff]
    rw [show a - (p - x') - x' = a - p by abel,
      show a - (p - x') - x = a - (p + (x - x')) by abel]
  rw [hset, count_vadd, Prod.fst_sub, show w - (p.1 - x'.1) = w - p.1 + x'.1 by ring]
  set v := w - p.1 + x'.1
  have hsub : (x' +ᵥ Y) \ (x +ᵥ Y) ⊆ Y' \ (x +ᵥ Y) := Set.sdiff_subset_sdiff_left hx'
  have h1 := count_mono hsub v S
  have h2 := count_diff_add_inter Y' (x +ᵥ Y) v S
  rw [Set.inter_eq_right.mpr hx, count_vadd] at h2
  have : count ((x' +ᵥ Y) \ (x +ᵥ Y)) v S + count Y (v - x.1) S ≤ count Y' v S := by omega
  omega

/-- A chain of letters: the part of `Y` that `g + Y` misses is at most `ℓ` window increments
plus an edge term, for a word `g` of length `ℓ`. -/
theorem count_diff_vadd_le {X Y Y' : Set (ℤ × T)} (hXY : ∀ x ∈ X, x +ᵥ Y ⊆ Y') (C : ℕ)
    (u : ℤ) (S : ℕ) :
    ∀ ℓ : ℕ, ∀ g ∈ ℓ • (letters X C - letters X C),
      (count (Y \ (g +ᵥ Y)) u S : ℤ) ≤
        ℓ * ((count Y' u S : ℤ) - count Y u S) + 5 * ℓ ^ 2 * C * Fintype.card T := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro g hg
    rw [zero_nsmul, Set.mem_zero] at hg
    simp [hg]
  | succ ℓ ih =>
    intro g hg
    have hgen := hg
    rw [succ_nsmul] at hgen
    obtain ⟨h, hh, d, hd, rfl⟩ := Set.mem_add.mp hgen
    obtain ⟨x, hx, x', hx', rfl⟩ := Set.mem_sub.mp hd
    -- Split at `h + Y`.
    have hsplit : Y \ ((h + (x - x')) +ᵥ Y) ⊆
        (Y \ (h +ᵥ Y)) ∪ ((h +ᵥ Y) \ ((h + (x - x')) +ᵥ Y)) := by
      intro a ha
      by_cases hb : a ∈ h +ᵥ Y
      · exact Or.inr ⟨hb, ha.2⟩
      · exact Or.inl ⟨ha.1, hb⟩
    have hcount := (count_mono hsplit u S).trans (count_union_le _ _ u S)
    have hIH := ih h hh
    have hstep := count_vadd_diff_step (hXY x (letters_subset X C hx))
      (hXY x' (letters_subset X C hx')) h u S
    -- Move the step's shifted windows back to `u`.
    set m : ℤ := (Fintype.card T : ℤ)
    have hm : 0 ≤ m := Nat.cast_nonneg _
    have hH := abs_fst_le_of_mem_letters ℓ h hh
    have hH' := abs_le.mp hH
    have hx1 := abs_le.mp hx.2
    have hx'1 := abs_le.mp hx'.2
    have s1 := abs_count_sub_count_le Y' u (u - h.1 + x'.1) S
    have s2 := abs_count_sub_count_le Y u (u - h.1 + x'.1 - x.1) S
    have d1 : |u - h.1 + x'.1 - u| ≤ (2 * ℓ + 1) * C := by
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have d2 : |u - h.1 + x'.1 - x.1 - u| ≤ (2 * ℓ + 2) * C := by
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have e1 := mul_le_mul_of_nonneg_right d1 hm
    have e2 := mul_le_mul_of_nonneg_right d2 hm
    rw [abs_le] at s1 s2
    have hC0 : (0 : ℤ) ≤ C * m := mul_nonneg (Nat.cast_nonneg _) hm
    have hℓ0 : (0 : ℤ) ≤ ℓ := Nat.cast_nonneg _
    have hcount' : (count (Y \ ((h + (x - x')) +ᵥ Y)) u S : ℤ) ≤
        count (Y \ (h +ᵥ Y)) u S + count ((h +ᵥ Y) \ ((h + (x - x')) +ᵥ Y)) u S := by
      exact_mod_cast hcount
    push_cast
    nlinarith [mul_nonneg hℓ0 hC0]

/-- **Lemma 4.** For a word `g` of length `ℓ` in letters of height at most `C`, the correlation
`count (Y ∩ (g + Y))` in the window `[u, u + S)` is at least `count Y` minus `ℓ` window
increments minus `5 ℓ² C |T|`. -/
theorem count_inter_vadd_ge {X Y Y' : Set (ℤ × T)} (hXY : ∀ x ∈ X, x +ᵥ Y ⊆ Y') {C ℓ : ℕ}
    {g : ℤ × T} (hg : g ∈ ℓ • (letters X C - letters X C)) (u : ℤ) (S : ℕ) :
    (count Y u S : ℤ) - ℓ * ((count Y' u S : ℤ) - count Y u S) -
        5 * ℓ ^ 2 * C * Fintype.card T ≤ count (Y ∩ (g +ᵥ Y)) u S := by
  have h1 := count_diff_vadd_le hXY C u S ℓ g hg
  have h2 := count_diff_add_inter Y (g +ᵥ Y) u S
  have h2' : (count (Y \ (g +ᵥ Y)) u S : ℤ) + count (Y ∩ (g +ᵥ Y)) u S = count Y u S := by
    exact_mod_cast h2
  linarith

end TailDensity
