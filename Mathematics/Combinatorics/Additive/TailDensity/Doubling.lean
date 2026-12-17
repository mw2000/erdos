import Mathematics.Combinatorics.Additive.TailDensity.Tail
import Mathlib.Algebra.Group.Prod

/-!
# Doubling covers the tail

This file formalizes Lemma 2 of `Research/Erdos/P0336/density-growth.md`: if `d(Y) > 1/2` then `Y + Y` contains
every element of `ℤ × T` of large enough height.

For `g = (n, f)`, take the heights `I = [N₀, n - N₀]`. Both `Y ∩ (I × T)` and its reflection
`g - (Y ∩ (I × T))` are subsets of `I × T` with more than half of its elements, so they meet.
The proof indexes `I × T` by `[0, L) × T` with `L = n - 2 N₀ + 1`, and reflects by
`(i, t) ↦ (L - 1 - i, f - t)`.
-/

namespace TailDensity

open Finset

variable {T : Type*} [Fintype T] [AddCommGroup T]

/-- **Lemma 2.** If `d(Y) > 1/2`, then every element of large enough height is a sum of two
elements of `Y`. -/
theorem exists_add_eq_of_half_lt_density {Y : Set (ℤ × T)} (h : 1 / 2 < density Y) :
    ∃ H : ℤ, ∀ g : ℤ × T, H ≤ g.1 → ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, y₁ + y₂ = g := by
  classical
  obtain ⟨R₀, hR₀, N₀, hP⟩ := density_sub_le_window Y (show 0 < (density Y - 1 / 2) / 2 by linarith)
  refine ⟨2 * N₀ + R₀, fun ⟨n, f⟩ hn => ?_⟩
  simp only at hn
  set L : ℕ := (n - 2 * N₀ + 1).toNat with hL
  have hLR : R₀ ≤ L := by omega
  have hLpos : 0 < L := lt_of_lt_of_le hR₀ hLR
  -- The part of `Y` in the window, and its reflection through `g`.
  set S := (range L ×ˢ (univ : Finset T)).filter fun p : ℕ × T => ((N₀ + p.1, p.2) : ℤ × T) ∈ Y
  set S' := (range L ×ˢ (univ : Finset T)).filter
    fun p : ℕ × T => ((N₀ + ((L - 1 - p.1 : ℕ) : ℤ), f - p.2) : ℤ × T) ∈ Y
  have hS : S.card = count Y N₀ L := (count_eq_card Y N₀ L).symm
  have hS' : S'.card = S.card := by
    refine card_nbij' (fun p => (L - 1 - p.1, f - p.2)) (fun p => (L - 1 - p.1, f - p.2))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S, S', coe_filter, Set.mem_setOf_eq, mem_product, mem_range, mem_univ,
        and_true] at hp ⊢
      exact ⟨by omega, hp.2⟩
    · intro p hp
      simp only [S, S', coe_filter, Set.mem_setOf_eq, mem_product, mem_range, mem_univ,
        and_true] at hp ⊢
      refine ⟨by omega, ?_⟩
      rw [show L - 1 - (L - 1 - p.1) = p.1 by omega, sub_sub_cancel]
      exact hp.2
    · intro p hp
      simp only [S', coe_filter, Set.mem_setOf_eq, mem_product, mem_range, mem_univ,
        and_true] at hp
      ext
      · simp only
        omega
      · simp
    · intro p hp
      simp only [S, coe_filter, Set.mem_setOf_eq, mem_product, mem_range, mem_univ,
        and_true] at hp
      ext
      · simp only
        omega
      · simp
  -- More than half of the window lies in `Y`.
  have hhalf : L * Fintype.card T < S.card + S'.card := by
    have hw := (le_window_iff hLpos _).mp (hP L hLR N₀ le_rfl)
    have hm : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
    have hLm : (0 : ℝ) < L * Fintype.card T := by positivity
    have : ((L * Fintype.card T : ℕ) : ℝ) < (S.card + S'.card : ℕ) := by
      push_cast
      rw [hS', hS]
      nlinarith
    exact_mod_cast this
  obtain ⟨p, hp⟩ := inter_nonempty_of_card_lt_card_add_card (s := range L ×ˢ (univ : Finset T))
    (t := S) (u := S') (filter_subset _ _) (filter_subset _ _)
    (by rwa [card_product, card_range, card_univ])
  simp only [S, S', mem_inter, mem_filter, mem_product, mem_range, mem_univ, and_true] at hp
  refine ⟨_, hp.1.2, _, hp.2.2, ?_⟩
  ext
  · simp only [Prod.fst_add]
    omega
  · simp
