import Research.Erdos.P0336.PrefixBasis
import Research.Erdos.P0336.PrefixLimit

/-!
# A large exact order forces a thin character

This file states §4 of `Research/Erdos/P0336/upper-bound.md` for a basis, with uniform density (U) as an
explicit hypothesis. Let `a₀ = min A`, `B = A − a₀`, `r ≥ 100`, and let `A` have order at most
`r` and exact order `D > r² / 3`. The note's constants are

* `t₀ = ⌈r² / 100⌉`, the level where (U) holds;
* `K = 10 ⌊r² / 50⌋ < D`, so `K • B` misses arbitrarily large integers;
* the steps `t ∈ [t₀, ⌊r² / 50⌋)`, of which there are `m ≥ r² / 200`.

`prefix_constants` checks the arithmetic: `m > 0`, `4 t + 5 r ≤ K` for every such `t`,
`r² ≤ 200 m`, and `K < D`. `OrderAtMost.exists_thin_character` then gives `θ` with
`‖θ‖ ≥ c² / (6 π L)` and `‖b θ‖ ≤ 600 / (c² r²)` for every `b ∈ B`, the note's bound.
Its last hypothesis is in the form `exists_arc_of_thin_character` takes.
-/

open Erdos336 Real ZModFourier
open scoped Pointwise

namespace Erdos336Real

/-- The arithmetic of the note's constants, with `s = r²`. -/
theorem prefix_constants {r s D : ℕ} (hr : 100 ≤ r) (hs : 100 * r ≤ s) (hD : s < 3 * D) :
    0 < s / 50 - (s + 99) / 100 ∧
      4 * ((s + 99) / 100 + (s / 50 - (s + 99) / 100) - 1) + 5 * r ≤ 10 * (s / 50) ∧
      s ≤ 200 * (s / 50 - (s + 99) / 100) ∧ 10 * (s / 50) < D := by
  omega

/-- **§4 for a basis.** A basis of order at most `r ≥ 100` with exact order `D > r² / 3`,
whose shift `B` satisfies (U) at level `⌈r² / 100⌉` with constant `c` and length `L`, has a
character `θ` far from zero with `‖b θ‖ ≤ 600 / (c² r²)` on `B`. -/
theorem OrderAtMost.exists_thin_character {A : BasisSet} {r D : ℕ} (order : OrderAtMost A r)
    (exact : ExactOrder A D) (hr : 100 ≤ r) (big : r ^ 2 < 3 * D) {a₀ : ℕ} (ha₀ : A a₀)
    (hmin : ∀ a, A a → a₀ ≤ a) {c : ℝ} {L : ℕ} (hc : 0 < c) (hL : 0 < L)
    (hU : ∀ x, L ≤ x → c * L ≤ windowCount (((r ^ 2 + 99) / 100) • shiftSet A a₀) x L) :
    ∃ θ : UnitAddCircle, c ^ 2 / (6 * π * L) ≤ ‖θ‖ ∧
      ∀ b, A (a₀ + b) → ‖b • θ‖ ≤ 600 / (c ^ 2 * r ^ 2) := by
  have hs : 100 * r ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r hr
  obtain ⟨hm, hK, hηm, hKD⟩ := prefix_constants hr hs big
  set m := r ^ 2 / 50 - (r ^ 2 + 99) / 100
  obtain ⟨G, gaps⟩ := exists_gap_bound order ha₀ hmin
  obtain ⟨θ, far, near⟩ := exists_thin_character_of_prefix (zero_mem_shiftSet ha₀) hc hL hm hU
    gaps (exists_not_mem_nsmul (exact.2 _ hKD)) hK
  refine ⟨θ, far, fun b hb ↦ (near b hb).trans ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hηm' : ((r : ℝ)) ^ 2 ≤ 200 * m := by exact_mod_cast hηm
  have hr' : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg c, mul_pos hc hc]

end Erdos336Real
