import Research.Erdos.P0336.Prefix
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# The zero set of `1_S ∗ 1_S`

In §4 of `Research/Erdos/P0336/upper-bound.md`, `F = 1_S ∗ 1_S` vanishes off `2S = S + S`
(`conv_ind_eq_zero`). When `4S` misses a residue `n`, the sets `2S` and `n − 2S` are disjoint,
so `|2S| ≤ h/2` and the zero set `Z = (2S)ᶜ` has `h ≤ 2|Z|` (`le_two_mul_card_compl`). These
are the hypotheses `hZ` and `hZcard` of `exists_large_coeff_far_of_uniform`.
-/

open Finset ZModFourier
open scoped Pointwise

namespace Erdos336Real

variable {h : ℕ} [NeZero h]

/-- `1_S ∗ 1_S` vanishes outside `S + S`. -/
theorem conv_ind_eq_zero (S : Finset (ZMod h)) {x : ZMod h} (hx : x ∉ S + S) :
    conv (ind S) (ind S) x = 0 := by
  refine sum_eq_zero fun y _ ↦ ?_
  by_cases hy : y ∈ S
  · have hxy : x - y ∉ S := fun hxy ↦ hx (by simpa using add_mem_add hy hxy)
    simp [ind, hxy]
  · simp [ind, hy]

/-- If `4S` misses some residue, then `S + S` covers at most half of `ZMod h`. -/
theorem le_two_mul_card_compl {S : Finset (ZMod h)} {n : ZMod h} (hn : n ∉ S + S + (S + S)) :
    h ≤ 2 * (S + S)ᶜ.card := by
  set D := S + S
  have disj : Disjoint D (D.image (n - ·)) := by
    rw [disjoint_left]
    intro a ha ha'
    obtain ⟨b, hb, rfl⟩ := mem_image.1 ha'
    exact hn (by simpa using add_mem_add ha hb)
  have total : D.card + D.card ≤ h := by
    have := card_le_univ (D ∪ D.image (n - ·))
    rwa [card_union_of_disjoint disj, card_image_of_injective _ sub_right_injective,
      ZMod.card] at this
  have := card_compl D
  rw [ZMod.card] at this
  omega

end Erdos336Real
