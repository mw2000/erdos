import Research.Erdos.P0336.Prefix

/-!
# The exceptional interval for the smoothed prefix

In Step 1 of §4 of `Research/Erdos/P0336/upper-bound.md`, `f_L(x) = (1/L) ∑_{j<L} f(x − j)` is the
average of `f = 1_S` over the window `[x − L + 1, x]`. For a residue `x` with `x.val ≥ 2L`, that
window lies in `[L, h)`, so it does not wrap around and its average is the window count of `T`
divided by `L`. Uniform density (U) then gives `f_L x ≥ c` (`le_conv_prefix_boxKernel`).
The residues below `2L` form the exceptional interval `exceptional L`, of size at most `2L`,
so `7 |E| ≤ h` once `14 L ≤ h` (`seven_mul_card_exceptional_le`). These are the hypotheses
`hfL` and `hE` of `exists_large_coeff_far_of_uniform`.
-/

open Finset ZModFourier
open scoped Classical

namespace Erdos336Real

variable {h : ℕ} [NeZero h]

/-- The exceptional interval: the residues of `0, 1, …, 2L − 1`. -/
def exceptional (L : ℕ) : Finset (ZMod h) := (range (2 * L)).image Nat.cast

omit [NeZero h] in
theorem seven_mul_card_exceptional_le {L : ℕ} (hLh : 14 * L ≤ h) :
    7 * (exceptional L : Finset (ZMod h)).card ≤ h := by
  have : (exceptional L : Finset (ZMod h)).card ≤ 2 * L := card_image_le.trans (by simp)
  omega

/-- **Uniform density smooths the prefix.** If every window `[m, m + L)` with `m ≥ L` holds at
least `c L` elements of `T`, then `f_L x ≥ c` for `f = 1_S` and `x` outside `[0, 2L)`. -/
theorem le_conv_prefix_boxKernel {T : Set ℕ} {L : ℕ} (hL : 0 < L) {c : ℝ}
    (hU : ∀ m, L ≤ m → c * L ≤ windowCount T m L) {x : ZMod h} (hx : x ∉ exceptional L) :
    c ≤ conv (ind (prefixSet T h)) (boxKernel L) x := by
  have hx2 : 2 * L ≤ x.val := by
    by_contra! small
    exact hx (mem_image.2 ⟨x.val, mem_range.2 small, ZMod.natCast_zmod_val x⟩)
  have hxh := x.val_lt
  -- The window `[x − L + 1, x]` starts at `m ≥ L` and does not wrap around.
  set m := x.val + 1 - L
  have term : ∀ j ∈ range L, ind (prefixSet T h) (x - j) =
      if m + (L - 1 - j) ∈ T then 1 else 0 := by
    intro j hj
    have hjL := mem_range.1 hj
    have hval : (x - (j : ZMod h)).val = m + (L - 1 - j) := by
      rw [ZMod.val_sub] <;> rw [ZMod.val_cast_of_lt (by omega)] <;> omega
    simp only [ind, mem_prefixSet, hval]
  have window : ∑ j ∈ range L, ind (prefixSet T h) (x - j) = windowCount T m L := by
    rw [sum_congr rfl term, sum_range_reflect (fun i ↦ if m + i ∈ T then (1 : ℝ) else 0),
      windowCount_eq_sum]
    push_cast
    rfl
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [conv_boxKernel, window, inv_mul_eq_div, le_div_iff₀ hL']
  exact hU m (by omega)

end Erdos336Real
