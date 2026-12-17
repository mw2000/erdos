import Research.Erdos.P0336.PrefixBad
import Research.Erdos.P0336.PrefixSmoothing

/-!
# Uniform density and a bad residue give a large far coefficient

This file assembles Steps 1–2 of §4 of `Research/Erdos/P0336/upper-bound.md` for the prefix set
`S = S_t = (tB ∩ [0, h)) mod h`. The hypotheses are the note's:

* `0 ∈ B`, and (U) for `t₀B`: every window `[m, m + L)` with `m ≥ L` holds at least `c L`
  elements of `t₀B`; it passes to `tB` for `t ≥ t₀`;
* a bad residue: `n ∉ KB` with `4h ≤ n ≤ 5h`, a modulus `h ∈ rB`, and `4t + 5r ≤ K`;
* `14 L ≤ h`.

`exists_large_coeff_far_of_prefix` discharges every hypothesis of
`exists_large_coeff_far_of_uniform` with `f = 1_S`, the zero set `Z = (S + S)ᶜ` and the
exceptional interval `E = [0, 2L)`. It concludes in the form `exists_thin_character` uses:
a frequency `k` with `‖k/h‖ ≥ c²/(6πL)` and `‖1̂_S(k)‖ ≥ h c²/6`.
-/

open Finset Real ZModFourier
open scoped Pointwise ZMod

namespace Erdos336Real

/-- **Steps 1–2 for prefix sets.** -/
theorem exists_large_coeff_far_of_prefix {B : Set ℕ} (h0 : 0 ∈ B) {t₀ t r K L n h : ℕ}
    [NeZero h] {c : ℝ} (hc : 0 < c) (hL : 0 < L)
    (hU : ∀ m, L ≤ m → c * L ≤ windowCount (t₀ • B) m L) (ht : t₀ ≤ t)
    (hK : 4 * t + 5 * r ≤ K) (hh : h ∈ r • B) (hn4 : 4 * h ≤ n) (hn5 : n ≤ 5 * h)
    (hnK : n ∉ K • B) (hLh : 14 * L ≤ h) :
    ∃ k : ZMod h, c ^ 2 / (6 * π * L) ≤ circDist k ∧
      (h : ℝ) * (c ^ 2 / 6) ≤ ‖𝓕 (fun x ↦ (ind (prefixSet (t • B) h) x : ℂ)) k‖ := by
  set S := prefixSet (t • B) h
  have hZ : ∀ x ∈ (S + S)ᶜ, conv (ind S) (ind S) x = 0 :=
    fun x hx ↦ conv_ind_eq_zero S (mem_compl.1 hx)
  have hZcard : h ≤ 2 * (S + S)ᶜ.card := le_two_mul_card_compl
    (natCast_not_mem_four_prefixSet hn4 hn5 (four_add_mul_mem_nsmul h0 hK hh) hnK)
  have hUt : ∀ m, L ≤ m → c * L ≤ windowCount (t • B) m L := fun m hm ↦
    (hU m hm).trans (by exact_mod_cast windowCount_mono (nsmul_subset_nsmul h0 ht) m L)
  obtain ⟨k, far, big⟩ := exists_large_coeff_far_of_uniform (ind S) (ind_nonneg S)
    (ind_le_one S) hL _ hZ hZcard hc (exceptional L) (seven_mul_card_exceptional_le hLh)
    fun x hx ↦ le_conv_prefix_boxKernel hL hUt hx
  refine ⟨k, ?_, ?_⟩
  · have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    rw [div_le_iff₀ (by positivity)]
    linarith
  · have : 0 ≤ (h : ℝ) * (c ^ 2 / 6) := by positivity
    nlinarith [norm_nonneg (𝓕 (fun x ↦ (ind S x : ℂ)) k)]

end Erdos336Real
