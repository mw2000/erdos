import Mathematics.Analysis.Fourier.ZMod.Uniform
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Prefix sets modulo `h`

§4 of `Research/Erdos/P0336/upper-bound.md` reduces the sumsets `tB ⊆ ℕ` modulo a large `h`, keeping only
their elements below `h`: `S_t = (tB ∩ [0, h)) mod h`. Since every residue has exactly one
representative in `[0, h)`, namely `x.val`, a residue `x` lies in the prefix set of `T` exactly
when `x.val ∈ T` (`mem_prefixSet`).

* `prefixSet T h`: the prefix set, as a `Finset (ZMod h)`.
* `ind S`: the real indicator `1_S`, the function the Fourier extraction applies to.
* `windowCount T m L = |T ∩ [m, m + L)|`, the count in the note's uniform density (U).
* `nsmul_subset_nsmul`: with `0 ∈ B`, the sumsets `t • B` grow with `t`, so the prefix sets
  `S_t` and the counts in (U) do too.
-/

open Finset
open scoped Pointwise Classical

namespace Erdos336Real

variable {h : ℕ} [NeZero h]

/-- The prefix set `(T ∩ [0, h)) mod h`. -/
noncomputable def prefixSet (T : Set ℕ) (h : ℕ) [NeZero h] : Finset (ZMod h) :=
  univ.filter fun x ↦ x.val ∈ T

/-- The real indicator `1_S` of a set of residues. -/
noncomputable def ind (S : Finset (ZMod h)) (x : ZMod h) : ℝ :=
  if x ∈ S then 1 else 0

/-- The number of elements of `T` in the window `[m, m + L)`. -/
noncomputable def windowCount (T : Set ℕ) (m L : ℕ) : ℕ :=
  ((Ico m (m + L)).filter (· ∈ T)).card

@[simp] theorem mem_prefixSet {T : Set ℕ} {x : ZMod h} : x ∈ prefixSet T h ↔ x.val ∈ T := by
  simp [prefixSet]

theorem prefixSet_mono {T T' : Set ℕ} (hT : T ⊆ T') : prefixSet T h ⊆ prefixSet T' h :=
  fun _ hx ↦ mem_prefixSet.2 (hT (mem_prefixSet.1 hx))

omit [NeZero h] in
theorem ind_nonneg (S : Finset (ZMod h)) (x : ZMod h) : 0 ≤ ind S x := by
  unfold ind; split_ifs <;> norm_num

omit [NeZero h] in
theorem ind_le_one (S : Finset (ZMod h)) (x : ZMod h) : ind S x ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

theorem windowCount_eq_sum (T : Set ℕ) (m L : ℕ) :
    windowCount T m L = ∑ i ∈ range L, if m + i ∈ T then 1 else 0 := by
  rw [windowCount, card_filter, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

theorem windowCount_mono {T T' : Set ℕ} (hT : T ⊆ T') (m L : ℕ) :
    windowCount T m L ≤ windowCount T' m L :=
  card_le_card fun i hi ↦ by
    rw [mem_filter] at hi ⊢
    exact ⟨hi.1, hT hi.2⟩

/-- With `0 ∈ B`, padding by zeros gives `s • B ⊆ t • B` for `s ≤ t`. -/
theorem nsmul_subset_nsmul {B : Set ℕ} (h0 : 0 ∈ B) {s t : ℕ} (hst : s ≤ t) :
    s • B ⊆ t • B := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hst
  rw [add_nsmul]
  exact Set.subset_add_left _ (Set.zero_mem_nsmul h0)

end Erdos336Real
