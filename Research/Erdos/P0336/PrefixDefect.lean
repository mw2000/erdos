import Research.Erdos.P0336.Prefix

/-!
# The translation defect of a prefix indicator

Step 3 of §4 of `Research/Erdos/P0336/upper-bound.md` compares `1_S` with its translate by `b ∈ B`.
`exists_thin_character` takes the `L¹` defect `∑ x |1_S(x − b) − 1_S(x)|` as its hypothesis.

* `sum_abs_ind_sub`: the defect is `2 |(S + b) \ S|`, because `1_S(x − b)` is the indicator of
  `S + b`, and `S + b` has as many elements outside `S` as `S` has outside `S + b`.
* `card_shift_sdiff_le`: for `S = S_t`, `|(S + b) \ S| ≤ |S_{t+1} \ S_t| + b`. A residue
  `s ∈ S` with `s.val + b < h` moves to `s.val + b ∈ tB + B = (t+1)B`; at most `b` residues
  have `s.val + b ≥ h`.
* `sum_abs_ind_sub_le`: with the prefix increment `|S_{t+1} \ S_t| ≤ h η`, the defect is at
  most `2 (h η + b)`.
-/

open Finset ZModFourier
open scoped Pointwise

namespace Erdos336Real

variable {h : ℕ} [NeZero h]

/-- The `L¹` translation defect of an indicator is twice the size of `(S + b) \ S`. -/
theorem sum_abs_ind_sub (S : Finset (ZMod h)) (b : ZMod h) :
    ∑ x, |ind S (x - b) - ind S x| = 2 * ((S.image (· + b)) \ S).card := by
  set S' := S.image (· + b)
  have shifted : ∀ x, ind S (x - b) = ind S' x := by
    intro x
    have : x - b ∈ S ↔ x ∈ S' := by simp [S', ← sub_eq_add_neg]
    simp only [ind, this]
  have term : ∀ x, |ind S' x - ind S x| = ind (S' \ S) x + ind (S \ S') x := by
    intro x
    by_cases h₁ : x ∈ S' <;> by_cases h₂ : x ∈ S <;> simp [ind, h₁, h₂]
  have count : ∀ A : Finset (ZMod h), ∑ x, ind A x = A.card := by
    intro A
    simp [ind]
  -- `S'` and `S` have the same size, so the two differences do too.
  have same : (S \ S').card = (S' \ S).card := by
    have e₁ := card_sdiff_add_card_inter S S'
    have e₂ := card_sdiff_add_card_inter S' S
    rw [card_image_of_injective _ (add_left_injective b), inter_comm] at e₂
    omega
  simp only [shifted, term, sum_add_distrib, count, same]
  ring

/-- **Translating a prefix set by `b ∈ B`** leaves at most `|S_{t+1} \ S_t| + b` residues
outside `S_t`. -/
theorem card_shift_sdiff_le {B : Set ℕ} {t b : ℕ} (hb : b ∈ B) :
    (((prefixSet (t • B) h).image (· + (b : ZMod h))) \ prefixSet (t • B) h).card ≤
      (prefixSet ((t + 1) • B) h \ prefixSet (t • B) h).card + b := by
  set S := prefixSet (t • B) h
  -- The residues that wrap around when `b` is added.
  set wrap := (univ : Finset (ZMod h)).filter fun x ↦ h ≤ x.val + b
  have hwrap : wrap.card ≤ b := by
    have := card_le_card_of_injOn (s := wrap) (t := Ico (h - b) h) ZMod.val
      (fun x hx ↦ by
        have := x.val_lt
        have hx' : h ≤ x.val + b := (mem_filter.1 (mem_coe.1 hx)).2
        rw [mem_coe, mem_Ico]
        omega)
      (ZMod.val_injective h).injOn
    rw [Nat.card_Ico] at this
    omega
  have cover : S.image (· + (b : ZMod h)) \ S ⊆
      (prefixSet ((t + 1) • B) h \ S) ∪ wrap.image (· + (b : ZMod h)) := by
    intro y hy
    obtain ⟨hyS', hyS⟩ := mem_sdiff.1 hy
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hyS'
    by_cases hw : h ≤ s.val + b
    · exact mem_union_right _ (mem_image_of_mem _ (by simp [wrap, hw]))
    · refine mem_union_left _ (mem_sdiff.2 ⟨mem_prefixSet.2 ?_, hyS⟩)
      have hbh : b < h := by omega
      rw [ZMod.val_add_of_lt (by rw [ZMod.val_cast_of_lt hbh]; omega),
        ZMod.val_cast_of_lt hbh, succ_nsmul]
      exact Set.add_mem_add (mem_prefixSet.1 hs) hb
  calc _ ≤ ((prefixSet ((t + 1) • B) h \ S) ∪ wrap.image (· + (b : ZMod h))).card :=
        card_le_card cover
    _ ≤ (prefixSet ((t + 1) • B) h \ S).card + wrap.card :=
        (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    _ ≤ _ := Nat.add_le_add_left hwrap _

/-- **The defect bridge.** If the prefix increment is at most `h η`, then translating `1_{S_t}`
by `b ∈ B` changes it by at most `2 (h η + b)` in `L¹`. -/
theorem sum_abs_ind_sub_le {B : Set ℕ} {t b : ℕ} (hb : b ∈ B) {η : ℝ}
    (hη : ((prefixSet ((t + 1) • B) h \ prefixSet (t • B) h).card : ℝ) ≤ h * η) :
    ∑ x, |ind (prefixSet (t • B) h) (x - b) - ind (prefixSet (t • B) h) x| ≤
      2 * ((h : ℝ) * η + b) := by
  rw [sum_abs_ind_sub]
  have := card_shift_sdiff_le (h := h) hb (t := t)
  have : ((((prefixSet (t • B) h).image (· + (b : ZMod h))) \ prefixSet (t • B) h).card : ℝ) ≤
      (prefixSet ((t + 1) • B) h \ prefixSet (t • B) h).card + b := by exact_mod_cast this
  linarith

end Erdos336Real
