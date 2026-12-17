import Mathematics.Analysis.Fourier.ZMod.Extraction

/-!
# The extraction with the constants of `Research/Erdos/P0336/upper-bound.md`

§4 of the note feeds `exists_large_coeff_far` from uniform density: the smoothed
prefix `f_L = f ∗ boxKernel L` is at least `c` outside a short exceptional set `E`
(the residues `[0, 2L)` there). This file turns that hypothesis into the note's
constants. If

* `0 ≤ f ≤ 1` and `f ∗ f` vanishes on a set `Z` with `N ≤ 2 |Z|`,
* `c ≤ f_L` outside `E`, where `c > 0` and `7 |E| ≤ N`,

then some frequency `k` has `2 π L ‖k/N‖ > c²/3` and `‖f̂ k‖ ≥ N c² / 6`
(`exists_large_coeff_far_of_uniform`). In normalized measure the coefficient is at
least `c²/6` and the frequency is at least `c²/(6 π L)` from zero, matching
`M ≥ c²/6` and `δ = c²/(6 π L)` in the note.
-/

open Finset ZMod Real
open scoped ZMod

namespace ZModFourier

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem boxKernel_nonneg (L : ℕ) (x : ZMod N) : 0 ≤ boxKernel L x :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

/-- A function that is at least `c` outside `E` has self-convolution at least
`c² (N - 2 |E|)` everywhere. -/
theorem sq_mul_le_conv {g : ZMod N → ℝ} (hg : ∀ x, 0 ≤ g x) {c : ℝ} (hc : 0 ≤ c)
    (E : Finset (ZMod N)) (hgE : ∀ x ∉ E, c ≤ g x) (x : ZMod N) :
    c ^ 2 * (N - 2 * E.card) ≤ conv g g x := by
  classical
  have term : ∀ y, c ^ 2 * (1 - (if y ∈ E then 1 else 0) - (if x - y ∈ E then 1 else 0)) ≤
      g y * g (x - y) := by
    intro y
    have h0 : 0 ≤ g y * g (x - y) := mul_nonneg (hg y) (hg _)
    by_cases hy : y ∈ E
    · simp only [hy, if_true]
      split_ifs <;> nlinarith [sq_nonneg c]
    · by_cases hxy : x - y ∈ E
      · simp only [hy, hxy, if_true, if_false]
        nlinarith [sq_nonneg c]
      · simp only [hy, hxy, if_false]
        have := mul_le_mul (hgE y hy) (hgE _ hxy) hc (hg y)
        nlinarith
  have s1 : ∑ y : ZMod N, (if y ∈ E then (1 : ℝ) else 0) = E.card := by simp
  have s2 : ∑ y : ZMod N, (if x - y ∈ E then (1 : ℝ) else 0) = E.card := by
    rw [← s1]
    exact Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ ↦ rfl
  calc c ^ 2 * (N - 2 * E.card)
      = ∑ y, c ^ 2 * (1 - (if y ∈ E then 1 else 0) - (if x - y ∈ E then 1 else 0)) := by
        rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, s1, s2]
        simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
        ring
    _ ≤ conv g g x := sum_le_sum fun y _ ↦ term y

/-- **High-frequency coefficient bound from uniform density**, with the note's constants. -/
theorem exists_large_coeff_far_of_uniform (f : ZMod N → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1) {L : ℕ} (hL : 0 < L) (Z : Finset (ZMod N))
    (hZ : ∀ x ∈ Z, conv f f x = 0) (hZcard : N ≤ 2 * Z.card)
    {c : ℝ} (hc : 0 < c) (E : Finset (ZMod N)) (hE : 7 * E.card ≤ N)
    (hfL : ∀ x ∉ E, c ≤ conv f (boxKernel L) x) :
    ∃ k : ZMod N, c ^ 2 / 3 < 2 * π * L * circDist k ∧
      (N * (c ^ 2 / 6)) ^ 2 ≤ ‖𝓕 (fun x ↦ (f x : ℂ)) k‖ ^ 2 := by
  classical
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hE' : 7 * (E.card : ℝ) ≤ N := by exact_mod_cast hE
  have hZ' : (N : ℝ) ≤ 2 * Z.card := by exact_mod_cast hZcard
  set n : ℝ := (N : ℝ) with hn
  set A := ∑ x, f x with hA
  set z : ℝ := (Z.card : ℝ) with hz
  set g₀ := c ^ 2 * (n - 2 * E.card) with hg₀
  have hfL0 : ∀ x, 0 ≤ conv f (boxKernel L) x := conv_nonneg hf0 (boxKernel_nonneg L)
  -- Some residue lies outside `E`, so `f` is not identically zero.
  have hA0 : 0 < A := by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ E := by
      by_contra! all
      have : (univ : Finset (ZMod N)) ⊆ E := fun x _ ↦ all x
      have := card_le_card this
      rw [card_univ, ZMod.card] at this
      have := Nat.pos_of_ne_zero (NeZero.ne N)
      omega
    rcases (sum_nonneg fun x _ ↦ hf0 x : 0 ≤ A).lt_or_eq with h | h
    · exact h
    · have zero : ∀ y, f y = 0 := fun y ↦
        (sum_eq_zero_iff_of_nonneg fun y _ ↦ hf0 y).1 h.symm y (mem_univ _)
      have : conv f (boxKernel L) x = 0 := by simp [conv, zero]
      linarith [hfL x hx]
  have hAN : A ≤ n := by
    calc A ≤ ∑ _x : ZMod N, (1 : ℝ) := sum_le_sum fun x _ ↦ hf1 x
      _ = n := by simp [hn]
  have hg₀0 : 0 ≤ g₀ := mul_nonneg (sq_nonneg c) (by linarith)
  have hG : ∀ x ∈ Z, g₀ ≤ conv (conv f (boxKernel L)) (conv f (boxKernel L)) x :=
    fun x _ ↦ sq_mul_le_conv hfL0 hc.le E hfL x
  -- `z g₀² ≥ (25/98) c⁴ n³`.
  have hg₀low : 5 * c ^ 2 * n / 7 ≤ g₀ := by
    rw [hg₀]; nlinarith [sq_nonneg c]
  have hzg : 25 * c ^ 4 * n ^ 3 / 98 ≤ z * g₀ ^ 2 := by
    have sq : (5 * c ^ 2 * n / 7) ^ 2 ≤ g₀ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hg₀low 2
    have := mul_le_mul hZ' sq (by positivity) (by positivity)
    nlinarith [this]
  have hA2 : A ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ hA0.le hAN 2
  have hc4 : 0 < c ^ 4 * n ^ 3 := by positivity
  have hnA2 : 0 < n * A ^ 2 := by positivity
  have hgap : (c ^ 2 / 3) ^ 2 < z * g₀ ^ 2 / (n * A ^ 2) := by
    rw [lt_div_iff₀ hnA2]
    have : (c ^ 2 / 3) ^ 2 * (n * A ^ 2) ≤ (c ^ 2 / 3) ^ 2 * (n * n ^ 2) := by gcongr
    nlinarith [this]
  obtain ⟨k, far, big⟩ := exists_large_coeff_far f hf0 hf1 hL Z hZ hg₀0 hG
    (by positivity : (0 : ℝ) ≤ c ^ 2 / 3) hgap
  refine ⟨k, far, ?_⟩
  refine le_trans ?_ big
  -- Multiply through by `A > 0`.
  set β := z * g₀ ^ 2 / (n * A ^ 2) with hβ
  have hβA : β * (n * A ^ 2) = z * g₀ ^ 2 := by rw [hβ]; field_simp
  refine le_of_mul_le_mul_left ?_ hA0
  have expand : A * (n * A * (β - (c ^ 2 / 3) ^ 2) / 4) =
      (z * g₀ ^ 2 - n * A ^ 2 * (c ^ 2 / 3) ^ 2) / 4 := by
    rw [← hβA]; ring
  rw [expand]
  have l1 : A * (n * (c ^ 2 / 6)) ^ 2 ≤ n * (n * (c ^ 2 / 6)) ^ 2 :=
    mul_le_mul_of_nonneg_right hAN (sq_nonneg _)
  have l2 : n * A ^ 2 * (c ^ 2 / 3) ^ 2 ≤ n * n ^ 2 * (c ^ 2 / 3) ^ 2 := by gcongr
  nlinarith [l1, l2, hzg, hc4]

end ZModFourier
