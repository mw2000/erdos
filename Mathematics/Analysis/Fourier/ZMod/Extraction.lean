import Mathematics.Analysis.Fourier.ZMod.Smoothing
import Mathematics.Analysis.Fourier.ZMod.Split

/-!
# A large Fourier coefficient away from frequency zero

This is Steps 1–2 of §4 in `Research/Erdos/P0336/upper-bound.md`, stated for an arbitrary function
`f : ZMod N → [0, 1]`; in the application `f` is the indicator of a cyclic prefix.

Write `F = f ∗ f`, `f_L = f ∗ boxKernel L` and `G = f_L ∗ f_L` (counting measure), and
`A = ∑ f`. The hypotheses are explicit:

* `F` vanishes on a set `Z`;
* `G ≥ g₀ ≥ 0` on `Z` (in the application, uniform density of the prefix gives this);
* `ε² < β`, where `β = |Z| g₀² / (N A²)`.

Parseval for `F - G`, whose transform is `f̂² (1 - m²)`, gives
`∑ ‖f̂‖⁴ ‖1 - m²‖² ≥ N |Z| g₀²`. Normalizing `a_k = ‖f̂ k‖² / (N A)`, Parseval for `f` and
`F` gives `∑ a ≤ 1` and `∑ a² ≤ 1`, so `exists_high_large` finds a frequency `k` with

* `‖1 - m k ²‖ > ε`, hence `2 π L ‖k/N‖ > ε` (`exists_large_coeff_far`), and
* `‖f̂ k‖² ≥ N A (β - ε²) / 4`.

The separation `ε / (2 π L)` depends on `L` but not on `N`, which is what rules out
low-frequency escape.
-/

open Finset ZMod Real
open scoped ZMod

namespace ZModFourier

variable {N : ℕ} [NeZero N]

theorem conv_nonneg {f g : ZMod N → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : ZMod N) :
    0 ≤ conv f g x :=
  sum_nonneg fun y _ ↦ mul_nonneg (hf y) (hg _)

theorem conv_le_sum {f : ZMod N → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (x : ZMod N) :
    conv f f x ≤ ∑ y, f y :=
  sum_le_sum fun y _ ↦ mul_le_of_le_one_right (hf0 y) (hf1 _)

theorem sum_conv (f g : ZMod N → ℝ) : ∑ x, conv f g x = (∑ y, f y) * ∑ y, g y := by
  simp only [conv]
  rw [sum_comm, sum_mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [← mul_sum, ← mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight y) _ _ fun _ ↦ rfl

theorem sum_conv_sq_le {f : ZMod N → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    ∑ x, conv f f x ^ 2 ≤ (∑ y, f y) ^ 3 := by
  calc ∑ x, conv f f x ^ 2 ≤ ∑ x, (∑ y, f y) * conv f f x :=
        sum_le_sum fun x _ ↦ by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (conv_le_sum hf0 hf1 x) (conv_nonneg hf0 hf0 x)
    _ = (∑ y, f y) ^ 3 := by rw [← mul_sum, sum_conv]; ring

/-- The multiplier of the twice-smoothed function is close to `1` near frequency zero. -/
theorem norm_one_sub_boxMultiplier_sq_le {L : ℕ} (hL : 0 < L) (k : ZMod N) :
    ‖1 - boxMultiplier L k ^ 2‖ ≤ 2 * π * L * circDist k := by
  have factor : 1 - boxMultiplier L k ^ 2 =
      (1 - boxMultiplier L k) * (1 + boxMultiplier L k) := by ring
  have h1 := norm_one_sub_boxMultiplier_le hL k
  have h2 : ‖1 + boxMultiplier L k‖ ≤ 2 := (norm_add_le _ _).trans (by
    rw [norm_one]; linarith [norm_boxMultiplier_le_one hL k])
  rw [factor, norm_mul]
  calc _ ≤ (π * L * circDist k) * 2 :=
        mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    _ = 2 * π * L * circDist k := by ring

/-- **Smoothing and Parseval.** Some frequency `k` has a large multiplier defect
`‖1 - m k ²‖ > ε` and a coefficient `‖f̂ k‖² ≥ N A (β - ε²) / 4`. -/
theorem exists_large_coeff_of_smoothed (f : ZMod N → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1) {L : ℕ} (hL : 0 < L) (Z : Finset (ZMod N))
    (hZ : ∀ x ∈ Z, conv f f x = 0) {g₀ : ℝ} (hg₀ : 0 ≤ g₀)
    (hG : ∀ x ∈ Z, g₀ ≤ conv (conv f (boxKernel L)) (conv f (boxKernel L)) x)
    {ε : ℝ} (hgap : ε ^ 2 < Z.card * g₀ ^ 2 / (N * (∑ x, f x) ^ 2)) :
    ∃ k : ZMod N, ε ^ 2 < ‖1 - boxMultiplier L k ^ 2‖ ^ 2 ∧
      N * (∑ x, f x) * (Z.card * g₀ ^ 2 / (N * (∑ x, f x) ^ 2) - ε ^ 2) / 4 ≤
        ‖𝓕 (fun x ↦ (f x : ℂ)) k‖ ^ 2 := by
  set A := ∑ x, f x with hA
  set β := (Z.card : ℝ) * g₀ ^ 2 / (N * A ^ 2) with hβ
  set φ : ZMod N → ℂ := fun x ↦ (f x : ℂ) with hφ
  set m := boxMultiplier (N := N) L with hm
  set fL := conv f (boxKernel L) with hfL
  set F := conv f f with hF
  set G := conv fL fL with hG'
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hA0 : 0 < A := by
    rcases (sum_nonneg fun x _ ↦ hf0 x : 0 ≤ A).lt_or_eq with h | h
    · exact h
    · exfalso
      have : β = 0 := by rw [hβ, show A = 0 from h.symm]; simp
      nlinarith [sq_nonneg ε]
  have hAN : A ≤ N := by
    calc A ≤ ∑ _x : ZMod N, (1 : ℝ) := sum_le_sum fun x _ ↦ hf1 x
      _ = N := by simp
  have hNA : 0 < (N : ℝ) * A := mul_pos hN hA0
  -- Transforms of `F`, `f_L` and `G`.
  have dF : 𝓕 (fun x ↦ ((F x : ℝ) : ℂ)) = 𝓕 φ * 𝓕 φ := by
    rw [show (fun x ↦ ((F x : ℝ) : ℂ)) = conv φ φ from funext fun x ↦ ofReal_conv f f x,
      dft_conv]
  have dfL : 𝓕 (fun x ↦ ((fL x : ℝ) : ℂ)) = 𝓕 φ * m := by
    rw [show (fun x ↦ ((fL x : ℝ) : ℂ)) = conv φ (fun x ↦ (boxKernel L x : ℂ)) from
      funext fun x ↦ ofReal_conv _ _ x, dft_conv, dft_boxKernel]
  have dG : 𝓕 (fun x ↦ ((G x : ℝ) : ℂ)) = (𝓕 φ * m) * (𝓕 φ * m) := by
    rw [show (fun x ↦ ((G x : ℝ) : ℂ)) =
        conv (fun x ↦ ((fL x : ℝ) : ℂ)) (fun x ↦ ((fL x : ℝ) : ℂ)) from
      funext fun x ↦ ofReal_conv _ _ x, dft_conv, dfL]
  have dDiff : ∀ k, 𝓕 (fun x ↦ ((F x - G x : ℝ) : ℂ)) k = 𝓕 φ k ^ 2 * (1 - m k ^ 2) := by
    intro k
    have split : (fun x ↦ ((F x - G x : ℝ) : ℂ)) =
        (fun x ↦ ((F x : ℝ) : ℂ)) - (fun x ↦ ((G x : ℝ) : ℂ)) := by ext x; simp
    rw [split, map_sub, Pi.sub_apply, dF, dG]
    simp only [Pi.mul_apply]
    ring
  -- Parseval for `f`: `∑ ‖f̂‖² ≤ N A`.
  have p1 : ∑ k, ‖𝓕 φ k‖ ^ 2 ≤ N * A := by
    rw [sum_norm_sq_dft]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ ?_) hN.le
    simp only [hφ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith [hf0 x, hf1 x]
  -- Parseval for `F`: `∑ ‖f̂‖⁴ ≤ N A³`.
  have p2 : ∑ k, (‖𝓕 φ k‖ ^ 2) ^ 2 ≤ N * A ^ 3 := by
    have par := sum_norm_sq_dft (fun x ↦ ((F x : ℝ) : ℂ))
    rw [dF] at par
    simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at par
    calc ∑ k, (‖𝓕 φ k‖ ^ 2) ^ 2 = ∑ k, (‖𝓕 φ k‖ * ‖𝓕 φ k‖) ^ 2 :=
          sum_congr rfl fun k _ ↦ by ring
      _ = N * ∑ x, F x ^ 2 := par
      _ ≤ N * A ^ 3 := mul_le_mul_of_nonneg_left (sum_conv_sq_le hf0 hf1) hN.le
  -- Parseval for `F - G`, which is at least `g₀` in size on `Z`.
  have p3 : N * (Z.card * g₀ ^ 2) ≤ ∑ k, (‖𝓕 φ k‖ ^ 2) ^ 2 * ‖1 - m k ^ 2‖ ^ 2 := by
    have par := sum_norm_sq_dft (fun x ↦ ((F x - G x : ℝ) : ℂ))
    simp only [dDiff, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at par
    have low : (Z.card : ℝ) * g₀ ^ 2 ≤ ∑ x, (F x - G x) ^ 2 := by
      calc (Z.card : ℝ) * g₀ ^ 2 = ∑ _x ∈ Z, g₀ ^ 2 := by simp
        _ ≤ ∑ x ∈ Z, (F x - G x) ^ 2 := sum_le_sum fun x hx ↦ by
            rw [show F x = 0 from hZ x hx]
            nlinarith [hG x hx]
        _ ≤ ∑ x, (F x - G x) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
    calc (N : ℝ) * (Z.card * g₀ ^ 2) ≤ N * ∑ x, (F x - G x) ^ 2 :=
          mul_le_mul_of_nonneg_left low hN.le
      _ = _ := by rw [← par]; exact sum_congr rfl fun k _ ↦ by ring
  -- Normalize and split.
  obtain ⟨k, hk, big⟩ := exists_high_large (fun k ↦ ‖𝓕 φ k‖ ^ 2 / (N * A))
    (fun k ↦ ‖1 - m k ^ 2‖ ^ 2) (ε ^ 2) β (fun k ↦ by positivity)
    (fun k ↦ by
      have h1 : ‖1 - m k ^ 2‖ ≤ 2 := by
        calc ‖1 - m k ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖m k ^ 2‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by
              rw [norm_one, norm_pow]
              gcongr
              exact pow_le_one₀ (norm_nonneg _) (norm_boxMultiplier_le_one hL k)
          _ = 2 := by norm_num
      nlinarith [norm_nonneg (1 - m k ^ 2)])
    (by
      calc ∑ k, (‖𝓕 φ k‖ ^ 2 / (N * A)) ^ 2 = (∑ k, (‖𝓕 φ k‖ ^ 2) ^ 2) / (N * A) ^ 2 := by
            rw [sum_div]; exact sum_congr rfl fun k _ ↦ by ring
        _ ≤ N * A ^ 3 / (N * A) ^ 2 := by gcongr
        _ ≤ 1 := by
            rw [div_le_one (by positivity)]
            have := mul_le_mul_of_nonneg_left hAN (by positivity : (0 : ℝ) ≤ N * A ^ 2)
            nlinarith [this])
    (by rw [← sum_div, div_le_one hNA]; exact p1)
    (sq_nonneg ε)
    (by
      calc β = N * (Z.card * g₀ ^ 2) / (N * A) ^ 2 := by
            rw [hβ]; field_simp
        _ ≤ (∑ k, (‖𝓕 φ k‖ ^ 2) ^ 2 * ‖1 - m k ^ 2‖ ^ 2) / (N * A) ^ 2 := by gcongr
        _ = _ := by rw [sum_div]; exact sum_congr rfl fun k _ ↦ by ring)
    hgap
  refine ⟨k, hk, ?_⟩
  rw [le_div_iff₀ hNA] at big
  linarith

/-- **High-frequency coefficient bound.** Under the hypotheses of
`exists_large_coeff_of_smoothed` with `ε ≥ 0`, the large coefficient sits at a frequency
`k` with `2 π L ‖k/N‖ > ε`, a separation that does not depend on `N`. -/
theorem exists_large_coeff_far (f : ZMod N → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1) {L : ℕ} (hL : 0 < L) (Z : Finset (ZMod N))
    (hZ : ∀ x ∈ Z, conv f f x = 0) {g₀ : ℝ} (hg₀ : 0 ≤ g₀)
    (hG : ∀ x ∈ Z, g₀ ≤ conv (conv f (boxKernel L)) (conv f (boxKernel L)) x)
    {ε : ℝ} (hε : 0 ≤ ε) (hgap : ε ^ 2 < Z.card * g₀ ^ 2 / (N * (∑ x, f x) ^ 2)) :
    ∃ k : ZMod N, ε < 2 * π * L * circDist k ∧
      N * (∑ x, f x) * (Z.card * g₀ ^ 2 / (N * (∑ x, f x) ^ 2) - ε ^ 2) / 4 ≤
        ‖𝓕 (fun x ↦ (f x : ℂ)) k‖ ^ 2 := by
  obtain ⟨k, hk, big⟩ := exists_large_coeff_of_smoothed f hf0 hf1 hL Z hZ hg₀ hG hgap
  refine ⟨k, ?_, big⟩
  have far : ε < ‖1 - boxMultiplier L k ^ 2‖ := by
    by_contra h
    nlinarith [not_lt.1 h, norm_nonneg (1 - boxMultiplier (N := N) L k ^ 2)]
  exact far.trans_le (norm_one_sub_boxMultiplier_sq_le hL k)

end ZModFourier
