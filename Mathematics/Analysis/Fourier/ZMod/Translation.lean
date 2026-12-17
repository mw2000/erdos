import Mathematics.Analysis.Fourier.ZMod.Smoothing

/-!
# Near-invariance under translation (§4, Step 3)

If translating `f` by `b` changes it little in `L¹`, then every large Fourier coefficient
sits at a frequency `k` for which `b k / N` is close to an integer. Precisely
(`norm_dft_mul_circDist_le`):

`‖f̂ k‖ · 4 ‖b k / N‖ ≤ ∑ₓ |f (x - b) - f x|`.

This combines three facts:

* `dft_translate`: translation by `b` multiplies `f̂ k` by `e(-b k / N)`;
* `norm_dft_le`: `‖ĝ k‖ ≤ ∑ ‖g‖`;
* `four_mul_circDist_le`: `‖e(j/N) - 1‖ ≥ 4 ‖j/N‖`, by Jordan's inequality `sin x ≥ 2x/π`.

`circDist_mul_le` restates it in the form the note uses: a coefficient of size at least
`N M` and an `L¹` defect at most `D` give `‖b k / N‖ ≤ D / (4 N M)`.
-/

open Finset ZMod Real ComplexConjugate
open scoped ZMod

namespace ZModFourier

variable {N : ℕ} [NeZero N]

theorem circDist_nonneg (k : ZMod N) : 0 ≤ circDist k := by
  unfold circDist
  have : (k.val : ℝ) < N := by exact_mod_cast k.val_lt
  positivity

/-- `‖e(j/N) - 1‖ ≥ 4 ‖j/N‖`. -/
theorem four_mul_circDist_le (j : ZMod N) : 4 * circDist j ≤ ‖(stdAddChar j : ℂ) - 1‖ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hv : (j.val : ℝ) < N := by exact_mod_cast j.val_lt
  have hv0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  have eq : ‖(stdAddChar j : ℂ) - 1‖ = 2 * |Real.sin (π * j.val / N)| := by
    rw [stdAddChar_apply, toCircle_apply]
    have : 2 * π * Complex.I * (j.val : ℂ) / N = Complex.I * ((2 * π * j.val / N : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
    congr 3
    ring
  -- Jordan's inequality at `π t` for `0 ≤ t ≤ 1/2`.
  have jordan : ∀ t : ℝ, 0 ≤ t → 2 * t ≤ 1 → 2 * t ≤ Real.sin (π * t) := by
    intro t ht0 ht1
    have s := Real.mul_le_sin (x := π * t) (by positivity) (by nlinarith [Real.pi_pos])
    have : 2 / π * (π * t) = 2 * t := by field_simp
    linarith
  rw [eq, circDist]
  rcases le_total (j.val : ℝ) (N - j.val) with h | h
  · rw [min_eq_left h]
    have s := jordan (j.val / N) (by positivity) (by rw [← mul_div_assoc, div_le_one hN]; linarith)
    rw [← mul_div_assoc, ← mul_div_assoc] at s
    have : 4 * ((j.val : ℝ) / N) = 2 * (2 * j.val / N) := by ring
    linarith [le_abs_self (Real.sin (π * j.val / N))]
  · rw [min_eq_right h]
    have hs : Real.sin (π * j.val / N) = Real.sin (π * ((N - j.val) / N)) := by
      rw [← Real.sin_pi_sub]
      congr 1
      field_simp
    have s := jordan ((N - j.val) / N) (div_nonneg (by linarith) hN.le)
      (by rw [← mul_div_assoc, div_le_one hN]; linarith)
    rw [hs]
    linarith [le_abs_self (Real.sin (π * ((N - j.val) / N)))]

/-- Translating by `b` multiplies the transform by `e(-b k / N)`. -/
theorem dft_translate (f : ZMod N → ℂ) (b k : ZMod N) :
    𝓕 (fun x ↦ f (x - b)) k = stdAddChar (-(b * k)) * 𝓕 f k := by
  rw [dft_apply, dft_apply, mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight b) _ _ fun x ↦ ?_
  simp only [Equiv.subRight_apply, smul_eq_mul]
  rw [← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 1
  congr 1
  ring

theorem norm_dft_le (g : ZMod N → ℂ) (k : ZMod N) : ‖𝓕 g k‖ ≤ ∑ x, ‖g x‖ := by
  rw [dft_apply]
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun x _ ↦ ?_))
  rw [norm_smul, norm_stdAddChar, one_mul]

/-- **Step 3.** A coefficient times the distance of `b k / N` from the integers is at most
the `L¹` change of `f` under translation by `b`. -/
theorem norm_dft_mul_circDist_le (f : ZMod N → ℝ) (b k : ZMod N) :
    ‖𝓕 (fun x ↦ (f x : ℂ)) k‖ * (4 * circDist (b * k)) ≤ ∑ x, |f (x - b) - f x| := by
  set φ : ZMod N → ℂ := fun x ↦ (f x : ℂ) with hφ
  have diff : 𝓕 (fun x ↦ ((f (x - b) - f x : ℝ) : ℂ)) k =
      (stdAddChar (-(b * k)) - 1) * 𝓕 φ k := by
    have split : (fun x ↦ ((f (x - b) - f x : ℝ) : ℂ)) = (fun x ↦ φ (x - b)) - φ := by
      ext x; simp [hφ]
    rw [split, map_sub, Pi.sub_apply, dft_translate]
    ring
  have bound := norm_dft_le (fun x ↦ ((f (x - b) - f x : ℝ) : ℂ)) k
  rw [diff, norm_mul] at bound
  simp only [Complex.norm_real, Real.norm_eq_abs] at bound
  have conjEq : ‖(stdAddChar (-(b * k)) : ℂ) - 1‖ = ‖(stdAddChar (b * k) : ℂ) - 1‖ := by
    have := Complex.norm_conj ((stdAddChar (b * k) : ℂ) - 1)
    simpa [AddChar.map_neg_eq_conj] using this
  rw [conjEq] at bound
  calc ‖𝓕 φ k‖ * (4 * circDist (b * k)) = 4 * circDist (b * k) * ‖𝓕 φ k‖ := by ring
    _ ≤ ‖(stdAddChar (b * k) : ℂ) - 1‖ * ‖𝓕 φ k‖ :=
        mul_le_mul_of_nonneg_right (four_mul_circDist_le _) (norm_nonneg _)
    _ ≤ _ := bound

/-- Step 3 in the note's form: a coefficient of size at least `N M` and an `L¹`
translation defect at most `D` give `‖b k / N‖ ≤ D / (4 N M)`. -/
theorem circDist_mul_le (f : ZMod N → ℝ) (b k : ZMod N) {M D : ℝ} (hM : 0 < M)
    (large : N * M ≤ ‖𝓕 (fun x ↦ (f x : ℂ)) k‖) (defect : ∑ x, |f (x - b) - f x| ≤ D) :
    circDist (b * k) ≤ D / (4 * N * M) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have step := norm_dft_mul_circDist_le f b k
  have h0 := circDist_nonneg (b * k)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right large (by positivity : (0 : ℝ) ≤ 4 * circDist (b * k))]

end ZModFourier
