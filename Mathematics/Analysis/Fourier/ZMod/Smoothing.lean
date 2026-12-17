import Mathematics.Analysis.Fourier.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Smoothing over a window of length `L`

`boxKernel L` is the uniform average over the residues of `0, 1, …, L - 1`.
Convolving with it replaces `f x` by `(1/L) ∑_{j<L} f (x - j)` (`conv_boxKernel`).
Its transform is the multiplier `m k = (1/L) ∑_{j<L} e(-j k / N)` (`dft_boxKernel`).

The extraction uses two facts about `m`:

* `norm_boxMultiplier_le_one`: `‖m k‖ ≤ 1`;
* `norm_one_sub_boxMultiplier_le`: `‖1 - m k‖ ≤ π L ‖k/N‖`, where `circDist k` is the
  distance from `k/N` to the nearest integer.

So `m` is close to `1` at frequencies near zero, at a scale set by `L` alone.
-/

open Finset ZMod ComplexConjugate Real
open scoped ZMod

namespace ZModFourier

variable {N : ℕ} [NeZero N]

/-- The uniform probability kernel on the residues of `0, 1, …, L - 1`. -/
noncomputable def boxKernel (L : ℕ) (x : ZMod N) : ℝ :=
  (L : ℝ)⁻¹ * ∑ j ∈ range L, if (j : ZMod N) = x then 1 else 0

/-- The transform of `boxKernel L`. -/
noncomputable def boxMultiplier (L : ℕ) (k : ZMod N) : ℂ :=
  (L : ℂ)⁻¹ * ∑ j ∈ range L, stdAddChar (-((j : ZMod N) * k))

/-- The distance from `k / N` to the nearest integer. -/
noncomputable def circDist (k : ZMod N) : ℝ :=
  min (k.val : ℝ) ((N : ℝ) - k.val) / N

theorem conv_boxKernel (L : ℕ) (f : ZMod N → ℝ) (x : ZMod N) :
    conv f (boxKernel L) x = (L : ℝ)⁻¹ * ∑ j ∈ range L, f (x - j) := by
  simp only [conv, boxKernel, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  have point : ∀ y : ZMod N, f y * ((L : ℝ)⁻¹ * if (j : ZMod N) = x - y then 1 else 0) =
      if y = x - j then (L : ℝ)⁻¹ * f (x - j) else 0 := by
    intro y
    by_cases h : y = x - j
    · subst h; simp [mul_comm]
    · have : (j : ZMod N) ≠ x - y := fun e ↦ h (by rw [e]; ring)
      simp [h, this]
  simp only [point, sum_ite_eq', mem_univ, if_true]

theorem dft_boxKernel (L : ℕ) :
    𝓕 (fun x ↦ (boxKernel L x : ℂ)) = boxMultiplier (N := N) L := by
  ext k
  rw [dft_apply, boxMultiplier, mul_sum]
  have term : ∀ x : ZMod N, stdAddChar (-(x * k)) • ((boxKernel L x : ℝ) : ℂ) =
      ∑ j ∈ range L, if (j : ZMod N) = x then
        (L : ℂ)⁻¹ * stdAddChar (-((j : ZMod N) * k)) else 0 := by
    intro x
    simp only [boxKernel, smul_eq_mul]
    push_cast
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · subst h; simp [mul_comm]
    · simp
  simp only [term]
  rw [sum_comm]
  simp

theorem norm_stdAddChar (k : ZMod N) : ‖(stdAddChar k : ℂ)‖ = 1 := by
  rw [stdAddChar_apply]; exact Circle.norm_coe _

theorem norm_boxMultiplier_le_one {L : ℕ} (hL : 0 < L) (k : ZMod N) :
    ‖boxMultiplier L k‖ ≤ 1 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [boxMultiplier, norm_mul, norm_inv, Complex.norm_natCast]
  calc (L : ℝ)⁻¹ * ‖∑ j ∈ range L, stdAddChar (-((j : ZMod N) * k))‖
      ≤ (L : ℝ)⁻¹ * ∑ j ∈ range L, ‖(stdAddChar (-((j : ZMod N) * k)) : ℂ)‖ := by
        gcongr; exact norm_sum_le _ _
    _ = 1 := by simp [hL'.ne']

/-- A character value at `k` lies within `2π ‖k/N‖` of `1`. -/
theorem norm_stdAddChar_sub_one_le (k : ZMod N) :
    ‖(stdAddChar k : ℂ) - 1‖ ≤ 2 * π * circDist k := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have bound : ∀ j : ℤ, (j : ZMod N) = k →
      ‖(stdAddChar k : ℂ) - 1‖ ≤ 2 * π * |(j : ℝ)| / N := by
    intro j hj
    rw [← hj, stdAddChar_coe]
    have : 2 * π * Complex.I * (j : ℂ) / N = Complex.I * ((2 * π * j / N : ℝ) : ℂ) := by
      push_cast; ring
    rw [this]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * π),
      abs_of_pos hN]
  have up := bound k.val (by simp)
  have down := bound ((k.val : ℤ) - N) (by simp)
  have hval : (k.val : ℝ) < N := by exact_mod_cast k.val_lt
  rw [circDist, mul_div_assoc']
  push_cast at up down
  rw [abs_of_nonneg (Nat.cast_nonneg _)] at up
  rw [abs_of_nonpos (by linarith), neg_sub] at down
  rcases min_choice (k.val : ℝ) ((N : ℝ) - k.val) with h | h <;> rw [h] <;>
    [exact up; exact down]

/-- Multiples move a character value away from `1` at most linearly. -/
theorem norm_stdAddChar_neg_nsmul_sub_one_le (j : ℕ) (k : ZMod N) :
    ‖(stdAddChar (-((j : ZMod N) * k)) : ℂ) - 1‖ ≤ j * ‖(stdAddChar k : ℂ) - 1‖ := by
  have step : ‖(stdAddChar (-k) : ℂ) - 1‖ = ‖(stdAddChar k : ℂ) - 1‖ := by
    have := Complex.norm_conj ((stdAddChar k : ℂ) - 1)
    simpa [AddChar.map_neg_eq_conj] using this
  induction j with
  | zero => simp
  | succ j ih =>
    have split : -(((j + 1 : ℕ) : ZMod N) * k) = -((j : ZMod N) * k) + -k := by
      push_cast; ring
    rw [split, AddChar.map_add_eq_mul]
    have : (stdAddChar (-((j : ZMod N) * k)) : ℂ) * stdAddChar (-k) - 1 =
        stdAddChar (-((j : ZMod N) * k)) * (stdAddChar (-k) - 1) +
          (stdAddChar (-((j : ZMod N) * k)) - 1) := by ring
    rw [this]
    calc _ ≤ ‖(stdAddChar (-((j : ZMod N) * k)) : ℂ) * (stdAddChar (-k) - 1)‖ +
          ‖(stdAddChar (-((j : ZMod N) * k)) : ℂ) - 1‖ := norm_add_le _ _
      _ ≤ ‖(stdAddChar k : ℂ) - 1‖ + j * ‖(stdAddChar k : ℂ) - 1‖ := by
          rw [norm_mul, norm_stdAddChar, one_mul, step]
          linarith
      _ = ((j + 1 : ℕ) : ℝ) * ‖(stdAddChar k : ℂ) - 1‖ := by push_cast; ring

theorem sum_range_cast_mul_two_le (L : ℕ) : (∑ j ∈ range L, (j : ℝ)) * 2 ≤ L * L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    push_cast
    nlinarith

/-- The multiplier is within `π L ‖k/N‖` of `1`. -/
theorem norm_one_sub_boxMultiplier_le {L : ℕ} (hL : 0 < L) (k : ZMod N) :
    ‖1 - boxMultiplier L k‖ ≤ π * L * circDist k := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hd : 0 ≤ circDist k := by
    unfold circDist
    have : (k.val : ℝ) < N := by exact_mod_cast k.val_lt
    positivity
  have rewrite : 1 - boxMultiplier L k =
      (L : ℂ)⁻¹ * ∑ j ∈ range L, (1 - stdAddChar (-((j : ZMod N) * k))) := by
    rw [boxMultiplier, sum_sub_distrib, mul_sub, sum_const, card_range, nsmul_eq_mul,
      mul_one, inv_mul_cancel₀ (by exact_mod_cast hL.ne')]
  rw [rewrite, norm_mul, norm_inv, Complex.norm_natCast]
  calc (L : ℝ)⁻¹ * ‖∑ j ∈ range L, (1 - (stdAddChar (-((j : ZMod N) * k)) : ℂ))‖
      ≤ (L : ℝ)⁻¹ * ∑ j ∈ range L, (j : ℝ) * (2 * π * circDist k) := by
        gcongr
        refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
        rw [norm_sub_rev]
        exact (norm_stdAddChar_neg_nsmul_sub_one_le j k).trans
          (by gcongr; exact norm_stdAddChar_sub_one_le k)
    _ = (L : ℝ)⁻¹ * ((∑ j ∈ range L, (j : ℝ)) * 2) * (π * circDist k) := by
        rw [← sum_mul]; ring
    _ ≤ (L : ℝ)⁻¹ * (L * L) * (π * circDist k) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sum_range_cast_mul_two_le L) (by positivity))
          (by positivity)
    _ = π * L * circDist k := by field_simp

end ZModFourier
