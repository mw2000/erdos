import Mathlib.Analysis.Fourier.ZMod

/-!
# Convolution and Parseval on `ZMod N`

Mathlib's `ZMod.dft` is the unnormalized transform
`𝓕 φ k = ∑ j, e(-j k / N) φ j`, where `e` is `ZMod.stdAddChar`.
This file adds the two identities the Fourier extraction needs:

* `dft_conv`: the transform turns convolution into pointwise product;
* `sum_norm_sq_dft`: Parseval, `∑ k, ‖𝓕 φ k‖² = N ∑ x, ‖φ x‖²`.

Convolution uses counting measure, `conv φ ψ x = ∑ y, φ y * ψ (x - y)`.
-/

open Finset ZMod ComplexConjugate
open scoped ZMod

namespace Erdos336Real

variable {N : ℕ} [NeZero N]

/-- Additive convolution on `ZMod N` with counting measure. -/
def conv {R : Type*} [CommRing R] (φ ψ : ZMod N → R) (x : ZMod N) : R :=
  ∑ y, φ y * ψ (x - y)

theorem ofReal_conv (φ ψ : ZMod N → ℝ) (x : ZMod N) :
    ((conv φ ψ x : ℝ) : ℂ) = conv (fun y ↦ (φ y : ℂ)) (fun y ↦ (ψ y : ℂ)) x := by
  simp [conv]

/-- The transform of a convolution is the product of the transforms. -/
theorem dft_conv (φ ψ : ZMod N → ℂ) : 𝓕 (conv φ ψ) = 𝓕 φ * 𝓕 ψ := by
  ext k
  rw [Pi.mul_apply, dft_apply, dft_apply, dft_apply, sum_mul_sum]
  simp only [conv, smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x ↦ ?_
  have split : -(x * k) = -(y * k) + -((x - y) * k) := by ring
  simp only [Equiv.subRight_apply, split, AddChar.map_add_eq_mul]
  ring

/-- Orthogonality of the characters `k ↦ e(-x k / N)`. -/
theorem sum_stdAddChar_mul_conj (x y : ZMod N) :
    ∑ k : ZMod N, stdAddChar (-(x * k)) * conj (stdAddChar (-(y * k))) =
      if x = y then (N : ℂ) else 0 := by
  have shift : ∀ k : ZMod N,
      stdAddChar (-(x * k)) * conj (stdAddChar (-(y * k))) = stdAddChar (k * (y - x)) := by
    intro k
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [shift]
  rw [AddChar.sum_mulShift _ (isPrimitive_stdAddChar N)]
  simp [sub_eq_zero, eq_comm]

/-- Parseval's identity for the unnormalized transform. -/
theorem sum_norm_sq_dft (φ : ZMod N → ℂ) :
    ∑ k, ‖𝓕 φ k‖ ^ 2 = N * ∑ x, ‖φ x‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj']
  calc ∑ k, 𝓕 φ k * conj (𝓕 φ k)
      = ∑ k, ∑ x, ∑ y, φ x * conj (φ y) *
          (stdAddChar (-(x * k)) * conj (stdAddChar (-(y * k)))) := by
        refine sum_congr rfl fun k _ ↦ ?_
        rw [dft_apply, map_sum, sum_mul_sum]
        simp only [smul_eq_mul, map_mul]
        refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
        ring
    _ = ∑ x, ∑ y, φ x * conj (φ y) *
          ∑ k, stdAddChar (-(x * k)) * conj (stdAddChar (-(y * k))) := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [sum_comm]
        simp only [mul_sum]
    _ = N * ∑ x, φ x * conj (φ x) := by
        simp only [sum_stdAddChar_mul_conj, mul_ite, mul_zero, sum_ite_eq, mem_univ,
          if_true, mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        ring

end Erdos336Real
