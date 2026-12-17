import Mathematics.Analysis.Fourier.ZMod.Translation
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The limiting character (§4, Step 4)

Each bad residue in §4 gives a modulus `N i`, a frequency `k i ∈ ZMod (N i)` with a large
coefficient, and Step 3's bound at every `b ∈ B`. Mapped to the unit circle by
`ZMod.toAddCircle`, the frequencies `θ i = k i / N i` have a convergent subsequence. The
lower bound `δ ≤ ‖θ i‖` survives in the limit, and the error term `b / N i` in Step 3
disappears because `b` is fixed while `N i → ∞`.

* `circDist_eq_norm_toAddCircle`: `circDist` is the norm on `UnitAddCircle`.
* `exists_limit_of_bounds`: the compactness argument, for any sequence on the circle.
* `exists_thin_character`: Steps 3 and 4 together. A coefficient of size at least `N i · M`
  at a frequency at least `δ` from zero, with `L¹` translation defect at most
  `2 (N i · η + b)` for each `b ∈ B`, gives `θ` with `‖θ‖ ≥ δ` and `‖b θ‖ ≤ η / (2M)`
  for every `b ∈ B`.

With `M = c²/6` from `exists_large_coeff_far_of_uniform`, the last bound is `3η/c²`,
as in `Research/Erdos/P0336/upper-bound.md`.
-/

open Finset ZMod Filter Topology
open scoped ZMod

namespace ZModFourier

/-- `circDist` is the distance to the nearest integer, read on the unit circle. -/
theorem circDist_eq_norm_toAddCircle {N : ℕ} [NeZero N] (j : ZMod N) :
    circDist j = ‖toAddCircle j‖ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hv : (j.val : ℝ) < N := by exact_mod_cast j.val_lt
  have hv0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  rw [toAddCircle_apply, circDist]
  rcases le_total (j.val : ℝ) (N - j.val) with h | h
  · rw [min_eq_left h, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2,
      abs_of_nonneg (by positivity)]
    rw [abs_one, abs_of_nonneg (by positivity), div_le_iff₀ hN]
    linarith
  · have shift : ((j.val / N - 1 : ℝ) : UnitAddCircle) = ((j.val / N : ℝ) : UnitAddCircle) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    have hle : (j.val : ℝ) / N ≤ 1 := (div_le_one hN).2 hv.le
    rw [min_eq_right h, ← shift,
      (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2,
      abs_of_nonpos (by linarith)]
    · field_simp
      ring
    · have half : (1 : ℝ) / 2 ≤ j.val / N := by rw [le_div_iff₀ hN]; linarith
      rw [abs_one, abs_of_nonpos (by linarith)]
      linarith

theorem toAddCircle_natCast_mul {N : ℕ} [NeZero N] (b : ℕ) (k : ZMod N) :
    toAddCircle ((b : ZMod N) * k) = b • toAddCircle k := by
  rw [← nsmul_eq_mul, map_nsmul]

/-- **Compactness.** If `‖θ n‖ ≥ δ` eventually, and for each `b ∈ B` eventually
`‖b θ n‖ ≤ C₁ + C₂ b / h n` with `h n → ∞`, then some `θ` has `‖θ‖ ≥ δ` and `‖b θ‖ ≤ C₁`
for every `b ∈ B`. -/
theorem exists_limit_of_bounds (θ : ℕ → UnitAddCircle) (h : ℕ → ℝ)
    (hh : Tendsto h atTop atTop) {δ C₁ C₂ : ℝ} (B : Set ℕ)
    (far : ∀ᶠ n in atTop, δ ≤ ‖θ n‖)
    (near : ∀ b ∈ B, ∀ᶠ n in atTop, ‖b • θ n‖ ≤ C₁ + C₂ * b / h n) :
    ∃ θ' : UnitAddCircle, δ ≤ ‖θ'‖ ∧ ∀ b ∈ B, ‖b • θ'‖ ≤ C₁ := by
  obtain ⟨θ', -, φ, hφ, lim⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set UnitAddCircle)).tendsto_subseq
      (fun n ↦ Set.mem_univ (θ n))
  refine ⟨θ', ?_, fun b hb ↦ ?_⟩
  · exact ge_of_tendsto ((continuous_norm.tendsto θ').comp lim) (hφ.tendsto_atTop.eventually far)
  · have limNorm : Tendsto (fun n ↦ ‖b • θ (φ n)‖) atTop (𝓝 ‖b • θ'‖) :=
      ((continuous_id.nsmul b).norm.tendsto θ').comp lim
    have limBound : Tendsto (fun n ↦ C₁ + C₂ * b / h (φ n)) atTop (𝓝 C₁) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (hh.comp hφ.tendsto_atTop))
    exact le_of_tendsto_of_tendsto limNorm limBound (hφ.tendsto_atTop.eventually (near b hb))

/-- **Steps 3 and 4.** Moduli `N i → ∞`, frequencies `k i` at least `δ` from zero with
coefficients at least `N i · M`, and `L¹` translation defects at most `2 (N i · η + b)` for
each fixed `b ∈ B` give a limit `θ` with `‖θ‖ ≥ δ` and `‖b θ‖ ≤ η / (2M)` on `B`. -/
theorem exists_thin_character {N : ℕ → ℕ} [∀ i, NeZero (N i)]
    (hN : Tendsto (fun i ↦ (N i : ℝ)) atTop atTop)
    (f : ∀ i, ZMod (N i) → ℝ) (k : ∀ i, ZMod (N i)) {M δ η : ℝ} (hM : 0 < M)
    (large : ∀ᶠ i in atTop, (N i : ℝ) * M ≤ ‖𝓕 (fun x ↦ (f i x : ℂ)) (k i)‖)
    (far : ∀ᶠ i in atTop, δ ≤ circDist (k i)) (B : Set ℕ)
    (shift : ∀ b ∈ B, ∀ᶠ i in atTop,
      ∑ x, |f i (x - (b : ZMod (N i))) - f i x| ≤ 2 * ((N i : ℝ) * η + b)) :
    ∃ θ : UnitAddCircle, δ ≤ ‖θ‖ ∧ ∀ b ∈ B, ‖b • θ‖ ≤ η / (2 * M) := by
  refine exists_limit_of_bounds (fun i ↦ toAddCircle (k i)) (fun i ↦ (N i : ℝ)) hN
    (C₂ := 1 / (2 * M)) B ?_ fun b hb ↦ ?_
  · filter_upwards [far] with i hi
    rwa [← circDist_eq_norm_toAddCircle]
  · filter_upwards [large, shift b hb] with i hl hs
    have hNi : (0 : ℝ) < N i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N i))
    rw [← toAddCircle_natCast_mul, ← circDist_eq_norm_toAddCircle]
    refine (circDist_mul_le (f i) _ (k i) hM hl hs).trans (le_of_eq ?_)
    field_simp
    ring

end ZModFourier
