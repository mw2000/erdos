import Erdos336Real.PrefixWeakDensity
import Erdos336Real.UpperConditional

/-!
# Uniform density (U) from the density-growth lemma

§4 of `docs/upper-bound.md` derives (U) at `c = 1/1300` from (G1) and (P). (P) is
`density_sub_le_window`. (G1) is not yet formalized, so `GrowthG1` states it as a
proposition, in the conventions of the density modules: a set `X ⊆ ℤ × T` containing `0`,
bounded below in height, and generating the group, with `d(X) ≥ δ` and `0 < δ ≤ 1/2`, has
`d(kX) ≥ min(1/2, δ + (k − 1) δ / 13)` for `k ≥ 1`.

`uniformPrefix_of_growth` proves `UniformPrefix` from `GrowthG1`. For a basis of order at most
`r ≥ 100` with exact order `D`, let `X = rB`, `t₀ = ⌈r²/100⌉` and `k = ⌊t₀ / r⌋ ≥ 1`.

* `d(X) ≥ 1/r` and `X` generates `ℤ` (`PrefixWeakDensity`).
* (G1) with `δ = 1/r` gives `d(kX) ≥ min(1/2, (k + 12)/(13 r))`, which exceeds `1/1300`
  because `r < 100 (k + 1)`.
* `kX = (kr) B ⊆ t₀ B`, so `d(t₀ B) > 1/1300`.
* (P) with the margin `d(t₀ B) − 1/1300` gives one length `L` such that every window
  `[x, x + L)` with `x ≥ L` holds at least `L / 1300` elements of `t₀ B`.
-/

open Erdos336 Erdos336.Density Real
open scoped Pointwise

namespace Erdos336.Density

/-- **(G1) of `docs/density-growth.md` (hypothesis).** -/
def GrowthG1 : Prop :=
  ∀ (T : Type) [Fintype T] [AddCommGroup T] [Nonempty T] (X : Set (ℤ × T)) (δ : ℝ) (k : ℕ),
    (0 : ℤ × T) ∈ X → (∃ H : ℤ, ∀ x ∈ X, H ≤ x.1) → (∀ g : ℤ × T, ∃ m : ℕ, g ∈ m • (X - X)) →
    0 < δ → δ ≤ 1 / 2 → δ ≤ density X → 1 ≤ k →
    min (1 / 2) (δ + ((k : ℝ) - 1) * δ / 13) ≤ density (k • X)

end Erdos336.Density

namespace Erdos336Real

/-- The arithmetic of `k = ⌊⌈r²/100⌉ / r⌋`: `1 ≤ k`, `k r ≤ t₀` and `r < 100 (k + 1)`. -/
theorem growth_constants {r : ℕ} (hr : 100 ≤ r) :
    1 ≤ (r ^ 2 + 99) / 100 / r ∧ r * ((r ^ 2 + 99) / 100 / r) ≤ (r ^ 2 + 99) / 100 ∧
      r < 100 * ((r ^ 2 + 99) / 100 / r + 1) := by
  have hs : 100 * r ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right r hr
  set t₀ := (r ^ 2 + 99) / 100
  set k := t₀ / r
  have hr0 : 0 < r := by omega
  refine ⟨(Nat.le_div_iff_mul_le hr0).2 (by omega), Nat.mul_div_le t₀ r, ?_⟩
  have lt : t₀ < k * r + r := Nat.lt_div_mul_add hr0
  have : r * r < (100 * (k + 1)) * r := by
    rw [← sq]
    have : r ^ 2 ≤ 100 * t₀ := by omega
    nlinarith
  exact Nat.lt_of_mul_lt_mul_right this

/-- **(U) at `c = 1/1300` from (G1) and (P).** -/
theorem uniformPrefix_of_growth (growth : GrowthG1) : UniformPrefix := by
  intro r hr A D a₀ order exact ha₀ hmin
  obtain ⟨hk1, hkt, hkr⟩ := growth_constants hr
  set t₀ := (r ^ 2 + 99) / 100
  set k := t₀ / r
  set B := shiftSet A a₀
  set X := liftSet (r • B)
  have hr' : (100 : ℝ) ≤ r := by exact_mod_cast hr
  -- (G1) for `X = rB` with `δ = 1/r`.
  have h0X : (0 : ℤ × Unit) ∈ X :=
    ⟨0, Set.zero_mem_nsmul (zero_mem_shiftSet ha₀), map_zero embed⟩
  have bdd : ∃ H : ℤ, ∀ x ∈ X, H ≤ x.1 := ⟨0, by rintro _ ⟨y, -, rfl⟩; simp⟩
  have grow := growth Unit X (1 / r) k h0X bdd
    (mem_nsmul_sub_liftSet exact.1 ha₀ hmin (by omega)) (by positivity)
    (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    (inv_le_density_liftSet order ha₀ hmin (by omega)) hk1
  -- `kX ⊆ t₀ B`.
  have sub : k • X ⊆ liftSet (t₀ • B) := by
    rw [← liftSet_nsmul, ← mul_nsmul]
    exact liftSet_mono (nsmul_subset_nsmul (zero_mem_shiftSet ha₀) hkt)
  -- The growth bound exceeds `1/1300`.
  have gap : (1 / 1300 : ℝ) < density (liftSet (t₀ • B)) := by
    refine lt_of_lt_of_le ?_ (grow.trans (density_mono sub))
    refine lt_min (by norm_num) ?_
    have hk' : (r : ℝ) < 100 * (k + 1) := by exact_mod_cast hkr
    have expand : 1 / (r : ℝ) + ((k : ℝ) - 1) * (1 / r) / 13 = (k + 12) / (13 * r) := by
      field_simp
      ring
    rw [expand, lt_div_iff₀ (by positivity)]
    linarith
  -- (P) with the margin `d(t₀ B) − 1/1300`.
  obtain ⟨R₀, hR₀, N₀, hP⟩ := density_sub_le_window (liftSet (t₀ • B)) (sub_pos.2 gap)
  refine ⟨R₀ + N₀.toNat, by omega, fun x hx ↦ ?_⟩
  have hx' : N₀ ≤ (x : ℤ) := (Int.self_le_toNat N₀).trans (by exact_mod_cast (by omega))
  have := hP (R₀ + N₀.toNat) (by omega) x hx'
  rw [window_liftSet, sub_sub_cancel, le_div_iff₀ (by positivity)] at this
  linarith

/-- **Erdős #336, both formulations**, from (G1) and narrow coverage. -/
theorem problem336_of_growth (growth : GrowthG1) (coverage : NarrowCoverage) :
    Problem336 ∧ ProblemLeast :=
  ⟨problem336_of_inputs (uniformPrefix_of_growth growth) coverage,
    problemLeast_of_inputs (uniformPrefix_of_growth growth) coverage⟩

end Erdos336Real
