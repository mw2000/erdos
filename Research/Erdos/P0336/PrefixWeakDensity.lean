import Research.Erdos.P0336.PrefixBasis
import Research.Erdos.P0336.PrefixEmbed
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The sumset `rB` has uniform density at least `1 / r` and generates `ℤ`

§4 of `Research/Erdos/P0336/upper-bound.md` applies (G1) to `X = rB` in `G = ℤ`, where
`B = A − min A` and `A` has order at most `r`. This file supplies two hypotheses of (G1).

* `le_mul_windowCount`: every large `x` is `j a₀ + y` with `1 ≤ j ≤ r` and `y ∈ rB`, so a
  window of length `R` far out satisfies `R ≤ r |rB ∩ I|`, where `I` is the window extended
  down by `r a₀`. This is the note's `|I| ≤ r |rB ∩ I| + r² a`.
* `inv_le_density_liftSet`: hence `d(rB) ≥ 1 / r`.
* `mem_nsmul_sub_liftSet`: if `A` covers with `D` summands, then `DB` contains two consecutive
  integers, so `±1 ∈ D(rB − rB)` and every integer lies in some `m (rB − rB)`.
-/

open Finset Filter Erdos336 TailDensity
open scoped Pointwise Topology

namespace Erdos336Real

variable {A : BasisSet} {a₀ r : ℕ}

/-- **Weak order covers windows by `r` shifts of `rB`.** -/
theorem le_mul_windowCount (order : OrderAtMost A r) (ha₀ : A a₀) (hmin : ∀ a, A a → a₀ ≤ a) :
    ∃ N, ∀ m, N ≤ m → ∀ R, R ≤ r * windowCount (r • shiftSet A a₀) m (R + r * a₀) := by
  classical
  obtain ⟨N, cover⟩ := order
  refine ⟨N + 1, fun m hm R ↦ ?_⟩
  set Q := r • shiftSet A a₀
  set I := Ico (m + r * a₀) (m + r * a₀ + R)
  set W := (Ico m (m + (R + r * a₀))).filter (· ∈ Q)
  -- Every `x ∈ I` is `j a₀ + y` with `1 ≤ j ≤ r` and `y ∈ rB`.
  have cover' : I ⊆ (Icc 1 r).biUnion fun j ↦ I.filter fun x ↦ x - j * a₀ ∈ Q := by
    intro x hx
    have hxI := mem_Ico.1 hx
    obtain ⟨j, hj, rep⟩ := cover x (by omega)
    obtain ⟨y, hy, hxy⟩ := exists_mem_nsmul_of_represents hmin rep
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | pos
      · have : y = 0 := by simpa using hy
        omega
      · exact pos
    refine mem_biUnion.2 ⟨j, mem_Icc.2 ⟨hj1, hj⟩, mem_filter.2 ⟨hx, ?_⟩⟩
    rw [hxy, Nat.add_sub_cancel_left]
    exact nsmul_subset_nsmul (zero_mem_shiftSet ha₀) hj hy
  -- Each shift `x ↦ x − j a₀` maps its part of `I` into `rB ∩ [m, m + R + r a₀)`.
  have part : ∀ j ∈ Icc 1 r, (I.filter fun x ↦ x - j * a₀ ∈ Q).card ≤ W.card := by
    intro j hj
    have hja : j * a₀ ≤ r * a₀ := Nat.mul_le_mul_right a₀ (mem_Icc.1 hj).2
    refine card_le_card_of_injOn (· - j * a₀) (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_)
    · obtain ⟨hxI, hxQ⟩ := mem_filter.1 hx
      have := mem_Ico.1 hxI
      show x - j * a₀ ∈ (W : Set ℕ)
      exact mem_coe.2 (mem_filter.2 ⟨mem_Ico.2 ⟨by omega, by omega⟩, hxQ⟩)
    · have := mem_Ico.1 (mem_filter.1 hx).1
      have := mem_Ico.1 (mem_filter.1 hy).1
      simp only at hxy
      omega
  calc R = I.card := by simp [I]
    _ ≤ _ := card_le_card cover'
    _ ≤ ∑ j ∈ Icc 1 r, (I.filter fun x ↦ x - j * a₀ ∈ Q).card := card_biUnion_le
    _ ≤ ∑ _j ∈ Icc 1 r, W.card := sum_le_sum part
    _ = r * windowCount Q m (R + r * a₀) := by simp [W, windowCount]

/-- **`d(rB) ≥ 1 / r`.** -/
theorem inv_le_density_liftSet (order : OrderAtMost A r) (ha₀ : A a₀)
    (hmin : ∀ a, A a → a₀ ≤ a) (hr : 0 < r) :
    1 / (r : ℝ) ≤ density (liftSet (r • shiftSet A a₀)) := by
  obtain ⟨N, cover⟩ := le_mul_windowCount order ha₀ hmin
  set C := r * a₀
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  -- The level `R / (r (R + C))` is reached by every far window of length `R + C`.
  have level : ∀ R : ℕ, 0 < R →
      1 / (r : ℝ) * (R / (R + C : ℕ)) ≤ density (liftSet (r • shiftSet A a₀)) := by
    intro R hR
    refine le_density ⟨R + C, by omega, ?_⟩
    filter_upwards [eventually_ge_atTop (N : ℤ)] with n hn
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ n)
    have hRC : (0 : ℝ) < (R + C : ℕ) := by exact_mod_cast (by omega : 0 < R + C)
    rw [window_liftSet, one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) hRC]
    have h : (R : ℝ) ≤ r * windowCount (r • shiftSet A a₀) m (R + C) := by
      exact_mod_cast cover m (by omega) R
    calc (R : ℝ) * (R + C : ℕ) ≤ (r * windowCount (r • shiftSet A a₀) m (R + C)) * (R + C : ℕ) :=
          mul_le_mul_of_nonneg_right h hRC.le
      _ = _ := by ring
  have lim : Tendsto (fun R : ℕ ↦ 1 / (r : ℝ) * (R / (R + C : ℕ))) atTop (𝓝 (1 / r * 1)) := by
    refine tendsto_const_nhds.mul ?_
    simpa using tendsto_natCast_div_add_atTop (C : ℝ)
  rw [← mul_one (1 / (r : ℝ))]
  exact le_of_tendsto lim (eventually_gt_atTop 0 |>.mono level)

/-- **`rB` generates `ℤ`.** If `A` covers with `D` summands, every element of `ℤ × Unit` lies
in some `m (rB − rB)`. -/
theorem mem_nsmul_sub_liftSet {D : ℕ} (covers : CoversExactly A D) (ha₀ : A a₀)
    (hmin : ∀ a, A a → a₀ ≤ a) (hr : 1 ≤ r) (g : ℤ × Unit) :
    ∃ m : ℕ, g ∈ m • (liftSet (r • shiftSet A a₀) - liftSet (r • shiftSet A a₀)) := by
  obtain ⟨N, cover⟩ := covers
  set X := liftSet (r • shiftSet A a₀)
  -- Two consecutive integers in `DB ⊆ D (rB)`.
  obtain ⟨y₁, hy₁, e₁⟩ := exists_mem_nsmul_of_represents hmin (cover N le_rfl)
  obtain ⟨y₂, hy₂, e₂⟩ := exists_mem_nsmul_of_represents hmin (cover (N + 1) (by omega))
  have sub : D • shiftSet A a₀ ⊆ D • (r • shiftSet A a₀) := by
    rw [← mul_nsmul]
    exact nsmul_subset_nsmul (zero_mem_shiftSet ha₀) (Nat.le_mul_of_pos_left D hr)
  have mem : ∀ y ∈ D • shiftSet A a₀, embed y ∈ D • X := fun y hy ↦ by
    rw [← liftSet_nsmul]; exact ⟨y, sub hy, rfl⟩
  have pm : ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → ((ε, ()) : ℤ × Unit) ∈ D • (X - X) := by
    rintro ε (rfl | rfl) <;> rw [nsmul_sub]
    · refine ⟨_, mem y₂ hy₂, _, mem y₁ hy₁, ?_⟩
      ext; simp; omega
    · refine ⟨_, mem y₁ hy₁, _, mem y₂ hy₂, ?_⟩
      ext; simp; omega
  obtain ⟨z, u⟩ := g
  obtain ⟨n, hz | hz⟩ := Int.eq_nat_or_neg z
  · refine ⟨n * D, ?_⟩
    rw [mul_comm, mul_nsmul]
    convert Set.nsmul_mem_nsmul (n := n) (pm 1 (Or.inl rfl)) using 1
    ext; simp [hz]
  · refine ⟨n * D, ?_⟩
    rw [mul_comm, mul_nsmul]
    convert Set.nsmul_mem_nsmul (n := n) (pm (-1) (Or.inr rfl)) using 1
    ext; simp [hz]

end Erdos336Real
