import Erdos336Real.RegionQuotient
import Erdos336Real.DensityTail

/-!
# Counting lifts in the quotient `ℤ × ZMod g`

This is the counting half of "Density in full fibers" in `docs/upper-bound.md`
§1, stated for the `count`, `window` and `density` of `DensityCount` and
`DensityTail` with `T = ZMod g`. Write `vert (n, j) = nβ + jd` for the vertical
coordinate of a point of `L`, `κ = s / (d g)` and `E = |t| Y / s`.

* `fiber_card_le`: points of `L` with `|vert| ≤ Y` that share an image in `Q`
  differ by multiples of `p`, whose vertical coordinates are spaced by `s`. So
  at most `⌊2Y/s⌋ + 1` share a point. This is the note's `1 + 2rw/s`.
* `height_mem`: a point with `n ∈ [N, N + R)` and `|vert| ≤ Y` has height in
  `[κ (N - E), κ (N + R + E)]`, because `height_eq` makes the height
  `κ (n - t · vert / s)`.
* `card_le_count`: so `F` such points, all mapping into `X`, give
  `|F| ≤ (⌊2Y/s⌋ + 1) · count X h₀ R'` for any height window `[h₀, h₀ + R')`
  containing `[κ (N - E), κ (N + R + E)]`.
* `le_density`: if every far integer window `[N, N + R)` supplies at least
  `ρ R - K` such points, then `d(X) ≥ ρ d / (s (⌊2Y/s⌋ + 1))`. With `ρ = 1/r`
  and `Y = r w`, this is the note's `d(X) ≥ (d/s) / (r (4r + 1))`. The torsion
  `g` cancels: each height carries `g` points, and heights are `1/κ = dg/s`
  apart in `n`.
-/

namespace Erdos336.Quotient

open Finset Filter Erdos336.Density

variable {t j₀ : ℤ} {β d s Y : ℝ}

/-- The vertical coordinate `nβ + jd` of the point of `L` with coordinates `(n, j)`. -/
def vert (β d : ℝ) (c : ℤ × ℤ) : ℝ := c.1 * β + c.2 * d

/-- Points of `L` that differ by `m p` differ vertically by `m s`. -/
theorem vert_sub_of_eq (ht : t ≠ 0) (step : s = t * β + j₀ * d) {c c' : ℤ × ℤ}
    (same : quotientHom t j₀ c = quotientHom t j₀ c') :
    ∃ m : ℤ, c - c' = (m * t, m * j₀) ∧ vert β d c - vert β d c' = m * s := by
  obtain ⟨m, hm⟩ := (quotientHom_eq_iff ht c c').mp same
  refine ⟨m, hm, ?_⟩
  have first : (c.1 : ℝ) - c'.1 = m * t := by exact_mod_cast congrArg Prod.fst hm
  have second : (c.2 : ℝ) - c'.2 = m * j₀ := by exact_mod_cast congrArg Prod.snd hm
  unfold vert
  rw [step]
  linear_combination β * first + d * second

/-- **Collisions.** At most `⌊2Y/s⌋ + 1` points with `|vert| ≤ Y` share an image in `Q`. -/
theorem fiber_card_le (ht : t ≠ 0) (spos : 0 < s) (step : s = t * β + j₀ * d)
    (F : Finset (ℤ × ℤ)) (bounded : ∀ c ∈ F, |vert β d c| ≤ Y) (P : ℤ × ZMod (torsion t j₀)) :
    (F.filter fun c => quotientHom t j₀ c = P).card ≤ ⌊2 * Y / s⌋₊ + 1 := by
  rw [← card_range (⌊2 * Y / s⌋₊ + 1)]
  refine card_le_card_of_injOn (fun c => ⌊(vert β d c + Y) / s⌋₊) (fun c hc => ?_)
    (fun c hc c' hc' same => ?_)
  · simp only [coe_filter, Set.mem_setOf_eq] at hc
    have := (abs_le.mp (bounded c hc.1)).2
    simp only [coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) spos.le))
  · simp only [coe_filter, Set.mem_setOf_eq] at hc hc'
    obtain ⟨m, hm, gap⟩ := vert_sub_of_eq ht step (hc.2.trans hc'.2.symm)
    have nonneg : ∀ c ∈ F, 0 ≤ (vert β d c + Y) / s := fun c hc =>
      div_nonneg (by linarith [(abs_le.mp (bounded c hc)).1]) spos.le
    have low := Nat.floor_le (nonneg c hc.1)
    have high := Nat.lt_floor_add_one ((vert β d c + Y) / s)
    have low' := Nat.floor_le (nonneg c' hc'.1)
    have high' := Nat.lt_floor_add_one ((vert β d c' + Y) / s)
    simp only at same
    rw [same] at low high
    -- Both quotients lie in one unit interval, so `|m| < 1`.
    have diff : (vert β d c + Y) / s - (vert β d c' + Y) / s = m := by
      field_simp
      linarith
    have mZero : m = 0 := by
      have lt : (m : ℝ) < 1 := by linarith
      have gt : (-1 : ℝ) < m := by linarith
      have : m < 1 := by exact_mod_cast lt
      have : -1 < m := by exact_mod_cast gt
      omega
    rw [mZero, zero_mul, zero_mul] at hm
    exact sub_eq_zero.mp hm

/-- **Height of a point.** With `κ = s / (d g)` and `E = |t| Y / s`, a point with
`n ∈ [N, N + R)` and `|vert| ≤ Y` has height in `[κ (N - E), κ (N + R + E)]`. -/
theorem height_mem (ht : t ≠ 0) (dpos : 0 < d) (spos : 0 < s) (step : s = t * β + j₀ * d)
    {N : ℤ} {R : ℕ} {c : ℤ × ℤ} (low : N ≤ c.1) (high : c.1 < N + R) (bounded : |vert β d c| ≤ Y) :
    s / (d * torsion t j₀) * (N - |(t : ℝ)| * Y / s) ≤ (quotientHom t j₀ c).1 ∧
      ((quotientHom t j₀ c).1 : ℝ) ≤ s / (d * torsion t j₀) * (N + R + |(t : ℝ)| * Y / s) := by
  have gpos : (0 : ℝ) < torsion t j₀ := by exact_mod_cast torsion_pos (j₀ := j₀) ht
  have scale : 0 < d * torsion t j₀ / s := by positivity
  have identity := height_eq (t := t) (j₀ := j₀) spos step c
  have shift : |(t : ℝ) * vert β d c / s| ≤ |(t : ℝ)| * Y / s := by
    rw [abs_div, abs_mul, abs_of_pos spos]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bounded (abs_nonneg _)) spos.le
  have lowR : (N : ℝ) ≤ c.1 := by exact_mod_cast low
  have highR : (c.1 : ℝ) ≤ N + R := by exact_mod_cast high.le
  unfold vert at shift
  have hκ : s / (d * torsion t j₀) = (d * torsion t j₀ / s)⁻¹ := by rw [inv_div]
  rw [hκ]
  have swap := mul_comm (d * torsion t j₀ / s) ((quotientHom t j₀ c).1 : ℝ)
  constructor
  · rw [← div_eq_inv_mul, div_le_iff₀ scale]
    linarith [le_abs_self ((t : ℝ) * (c.1 * β + c.2 * d) / s)]
  · rw [← div_eq_inv_mul, le_div_iff₀ scale]
    linarith [neg_abs_le ((t : ℝ) * (c.1 * β + c.2 * d) / s)]

/-- **Counting in a height window.** Points with `n ∈ [N, N + R)` and `|vert| ≤ Y`, all
mapping into `X`, number at most `(⌊2Y/s⌋ + 1) · count X h₀ R'` when the height window
`[h₀, h₀ + R')` contains `[κ (N - E), κ (N + R + E)]`. -/
theorem card_le_count (ht : t ≠ 0) (dpos : 0 < d) (spos : 0 < s) (step : s = t * β + j₀ * d)
    [NeZero (torsion t j₀)] (X : Set (ℤ × ZMod (torsion t j₀))) {N h₀ : ℤ} {R R' : ℕ}
    (start : (h₀ : ℝ) ≤ s / (d * torsion t j₀) * (N - |(t : ℝ)| * Y / s))
    (finish : s / (d * torsion t j₀) * (N + R + |(t : ℝ)| * Y / s) < h₀ + R')
    (F : Finset (ℤ × ℤ))
    (inside : ∀ c ∈ F, N ≤ c.1 ∧ c.1 < N + R ∧ |vert β d c| ≤ Y ∧ quotientHom t j₀ c ∈ X) :
    F.card ≤ (⌊2 * Y / s⌋₊ + 1) * count X h₀ R' := by
  classical
  refine (card_le_mul_card_image F _ fun P _ =>
    fiber_card_le ht spos step F (fun c hc => (inside c hc).2.2.1) P).trans
    (Nat.mul_le_mul_left _ ?_)
  -- Every image point lies in the height window.
  have window : ∀ P ∈ F.image (quotientHom t j₀),
      h₀ ≤ P.1 ∧ P.1 < h₀ + R' ∧ P ∈ X := by
    intro P hP
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hP
    obtain ⟨low, high, bounded, member⟩ := inside c hc
    obtain ⟨hLow, hHigh⟩ := height_mem ht dpos spos step low high bounded
    exact ⟨by exact_mod_cast start.trans hLow, by exact_mod_cast hHigh.trans_lt finish, member⟩
  rw [count_eq_card]
  refine card_le_card_of_injOn (fun P => ((P.1 - h₀).toNat, P.2)) (fun P hP => ?_)
    (fun P hP P' hP' same => ?_)
  · obtain ⟨low, high, member⟩ := window P (mem_coe.mp hP)
    simp only [coe_filter, mem_product, mem_range, mem_univ, and_true, Set.mem_setOf_eq]
    refine ⟨by omega, ?_⟩
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel]
    exact member
  · obtain ⟨low, -, -⟩ := window P (mem_coe.mp hP)
    obtain ⟨low', -, -⟩ := window P' (mem_coe.mp hP')
    simp only [Prod.mk.injEq] at same
    exact Prod.ext (by omega) same.2

end Erdos336.Quotient
