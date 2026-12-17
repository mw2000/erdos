import Research.Erdos.P0336.RegionCover

/-!
# From the phases of large integers to the circle cover

In `Research/Erdos/P0336/upper-bound.md` §1, the weak cover puts the phase `Nβ mod d` of every
large `N` in some interval `iγ + [0, iw]` with `i ≤ r`. The note then covers
the whole circle by the enlarged intervals `iγ + [0, (i+1)w]`, splitting into
a dense irrational orbit and a rational grid.

We use a single step instead of that case split. The lifted difference
`s = y_v - y_u` satisfies `s = tβ + j₀d` with `t = v - u`, and `0 < s ≤ w`. So
moving `N` to `N + t` moves the phase forward by `s`. From a large enough start,
the phases `N₁β + ks` for `0 ≤ k ≤ ⌈d/s⌉` meet every arc of length `w`
of the circle, and every such `N₁ + kt` is still large. A point `Y` of the circle lies
within `w` after the phase of some large `N`, and that phase lies in
`iγ + [0, iw]`, so `Y` lies in `iγ + [0, (i+1)w]`. This never uses
irrationality, and `t` may have either sign.
-/

namespace Erdos336

/-- The phase `Nβ mod d` of every integer `N ≥ N₀` lies in some `iγ + [0, iw]`
with `i ≤ r`. -/
def PhaseCovers (r : ℕ) (β γ d w : ℝ) (N₀ : ℤ) : Prop :=
  ∀ N : ℤ, N₀ ≤ N → ∃ i : ℕ, i ≤ r ∧ ∃ j : ℤ, i * γ ≤ N * β - j * d ∧ N * β - j * d ≤ i * γ + i * w

/-- Multiples of `s > 0` meet every interval `[a, a + s)` with `0 ≤ a < d`, using a
multiplier at most `⌈d/s⌉`. -/
theorem exists_multiple_near {a d s : ℝ} (spos : 0 < s) (aNonneg : 0 ≤ a) (aLt : a < d) :
    ∃ k : ℕ, a ≤ k * s ∧ k * s < a + s ∧ k ≤ ⌈d / s⌉.toNat := by
  have ceilNonneg : 0 ≤ ⌈a / s⌉ := Int.ceil_nonneg (div_nonneg aNonneg spos.le)
  have cast : ((⌈a / s⌉.toNat : ℕ) : ℝ) = (⌈a / s⌉ : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg ceilNonneg]
  refine ⟨⌈a / s⌉.toNat, ?_, ?_, ?_⟩
  · rw [cast, ← div_le_iff₀ spos]
    exact Int.le_ceil _
  · rw [cast]
    have below : (⌈a / s⌉ : ℝ) - 1 < a / s := by linarith [Int.ceil_lt_add_one (a / s)]
    rw [lt_div_iff₀ spos] at below
    linarith
  · exact Int.toNat_le_toNat (Int.ceil_mono (div_le_div_of_nonneg_right aLt.le spos.le))

/-- **Phases to circle.** A phase cover of the large integers and a step
`s = tβ + j₀d` with `0 < s ≤ w` give the circle cover by the enlarged
intervals. -/
theorem PhaseCovers.circleCovers {r : ℕ} {β γ d w s : ℝ} {N₀ t j₀ : ℤ}
    (phase : PhaseCovers r β γ d w N₀) (dpos : 0 < d) (spos : 0 < s) (sLe : s ≤ w)
    (step : s = t * β + j₀ * d) : CircleCovers r γ d w := by
  intro Y
  -- Start far enough out that `⌈d/s⌉` steps of `t` stay above `N₀`.
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈d / s⌉.toNat := ⟨_, rfl⟩
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℤ, N₁ = N₀ + |t| * K := ⟨_, rfl⟩
  -- Reduce the target `Y - w - N₁β` into `[0, d)`.
  obtain ⟨J, hJ⟩ : ∃ J : ℤ, J = ⌊(Y - w - N₁ * β) / d⌋ := ⟨_, rfl⟩
  have reducedLow : 0 ≤ Y - w - N₁ * β - J * d := by
    have := Int.floor_le ((Y - w - N₁ * β) / d)
    rw [← hJ, le_div_iff₀ dpos] at this
    linarith
  have reducedHigh : Y - w - N₁ * β - J * d < d := by
    have := Int.lt_floor_add_one ((Y - w - N₁ * β) / d)
    rw [← hJ, div_lt_iff₀ dpos] at this
    linarith
  obtain ⟨k, kLow, kHigh, kLe⟩ := exists_multiple_near spos reducedLow reducedHigh
  rw [← hK] at kLe
  -- `N = N₁ + k t` is large and its phase is `N₁ β + k s` modulo `d`.
  have large : N₀ ≤ N₁ + k * t := by
    have more : |t| * (k : ℤ) ≤ |t| * K := mul_le_mul_of_nonneg_left (by exact_mod_cast kLe) (abs_nonneg t)
    have back : -(|t| * (k : ℤ)) ≤ k * t := by
      have := neg_abs_le t
      nlinarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)]
    omega
  obtain ⟨i, atMost, j, low, high⟩ := phase (N₁ + k * t) large
  have phaseShift : ((N₁ + k * t : ℤ) : ℝ) * β = N₁ * β + k * s - (k * j₀ : ℤ) * d := by
    rw [step]
    push_cast
    ring
  refine ⟨i, atMost, J + k * j₀ + j, ?_, ?_⟩ <;> push_cast at phaseShift low high ⊢ <;> linarith

end Erdos336
