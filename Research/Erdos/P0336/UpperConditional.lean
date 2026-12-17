import Research.Erdos.P0336.FourierArc
import Research.Erdos.P0336.PrefixCharacter
import Research.Erdos.P0336.RegionRepresentationBound

/-!
# The one-third upper bound from two outstanding hypotheses

This module chains §4 and §1 of `Research/Erdos/P0336/upper-bound.md` for every basis. Only two inputs
remain, and both are stated as explicit propositions:

* `UniformPrefix` is (U) at `c = 1/1300`. For `r ≥ 100` and every basis `A` of order at
  most `r` with an exact order, the shift `B = A − min A` has `⌈r²/100⌉ • B` meeting every
  window `[x, x + L)` with `x ≥ L` in at least `L / 1300` points, for some `L > 0`.
* `NarrowCoverage` is bounded coset coverage for narrow lifts. Take lifts `y a = aθ + j` in
  an arc of width `0 < w ≤ C₀/r²`, where `C₀ = thinWidth`, and members `u, v` with
  `(r − 1) w ≤ r (y v − y u)`. Then, for the lift lattice `{(n, nβ + jd)}`, some
  `k ≤ latticeRepeats` has `CosetCovers` with `k r` summands in the window
  `[k r w, k r w + d)`.

The chain for one basis with `r ≥ 100` and exact order `D > r²/3` (`latticeBound_of_inputs`):

1. `OrderAtMost.exists_thin_character` (§4) gives `θ` with `‖θ‖ ≥ c²/(6πL)` and
   `‖bθ‖ ≤ 600/(c² r²)` on `B`.
2. `exists_arc_of_thin_character` with `η = 1/r` gives lifts in an arc of width
   `w ≤ 1200/(c² r²) = C₀/r²` and members with `(1 − 1/r) w < y v − y u`.
3. `OrderAtMost.lattice_inequality_of_cosetCovers` (§1) gives `LatticeBound`'s inequality.

`problem336_of_inputs` and `problemLeast_of_inputs` give both formulations: the at-most
order of `Problem336` and the least order of `ProblemLeast`.
-/

open Erdos336 Real ZModFourier
open scoped Pointwise

namespace Erdos336Real

/-- **(U) at `c = 1/1300` (hypothesis).** -/
def UniformPrefix : Prop :=
  ∀ r ≥ 100, ∀ (A : BasisSet) (D a₀ : ℕ), OrderAtMost A r → ExactOrder A D → A a₀ →
    (∀ a, A a → a₀ ≤ a) →
    ∃ L : ℕ, 0 < L ∧ ∀ x, L ≤ x →
      (1 / 1300 : ℝ) * L ≤ windowCount (((r ^ 2 + 99) / 100) • shiftSet A a₀) x L

/-- **Bounded coset coverage for narrow lifts (hypothesis).** -/
def NarrowCoverage : Prop :=
  ∀ r ≥ 100, ∀ (A : BasisSet) (D : ℕ), OrderAtMost A r → ExactOrder A D →
    ∀ (θ γA w : ℝ) (y : ℕ → ℝ) (u v : ℕ),
      (∀ a, A a → ∃ j : ℤ, y a = a * θ + j) →
      (∀ a, A a → γA ≤ y a ∧ y a ≤ γA + w) → 0 < w → w ≤ (thinWidth : ℝ) / r ^ 2 →
      A u → A v → y u < y v → ((r : ℝ) - 1) * w ≤ r * (y v - y u) →
      ∀ (β : ℝ) (d : ℕ), 0 < d →
        (∀ n z, liftLattice A y u n z ↔ ∃ j : ℤ, z = n * β + j * d) →
        ∃ k ≤ latticeRepeats, ∃ N₀ : ℤ,
          CosetCovers A y u v (k * r) N₀ ((k * r : ℕ) * w) d

/-- At `c = 1/1300` the arc width `2 · 600/(c² r²)` is `C₀ / r²`. -/
theorem two_mul_thin_bound (r : ℕ) :
    2 * (600 / ((1 / 1300 : ℝ) ^ 2 * r ^ 2)) = (thinWidth : ℝ) / r ^ 2 := by
  unfold thinWidth
  push_cast
  rcases eq_or_ne (r : ℝ) 0 with h | h
  · simp [h]
  · field_simp
    ring

/-- A set with an exact order `D > 0` has a least member. -/
theorem exists_min_of_exactOrder {A : BasisSet} {D : ℕ} (exact : ExactOrder A D)
    (Dpos : 0 < D) : ∃ a₀, A a₀ ∧ ∀ a, A a → a₀ ≤ a := by
  obtain ⟨N, cover⟩ := exact.1
  obtain ⟨xs, length, -, members⟩ := cover N le_rfl
  obtain ⟨x, hx⟩ : ∃ x, x ∈ xs := by
    cases xs with
    | nil => simp at length; omega
    | cons x _ => exact ⟨x, List.mem_cons_self⟩
  obtain ⟨a₀, ha₀, least⟩ := Nat.exists_least (P := A) x (members x hx)
  exact ⟨a₀, ha₀, fun a ha ↦ by
    by_contra lt
    exact least a (by omega) ha⟩

/-- **`LatticeBound` from (U) and narrow coverage.** -/
theorem latticeBound_of_inputs (uniform : UniformPrefix) (coverage : NarrowCoverage) :
    LatticeBound := by
  intro r large D attainable big
  obtain ⟨A, order, exact⟩ := attainable
  obtain ⟨a₀, ha₀, hmin⟩ := exists_min_of_exactOrder exact (by
    rcases Nat.eq_zero_or_pos D with h | h
    · subst h; have : 0 < r ^ 2 := by positivity
      omega
    · exact h)
  obtain ⟨L, hL, hU⟩ := uniform r large A D a₀ order exact ha₀ hmin
  -- §4: a thin character.
  obtain ⟨θ, far, near⟩ := OrderAtMost.exists_thin_character order exact large big ha₀ hmin
    (by norm_num : (0 : ℝ) < 1 / 1300) hL hU
  have hr : (100 : ℝ) ≤ r := by exact_mod_cast large
  -- Lifts in a narrow arc with near-extremal members, `η = 1/r`.
  obtain ⟨θr, y, γ, w, u, v, -, lift, arc, wpos, wLe, hu, hv, uv, gapη⟩ :=
    exists_arc_of_thin_character exact.1 hmin (by positivity) far near
      (by positivity : (0 : ℝ) < 1 / r) (by rw [div_le_one (by linarith)]; linarith)
  rw [two_mul_thin_bound] at wLe
  have gap : ((r : ℝ) - 1) * w ≤ r * (y v - y u) := by
    have := mul_le_mul_of_nonneg_left gapη.le (by linarith : (0 : ℝ) ≤ r)
    have expand : (r : ℝ) * ((1 - 1 / r) * w) = ((r : ℝ) - 1) * w := by
      field_simp
    linarith
  -- §1 with the coverage hypothesis.
  exact order.lattice_inequality_of_cosetCovers (by omega) exact lift arc hu hv uv gap
    (coverage r large A D order exact θr γ w y u v lift arc wpos wLe hu hv uv gap)

/-- **Erdős #336, at-most formulation**, from (U) and narrow coverage. -/
theorem problem336_of_inputs (uniform : UniformPrefix) (coverage : NarrowCoverage) :
    Problem336 :=
  problem336_of_lattice (latticeBound_of_inputs uniform coverage)

/-- **Erdős #336, least-order formulation**, from (U) and narrow coverage. -/
theorem problemLeast_of_inputs (uniform : UniformPrefix) (coverage : NarrowCoverage) :
    ProblemLeast :=
  problemLeast_of_lattice (latticeBound_of_inputs uniform coverage)

end Erdos336Real
