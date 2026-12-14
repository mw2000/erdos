import Erdos336.Limit
import Erdos336.LeastLimit

/-!
# From the lattice bound to `UpperOneThird`

This module formalizes the last numerical step of `docs/upper-bound.md`
("Conclusion and constants"). The lattice bound of its §1, combined with
the triangle covering of §2, is a hypothesis here, stated with cleared
denominators: for `r ≥ 100` and an attainable exact order `D > r²/3`, some
`k ≤ 70 C₀ + 2` satisfies

  `3 D (r - 1) ≤ (r + 2)² r + 3 (5 k r + 1) (r - 1)`.

This is `D ≤ (r+2)² / (3 (1 - 1/r)) + 5 k r + 1` multiplied by `3 (r - 1)`.
The other case, `3 D ≤ r²`, is the small-order alternative and needs no
hypothesis.

The note's final line drops the `+ 3` term, citing `r ≥ 10`. At `r = 10` that
is false, but from `r = 13` on the triangle step has slack
`r (r - 10) ≥ 3 (r - 1)`, which absorbs it. So the note's constant
`C = 15 (70 C₀ + 2) + 6` stands, with `R = 100`.
-/

namespace Erdos336

/-- `C₀ = 1200 · 1300²`, the thin-character width constant of §4. -/
def thinWidth : Nat := 1200 * 1300 ^ 2

/-- The repetition bound `70 C₀ + 2` from (G2) in §1. -/
def latticeRepeats : Nat := 70 * thinWidth + 2

/-- The constant this module derives for `UpperOneThird`. -/
def oneThirdConstant : Nat := 15 * latticeRepeats + 6

/-- **Prerequisite (§§1–2 and §4 of the note, unproved here).** Beyond `r = 100`,
every attainable exact order above `r²/3` obeys the lattice bound with some
`k ≤ 70 C₀ + 2`. -/
def LatticeBound : Prop :=
  ∀ r ≥ 100, ∀ D, Attainable r D → r ^ 2 < 3 * D →
    ∃ k ≤ latticeRepeats, 3 * D * (r - 1) ≤ (r + 2) ^ 2 * r + 3 * (5 * k * r + 1) * (r - 1)

/-- `(r + 2)² r + 3 (r - 1) ≤ (r² + 6 r)(r - 1)` once `r ≥ 13`: the slack is
`r (r - 10) - 3 (r - 1) = r² - 13 r + 3`, which is `-9` at `r = 12`. -/
theorem triangle_le {r : Nat} (large : 13 ≤ r) :
    (r + 2) ^ 2 * r + 3 * (r - 1) ≤ (r ^ 2 + 6 * r) * (r - 1) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le large
  rw [show 13 + t - 1 = 12 + t by omega]
  -- With `r = 13 + t` the slack is `t² + 13 t + 3`.
  have expand : ((13 + t) ^ 2 + 6 * (13 + t)) * (12 + t)
      = (13 + t + 2) ^ 2 * (13 + t) + 3 * (12 + t) + (t ^ 2 + 13 * t + 3) := by
    grind
  omega

/-- One case of the lattice bound, after dividing by `r - 1`:
`3 D ≤ r² + (15 k + 6) r`. -/
theorem lattice_step {r D k : Nat} (large : 13 ≤ r)
    (bound : 3 * D * (r - 1) ≤ (r + 2) ^ 2 * r + 3 * (5 * k * r + 1) * (r - 1)) :
    3 * D ≤ r ^ 2 + (15 * k + 6) * r := by
  have triangle := triangle_le large
  -- Both sides now carry the factor `r - 1 > 0`; the `+ 3` sits in the triangle slack.
  have factored : 3 * D * (r - 1) ≤ (r ^ 2 + 6 * r + 15 * k * r) * (r - 1) := by
    have expand : (r ^ 2 + 6 * r + 15 * k * r) * (r - 1)
        = (r ^ 2 + 6 * r) * (r - 1) + 15 * k * r * (r - 1) := by grind
    have spread : 3 * (5 * k * r + 1) * (r - 1) = 15 * k * r * (r - 1) + 3 * (r - 1) := by grind
    omega
  have cancelled := Nat.le_of_mul_le_mul_right factored (show 0 < r - 1 by omega)
  have spread : (15 * k + 6) * r = 15 * k * r + 6 * r := by grind
  omega

/-- **Reduction.** The lattice bound gives `UpperOneThird` with `R = 100` and
`C = 15 (70 C₀ + 2) + 6`. -/
theorem upperOneThird_of_lattice (lattice : LatticeBound) : UpperOneThird := by
  refine ⟨oneThirdConstant, 100, fun r large D attainable => ?_⟩
  by_cases small : 3 * D ≤ r ^ 2
  · -- Small-order alternative: `D ≤ r²/3` already fits.
    omega
  · obtain ⟨k, kBound, bound⟩ := lattice r large D attainable (by omega)
    have step := lattice_step (by omega) bound
    have constant : (15 * k + 6) * r ≤ oneThirdConstant * r :=
      Nat.mul_le_mul_right r (by unfold oneThirdConstant; omega)
    omega

theorem problem336_of_lattice (lattice : LatticeBound) : Problem336 :=
  problem336_of_upper (upperOneThird_of_lattice lattice)

theorem problemLeast_of_lattice (lattice : LatticeBound) : ProblemLeast :=
  problemLeast_of_upper (upperOneThird_of_lattice lattice)

end Erdos336
