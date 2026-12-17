import Research.Erdos.P0336.EveryOrder
import Research.Erdos.P0336.LeastAttainment
import Research.Erdos.P0336.Limit

/-!
# The limit for Erdős and Graham's least-order `g`

The 1980 paper maximizes the exact order over bases whose least variable
order is exactly `r`. `ProblemLeast` is `Problem336` for that `g`, and it
follows from the same missing hypothesis `UpperOneThird`.

Every `r ≥ 2` has a witness (`attainableLeast_every`), so `g` is attained
(`AttainableLeast.greatest`) and satisfies `r² + 3r ≤ 3 g(r) + 4`. From above,
`g(r) ≤ h(r)` for any at-most maximum `h`, so the upper half reuses
`Extremal.eventually_below`.
-/

namespace Erdos336

/-- Attained maxima for least variable order exactly `r`. No value at 0 or 1. -/
def ExtremalLeast (g : Nat → Nat) : Prop :=
  ∀ r ≥ 2, AttainableLeast r (g r) ∧ ∀ k, AttainableLeast r k → k ≤ g r

/-- `Problem336` for the paper's least-order `g`. -/
def ProblemLeast : Prop :=
  (∃ g, ExtremalLeast g) ∧ ∀ g, ExtremalLeast g → TendsToOneThird g

theorem extremalLeast_exists : ∃ g, ExtremalLeast g := by
  have choice : ∀ r, ∃ m, 2 ≤ r →
      AttainableLeast r m ∧ ∀ k, AttainableLeast r k → k ≤ m := by
    intro r
    by_cases large : 2 ≤ r
    · obtain ⟨k, witness, _⟩ := attainableLeast_every large
      obtain ⟨m, greatest⟩ := witness.greatest
      exact ⟨m, fun _ => greatest⟩
    · exact ⟨0, fun small => absurd small large⟩
  exact ⟨fun r => Classical.choose (choice r),
    fun r large => Classical.choose_spec (choice r) large⟩

variable {g : Nat → Nat}

/-- The least-order maximum is at most the at-most-order maximum. -/
theorem ExtremalLeast.le_extremal (extremalLeast : ExtremalLeast g) {h : Nat → Nat}
    (extremal : Extremal h) {r : Nat} (large : 2 ≤ r) : g r ≤ h r :=
  (extremalLeast r large).1.le_extremal extremal (Nat.le_refl r) large

theorem ExtremalLeast.every_le (extremalLeast : ExtremalLeast g) {r : Nat} (large : 2 ≤ r) :
    r * r + 3 * r ≤ 3 * g r + 4 := by
  obtain ⟨k, witness, bound⟩ := attainableLeast_every large
  have := (extremalLeast r large).2 k witness
  omega

/-- The lower half of `TendsToOneThird`: eventually `g(r)/r² > 1/3 - 1/d`. -/
theorem ExtremalLeast.eventually_above (extremalLeast : ExtremalLeast g) :
    ∀ d : Nat, 0 < d → ∃ N : Nat, ∀ r ≥ N, 2 ≤ r →
      d * r ^ 2 < d * (3 * g r) + 3 * r ^ 2 := by
  intro d _
  refine ⟨2 * d, fun r large two => ?_⟩
  have lower := extremalLeast.every_le two
  have scaled : d * (r * r) ≤ d * (3 * g r + 4) := Nat.mul_le_mul_left d (by omega)
  -- `4 d < 3 r²` because `r ≥ 2 d` and `r ≥ 2`.
  have square : 2 * r ≤ r * r := Nat.mul_le_mul_right r two
  rw [Nat.pow_two, Nat.mul_add] at *
  omega

/-- The upper half of `TendsToOneThird`, through `g ≤ h`. -/
theorem ExtremalLeast.eventually_below (extremalLeast : ExtremalLeast g)
    (upper : UpperOneThird) :
    ∀ d : Nat, 0 < d → ∃ N : Nat, ∀ r ≥ N, 2 ≤ r →
      d * (3 * g r) < d * r ^ 2 + 3 * r ^ 2 := by
  obtain ⟨h, extremal⟩ := extremal_exists
  intro d positive
  obtain ⟨N, below⟩ := extremal.eventually_below upper d positive
  refine ⟨N, fun r large two => ?_⟩
  have smaller : d * (3 * g r) ≤ d * (3 * h r) :=
    Nat.mul_le_mul_left d (Nat.mul_le_mul_left 3 (extremalLeast.le_extremal extremal two))
  exact Nat.lt_of_le_of_lt smaller (below r large two)

/-- **Reduction.** The missing upper bound settles the least-order problem too. -/
theorem problemLeast_of_upper (upper : UpperOneThird) : ProblemLeast := by
  refine ⟨extremalLeast_exists, fun g extremalLeast d positive => ?_⟩
  obtain ⟨below, belowBound⟩ := extremalLeast.eventually_below upper d positive
  obtain ⟨above, aboveBound⟩ := extremalLeast.eventually_above d positive
  refine ⟨below + above, fun r large two => ⟨?_, ?_⟩⟩
  · exact belowBound r (by omega) two
  · exact aboveBound r (by omega) two

end Erdos336
