import Research.Erdos.P0336.Attainment
import Research.Erdos.P0336.OneThird

/-!
# The final asymptotic reduction

`Problem336` follows from one missing upper bound, kept here as an explicit
hypothesis: every attainable exact order eventually satisfies
`3 k ≤ r² + C r` for one absolute constant `C`.

The existence clause is `extremal_exists`, and the lower half of the limit is
`Extremal.eventually_above` from the one-third witnesses. The upper half needs
`d C r < 3 r²` for tolerance `1/d`, which holds once `r > d C`.
-/

namespace Erdos336

/-- The missing upper bound: `h(r) ≤ r²/3 + O(r)` with one absolute constant.
This module does not prove it. -/
def UpperOneThird : Prop :=
  ∃ C R : Nat, ∀ r ≥ R, ∀ k, Attainable r k → 3 * k ≤ r ^ 2 + C * r

/-- The upper half of `TendsToOneThird`: eventually `h(r)/r² < 1/3 + 1/d`. -/
theorem Extremal.eventually_below {h : Nat → Nat} (extremal : Extremal h)
    (upper : UpperOneThird) :
    ∀ d : Nat, 0 < d → ∃ N : Nat, ∀ r ≥ N, 2 ≤ r →
      d * (3 * h r) < d * r ^ 2 + 3 * r ^ 2 := by
  obtain ⟨C, R, bound⟩ := upper
  intro d _
  refine ⟨d * C + R + 1, fun r large two => ?_⟩
  have atMost := bound r (by omega) (h r) (extremal r two).1
  have scaled : d * (3 * h r) ≤ d * (r ^ 2 + C * r) := Nat.mul_le_mul_left d atMost
  -- `d C < 3 r` because `r > d C`, so `d C r < 3 r · r`.
  have linear : (d * C) * r < (3 * r) * r :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have expand : d * (r ^ 2 + C * r) = d * r ^ 2 + (d * C) * r := by grind
  have square : (3 * r) * r = 3 * r ^ 2 := by grind
  omega

/-- **Reduction.** The missing upper bound settles `Problem336`. -/
theorem problem336_of_upper (upper : UpperOneThird) : Problem336 := by
  refine ⟨extremal_exists, fun h extremal d positive => ?_⟩
  obtain ⟨below, belowBound⟩ := extremal.eventually_below upper d positive
  obtain ⟨above, aboveBound⟩ := extremal.eventually_above d positive
  refine ⟨below + above, fun r large two => ⟨?_, ?_⟩⟩
  · exact belowBound r (by omega) two
  · exact aboveBound r (by omega) two

end Erdos336
