/-!
# The sharp inequality behind the triangle covering bound

The lattice lemma in the proposed upper bound says: if lattice translates of
the triangle `x, y ≥ 0, x + y ≤ H` cover the plane, then `3 · det ≤ H²`.
Its proof picks one point per coset and finds that the chosen points fill a
rectangle `[0, W) × [0, V)` with the corner `[u, W) × [v, V)` removed. Both
arms stay inside the triangle, so `W + v ≤ H` and `u + V ≤ H`, and the area
`W v + u V - u v` is at most `H (u + v) - u² - u v - v²`. Then
`H² - 3 (H (u + v) - u² - u v - v²) = (H - 3 (u + v) / 2)² + 3 (u - v)² / 4`
gives the bound. Equality holds at `u = v = H / 3`.

These lemmas hold in every linearly ordered commutative ring that `grind`
knows, so they apply to `Int` and `Rat` here and, through Mathlib's `grind`
instances, to the reals. A rectangle without a corner is the case
`u = W, v = V`.
-/

namespace Erdos336

open Lean.Grind Std

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R]

/-- The quadratic bound: `3 (H (u + v) - u² - u v - v²) ≤ H²` for all `H, u, v`.
Multiply by four and complete the square. -/
theorem corner_quadratic_le (H u v : R) :
    3 * (H * (u + v) - u * u - u * v - v * v) ≤ H * H := by
  have centered : 0 ≤ (2 * H - 3 * (u + v)) ^ 2 := OrderedRing.sq_nonneg
  have skew : 0 ≤ (u - v) ^ 2 := OrderedRing.sq_nonneg
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Equality at `u = v = t`, `H = 3 t`, so the constant `3` is sharp. -/
theorem corner_quadratic_sharp (t : R) :
    3 * (3 * t * (t + t) - t * t - t * t - t * t) = 3 * t * (3 * t) := by
  grind

/-- A rectangle `[0, W) × [0, V)` minus the corner `[u, W) × [v, V)` has area
`W v + u V - u v`. If both arms fit under `x + y ≤ H`, three times that area is
at most `H²`. -/
theorem lShape_area_le {H W V u v : R} (uNonneg : 0 ≤ u) (vNonneg : 0 ≤ v)
    (lowerArm : W + v ≤ H) (leftArm : u + V ≤ H) :
    3 * (W * v + u * V - u * v) ≤ H * H := by
  have lower : W * v ≤ (H - v) * v :=
    OrderedRing.mul_le_mul_of_nonneg_right (by grind) vNonneg
  have left : u * V ≤ u * (H - u) :=
    OrderedRing.mul_le_mul_of_nonneg_left (by grind) uNonneg
  have := corner_quadratic_le H u v
  grind

end Erdos336
