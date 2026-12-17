import Mathlib.Data.Real.Basic
import Mathematics.Geometry.TriangleArithmetic

/-! Checks that Mathlib and the dependency-free core library load together. -/

example (H u v : ℝ) : 3 * (H * (u + v) - u * u - u * v - v * v) ≤ H * H :=
  Geometry.corner_quadratic_le H u v
