import Research.Erdos.P0336.RegionQuotientDensity
import Mathematics.Combinatorics.Additive.TailDensity.Growth
import Research.Erdos.P0336.PrefixGrowth

/-!
# Narrow coverage, and Erdős #336

`NarrowCoverage` (`UpperConditional`) asks for bounded coset coverage of the lift lattice of
narrow lifts. Here it is proved (`narrowCoverage`) by running (G2) in the quotient
`Q = ℤ × ZMod g` of §1 with `δ = 1/(5 C₀)`:

* `zero_mem_rSums` and `rSums_generates`: `X` contains zero and generates `Q`.
* `density_rSums_ge`: `d(X) ≥ 1/(5 C₀)`, from the weak cover, `d ≥ 1` and `w ≤ C₀/r²`.
* `TailDensity.exists_nsmul_cover`: some `k = 2⌈7/δ⌉ ≤ 14/δ + 2 = 70 C₀ + 2 = latticeRepeats`
  has `k • X` containing every point of large height.
* `coverage_of_eventually_mem` turns this into `CosetCovers` with `k r` summands.

`problem336_of_narrowCoverage` then gives both formulations unconditionally
(`problem336_and_least`).
-/

open Erdos336 Erdos336.Quotient

namespace Erdos336Real

/-- **Narrow coverage holds.** -/
theorem narrowCoverage : NarrowCoverage := by
  intro r hr A D order _ θ γA w y u v _ arc _ wLe hu hv differ gap
  refine coverage_of_eventually_mem hu hv differ ?_
  intro β d j₀ dpos shape step
  have ht : ((v : ℤ) - u) ≠ 0 := by
    intro zero
    have : v = u := by omega
    subst this
    exact lt_irrefl _ differ
  haveI := neZero (j₀ := j₀) ht
  have C₀pos : (0 : ℝ) < thinWidth := by unfold thinWidth; norm_num
  have hδ : (0 : ℝ) < 1 / (5 * thinWidth) := by positivity
  have hδ1 : (1 : ℝ) / (5 * thinWidth) ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ 5 * thinWidth := by unfold thinWidth; norm_num
    exact one_div_le_one_div_of_le (by norm_num) this
  have density := density_rSums_ge (by omega) order C₀pos arc wLe hu hv differ gap dpos shape step
  obtain ⟨H, cover⟩ := TailDensity.exists_nsmul_cover (zero_mem_rSums hu r d)
    (rSums_generates hu (by omega) (by exact_mod_cast dpos) shape ht) hδ hδ1 density
  refine ⟨2 * ⌈7 / (1 / (5 * (thinWidth : ℝ)))⌉₊, ?_, H, cover⟩
  have bound := TailDensity.two_mul_ceil_le hδ
  have repeats : 14 / (1 / (5 * (thinWidth : ℝ))) + 2 = (latticeRepeats : ℝ) := by
    unfold latticeRepeats
    push_cast
    field_simp
    ring
  exact_mod_cast bound.trans repeats.le

/-- **Erdős #336**: `h(r)/r² → 1/3`, in both the at-most and the least-order formulation. -/
theorem problem336_and_least : Problem336 ∧ ProblemLeast :=
  problem336_of_narrowCoverage narrowCoverage

end Erdos336Real
