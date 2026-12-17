# Erdős #336: exact orders of additive bases

**The limit is `1/3` for both formulations.** For every `r ≥ 2` the maximum
exact order exists, whether the variable order is at most `r` or exactly `r`.
In both cases that maximum divided by `r²` tends to `1/3`.
[`Erdos336Real.problem336_and_least`](RegionNarrowCoverage.lean)
proves both statements without additional hypotheses. Colin Snyder previously
formalized the at-most version; see [prior work](#prior-work).

For proof and review conventions, see [TigerStyle for Lean](../../../docs/TigerStyle.md).

## Verify the result

From the repository root, run `.agents/setup` once, then
`scripts/verify.sh`, or just `lake build`. The root `lean-toolchain` pins
Lean, and the root manifest pins the matching Mathlib release.

Check the full theorem and its axioms by hand:

```sh
lake env lean --stdin <<'LEAN'
import Research.Erdos.P0336.Solution
#check Erdos336Real.problem336_and_least
#print axioms Erdos336Real.problem336_and_least
LEAN
```

## The two formulations

[`Statement.lean`](Statement.lean) follows [Bloom's statement](https://www.erdosproblems.com/336)
and [Formal Conjectures issue 496](https://github.com/google-deepmind/formal-conjectures/issues/496).
Order at most `r` allows the number of summands to vary up to `r`; it does
not require `r` to be minimal. Exact order is the **least** fixed length
that represents every sufficiently large natural. Repetitions are allowed.

`Problem336` states the at-most version. Instead of real filters,
we test every tolerance `1/d` for positive integers `d` (arbitrarily small)
and multiply both strict inequalities by `3 d r² > 0`. This keeps the
statement in natural arithmetic; the equivalence is not formalized here.

**Proved here:** if a basis of order at most `r` has exact order `k > r`,
it omits zero. Otherwise we could pad every short representation to length
`r` without changing its sum or the threshold, contradicting minimality.
[`LeastOrder.lean`](LeastOrder.lean) states the
[original 1980 paper](https://renyi.hu/~p_erdos/1980-22.pdf)'s version, where
`ord(A)` is the **least** variable bound and `g(r)` maximizes exact order over
bases with `ord(A) = r`. **Proved there:** an exact order is attainable with
variable order at most `r` exactly when it is attainable with least variable
order some `s ≤ r`, so the at-most maximum is the running maximum of `g`.
Finding the least bound uses excluded middle.

## Periodic witnesses reach one third

[`EveryOrder.lean`](EveryOrder.lean) handles all three residue
classes of `r` modulo `3`. For every `r ≥ 2`, `attainableLeast_every`
constructs a basis of least variable order exactly `r` with exact order `k`
satisfying `r² + 3r ≤ 3k + 4`. `Extremal.every_le` transfers this bound to `h`.

**Proved:** for every `s ≥ 1`, with `r = 3s + 1` and `m = 3s² + 6s + 2`, the
positive integers congruent to `1` or `r + 1` modulo `m` have least variable
order exactly `r` and exact order `3s² + 6s + 1`
(`attainableLeast_oneThird`). So every `r ≥ 4` attains an exact order `k`
with `r² ≤ 3k + 6`, and any attained maximum `h` satisfies the lower half
of `TendsToOneThird` (`Extremal.eventually_above`).

[`TwoResidue.lean`](TwoResidue.lean) reduces bases with two residue
classes `1` and `1 + d` modulo `m` to arithmetic modulo `m`. A sum of `t`
members, `y` of them in the second class, is congruent to `t + y d`, and
every large integer in that class is reached. So variable order `r` follows
from reaching every residue with `y ≤ t ≤ r`, and one missed residue rules it
out. If `d` is invertible, the exact order is `m - 1`: reaching residue
`(m - 1) + y d ≡ n` with `y ≡ (n + 1) d⁻¹`, while `j < m - 1` summands miss
`j + (j + 1) d`.

[`OneThird.lean`](OneThird.lean) proves the family. Since
`3m = r(r + 4) + 1`, `r` has inverse `m - r - 4`. Writing `c = j + q r`,
either `(t, y) = (j, q)` or `(r, q - 1)` reaches `c`, or `(j + 2s + 1, q + s + 1)`
reaches `c + m`. The residue `s + (s + 1) r` needs all `r` summands.
[`SmallCases.lean`](SmallCases.lean) checks witnesses for `h(2) ≥ 4`
and `h(3) ≥ 7` by computation; `s = 1` gives `h(4) ≥ 10`.

Sources, as cited on [Bloom's page](https://www.erdosproblems.com/336): the
constant `1/3` is Grekos's lower bound (1988); Erdős and
Graham proved `h(2) = 4` and the weaker bound `1/4`, Nash proved `h(3) = 7`
and the upper bound `1/2`, and Plagne proved `10 ≤ h(4) ≤ 11`. We found this
family by a computer search over two-residue bases and proved it without
consulting Grekos's construction.

To inspect the proofs' transitive axiom dependencies after building:

```sh
printf 'import Research.Erdos.P0336.OneThird\nimport Research.Erdos.P0336.SmallCases\n#print axioms Erdos336.ExactOrder.omits_zero\n#print axioms Erdos336.attainable_iff_least\n#print axioms Erdos336.attainableLeast_oneThird\n#print axioms Erdos336.Extremal.eventually_above\n#print axioms Erdos336.attainableLeast_three_seven\n' | lake env lean --stdin
```

## A coarse upper bound ensures attainment

**Proved here:** every basis of order at most `r` with exact order `k`
satisfies `4 k + 3 ≤ 9 r² + 6 r`
([`ExactOrder.uniformBound`](UniformBound.lean)). So `h(r)/r²`
stays below `9/4` asymptotically. This is weaker than Erdős–Graham's `5/4`
and Nash's `1/2`, but suffices to prove attainment. It uses two steps.

1. [`GapAbsorption`](GapAbsorption.lean) follows the proof of
   Theorem 2 of Erdős and Graham, *On bases with an exact order*
   (Acta Arith. 37, 1980), steps (8) to (15). Some `m` has `c ≤ r` summands
   and also `r + 1` summands. With `d = r + 1 - c`, every large multiple of
   `d` is a sum of exactly `absorbedLength r d` elements, and
   `4 · absorbedLength r d ≤ 5 r² + 2 r + 1` (`OrderAtMost.multiplesUniform`).
2. [`UniformBound`](UniformBound.lean) covers the residues modulo
   `d` with one more length below `d² + d`. It replaces their `gcd` chain
   with a pigeonhole step: among prefix sums at lengths `0, d, …, d²`, two
   agree modulo `d`, and deleting the block between them keeps the sum and
   the length modulo `d`.

## Prior work

The published routes to
`1/2` (Nash 1993, Plagne 2004) use Kneser's theorem.
[Snyder's development](https://starfleetmath.com/downloads/verify/erdos-336/erdos-336-solution.zip)
proves the at-most-order limit `1/3`. A separate audit rebuilt the pinned
theorem with only standard Lean axioms. Independent kernel replay did not
finish. This repository develops its own argument without copying that code.

[Jig problem #426](https://jig.so/p/426) records Snyder's development as
prior art for the at-most limit. Its statements
[1](https://jig.so/p/426?s=1) (at most `r`) and
[6](https://jig.so/p/426?s=6) (least variable order `r`, out of scope for
statement 1) carry ports of the `erdos-336-verified` tag (`71329f5`) to Jig's pins,
Lean v4.33.0 and Mathlib `db584cd`. The port flattens the modules into one
file, qualifies two ambiguous class names, and adds two `push_cast` steps
for the newer Mathlib. Jig's kernel check
reports only `propext`, `Classical.choice` and `Quot.sound`.

```sh
printf 'import Research.Erdos.P0336.UniformBound\n#print axioms Erdos336.ExactOrder.uniformBound\n' | lake env lean --stdin
```

## Attained maxima

**Proved here:** for every `r ≥ 1` a largest exact order is attainable with
order at most `r` ([`attainable_greatest`](Attainment.lean)). The
set of all naturals attains exact order `1`, and `uniformBound` caps the rest.
Choosing these maxima gives `extremal_exists : ∃ h, Extremal h`.

[`Limit.lean`](Limit.lean) proves `problem336_of_upper : UpperOneThird → Problem336`.
The Mathlib-based modules supply this sharper bound: for every `r ≥ 100`, every
attainable `k` satisfies `3k ≤ r² + C r` with `C = 2,129,400,000,036`.

[`LeastLimit.lean`](LeastLimit.lean) proves that the paper's maximum
`g(r)` exists for every `r ≥ 2` and satisfies `r² + 3r ≤ 3g(r) + 4` and
`g(r) ≤ h(r)`. Thus `problemLeast_of_upper` uses the same `UpperOneThird`
hypothesis for the original formulation.

The [upper-bound argument](upper-bound.md) and its
[density-growth lemma](density-growth.md) explain the proof and link
to the corresponding Lean modules.

```sh
printf 'import Research.Erdos.P0336.LeastAttainment\n#print axioms Erdos336.extremal_exists\n#print axioms Erdos336.AttainableLeast.greatest\n' | lake env lean --stdin
```

## Triangle covering bound

The sharp upper bound uses this fact: if lattice translates of the triangle
`x, y ≥ 0, x + y ≤ H` cover the plane, then `3 det ≤ H²`.

**Proved here, for subgroups of `ℤ²`:** if every integer point is congruent to
one with `x, y ≥ 0` and `x + y ≤ H`, then any `n` pairwise incongruent points
satisfy `3 n ≤ (H + 2)²`
([`three_mul_le_of_triangleCovers`](../../../Mathematics/Geometry/TriangleCover.lean)). The proof
selects the first point of each class by `(x + y, x)`. The selected points are
exactly a rectangle `[0, W) × [0, V)` with at most one corner `[u, W) × [v, V)`
removed (`exists_corner`, `selected_of_lShape`, `lShape_of_selected`). Its two
inner corners are selected, so `W + v` and `u + V` are at most `H + 2`, and
[`lShape_area_le`](../../../Mathematics/Geometry/TriangleArithmetic.lean) bounds the area by
completing the square. That inequality holds in any ordered commutative ring
and is sharp at `u = v = H / 3`. The `+ 2` is needed for integer points:
`a + 2 b ≡ 0 (mod 3)` with `H = 1` gives `9 = (1 + 2)²` (`cyclic_triangle_sharp`).

**Proved with Mathlib, for the note's real lattice:** if translates of `T_H`
by the points `(m, -m g + j D)` cover the plane, then `3 D ≤ H²`
([`RealTriangleCovers.three_mul_le`](TriangleReal.lean)).
Moving `g` and `D` by `δ` keeps a cover after enlarging the triangle by
`O(δ)` (`perturb`). Rounding `N g` and `N D` and scaling by `N` then gives a
subgroup of `ℤ²` with `N q` incongruent points, so the integer theorem yields
`3 N² D ≤ (N H + c)²` for every `N` with `c` fixed, hence `3 D ≤ H²`.
`three_mul_div_le_of_regionCover` states it exactly as §1 of
[`upper-bound.md`](upper-bound.md) uses it: if the lattice generated
by `(1, -γ/w)` and `(0, d/w)` covers the plane with translates of
`0 ≤ x ≤ r + 1, 0 ≤ y ≤ x + 1`, then `3 d / w ≤ (r + 2)²`. No fundamental
domain or measure theory is needed.

[RegionBasis.lean](RegionBasis.lean) derives the
cover from a basis of order at most `r` given lifts in a common interval
of width `w`, with two distinct values and the required congruence modulo `d`.
[FourierArc.lean](FourierArc.lean) constructs the lifts
from a thin character. [RegionLift.lean](RegionLift.lean)
finds the positive integer generator `d` of the vertical kernel.
[RegionRepresentationBound.lean](RegionRepresentationBound.lean)
derives `LatticeBound` given suitable lifts and eventual coverage of their
cosets by a bounded number of sums. [RegionNarrowCoverage.lean](RegionNarrowCoverage.lean)
proves that coverage by applying density growth to the quotient lattice.

```sh
printf 'import Mathematics.Geometry.TriangleCover\n#print axioms Geometry.PlaneLattice.three_mul_le_of_triangleCovers\n#print axioms Geometry.cyclic_triangle_sharp\n' | lake env lean --stdin
printf 'import Research.Erdos.P0336.TriangleReal\n#print axioms Erdos336.three_mul_div_le_of_regionCover\n' | lake env lean --stdin
```
