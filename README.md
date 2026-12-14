# Erdős #336: exact orders of additive bases

With [Elan](https://lean-lang.org/install/) on `PATH`, run `lake build`.
Lean is pinned in `lean-toolchain`; there are no package dependencies.

[`Erdos336.lean`](Erdos336.lean) follows [Bloom's statement](https://www.erdosproblems.com/336)
and [Formal Conjectures issue 496](https://github.com/google-deepmind/formal-conjectures/issues/496).
Order at most `r` allows the number of summands to vary up to `r`; it does
not require `r` to be minimal. Exact order is the **least** fixed length
that represents every sufficiently large natural. Repetitions are allowed.

`Problem336` is a proposition, **not a proof**. It asks for attained maxima
for every `r ≥ 2` and convergence of `h(r)/r²` to the candidate `1/3` in
[Snyder's Lean statement](https://starfleetmath.com/downloads/verify/erdos-336/erdos-336-solution.zip).
We checked the statement, not the external proof. Instead of real filters,
we test every tolerance `1/d` for positive integers `d` (arbitrarily small)
and multiply both strict inequalities by `3 d r² > 0`. This keeps the
statement in natural arithmetic; the equivalence is not formalized here.

**Proved here:** if a basis of order at most `r` has exact order `k > r`,
it omits zero. Otherwise we could pad every short representation to length
`r` without changing its sum or the threshold, contradicting minimality.
[`Erdos336/LeastOrder.lean`](Erdos336/LeastOrder.lean) states the
[original 1980 paper](https://renyi.hu/~p_erdos/1980-22.pdf)'s version, where
`ord(A)` is the **least** variable bound and `g(r)` maximizes exact order over
bases with `ord(A) = r`. **Proved there:** an exact order is attainable with
variable order at most `r` exactly when it is attainable with least variable
order some `s ≤ r`, so the at-most maximum is the running maximum of `g`.
Finding the least bound uses excluded middle.

## Periodic witnesses reach one third

**Proved:** for every `s ≥ 1`, with `r = 3s + 1` and `m = 3s² + 6s + 2`, the
positive integers congruent to `1` or `r + 1` modulo `m` have least variable
order exactly `r` and exact order `3s² + 6s + 1`
(`attainableLeast_oneThird`). So every `r ≥ 4` attains an exact order `k`
with `r² ≤ 3k + 6`, and any attained maximum `h` satisfies the lower half
of `TendsToOneThird` (`Extremal.eventually_above`). The upper half, and with
it `Problem336`, stays open.

[`TwoResidue.lean`](Erdos336/TwoResidue.lean) reduces bases with two residue
classes `1` and `1 + d` modulo `m` to arithmetic modulo `m`. A sum of `t`
members, `y` of them in the second class, is congruent to `t + y d`, and
every large integer in that class is reached. So variable order `r` follows
from reaching every residue with `y ≤ t ≤ r`, and one missed residue rules it
out. If `d` is invertible, the exact order is `m - 1`: reaching residue
`(m - 1) + y d ≡ n` with `y ≡ (n + 1) d⁻¹`, while `j < m - 1` summands miss
`j + (j + 1) d`.

[`OneThird.lean`](Erdos336/OneThird.lean) proves the family. Since
`3m = r(r + 4) + 1`, `r` has inverse `m - r - 4`. Writing `c = j + q r`,
either `(t, y) = (j, q)` or `(r, q - 1)` reaches `c`, or `(j + 2s + 1, q + s + 1)`
reaches `c + m`. The residue `s + (s + 1) r` needs all `r` summands.
[`SmallCases.lean`](Erdos336/SmallCases.lean) checks witnesses for `h(2) ≥ 4`
and `h(3) ≥ 7` by computation; `s = 1` gives `h(4) ≥ 10`.

Sources, as cited on [Bloom's page](https://www.erdosproblems.com/336): the
constant `1/3` is Grekos's lower bound (1988); Erdős and
Graham proved `h(2) = 4` and the weaker bound `1/4`, Nash proved `h(3) = 7`
and the upper bound `1/2`, and Plagne proved `10 ≤ h(4) ≤ 11`. We found this
family by a computer search over two-residue bases and proved it without
consulting Grekos's construction. For `4 ≤ r ≤ 29`, an exhaustive search
found no two-residue basis with exact order above `(r² + 4r)/3`; the family is
within one of that. This is consistent with Fáry's theorem that
lattice translates of a triangle cover the plane with density at least `3/2`.

To inspect the proofs' transitive axiom dependencies after building:

```sh
printf 'import Erdos336.OneThird\nimport Erdos336.SmallCases\n#print axioms Erdos336.ExactOrder.omits_zero\n#print axioms Erdos336.attainable_iff_least\n#print axioms Erdos336.attainableLeast_oneThird\n#print axioms Erdos336.Extremal.eventually_above\n#print axioms Erdos336.attainableLeast_three_seven\n' | lake env lean --stdin
```
