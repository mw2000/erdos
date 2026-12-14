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

To inspect the proofs' transitive axiom dependencies after building:

```sh
printf 'import Erdos336.LeastOrder\n#print axioms Erdos336.ExactOrder.omits_zero\n#print axioms Erdos336.attainable_iff_least\n' | lake env lean --stdin
```

## Upper-bound route

**Proved here:** every basis of order at most `r` with exact order `k`
satisfies `4 k + 3 ≤ 9 r² + 6 r`
([`ExactOrder.uniformBound`](Erdos336/UniformBound.lean)). So `h(r)/r²`
stays below `9/4` asymptotically. This is weaker than Erdős–Graham's `5/4`
and Nash's `1/2`, and far from the candidate `1/3`. What it gives is a bound
that depends only on `r`, built from two reusable steps.

1. [`GapAbsorption`](Erdos336/GapAbsorption.lean) follows the proof of
   Theorem 2 of Erdős and Graham, *On bases with an exact order*
   (Acta Arith. 37, 1980), steps (8) to (15). Some `m` has `c ≤ r` summands
   and also `r + 1` summands. With `d = r + 1 - c`, every large multiple of
   `d` is a sum of exactly `absorbedLength r d` elements, and
   `4 · absorbedLength r d ≤ 5 r² + 2 r + 1` (`OrderAtMost.multiplesUniform`).
2. [`UniformBound`](Erdos336/UniformBound.lean) covers the residues modulo
   `d` with one more length below `d² + d`. It replaces their `gcd` chain
   with a pigeonhole step: among prefix sums at lengths `0, d, …, d²`, two
   agree modulo `d`, and deleting the block between them keeps the sum and
   the length modulo `d`.

Reaching `1/3` needs the residue step to cost `o(r²)` and the absorption
step to lose about `r²/3` instead of `5 r²/4`. The published routes to
`1/2` (Nash 1993, Plagne 2004) use Kneser's theorem.
[Snyder's development](https://starfleetmath.com/downloads/verify/erdos-336/erdos-336-solution.zip)
claims `1/3`. We read its statement and file layout only; no code is copied
(most of its files carry no license).

```sh
printf 'import Erdos336.UniformBound\n#print axioms Erdos336.ExactOrder.uniformBound\n' | lake env lean --stdin
```

## Attained maxima

**Proved here:** for every `r ≥ 1` a largest exact order is attainable with
order at most `r` ([`attainable_greatest`](Erdos336/Attainment.lean)). The
set of all naturals attains exact order `1`, and `uniformBound` caps the rest.
Choosing that maximum for each `r` gives `extremal_exists : ∃ h, Extremal h`,
the first conjunct of `Problem336`; the one-third limit stays open.

For the paper's least order `s`, a largest exact order exists once one basis
of least order `s` has an exact order
([`AttainableLeast.greatest`](Erdos336/LeastAttainment.lean)). That witness
also gives `k ≤ h r` for every `r ≥ s` with `r ≥ 2`
(`AttainableLeast.le_extremal`). Picking a largest element of an undecidable
bounded set uses excluded middle.

```sh
printf 'import Erdos336.LeastAttainment\n#print axioms Erdos336.extremal_exists\n#print axioms Erdos336.AttainableLeast.greatest\n' | lake env lean --stdin
```
