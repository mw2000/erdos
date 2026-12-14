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
To inspect the proof's transitive axiom dependencies after building:

```sh
printf 'import Erdos336\n#print axioms Erdos336.ExactOrder.omits_zero\n' | lake env lean --stdin
```
