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
