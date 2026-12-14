# Informal proof of the one-third upper bound

**This note explains the [Lean proof](../RealLattice/Erdos336Real/RegionNarrowCoverage.lean).** It shows that
`UpperOneThird` holds: there are constants `C` and `R` such that for every
`r ≥ R`, every basis of order at most `r` with exact order `k` satisfies
`3k ≤ r² + C r`. [`Limit.lean`](../Erdos336/Limit.lean) proves that this
hypothesis implies `Problem336`. [LatticeConstants.lean](../Erdos336/LatticeConstants.lean)
verifies the final arithmetic from `LatticeBound`, which follows from
`latticeBound_of_inputs uniformPrefix narrowCoverage`.

The argument depends on one external result: the density-growth lemma in
[`density-growth.md`](density-growth.md), stated exactly in
[§0](#0-the-density-growth-lemma-used-as-a-black-box). Agents reviewed every
step, but no human has refereed it. The numeric constants are explicit and
deliberately crude.

## Outline

Fix a basis `A ⊆ ℕ` of order at most `r` with exact order `D`, and suppose
`D > r²/3`.

- **§4 (thin character):** if `D > r²/3`, a nonzero `θ ∈ ℝ/ℤ` maps `A` into an
  arc of width at most `C₀/r²`, with `C₀ = 1200·1300²`.
- **§1 (lattice lift):** if such a `θ` exists, then `D ≤ d/s + O(r)`, where
  `d/s` is controlled by the covering geometry.
- **§2 (triangle covering):** `3 d/w ≤ (r+2)²`, which gives the constant `1/3`.

Each step needs `r ≥ 100`.

## 0. The density-growth lemma, used as a black box

Let `G = ℤ × T` with `T` finite abelian of order `m`, and let height be the
`ℤ`-coordinate. For `Y ⊆ G`, write `Y(n,R) = |Y ∩ ([n, n+R) × T)| / (R m)`,
which counts **full torsion fibers**, so `G` itself has density `1`. Define
`d(Y) = lim_R liminf_n Y(n,R)`.

**Lemma (density growth).** Suppose `0 ∈ X`, `X` is bounded below in height,
`X` generates `G`, and `d(X) ≥ δ` with `0 < δ ≤ 1/2`. Then:

- **(G1)** `d(kX) ≥ min(1/2, δ + (k−1)δ/13)` for every `k ≥ 1`.
- **(G2)** `kX` contains every element of large enough height for some
  `k ≤ 2⌈7/δ⌉ ≤ 14/δ + 2`.

Neither bound depends on `|T|`. The proof also uses this property of `d`:

- **(P)** For every `η > 0` there are `R₀` and `N₀` with
  `Y(n,R) ≥ d(Y) − η` whenever `R ≥ R₀` and `n ≥ N₀`.

The rest of this note uses only (G1), (G2) and (P).

## 4. A large exact order forces a thin character

Let `a = min A` and `B = A − a`, so `0 ∈ B`. Finite exact order forces
`gcd(B) = 1`: both `n` and `n + 1` must be congruent to `k a` modulo
`gcd(B)`. Let `r ≥ 100`.

**Uniform density of `tB`.** Weak order `r` gives `[N, ∞) ⊆ ⋃_{j ≤ r}(j a + rB)`.
So any tail interval `I` satisfies `|I| ≤ r |rB ∩ I| + r² a`, and
`d(rB) ≥ 1/r`. Apply (G1) to `X = rB` in `G = ℤ`, which `X` generates, with
`δ = 1/r`. Set `t₀ = ⌈r²/100⌉` and `k = ⌊t₀/r⌋ ≥ r/100 − 1 ≥ 0`. Since
`0 ∈ B`, `k(rB) ⊆ t₀B`, so

  `d(t₀B) ≥ (k + 12)/(13 r) ≥ 1/1300 + 11/(13 r)`.

Apply (P) with the margin `η = 11/(13r)`. This gives one length `L = L(A,r)`
such that, with `c = 1/1300`:

- **(U)** `|tB ∩ I| ≥ c |I|` for every `t ≥ t₀` and every interval `I` with
  `|I| ≥ L` and `min I ≥ L`.

The bound holds for every `t ≥ t₀` because `tB ⊇ t₀B`.

**Bad residues.** Let `K = 10⌊r²/50⌋ ≤ r²/5`. If `KB` were cofinite, then
`KA = Ka + KB` would be cofinite too, giving `D ≤ K < r²/3`. So there are
arbitrarily large `n ∉ KB`. For each such `n`, choose `h ∈ rB ∩ [n/5, n/4]`,
which exists because `rB` has bounded gaps. In `ℤ/h`, set
`S_t = (tB ∩ [0, h)) mod h`.

Suppose `t ≤ ⌊r²/50⌋ − 1` and `4S_t` contained `n mod h`. Then
`n = s₁ + … + s₄ + j h` with `s_i ∈ S_t`. Since `0 ≤ Σ s_i < 4h ≤ n ≤ 5h`, we get
`1 ≤ j ≤ 5`, so `n ∈ 4tB + 5rB ⊆ KB`, because `0 ∈ B` pads the
representation. That needs `4t + 5r ≤ K`, which holds for `r ≥ 43`. So
`4S_t` misses `n`, the sets `2S_t` and `n − 2S_t` are disjoint, and
`|2S_t| ≤ h/2`.

The sets `S_t` increase with `t`. There are at least `r²/100 − 2` values of
`t` in `[t₀, ⌊r²/50⌋ − 1]`, and their increments sum to at most `1`. So some
such `t` has

  `η := |S_{t+1} \ S_t| / h ≤ 1/(r²/100 − 2) ≤ 200/r²`  for `r ≥ 20`.

**Fourier setup.** Fix that `t` and write `S = S_t`, `f = 1_S`, `α = E f`. Use
normalized measure on `x` and counting measure on frequencies:
`f̂(ξ) = E_x f(x) e(−xξ/h)` and `F = f * f` with `F(x) = E_y f(y) f(x−y)`.
Then `F̂ = f̂²`, `0 ≤ F ≤ α`, and `E F = α²`. The zero set `Z = {F = 0}`
contains the complement of `2S`, so `|Z| ≥ h/2`.

**Step 1: smoothing at the fixed scale `L`.** Let
`f_L(x) = (1/L) Σ_{j<L} f(x − j)` and `G = f_L * f_L`. Then
`f̂_L = f̂ · m` with `m(ξ) = (1/L) Σ_{j<L} e(−jξ/h)`, and
`|1 − m(ξ)| ≤ π L ‖ξ/h‖`. By (U), `f_L(x) ≥ c` whenever `x ≥ 2L`, because
the window `[x − L + 1, x]` lies in `[L, h)`. Hence
`G ≥ c² (1 − 4L/h)` everywhere. Since `F = 0` on `Z`,

  `E|F − G|² ≥ c⁴/4`  once `h ≥ 14 L`.

**Step 2: a large coefficient away from frequency zero.** Parseval gives
`E|F − G|² = Σ_ξ |f̂(ξ)|⁴ |1 − m(ξ)²|²`, with
`|1 − m²| ≤ min(2, 2π L ‖ξ/h‖)`. Set `δ = c²/(6πL)`.

- Frequencies with `‖ξ/h‖ ≤ δ` contribute at most
  `(c⁴/9) Σ |f̂|⁴ = (c⁴/9) E F² ≤ c⁴/9`.
- The other frequencies contribute at most `4M²α`, where
  `M = max_{‖ξ/h‖ > δ} |f̂(ξ)|`.

So `4M²α ≥ c⁴/4 − c⁴/9`, which gives `M ≥ c²/6`, attained at some frequency
`θ_h = ξ/h` with `‖θ_h‖ ≥ δ`. **The separation `δ` depends on `A` and `r`
but not on `h`.** This is the step that prevents low-frequency escape.
Parseval alone gives a large coefficient but lets its frequency tend to `0`
as `h → ∞`. The fixed scale `L` from uniform density rules that out.

**Uniform density is essential.** The ordinary lower density of `tB` allows
macroscopic density profiles that put all large coefficients at frequencies
`o(1)`. The uniform density `1/r` of `rB` alone gives only `M ≳ 1/r²`, which
yields `‖bθ‖ = O(1)`, too weak to use.

**Step 3: near-invariance under `B`.** For `b ∈ B` and `s ∈ S`, either
`s + b ≥ h` (at most `b` such `s`) or `s + b ∈ (t+1)B ∩ [0, h) = S_{t+1}`.
So `|(S + b) \ S| ≤ η h + b`, and
`|f̂(ξ)| · |e(bξ/h) − 1| ≤ ‖τ_b f − f‖₁ ≤ 2(η + b/h)`. Since
`|e(x) − 1| ≥ 4‖x‖`,

  `‖b θ_h‖ ≤ (η + b/h)/(2M) ≤ 3(η + b/h)/c²`.

**Step 4: the limit.** Run Steps 1–3 for the infinitely many bad `n`. Each
choice of `t` and `α` may change, but every bound above is uniform. Pass to a
subsequence with `θ_h → θ*`, so `‖θ*‖ ≥ δ > 0`. For each fixed `b ∈ B`,
`b/h → 0`, so

  `‖b θ*‖ ≤ 600/(c² r²)`.

Thus `θ*` maps `B` into an arc around `0`, and `A = a + B` into an arc, of
width `w ≤ C₀/r²` with `C₀ = 1200 · 1300² = 2 028 000 000`. The width is
positive: otherwise `θ* b ∈ ℤ` for every `b`, and `gcd(B) = 1` would force
`θ* = 0`.

## 1. A thin character bounds the exact order

**Theorem.** Let `A ⊆ ℕ` have weak order at most `r ≥ 2` and finite exact
order `D`. Suppose some nonzero `θ ∈ ℝ/ℤ` maps `A` into an arc whose real
lifts have diameter `w` with `0 < w ≤ C₀/r²`. Then

  `D ≤ (r+2)² / (3(1 − 1/r)) + 5 k r + 1`,  with `k ≤ 70 C₀ + 2`.

**Lattice.** Choose `u, v ∈ A` whose lifted difference is
`s ≥ (1 − 1/r) w > 0`. Choosing near the diameter avoids assuming the
supremum is attained. Put `B = A − u` and lift each `b ∈ B` to `(b, y_b)`,
where `y_b ∈ [−w, w]` and `y_b ≡ θ b mod 1`, measured from `u`'s lift. Let
`L ⊆ ℤ × ℝ` be the group generated by these lifts. It projects onto `ℤ`
because `gcd(B) = 1`. Its vertical kernel is nonzero, since otherwise
`y_b = λ b` would be unbounded. That kernel lies in `{0} × ℤ`, because
`y ≡ θ n mod 1` forces `y ∈ ℤ` when `n = 0`. So

  `L = {(n, nβ + jd) : n, j ∈ ℤ}`  for an **integer** `d ≥ 1` and `β ≡ θ`.

**The quotient and its height.** Let `p = (v − u, s) ∈ L` and `Q = L/ℤp`.
Write `s = (v−u)β + j₀ d`. Note `v ≠ u` because `s > 0`, and the sign of
`v − u` does not matter below. The map `H(n, y) = n − (v−u) y / s` is linear,
hence a **homomorphism**, with `H(p) = 0`, and

  `H(n, nβ + jd) = (d/s)(n j₀ − j (v−u))`.

With `g = gcd(v−u, j₀)`, `Q ≅ ℤ² / ℤ(v−u, j₀) ≅ ℤ × ℤ/g`. The kernel of `H` on
`Q` is exactly the torsion `ℤ/g`, and `H = (dg/s)·(ℤ-coordinate)`, with the
orientation chosen so that lifts of `rB` have large positive height. A lift
`(n, y)` with `|y| ≤ rw` has `H = n + O_A(1)`.

**Density in full fibers.** Each height value carries `g` points, and
consecutive values are `dg/s` apart. So a height window of length `N` holds
`sN/d + O(1)` points of `Q`, consistent with the lemma's normalization in
which `Q` has density `1`. Let `X ⊆ Q` be the image of sums of `r` lifts.

- By the weak cover, any long integer window contains at least
  `N/r − O(1)` elements of `rB`.
- Two of them collide in `Q` only if their lifts differ by a multiple of `p`.
  Their vertical coordinates lie in `[−rw, rw]` with spacing `s`, so at most
  `1 + 2rw/s ≤ 4r + 1` share a point when `r ≥ 2`.

Hence

  `d(X) ≥ (d/s) / (r(4r + 1)) ≥ (r²/C₀) / (r(4r+1)) ≥ 1/(5 C₀)`,

using `d ≥ 1` and `s ≤ w ≤ C₀/r²`. The set `X` contains `0`, is bounded
below in height, and generates `Q` because it contains the lifts of `B`.
(G2) therefore gives `k ≤ 14 · 5 C₀ + 2 = 70 C₀ + 2` such that `kX` contains
every element of `Q` of large enough height.

**Representing large `n`.** Choose `(n, y) ∈ L` with `k r w ≤ y < k r w + d`.
For large `n` its class has large height, so it equals the class of a sum of
`kr` lifts with vertical total `y' ∈ [−krw, krw]`. The difference is `jp`
with `0 ≤ j = (y − y')/s < (2krw + d)/s`. So `n` is a sum of
`kr + j` elements of `B`, where `j` counts copies of `v − u`. Pad with
`0 = u − u` to the common length `N* = kr + ⌈(2krw + d)/s⌉`. Then every large
integer lies in `N* A − N* u`, so

  `D ≤ N* ≤ d/s + kr(1 + 2w/s) + 1 ≤ d/s + 5kr + 1`,

using `w/s ≤ r/(r−1) ≤ 2`.

**Bounding `d/w` by covering.** Write the lifts of `A` as lying in
`[γ_A, γ_A + w]`. A sum of `i` elements of `A` equal to `N` has vertical
coordinate in `i[γ_A, γ_A + w]`, and modulo `d` that coordinate is
`Nβ + i(y_u − uβ)`. So with `γ = γ_A − (y_u − uβ)`, the weak cover places
every large `N`'s phase `Nβ mod d` in `⋃_{1 ≤ i ≤ r} (iγ + [0, iw])`.

- If `β/d` is irrational, the phases are dense.
- If it is rational, they form a grid in `ℝ/dℤ` that contains `s`. Since
  `0 < s ≤ w < 1 ≤ d`, the grid spacing is at most `w`.

Either way, enlarging each interval to `iγ + [0, (i+1)w]` covers the whole
circle `ℝ/dℤ`.

Rescale by `1/w`. The lattice `Λ` generated by `(1, −γ/w)` and `(0, d/w)` has
determinant `d/w`. Take a point `(x₀, y₀)` and let `m = ⌊x₀⌋`. The covering
gives `i ≤ r` and `j` such that
`(x₀ − m + i, y₀ + (m − i)γ/w − j d/w)` lies in
`R = {0 ≤ x ≤ r+1, 0 ≤ y ≤ x + 1}`. So `Λ + R = ℝ²`. The reflection
`x ↦ r + 1 − x` maps `R` into the triangle `T_{r+2} = {x, y ≥ 0, x + y ≤ r+2}`.
§2 then gives `3d/w ≤ (r+2)²`. Since `s ≥ (1 − 1/r)w`,
`d/s ≤ (r+2)² / (3(1 − 1/r))`, which proves the theorem.

## 2. Lattice coverings by a triangle

**Lemma.** If a planar lattice `Λ` satisfies `Λ + T_H = ℝ²`, where
`T_H = {x, y ≥ 0, x + y ≤ H}`, then `3 det Λ ≤ H²`.

This is Fáry's theorem (I. Fáry, *Sur la densité des réseaux de domaines
convexes*, Bull. Soc. Math. France, 1950): a lattice covering of the plane
by a triangle has density at least `3/2`. The density is
`area/det = (H²/2)/det`, so the lemma follows.

The parent report also sketches a self-contained proof:

- In each lattice coset, select the point of the nonnegative quadrant that
  minimizes `(x + y, x)` lexicographically. The selected points form a
  fundamental domain.
- That domain is a rectangle `[0, W) × [0, V)` with at most one upper-right
  corner `[u, W) × [v, V)` removed.
- With no corner removed, `W + V ≤ H` and `det = WV ≤ H²/4`.
- Otherwise `u + V ≤ H` and `W + v ≤ H`, so
  `det = Wv + Vu − uv ≤ H(u + v) − u² − uv − v² ≤ H²/3`, because
  `H² − 3H(u+v) + 3(u² + uv + v²) = (H − 3(u+v)/2)² + (3/4)(u − v)²`.

The staircase structure in the second bullet was not independently
re-derived. The algebra was, and Fáry's theorem covers the lemma either way.
[TriangleCover.lean](../Erdos336/TriangleCover.lean) proves the discrete
analogue `3n ≤ (H+2)²` for subgroups of `ℤ²`, including the staircase
structure. [TriangleReal.lean](../RealLattice/Erdos336Real/TriangleReal.lean)
derives the lemma in exactly the form §1 uses, `3d/w ≤ (r+2)²` for the lattice
generated by `(1, −γ/w)` and `(0, d/w)` covering with translates of `R`
(`three_mul_div_le_of_regionCover`), by rational approximation and scaling.

## Conclusion and constants

Let `r ≥ 100` and `D > r²/3`. §4 supplies `θ*` with `w ≤ C₀/r²`, and §1 gives
`3D ≤ (r+2)² r/(r−1) + 15kr + 3`. For `r ≥ 13`, the difference
`(r² + 6r)(r−1) − (r+2)²r − 3(r−1) = r(r−13) + 3` is positive.
This accounts for the full `+3` term and gives

  `3D ≤ r² + (15k + 6) r`,  with `k ≤ 70 C₀ + 2` and `C₀ = 1200 · 1300²`.

The case `D ≤ r²/3` satisfies the same bound trivially. So `UpperOneThird`
holds with `R = 100` and `C = 15(70 C₀ + 2) + 6 ≈ 2.1 · 10¹²`.

| Constant | Value | Source |
| --- | --- | --- |
| `c` | `1/1300` | (G1) with `δ = 1/r`, `k = ⌊⌈r²/100⌉/r⌋`; margin `11/(13r)` for (P) |
| `η` | `≤ 200/r²` | pigeonhole over `[⌈r²/100⌉, ⌊r²/50⌋ − 1]`, `r ≥ 20` |
| `M` | `≥ c²/6` | Steps 1–2, at `‖θ_h‖ ≥ c²/(6πL)` |
| `w` | `≤ 1200/(c² r²) = C₀/r²` | Steps 3–4 |
| `d(X)` in `Q` | `≥ 1/(5C₀)` | `d ≥ 1`, weak cover density `1/r` |
| `k` in §1 | `≤ 70 C₀ + 2` | (G2) |
| `R` | `100` | (G1) needs `⌈r²/100⌉ ≥ r`; §4 needs `r ≥ 43` |

## How the Lean modules fit together

- **Conclusion:** [RegionNarrowCoverage.lean](../RealLattice/Erdos336Real/RegionNarrowCoverage.lean)
  supplies `NarrowCoverage` to the reduction in [PrefixGrowth.lean](../RealLattice/Erdos336Real/PrefixGrowth.lean),
  proving both formulations as `problem336_and_least`.
- **Density growth:** [DensityGrowth.lean](../RealLattice/Erdos336Real/DensityGrowth.lean)
  proves (G1) and (G2) for finite abelian fibers.
- **§§1–2:** [RegionLift.lean](../RealLattice/Erdos336Real/RegionLift.lean)
  constructs the vertical kernel and derives the geometric bound given the
  lifts. [RegionRepresentation.lean](../RealLattice/Erdos336Real/RegionRepresentation.lean)
  bounds the exact order assuming `CosetCovers`. [RegionQuotientCover.lean](../RealLattice/Erdos336Real/RegionQuotientCover.lean)
  derives this coverage from eventual coverage in the quotient. The
  [density estimate](../RealLattice/Erdos336Real/RegionQuotientDensity.lean) and
  [generation proof](../RealLattice/Erdos336Real/RegionQuotientGenerate.lean)
  supply the hypotheses of (G2).
- **§4:** [PrefixCharacter.lean](../RealLattice/Erdos336Real/PrefixCharacter.lean)
  derives a thin character from the basis using (U), proved at `c = 1/1300`
  by `uniformPrefix`.
