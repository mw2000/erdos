import Research.Erdos.P0336.RegionQuotientCount
import Research.Erdos.P0336.RegionRepresentation

/-!
# From coverage in the quotient to `CosetCovers`

This is the step "Representing large `n`" of `Research/Erdos/P0336/upper-bound.md` §1, up to the
density-growth lemma. Let `L = {(n, nβ + jd)}` be the lift lattice, `t = v - u`,
and `s = y v - y u = tβ + j₀d`, so `p = (t, s)` has coordinates `(t, j₀)`.

`rSums A y u r β d` is the image in `Q = ℤ × ZMod g` of the lifts of sums of `r`
members of `A`, taken relative to `u`. This is the note's `X`.
`mem_nsmul_rSums` unfolds `k • X`, the sumset of `TailDensity/Words.lean` and
`TailDensity/Lower.lean`: its points are images of sums of `k r` members.

`cosetCovers_of_eventually_mem` is the bridge. Suppose `k • X` contains every point of `Q`
of height at least `H`, which is what (G2) supplies. Take a lattice point
`(n, z)` with `z` in a window of length `d` above `k r w`. For large `n` its height
`κ (n - t z / s)` is at least `H`, so its image is the image of some lifted sum of
`k r` members. The two lattice points then differ by `m p` (`quotientHom_eq_iff`).
That is `CosetCovers A y u v (k r) N₀ (k r w) d` of `RegionRepresentation`.

`coverage_of_eventually_mem` restates this in the exact form of the `coverage`
hypothesis of `OrderAtMost.lattice_inequality_of_cosetCovers`. It reads `j₀` off
the lattice shape, because `(v - u, y v - y u)` is a generator. What remains is to
show that `k • X` eventually covers `Q` for some `k ≤ latticeRepeats`.
-/

namespace Erdos336.Quotient

open Pointwise

variable {A : BasisSet} {y : ℕ → ℝ} {u v : ℕ} {t j₀ : ℤ} {β d s : ℝ}

/-- The note's `X`: images in `Q` of lifted sums of `r` members of `A`, relative to `u`. -/
def rSums (A : BasisSet) (y : ℕ → ℝ) (u r : ℕ) (t j₀ : ℤ) (β d : ℝ) :
    Set (ℤ × ZMod (torsion t j₀)) :=
  {P | ∃ xs : List ℕ, xs.length = r ∧ (∀ x ∈ xs, A x) ∧ ∃ c : ℤ × ℤ,
    c.1 = (xs.sum : ℤ) - r * u ∧ vert β d c = (xs.map y).sum - r * y u ∧ quotientHom t j₀ c = P}

/-- **The sumset `k • X`.** Its points are images of lifted sums of `k r` members. -/
theorem mem_nsmul_rSums {r : ℕ} :
    ∀ {k : ℕ} {P : ℤ × ZMod (torsion t j₀)}, P ∈ k • rSums A y u r t j₀ β d →
      P ∈ rSums A y u (k * r) t j₀ β d
  | 0, P, member => by
    rw [zero_nsmul, Set.mem_zero] at member
    subst member
    exact ⟨[], by simp, by simp, 0, by simp, by simp [vert], map_zero _⟩
  | k + 1, P, member => by
    rw [succ_nsmul] at member
    obtain ⟨P₁, mem₁, P₂, mem₂, rfl⟩ := Set.mem_add.mp member
    obtain ⟨xs, length, members, c, first, second, image⟩ := mem_nsmul_rSums mem₁
    obtain ⟨xs', length', members', c', first', second', image'⟩ := mem₂
    refine ⟨xs ++ xs', by simp [length, length', Nat.succ_mul], fun x hx => ?_, c + c', ?_, ?_, ?_⟩
    · rcases List.mem_append.mp hx with h | h
      · exact members x h
      · exact members' x h
    · simp only [Prod.fst_add, List.sum_append, first, first']
      push_cast
      ring
    · unfold vert at second second' ⊢
      simp only [Prod.fst_add, Prod.snd_add, List.map_append, List.sum_append]
      push_cast at second second' ⊢
      linear_combination second + second'
    · rw [map_add, image, image']

/-- **Bridge to `CosetCovers`.** If `k • X` contains every point of `Q` of height at least
`H`, then every lattice point `(n, z)` with `n` large and `k r w ≤ z < k r w + d` is a
lifted sum of `k r` members plus a multiple of `p`. -/
theorem cosetCovers_of_eventually_mem {r k : ℕ} {w : ℝ} {H : ℤ}
    (shape : ∀ n z, liftLattice A y u n z ↔ ∃ j : ℤ, z = n * β + j * d)
    (dpos : 0 < d) (spos : 0 < s) (ht : t ≠ 0) (tEq : t = (v : ℤ) - u)
    (sEq : s = y v - y u) (step : s = t * β + j₀ * d)
    (eventually : ∀ P : ℤ × ZMod (torsion t j₀), H ≤ P.1 → P ∈ k • rSums A y u r t j₀ β d) :
    ∃ N₀ : ℤ, CosetCovers A y u v (k * r) N₀ ((k * r : ℕ) * w) d := by
  have gpos : (0 : ℝ) < torsion t j₀ := by exact_mod_cast torsion_pos (j₀ := j₀) ht
  set E : ℝ := |(t : ℝ)| * (|((k * r : ℕ) : ℝ) * w| + d) / s with hE
  refine ⟨⌈d * torsion t j₀ / s * H + E⌉, fun n large z member low high => ?_⟩
  obtain ⟨j, hz⟩ := (shape n z).mp member
  -- The height of `(n, j)` is at least `H`.
  have zBound : |z| ≤ |((k * r : ℕ) : ℝ) * w| + d :=
    abs_le.mpr ⟨by linarith [neg_abs_le (((k * r : ℕ) : ℝ) * w)],
      by linarith [le_abs_self (((k * r : ℕ) : ℝ) * w)]⟩
  have shift : |(t : ℝ) * z / s| ≤ E := by
    rw [hE, abs_div, abs_mul, abs_of_pos spos]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left zBound (abs_nonneg _)) spos.le
  have nLarge : d * torsion t j₀ / s * H + E ≤ n := Int.ceil_le.mp large
  have identity := height_eq (t := t) (j₀ := j₀) spos step (n, j)
  simp only at identity
  rw [← hz] at identity
  have scale : 0 < d * torsion t j₀ / s := by positivity
  have heightLarge : H ≤ (quotientHom t j₀ (n, j)).1 := by
    have : d * torsion t j₀ / s * H ≤ d * torsion t j₀ / s * (quotientHom t j₀ (n, j)).1 := by
      linarith [le_abs_self ((t : ℝ) * z / s)]
    exact_mod_cast le_of_mul_le_mul_left this scale
  -- Its image comes from a lifted sum of `k r` members; the difference is a multiple of `p`.
  obtain ⟨xs, length, members, c, first, second, image⟩ :=
    mem_nsmul_rSums (eventually _ heightLarge)
  obtain ⟨m, diff, gap⟩ := vert_sub_of_eq ht step image.symm
  have nDiff : n - c.1 = m * t := by
    have := congrArg Prod.fst diff
    simpa using this
  refine ⟨xs, length, members, m, ?_, ?_⟩
  · rw [← tEq]
    linear_combination nDiff + first
  · unfold vert at gap second
    simp only at gap
    rw [← sEq, hz]
    push_cast at second ⊢
    linear_combination gap + second

/-- **The `coverage` hypothesis of `RegionRepresentationBound`, from coverage in `Q`.** For
every lattice shape `{(n, nβ + jd)}` with `d` a positive integer and `s = (v - u)β + j₀ d`,
suppose some `k ≤ K` makes `k • X` contain every point of `Q` of large height. Then the lift
lattice has coset coverage with `m = k r`. -/
theorem coverage_of_eventually_mem {r K : ℕ} {w : ℝ} (hu : A u) (hv : A v)
    (differ : y u < y v)
    (growth : ∀ (β : ℝ) (d : ℕ) (j₀ : ℤ), 0 < d →
      (∀ n z, liftLattice A y u n z ↔ ∃ j : ℤ, z = n * β + j * d) →
      y v - y u = ((v : ℤ) - u : ℤ) * β + j₀ * d →
      ∃ k ≤ K, ∃ H : ℤ, ∀ P : ℤ × ZMod (torsion ((v : ℤ) - u) j₀), H ≤ P.1 →
        P ∈ k • rSums A y u r ((v : ℤ) - u) j₀ β d) :
    ∀ (β : ℝ) (d : ℕ), 0 < d →
      (∀ n z, liftLattice A y u n z ↔ ∃ j : ℤ, z = n * β + j * d) →
      ∃ k ≤ K, ∃ N₀ : ℤ, CosetCovers A y u v (k * r) N₀ ((k * r : ℕ) * w) d := by
  intro β d dpos shape
  have dReal : (0 : ℝ) < d := by exact_mod_cast dpos
  obtain ⟨j₀, hj₀⟩ := (shape _ _).mp (Generated.of ⟨v, hv, rfl, rfl⟩)
  have ht : ((v : ℤ) - u) ≠ 0 := by
    intro zero
    have : v = u := by omega
    subst this
    exact lt_irrefl _ differ
  obtain ⟨k, kLe, H, eventually⟩ := growth β d j₀ dpos shape hj₀
  obtain ⟨N₀, covers⟩ := cosetCovers_of_eventually_mem (k := k) (w := w) shape dReal
    (by linarith) ht rfl rfl hj₀ eventually
  exact ⟨k, kLe, N₀, covers⟩

end Erdos336.Quotient
