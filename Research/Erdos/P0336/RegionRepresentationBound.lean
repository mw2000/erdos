import Research.Erdos.P0336.RegionRepresentation
import Research.Erdos.P0336.LatticeConstants

/-!
# From the representation step to `LatticeBound`

`LatticeBound` in `LatticeConstants.lean` asks, with cleared denominators, for

  `3 D (r - 1) ≤ (r + 2)² r + 3 (5 k r + 1)(r - 1)`.

* `lattice_inequality` derives it from three real facts: `D ≤ d/s + 5 k r + 1` from the
  representation step, the triangle bound `3 d / w ≤ (r + 2)²`, and the near-extremal step
  `(r - 1) w ≤ r s`. The last two give `3 (d/s)(r - 1) ≤ 3 d r / w ≤ (r + 2)² r`.
* `OrderAtMost.lattice_inequality_of_cosetCovers` runs §1 for one basis.
  `OrderAtMost.three_mul_div_le_of_lifts` supplies the lattice `{(n, nβ + jd)}` and the
  triangle bound. Coset coverage for that lattice, with some `k ≤ latticeRepeats`, is the
  remaining hypothesis.
* `latticeBound_of_cosetCovers` states `LatticeBound` given, for every large attainable
  exact order, lifts, near-extremal members and coset coverage. Producing them is the
  job of §4 (lifts, through `exists_arc_of_thin_character`) and of the quotient density
  argument (coverage).
-/

namespace Erdos336

variable {A : BasisSet} {y : ℕ → ℝ} {u v : ℕ}

/-- **Numerics.** The representation bound, the triangle bound and the near-extremal step
give `LatticeBound`'s inequality. -/
theorem lattice_inequality {r D k : ℕ} (hr : 1 ≤ r) {d s w : ℝ} (dNonneg : 0 ≤ d)
    (spos : 0 < s) (wpos : 0 < w) (triangle : 3 * (d / w) ≤ ((r : ℝ) + 2) ^ 2)
    (gap : ((r : ℝ) - 1) * w ≤ r * s) (bound : (D : ℝ) ≤ d / s + 5 * k * r + 1) :
    3 * D * (r - 1) ≤ (r + 2) ^ 2 * r + 3 * (5 * k * r + 1) * (r - 1) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have rm1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by push_cast [Nat.cast_sub hr]; ring
  -- `(d/s)(r - 1) ≤ d r / w`.
  have ratio : d / s * ((r : ℝ) - 1) ≤ d / w * r := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ spos wpos]
    have : ((r : ℝ) - 1) * w ≤ r * s := gap
    nlinarith
  have tri : 3 * (d / s) * ((r : ℝ) - 1) ≤ ((r : ℝ) + 2) ^ 2 * r := by
    have := mul_le_mul_of_nonneg_right triangle (by linarith : (0 : ℝ) ≤ r)
    nlinarith
  have scaled : (D : ℝ) * ((r : ℝ) - 1) ≤ (d / s + 5 * k * r + 1) * ((r : ℝ) - 1) :=
    mul_le_mul_of_nonneg_right bound (by linarith)
  have real : (3 * D * (r - 1 : ℕ) : ℝ) ≤
      ((r : ℝ) + 2) ^ 2 * r + 3 * (5 * k * r + 1) * (r - 1 : ℕ) := by
    rw [rm1]
    nlinarith
  exact_mod_cast real

/-- **§1 for one basis.** Lifts of `A` in an arc of width `w`, members `u, v` with
`(r - 1) w ≤ r (y v - y u)`, and coset coverage for the lift lattice give the
`LatticeBound` inequality for the exact order `D`. -/
theorem OrderAtMost.lattice_inequality_of_cosetCovers {r D : ℕ} (hr : 2 ≤ r)
    (order : OrderAtMost A r) (exact : ExactOrder A D) {θ γA w : ℝ}
    (lift : ∀ a, A a → ∃ j : ℤ, y a = a * θ + j)
    (arc : ∀ a, A a → γA ≤ y a ∧ y a ≤ γA + w) (hu : A u) (hv : A v) (differ : y u < y v)
    (gap : ((r : ℝ) - 1) * w ≤ r * (y v - y u))
    (coverage : ∀ (β : ℝ) (d : ℕ), 0 < d →
      (∀ n z, liftLattice A y u n z ↔ ∃ j : ℤ, z = n * β + j * d) →
      ∃ k ≤ latticeRepeats, ∃ N₀ : ℤ, CosetCovers A y u v (k * r) N₀ ((k * r : ℕ) * w) d) :
    ∃ k ≤ latticeRepeats,
      3 * D * (r - 1) ≤ (r + 2) ^ 2 * r + 3 * (5 * k * r + 1) * (r - 1) := by
  obtain ⟨β, d, dpos, shape, triangle⟩ :=
    order.three_mul_div_le_of_lifts exact.1 lift arc hu hv differ
  obtain ⟨k, kLe, N₀, covers⟩ := coverage β d dpos shape
  have contains : ∀ n i : ℤ, liftLattice A y u n (n * β + i * (d : ℝ)) :=
    fun n i => (shape _ _).2 ⟨i, rfl⟩
  have spos : 0 < y v - y u := by linarith
  have wpos : 0 < w := by linarith [(arc u hu).1, (arc v hv).2]
  have bound := exactOrder_le_note hr exact covers (by exact_mod_cast dpos) contains arc hu hv
    rfl spos gap
  exact ⟨k, kLe, lattice_inequality (by omega) (Nat.cast_nonneg d) spos wpos triangle gap bound⟩

/-- **`LatticeBound` from §1's inputs.** It suffices that every basis of order at most
`r ≥ 100` whose exact order `D` exceeds `r²/3` has lifts in an arc, near-extremal members
and coset coverage of its lift lattice with some `k ≤ latticeRepeats`. -/
theorem latticeBound_of_cosetCovers
    (inputs : ∀ r ≥ 100, ∀ (A : BasisSet) (D : ℕ), OrderAtMost A r → ExactOrder A D →
      r ^ 2 < 3 * D →
      ∃ (θ γA w : ℝ) (y : ℕ → ℝ) (u v : ℕ),
        (∀ a, A a → ∃ j : ℤ, y a = a * θ + j) ∧
        (∀ a, A a → γA ≤ y a ∧ y a ≤ γA + w) ∧ A u ∧ A v ∧ y u < y v ∧
        ((r : ℝ) - 1) * w ≤ r * (y v - y u) ∧
        ∀ (β : ℝ) (d : ℕ), 0 < d →
          (∀ n z, liftLattice A y u n z ↔ ∃ j : ℤ, z = n * β + j * d) →
          ∃ k ≤ latticeRepeats, ∃ N₀ : ℤ,
            CosetCovers A y u v (k * r) N₀ ((k * r : ℕ) * w) d) :
    LatticeBound := by
  intro r large D attainable big
  obtain ⟨A, order, exact⟩ := attainable
  obtain ⟨θ, γA, w, y, u, v, lift, arc, hu, hv, differ, gap, coverage⟩ :=
    inputs r large A D order exact big
  exact order.lattice_inequality_of_cosetCovers (by omega) exact lift arc hu hv differ gap
    coverage

end Erdos336
