import Research.Erdos.P0336.RegionQuotientCover

/-!
# The note's `X` contains zero and generates the quotient

The density-growth lemma (G2) needs `0 ∈ X` and that every point of `Q = ℤ × ZMod g` is a
word in `X - X`, written `∃ m, P ∈ m • (X - X)` as in `TailDensity/Words.lean`. Here `X = rSums`,
the image of lifted sums of `r` members of `A` relative to `u`.

* `zero_mem_rSums`: `r` copies of `u` lift to `0`.
* `rSums_generates`: `a` followed by `r - 1` copies of `u`, minus `r` copies of `u`, is the
  image of the generator `(a - u, y a - y u)` of the lift lattice. Induction over
  `Generated` gives every lattice point, and `quotientHom` is onto.

The note also asks that `X` be bounded below in height. The Lean statement of (G2) has no
such hypothesis, so it is not proved here.
-/

namespace Erdos336.Quotient

open Pointwise

variable {A : BasisSet} {y : ℕ → ℝ} {u : ℕ} {t j₀ : ℤ} {β : ℝ}

/-- `r` copies of `u` lift to zero. -/
theorem zero_mem_rSums (hu : A u) (r : ℕ) (d : ℝ) :
    (0 : ℤ × ZMod (torsion t j₀)) ∈ rSums A y u r t j₀ β d :=
  ⟨List.replicate r u, by simp, fun x hx => (List.eq_of_mem_replicate hx) ▸ hu, 0,
    by simp, by simp [vert], map_zero _⟩

/-- Words in a difference set are closed under negation. -/
theorem neg_mem_nsmul_sub {G : Type*} [AddCommGroup G] {X : Set G} :
    ∀ {m : ℕ} {P : G}, P ∈ m • (X - X) → -P ∈ m • (X - X)
  | 0, P, h => by
    rw [zero_nsmul, Set.mem_zero] at h ⊢
    rw [h, neg_zero]
  | m + 1, P, h => by
    rw [succ_nsmul] at h ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp h
    obtain ⟨x, hx, x', hx', rfl⟩ := Set.mem_sub.mp hb
    exact Set.mem_add.mpr ⟨-a, neg_mem_nsmul_sub ha, x' - x, Set.sub_mem_sub hx' hx, by abel⟩

/-- **`X` generates `Q`.** Every point of `ℤ × ZMod g` is a word in `X - X`. -/
theorem rSums_generates (hu : A u) {r : ℕ} (hr : 1 ≤ r) {d : ℝ} (dpos : 0 < d)
    (shape : ∀ n z, liftLattice A y u n z ↔ ∃ j : ℤ, z = n * β + j * d) (ht : t ≠ 0) :
    ∀ P : ℤ × ZMod (torsion t j₀), ∃ m : ℕ,
      P ∈ m • (rSums A y u r t j₀ β d - rSums A y u r t j₀ β d) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  set X := rSums A y u (r' + 1) t j₀ β d
  -- The second coordinate is determined by the first two.
  have unique : ∀ {n : ℤ} {j j' : ℤ}, (n : ℝ) * β + j * d = n * β + j' * d → j = j' := by
    intro n j j' same
    have : (j : ℝ) = j' := mul_right_cancel₀ dpos.ne' (by linarith)
    exact_mod_cast this
  have claim : ∀ n z, liftLattice A y u n z → ∀ j : ℤ, z = n * β + j * d →
      ∃ m : ℕ, quotientHom t j₀ (n, j) ∈ m • (X - X) := by
    intro n z g
    induction g with
    | of generator =>
      obtain ⟨a, ha, rfl, rfl⟩ := generator
      intro j hj
      refine ⟨1, ?_⟩
      rw [one_nsmul]
      refine Set.mem_sub.mpr ⟨_, ⟨a :: List.replicate r' u, by simp, fun x hx => ?_,
        ((a : ℤ) - u, j), ?_, ?_, rfl⟩, 0, zero_mem_rSums hu _ _, sub_zero _⟩
      · rcases List.mem_cons.mp hx with rfl | h
        · exact ha
        · exact (List.eq_of_mem_replicate h) ▸ hu
      · simp only [List.sum_cons, List.sum_replicate, smul_eq_mul]
        push_cast
        ring
      · simp only [vert, List.map_cons, List.sum_cons, List.map_replicate, List.sum_replicate,
          nsmul_eq_mul]
        push_cast at hj ⊢
        linarith
    | zero =>
      intro j hj
      have : j = 0 := unique (n := 0) (by simpa using hj.symm)
      subst this
      exact ⟨0, by rw [zero_nsmul, Set.mem_zero]; exact map_zero _⟩
    | @add n z n' z' g g' ih ih' =>
      intro j hj
      obtain ⟨j₁, h₁⟩ := (shape _ _).mp g
      obtain ⟨j₂, h₂⟩ := (shape _ _).mp g'
      have jEq : j = j₁ + j₂ := unique (n := n + n') (by push_cast at hj ⊢; linarith)
      obtain ⟨m₁, mem₁⟩ := ih j₁ h₁
      obtain ⟨m₂, mem₂⟩ := ih' j₂ h₂
      refine ⟨m₁ + m₂, ?_⟩
      have split : quotientHom t j₀ (n + n', j) =
          quotientHom t j₀ (n, j₁) + quotientHom t j₀ (n', j₂) := by
        rw [← map_add, jEq]
        rfl
      rw [split, add_nsmul]
      exact Set.add_mem_add mem₁ mem₂
    | @neg n z g ih =>
      intro j hj
      obtain ⟨j₁, h₁⟩ := (shape _ _).mp g
      have jEq : j = -j₁ := unique (n := -n) (by push_cast at hj ⊢; linarith)
      obtain ⟨m, mem⟩ := ih j₁ h₁
      refine ⟨m, ?_⟩
      have flip : quotientHom t j₀ (-n, j) = -quotientHom t j₀ (n, j₁) := by
        rw [← map_neg, jEq]
        rfl
      rw [flip]
      exact neg_mem_nsmul_sub mem
  intro P
  obtain ⟨c, rfl⟩ := quotientHom_surjective ht P
  exact claim c.1 _ ((shape _ _).mpr ⟨c.2, rfl⟩) c.2 rfl
