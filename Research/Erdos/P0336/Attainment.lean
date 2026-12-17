import Research.Erdos.P0336.UniformBound

/-!
# The at-most-order maximum is attained

For every positive `r`, some exact order is attainable with order at most `r`:
the set of all naturals has order at most `r` and exact order `1`. Every
attainable exact order is bounded by `ExactOrder.uniformBound`, so a largest
one exists. Choosing it for each `r` gives an `h` with `Extremal h`, the first
half of `Problem336`.
-/

namespace Erdos336

/-- A predicate on naturals with a witness and an upper bound has a largest
element. Testing `bound` itself is a case split on an undecidable predicate. -/
theorem exists_greatest (P : Nat → Prop) {witness : Nat} (holds : P witness) :
    ∀ bound, (∀ k, P k → k ≤ bound) → ∃ m, P m ∧ ∀ k, P k → k ≤ m := by
  intro bound
  induction bound with
  | zero =>
    intro bounded
    have zero : witness = 0 := Nat.le_zero.mp (bounded witness holds)
    exact ⟨witness, holds, fun k hk => zero ▸ bounded k hk⟩
  | succ bound ih =>
    intro bounded
    by_cases top : P (bound + 1)
    · exact ⟨bound + 1, top, bounded⟩
    · refine ih fun k hk => ?_
      have atMost := bounded k hk
      have differs : k ≠ bound + 1 := fun same => top (same ▸ hk)
      omega

/-- Every natural number. -/
def everything : BasisSet := fun _ => True

theorem everything_orderAtMost {r : Nat} (positive : 1 ≤ r) : OrderAtMost everything r :=
  ⟨0, fun _ _ => ⟨1, positive, Represents.single trivial⟩⟩

theorem everything_exactOrder : ExactOrder everything 1 := by
  refine ⟨⟨0, fun n _ => Represents.single trivial⟩, fun j below => ?_⟩
  have zero : j = 0 := by omega
  subst zero
  -- No empty sum reaches `N + 1`.
  intro ⟨N, cover⟩
  obtain ⟨xs, length, sum, _⟩ := cover (N + 1) (Nat.le_succ N)
  rw [List.length_eq_zero_iff.mp length] at sum
  simp at sum

theorem attainable_one {r : Nat} (positive : 1 ≤ r) : Attainable r 1 :=
  ⟨everything, everything_orderAtMost positive, everything_exactOrder⟩

/-- Attainable exact orders obey the uniform bound. -/
theorem Attainable.le {r k : Nat} (attainable : Attainable r k) :
    k ≤ (9 * r ^ 2 + 6 * r) / 4 := by
  obtain ⟨A, order, exactOrder⟩ := attainable
  have bound := exactOrder.uniformBound order
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)

/-- **Attainment.** For each positive `r`, a largest attainable exact order exists. -/
theorem attainable_greatest {r : Nat} (positive : 1 ≤ r) :
    ∃ m, Attainable r m ∧ ∀ k, Attainable r k → k ≤ m :=
  exists_greatest (Attainable r) (attainable_one positive) _ fun _ => Attainable.le

/-- The first conjunct of `Problem336`: an attained maximum function exists. -/
theorem extremal_exists : ∃ h, Extremal h := by
  have choice : ∀ r, ∃ m, 2 ≤ r → Attainable r m ∧ ∀ k, Attainable r k → k ≤ m := by
    intro r
    by_cases large : 2 ≤ r
    · obtain ⟨m, greatest⟩ := attainable_greatest (r := r) (by omega)
      exact ⟨m, fun _ => greatest⟩
    · exact ⟨0, fun small => absurd small large⟩
  exact ⟨fun r => Classical.choose (choice r),
    fun r large => Classical.choose_spec (choice r) large⟩

end Erdos336
