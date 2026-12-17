import Research.Erdos.P0336.Statement

/-! Erdős and Graham's original formulation (Acta Arith. 37 (1980), 201–207):
`ord(A)` is the **least** `r` such that every sufficiently large integer is a
sum of at most `r` elements of `A`, and `g(r)` maximizes `ord*(A)` over bases
with `ord(A) = r`. Bloom's #336 only bounds the variable order from above;
here the at-most version is the running maximum of the least version. -/

namespace Erdos336

/-- The paper's `ord(A)`: the least variable length bound that works. -/
def VariableOrder (A : BasisSet) (r : Nat) : Prop :=
  OrderAtMost A r ∧ ∀ j < r, ¬ OrderAtMost A j

/-- The paper's pairs `(ord(A), ord*(A))`, which `g` maximizes. -/
def AttainableLeast (r k : Nat) : Prop :=
  ∃ A, VariableOrder A r ∧ ExactOrder A k

variable {A : BasisSet} {r s : Nat}

/-- A looser length bound still works. -/
theorem OrderAtMost.mono (order : OrderAtMost A s) (bound : s ≤ r) :
    OrderAtMost A r := by
  obtain ⟨N, cover⟩ := order
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨k, length, rep⟩ := cover n hn
  exact ⟨k, Nat.le_trans length bound, rep⟩

/-- Every working bound sits above a least one. Minimizing an undecidable
predicate uses excluded middle. -/
theorem OrderAtMost.least (order : OrderAtMost A r) :
    ∃ s ≤ r, VariableOrder A s := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases smaller : ∃ j < r, OrderAtMost A j
    · obtain ⟨j, below, orderJ⟩ := smaller
      obtain ⟨s, bound, least⟩ := ih j below orderJ
      exact ⟨s, Nat.le_trans bound (Nat.le_of_lt below), least⟩
    · exact ⟨r, Nat.le_refl r, order, fun j below orderJ => smaller ⟨j, below, orderJ⟩⟩

/-- Exact order `k` is attainable with variable order at most `r` exactly when
it is attainable with least variable order some `s ≤ r`. So the at-most
maximum at `r` is the running maximum of the paper's `g` over `s ≤ r`. -/
theorem attainable_iff_least {k : Nat} :
    Attainable r k ↔ ∃ s ≤ r, AttainableLeast s k := by
  constructor
  · intro ⟨A, order, exact⟩
    obtain ⟨s, bound, least⟩ := order.least
    exact ⟨s, bound, A, least, exact⟩
  · intro ⟨s, bound, A, least, exact⟩
    exact ⟨A, least.1.mono bound, exact⟩

end Erdos336
