/-! Asymptotic additive bases for https://www.erdosproblems.com/336. -/

namespace Erdos336

abbrev BasisSet := Nat → Prop

/-- Lists allow repeated summands. Zero is usable only if it belongs to `A`. -/
def Represents (A : BasisSet) (k n : Nat) : Prop :=
  ∃ xs : List Nat, xs.length = k ∧ xs.sum = n ∧ ∀ x ∈ xs, A x

/-- The length may depend on `n`; `r` need not be minimal. -/
def OrderAtMost (A : BasisSet) (r : Nat) : Prop :=
  ∃ N, ∀ n ≥ N, ∃ k ≤ r, Represents A k n

/-- One length works uniformly beyond a threshold. -/
def CoversExactly (A : BasisSet) (k : Nat) : Prop :=
  ∃ N, ∀ n ≥ N, Represents A k n

/-- The least uniform length, not just any length that works. -/
def ExactOrder (A : BasisSet) (k : Nat) : Prop :=
  CoversExactly A k ∧ ∀ j < k, ¬ CoversExactly A j

end Erdos336
