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

def Attainable (r k : Nat) : Prop :=
  ∃ A, OrderAtMost A r ∧ ExactOrder A k

/-- Require an attained maximum. No value is prescribed at 0 or 1. -/
def Extremal (h : Nat → Nat) : Prop :=
  ∀ r ≥ 2, Attainable r (h r) ∧ ∀ k, Attainable r k → k ≤ h r

/-- For each positive `d`, eventually |h(r)/r² − 1/3| < 1/d.
Clear denominators on both sides to avoid division and truncated subtraction. -/
def TendsToOneThird (h : Nat → Nat) : Prop :=
  ∀ d : Nat, 0 < d → ∃ N : Nat, ∀ r ≥ N, 2 ≤ r →
    d * (3 * h r) < d * r^2 + 3 * r^2 ∧
    d * r^2 < d * (3 * h r) + 3 * r^2

/-- Candidate answer to #336. The existence clause prevents vacuous convergence. -/
def Problem336 : Prop :=
  (∃ h, Extremal h) ∧ ∀ h, Extremal h → TendsToOneThird h

variable {A : BasisSet} {k n r : Nat}

/-- Padding increases length while preserving both the sum and membership. -/
theorem Represents.pad (rep : Represents A k n) (zero : A 0) (bound : k ≤ r) :
    Represents A r n := by
  induction bound with
  | refl => exact rep
  | step _ ih =>
    obtain ⟨xs, length, sum, members⟩ := ih
    refine ⟨0 :: xs, by simp [length], by simp [sum], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact zero
    · exact members x h

theorem OrderAtMost.pad (order : OrderAtMost A r) (zero : A 0) :
    CoversExactly A r := by
  obtain ⟨N, cover⟩ := order
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨k, bound, rep⟩ := cover n hn
  exact rep.pad zero bound

/-- A basis with exact order above its variable bound must omit zero. -/
theorem ExactOrder.omits_zero (exactOrder : ExactOrder A k) (order : OrderAtMost A r)
    (gap : r < k) : ¬ A 0 := by
  intro zero
  exact exactOrder.2 r gap (order.pad zero)

end Erdos336
