/-!
# Finite search on natural numbers

Two counting facts used by the triangle covering bound and the exact-order bound,
stated without Mathlib:

* `exists_least`: a predicate that holds at `m` has a least witness.
* `pigeonhole`: `d + 1` values below `d` repeat.
-/

namespace Nat

/-- Among `m` and the naturals below it, some least one satisfies `P`. -/
theorem exists_least {P : Nat → Prop} (m : Nat) (holds : P m) :
    ∃ k, P k ∧ ∀ j < k, ¬ P j := by
  by_cases smaller : ∃ j < m, P j
  · obtain ⟨j, lt, pj⟩ := smaller
    exact exists_least j pj
  · exact ⟨m, holds, fun j lt pj => smaller ⟨j, lt, pj⟩⟩
termination_by m

/-- `d + 1` values below `d` repeat. -/
theorem pigeonhole (f : Nat → Nat) (d : Nat) (below : ∀ i ≤ d, f i < d) :
    ∃ i j, i < j ∧ j ≤ d ∧ f i = f j := by
  induction d generalizing f with
  | zero => exact absurd (below 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | succ d ih =>
    by_cases repeatsLast : ∃ i, i ≤ d ∧ f i = f (d + 1)
    · obtain ⟨i, atMost, same⟩ := repeatsLast
      exact ⟨i, d + 1, by omega, Nat.le_refl _, same⟩
    · -- Close the gap at `f (d + 1)`: the other values fit below `d`.
      let g := fun i => if f i < f (d + 1) then f i else f i - 1
      have gBelow : ∀ i ≤ d, g i < d := by
        intro i atMost
        have differs : f i ≠ f (d + 1) := fun same => repeatsLast ⟨i, atMost, same⟩
        have fi := below i (by omega)
        have last := below (d + 1) (Nat.le_refl _)
        simp only [g]
        split <;> omega
      obtain ⟨i, j, lt, atMost, same⟩ := ih g gBelow
      have iDiffers : f i ≠ f (d + 1) := fun s => repeatsLast ⟨i, by omega, s⟩
      have jDiffers : f j ≠ f (d + 1) := fun s => repeatsLast ⟨j, atMost, s⟩
      refine ⟨i, j, lt, by omega, ?_⟩
      simp only [g] at same
      split at same <;> split at same <;> omega

end Nat
