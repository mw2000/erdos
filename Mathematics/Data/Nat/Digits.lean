/-!
# Two-digit expansions in base `b`

Every `c < n b` is `j + q b` with `j < b` and `q < n`, and that pair is unique.
These are stated without Mathlib, and are unrelated to `Nat.digits`.
-/

namespace Nat

/-- Base-`b` digits are unique. -/
theorem add_mul_inj_of_lt {b t y t' y' : Nat} (low : t < b) (low' : t' < b)
    (same : t + y * b = t' + y' * b) : t = t' ∧ y = y' := by
  have pos : 0 < b := by omega
  have digit := congrArg (· % b) same
  have rest := congrArg (· / b) same
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt low, Nat.mod_eq_of_lt low'] at digit
  simp only [Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt low, Nat.div_eq_of_lt low'] at rest
  omega

/-- Base-`b` digits: `c = j + q b` with `j < b`, and `q < n` when `c < n b`. -/
theorem exists_add_mul_of_lt_mul {b n c : Nat} (below : c < n * b) :
    ∃ q j, c = j + q * b ∧ j < b ∧ q < n := by
  have pos : 0 < b := by
    cases b with
    | zero => simp at below
    | succ b => exact Nat.succ_pos b
  refine ⟨c / b, c % b, ?_, Nat.mod_lt c pos, (Nat.div_lt_iff_lt_mul pos).mpr below⟩
  have := Nat.mod_add_div c b
  rw [Nat.mul_comm b] at this; omega

end Nat
