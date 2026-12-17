import Research.Erdos.P0336.LeastOrder

/-! Periodic bases with two residue classes.

`twoResidue m d` holds the positive integers congruent to `1` or `1 + d`
modulo `m`. A sum of `t` of them with `y` from the second class is congruent
to `t + y * d`, and every large integer in such a class is reachable. So both
orders reduce to arithmetic in `ℤ/m`:

* variable order: every residue is `t + y * d` with `y ≤ t ≤ r`, `0 < t`;
* exact order: if `d` is invertible modulo `m`, it is exactly `m - 1`.

This reduction appears in Erdős and Graham's analysis of bases with an exact
order (Acta Arith. 37 (1980), 201–207). -/

namespace Erdos336

/-- Positive integers congruent to `1` or `1 + d` modulo `m`. -/
def twoResidue (m d : Nat) : BasisSet :=
  fun n => 0 < n ∧ (n % m = 1 % m ∨ n % m = (1 + d) % m)

/-- `t` summands, `y ≤ t` of them from the second class, reach residue `c`. -/
def Reaches (m d t c : Nat) : Prop :=
  ∃ y ≤ t, (t + y * d) % m = c

/-- Between one and `r` summands reach every residue. -/
def CoversResidues (m d r : Nat) : Prop :=
  ∀ c < m, ∃ t ≤ r, 0 < t ∧ Reaches m d t c

variable {A : BasisSet} {m d e k n r t y : Nat}

theorem add_mod_congr {a b a' b' : Nat} (ha : a % m = a' % m) (hb : b % m = b' % m) :
    (a + b) % m = (a' + b') % m := by
  rw [Nat.add_mod, ha, hb, ← Nat.add_mod]

/-! ## Representations and residues -/

theorem Represents.cons {x : Nat} (member : A x) (rep : Represents A k n) :
    Represents A (k + 1) (x + n) := by
  obtain ⟨xs, length, sum, members⟩ := rep
  refine ⟨x :: xs, by simp [length], by simp [sum], ?_⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl | h
  · exact member
  · exact members z h

/-- Invariant: a list of members has `y ≤ length` second-class entries. -/
theorem twoResidue_sum :
    ∀ xs : List Nat, (∀ x ∈ xs, twoResidue m d x) →
      ∃ y ≤ xs.length, (xs.length + y * d) % m = xs.sum % m
  | [], _ => ⟨0, Nat.le_refl 0, by simp⟩
  | x :: xs, members => by
    have tail : ∀ z ∈ xs, twoResidue m d z :=
      fun z hz => members z (List.mem_cons_of_mem x hz)
    obtain ⟨y, bound, sum⟩ := twoResidue_sum xs tail
    simp only [List.length_cons, List.sum_cons]
    rcases (members x List.mem_cons_self).2 with first | second
    · refine ⟨y, by omega, ?_⟩
      have shape : xs.length + 1 + y * d = 1 + (xs.length + y * d) := by omega
      rw [shape]
      exact add_mod_congr first.symm sum
    · refine ⟨y + 1, by omega, ?_⟩
      have shape : xs.length + 1 + (y + 1) * d = (1 + d) + (xs.length + y * d) := by
        rw [Nat.add_mul]; omega
      rw [shape]
      exact add_mod_congr second.symm sum

/-- The smallest sum: `y` copies of `1 + d` and `t - y` ones. -/
theorem twoResidue_base : ∀ t y, y ≤ t → Represents (twoResidue m d) t (t + y * d)
  | 0, 0, _ => ⟨[], rfl, by simp, by simp⟩
  | 0, _ + 1, bound => absurd bound (by omega)
  | t + 1, 0, _ => by
    have rep := (twoResidue_base t 0 (Nat.zero_le t)).cons (x := 1)
      (A := twoResidue m d) ⟨Nat.one_pos, Or.inl rfl⟩
    simpa [Nat.add_comm] using rep
  | t + 1, y + 1, bound => by
    have rep := (twoResidue_base t y (by omega)).cons (x := 1 + d)
      (A := twoResidue m d) ⟨by omega, Or.inr rfl⟩
    have shape : 1 + d + (t + y * d) = t + 1 + (y + 1) * d := by
      rw [Nat.add_mul]; omega
    rwa [shape] at rep

/-- Periodicity: adding `m` to the head summand keeps every invariant. -/
theorem twoResidue_shift (rep : Represents (twoResidue m d) k n) (pos : 0 < k) :
    ∀ w, Represents (twoResidue m d) k (n + m * w)
  | 0 => by simpa using rep
  | w + 1 => by
    obtain ⟨xs, length, sum, members⟩ := twoResidue_shift rep pos w
    match xs, members with
    | [], _ => simp at length; omega
    | x :: rest, members =>
      have head := members x List.mem_cons_self
      refine ⟨(x + m) :: rest, by simpa using length, ?_, ?_⟩
      · simp at sum ⊢; rw [Nat.mul_add]; omega
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | h
        · exact ⟨by have := head.1; omega, by simpa [Nat.add_mod_right] using head.2⟩
        · exact members z (List.mem_cons_of_mem x h)

/-- Any large enough integer in the class `t + y * d` is a sum of `t` members. -/
theorem twoResidue_represents (pos : 0 < t) (bound : y ≤ t) (large : t + y * d ≤ n)
    (cong : (t + y * d) % m = n % m) : Represents (twoResidue m d) t n := by
  have divides : (n - (t + y * d)) % m = 0 := Nat.sub_mod_eq_zero_of_mod_eq cong.symm
  have split := Nat.div_add_mod (n - (t + y * d)) m
  have shape : n = t + y * d + m * ((n - (t + y * d)) / m) := by omega
  rw [shape]
  exact twoResidue_shift (twoResidue_base t y bound) pos _

/-! ## Variable order -/

theorem orderAtMost_of_covers (modulus : 0 < m) (cover : CoversResidues m d r) :
    OrderAtMost (twoResidue m d) r := by
  refine ⟨r + r * d, fun n large => ?_⟩
  obtain ⟨t, bound, pos, y, below, reach⟩ := cover (n % m) (Nat.mod_lt n modulus)
  have scaled : y * d ≤ r * d := Nat.mul_le_mul_right d (Nat.le_trans below bound)
  have rep := twoResidue_represents pos below (by omega) reach
  exact ⟨t, bound, rep⟩

/-- One residue that no `t ∈ [1, r]` reaches rules out variable order `r`. -/
theorem not_orderAtMost_of_miss {c : Nat} (below : c < m)
    (miss : ¬ ∃ t ≤ r, 0 < t ∧ Reaches m d t c) :
    ¬ OrderAtMost (twoResidue m d) r := by
  intro ⟨N, cover⟩
  have modulus : 0 < m := by omega
  have far : N + 1 ≤ m * (N + 1) := Nat.le_mul_of_pos_left (N + 1) modulus
  obtain ⟨k, bound, xs, length, sum, members⟩ := cover (c + m * (N + 1)) (by omega)
  obtain ⟨y, few, reach⟩ := twoResidue_sum xs members
  have residue : (c + m * (N + 1)) % m = c := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt below]
  rw [sum, residue, length] at reach
  match k, xs with
  | 0, [] => simp at sum; omega
  | k + 1, _ => exact miss ⟨k + 1, bound, Nat.succ_pos k, y, by omega, reach⟩

/-! ## Exact order -/

/-- Multiplying by `d` is injective when `d` has an inverse. -/
theorem mod_zero_of_mul (inverse : d * e % m = 1) {w : Nat} (zero : w * d % m = 0) :
    w % m = 0 := by
  have unit : w * (d * e) % m = w % m := by
    rw [Nat.mul_mod, inverse, Nat.mul_one, Nat.mod_mod]
  rw [← unit, ← Nat.mul_assoc, ← Nat.mod_mul_mod, zero, Nat.zero_mul, Nat.zero_mod]

/-- With `m - 1` summands, choosing `y ≡ (n + 1) e` reaches residue `n`. -/
theorem coversExactly_of_inverse (two : 2 ≤ m) (inverse : d * e % m = 1) :
    CoversExactly (twoResidue m d) (m - 1) := by
  refine ⟨(m - 1) + (m - 1) * d, fun n large => ?_⟩
  let y := (n + 1) * e % m
  have below : y ≤ m - 1 := by have := Nat.mod_lt ((n + 1) * e) (by omega : 0 < m); omega
  have step : y * d % m = (n + 1) % m := by
    show (n + 1) * e % m * d % m = (n + 1) % m
    rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm e, Nat.mul_mod, inverse, Nat.mul_one,
      Nat.mod_mod]
  have reach : (m - 1 + y * d) % m = n % m := by
    rw [add_mod_congr rfl step, show m - 1 + (n + 1) = n + m by omega, Nat.add_mod_right]
  have scaled : y * d ≤ (m - 1) * d := Nat.mul_le_mul_right d below
  exact twoResidue_represents (by omega) below (by omega) reach

/-- With `j < m - 1` summands, `j + (j + 1) d` is missed: reaching it with
`y ≤ j` would make `(j + 1 - y) d ≡ 0` with `0 < j + 1 - y < m`. -/
theorem not_coversExactly_of_inverse (two : 2 ≤ m) (inverse : d * e % m = 1)
    {j : Nat} (short : j < m - 1) : ¬ CoversExactly (twoResidue m d) j := by
  intro ⟨N, cover⟩
  let c := (j + (j + 1) * d) % m
  have modulus : 0 < m := by omega
  have far : N + 1 ≤ m * (N + 1) := Nat.le_mul_of_pos_left (N + 1) modulus
  obtain ⟨xs, length, sum, members⟩ := cover (c + m * (N + 1)) (by omega)
  obtain ⟨y, few, reach⟩ := twoResidue_sum xs members
  have residue : (c + m * (N + 1)) % m = c := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
  rw [sum, residue, length] at reach
  -- Invariant: `0 < w < m`, so `w` is not a multiple of `m`.
  let w := j + 1 - y
  have split : j + (j + 1) * d = (j + y * d) + w * d := by
    rw [show j + 1 = y + w by omega, Nat.add_mul]; omega
  have same : (j + y * d + w * d) % m = (j + y * d) % m := by rw [← split, reach]
  have zero : w * d % m = 0 := by
    simpa using Nat.sub_mod_eq_zero_of_mod_eq same
  have bounded : w % m = w := Nat.mod_eq_of_lt (by omega)
  have := mod_zero_of_mul inverse zero
  omega

end Erdos336
