import Research.Erdos.P0336.OneThird
import Research.Erdos.P0336.SmallCases

/-! Periodic witnesses for every least variable order `r ≥ 2`.

`OneThird.lean` covers `r = 3s + 1`. Here two more two-residue families
cover the other classes modulo `3`; each was found by computer search.

* `r = 3s + 2`: `d = r`, `m = 3s² + 7s + 3 = (s + 1) r + 2s + 1`, and
  `r (r + 3) = 3m + 1`. The shape matches the `3s + 1` family, so the same
  covering works; exact order `m - 1` is a little below the search optimum
  `(r² + 4r)/3`, which needs a less regular `d ≡ -(r + 2)`.
* `r = 3s`: `d = r + 2`, `m = 3s² + 4s + 1`, and `d² = 3m + 1`. Exact order
  `m - 1 = (r² + 4r)/3` matches the search optimum.

Together with `h(2) ≥ 4`, every `r ≥ 2` is the least variable order of a
basis with exact order `k` where `r² + 3r ≤ 3k + 4`. -/

namespace Erdos336

variable {s : Nat}

/-! ## `r = 3s + 2` -/

def twoModulus (s : Nat) : Nat := 3 * (s * s) + 7 * s + 3

/-- `(s + 1) r` needs all `r` summands: every sum of fewer has a nonzero
last digit. Its lifts below `3m` are `0 + (s + 1) r` and
`(2s + 1) + (2s + 2) r`, whose digit is below its quotient. -/
theorem two_miss :
    ¬ ∃ t ≤ 3 * s + 1, 0 < t ∧ Reaches (twoModulus s) (3 * s + 2) t ((s + 1) * (3 * s + 2)) := by
  intro ⟨t, bound, pos, y, few, reach⟩
  let m := twoModulus s
  have modulus : m = 3 * (s * s) + 7 * s + 3 := rfl
  have scaled : y * (3 * s + 2) ≤ (3 * s + 1) * (3 * s + 2) :=
    Nat.mul_le_mul_right _ (Nat.le_trans few bound)
  have small : t + y * (3 * s + 2) ≤ 9 * (s * s) + 12 * s + 3 := by grind
  have quotient := Nat.div_add_mod (t + y * (3 * s + 2)) m
  rw [reach] at quotient
  have lifts : (t + y * (3 * s + 2)) / m < 3 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; grind
  generalize (t + y * (3 * s + 2)) / m = k at quotient lifts
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · have lift : t + y * (3 * s + 2) = 0 + (s + 1) * (3 * s + 2) := by omega
    have := Nat.add_mul_inj_of_lt (by omega) (by omega) lift
    omega
  · have shape : m * 1 + (s + 1) * (3 * s + 2) = (2 * s + 1) + (2 * s + 2) * (3 * s + 2) := by
      rw [modulus]; grind
    have lift : t + y * (3 * s + 2) = (2 * s + 1) + (2 * s + 2) * (3 * s + 2) := by omega
    have := Nat.add_mul_inj_of_lt (by omega) (by omega) lift
    omega
  · -- `2m + c` exceeds every value `t + y r` with `t ≤ 3s + 1`.
    grind

theorem two_inverse : (3 * s + 2) * (3 * s + 5) % twoModulus s = 1 := by
  have identity : (3 * s + 2) * (3 * s + 5) = 1 + twoModulus s * 3 := by
    unfold twoModulus; grind
  rw [identity, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by unfold twoModulus; omega)

/-- Least variable order `3s + 2`, exact order `3s² + 7s + 2`. -/
theorem attainableLeast_two (pos : 1 ≤ s) :
    AttainableLeast (3 * s + 2) (3 * (s * s) + 7 * s + 2) := by
  have two : 2 ≤ twoModulus s := by unfold twoModulus; omega
  have pred : twoModulus s - 1 = 3 * (s * s) + 7 * s + 2 := by unfold twoModulus; omega
  have missBelow : (s + 1) * (3 * s + 2) < twoModulus s := by unfold twoModulus; grind
  have cover : CoversResidues (twoModulus s) (3 * s + 2) (3 * s + 2) :=
    quotient_covers pos (by omega) (by unfold twoModulus; grind)
  refine ⟨twoResidue (twoModulus s) (3 * s + 2), ⟨orderAtMost_of_covers (by omega) cover, ?_⟩, ?_⟩
  · intro j short order
    exact not_orderAtMost_of_miss missBelow two_miss (order.mono (by omega))
  · rw [← pred]
    exact ⟨coversExactly_of_inverse two two_inverse,
      fun _ short => not_coversExactly_of_inverse two two_inverse short⟩

/-! ## `r = 3s` -/

def zeroModulus (s : Nat) : Nat := 3 * (s * s) + 4 * s + 1

/-- Covering in base `D = r + 2`, where digits up to `r = D - 2` are usable.
Write `c = j + q D`. Either `(j, q)` reaches `c` directly, or `c + m` is
reached by `(2s, q + s + 1)` when `j = D - 1` and by `(j + 2s + 1, q + s)`
otherwise. -/
theorem zero_covers (pos : 1 ≤ s) :
    CoversResidues (zeroModulus s) (3 * s + 2) (3 * s) := by
  intro c below
  let m := zeroModulus s
  have modulus : m = s * (3 * s + 2) + (2 * s + 1) := by
    show zeroModulus s = _; unfold zeroModulus; grind
  have room : m < (s + 1) * (3 * s + 2) := by rw [modulus, Nat.add_mul s 1]; omega
  obtain ⟨q, j, digits, low, top⟩ := Nat.exists_add_mul_of_lt_mul (Nat.lt_trans below room)
  have direct : c % m = c := Nat.mod_eq_of_lt below
  have lifted : (c + m) % m = c := by rw [Nat.add_mod_right]; exact direct
  by_cases straight : 0 < j ∧ q ≤ j ∧ j ≤ 3 * s
  · exact ⟨j, straight.2.2, straight.1, q, straight.2.1, by rw [← digits]; exact direct⟩
  by_cases top_digit : j = 3 * s + 1
  · -- Invariant: `c < m` forces `q < s`, so `y = q + s + 1 ≤ 2s = t`.
    have early : q < s := by
      have : q * (3 * s + 2) < s * (3 * s + 2) := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    refine ⟨2 * s, by omega, by omega, q + s + 1, by omega, ?_⟩
    have shape : 2 * s + (q + s + 1) * (3 * s + 2) = c + m := by
      rw [digits, modulus, top_digit, show q + s + 1 = q + s + 1 * 1 by omega,
        Nat.add_mul, Nat.add_mul]
      omega
    rw [shape]; exact lifted
  · -- Invariant: `j = 0` or `j < q ≤ s`, so `j < s` and `y = q + s ≤ t ≤ 3s`.
    refine ⟨j + 2 * s + 1, by omega, by omega, q + s, by omega, ?_⟩
    have shape : j + 2 * s + 1 + (q + s) * (3 * s + 2) = c + m := by
      rw [digits, modulus, Nat.add_mul]; omega
    rw [shape]; exact lifted

/-- `c = (s - 1) + s D` needs all `r` summands. Its lifts below `3m` are
`c`, whose digit `s - 1` is below its quotient `s`, and
`c + m = 3s + 2s D`, whose digit `3s` exceeds `r - 1`. -/
theorem zero_miss (pos : 1 ≤ s) :
    ¬ ∃ t ≤ 3 * s - 1, 0 < t ∧
      Reaches (zeroModulus s) (3 * s + 2) t ((s - 1) + s * (3 * s + 2)) := by
  intro ⟨t, bound, tpos, y, few, reach⟩
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
  let m := zeroModulus (u + 1)
  have modulus : m = 3 * ((u + 1) * (u + 1)) + 4 * (u + 1) + 1 := rfl
  have scaled : y * (3 * (u + 1) + 2) ≤ (3 * u + 2) * (3 * (u + 1) + 2) :=
    Nat.mul_le_mul_right _ (by omega)
  have small : t + y * (3 * (u + 1) + 2) ≤ 9 * (u * u) + 24 * u + 12 := by grind
  have quotient := Nat.div_add_mod (t + y * (3 * (u + 1) + 2)) m
  rw [reach] at quotient
  have lifts : (t + y * (3 * (u + 1) + 2)) / m < 3 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; grind
  generalize (t + y * (3 * (u + 1) + 2)) / m = k at quotient lifts
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · have lift : t + y * (3 * (u + 1) + 2) = u + (u + 1) * (3 * (u + 1) + 2) := by omega
    have := Nat.add_mul_inj_of_lt (by omega) (by omega) lift
    omega
  · have shape : m * 1 + (u + 1 - 1 + (u + 1) * (3 * (u + 1) + 2))
        = (3 * u + 3) + (2 * u + 2) * (3 * (u + 1) + 2) := by
      rw [modulus]; grind
    have lift : t + y * (3 * (u + 1) + 2) = (3 * u + 3) + (2 * u + 2) * (3 * (u + 1) + 2) := by
      omega
    have := Nat.add_mul_inj_of_lt (by omega) (by omega) lift
    omega
  · -- `2m + c` exceeds every value `t + y D` with `t ≤ 3s - 1`.
    grind

theorem zero_inverse (pos : 1 ≤ s) : (3 * s + 2) * (3 * s + 2) % zeroModulus s = 1 := by
  have identity : (3 * s + 2) * (3 * s + 2) = 1 + zeroModulus s * 3 := by
    unfold zeroModulus; grind
  rw [identity, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by unfold zeroModulus; omega)

/-- Least variable order `3s`, exact order `3s² + 4s`. -/
theorem attainableLeast_zero (pos : 1 ≤ s) :
    AttainableLeast (3 * s) (3 * (s * s) + 4 * s) := by
  have two : 2 ≤ zeroModulus s := by unfold zeroModulus; omega
  have pred : zeroModulus s - 1 = 3 * (s * s) + 4 * s := by unfold zeroModulus; omega
  have missBelow : (s - 1) + s * (3 * s + 2) < zeroModulus s := by
    have : s * (3 * s + 2) = 3 * (s * s) + 2 * s := by grind
    unfold zeroModulus; omega
  refine ⟨twoResidue (zeroModulus s) (3 * s + 2),
    ⟨orderAtMost_of_covers (by omega) (zero_covers pos), ?_⟩, ?_⟩
  · intro j short order
    exact not_orderAtMost_of_miss missBelow (zero_miss pos) (order.mono (by omega))
  · rw [← pred]
    exact ⟨coversExactly_of_inverse two (zero_inverse pos),
      fun _ short => not_coversExactly_of_inverse two (zero_inverse pos) short⟩

/-! ## Every order -/

/-- **Milestone.** Every `r ≥ 2` is the least variable order of a basis whose
exact order `k` satisfies `r² + 3r ≤ 3k + 4`. -/
theorem attainableLeast_every {r : Nat} (big : 2 ≤ r) :
    ∃ k, AttainableLeast r k ∧ r * r + 3 * r ≤ 3 * k + 4 := by
  obtain ⟨s, rfl | rfl | rfl⟩ : ∃ s, r = 3 * s ∨ r = 3 * s + 1 ∨ r = 3 * s + 2 :=
    ⟨r / 3, by omega⟩
  · exact ⟨_, attainableLeast_zero (by omega), by grind⟩
  · exact ⟨_, attainableLeast_oneThird (by omega), by grind⟩
  · by_cases zero : s = 0
    · subst zero; exact ⟨4, attainableLeast_two_four, by decide⟩
    · exact ⟨_, attainableLeast_two (by omega), by grind⟩

/-- Any attained maximum satisfies `r² + 3r ≤ 3 h(r) + 4` for every `r ≥ 2`. -/
theorem Extremal.every_le {h : Nat → Nat} (extremal : Extremal h) {r : Nat} (big : 2 ≤ r) :
    r * r + 3 * r ≤ 3 * h r + 4 := by
  obtain ⟨k, least, bound⟩ := attainableLeast_every big
  have := (extremal r big).2 k (attainable_iff_least.mpr ⟨r, Nat.le_refl r, least⟩)
  omega

end Erdos336
