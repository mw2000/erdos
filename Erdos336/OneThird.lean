import Erdos336.TwoResidue

/-! A one-third family of periodic witnesses.

For `s ≥ 1` let `r = 3s + 1` and `m = 3s² + 6s + 2`, so `3m = r(r + 4) + 1`.
The basis `twoResidue m r`, the positive integers congruent to `1` or `r + 1`
modulo `m`, has least variable order exactly `r` and exact order
`m - 1 = 3s² + 6s + 1`. Hence `h(r) ≥ (r² - 6) / 3` for every `r ≥ 4`, which
is the lower half of the conjectured limit `h(r) / r² → 1/3`.

The constant `1/3` is Grekos's lower bound (1988); this family was found by
a computer search over two-residue bases and proved here independently of
his construction. For `s = 1` it gives `h(4) ≥ 10`, Plagne's lower bound
(2004). Small searches suggest two-residue bases cannot beat `r²/3 + O(r)`:
lattice translates of a triangle cover the plane with density at least `3/2`
(Fáry, 1950). -/

namespace Erdos336

/-- The modulus: `3m = r (r + 4) + 1` for `r = 3s + 1`. -/
def oneThirdModulus (s : Nat) : Nat := 3 * (s * s) + 6 * s + 2

/-- The witness basis: residues `1` and `r + 1` modulo `oneThirdModulus s`. -/
def oneThirdBasis (s : Nat) : BasisSet := twoResidue (oneThirdModulus s) (3 * s + 1)

variable {s : Nat}

/-- Base-`b` digits are unique. -/
theorem digits_eq {b t y t' y' : Nat} (low : t < b) (low' : t' < b)
    (same : t + y * b = t' + y' * b) : t = t' ∧ y = y' := by
  have pos : 0 < b := by omega
  have digit := congrArg (· % b) same
  have rest := congrArg (· / b) same
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt low, Nat.mod_eq_of_lt low'] at digit
  simp only [Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt low, Nat.div_eq_of_lt low'] at rest
  omega

/-- Base-`b` digits: `c = j + q b` with `j < b`, and `q < n` when `c < n b`. -/
theorem exists_digits {b n c : Nat} (below : c < n * b) :
    ∃ q j, c = j + q * b ∧ j < b ∧ q < n := by
  have pos : 0 < b := by
    cases b with
    | zero => simp at below
    | succ b => exact Nat.succ_pos b
  refine ⟨c / b, c % b, ?_, Nat.mod_lt c pos, (Nat.div_lt_iff_lt_mul pos).mpr below⟩
  have := Nat.mod_add_div c b
  rw [Nat.mul_comm b] at this; omega

/-- Covering for `d = r` and `m = (s + 1) r + 2s + 1` whenever `r ≥ 3s + 1`.
Write `c = j + q r`. Either `(t, y) = (j, q)` or `(r, q - 1)` reaches `c`
directly, or `(j + 2s + 1, q + s + 1)` reaches `c + m`. -/
theorem quotient_covers {r m : Nat} (pos : 1 ≤ s) (wide : 3 * s + 1 ≤ r)
    (modulus : m = (s + 1) * r + (2 * s + 1)) : CoversResidues m r r := by
  intro c below
  have room : m < (s + 2) * r := by rw [modulus, Nat.add_mul (s + 1) 1]; omega
  obtain ⟨q, j, digits, low, top⟩ := exists_digits (Nat.lt_trans below room)
  have direct : c % m = c := Nat.mod_eq_of_lt below
  by_cases straight : 0 < j ∧ q ≤ j
  · exact ⟨j, by omega, straight.1, q, straight.2, by rw [← digits]; exact direct⟩
  by_cases carry : j = 0 ∧ 0 < q
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    refine ⟨r, Nat.le_refl r, by omega, p, by omega, ?_⟩
    have shape : r + p * r = c := by rw [digits, carry.1, Nat.add_mul, Nat.one_mul]; omega
    rw [shape]; exact direct
  · -- Invariant here: `j ≤ s` and `q ≤ j + s`, so `y ≤ t ≤ r`.
    refine ⟨j + 2 * s + 1, by omega, by omega, q + s + 1, by omega, ?_⟩
    have shape : j + 2 * s + 1 + (q + s + 1) * r = c + m := by
      rw [digits, modulus, show q + s + 1 = q + (s + 1) by omega, Nat.add_mul]; omega
    rw [shape, Nat.add_mod_right]; exact direct

theorem oneThird_covers (pos : 1 ≤ s) :
    CoversResidues (oneThirdModulus s) (3 * s + 1) (3 * s + 1) :=
  quotient_covers pos (Nat.le_refl _) (by unfold oneThirdModulus; grind)

/-- `c = s + (s + 1) r` needs all `r` summands. Its lifts below `3m` are
`c = s + (s + 1) r`, whose digit `s` is below its quotient, and
`c + m = (2s + 3) r`, whose digit is zero. -/
theorem oneThird_miss :
    ¬ ∃ t ≤ 3 * s, 0 < t ∧
      Reaches (oneThirdModulus s) (3 * s + 1) t (s + (s + 1) * (3 * s + 1)) := by
  intro ⟨t, bound, pos, y, few, reach⟩
  let m := oneThirdModulus s
  have modulus : m = 3 * (s * s) + 6 * s + 2 := rfl
  have scaled : y * (3 * s + 1) ≤ 3 * s * (3 * s + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_trans few bound)
  have small : t + y * (3 * s + 1) ≤ 9 * (s * s) + 6 * s := by grind
  have quotient := Nat.div_add_mod (t + y * (3 * s + 1)) m
  rw [reach] at quotient
  have lifts : (t + y * (3 * s + 1)) / m < 3 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; grind
  generalize (t + y * (3 * s + 1)) / m = k at quotient lifts
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · have lift : t + y * (3 * s + 1) = s + (s + 1) * (3 * s + 1) := by omega
    have := digits_eq (by omega) (by omega) lift
    omega
  · have shape : m * 1 + (s + (s + 1) * (3 * s + 1)) = 0 + (2 * s + 3) * (3 * s + 1) := by
      rw [modulus]; grind
    have lift : t + y * (3 * s + 1) = 0 + (2 * s + 3) * (3 * s + 1) := by omega
    have := digits_eq (by omega) (by omega) lift
    omega
  · -- `2m + c` exceeds every value `t + y r` with `t ≤ 3s`.
    grind

/-- `r` is invertible modulo `m`: `r (m - r - 4) = 1 + (3s - 2) m`. -/
theorem oneThird_inverse (pos : 1 ≤ s) :
    (3 * s + 1) * (3 * (s * s) + 3 * s - 3) % oneThirdModulus s = 1 := by
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
  have identity : (3 * (u + 1) + 1) * (3 * ((u + 1) * (u + 1)) + 3 * (u + 1) - 3)
      = 1 + oneThirdModulus (u + 1) * (3 * u + 1) := by
    unfold oneThirdModulus; grind
  rw [identity, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by unfold oneThirdModulus; omega)

/-- **First milestone.** Least variable order `3s + 1`, exact order `3s² + 6s + 1`. -/
theorem attainableLeast_oneThird (pos : 1 ≤ s) :
    AttainableLeast (3 * s + 1) (3 * (s * s) + 6 * s + 1) := by
  have two : 2 ≤ oneThirdModulus s := by unfold oneThirdModulus; omega
  have pred : oneThirdModulus s - 1 = 3 * (s * s) + 6 * s + 1 := by unfold oneThirdModulus; omega
  have missBelow : s + (s + 1) * (3 * s + 1) < oneThirdModulus s := by
    unfold oneThirdModulus; grind
  refine ⟨oneThirdBasis s, ⟨orderAtMost_of_covers (by omega) (oneThird_covers pos), ?_⟩, ?_⟩
  · intro j short order
    exact not_orderAtMost_of_miss missBelow oneThird_miss (order.mono (by omega))
  · rw [← pred]
    exact ⟨coversExactly_of_inverse two (oneThird_inverse pos),
      fun j short => not_coversExactly_of_inverse two (oneThird_inverse pos) short⟩

/-- Every `r ≥ 4` attains an exact order `k` with `r² ≤ 3k + 6`. -/
theorem attainable_oneThird {r : Nat} (big : 4 ≤ r) : ∃ k, Attainable r k ∧ r * r ≤ 3 * k + 6 := by
  let s := (r - 1) / 3
  have pos : 1 ≤ s := by omega
  have fits : 3 * s + 1 ≤ r := by omega
  have close : r ≤ 3 * s + 3 := by omega
  refine ⟨3 * (s * s) + 6 * s + 1, ?_, ?_⟩
  · exact attainable_iff_least.mpr ⟨3 * s + 1, fits, attainableLeast_oneThird pos⟩
  · have square : r * r ≤ (3 * s + 3) * (3 * s + 3) := Nat.mul_le_mul close close
    grind

/-- Any attained maximum satisfies `r² ≤ 3 h(r) + 6` from `r = 4` on. -/
theorem Extremal.oneThird_le {h : Nat → Nat} (extremal : Extremal h) {r : Nat} (big : 4 ≤ r) :
    r * r ≤ 3 * h r + 6 := by
  obtain ⟨k, attainable, bound⟩ := attainable_oneThird big
  have := (extremal r (by omega)).2 k attainable
  omega

/-- The lower half of `TendsToOneThird`: eventually `h(r)/r² > 1/3 - 1/d`. -/
theorem Extremal.eventually_above {h : Nat → Nat} (extremal : Extremal h) :
    ∀ d : Nat, 0 < d → ∃ N : Nat, ∀ r ≥ N, 2 ≤ r →
      d * r ^ 2 < d * (3 * h r) + 3 * r ^ 2 := by
  intro d _
  refine ⟨2 * d + 4, fun r large _ => ?_⟩
  have lower := extremal.oneThird_le (r := r) (by omega)
  have scaled : d * (r * r) ≤ d * (3 * h r + 6) := Nat.mul_le_mul_left d lower
  have square : r ≤ r * r := Nat.le_mul_self r
  rw [Nat.pow_two, Nat.mul_add] at *
  omega

end Erdos336
