import Research.Erdos.P0336.PrefixZero

/-!
# Bad residues miss `4 S_t`

§4 of `Research/Erdos/P0336/upper-bound.md` picks a large `n ∉ KB` and a modulus `h ∈ rB` with
`4h ≤ n ≤ 5h`. If `n ≡ s₁ + s₂ + s₃ + s₄ (mod h)` with `sᵢ ∈ S_t`, then the representatives
`pᵢ = sᵢ.val ∈ tB` satisfy `n = p₁ + p₂ + p₃ + p₄ + j h` with `1 ≤ j ≤ 5`, because
`0 ≤ ∑ pᵢ < 4h ≤ n ≤ 5h`. That puts `n` in `4tB + 5rB ⊆ KB`, a contradiction.

* `natCast_not_mem_four_prefixSet`: the residue argument, for any sets `T` and `W` such that
  every such sum lies in `W`.
* `four_add_mul_mem_nsmul`: the sumset arithmetic, `4 tB + j rB ⊆ KB` when `0 ∈ B`, `j ≤ 5`
  and `4t + 5r ≤ K`.
* `exists_mem_between`: a set meeting every window `[m, m + L)` with `m ≥ L` has an element
  `h` with `4h ≤ n ≤ 5h` once `n ≥ 20 L`. The note applies it to `rB`, whose gaps are bounded.
-/

open Finset
open scoped Pointwise

namespace Erdos336Real

variable {h : ℕ} [NeZero h]

/-- **A bad residue misses `4S`.** -/
theorem natCast_not_mem_four_prefixSet {T W : Set ℕ} {n : ℕ} (hn4 : 4 * h ≤ n)
    (hn5 : n ≤ 5 * h)
    (hW : ∀ p₁ ∈ T, ∀ p₂ ∈ T, ∀ p₃ ∈ T, ∀ p₄ ∈ T, ∀ j, 1 ≤ j → j ≤ 5 →
      p₁ + p₂ + p₃ + p₄ + j * h ∈ W)
    (hnW : n ∉ W) :
    (n : ZMod h) ∉ prefixSet T h + prefixSet T h + (prefixSet T h + prefixSet T h) := by
  intro hmem
  obtain ⟨a, ha, b, hb, hab⟩ := mem_add.1 hmem
  obtain ⟨s₁, h₁, s₂, h₂, rfl⟩ := mem_add.1 ha
  obtain ⟨s₃, h₃, s₄, h₄, rfl⟩ := mem_add.1 hb
  rw [mem_prefixSet] at h₁ h₂ h₃ h₄
  set p := s₁.val + s₂.val + s₃.val + s₄.val
  have hp : p < 4 * h := by
    have := s₁.val_lt; have := s₂.val_lt; have := s₃.val_lt; have := s₄.val_lt
    omega
  -- `n ≡ p (mod h)`, so `n = p + j h` with `1 ≤ j ≤ 5`.
  have hmod : p % h = n % h := by
    rw [← ZMod.natCast_eq_natCast_iff', ← hab]
    simp [p, add_assoc]
  obtain ⟨j, hj⟩ : h ∣ n - p := (Nat.modEq_iff_dvd' (by omega)).1 hmod
  have hh : 0 < h := Nat.pos_of_ne_zero (NeZero.ne h)
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · omega
    · exact hj0
  have hj5 : j ≤ 5 := by
    by_contra! big
    have : h * 6 ≤ h * j := Nat.mul_le_mul_left h big
    omega
  have hn : n = p + j * h := by rw [mul_comm]; omega
  exact hnW (hn ▸ hW _ h₁ _ h₂ _ h₃ _ h₄ j hj1 hj5)

omit [NeZero h] in
/-- **The sumset arithmetic.** With `0 ∈ B` and `4t + 5r ≤ K`, four elements of `tB` and
`j ≤ 5` copies of `h ∈ rB` sum into `KB`. -/
theorem four_add_mul_mem_nsmul {B : Set ℕ} (h0 : 0 ∈ B) {t r K : ℕ} (hK : 4 * t + 5 * r ≤ K)
    (hh : h ∈ r • B) :
    ∀ p₁ ∈ t • B, ∀ p₂ ∈ t • B, ∀ p₃ ∈ t • B, ∀ p₄ ∈ t • B, ∀ j, 1 ≤ j → j ≤ 5 →
      p₁ + p₂ + p₃ + p₄ + j * h ∈ K • B := by
  intro p₁ h₁ p₂ h₂ p₃ h₃ p₄ h₄ j _ hj
  have four : p₁ + p₂ + p₃ + p₄ ∈ (t + t + t + t) • B := by
    simp only [add_nsmul]
    exact Set.add_mem_add (Set.add_mem_add (Set.add_mem_add h₁ h₂) h₃) h₄
  have copies : j * h ∈ (j * r) • B := by
    rw [mul_nsmul', ← smul_eq_mul]
    exact Set.nsmul_mem_nsmul hh
  have total := Set.add_mem_add four copies
  rw [← add_nsmul] at total
  have : j * r ≤ 5 * r := Nat.mul_le_mul_right r hj
  exact nsmul_subset_nsmul h0 (by omega) total

/-- **Choosing the modulus.** A set meeting every window `[m, m + L)` with `m ≥ L` contains
some `h` with `4h ≤ n ≤ 5h`, once `n ≥ 20 L`. -/
theorem exists_mem_between {Q : Set ℕ} {L n : ℕ}
    (hQ : ∀ m, L ≤ m → ∃ q ∈ Q, m ≤ q ∧ q < m + L) (hn : 20 * L ≤ n) :
    ∃ q ∈ Q, 4 * q ≤ n ∧ n ≤ 5 * q := by
  obtain ⟨q, hq, lo, hi⟩ := hQ ((n + 4) / 5) (by omega)
  exact ⟨q, hq, by omega, by omega⟩

end Erdos336Real
