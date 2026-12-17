import Mathematics.Analysis.Fourier.ZMod.Limit
import Research.Erdos.P0336.RegionBasis

/-!
# Real lifts of a basis from a thin character

`exists_thin_character` yields `θ` on the unit circle with `‖b θ‖ ≤ ε` for every
`b ∈ B = A - a₀`, where `a₀ = min A`. This file turns it into the lifts that
`RegionBasis` consumes.

* `liftOf θ a₀ a = a θ - round ((a - a₀) θ)`. It has the form `a θ + j` with `j ∈ ℤ`
  (`liftOf_eq`). For `a ∈ A` it lies within `ε` of `a₀ θ` (`liftOf_mem`), so the lifts of
  `A` fill an interval of width `2ε`.
* `exists_lt_of_coversExactly`: if `A` covers every large integer with exactly `k`
  summands and `θ` is not an integer, then any lifts `y a ≡ a θ (mod 1)` take two distinct
  values on `A`. Otherwise all lifts equal some `c`. Then `n θ ≡ k c ≡ (n + 1) θ (mod 1)`,
  so `θ` is an integer.
-/

open Erdos336 ZModFourier

namespace Erdos336Real

/-- The lift of `a` relative to the base point `a₀`. -/
noncomputable def liftOf (θ : ℝ) (a₀ a : ℕ) : ℝ := a * θ - round (((a : ℝ) - a₀) * θ)

theorem liftOf_eq (θ : ℝ) (a₀ a : ℕ) : ∃ j : ℤ, liftOf θ a₀ a = a * θ + j :=
  ⟨-round (((a : ℝ) - a₀) * θ), by rw [liftOf]; push_cast; ring⟩

/-- A thin character puts the lifts of `A` within `ε` of `a₀ θ`. -/
theorem liftOf_mem {A : BasisSet} {θ ε : ℝ} {a₀ : ℕ} (hmin : ∀ a, A a → a₀ ≤ a)
    (near : ∀ b, A (a₀ + b) → ‖b • (θ : UnitAddCircle)‖ ≤ ε) {a : ℕ} (ha : A a) :
    a₀ * θ - ε ≤ liftOf θ a₀ a ∧ liftOf θ a₀ a ≤ a₀ * θ + ε := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (hmin a ha)
  have bound := near b ha
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, UnitAddCircle.norm_eq] at bound
  have shift : ((a₀ + b : ℕ) : ℝ) - a₀ = b := by push_cast; ring
  rw [liftOf, shift]
  have := abs_le.1 bound
  push_cast
  constructor <;> linarith [this.1, this.2]

/-- **Distinct values from finite exact order.** Lifts `y a ≡ a θ (mod 1)` of a set that
covers every large integer with exactly `k` summands take two distinct values on `A`,
unless `θ` is an integer. -/
theorem exists_lt_of_coversExactly {A : BasisSet} {k : ℕ} (covers : CoversExactly A k)
    {θ : ℝ} {y : ℕ → ℝ} (lift : ∀ a, A a → ∃ j : ℤ, y a = a * θ + j)
    (notInt : ∀ m : ℤ, θ ≠ m) : ∃ u v, A u ∧ A v ∧ y u < y v := by
  by_contra! allEq
  obtain ⟨N₀, cover⟩ := covers
  obtain ⟨xs, length, sum, members⟩ := cover (N₀ + 1) (by omega)
  obtain ⟨xs', length', sum', members'⟩ := cover (N₀ + 2) (by omega)
  -- `xs` is nonempty because its sum is positive; its first member fixes the common lift.
  obtain ⟨u, hu⟩ : ∃ u, u ∈ xs := by
    cases xs with
    | nil => simp at sum
    | cons x _ => exact ⟨x, List.mem_cons_self⟩
  have const : ∀ a, A a → y a = y u := fun a ha ↦
    le_antisymm (allEq u a (members u hu) ha) (allEq a u ha (members u hu))
  have lift' : ∀ a, A a → ∃ j : ℤ, y a = a * θ + 0 + j * 1 := fun a ha ↦ by
    obtain ⟨j, hj⟩ := lift a ha
    exact ⟨j, by rw [hj]; ring⟩
  have arc : ∀ a, A a → y u ≤ y a ∧ y a ≤ y u + 0 := fun a ha ↦ by
    rw [const a ha]; constructor <;> linarith
  obtain ⟨J, lifted, low, high⟩ := liftedSum members lift' arc
  obtain ⟨J', lifted', low', high'⟩ := liftedSum members' lift' arc
  rw [sum] at lifted
  rw [length] at lifted low high
  rw [sum'] at lifted'
  rw [length'] at lifted' low' high'
  push_cast at lifted lifted'
  -- Both lifted sums equal `k y u`, so `θ = J - J'`.
  apply notInt (J - J')
  push_cast
  linarith

end Erdos336Real
