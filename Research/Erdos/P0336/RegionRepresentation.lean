import Research.Erdos.P0336.RegionLift
import Mathlib.Tactic.LinearCombination

/-!
# From coset coverage to an exact-order bound

This is the final representation step of `Research/Erdos/P0336/upper-bound.md` §1. Fix lifts `y` of
a basis `A` in an arc `[γ_A, γ_A + w]`, members `u, v` with step `s = y v - y u > 0`, and
`p = (v - u, s)`. The density-growth lemma, applied in the quotient `L / ℤp`, says that
every lattice point of large height is a sum of `m` lifts plus a multiple of `p`. That
coverage is a hypothesis here (`CosetCovers`), stated only for the window
`m w ≤ z < m w + d` that the note uses. Constructing the quotient belongs to another module.

* `CosetCovers.coversExactly`: for a large `n`, pick the lattice point `(n, z)` with `z` in
  the window. Its representation `(n, z) = Σ (x - u, y x - y u) + j p` has
  `0 ≤ j < (2 m w + d)/s`, because the lifted sum lies in `[-m w, m w]`. So
  `n + T u` is a sum of `xs`, `j` copies of `v`, and copies of `u` that pad the length to
  `T = m + ⌊(2 m w + d)/s⌋`. `A` therefore covers every large integer with exactly `T`
  summands.
* `exactOrder_le_of_cosetCovers`: `D ≤ m + (2 m w + d)/s`.
* `exactOrder_le_note`: with `m = k r`, `r ≥ 2` and `(r - 1) w ≤ r s` (the near-extremal
  step), `D ≤ d/s + 5 k r + 1`, as in the note.
-/

namespace Erdos336

variable {A : BasisSet} {y : ℕ → ℝ} {u v : ℕ}

/-- **Eventual coset coverage (hypothesis).** Every point `(n, z)` of the lift lattice with
`n ≥ N₀` and `lo ≤ z < lo + d` is the lift of a sum of `m` members of `A`, taken relative to
`u`, plus `j` times `p = (v - u, y v - y u)` for some integer `j`. -/
def CosetCovers (A : BasisSet) (y : ℕ → ℝ) (u v m : ℕ) (N₀ : ℤ) (lo d : ℝ) : Prop :=
  ∀ n : ℤ, N₀ ≤ n → ∀ z : ℝ, liftLattice A y u n z → lo ≤ z → z < lo + d →
    ∃ xs : List ℕ, xs.length = m ∧ (∀ x ∈ xs, A x) ∧ ∃ j : ℤ,
      n = (xs.sum : ℤ) - m * u + j * ((v : ℤ) - u) ∧
      z = (xs.map y).sum - m * y u + j * (y v - y u)

/-- Lifts of members, taken relative to `u`, sum into `[-ℓ w, ℓ w]` for a list of length `ℓ`. -/
theorem liftSum_bounds {γA w : ℝ} (arc : ∀ a, A a → γA ≤ y a ∧ y a ≤ γA + w) (hu : A u)
    {xs : List ℕ} (members : ∀ x ∈ xs, A x) :
    -(xs.length * w) ≤ (xs.map y).sum - xs.length * y u ∧
      (xs.map y).sum - xs.length * y u ≤ xs.length * w := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨lo, hi⟩ := ih fun x hx => members x (List.mem_cons_of_mem a hx)
    obtain ⟨al, ah⟩ := arc a (members a List.mem_cons_self)
    obtain ⟨ul, uh⟩ := arc u hu
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    constructor <;> linarith

/-- **Representation.** Coset coverage in the window `[m w, m w + d)` makes `A` cover every
large integer with exactly `m + ⌊(2 m w + d)/s⌋` summands. -/
theorem CosetCovers.coversExactly {m : ℕ} {N₀ : ℤ} {β d s γA w : ℝ}
    (covers : CosetCovers A y u v m N₀ (m * w) d) (dpos : 0 < d)
    (contains : ∀ n i : ℤ, liftLattice A y u n (n * β + i * d))
    (arc : ∀ a, A a → γA ≤ y a ∧ y a ≤ γA + w) (hu : A u) (hv : A v)
    (step : y v - y u = s) (spos : 0 < s) :
    CoversExactly A (m + ⌊(2 * m * w + d) / s⌋₊) := by
  set J := ⌊(2 * m * w + d) / s⌋₊ with hJ
  refine ⟨(N₀ + ((m + J : ℕ) : ℤ) * u).toNat, fun N large => ?_⟩
  set n : ℤ := (N : ℤ) - ((m + J : ℕ) : ℤ) * u with hn
  have nLarge : N₀ ≤ n := by omega
  -- The lattice point `(n, z)` with `z` in the window.
  set i : ℤ := ⌈(m * w - n * β) / d⌉ with hi
  have zLow : (m : ℝ) * w ≤ n * β + i * d := by
    have := Int.le_ceil ((m * w - n * β) / d)
    rw [← hi, div_le_iff₀ dpos] at this
    linarith
  have zHigh : (n : ℝ) * β + i * d < m * w + d := by
    have h := Int.ceil_lt_add_one ((m * w - n * β) / d)
    rw [← hi] at h
    have h' : (i : ℝ) - 1 < (m * w - n * β) / d := by linarith
    rw [lt_div_iff₀ dpos] at h'
    linarith
  obtain ⟨xs, length, members, j, nEq, zEq⟩ :=
    covers n nLarge _ (contains n i) zLow zHigh
  obtain ⟨sumLow, sumHigh⟩ := liftSum_bounds arc hu members
  rw [length] at sumLow sumHigh
  rw [step] at zEq
  -- `0 ≤ j` and `j s < 2 m w + d`.
  have jNonneg : 0 ≤ j := by
    by_contra neg
    have : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    nlinarith
  have jCast : ((j.toNat : ℕ) : ℝ) = j := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg jNonneg]
  have jLe : j.toNat ≤ J := by
    rw [hJ]
    apply Nat.le_floor
    rw [jCast, le_div_iff₀ spos]
    linarith
  -- Pad with `j` copies of `v` and `J - j` copies of `u`.
  refine ⟨xs ++ List.replicate j.toNat v ++ List.replicate (J - j.toNat) u, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate, length]
    omega
  · have total : ((xs ++ List.replicate j.toNat v ++ List.replicate (J - j.toNat) u).sum : ℤ)
        = N := by
      simp only [List.sum_append, List.sum_replicate, smul_eq_mul]
      have jInt : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg jNonneg
      have sub : ((J - j.toNat : ℕ) : ℤ) = J - j := by omega
      push_cast [sub, jInt]
      push_cast at hn
      linear_combination hn - nEq
    exact_mod_cast total
  · intro x hx
    simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with (member | ⟨-, rfl⟩) | ⟨-, rfl⟩
    · exact members x member
    · exact hv
    · exact hu

/-- An exact order is at most any length that covers exactly. -/
theorem ExactOrder.le_of_coversExactly {D T : ℕ} (exact : ExactOrder A D)
    (covers : CoversExactly A T) : D ≤ T := by
  by_contra more
  exact exact.2 T (by omega) covers

/-- **Exact-order bound.** `D ≤ m + (2 m w + d)/s`. -/
theorem exactOrder_le_of_cosetCovers {D m : ℕ} {N₀ : ℤ} {β d s γA w : ℝ}
    (exact : ExactOrder A D) (covers : CosetCovers A y u v m N₀ (m * w) d) (dpos : 0 < d)
    (contains : ∀ n i : ℤ, liftLattice A y u n (n * β + i * d))
    (arc : ∀ a, A a → γA ≤ y a ∧ y a ≤ γA + w) (hu : A u) (hv : A v)
    (step : y v - y u = s) (spos : 0 < s) :
    (D : ℝ) ≤ m + (2 * m * w + d) / s := by
  have le := exact.le_of_coversExactly (covers.coversExactly dpos contains arc hu hv step spos)
  have floorLe := Nat.floor_le (div_nonneg (by
    have : 0 ≤ w := by linarith [(arc u hu).1, (arc u hu).2]
    positivity) spos.le : (0 : ℝ) ≤ (2 * m * w + d) / s)
  calc (D : ℝ) ≤ ((m + ⌊(2 * m * w + d) / s⌋₊ : ℕ) : ℝ) := by exact_mod_cast le
    _ ≤ m + (2 * m * w + d) / s := by push_cast; linarith

/-- **The note's form.** With `m = k r`, `r ≥ 2` and `(r - 1) w ≤ r s`,
`D ≤ d/s + 5 k r + 1`. -/
theorem exactOrder_le_note {D k r : ℕ} {N₀ : ℤ} {β d s γA w : ℝ} (hr : 2 ≤ r)
    (exact : ExactOrder A D) (covers : CosetCovers A y u v (k * r) N₀ ((k * r : ℕ) * w) d)
    (dpos : 0 < d) (contains : ∀ n i : ℤ, liftLattice A y u n (n * β + i * d))
    (arc : ∀ a, A a → γA ≤ y a ∧ y a ≤ γA + w) (hu : A u) (hv : A v)
    (step : y v - y u = s) (spos : 0 < s) (gap : ((r : ℝ) - 1) * w ≤ r * s) :
    (D : ℝ) ≤ d / s + 5 * k * r + 1 := by
  have bound := exactOrder_le_of_cosetCovers exact covers dpos contains arc hu hv step spos
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  -- `w ≤ 2 s`, so `2 m w / s ≤ 4 m`.
  have wLe : w ≤ 2 * s := by
    have : ((r : ℝ) - 1) * w ≤ ((r : ℝ) - 1) * (2 * s) := by nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  have m0 : (0 : ℝ) ≤ ((k * r : ℕ) : ℝ) := Nat.cast_nonneg _
  have split : (2 * ((k * r : ℕ) : ℝ) * w + d) / s = 2 * ((k * r : ℕ) : ℝ) * w / s + d / s :=
    add_div _ _ _
  have small : 2 * ((k * r : ℕ) : ℝ) * w / s ≤ 4 * ((k * r : ℕ) : ℝ) := by
    rw [div_le_iff₀ spos]
    nlinarith
  push_cast at bound split small ⊢
  linarith

end Erdos336
