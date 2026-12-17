import Mathematics.Combinatorics.Additive.TailDensity.Tail
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.CompleteLattice.Finset

/-!
# Short words fill a dense set of lags

This file formalizes Lemma 3 of `Research/Erdos/P0336/density-growth.md`.

Word length is expressed through sumsets: with `D = X - X`, an element `g` has word length at
most `ℓ` exactly when `g ∈ ℓ • D`. Since `0 ∈ X`, the sets `ℓ • D` increase with `ℓ`, and `X`
generates the group exactly when every `g` lies in some `ℓ • D`.

The note takes the even-indexed points of a geodesic. Here it is enough to take points of
*exact* word length `0, 2, 4, …, 2M - 2`. They exist by stepping down one letter at a time from
any point of larger length, and two of them at lengths `2i < 2k` have disjoint translates of
`X`, because an overlap would put the second at length at most `2i + 1`.
-/

namespace TailDensity

open Finset Pointwise

section Words

variable {G : Type*} [AddCommGroup G]

/-- `p` has word length exactly `k` for the generating set `D`. -/
def ExactLength (D : Set G) (k : ℕ) (p : G) : Prop :=
  p ∈ k • D ∧ ∀ j < k, p ∉ j • D

/-- Dropping the last letter of a word of exact length `k + 1` leaves exact length `k`. -/
theorem ExactLength.exists_pred {D : Set G} {k : ℕ} {q : G}
    (hq : ExactLength D (k + 1) q) : ∃ p, ExactLength D k p := by
  have hmem := hq.1
  rw [succ_nsmul] at hmem
  obtain ⟨p, hp, d, hd, rfl⟩ := Set.mem_add.mp hmem
  refine ⟨p, hp, fun j hj hpj => hq.2 (j + 1) (by omega) ?_⟩
  rw [succ_nsmul]
  exact Set.add_mem_add hpj hd

/-- Every length below an attained exact length is attained. -/
theorem ExactLength.exists_of_le {D : Set G} {m : ℕ} {q : G}
    (hq : ExactLength D m q) {k : ℕ} (hk : k ≤ m) : ∃ p, ExactLength D k p := by
  obtain ⟨i, rfl⟩ : ∃ i, m = k + i := ⟨m - k, by omega⟩
  clear hk
  induction i generalizing q with
  | zero => exact ⟨q, hq⟩
  | succ i ih =>
    obtain ⟨p, hp⟩ := hq.exists_pred
    exact ih hp

/-- If some element needs more than `n` letters, every length up to `n` is attained. -/
theorem exists_exactLength {D : Set G} (h0 : (0 : G) ∈ D) (hgen : ∀ g : G, ∃ m : ℕ, g ∈ m • D)
    {n : ℕ} {g : G} (hg : g ∉ n • D) {k : ℕ} (hk : k ≤ n) : ∃ p, ExactLength D k p := by
  classical
  have hex := hgen g
  have hm : ExactLength D (Nat.find hex) g :=
    ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hnm : n < Nat.find hex := by
    by_contra h
    exact hg (Set.nsmul_subset_nsmul_right h0 (not_lt.mp h) (Nat.find_spec hex))
  exact hm.exists_of_le (by omega)

theorem mem_vadd_iff {p a : G} {X : Set G} : a ∈ p +ᵥ X ↔ a - p ∈ X := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]

variable {X : Set G}

theorem zero_mem_sub (hX0 : (0 : G) ∈ X) : (0 : G) ∈ X - X := by
  simpa using Set.sub_mem_sub hX0 hX0

/-- A translate of `X` by an element of length `ℓ` consists of elements of length `ℓ + 1`. -/
theorem vadd_subset_nsmul (hX0 : (0 : G) ∈ X) {ℓ : ℕ} {p : G} (hp : p ∈ ℓ • (X - X)) :
    p +ᵥ X ⊆ (ℓ + 1) • (X - X) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [succ_nsmul]
  exact Set.add_mem_add hp (by simpa using Set.sub_mem_sub hx hX0)

/-- Translates of `X` by elements of exact lengths `2i < 2k` are disjoint. -/
theorem disjoint_vadd_of_exactLength {i k : ℕ} {p q : G} (hik : i < k)
    (hp : ExactLength (X - X) (2 * i) p) (hq : ExactLength (X - X) (2 * k) q) :
    Disjoint (p +ᵥ X) (q +ᵥ X) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
  apply hq.2 (2 * i + 1) (by omega)
  have : q = p + (x - x') := by
    simp only [vadd_eq_add] at he
    rw [add_sub, ← he]
    abel
  rw [this, succ_nsmul]
  exact Set.add_mem_add hp.1 (Set.sub_mem_sub hx hx')

/-- **Lemma 3, word part.** Either every element has length at most `2M - 1`, or there are `M`
pairwise disjoint translates of `X` consisting of elements of length at most `2M - 1`. -/
theorem lemma3_words (hX0 : (0 : G) ∈ X) (hgen : ∀ g : G, ∃ m : ℕ, g ∈ m • (X - X)) (M : ℕ) :
    (∀ g : G, g ∈ (2 * M - 1) • (X - X)) ∨
      ∃ p : Fin M → G, (Pairwise fun i j => Disjoint (p i +ᵥ X) (p j +ᵥ X)) ∧
        ∀ i, p i +ᵥ X ⊆ (2 * M - 1) • (X - X) := by
  have h0 := zero_mem_sub hX0
  by_cases hall : ∀ g : G, g ∈ (2 * M - 2) • (X - X)
  · exact Or.inl fun g => Set.nsmul_subset_nsmul_right h0 (by omega) (hall g)
  · push Not at hall
    obtain ⟨g, hg⟩ := hall
    have hex : ∀ i : Fin M, ∃ p, ExactLength (X - X) (2 * (i : ℕ)) p := fun i =>
      exists_exactLength h0 hgen hg (by omega)
    choose p hp using hex
    refine Or.inr ⟨p, fun i j hij => ?_, fun i => ?_⟩
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
      · exact disjoint_vadd_of_exactLength h (hp i) (hp j)
      · exact (disjoint_vadd_of_exactLength h (hp j) (hp i)).symm
    · exact (vadd_subset_nsmul hX0 (hp i).1).trans
        (Set.nsmul_subset_nsmul_right h0 (by omega))

end Words

section Counting

variable {T : Type*} [Fintype T] [AddCommGroup T]

/-- Translation moves fibers: the fiber of `p + X` at height `k` is that of `X` at `k - p.1`. -/
theorem fiber_vadd (p : ℤ × T) (X : Set (ℤ × T)) (k : ℤ) :
    fiber (p +ᵥ X) k = fiber X (k - p.1) := by
  classical
  obtain ⟨h, f⟩ := p
  unfold fiber
  refine card_nbij' (fun t => t - f) (fun u => u + f) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and, mem_vadd_iff,
      Prod.mk_sub_mk] at ht ⊢
    exact ht
  · intro u hu
    simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and, mem_vadd_iff,
      Prod.mk_sub_mk, add_sub_cancel_right] at hu ⊢
    exact hu
  · intro t _
    simp
  · intro u _
    simp

theorem count_vadd (p : ℤ × T) (X : Set (ℤ × T)) (n : ℤ) (R : ℕ) :
    count (p +ᵥ X) n R = count X (n - p.1) R := by
  unfold count
  refine sum_congr rfl fun i _ => ?_
  rw [fiber_vadd]
  congr 1
  ring

/-- **Lemma 3.** Let `0 ∈ X` and let `X` generate `ℤ × T`. For each `M` and `η > 0` there is a
set `U` of elements of word length at most `2M - 1` that fills the lag band `[0, R) × T` to
density at least `min(1, M d(X)) - η` once `R` is large. -/
theorem exists_short_lags [Nonempty T] {X : Set (ℤ × T)} (hX0 : (0 : ℤ × T) ∈ X)
    (hgen : ∀ g : ℤ × T, ∃ m : ℕ, g ∈ m • (X - X)) (M : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ U : Set (ℤ × T), U ⊆ (2 * M - 1) • (X - X) ∧ ∃ R₁ : ℕ, ∀ R, R₁ ≤ R →
      (min 1 (M * density X) - η) * (R * Fintype.card T) ≤ count U 0 R := by
  have hm0 : (0 : ℝ) ≤ Fintype.card T := Nat.cast_nonneg _
  have hd0 := density_nonneg X
  have hd1 := density_le_one X
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨∅, Set.empty_subset _, 0, fun R _ => ?_⟩
    have : (min 1 ((0 : ℕ) * density X) - η) * (R * Fintype.card T) ≤ 0 := by
      simp only [Nat.cast_zero, zero_mul, min_eq_right zero_le_one, zero_sub]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    exact this.trans (Nat.cast_nonneg _)
  rcases lemma3_words hX0 hgen M with hall | ⟨p, hdisj, hsub⟩
  · -- Case B: every element is short, so the lags fill the band.
    refine ⟨Set.univ, fun g _ => hall g, 0, fun R _ => ?_⟩
    rw [count_univ]
    push_cast
    have : min 1 (M * density X) - η ≤ 1 := by linarith [min_le_left 1 (M * density X)]
    nlinarith [mul_nonneg (Nat.cast_nonneg R : (0 : ℝ) ≤ R) hm0]
  -- Case A: `M` disjoint translates of `X`.
  refine ⟨⋃ i, p i +ᵥ X, Set.iUnion_subset hsub, ?_⟩
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hηM : 0 < η / (2 * M) := by positivity
  obtain ⟨R₀, hR₀, N₀, hP⟩ := density_sub_le_window X hηM
  set C₀ : ℕ := univ.sup fun i => (p i).1.natAbs
  have hC : ∀ i, -(C₀ : ℤ) ≤ (p i).1 ∧ (p i).1 ≤ C₀ := fun i => by
    have h1 : (p i).1.natAbs ≤ C₀ := le_sup (f := fun i => (p i).1.natAbs) (mem_univ i)
    have h2 : |(p i).1| ≤ C₀ := by rw [Int.abs_eq_natAbs]; exact_mod_cast h1
    exact abs_le.mp h2
  set E : ℕ := 2 * C₀ + N₀.natAbs
  have hN : N₀ ≤ (N₀.natAbs : ℤ) := Int.le_natAbs
  refine ⟨R₀ + E + ⌈2 * M * E / η⌉₊, fun R hR => ?_⟩
  set R' := R - E with hR'def
  have hRR' : R' + E = R := Nat.sub_add_cancel (by omega)
  set s : ℤ := max N₀ C₀
  -- Each translate's count covers a tail window of `X` of length `R' = R - E`.
  have hcount : M * count X s R' ≤ count (⋃ i, p i +ᵥ X) 0 R := by
    rw [count_iUnion _ hdisj]
    calc M * count X s R' = ∑ _i : Fin M, count X s R' := by simp
      _ ≤ ∑ i, count (p i +ᵥ X) 0 R := sum_le_sum fun i _ => by
        rw [count_vadd]
        have := hC i
        apply count_le_of_subwindow <;> omega
  have hw := (le_window_iff (by omega : 0 < R') _).mp
    (hP R' (by omega) s (le_max_left _ _))
  -- Arithmetic: `(min 1 (M d) - η) R ≤ (M d - η/2) R'`.
  have hceil : 2 * M * E / η ≤ (R' : ℝ) := by
    have : (⌈2 * M * E / η⌉₊ : ℝ) ≤ R' := by exact_mod_cast (by omega : ⌈2 * M * E / η⌉₊ ≤ R')
    exact (Nat.le_ceil _).trans this
  have hME : 2 * M * E ≤ η * R' := by
    rw [div_le_iff₀ hη] at hceil
    linarith
  have hRreal : (R : ℝ) = R' + E := by exact_mod_cast hRR'.symm
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hdE : (M : ℝ) * density X * E ≤ M * E := by
    have := mul_le_mul_of_nonneg_left hd1 (by positivity : (0 : ℝ) ≤ M * E)
    nlinarith
  have key : (min 1 (M * density X) - η) * R ≤ (M * density X - η / 2) * R' := by
    have hmin : min 1 (M * density X) - η ≤ M * density X - η := by
      linarith [min_le_right 1 (M * density X)]
    calc (min 1 (M * density X) - η) * R ≤ (M * density X - η) * R :=
          mul_le_mul_of_nonneg_right hmin (Nat.cast_nonneg R)
      _ ≤ (M * density X - η / 2) * R' := by
        rw [hRreal]
        nlinarith [mul_nonneg hη.le hE0]
  have hhalf : (M : ℝ) * (η / (2 * M)) = η / 2 := by field_simp
  calc (min 1 (M * density X) - η) * (R * Fintype.card T)
      = ((min 1 (M * density X) - η) * R) * Fintype.card T := by ring
    _ ≤ ((M * density X - η / 2) * R') * Fintype.card T := mul_le_mul_of_nonneg_right key hm0
    _ = M * ((density X - η / (2 * M)) * (R' * Fintype.card T)) := by rw [← hhalf]; ring
    _ ≤ M * count X s R' := mul_le_mul_of_nonneg_left hw hMr.le
    _ ≤ count (⋃ i, p i +ᵥ X) 0 R := by exact_mod_cast hcount

end Counting

end TailDensity
