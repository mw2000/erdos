import Mathematics.Combinatorics.Additive.TailDensity.Count
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Lower uniform tail density

This file formalizes Lemma 1 of `Research/Erdos/P0336/density-growth.md`. The note defines the lower uniform
tail density as `d(Y) = lim_R liminf_n Y(n, R)`. Here `density Y` is the supremum of the levels
`x` that all far windows of one fixed length reach. The two properties of the note,

* (P) `density_sub_le_window`: for every `η > 0`, every long enough window far enough out has
  `Y(n, R) ≥ d(Y) - η`, and
* (Q) `frequently_window_le`: for every `R ≥ 1` and `η > 0`, `Y(n, R) ≤ d(Y) + η` for
  arbitrarily large `n`,

together say that `liminf_n Y(n, R)` is within `η` of `density Y` for all large `R`, so the two
definitions agree. The proof of (P) tiles a long window by blocks of one fixed length; this
replaces the appeal to Fekete's lemma.
-/

namespace TailDensity

open Filter Finset

variable {T : Type*} [Fintype T]

/-- The levels `x` such that, for one fixed length `R ≥ 1`, every far window of length `R`
has `Y(n, R) ≥ x`. -/
def reached (Y : Set (ℤ × T)) : Set ℝ :=
  {x | ∃ R : ℕ, 0 < R ∧ ∀ᶠ n in atTop, x ≤ window Y n R}

/-- The lower uniform tail density `d(Y)`, counted over full fibers. -/
noncomputable def density (Y : Set (ℤ × T)) : ℝ :=
  sSup (reached Y)

theorem zero_mem_reached (Y : Set (ℤ × T)) : (0 : ℝ) ∈ reached Y :=
  ⟨1, one_pos, Eventually.of_forall fun n => window_nonneg Y n 1⟩

theorem reached_bddAbove (Y : Set (ℤ × T)) : BddAbove (reached Y) := by
  refine ⟨1, fun x ⟨R, _, h⟩ => ?_⟩
  obtain ⟨n, hn⟩ := h.exists
  exact hn.trans (window_le_one Y n R)

theorem le_density {Y : Set (ℤ × T)} {x : ℝ} (hx : x ∈ reached Y) : x ≤ density Y :=
  le_csSup (reached_bddAbove Y) hx

theorem density_nonneg (Y : Set (ℤ × T)) : 0 ≤ density Y :=
  le_density (zero_mem_reached Y)

theorem density_le_one (Y : Set (ℤ × T)) : density Y ≤ 1 :=
  csSup_le ⟨0, zero_mem_reached Y⟩ fun _ ⟨R, _, h⟩ =>
    let ⟨n, hn⟩ := h.exists
    hn.trans (window_le_one Y n R)

theorem density_mono {Y Y' : Set (ℤ × T)} (h : Y ⊆ Y') : density Y ≤ density Y' :=
  csSup_le_csSup (reached_bddAbove Y') ⟨0, zero_mem_reached Y⟩ fun _ ⟨R, hR, hx⟩ =>
    ⟨R, hR, hx.mono fun _ hn => hn.trans (window_mono h _ _)⟩

/-- (Q): every window length has windows, arbitrarily far out, of density at most
`d(Y) + η`. -/
theorem frequently_window_le (Y : Set (ℤ × T)) {R : ℕ} (hR : 0 < R) {η : ℝ} (hη : 0 < η) :
    ∃ᶠ n in atTop, window Y n R ≤ density Y + η := by
  intro h
  have hmem : density Y + η ∈ reached Y :=
    ⟨R, hR, h.mono fun _ hn => (not_le.mp hn).le⟩
  linarith [le_density hmem]

/-- (P): for every `η > 0` there are a length `R₀ ≥ 1` and a height `N₀` such that every window
of length at least `R₀` starting at height at least `N₀` has density at least `d(Y) - η`. -/
theorem density_sub_le_window [Nonempty T] (Y : Set (ℤ × T)) {η : ℝ} (hη : 0 < η) :
    ∃ R₀ : ℕ, 0 < R₀ ∧ ∃ N₀ : ℤ, ∀ R, R₀ ≤ R → ∀ n, N₀ ≤ n → density Y - η ≤ window Y n R := by
  obtain ⟨x, ⟨R', hR', hx⟩, hdx⟩ :=
    exists_lt_of_lt_csSup ⟨0, zero_mem_reached Y⟩ (show density Y - η / 2 < density Y by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hx
  -- A nonpositive level needs no tiling.
  rcases le_or_gt x 0 with hx0 | hx0
  · exact ⟨1, one_pos, 0, fun R _ n _ => by linarith [window_nonneg Y n R]⟩
  have hx1 : x ≤ 1 := (hN N le_rfl).trans (window_le_one Y N R')
  have hm : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  refine ⟨R' * ⌈2 / η⌉₊ + R', by positivity, N, fun R hR n hn => ?_⟩
  have hRpos : 0 < R := lt_of_lt_of_le (by positivity) hR
  rw [le_window_iff hRpos]
  -- Tile `[n, n + R)` by `q` blocks of length `R'` and a remainder of length `s < R'`.
  set q := R / R'
  set s := R % R'
  have hdecomp : q * R' + s = R := by rw [mul_comm]; exact Nat.div_add_mod R R'
  have hs : s < R' := Nat.mod_lt R hR'
  have hblocks : (q : ℝ) * (x * (R' * Fintype.card T)) ≤ count Y n R := by
    calc (q : ℝ) * (x * (R' * Fintype.card T))
        = ∑ _j ∈ range q, x * (R' * Fintype.card T) := by simp
      _ ≤ ∑ j ∈ range q, (count Y (n + (j * R' : ℕ)) R' : ℝ) := by
        refine sum_le_sum fun j _ => (le_window_iff hR' x).mp (hN _ ?_)
        have : (0 : ℤ) ≤ ((j * R' : ℕ) : ℤ) := by positivity
        linarith
      _ = count Y n (q * R') := by
        rw [count_mul, Nat.cast_sum]
        simp only [Nat.cast_mul]
      _ ≤ count Y n R := by
        have := count_le_count_add Y n (q * R') s
        rw [hdecomp] at this
        exact_mod_cast this
  -- Compare with `(d - η) R`, using `x > d - η/2` and `R ≥ 2 R' / η`.
  have hRreal : (R : ℝ) = q * R' + s := by exact_mod_cast hdecomp.symm
  have hsreal : (s : ℝ) < R' := by exact_mod_cast hs
  have hceil : (R' : ℝ) * (2 / η) ≤ R := by
    have h1 : (2 / η : ℝ) ≤ ⌈2 / η⌉₊ := Nat.le_ceil _
    have h2 : ((R' * ⌈2 / η⌉₊ : ℕ) : ℝ) ≤ R := by exact_mod_cast (Nat.le_add_right _ _).trans hR
    push_cast at h2
    nlinarith [(Nat.cast_nonneg R' : (0 : ℝ) ≤ R')]
  have hR'le : 2 * (R' : ℝ) ≤ η * R := by
    have : (R' : ℝ) * (2 / η) * η = 2 * R' := by field_simp
    nlinarith
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hR'0 : (0 : ℝ) ≤ R' := Nat.cast_nonneg R'
  have e1 : (density Y - η / 2) * R ≤ x * R := mul_le_mul_of_nonneg_right hdx.le hR0
  have e2 : x * R' ≤ R' := by nlinarith
  have e3 : x * (R - R') ≤ x * (q * R') :=
    mul_le_mul_of_nonneg_left (by linarith) hx0.le
  have hmain : (density Y - η) * R ≤ q * (x * R') := by nlinarith
  calc (density Y - η) * (R * Fintype.card T) = (density Y - η) * R * Fintype.card T := by ring
    _ ≤ q * (x * R') * Fintype.card T := mul_le_mul_of_nonneg_right hmain hm.le
    _ = q * (x * (R' * Fintype.card T)) := by ring
    _ ≤ count Y n R := hblocks

end TailDensity
