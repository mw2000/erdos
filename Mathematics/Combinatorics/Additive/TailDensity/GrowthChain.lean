import Mathematics.Combinatorics.Additive.TailDensity.Increment
import Mathematics.Combinatorics.Additive.TailDensity.WindowSelect

/-!
# The chain of increments inside one window

This file runs Lemma 6 of `Research/Erdos/P0336/density-growth.md` through every layer `X, 2X, …, KX` inside
one window `[u, u + S)` with one lag scale `R`, as in §7 of the note.

The layers are `(j + 1) • X`. Since `0 ∈ X` they increase, and `x + jX ⊆ (j + 1)X` for `x ∈ X`
(`layer_subset`, `vadd_layer_subset`).

`chain_ge` takes the window's properties as hypotheses:

* lags: for every `M ≤ ⌈2/δ₀⌉₊` a set `U M` of lags that are words of length at most `2M` in
  letters of height at most `C`, filling the band `[0, R) × T` to `min(1, M d(X)) - β`;
* the edge term `20 ⌈2/δ₀⌉₊² C / S ≤ β`;
* every layer's lag variance is at most `β²`;
* `X` has density at least `δ₀` in the window, and `KX` at most `1/2 + δ₀/100`.

With `β ≤ δ₀ ε` each of the `K - 1` steps gains at least `δ₀/13 - ε`, because the step's error
`(ξ₁ + ξ₂ + ξ₃)/(12 δ₀)` is at most `3β/(12δ₀) ≤ ε/4`.
-/

namespace TailDensity

open Finset Pointwise

section Layers

variable {G : Type*} [AddCommGroup G] {X : Set G}

theorem layer_subset (hX0 : (0 : G) ∈ X) {j k : ℕ} (h : j ≤ k) : j • X ⊆ k • X :=
  Set.nsmul_subset_nsmul_right hX0 h

theorem vadd_layer_subset {x : G} (hx : x ∈ X) (j : ℕ) : x +ᵥ j • X ⊆ (j + 1) • X := by
  rintro _ ⟨y, hy, rfl⟩
  rw [succ_nsmul]
  show x + y ∈ _
  exact add_comm y x ▸ Set.add_mem_add hy hx

theorem mem_letters_mono {X : Set (ℤ × G)} {C C' ℓ : ℕ} (h : C ≤ C') {g : ℤ × G}
    (hg : g ∈ ℓ • (letters X C - letters X C)) : g ∈ ℓ • (letters X C' - letters X C') :=
  Set.nsmul_subset_nsmul_left (Set.sub_subset_sub (letters_mono X h) (letters_mono X h)) hg

end Layers

variable {T : Type*} [Fintype T] [AddCommGroup T]

/-- **The chain.** Inside one window satisfying the hypotheses above, layer `j + 1` has density
at least `δ₀ + j (δ₀/13 - ε)` for every `j < K`. -/
theorem chain_ge [Nonempty T] {X : Set (ℤ × T)} (hX0 : (0 : ℤ × T) ∈ X) {K : ℕ}
    {δ₀ ε β : ℝ} (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1 / 2) (hδX : δ₀ ≤ density X) (hβ : 0 ≤ β)
    (hβε : β ≤ δ₀ * ε) {u : ℤ} {S R C : ℕ} (hS : 0 < S) (hR : 0 < R) (U : ℕ → Set (ℤ × T))
    (hU : ∀ M ≤ ⌈2 / δ₀⌉₊, ∀ g ∈ U M, 0 ≤ g.1 → g.1 < R →
      ∃ ℓ ≤ 2 * M, g ∈ ℓ • (letters X C - letters X C))
    (hlags : ∀ M ≤ ⌈2 / δ₀⌉₊,
      (min 1 (M * density X) - β) * (R * Fintype.card T) ≤ count (U M) 0 R)
    (hedge : 20 * (⌈2 / δ₀⌉₊ : ℝ) ^ 2 * C / S ≤ β)
    (hvar : ∀ j < K, lagVariance ((j + 1) • X) u S R ≤ β ^ 2)
    (hX : δ₀ ≤ window X u S) (htop : window (K • X) u S ≤ 1 / 2 + δ₀ / 100) :
    ∀ j < K, δ₀ + j * (δ₀ / 13 - ε) ≤ window ((j + 1) • X) u S := by
  have hSr : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  intro j
  induction j with
  | zero =>
    intro _
    simpa using hX
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    set a := window ((j + 1) • X) u S with ha_def
    have ha : δ₀ ≤ a := hX.trans (window_mono (by simpa using layer_subset hX0 (j := 1) (k := j + 1) (by omega)) u S)
    have ha1 : a ≤ 1 / 2 + δ₀ / 100 :=
      (window_mono (layer_subset hX0 (by omega)) u S).trans htop
    have ha0 : 0 ≤ a := window_nonneg _ _ _
    have ha1' : a ≤ 1 := window_le_one _ _ _
    set M := ⌈2 * a / δ₀⌉₊ with hM_def
    have hMle : M ≤ ⌈2 / δ₀⌉₊ := Nat.ceil_mono (by gcongr; linarith)
    have hMge : 2 * a / δ₀ ≤ M := Nat.le_ceil _
    -- The lags of `U M` fill the band to `min(1, 2a) - β`, since `M d(X) ≥ M δ₀ ≥ 2a`.
    have hlagsM : (min 1 (2 * a) - β) * (R * Fintype.card T) ≤ count (U M) 0 R := by
      refine le_trans ?_ (hlags M hMle)
      have h2a : 2 * a ≤ M * density X := by
        have : 2 * a ≤ M * δ₀ := by
          rw [div_le_iff₀ hδ₀] at hMge
          linarith
        exact this.trans (mul_le_mul_of_nonneg_left hδX (Nat.cast_nonneg _))
      gcongr
    have hstep := window_increment_ge (X := X) (Y := (j + 1) • X) (Y' := (j + 1 + 1) • X)
      (U := U M) (layer_subset hX0 (by omega)) (fun x hx => vadd_layer_subset hx (j + 1))
      hS hR (hU M hMle) hδ₀ hδ₀1 ha ha1 (ceil_le_add_one hδ₀ ha0) hβ hlagsM
    -- The step's error is at most `ε`.
    have hξ₂ : 20 * (M : ℝ) ^ 2 * C / S ≤ β := by
      refine le_trans ?_ hedge
      gcongr
    have hξ₃ : √(lagVariance ((j + 1) • X) u S R) ≤ β := by
      calc √(lagVariance ((j + 1) • X) u S R) ≤ √(β ^ 2) := Real.sqrt_le_sqrt (hvar j (by omega))
        _ = β := Real.sqrt_sq hβ
    have herr : (β + 20 * (M : ℝ) ^ 2 * C / S + √(lagVariance ((j + 1) • X) u S R)) /
        (12 * δ₀) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have : ((j + 1 : ℕ) : ℝ) = j + 1 := by push_cast; ring
    rw [this]
    linarith

/-- The error of a chain of scales is at most `4N` once consecutive scales grow by a factor `P`
and `N ≥ P · Rs P`. -/
theorem scaleError_le {Rs : ℕ → ℕ} {N P : ℕ} (hP : 0 < P) (hRs : ∀ i, 0 < Rs i)
    (hstep : ∀ i, P * Rs i ≤ Rs (i + 1)) (hmono : ∀ i < P, Rs (i + 1) ≤ Rs P)
    (hN : P * Rs P ≤ N) : scaleError Rs N P ≤ 4 * N := by
  have hPr : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  unfold scaleError
  calc ∑ i ∈ range P, (2 * N * Rs i / Rs (i + 1) + (Rs (i + 1) + Rs i : ℝ))
      ≤ ∑ _i ∈ range P, (4 * N / P : ℝ) := by
        refine sum_le_sum fun i hi => ?_
        rw [mem_range] at hi
        have hRi : (0 : ℝ) < Rs i := Nat.cast_pos.mpr (hRs i)
        have hRi1 : (0 : ℝ) < Rs (i + 1) := Nat.cast_pos.mpr (hRs (i + 1))
        have hs : (P : ℝ) * Rs i ≤ Rs (i + 1) := by exact_mod_cast hstep i
        have hm : (Rs (i + 1) : ℝ) ≤ Rs P := by exact_mod_cast hmono i hi
        have hNr : (P : ℝ) * Rs P ≤ N := by exact_mod_cast hN
        have hle : (Rs i : ℝ) ≤ Rs (i + 1) := by nlinarith [show (1 : ℝ) ≤ P by exact_mod_cast hP]
        have h1 : 2 * N * Rs i / Rs (i + 1) ≤ (2 * N / P : ℝ) := by
          rw [div_le_div_iff₀ hRi1 hPr]
          have : (0 : ℝ) ≤ 2 * N := by positivity
          nlinarith
        have h2 : (Rs (i + 1) + Rs i : ℝ) ≤ 2 * N / P := by
          rw [le_div_iff₀ hPr]
          nlinarith
        calc 2 * N * Rs i / Rs (i + 1) + (Rs (i + 1) + Rs i : ℝ) ≤ 2 * N / P + 2 * N / P :=
              add_le_add h1 h2
          _ = 4 * N / P := by ring
    _ = 4 * N := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        field_simp

/-- A chain of scales starting at `base`, each at least `P` times the last and at least
`B · C(previous)`. -/
noncomputable def scaleChain (base P : ℕ) (C : ℕ → ℕ) (B : ℝ) : ℕ → ℕ
  | 0 => base
  | i + 1 => max (P * scaleChain base P C B i) ⌈B * C (scaleChain base P C B i)⌉₊

theorem scaleChain_succ (base P : ℕ) (C : ℕ → ℕ) (B : ℝ) (i : ℕ) :
    scaleChain base P C B (i + 1) =
      max (P * scaleChain base P C B i) ⌈B * C (scaleChain base P C B i)⌉₊ := rfl

theorem scaleChain_mono {base P : ℕ} (hP : 0 < P) (C : ℕ → ℕ) (B : ℝ) :
    Monotone (scaleChain base P C B) :=
  monotone_nat_of_le_succ fun i => by
    rw [scaleChain_succ]
    exact (Nat.le_mul_of_pos_left _ hP).trans (le_max_left _ _)

theorem base_le_scaleChain {base P : ℕ} (hP : 0 < P) (C : ℕ → ℕ) (B : ℝ) (i : ℕ) :
    base ≤ scaleChain base P C B i :=
  scaleChain_mono hP C B (Nat.zero_le i)

end TailDensity
