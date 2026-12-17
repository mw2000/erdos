import Mathematics.Combinatorics.Additive.TailDensity.GrowthChain
import Mathematics.Combinatorics.Additive.TailDensity.Doubling

/-!
# Density growth: (G1) and (G2)

This file assembles §7 of `Research/Erdos/P0336/density-growth.md` from Lemmas 1–7.

`growth_core` is the one-window argument. Given `0 < δ₀ < d(X)`, `δ₀ ≤ 1/2`, a number of layers
`K ≥ 1`, a per-step loss `ε > 0` and a slack `τ > 0` with `d(KX) + τ ≤ 1/2 + δ₀/100`, it shows
`δ₀ + (K - 1)(δ₀/13 - ε) ≤ d(KX) + τ`. The parameters are chosen in the note's order:

1. `β = δ₀ ε`, the error budget of each step (so each step loses at most `ε`, see `chain_ge`).
2. For every `M ≤ ⌈2/δ₀⌉₊`, the lags `U M` of Lemma 3 at `β`, with threshold `R₁ M`, and for
   every lag scale `R` a common letter height `Cmax R` (the note's `C(R)`).
3. Thresholds of (P): `RX, NX` for `X` at `d(X) - δ₀`, and `Rt, Nt` for `KX` at
   `η = min(τ/6, 1)`.
4. `P ≥ max(10K/β², 8/τ)`, the number of scales.
5. The scales `Rs = scaleChain base P Cmax B`: `Rs 0 = base` is above every threshold, and
   `Rs (i+1) ≥ max(P · Rs i, B · Cmax (Rs i))` with `B = 20 ⌈2/δ₀⌉₊² / β`.
6. `N = P · Rs P` starts, and by (Q) a start `u₀ ≥ max(Nt, NX)` whose long window
   `[u₀, u₀ + N + Rs P)` has `KX`-density at most `d(KX) + η`.

The budget then closes: the total variance is at most `2K(N + 4N)/(PN) = 10K/P ≤ β²`, the edge
term is at most `β`, and the top layer's window density is at most
`d(KX) + 3η + 4/P ≤ d(KX) + τ`.

(G1) `density_nsmul_ge` and (G2) `half_lt_density_nsmul`, `exists_nsmul_cover` follow by
choosing `δ₀, ε, τ`.
-/

namespace TailDensity

open Finset Pointwise Filter

variable {T : Type*} [Fintype T] [AddCommGroup T]

/-- **One window, all layers.** The core of §7: inside one well-chosen window the chain of
Lemma 6 reaches `δ₀ + (K - 1)(δ₀/13 - ε)`, while the window's `KX`-density is at most
`d(KX) + τ`. -/
theorem growth_core [Nonempty T] {X : Set (ℤ × T)} (hX0 : (0 : ℤ × T) ∈ X)
    (hgen : ∀ g : ℤ × T, ∃ m : ℕ, g ∈ m • (X - X)) {K : ℕ} (hK : 0 < K)
    {δ₀ ε τ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1 / 2) (hδX : δ₀ < density X)
    (hε : 0 < ε) (hτ : 0 < τ) (htopd : density (K • X) + τ ≤ 1 / 2 + δ₀ / 100) :
    δ₀ + ((K - 1 : ℕ) : ℝ) * (δ₀ / 13 - ε) ≤ density (K • X) + τ := by
  set β := δ₀ * ε with hβdef
  have hβ : 0 < β := mul_pos hδ₀ hε
  -- Step 2: the lags of Lemma 3 and their letter heights.
  have hlagsex := fun M => exists_short_lags hX0 hgen M hβ
  choose U hUsub R₁ hR₁ using hlagsex
  have hletex := fun M R => exists_letters_bound_band (hUsub M) R
  choose Cf hCf using hletex
  obtain ⟨Rlag, hRlag⟩ : ∃ R : ℕ, ∀ M ≤ ⌈2 / δ₀⌉₊, R₁ M ≤ R :=
    ⟨(range (⌈2 / δ₀⌉₊ + 1)).sup R₁, fun M hM => le_sup (mem_range.mpr (by omega))⟩
  obtain ⟨Cmax, hCmax⟩ : ∃ C : ℕ → ℕ, ∀ R, ∀ M ≤ ⌈2 / δ₀⌉₊, Cf M R ≤ C R :=
    ⟨fun R => (range (⌈2 / δ₀⌉₊ + 1)).sup fun M => Cf M R,
      fun R M hM => le_sup (f := fun M => Cf M R) (mem_range.mpr (by omega))⟩
  -- Step 3: uniform density of `X` and of the top layer.
  obtain ⟨RX, -, NX, hPX⟩ := density_sub_le_window X (sub_pos.mpr hδX)
  set η := min (τ / 6) 1 with hηdef
  have hη : 0 < η := lt_min (by positivity) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hη6 : η ≤ τ / 6 := min_le_left _ _
  obtain ⟨Rt, -, Nt, hPt⟩ := density_sub_le_window (K • X) hη
  -- Step 4: the number of scales.
  obtain ⟨P, hP, hP1, hP2⟩ : ∃ P : ℕ, 0 < P ∧ 10 * K / β ^ 2 ≤ P ∧ 8 / τ ≤ P := by
    refine ⟨⌈max (10 * K / β ^ 2) (8 / τ)⌉₊ + 1, Nat.succ_pos _, ?_, ?_⟩ <;>
    · have h1 := Nat.le_ceil (max (10 * K / β ^ 2) (8 / τ))
      have h2 := le_max_left (10 * K / β ^ 2) (8 / τ)
      have h3 := le_max_right (10 * K / β ^ 2) (8 / τ)
      push_cast
      linarith
  -- Step 5: the scales.
  obtain ⟨base, hb1, hbl, hbX, hbt⟩ : ∃ b : ℕ, 1 ≤ b ∧ Rlag ≤ b ∧ RX ≤ b ∧ Rt ≤ b :=
    ⟨max 1 (max Rlag (max RX Rt)), by omega, by omega, by omega, by omega⟩
  set B : ℝ := 20 * (⌈2 / δ₀⌉₊ : ℝ) ^ 2 / β with hBdef
  obtain ⟨Rs, hRsdef⟩ : ∃ Rs : ℕ → ℕ, Rs = scaleChain base P Cmax B := ⟨_, rfl⟩
  have hbase : ∀ i, base ≤ Rs i := fun i => by
    rw [hRsdef]
    exact base_le_scaleChain hP Cmax B i
  have hRs : ∀ i, 0 < Rs i := fun i => lt_of_lt_of_le hb1 (hbase i)
  have hstep : ∀ i, P * Rs i ≤ Rs (i + 1) := fun i => by
    rw [hRsdef, scaleChain_succ]
    exact le_max_left _ _
  have hBstep : ∀ i, B * Cmax (Rs i) ≤ Rs (i + 1) := fun i => by
    have h : ⌈B * Cmax (Rs i)⌉₊ ≤ Rs (i + 1) := by
      rw [hRsdef, scaleChain_succ]
      exact le_max_right _ _
    exact (Nat.le_ceil _).trans (by exact_mod_cast h)
  have hmono : ∀ i < P, Rs (i + 1) ≤ Rs P := fun i hi => by
    rw [hRsdef]
    exact scaleChain_mono hP Cmax B (by omega : i + 1 ≤ P)
  -- Step 6: the starts and the long window.
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = P * Rs P := ⟨_, rfl⟩
  have hN : 0 < N := hNdef ▸ Nat.mul_pos hP (hRs P)
  have hNr : (N : ℝ) = P * Rs P := by rw [hNdef]; push_cast; ring
  obtain ⟨u₀, hhigh, hu₀⟩ := ((frequently_window_le (K • X) (R := N + Rs P) (by omega) hη).and_eventually
    (eventually_ge_atTop (max Nt NX))).exists
  have hNt : Nt ≤ u₀ := (le_max_left _ _).trans hu₀
  have hNX : NX ≤ u₀ := (le_max_right _ _).trans hu₀
  have hlow : ∀ i < P, ∀ u < N, density (K • X) - η ≤ window (K • X) (u₀ + u) (Rs (i + 1)) :=
    fun i _ u _ => hPt _ (hbt.trans (hbase _)) _ (by omega)
  -- Lemma 7.
  obtain ⟨i, hi, u, hu, hvar, htopw⟩ := exists_homogeneous_window (fun j => (j + 1) • X) hK
    (K • X) hη u₀ hN hP Rs hRs hmono hlow hhigh
  -- The budget: variances.
  have hbound : 2 * K * (N + scaleError Rs N P) / (P * N) ≤ β ^ 2 := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hPpos : (0 : ℝ) < P := Nat.cast_pos.mpr hP
    rw [div_le_iff₀ (by positivity)]
    have hE := scaleError_le hP hRs hstep hmono hNdef.ge
    have h10 : 10 * K ≤ β ^ 2 * P := by
      have := (div_le_iff₀ (by positivity)).mp hP1
      linarith
    have hK0 : (0 : ℝ) ≤ 2 * K := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hE hK0, mul_le_mul_of_nonneg_right h10 hNpos.le]
  have hvarj : ∀ j < K, lagVariance ((j + 1) • X) (u₀ + u) (Rs (i + 1)) (Rs i) ≤ β ^ 2 :=
    fun j hj => (single_le_sum
      (f := fun j => lagVariance ((j + 1) • X) (u₀ + u) (Rs (i + 1)) (Rs i))
      (fun j _ => lagVariance_nonneg _ _ _ _) (mem_range.mpr hj)).trans (hvar.trans hbound)
  -- The budget: the top layer's window density.
  have htop : window (K • X) (u₀ + u) (Rs (i + 1)) ≤ density (K • X) + τ := by
    have hd0 := density_nonneg (K • X)
    have hd1 := density_le_one (K • X)
    have hτP : 8 ≤ τ * P := by
      have := (div_le_iff₀ hτ).mp hP2
      linarith
    have hRP : (0 : ℝ) < Rs P := Nat.cast_pos.mpr (hRs P)
    have hfrac : 2 * Rs P * (density (K • X) + η) / N ≤ τ / 2 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hN), hNr]
      nlinarith [mul_le_mul_of_nonneg_right hτP hRP.le,
        mul_le_mul_of_nonneg_left (show density (K • X) + η ≤ 2 by linarith) hRP.le]
    linarith
  -- The budget: the edge term of Lemma 4.
  have hedge : 20 * (⌈2 / δ₀⌉₊ : ℝ) ^ 2 * Cmax (Rs i) / Rs (i + 1) ≤ β := by
    have hSpos : (0 : ℝ) < Rs (i + 1) := Nat.cast_pos.mpr (hRs _)
    rw [div_le_iff₀ hSpos]
    have hBβ : B * β = 20 * (⌈2 / δ₀⌉₊ : ℝ) ^ 2 := by
      rw [hBdef]
      field_simp
    rw [← hBβ]
    nlinarith [mul_le_mul_of_nonneg_left (hBstep i) hβ.le]
  -- The chain inside the window.
  have hU : ∀ M ≤ ⌈2 / δ₀⌉₊, ∀ g ∈ U M, 0 ≤ g.1 → g.1 < Rs i →
      ∃ ℓ ≤ 2 * M, g ∈ ℓ • (letters X (Cmax (Rs i)) - letters X (Cmax (Rs i))) :=
    fun M hM g hg h0 hlt =>
      ⟨2 * M - 1, by omega, mem_letters_mono (hCmax (Rs i) M hM) (hCf M (Rs i) g hg h0 hlt)⟩
  have hlags : ∀ M ≤ ⌈2 / δ₀⌉₊,
      (min 1 (M * density X) - β) * (Rs i * Fintype.card T) ≤ count (U M) 0 (Rs i) :=
    fun M hM => hR₁ M (Rs i) ((hRlag M hM).trans (hbl.trans (hbase i)))
  have hXw : δ₀ ≤ window X (u₀ + u) (Rs (i + 1)) := by
    have := hPX (Rs (i + 1)) (hbX.trans (hbase _)) (u₀ + u) (by omega)
    linarith
  have hchain := chain_ge (K := K) (u := u₀ + u) (S := Rs (i + 1)) (R := Rs i)
    (C := Cmax (Rs i)) hX0 hδ₀ hδ₀1 hδX.le hβ.le hβdef.le (hRs _) (hRs _) U hU hlags hedge
    hvarj hXw (htop.trans htopd) (K - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ K)] at hchain
  linarith

/-- **(G1).** If `0 ∈ X`, `X` generates `ℤ × T`, and `d(X) ≥ δ` with `0 < δ ≤ 1/2`, then
`d(kX) ≥ min(1/2, δ + (k - 1) δ/13)` for every `k ≥ 1`. -/
theorem density_nsmul_ge [Nonempty T] {X : Set (ℤ × T)} (hX0 : (0 : ℤ × T) ∈ X)
    (hgen : ∀ g : ℤ × T, ∃ m : ℕ, g ∈ m • (X - X)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hδX : δ ≤ density X) {k : ℕ} (hk : 0 < k) :
    min (1 / 2) (δ + ((k - 1 : ℕ) : ℝ) * (δ / 13)) ≤ density (k • X) := by
  refine le_of_forall_sub_le fun e he => ?_
  have hmin := min_le_right (1 / 2 : ℝ) (δ + ((k - 1 : ℕ) : ℝ) * (δ / 13))
  rcases le_or_gt (1 / 2) (density (k • X)) with hd | hd
  · linarith [min_le_left (1 / 2 : ℝ) (δ + ((k - 1 : ℕ) : ℝ) * (δ / 13))]
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hj : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; simp
  -- `ε` is the loss per step, `s = δ - δ₀`, and `τ` the slack.
  set ε := e / (3 * k) with hεdef
  have hε : 0 < ε := by positivity
  have hkε : (k : ℝ) * ε = e / 3 := by
    rw [hεdef]
    field_simp
  set s := min (δ / 2) ε with hsdef
  have hs0 : 0 < s := lt_min (by positivity) hε
  have hsδ : s ≤ δ / 2 := min_le_left _ _
  have hsε : s ≤ ε := min_le_right _ _
  set τ := min (e / 3) (1 / 2 - density (k • X)) with hτdef
  have hτ : 0 < τ := lt_min (by positivity) (by linarith)
  have hτe : τ ≤ e / 3 := min_le_left _ _
  have hτd : τ ≤ 1 / 2 - density (k • X) := min_le_right _ _
  have hcore := growth_core hX0 hgen hk (δ₀ := δ - s) (ε := ε) (τ := τ) (by linarith)
    (by linarith) (by linarith) hε hτ (by linarith)
  rw [hj] at hcore hmin ⊢
  have ha : 0 ≤ ((k : ℝ) - 1) * s := mul_nonneg (by linarith) hs0.le
  have hb : (k : ℝ) * s ≤ k * ε := mul_le_mul_of_nonneg_left hsε (by linarith)
  have heq : δ + ((k : ℝ) - 1) * (δ / 13) =
      (δ - s + ((k : ℝ) - 1) * ((δ - s) / 13 - ε)) + s + ((k : ℝ) - 1) * s / 13 +
        ((k : ℝ) - 1) * ε := by ring
  nlinarith

/-- **(G1)** with the real cast `(k - 1 : ℝ)`, in the form used by the prefix modules. -/
theorem density_nsmul_ge_real [Nonempty T] {X : Set (ℤ × T)} (hX0 : (0 : ℤ × T) ∈ X)
    (hgen : ∀ g : ℤ × T, ∃ m : ℕ, g ∈ m • (X - X)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hδX : δ ≤ density X) {k : ℕ} (hk : 1 ≤ k) :
    min (1 / 2) (δ + ((k : ℝ) - 1) * δ / 13) ≤ density (k • X) := by
  have h := density_nsmul_ge hX0 hgen hδ hδ1 hδX hk
  rwa [Nat.cast_sub hk, Nat.cast_one, ← mul_div_assoc] at h

/-- **(G2), density form.** With `K = ⌈7/δ⌉₊`, the layer `KX` has density above `1/2`. -/
theorem half_lt_density_nsmul [Nonempty T] {X : Set (ℤ × T)} (hX0 : (0 : ℤ × T) ∈ X)
    (hgen : ∀ g : ℤ × T, ∃ m : ℕ, g ∈ m • (X - X)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hδX : δ ≤ density X) : 1 / 2 < density (⌈7 / δ⌉₊ • X) := by
  set K := ⌈7 / δ⌉₊ with hKdef
  have hK : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hKδ : 7 ≤ (K : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hj : ((K - 1 : ℕ) : ℝ) = K - 1 := by rw [Nat.cast_sub (by omega)]; simp
  by_contra hle
  rw [not_lt] at hle
  set q : ℝ := 1 / (50 * K) with hqdef
  have hq : 0 < q := by positivity
  have hKq : (K : ℝ) * q = 1 / 50 := by
    rw [hqdef]
    field_simp
  have hcore := growth_core hX0 hgen hK (δ₀ := 99 / 100 * δ) (ε := q) (τ := 99 / 100 * δ / 100)
    (by positivity) (by linarith) (by linarith) hq (by positivity) (by linarith)
  rw [hj] at hcore
  nlinarith

/-- **(G2).** With `K = ⌈7/δ⌉₊`, every element of large enough height lies in `2K · X`. -/
theorem exists_nsmul_cover [Nonempty T] {X : Set (ℤ × T)} (hX0 : (0 : ℤ × T) ∈ X)
    (hgen : ∀ g : ℤ × T, ∃ m : ℕ, g ∈ m • (X - X)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hδX : δ ≤ density X) :
    ∃ H : ℤ, ∀ g : ℤ × T, H ≤ g.1 → g ∈ (2 * ⌈7 / δ⌉₊) • X := by
  obtain ⟨H, hH⟩ := exists_add_eq_of_half_lt_density (half_lt_density_nsmul hX0 hgen hδ hδ1 hδX)
  refine ⟨H, fun g hg => ?_⟩
  obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := hH g hg
  rw [two_mul, add_nsmul]
  exact Set.add_mem_add h₁ h₂

omit [Fintype T] [AddCommGroup T] in
/-- The number of summands in (G2) is at most `14/δ + 2`. -/
theorem two_mul_ceil_le {δ : ℝ} (hδ : 0 < δ) : ((2 * ⌈7 / δ⌉₊ : ℕ) : ℝ) ≤ 14 / δ + 2 := by
  have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 7 / δ by positivity)
  have e : (14 : ℝ) / δ = 2 * (7 / δ) := by ring
  push_cast
  linarith

end TailDensity
