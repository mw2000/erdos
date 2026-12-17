import Research.Erdos.P0336.RegionQuotientGenerate
import Research.Erdos.P0336.RegionRepresentation

/-!
# The density of the note's `X` in the quotient

This is \"Density in full fibers\" of `Research/Erdos/P0336/upper-bound.md` §1. Let `A` have order at most
`r ≥ 5`, with lifts in an arc of width `w ≤ C/r²`, near-extremal members `u, v`
(`(r - 1) w ≤ r s` for `s = y v - y u`), and lift lattice `{(n, nβ + jd)}` with `d ≥ 1`.
Then `X = rSums` has lower uniform density at least `1/(5C)` in `Q = ℤ × ZMod g`
(`density_rSums_ge`), measured with `DensityTail.density` over full fibers.

For every large `M`, the weak cover writes `M` as a sum of `k ≤ r` members. Padding with
`r - k` copies of `u` gives a lifted `r`-sum whose first coordinate is `M - k u` and
whose vertical coordinate lies in `[-r w, r w]`. Each such coordinate comes from at most
`r + 1` values of `M`, one for each `k`. `card_le_count` then compares an integer window
of length `R_n` with a height window of length `R`. The scale `κ = s/(dg)` cancels the
torsion `g`, and

  `(R d g / s - C₁) ≤ (r + 1)(⌊2 r w / s⌋ + 1) · count X h₀ R`

for a constant `C₁` that depends on `A` but not on `R`. With `d/s ≥ r²/C` and
`(r + 1)(⌊2 r w / s⌋ + 1) ≤ 4 r²`, the window density is at least `1/(4C)` minus an error
that one large `R` makes smaller than `1/(20C)`. This uses `1/r` sums per integer with
the factor `r + 1`, which is looser than the note's `1/r` but still clears `1/(5C)`.
-/

namespace Erdos336.Quotient

variable {A : BasisSet} {y : ℕ → ℝ} {u v : ℕ}

/-- At most `3 r` lifted `r`-sums share a point of `Q`, and `(r + 1)` times that is at most
`4 r²`. -/
theorem mult_bound {r : ℕ} {s w : ℝ} (hr : 5 ≤ r) (spos : 0 < s)
    (gap : ((r : ℝ) - 1) * w ≤ r * s) :
    ((r : ℝ) + 1) * (((⌊2 * ((r : ℝ) * w) / s⌋₊ : ℕ) : ℝ) + 1) ≤ 4 * (r : ℝ) ^ 2 := by
  have rR : (5 : ℝ) ≤ r := by exact_mod_cast hr
  have w2s : w ≤ 2 * s := by nlinarith
  have floorBound : ((⌊2 * ((r : ℝ) * w) / s⌋₊ : ℕ) : ℝ) + 1 ≤ 3 * r := by
    have key : 2 * ((r : ℝ) * w) / s ≤ 3 * r - 1 := by
      rw [div_le_iff₀ spos]
      nlinarith
    have := Nat.floor_le_of_le (n := 3 * r - 1) (by exact_mod_cast (show
      2 * ((r : ℝ) * w) / s ≤ ((3 * r - 1 : ℕ) : ℝ) by push_cast [show 1 ≤ 3 * r by omega]; exact key))
    have cast : ((⌊2 * ((r : ℝ) * w) / s⌋₊ : ℕ) : ℝ) ≤ ((3 * r - 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast [show 1 ≤ 3 * r by omega] at cast
    linarith
  have : ((r : ℝ) + 1) * (((⌊2 * ((r : ℝ) * w) / s⌋₊ : ℕ) : ℝ) + 1) ≤ ((r : ℝ) + 1) * (3 * r) :=
    mul_le_mul_of_nonneg_left floorBound (by positivity)
  nlinarith

/-- Padding a weak-cover representation of `M` with copies of `u` gives a lifted `r`-sum
with first coordinate `M - k u` for some `k ≤ r`, vertical coordinate in `[-r w, r w]`,
and image in `X`. -/
theorem exists_padded_sum {r N₁ : ℕ} {γA w β : ℝ} {d : ℕ} {t j₀ : ℤ} (hu : A u)
    (arc : ∀ a, A a → γA ≤ y a ∧ y a ≤ γA + w)
    (shape : ∀ n z, liftLattice A y u n z ↔ ∃ j : ℤ, z = n * β + j * d)
    (cover : ∀ n ≥ N₁, ∃ k ≤ r, Represents A k n) :
    ∀ M : ℕ, ∃ (k : ℕ) (c : ℤ × ℤ), N₁ ≤ M →
      k ≤ r ∧ c.1 = (M : ℤ) - k * u ∧ |vert β d c| ≤ r * w ∧
        quotientHom t j₀ c ∈ rSums A y u r t j₀ β d := by
  intro M
  by_cases large : N₁ ≤ M
  · obtain ⟨k, kLe, xs₀, length₀, sum₀, members₀⟩ := cover M large
    set xs := xs₀ ++ List.replicate (r - k) u with hxs
    have members : ∀ x ∈ xs, A x := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact members₀ x h
      · exact (List.eq_of_mem_replicate h) ▸ hu
    have length : xs.length = r := by
      simp only [hxs, List.length_append, List.length_replicate, length₀]
      omega
    have sum : xs.sum = M + (r - k) * u := by
      simp only [hxs, List.sum_append, List.sum_replicate, smul_eq_mul, sum₀]
    obtain ⟨j, hj⟩ := (shape _ _).mp (liftLattice_listSum (y := y) (u := u) members)
    rw [length] at hj
    refine ⟨k, ((xs.sum : ℤ) - r * u, j), fun _ => ⟨kLe, ?_, ?_, ?_⟩⟩
    · simp only
      rw [sum]
      push_cast [Nat.cast_sub kLe]
      ring
    · have bounds := liftSum_bounds arc hu members
      rw [length] at bounds
      have vertEq : vert β d ((xs.sum : ℤ) - r * u, j) = (xs.map y).sum - r * y u := by
        unfold vert
        exact hj.symm
      rw [vertEq]
      exact abs_le.mpr ⟨bounds.1, bounds.2⟩
    · exact ⟨xs, length, members, _, rfl, by unfold vert; exact hj.symm, rfl⟩
  · exact ⟨0, 0, fun h => absurd h large⟩

/-- The final comparison: if `Z = R G r²/C` bounds `(r + 1) Fm cR` from below up to `C₁`,
with `(r + 1) Fm ≤ 4 r²` and `C₁ ≤ R/(20 C)`, then `cR ≥ R G/(5 C)`. -/
theorem window_arith {r C R G Fm cR Z C₁ : ℝ} (Cpos : 0 < C) (rR : 5 ≤ r) (gOne : 1 ≤ G)
    (Rpos : 0 < R) (cRnonneg : 0 ≤ cR) (hZ : Z = R * G * r ^ 2 / C)
    (hA : Z - C₁ ≤ (r + 1) * Fm * cR) (mult : (r + 1) * Fm ≤ 4 * r ^ 2)
    (Rbig : 20 * C * C₁ ≤ R) :
    1 / (5 * C) * (R * G) ≤ cR := by
  have Zpos : 0 < Z := by rw [hZ]; positivity
  have hB : (r + 1) * Fm * cR ≤ 4 * r ^ 2 * cR := mul_le_mul_of_nonneg_right mult cRnonneg
  have hC : C₁ ≤ Z / 20 := by
    have small : C₁ ≤ R / (20 * C) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have e : Z / 20 = R / (20 * C) * (G * r ^ 2) := by
      rw [hZ]
      field_simp
    have rSq : (1 : ℝ) ≤ r ^ 2 := by nlinarith
    have big : (1 : ℝ) ≤ G * r ^ 2 := one_le_mul_of_one_le_of_one_le gOne rSq
    have nonneg : (0 : ℝ) ≤ R / (20 * C) := by positivity
    rw [e]
    calc C₁ ≤ R / (20 * C) := small
      _ = R / (20 * C) * 1 := (mul_one _).symm
      _ ≤ R / (20 * C) * (G * r ^ 2) := mul_le_mul_of_nonneg_left big nonneg
  have scale : 4 * r ^ 2 * (1 / (5 * C) * (R * G)) = 4 / 5 * Z := by
    rw [hZ]
    field_simp
  by_contra below
  have lt : cR < 1 / (5 * C) * (R * G) := not_le.mp below
  have := mul_lt_mul_of_pos_left lt (show (0 : ℝ) < 4 * r ^ 2 by positivity)
  linarith

/-- **Density of `X`.** Under §1's hypotheses with `r ≥ 5`, `d(X) ≥ 1/(5C)`. -/
theorem density_rSums_ge {r : ℕ} (hr : 5 ≤ r) (order : OrderAtMost A r)
    {γA w C : ℝ} (Cpos : 0 < C) (arc : ∀ a, A a → γA ≤ y a ∧ y a ≤ γA + w)
    (wLe : w ≤ C / r ^ 2) (hu : A u) (hv : A v) (differ : y u < y v)
    (gap : ((r : ℝ) - 1) * w ≤ r * (y v - y u))
    {β : ℝ} {d : ℕ} (dpos : 0 < d)
    (shape : ∀ n z, liftLattice A y u n z ↔ ∃ j : ℤ, z = n * β + j * d)
    {j₀ : ℤ} (step : y v - y u = ((v : ℤ) - u : ℤ) * β + j₀ * d)
    [NeZero (torsion ((v : ℤ) - u) j₀)] :
    1 / (5 * C) ≤ TailDensity.density (rSums A y u r ((v : ℤ) - u) j₀ β d) := by
  classical
  set t : ℤ := (v : ℤ) - u with ht_def
  set s : ℝ := y v - y u with hs
  set X := rSums A y u r t j₀ β d with hX
  have spos : 0 < s := by rw [hs]; linarith
  have ht : t ≠ 0 := by
    intro zero
    have : v = u := by omega
    subst this
    exact lt_irrefl _ differ
  have dOne : (1 : ℝ) ≤ d := by exact_mod_cast dpos
  have dRpos : (0 : ℝ) < d := by linarith
  have gOne : (1 : ℝ) ≤ torsion t j₀ := by exact_mod_cast torsion_pos (j₀ := j₀) ht
  have rR : (5 : ℝ) ≤ r := by exact_mod_cast hr
  have sLe : s ≤ w := by rw [hs]; linarith [(arc u hu).1, (arc v hv).2]
  have wpos : 0 < w := by linarith
  -- `s r² ≤ C`, so `d / s ≥ r² / C`.
  have srC : s * (r : ℝ) ^ 2 ≤ C := by
    have wr : w * (r : ℝ) ^ 2 ≤ C := (le_div_iff₀ (by positivity)).mp wLe
    nlinarith [mul_le_mul_of_nonneg_right sLe (sq_nonneg (r : ℝ))]
  have dsBound : (r : ℝ) ^ 2 / C ≤ d / s := by
    rw [div_le_div_iff₀ Cpos spos]
    nlinarith
  have multBound := mult_bound hr spos gap
  -- Lifted `r`-sums from the weak cover.
  obtain ⟨N₁, cover⟩ := order
  have pick := exists_padded_sum (β := β) (t := t) (j₀ := j₀) hu arc shape cover
  choose kOf cOf spec using pick
  -- Constants: the scale `κ`, the edge `E`, the loss `C₁`, and the window length `R`.
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = s / (d * torsion t j₀) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = |(t : ℝ)| * (r * w) / s := ⟨_, rfl⟩
  have κpos : 0 < κ := by rw [hκ]; positivity
  have Enonneg : 0 ≤ E := by rw [hE]; positivity
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 2 * E + 2 + r * u := ⟨_, rfl⟩
  have C₁nonneg : 0 ≤ C₁ := by rw [hC₁]; positivity
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌈20 * C * C₁ + κ * (2 * E + 1)⌉₊ + 1 := ⟨_, rfl⟩
  have Rbig : 20 * C * C₁ + κ * (2 * E + 1) < R := by
    rw [hR]
    push_cast
    linarith [Nat.le_ceil (20 * C * C₁ + κ * (2 * E + 1))]
  have Rpos : 0 < R := by omega
  apply TailDensity.le_density
  refine ⟨R, Rpos, Filter.eventually_atTop.mpr ⟨⌈κ * N₁⌉, fun h₀ hh => ?_⟩⟩
  have h₀big : κ * N₁ ≤ h₀ := Int.ceil_le.mp hh
  -- The integer window `[N, N + R_n)` whose heights fit in `[h₀, h₀ + R)`.
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = ⌈(h₀ : ℝ) / κ + E⌉ := ⟨_, rfl⟩
  have NLow : (h₀ : ℝ) / κ + E ≤ N := hN ▸ Int.le_ceil _
  have NHigh : (N : ℝ) < h₀ / κ + E + 1 := hN ▸ Int.ceil_lt_add_one _
  have h₀κ : (N₁ : ℝ) ≤ h₀ / κ := by
    rw [le_div_iff₀ κpos]
    linarith
  have NgeN₁ : (N₁ : ℤ) ≤ N := by
    have : (N₁ : ℝ) ≤ N := by linarith
    exact_mod_cast this
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((h₀ : ℝ) + R) / κ - E - N := ⟨_, rfl⟩
  have Rκ : 2 * E + 1 < (R : ℝ) / κ := by
    rw [lt_div_iff₀ κpos]
    nlinarith
  have xLow : (R : ℝ) / κ - 2 * E - 1 < x := by
    rw [hx, add_div]
    linarith
  have xpos : 0 < x := by linarith
  obtain ⟨Rn, hRn⟩ : ∃ Rn : ℕ, Rn = ⌈x⌉₊ - 1 := ⟨_, rfl⟩
  have ceilOne : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.mpr xpos
  have RnCast : (Rn : ℝ) = ⌈x⌉₊ - 1 := by
    rw [hRn, Nat.cast_sub ceilOne]
    simp
  have RnLt : (Rn : ℝ) < x := by
    have := Nat.ceil_lt_add_one xpos.le
    linarith
  have RnGe : x - 1 ≤ Rn := by
    have := Nat.le_ceil x
    linarith
  have start : (h₀ : ℝ) ≤ s / (d * torsion t j₀) * (N - |(t : ℝ)| * (r * w) / s) := by
    rw [← hκ, ← hE]
    have h' : (h₀ : ℝ) / κ ≤ N - E := by linarith
    rw [div_le_iff₀ κpos] at h'
    linarith
  have finish : s / (d * torsion t j₀) * (N + Rn + |(t : ℝ)| * (r * w) / s) < h₀ + R := by
    rw [← hκ, ← hE]
    have h' : (N : ℝ) + Rn + E < ((h₀ : ℝ) + R) / κ := by linarith
    rw [lt_div_iff₀ κpos] at h'
    linarith
  -- The sums that land in that window.
  set Ms := Finset.Ico (N.toNat + r * u) (N.toNat + Rn) with hMs
  set F := Ms.image cOf with hF
  have inside : ∀ c ∈ F, N ≤ c.1 ∧ c.1 < N + Rn ∧ |vert β d c| ≤ r * w ∧
      quotientHom t j₀ c ∈ X := by
    intro c hc
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hc
    rw [hMs, Finset.mem_Ico] at hM
    have M1 : (N.toNat : ℤ) + r * u ≤ M := by exact_mod_cast hM.1
    have M2 : (M : ℤ) < N.toNat + Rn := by exact_mod_cast hM.2
    obtain ⟨kLe, first, bound, mem⟩ := spec M (by omega)
    have ku : (kOf M : ℤ) * u ≤ r * u := by exact_mod_cast Nat.mul_le_mul_right u kLe
    have kuNonneg : (0 : ℤ) ≤ (kOf M : ℤ) * u := by positivity
    refine ⟨?_, ?_, bound, mem⟩ <;> rw [first] <;> omega
  have countBound := card_le_count ht dRpos spos step X start finish F inside
  have fibers : Ms.card ≤ (r + 1) * F.card := by
    refine Finset.card_le_mul_card_image Ms (r + 1) fun c _ => ?_
    calc (Ms.filter fun M => cOf M = c).card ≤ (Finset.range (r + 1)).card := by
          refine Finset.card_le_card_of_injOn kOf (fun M hM => ?_) (fun M hM M' hM' same => ?_)
          · rw [Finset.mem_coe, Finset.mem_filter, hMs, Finset.mem_Ico] at hM
            have M1 : (N.toNat : ℤ) + r * u ≤ M := by exact_mod_cast hM.1.1
            have := (spec M (by omega)).1
            rw [Finset.mem_coe, Finset.mem_range]
            omega
          · rw [Finset.mem_coe, Finset.mem_filter, hMs, Finset.mem_Ico] at hM hM'
            have M1 : (N.toNat : ℤ) + r * u ≤ M := by exact_mod_cast hM.1.1
            have M1' : (N.toNat : ℤ) + r * u ≤ M' := by exact_mod_cast hM'.1.1
            have first := (spec M (by omega)).2.1
            have first' := (spec M' (by omega)).2.1
            rw [hM.2] at first
            rw [hM'.2, ← same] at first'
            have : (M : ℤ) = M' := by linarith
            exact_mod_cast this
      _ = r + 1 := Finset.card_range _
  have MsCard : Rn ≤ Ms.card + r * u := by
    rw [hMs, Nat.card_Ico]
    omega
  have natChain : Rn ≤ (r + 1) * ((⌊2 * ((r : ℝ) * w) / s⌋₊ + 1) *
      TailDensity.count X h₀ R) + r * u :=
    MsCard.trans (Nat.add_le_add_right (fibers.trans (Nat.mul_le_mul_left _ countBound)) _)
  have realChain : (Rn : ℝ) ≤ ((r : ℝ) + 1) * ((((⌊2 * ((r : ℝ) * w) / s⌋₊ : ℕ) : ℝ) + 1) *
      (TailDensity.count X h₀ R : ℝ)) + r * u := by
    exact_mod_cast natChain
  -- The window density.
  rw [TailDensity.le_window_iff Rpos, ZMod.card]
  set cR : ℝ := (TailDensity.count X h₀ R : ℝ) with hcR
  set G : ℝ := (torsion t j₀ : ℝ) with hG
  set Fm : ℝ := ((⌊2 * ((r : ℝ) * w) / s⌋₊ : ℕ) : ℝ) + 1 with hFm
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = R * G * (r : ℝ) ^ 2 / C := ⟨_, rfl⟩
  have cRnonneg : 0 ≤ cR := by rw [hcR]; positivity
  have RκZ : Z ≤ (R : ℝ) / κ := by
    have e1 : (R : ℝ) / κ = (R * G) * (d / s) := by
      rw [hκ, hG]
      field_simp
    have e2 : Z = (R * G) * ((r : ℝ) ^ 2 / C) := by
      rw [hZ]
      ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left dsBound (by positivity)
  have hA : Z - C₁ ≤ ((r : ℝ) + 1) * Fm * cR := by
    rw [hC₁]
    linarith [realChain, RnGe, xLow, RκZ]
  have edge : 0 ≤ κ * (2 * E + 1) := mul_nonneg κpos.le (by linarith)
  exact window_arith Cpos rR gOne (by exact_mod_cast Rpos) cRnonneg hZ hA multBound
    (by linarith)

end Erdos336.Quotient
