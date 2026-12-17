import Mathematics.Analysis.Fourier.ZMod.Limit
import Research.Erdos.P0336.PrefixDefect
import Research.Erdos.P0336.PrefixPigeonhole
import Research.Erdos.P0336.PrefixUniform

/-!
# Diverging moduli and the limiting character

Step 4 of §4 of `Research/Erdos/P0336/upper-bound.md` runs Steps 1–3 for infinitely many bad integers and
passes to a limit. `exists_thin_character_of_prefix` does this for any `B ∋ 0`:

* for each `i`, a bad integer `n ≥ i` outside `K • B` gives a modulus `h ∈ r • B` with
  `4h ≤ n ≤ 5h`, so the moduli diverge;
* the pigeonhole over `t ∈ [t₀, t₀ + m)` gives an increment of at most `h / m`;
* `exists_large_coeff_far_of_prefix` gives a large coefficient at a far frequency;
* `sum_abs_ind_sub_le` bounds the translation defect by `2 (h / m + b)`;
* `exists_thin_character` takes the limit, with `M = c² / 6` and `η = 1 / m`.

The result is `θ` with `‖θ‖ ≥ c² / (6 π L)` and `‖b θ‖ ≤ 3 / (m c²)` for every `b ∈ B`.
-/

open Finset Filter Real ZModFourier
open scoped Pointwise ZMod

namespace Erdos336Real

/-- **Steps 1–4 of §4 for a set `B ∋ 0`.** Uniform density (U) for `t₀ • B`, bounded gaps of
`r • B`, arbitrarily large integers outside `K • B`, and `4 (t₀ + m − 1) + 5 r ≤ K` give a
character that is far from zero and nearly trivial on `B`. -/
theorem exists_thin_character_of_prefix {B : Set ℕ} (h0 : 0 ∈ B) {t₀ m r K L G : ℕ} {c : ℝ}
    (hc : 0 < c) (hL : 0 < L) (hm : 0 < m)
    (hU : ∀ x, L ≤ x → c * L ≤ windowCount (t₀ • B) x L)
    (gaps : ∀ x, G ≤ x → ∃ q ∈ r • B, x ≤ q ∧ q < x + G)
    (bad : ∀ N, ∃ n, N ≤ n ∧ n ∉ K • B) (hK : 4 * (t₀ + m - 1) + 5 * r ≤ K) :
    ∃ θ : UnitAddCircle, c ^ 2 / (6 * π * L) ≤ ‖θ‖ ∧
      ∀ b ∈ B, ‖b • θ‖ ≤ 3 / (m * c ^ 2) := by
  -- A bad integer `n ≥ i` and a modulus `h ∈ r • B` with `4h ≤ n ≤ 5h` and `14 L ≤ h`.
  have modulus : ∀ i, ∃ h n, i ≤ n ∧ n ∉ K • B ∧ h ∈ r • B ∧ 4 * h ≤ n ∧ n ≤ 5 * h ∧
      14 * L ≤ h := by
    intro i
    obtain ⟨n, hn, hnK⟩ := bad (i + 20 * G + 70 * L)
    obtain ⟨h, hh, h4, h5⟩ := exists_mem_between gaps (n := n) (by omega)
    exact ⟨h, n, by omega, hnK, hh, h4, h5, by omega⟩
  choose h n hin hnK hh h4 h5 hLh using modulus
  haveI : ∀ i, NeZero (h i) := fun i ↦ ⟨by have := hLh i; omega⟩
  -- A step `t` with a small increment, then a large coefficient at a far frequency.
  have step : ∀ i, ∃ t, t₀ ≤ t ∧ t < t₀ + m ∧
      m * (prefixSet ((t + 1) • B) (h i) \ prefixSet (t • B) (h i)).card ≤ h i := by
    intro i
    simpa [ZMod.card] using exists_small_increment (fun t ↦ prefixSet (t • B) (h i))
      (prefixSet_nsmul_mono h0) t₀ hm
  choose t ht₀ htm hinc using step
  have coeff : ∀ i, ∃ k : ZMod (h i), c ^ 2 / (6 * π * L) ≤ circDist k ∧
      (h i : ℝ) * (c ^ 2 / 6) ≤ ‖𝓕 (fun x ↦ (ind (prefixSet (t i • B) (h i)) x : ℂ)) k‖ :=
    fun i ↦ exists_large_coeff_far_of_prefix h0 hc hL hU (ht₀ i) (by have := htm i; omega) (hh i) (h4 i)
      (h5 i) (hnK i) (hLh i)
  choose k far large using coeff
  -- The moduli diverge, since `i ≤ 5 h i`.
  have hN : Tendsto (fun i ↦ (h i : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun i ↦ ?_)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num : (0 : ℝ) < 5))
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (hin i).trans (h5 i) |>.trans_eq (mul_comm _ _)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have increment : ∀ i, ((prefixSet ((t i + 1) • B) (h i) \ prefixSet (t i • B) (h i)).card : ℝ)
      ≤ h i * (1 / m) := by
    intro i
    rw [mul_one_div, le_div_iff₀ hm', mul_comm]
    exact_mod_cast hinc i
  obtain ⟨θ, hθ, near⟩ := exists_thin_character hN (fun i ↦ ind (prefixSet (t i • B) (h i))) k
    (by positivity : (0 : ℝ) < c ^ 2 / 6) (Eventually.of_forall large)
    (Eventually.of_forall far) B
    fun _ hb ↦ Eventually.of_forall fun i ↦ sum_abs_ind_sub_le hb (increment i)
  refine ⟨θ, hθ, fun b hb ↦ (near b hb).trans_eq ?_⟩
  field_simp
  ring

end Erdos336Real
