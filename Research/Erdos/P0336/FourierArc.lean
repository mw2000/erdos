import Research.Erdos.P0336.FourierArcLift

/-!
# A short interval with near-extremal endpoints

§1 of `Research/Erdos/P0336/upper-bound.md` takes lifts of `A` in an arc of width `w` and two
members `u, v` whose lift difference `s = y v - y u` satisfies `s ≥ (1 - 1/r) w`. Then `w` is
essentially the actual diameter of the lifts, and `d / s` is controlled by `d / w`.

* `exists_near_extremal`: bounded lifts with two distinct values have an interval
  `[γ, γ + w]` from their infimum to their supremum. For any `0 < η ≤ 1` there are members
  `u, v` with `y u < y v` and `(1 - η) w < y v - y u`. This avoids assuming the supremum is
  attained.
* `exists_arc_of_thin_character`: a character `θ` with `‖θ‖ ≥ δ > 0` and `‖b θ‖ ≤ ε` on
  `B = A - min A`, for `A` with finite exact order, gives a real `θr` representing `θ`,
  lifts `y a = a θr + j`, an interval of width `0 < w ≤ 2ε`, and near-extremal members
  `u, v`. These are the hypotheses of `RegionBasis`.
* `OrderAtMost.three_div_le_of_thin_character`: feeding them to
  `OrderAtMost.three_div_le_of_thinCharacter` gives `3 / w ≤ (r + 2)²`, as a check that
  the interfaces compose.

Building §1's lattice, including its vertical kernel `d`, belongs to the geometry
modules. Producing `ε` from the prefix sets belongs to the `L¹` defect modules.
-/

open Erdos336

namespace Erdos336Real

/-- **Near-extremal endpoints.** Bounded lifts with two distinct values fit in
`[γ, γ + w]` with `0 < w ≤ hi - lo`, and some members satisfy
`(1 - η) w < y v - y u` and `y u < y v`. -/
theorem exists_near_extremal {A : BasisSet} {y : ℕ → ℝ} {lo hi : ℝ}
    (bounds : ∀ a, A a → lo ≤ y a ∧ y a ≤ hi) {u₀ v₀ : ℕ} (hu₀ : A u₀) (hv₀ : A v₀)
    (lt : y u₀ < y v₀) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ γ w : ℝ, ∃ u v : ℕ, A u ∧ A v ∧ 0 < w ∧ w ≤ hi - lo ∧
      (∀ a, A a → γ ≤ y a ∧ y a ≤ γ + w) ∧ y u < y v ∧ (1 - η) * w < y v - y u := by
  set S : Set ℝ := {t | ∃ a, A a ∧ y a = t} with hS
  have mem : ∀ a, A a → y a ∈ S := fun a ha ↦ ⟨a, ha, rfl⟩
  have ne : S.Nonempty := ⟨_, mem u₀ hu₀⟩
  have above : BddAbove S := ⟨hi, by rintro _ ⟨a, ha, rfl⟩; exact (bounds a ha).2⟩
  have below : BddBelow S := ⟨lo, by rintro _ ⟨a, ha, rfl⟩; exact (bounds a ha).1⟩
  have leSup : ∀ a, A a → y a ≤ sSup S := fun a ha ↦ le_csSup above (mem a ha)
  have infLe : ∀ a, A a → sInf S ≤ y a := fun a ha ↦ csInf_le below (mem a ha)
  have hiBound : sSup S ≤ hi := csSup_le ne (by rintro _ ⟨a, ha, rfl⟩; exact (bounds a ha).2)
  have loBound : lo ≤ sInf S := le_csInf ne (by rintro _ ⟨a, ha, rfl⟩; exact (bounds a ha).1)
  set w := sSup S - sInf S with hw
  have wpos : 0 < w := by linarith [leSup v₀ hv₀, infLe u₀ hu₀]
  have ηw : 0 < η * w := mul_pos hη wpos
  obtain ⟨_, ⟨v, hv, rfl⟩, vBig⟩ :=
    exists_lt_of_lt_csSup ne (by linarith : sSup S - η * w / 2 < sSup S)
  obtain ⟨_, ⟨u, hu, rfl⟩, uSmall⟩ :=
    exists_lt_of_csInf_lt ne (by linarith : sInf S < sInf S + η * w / 2)
  have gap : (1 - η) * w < y v - y u := by linarith
  have nonneg : 0 ≤ (1 - η) * w := mul_nonneg (by linarith) wpos.le
  exact ⟨sInf S, w, u, v, hu, hv, wpos, by linarith,
    fun a ha ↦ ⟨infLe a ha, by linarith [leSup a ha]⟩, by linarith, gap⟩

/-- **From the limiting character to lifts in a short interval.** -/
theorem exists_arc_of_thin_character {A : BasisSet} {k : ℕ} (covers : CoversExactly A k)
    {a₀ : ℕ} (hmin : ∀ a, A a → a₀ ≤ a) {θ : UnitAddCircle} {δ ε η : ℝ} (hδ : 0 < δ)
    (far : δ ≤ ‖θ‖) (near : ∀ b, A (a₀ + b) → ‖b • θ‖ ≤ ε) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ (θr : ℝ) (y : ℕ → ℝ) (γ w : ℝ) (u v : ℕ),
      (θr : UnitAddCircle) = θ ∧ (∀ a, A a → ∃ j : ℤ, y a = a * θr + j) ∧
      (∀ a, A a → γ ≤ y a ∧ y a ≤ γ + w) ∧ 0 < w ∧ w ≤ 2 * ε ∧
      A u ∧ A v ∧ y u < y v ∧ (1 - η) * w < y v - y u := by
  obtain ⟨θr, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have notInt : ∀ m : ℤ, θr ≠ m := by
    intro m hm
    have zero : ((θr : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨m, by rw [hm]; simp⟩
    have : ‖((θr : ℝ) : UnitAddCircle)‖ = 0 := by rw [zero, norm_zero]
    change δ ≤ ‖((θr : ℝ) : UnitAddCircle)‖ at far
    linarith
  have lift : ∀ a, A a → ∃ j : ℤ, liftOf θr a₀ a = a * θr + j := fun a _ ↦ liftOf_eq θr a₀ a
  have bounds : ∀ a, A a → a₀ * θr - ε ≤ liftOf θr a₀ a ∧ liftOf θr a₀ a ≤ a₀ * θr + ε :=
    fun a ha ↦ liftOf_mem hmin near ha
  obtain ⟨u₀, v₀, hu₀, hv₀, lt⟩ := exists_lt_of_coversExactly covers lift notInt
  obtain ⟨γ, w, u, v, hu, hv, wpos, wLe, arc, uv, gap⟩ :=
    exists_near_extremal bounds hu₀ hv₀ lt hη hη1
  exact ⟨θr, liftOf θr a₀, γ, w, u, v, rfl, lift, arc, wpos, by linarith, hu, hv, uv, gap⟩

/-- The arc composes with `RegionBasis`: the lifts give `3 / w ≤ (r + 2)²`, so a
limiting character cannot be thinner than `3 / (2 (r + 2)²)`. -/
theorem OrderAtMost.three_div_le_of_thin_character {A : BasisSet} {r k : ℕ}
    (order : OrderAtMost A r) (covers : CoversExactly A k) {a₀ : ℕ}
    (hmin : ∀ a, A a → a₀ ≤ a) {θ : UnitAddCircle} {δ ε : ℝ} (hδ : 0 < δ)
    (far : δ ≤ ‖θ‖) (near : ∀ b, A (a₀ + b) → ‖b • θ‖ ≤ ε) :
    3 / (2 * ε) ≤ ((r : ℝ) + 2) ^ 2 := by
  obtain ⟨θr, y, γ, w, u, v, -, lift, arc, wpos, wLe, hu, hv, uv, -⟩ :=
    exists_arc_of_thin_character covers hmin hδ far near one_pos le_rfl
  have bound := order.three_div_le_of_thinCharacter lift arc hu hv uv
  exact le_trans (div_le_div_of_nonneg_left (by norm_num) wpos wLe) bound

end Erdos336Real
