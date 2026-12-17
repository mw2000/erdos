import Research.Erdos.P0336.TwoResidue

/-! Two-residue witnesses for the known small values, checked by computation.

`h(2) = 4` is due to Erdős and Graham (1980) and `h(3) = 7` to Nash (1993).
We prove only the lower bounds: the residues `{1, 4}` mod `5` and `{1, 6}`
mod `8` attain them with least variable orders `2` and `3`. -/

namespace Erdos336

theorem attainableLeast_two_four : AttainableLeast 2 4 := by
  have cover : CoversResidues 5 3 2 := by unfold CoversResidues Reaches; decide
  refine ⟨twoResidue 5 3, ⟨orderAtMost_of_covers (by decide) cover, ?_⟩, ?_⟩
  · intro j short order
    have miss : ¬ ∃ t ≤ 1, 0 < t ∧ Reaches 5 3 t 0 := by unfold Reaches; decide
    exact not_orderAtMost_of_miss (by decide) miss (order.mono (by omega))
  · have inverse : 3 * 2 % 5 = 1 := by decide
    exact ⟨coversExactly_of_inverse (by decide) inverse,
      fun _ short => not_coversExactly_of_inverse (by decide) inverse short⟩

theorem attainableLeast_three_seven : AttainableLeast 3 7 := by
  have cover : CoversResidues 8 5 3 := by unfold CoversResidues Reaches; decide
  refine ⟨twoResidue 8 5, ⟨orderAtMost_of_covers (by decide) cover, ?_⟩, ?_⟩
  · intro j short order
    have miss : ¬ ∃ t ≤ 2, 0 < t ∧ Reaches 8 5 t 0 := by unfold Reaches; decide
    exact not_orderAtMost_of_miss (by decide) miss (order.mono (by omega))
  · have inverse : 5 * 5 % 8 = 1 := by decide
    exact ⟨coversExactly_of_inverse (by decide) inverse,
      fun _ short => not_coversExactly_of_inverse (by decide) inverse short⟩

end Erdos336
