import Research.Erdos.P0336.Attainment
import Research.Erdos.P0336.LeastOrder

/-!
# Attainment for the least-order formulation

Erdős and Graham's `g(s)` maximizes the exact order over bases whose least
variable order is exactly `s`. Unlike the at-most version, that set can be
empty for some `s` without a construction, so attainment here needs one
witness basis. Each witness also bounds the at-most maximum `h` from below
at every `r ≥ s`, which is the form a lower-bound construction can use.
-/

namespace Erdos336

variable {s k : Nat}

/-- One witness with least order `s` gives a largest exact order for `s`. -/
theorem AttainableLeast.greatest (witness : AttainableLeast s k) :
    ∃ m, AttainableLeast s m ∧ ∀ j, AttainableLeast s j → j ≤ m :=
  exists_greatest (AttainableLeast s) witness _
    fun _ ⟨A, least, exactOrder⟩ => Attainable.le ⟨A, least.1, exactOrder⟩

/-- A least-order witness at `s` lower-bounds the at-most maximum at each `r ≥ s`. -/
theorem AttainableLeast.le_extremal {h : Nat → Nat} (extremal : Extremal h)
    (witness : AttainableLeast s k) {r : Nat} (bound : s ≤ r) (large : 2 ≤ r) :
    k ≤ h r :=
  (extremal r large).2 k (attainable_iff_least.mpr ⟨s, bound, witness⟩)

end Erdos336
