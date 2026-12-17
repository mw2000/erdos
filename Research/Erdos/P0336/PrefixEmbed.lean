import Mathematics.Combinatorics.Additive.TailDensity.Tail
import Research.Erdos.P0336.Prefix

/-!
# Sets of naturals as subsets of `ℤ × Unit`

The density modules work in `ℤ × T` with `T` finite. §4 of `Research/Erdos/P0336/upper-bound.md` applies them
to `G = ℤ`, which is `ℤ × Unit` with one-element fibers. `liftSet Y` is the image of `Y ⊆ ℕ`
under the additive map `n ↦ (n, ())`.

* `liftSet_nsmul`: the image of a sumset is the sumset of the image.
* `window_liftSet`: a window starting at a natural `n` has density
  `windowCount Y n R / R`, the count used by (U).
-/

open Finset TailDensity
open scoped Pointwise

namespace Erdos336Real

/-- The additive embedding `n ↦ (n, ())` of `ℕ` into `ℤ × Unit`. -/
def embed : ℕ →+ ℤ × Unit := (AddMonoidHom.inl ℤ Unit).comp (Nat.castAddMonoidHom ℤ)

@[simp] theorem embed_apply (n : ℕ) : embed n = ((n : ℤ), ()) := rfl

/-- A set of naturals, as a subset of `ℤ × Unit`. -/
def liftSet (Y : Set ℕ) : Set (ℤ × Unit) := embed '' Y

theorem liftSet_mono {Y Y' : Set ℕ} (h : Y ⊆ Y') : liftSet Y ⊆ liftSet Y' :=
  Set.image_mono h

theorem liftSet_nsmul (Y : Set ℕ) (k : ℕ) : liftSet (k • Y) = k • liftSet Y :=
  Set.image_nsmul embed Y k

theorem mem_liftSet_natCast {Y : Set ℕ} {n : ℕ} : ((n : ℤ), ()) ∈ liftSet Y ↔ n ∈ Y := by
  constructor
  · rintro ⟨m, hm, hmn⟩
    have : (m : ℤ) = n := congrArg Prod.fst hmn
    exact (Int.ofNat_inj.1 this) ▸ hm
  · exact fun hn ↦ ⟨n, hn, rfl⟩

theorem count_liftSet (Y : Set ℕ) (n R : ℕ) : count (liftSet Y) n R = windowCount Y n R := by
  classical
  rw [windowCount_eq_sum, count]
  refine sum_congr rfl fun i _ ↦ ?_
  have : ((n : ℤ) + i, ()) ∈ liftSet Y ↔ n + i ∈ Y := by
    rw [← mem_liftSet_natCast]; push_cast; rfl
  by_cases h : n + i ∈ Y <;> simp [fiber, this, h]

/-- A window of `liftSet Y` starting at a natural `n` has density `windowCount Y n R / R`. -/
theorem window_liftSet (Y : Set ℕ) (n R : ℕ) :
    window (liftSet Y) n R = windowCount Y n R / R := by
  simp [window, count_liftSet]

end Erdos336Real
