import Erdos336.TriangleArithmetic
import Erdos336.OneThird
import Erdos336.UniformBound

/-!
# Corner removal: a triangle covering bound for subgroups of `ℤ²`

This is the corner-removal argument from the proposed upper bound, carried
out on integer points. Let `Λ` be a subgroup of `ℤ²` such that every integer
point is congruent to one with `x, y ≥ 0` and `x + y ≤ H`. Then any `n`
pairwise incongruent points satisfy `3 n ≤ (H + 2)²`
(`PlaneLattice.three_mul_le_of_triangleCovers`).

In every class we select the point of the quadrant that comes first by
`x + y`, then by `x`. A point is selected exactly when it lies on or above no
lattice vector that comes after zero in this order (`KeyPositive`). Let `W`
be the least first coordinate of such a vector with second coordinate at most
zero, and `V` the symmetric bound. Every selected point lies in
`[0, W) × [0, V)`. If some vector with both coordinates positive lies inside
the rectangle, the one with the least first coordinate, `(u, v)`, removes the
corner `[u, W) × [v, V)`. Otherwise take `(u, v) = (W, V)`. The corners
`(u - 1, V - 1)` and `(W - 1, v - 1)` are themselves selected, so they lie in
the triangle. That gives `u + V ≤ H + 2` and `W + v ≤ H + 2`, and
`lShape_area_le` finishes.

The `+ 2` is the price of counting integer points: the integer triangle of
side `H` covers the same points as the real triangle of side `H + 2` minus
its boundary layer. The bound is sharp: `{0, 1, 2}` modulo `3` with `H = 1`
gives `3 · 3 = 9 = (1 + 2)²` (`cyclic_triangle_sharp`).
-/

namespace Erdos336

/-- A subgroup of `ℤ²`, given by its membership predicate. -/
structure PlaneLattice where
  Mem : Int → Int → Prop
  zero_mem : Mem 0 0
  add_mem : ∀ {a b c d}, Mem a b → Mem c d → Mem (a + c) (b + d)
  neg_mem : ∀ {a b}, Mem a b → Mem (-a) (-b)

/-- `(a, b)` comes after zero when ordered by `a + b`, then by `a`. -/
def KeyPositive (a b : Int) : Prop := 0 < a + b ∨ (a + b = 0 ∧ 0 < a)

/-- Among `m` and the naturals below it, some least one satisfies `P`. -/
theorem exists_least {P : Nat → Prop} (m : Nat) (holds : P m) :
    ∃ k, P k ∧ ∀ j < k, ¬ P j := by
  by_cases smaller : ∃ j < m, P j
  · obtain ⟨j, lt, pj⟩ := smaller
    exact exists_least j pj
  · exact ⟨m, holds, fun j lt pj => smaller ⟨j, lt, pj⟩⟩
termination_by m

namespace PlaneLattice

variable (Λ : PlaneLattice) {x y x' y' x'' y'' H : Int}

/-- Points differ by a lattice vector. -/
def Congr (x y x' y' : Int) : Prop := Λ.Mem (x - x') (y - y')

/-- The first point of its class in the quadrant: no lattice vector of positive
key lies weakly below and to the left of it. -/
def Selected (x y : Int) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ ∀ a b, Λ.Mem a b → KeyPositive a b → ¬ (a ≤ x ∧ b ≤ y)

/-- Every integer point is congruent to one in the triangle `x, y ≥ 0`, `x + y ≤ H`. -/
def TriangleCovers (H : Int) : Prop :=
  ∀ x y, ∃ x' y', 0 ≤ x' ∧ 0 ≤ y' ∧ x' + y' ≤ H ∧ Λ.Congr x y x' y'

variable {Λ}

theorem mem_of_eq {a b a' b' : Int} (mem : Λ.Mem a b) (first : a = a') (second : b = b') :
    Λ.Mem a' b' := first ▸ second ▸ mem

theorem Congr.refl (x y : Int) : Λ.Congr x y x y :=
  mem_of_eq Λ.zero_mem (by omega) (by omega)

theorem Congr.symm (c : Λ.Congr x y x' y') : Λ.Congr x' y' x y :=
  mem_of_eq (Λ.neg_mem c) (by omega) (by omega)

theorem Congr.trans (c : Λ.Congr x y x' y') (c' : Λ.Congr x' y' x'' y'') :
    Λ.Congr x y x'' y'' :=
  mem_of_eq (Λ.add_mem c c') (by omega) (by omega)

/-- A quadrant point that is not selected lies above some lattice vector of
positive key. -/
theorem exists_below_of_not_selected (xNonneg : 0 ≤ x) (yNonneg : 0 ≤ y)
    (notSelected : ¬ Λ.Selected x y) :
    ∃ a b, Λ.Mem a b ∧ KeyPositive a b ∧ a ≤ x ∧ b ≤ y :=
  Classical.byContradiction fun none =>
    notSelected ⟨xNonneg, yNonneg, fun a b mem key below =>
      none ⟨a, b, mem, key, below.1, below.2⟩⟩

/-- Subtracting such vectors strictly lowers `(x + y, x)`, so every quadrant
point is congruent to a selected point with no larger coordinate sum. -/
theorem exists_selected (x y : Int) (xNonneg : 0 ≤ x) (yNonneg : 0 ≤ y) :
    ∃ x' y', Λ.Selected x' y' ∧ Λ.Congr x y x' y' ∧ x' + y' ≤ x + y := by
  by_cases selected : Λ.Selected x y
  · exact ⟨x, y, selected, Congr.refl x y, Int.le_refl _⟩
  · obtain ⟨a, b, mem, key, aBelow, bBelow⟩ :=
      exists_below_of_not_selected xNonneg yNonneg selected
    have lower : (x - a + (y - b)).toNat < (x + y).toNat ∨
        ((x - a + (y - b)).toNat = (x + y).toNat ∧ (x - a).toNat < x.toNat) := by
      unfold KeyPositive at key
      omega
    obtain ⟨x', y', selected', c, sum⟩ :=
      exists_selected (x - a) (y - b) (by omega) (by omega)
    refine ⟨x', y', selected', Congr.trans (mem_of_eq mem (by omega) (by omega)) c, ?_⟩
    unfold KeyPositive at key
    omega
termination_by ((x + y).toNat, x.toNat)
decreasing_by
  rcases lower with fewer | ⟨same, fewer⟩
  · exact Prod.Lex.left _ _ fewer
  · rw [same]
    exact Prod.Lex.right _ fewer

/-- A class has at most one selected point. -/
theorem selected_unique (selected : Λ.Selected x y) (selected' : Λ.Selected x' y')
    (c : Λ.Congr x y x' y') : x = x' ∧ y = y' := by
  apply Classical.byContradiction
  intro distinct
  have := selected.1
  have := selected.2.1
  have := selected'.1
  have := selected'.2.1
  have : KeyPositive (x - x') (y - y') ∨ KeyPositive (x' - x) (y' - y) := by
    unfold KeyPositive
    omega
  rcases this with key | key
  · exact selected.2.2 _ _ c key ⟨by omega, by omega⟩
  · exact selected'.2.2 _ _ c.symm key ⟨by omega, by omega⟩

section Covering

variable (cover : Λ.TriangleCovers H)
include cover

/-- Every integer point is congruent to a selected point. -/
theorem exists_selected_rep (x y : Int) : ∃ x' y', Λ.Selected x' y' ∧ Λ.Congr x y x' y' := by
  obtain ⟨x₀, y₀, xNonneg, yNonneg, _, c⟩ := cover x y
  obtain ⟨x', y', selected, c', _⟩ := exists_selected x₀ y₀ xNonneg yNonneg
  exact ⟨x', y', selected, c.trans c'⟩

/-- Selected points lie in the triangle. -/
theorem selected_sum_le (selected : Λ.Selected x y) : x + y ≤ H := by
  obtain ⟨x₀, y₀, xNonneg, yNonneg, inTriangle, c⟩ := cover x y
  obtain ⟨x', y', selected', c', sum⟩ := exists_selected x₀ y₀ xNonneg yNonneg
  have := selected_unique selected selected' (c.trans c')
  omega

theorem height_nonneg : 0 ≤ H := by
  obtain ⟨_, _, _, _, _, _⟩ := cover 0 0
  omega

/-- The bound `W` exists: `(H + 1, 0)` is not selected, so some lattice vector of
positive key has second coordinate at most zero. Take the least first
coordinate among those. -/
theorem exists_width : ∃ W : Nat, 0 < W ∧
    (∃ b, Λ.Mem W b ∧ KeyPositive W b ∧ b ≤ 0) ∧
    ∀ a b, Λ.Mem a b → KeyPositive a b → b ≤ 0 → (W : Int) ≤ a := by
  have := height_nonneg cover
  have notSelected : ¬ Λ.Selected (H + 1) 0 := fun s => by
    have := selected_sum_le cover s
    omega
  obtain ⟨a, b, mem, key, _, bBelow⟩ :=
    exists_below_of_not_selected (by omega) (Int.le_refl 0) notSelected
  obtain ⟨W, ⟨b', memW, keyW, b'Below⟩, least⟩ :=
    exists_least (P := fun k => ∃ b, Λ.Mem k b ∧ KeyPositive k b ∧ b ≤ 0) a.toNat
      ⟨b, mem_of_eq mem (by unfold KeyPositive at key; omega) rfl,
        by unfold KeyPositive at key ⊢; omega, bBelow⟩
  refine ⟨W, by unfold KeyPositive at keyW; omega, ⟨b', memW, keyW, b'Below⟩, ?_⟩
  intro a b mem key bBelow
  apply Classical.byContradiction
  intro lt
  have positive : 0 < a := by unfold KeyPositive at key; omega
  exact least a.toNat (by omega)
    ⟨b, mem_of_eq mem (by unfold KeyPositive at key; omega) rfl,
      by unfold KeyPositive at key ⊢; omega, bBelow⟩

/-- The bound `V`, symmetric to `W`. -/
theorem exists_height : ∃ V : Nat, 0 < V ∧
    (∃ a, Λ.Mem a V ∧ KeyPositive a V ∧ a ≤ 0) ∧
    ∀ a b, Λ.Mem a b → KeyPositive a b → a ≤ 0 → (V : Int) ≤ b := by
  have := height_nonneg cover
  have notSelected : ¬ Λ.Selected 0 (H + 1) := fun s => by
    have := selected_sum_le cover s
    omega
  obtain ⟨a, b, mem, key, aBelow, _⟩ :=
    exists_below_of_not_selected (Int.le_refl 0) (by omega) notSelected
  obtain ⟨V, ⟨a', memV, keyV, a'Below⟩, least⟩ :=
    exists_least (P := fun k => ∃ a, Λ.Mem a k ∧ KeyPositive a k ∧ a ≤ 0) b.toNat
      ⟨a, mem_of_eq mem rfl (by unfold KeyPositive at key; omega),
        by unfold KeyPositive at key ⊢; omega, aBelow⟩
  refine ⟨V, by unfold KeyPositive at keyV; omega, ⟨a', memV, keyV, a'Below⟩, ?_⟩
  intro a b mem key aBelow
  apply Classical.byContradiction
  intro lt
  have positive : 0 < b := by unfold KeyPositive at key; omega
  exact least b.toNat (by omega)
    ⟨a, mem_of_eq mem rfl (by unfold KeyPositive at key; omega),
      by unfold KeyPositive at key ⊢; omega, aBelow⟩

end Covering

theorem keyPositive_or_neg {a b : Int} (nonzero : a ≠ 0 ∨ b ≠ 0) :
    KeyPositive a b ∨ KeyPositive (-a) (-b) := by
  unfold KeyPositive
  omega

/-- The removed corner. If some lattice vector with both coordinates positive lies
in `[0, W) × [0, V)`, take the one with the least first coordinate, `(u, v)`.
Every other such vector lies weakly above and to the right of it: otherwise
their difference, oriented to have positive key, would undercut `W` or `V`.
If there is none, take `(u, v) = (W, V)`, and no corner is removed. -/
theorem exists_corner {W V : Nat} (widthPos : 0 < W) (heightPos : 0 < V)
    (widthBelow : ∀ a b, Λ.Mem a b → KeyPositive a b → b ≤ 0 → (W : Int) ≤ a)
    (heightBelow : ∀ a b, Λ.Mem a b → KeyPositive a b → a ≤ 0 → (V : Int) ≤ b) :
    ∃ u v : Nat, 0 < u ∧ u ≤ W ∧ 0 < v ∧ v ≤ V ∧ (Λ.Mem u v ∨ (u = W ∧ v = V)) ∧
      ∀ a b, Λ.Mem a b → 0 < a → 0 < b → a < W → b < V → (u : Int) ≤ a ∧ (v : Int) ≤ b := by
  by_cases inside : ∃ a b, Λ.Mem a b ∧ 0 < a ∧ 0 < b ∧ a < W ∧ b < V
  · obtain ⟨a, b, mem, aPos, bPos, aLt, bLt⟩ := inside
    obtain ⟨u, ⟨uPos, v, memUV, vPos, uLt, vLt⟩, least⟩ :=
      exists_least (P := fun k : Nat => 0 < k ∧ ∃ b : Int, Λ.Mem k b ∧ 0 < b ∧ (k : Int) < W ∧ b < V)
        a.toNat ⟨by omega, b, mem_of_eq mem (by omega) rfl, bPos, by omega, bLt⟩
    refine ⟨u, v.toNat, uPos, by omega, by omega, by omega,
      Or.inl (mem_of_eq memUV rfl (by omega)), fun a' b' mem' aPos' bPos' aLt' bLt' => ?_⟩
    have uLe : (u : Int) ≤ a' := Classical.byContradiction fun lt =>
      least a'.toNat (by omega) ⟨by omega, b', mem_of_eq mem' (by omega) rfl, bPos', by omega, bLt'⟩
    refine ⟨uLe, Classical.byContradiction fun lt => ?_⟩
    have diff : Λ.Mem (a' - u) (b' - v) :=
      mem_of_eq (Λ.add_mem mem' (Λ.neg_mem memUV)) (by omega) (by omega)
    rcases keyPositive_or_neg (a := a' - u) (b := b' - v) (by omega) with key | key
    · have := widthBelow _ _ diff key (by omega)
      omega
    · have := heightBelow _ _ (Λ.neg_mem diff) key (by omega)
      omega
  · exact ⟨W, V, widthPos, Nat.le_refl W, heightPos, Nat.le_refl V, Or.inr ⟨rfl, rfl⟩,
      fun a b mem aPos bPos aLt bLt => (inside ⟨a, b, mem, aPos, bPos, aLt, bLt⟩).elim⟩

/-- Every point of the L-shape `[0, W) × [0, V)` minus `[u, W) × [v, V)` is selected. -/
theorem selected_of_lShape {W V u v : Nat}
    (widthBelow : ∀ a b, Λ.Mem a b → KeyPositive a b → b ≤ 0 → (W : Int) ≤ a)
    (heightBelow : ∀ a b, Λ.Mem a b → KeyPositive a b → a ≤ 0 → (V : Int) ≤ b)
    (candidates : ∀ a b, Λ.Mem a b → 0 < a → 0 < b → a < W → b < V →
      (u : Int) ≤ a ∧ (v : Int) ≤ b)
    (xNonneg : 0 ≤ x) (yNonneg : 0 ≤ y) (xLt : x < W) (yLt : y < V) (outside : x < u ∨ y < v) :
    Λ.Selected x y := by
  refine ⟨xNonneg, yNonneg, fun a b mem key below => ?_⟩
  by_cases bPos : 0 < b
  · by_cases aPos : 0 < a
    · have := candidates a b mem aPos bPos (by omega) (by omega)
      omega
    · have := heightBelow a b mem key (by omega)
      omega
  · have := widthBelow a b mem key (by omega)
    omega

/-- Conversely, every selected point lies in the L-shape. -/
theorem lShape_of_selected {W V u v : Nat}
    (widthWitness : ∃ b, Λ.Mem W b ∧ KeyPositive W b ∧ b ≤ 0)
    (heightWitness : ∃ a, Λ.Mem a V ∧ KeyPositive a V ∧ a ≤ 0)
    (uPos : 0 < u) (vPos : 0 < v) (corner : Λ.Mem u v ∨ (u = W ∧ v = V))
    (selected : Λ.Selected x y) : x < W ∧ y < V ∧ (x < u ∨ y < v) := by
  obtain ⟨xNonneg, yNonneg, avoids⟩ := selected
  obtain ⟨b, memW, keyW, bNonpos⟩ := widthWitness
  obtain ⟨a, memV, keyV, aNonpos⟩ := heightWitness
  have xLt : x < W := Classical.byContradiction fun _ =>
    avoids _ _ memW keyW ⟨by omega, by omega⟩
  have yLt : y < V := Classical.byContradiction fun _ =>
    avoids _ _ memV keyV ⟨by omega, by omega⟩
  refine ⟨xLt, yLt, ?_⟩
  rcases corner with mem | ⟨rfl, rfl⟩
  · exact Classical.byContradiction fun _ =>
      avoids _ _ mem (by unfold KeyPositive; omega) ⟨by omega, by omega⟩
  · omega

end PlaneLattice

/-! ## Counting the L-shape -/

/-- Number the L-shape row by row: rows below `v` have `W` points, rows from
`v` up have `u`. -/
def lIndex (W u v x y : Nat) : Nat := if y < v then y * W + x else v * W + (y - v) * u + x

theorem lIndex_injective {W u v x y x' y' : Nat}
    (inShape : x < W ∧ (x < u ∨ y < v)) (inShape' : x' < W ∧ (x' < u ∨ y' < v))
    (same : lIndex W u v x y = lIndex W u v x' y') : x = x' ∧ y = y' := by
  unfold lIndex at same
  by_cases low : y < v <;> by_cases low' : y' < v <;> simp only [low, low', ↓reduceIte] at same
  · exact digits_eq inShape.1 inShape'.1 (by rw [Nat.add_comm x, Nat.add_comm x']; exact same)
  · have : (y + 1) * W ≤ v * W := Nat.mul_le_mul_right W (by omega)
    rw [Nat.succ_mul] at this
    omega
  · have : (y' + 1) * W ≤ v * W := Nat.mul_le_mul_right W (by omega)
    rw [Nat.succ_mul] at this
    omega
  · have := digits_eq (b := u) (t := x) (t' := x') (y := y - v) (y' := y' - v)
      (by omega) (by omega) (by omega)
    omega

theorem lIndex_lt {W V u v x y : Nat} (vLe : v ≤ V) (xLt : x < W) (yLt : y < V)
    (outside : x < u ∨ y < v) : lIndex W u v x y < v * W + (V - v) * u := by
  unfold lIndex
  split
  · have : (y + 1) * W ≤ v * W := Nat.mul_le_mul_right W (by omega)
    rw [Nat.succ_mul] at this
    omega
  · have : (y - v + 1) * u ≤ (V - v) * u := Nat.mul_le_mul_right u (by omega)
    rw [Nat.succ_mul] at this
    omega

namespace PlaneLattice

variable {Λ : PlaneLattice} {H : Int}

/-- **Triangle covering bound for subgroups of `ℤ²`.** If every integer point is
congruent to one in the triangle `x, y ≥ 0`, `x + y ≤ H`, then any `n` pairwise
incongruent points satisfy `3 n ≤ (H + 2)²`. Taking `n` to be the index gives
`3 [ℤ² : Λ] ≤ (H + 2)²`. -/
theorem three_mul_le_of_triangleCovers (cover : Λ.TriangleCovers H) {n : Nat}
    (px py : Nat → Int)
    (incongruent : ∀ i j, i < j → j < n → ¬ Λ.Congr (px i) (py i) (px j) (py j)) :
    3 * (n : Int) ≤ (H + 2) * (H + 2) := by
  obtain ⟨W, widthPos, widthWitness, widthBelow⟩ := exists_width cover
  obtain ⟨V, heightPos, heightWitness, heightBelow⟩ := exists_height cover
  obtain ⟨u, v, uPos, uLe, vPos, vLe, corner, candidates⟩ :=
    exists_corner widthPos heightPos widthBelow heightBelow
  have inShape := fun (x y : Int) (s : Λ.Selected x y) =>
    lShape_of_selected widthWitness heightWitness uPos vPos corner s
  -- The inner corners of the L are selected, so they lie in the triangle.
  have lowerArm : (W : Int) + v ≤ H + 2 := by
    have := selected_sum_le cover (selected_of_lShape (x := (W : Int) - 1) (y := (v : Int) - 1)
      widthBelow heightBelow candidates (by omega) (by omega) (by omega) (by omega) (by omega))
    omega
  have leftArm : (u : Int) + V ≤ H + 2 := by
    have := selected_sum_le cover (selected_of_lShape (x := (u : Int) - 1) (y := (V : Int) - 1)
      widthBelow heightBelow candidates (by omega) (by omega) (by omega) (by omega) (by omega))
    omega
  -- Distinct classes have distinct selected points, which the L-shape numbers.
  obtain ⟨sx, hsx⟩ := Classical.skolem.mp fun i => exists_selected_rep cover (px i) (py i)
  obtain ⟨sy, rep⟩ := Classical.skolem.mp hsx
  have counted : n ≤ v * W + (V - v) * u := by
    apply Classical.byContradiction
    intro more
    obtain ⟨i, j, lt, atMost, same⟩ :=
      pigeonhole (fun i => lIndex W u v (sx i).toNat (sy i).toNat) (v * W + (V - v) * u)
        fun i _ => by
          obtain ⟨xLt, yLt, outside⟩ := inShape _ _ (rep i).1
          have := (rep i).1.1
          have := (rep i).1.2.1
          exact lIndex_lt vLe (by omega) (by omega) (by omega)
    obtain ⟨xLt, yLt, outside⟩ := inShape _ _ (rep i).1
    obtain ⟨xLt', yLt', outside'⟩ := inShape _ _ (rep j).1
    have := (rep i).1.1
    have := (rep i).1.2.1
    have := (rep j).1.1
    have := (rep j).1.2.1
    have eq := lIndex_injective ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ same
    have sxEq : sx i = sx j := by omega
    have syEq : sy i = sy j := by omega
    apply incongruent i j lt (by omega)
    have ci := (rep i).2
    rw [sxEq, syEq] at ci
    exact ci.trans (rep j).2.symm
  have area : 3 * ((W : Int) * v + u * V - u * v) ≤ (H + 2) * (H + 2) :=
    lShape_area_le (by omega) (by omega) lowerArm leftArm
  have countedInt : (n : Int) ≤ ((v * W + (V - v) * u : Nat) : Int) := Int.ofNat_le.mpr counted
  rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_sub vLe] at countedInt
  have expand : (v : Int) * W + (V - v) * u = W * v + u * V - u * v := by grind
  omega

end PlaneLattice

/-! ## Sharpness -/

/-- The index-three subgroup `a + 2 b ≡ 0 (mod 3)`. -/
def mod3Lattice : PlaneLattice where
  Mem a b := (a + 2 * b) % 3 = 0
  zero_mem := by omega
  add_mem := by intro a b c d h h'; omega
  neg_mem := by intro a b h; omega

/-- The points `(0, 0)`, `(1, 0)`, `(0, 1)`. -/
def unitTriangleX (i : Nat) : Int := if i = 1 then 1 else 0
def unitTriangleY (i : Nat) : Int := if i = 2 then 1 else 0

/-- `+ 2` cannot be dropped: the unit triangle `H = 1` meets all three classes
of `mod3Lattice`, and `3 · 3 = (1 + 2)²`. -/
theorem cyclic_triangle_sharp :
    mod3Lattice.TriangleCovers 1 ∧
    (∀ i j, i < j → j < 3 →
      ¬ mod3Lattice.Congr (unitTriangleX i) (unitTriangleY i) (unitTriangleX j) (unitTriangleY j)) ∧
    3 * (3 : Int) = (1 + 2) * (1 + 2) := by
  refine ⟨fun x y => ?_, fun i j lt atMost => ?_, by decide⟩
  · have : (x + 2 * y) % 3 = 0 ∨ (x + 2 * y) % 3 = 1 ∨ (x + 2 * y) % 3 = 2 := by omega
    rcases this with r | r | r
    · exact ⟨0, 0, by omega, by omega, by omega, show (x - 0 + 2 * (y - 0)) % 3 = 0 by omega⟩
    · exact ⟨1, 0, by omega, by omega, by omega, show (x - 1 + 2 * (y - 0)) % 3 = 0 by omega⟩
    · exact ⟨0, 1, by omega, by omega, by omega, show (x - 0 + 2 * (y - 1)) % 3 = 0 by omega⟩
  · have : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [PlaneLattice.Congr, mod3Lattice, unitTriangleX, unitTriangleY]

end Erdos336
