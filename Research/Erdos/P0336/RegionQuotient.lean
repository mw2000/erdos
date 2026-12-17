import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Research.Erdos.P0336.RegionLift

/-!
# The quotient `Q = L / ℤp ≅ ℤ × ℤ/g` of §1

`Research/Erdos/P0336/upper-bound.md` §1 writes the lift lattice as `L = {(n, nβ + jd)}` and
quotients by `p = (t, s)`, where `t = v - u` and `s = tβ + j₀d`. In the
coordinates `(n, j)` of `L`, `p` is `(t, j₀)`, so `Q ≅ ℤ² / ℤ(t, j₀)`.

Let `g = gcd(t, j₀)`, `t = g a`, `j₀ = g b`, and choose Bézout coefficients
with `a x + b y = 1`. The map

  `quotientHom (n, j) = (n b - j a, (n x + j y) mod g)`

is a surjective homomorphism `ℤ² → ℤ × ZMod g` whose kernel is exactly
`ℤ(t, j₀)` (`quotientHom_eq_zero_iff`, `quotientHom_surjective`). Its first
coordinate is the note's height up to the positive factor `dg/s`:

  `(d g / s) · (quotientHom (n, j)).1 = n - t (nβ + jd) / s`  (`height_eq`).

So the torsion `ZMod g` is the kernel of the height, as the note says, and
the target is the group `ℤ × T` of `DensityCount` with `T = ZMod g`. The
kernel test needs no coprimality lemma: `n b = j a` already gives
`n = a (n x + j y)` and `j = b (n x + j y)`.
-/

namespace Erdos336.Quotient

variable (t j₀ : ℤ)

/-- `g = gcd(t, j₀)`, the order of the torsion of `Q`. -/
abbrev torsion : ℕ := Int.gcd t j₀

/-- `t / g`. -/
def a : ℤ := t / torsion t j₀
/-- `j₀ / g`. -/
def b : ℤ := j₀ / torsion t j₀

theorem t_eq : t = torsion t j₀ * a t j₀ := (Int.mul_ediv_cancel' (Int.gcd_dvd_left t j₀)).symm
theorem j₀_eq : j₀ = torsion t j₀ * b t j₀ :=
  (Int.mul_ediv_cancel' (Int.gcd_dvd_right t j₀)).symm

variable {t j₀}

theorem torsion_pos (ht : t ≠ 0) : 0 < torsion t j₀ :=
  Nat.pos_of_ne_zero fun zero => ht (Int.gcd_eq_zero_iff.mp zero).1

/-- `ZMod g` is finite once `t ≠ 0`; use as `haveI := neZero ht`. -/
theorem neZero (ht : t ≠ 0) : NeZero (torsion t j₀) := ⟨(torsion_pos ht).ne'⟩

/-- Bézout for the reduced pair: `a x + b y = 1`. -/
theorem bezout (ht : t ≠ 0) :
    a t j₀ * Int.gcdA t j₀ + b t j₀ * Int.gcdB t j₀ = 1 := by
  have gpos : (0 : ℤ) < torsion t j₀ := by exact_mod_cast torsion_pos ht
  have ta := t_eq t j₀
  have jb := j₀_eq t j₀
  have gab := Int.gcd_eq_gcd_ab t j₀
  have scaled : (torsion t j₀ : ℤ) * (a t j₀ * Int.gcdA t j₀ + b t j₀ * Int.gcdB t j₀) =
      torsion t j₀ * 1 := by
    linear_combination (-Int.gcdA t j₀) * ta - Int.gcdB t j₀ * jb - gab
  exact Int.eq_of_mul_eq_mul_left gpos.ne' scaled

variable (t j₀)

/-- The quotient map `ℤ² → ℤ × ZMod g` in the coordinates `(n, j)` of `L`. -/
def quotientHom : ℤ × ℤ →+ ℤ × ZMod (torsion t j₀) :=
  AddMonoidHom.mk'
    (fun c => (c.1 * b t j₀ - c.2 * a t j₀, ((c.1 * Int.gcdA t j₀ + c.2 * Int.gcdB t j₀ : ℤ) :
      ZMod (torsion t j₀))))
    (fun c c' => by
      simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
      congr 1
      · ring
      · push_cast
        ring)

variable {t j₀}

@[simp] theorem quotientHom_fst (c : ℤ × ℤ) :
    (quotientHom t j₀ c).1 = c.1 * b t j₀ - c.2 * a t j₀ := rfl

@[simp] theorem quotientHom_snd (c : ℤ × ℤ) :
    (quotientHom t j₀ c).2 = ((c.1 * Int.gcdA t j₀ + c.2 * Int.gcdB t j₀ : ℤ) :
      ZMod (torsion t j₀)) := rfl

/-- **Kernel.** `quotientHom c = 0` exactly when `c` is a multiple of `p = (t, j₀)`. -/
theorem quotientHom_eq_zero_iff (ht : t ≠ 0) (c : ℤ × ℤ) :
    quotientHom t j₀ c = 0 ↔ ∃ m : ℤ, c = (m * t, m * j₀) := by
  have one := bezout (j₀ := j₀) ht
  have ta := t_eq t j₀
  have jb := j₀_eq t j₀
  constructor
  · intro zero
    have first : c.1 * b t j₀ - c.2 * a t j₀ = 0 := congrArg Prod.fst zero
    have second := congrArg Prod.snd zero
    simp only [quotientHom_snd, Prod.snd_zero] at second
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp second
    -- `n b = j a` makes `(n, j)` a multiple of `(a, b)` with multiplier `n x + j y`.
    have nEq : c.1 = a t j₀ * (c.1 * Int.gcdA t j₀ + c.2 * Int.gcdB t j₀) := by
      linear_combination (-c.1) * one + Int.gcdB t j₀ * first
    have jEq : c.2 = b t j₀ * (c.1 * Int.gcdA t j₀ + c.2 * Int.gcdB t j₀) := by
      linear_combination (-c.2) * one - Int.gcdA t j₀ * first
    refine ⟨m, Prod.ext ?_ ?_⟩
    · linear_combination nEq + a t j₀ * hm - m * ta
    · linear_combination jEq + b t j₀ * hm - m * jb
  · rintro ⟨m, rfl⟩
    refine Prod.ext ?_ ?_
    · simp only [quotientHom_fst, Prod.fst_zero]
      linear_combination m * b t j₀ * ta - m * a t j₀ * jb
    · simp only [quotientHom_snd, Prod.snd_zero]
      have : m * t * Int.gcdA t j₀ + m * j₀ * Int.gcdB t j₀ = (torsion t j₀ : ℤ) * m := by
        rw [Int.gcd_eq_gcd_ab t j₀]
        ring
      rw [this]
      push_cast
      simp

/-- Two coordinates have the same image exactly when they differ by a multiple of `p`. -/
theorem quotientHom_eq_iff (ht : t ≠ 0) (c c' : ℤ × ℤ) :
    quotientHom t j₀ c = quotientHom t j₀ c' ↔ ∃ m : ℤ, c - c' = (m * t, m * j₀) := by
  rw [← quotientHom_eq_zero_iff ht, map_sub, sub_eq_zero]

/-- **Surjectivity.** `(n, j) = (y h + a e, b e - x h)` maps to `(h, e)`. -/
theorem quotientHom_surjective (ht : t ≠ 0) : Function.Surjective (quotientHom t j₀) := by
  rintro ⟨h, e⟩
  have one := bezout (j₀ := j₀) ht
  refine ⟨(Int.gcdB t j₀ * h + a t j₀ * (e.cast : ℤ), b t j₀ * (e.cast : ℤ) - Int.gcdA t j₀ * h), ?_⟩
  refine Prod.ext ?_ ?_
  · simp only [quotientHom_fst]
    linear_combination h * one
  · simp only [quotientHom_snd]
    have : (Int.gcdB t j₀ * h + a t j₀ * (e.cast : ℤ)) * Int.gcdA t j₀ +
        (b t j₀ * (e.cast : ℤ) - Int.gcdA t j₀ * h) * Int.gcdB t j₀ = (e.cast : ℤ) := by
      linear_combination (e.cast : ℤ) * one
    rw [this, ZMod.intCast_zmod_cast]

/-- **Height.** With `s = tβ + j₀ d`, the first coordinate of the image of `(n, j)`
is the note's height `n - t (nβ + jd)/s`, divided by `d g / s`. -/
theorem height_eq {β d s : ℝ} (spos : 0 < s) (step : s = t * β + j₀ * d) (c : ℤ × ℤ) :
    d * torsion t j₀ / s * (quotientHom t j₀ c).1 = c.1 - t * (c.1 * β + c.2 * d) / s := by
  have ta : (t : ℝ) = torsion t j₀ * a t j₀ := by exact_mod_cast t_eq t j₀
  have jb : (j₀ : ℝ) = torsion t j₀ * b t j₀ := by exact_mod_cast j₀_eq t j₀
  simp only [quotientHom_fst]
  push_cast
  field_simp
  rw [step, ta, jb]
  ring

end Erdos336.Quotient
