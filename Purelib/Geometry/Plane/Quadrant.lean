module

public import Purelib.Geometry.Plane.Point.Vector
import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Four original rational coordinate quadrants

The bounded quadrant index acts by an actual coordinate quarter rotation.
Closed membership retains both original rotated coordinate comparisons. The
finite selector, intersections and scalar contractions consume those same
original points, including their shared axes and coordinate origin.
-/

public section

namespace Purelib.Geometry.Plane

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat

/-- A bounded index for the four counterclockwise original coordinate quadrants. -/
abbrev Quadrant := Fin 4

namespace Quadrant

/-- Every original bounded quadrant index is one of its four displayed coordinate cases. -/
private theorem indices : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide

/-- Rotate the same original coordinate point by the indexed multiple of a counterclockwise quarter turn. -/
@[expose] def rotate (index : Quadrant) (point : Point Rational) : Point Rational :=
  if index.val = 0 then point
  else if index.val = 1 then ⟨-point.y, point.x⟩
  else if index.val = 2 then ⟨-point.x, -point.y⟩
  else ⟨point.y, -point.x⟩

/-- Undo that same original indexed coordinate quarter rotation. -/
@[expose] def unrotate (index : Quadrant) (point : Point Rational) : Point Rational :=
  if index.val = 0 then point
  else if index.val = 1 then ⟨point.y, -point.x⟩
  else if index.val = 2 then ⟨-point.x, -point.y⟩
  else ⟨-point.y, point.x⟩

/-- The zero-quarter rotation preserves the same original point. -/
theorem rotate_zero (point : Point Rational) : rotate 0 point = point := rfl

/-- The first-quarter rotation reads the negated second and original first coordinates. -/
theorem rotate_one (point : Point Rational) : rotate 1 point = ⟨-point.y, point.x⟩ := rfl

/-- The half rotation reads both negated original coordinates. -/
theorem rotate_two (point : Point Rational) : rotate 2 point = ⟨-point.x, -point.y⟩ := rfl

/-- The third-quarter rotation reads the original second and negated first coordinates. -/
theorem rotate_three (point : Point Rational) : rotate 3 point = ⟨point.y, -point.x⟩ := rfl

/-- The zero-quarter inverse rotation preserves the original point. -/
theorem unrotate_zero (point : Point Rational) : unrotate 0 point = point := rfl

/-- The first-quarter inverse reads the original second and negated first coordinates. -/
theorem unrotate_one (point : Point Rational) : unrotate 1 point = ⟨point.y, -point.x⟩ := rfl

/-- The half inverse rotation negates both original coordinates. -/
theorem unrotate_two (point : Point Rational) : unrotate 2 point = ⟨-point.x, -point.y⟩ := rfl

/-- The third-quarter inverse reads the negated second and original first coordinates. -/
theorem unrotate_three (point : Point Rational) : unrotate 3 point = ⟨-point.y, point.x⟩ := rfl

/-- The indexed coordinate rotation followed by its original inverse returns the same point. -/
theorem unrotate_rotate (index : Quadrant) (point : Point Rational) : unrotate index (rotate index point) = point := by
  rcases indices index with rfl | rfl | rfl | rfl <;>
    simp only [-eq_self, -iff_self, rotate_zero, rotate_one, rotate_two, rotate_three,
      unrotate_zero, unrotate_one, unrotate_two, unrotate_three] <;> apply Point.ext <;> ring1

/-- The original inverse coordinate rotation followed by its indexed rotation returns the same point. -/
theorem rotate_unrotate (index : Quadrant) (point : Point Rational) : rotate index (unrotate index point) = point := by
  rcases indices index with rfl | rfl | rfl | rfl <;>
    simp only [-eq_self, -iff_self, rotate_zero, rotate_one, rotate_two, rotate_three,
      unrotate_zero, unrotate_one, unrotate_two, unrotate_three] <;> apply Point.ext <;> ring1

/-- Every original indexed coordinate rotation preserves the original squared-radius reading. -/
theorem rotate_radius (index : Quadrant) (point : Point Rational) :
    (rotate index point).x * (rotate index point).x + (rotate index point).y * (rotate index point).y =
      point.x * point.x + point.y * point.y := by
  rcases indices index with rfl | rfl | rfl | rfl <;>
    simp only [-eq_self, -iff_self, rotate_zero, rotate_one, rotate_two, rotate_three] <;> ring1

/-- The same inverse quarter rotation preserves the original squared-radius reading. -/
theorem unrotate_radius (index : Quadrant) (point : Point Rational) :
    (unrotate index point).x * (unrotate index point).x + (unrotate index point).y * (unrotate index point).y =
      point.x * point.x + point.y * point.y := by
  rcases indices index with rfl | rfl | rfl | rfl <;>
    simp only [-eq_self, -iff_self, unrotate_zero, unrotate_one, unrotate_two, unrotate_three] <;> ring1

/-- The indexed original inverse rotation commutes with multiplication by a retained scalar factor. -/
theorem unrotate_scale (index : Quadrant) (point : Point Rational) (factor : Rational) :
    unrotate index (Point.Vector.scale factor point) = Point.Vector.scale factor (unrotate index point) := by
  rcases indices index with rfl | rfl | rfl | rfl <;>
    simp only [-eq_self, -iff_self, unrotate_zero, unrotate_one, unrotate_two, unrotate_three] <;>
    apply Point.ext <;> dsimp only [Point.Vector.scale] <;> ring1

/-- Undoing an original quarter rotation gives the origin exactly when the same original point is the origin. -/
theorem unrotate_eq_origin (index : Quadrant) (point : Point Rational) :
    unrotate index point = ⟨0, 0⟩ ↔ point = ⟨0, 0⟩ := by
  have inverseOrigin := unrotate_scale index (⟨0, 0⟩ : Point Rational) 0
  rewrite [Point.Vector.scale_zero, Point.Vector.scale_zero] at inverseOrigin
  have origin := rotate_unrotate index (⟨0, 0⟩ : Point Rational)
  rewrite [inverseOrigin] at origin
  constructor
  · intro same
    exact (rotate_unrotate index point).symm.trans ((congrArg (rotate index) same).trans origin)
  · intro same
    exact (congrArg (unrotate index) same).trans inverseOrigin

/-- Negation preserves exactly the zero value of the same original rational coordinate. -/
private theorem neg_zero (value : Rational) : -value = 0 ↔ value = 0 := by
  constructor
  · intro same
    calc
      value = -(-value) := by ring1
      _ = -(0 : Rational) := congrArg Neg.neg same
      _ = 0 := by ring1
  · intro same
    rewrite [same]
    ring1

/-- An original coordinate quarter rotation preserves exactly the union of the same two original axes. -/
theorem unrotate_axes (index : Quadrant) (point : Point Rational) :
    (unrotate index point).x = 0 ∨ (unrotate index point).y = 0 ↔ point.x = 0 ∨ point.y = 0 := by
  rcases indices index with rfl | rfl | rfl | rfl
  · rfl
  · constructor
    · intro member
      rcases member with first | second
      · exact Or.inr first
      · exact Or.inl ((neg_zero point.x).mp second)
    · intro member
      rcases member with first | second
      · exact Or.inr ((neg_zero point.x).mpr first)
      · exact Or.inl second
  · constructor
    · intro member
      rcases member with first | second
      · exact Or.inl ((neg_zero point.x).mp first)
      · exact Or.inr ((neg_zero point.y).mp second)
    · intro member
      rcases member with first | second
      · exact Or.inl ((neg_zero point.x).mpr first)
      · exact Or.inr ((neg_zero point.y).mpr second)
  · constructor
    · intro member
      rcases member with first | second
      · exact Or.inr ((neg_zero point.y).mp first)
      · exact Or.inl second
    · intro member
      rcases member with first | second
      · exact Or.inr first
      · exact Or.inl ((neg_zero point.y).mpr second)

/-- The same original inverse quarter rotation preserves an actual vector sum. -/
theorem unrotate_add (index : Quadrant) (first last : Point Rational) :
    unrotate index ⟨first.x + last.x, first.y + last.y⟩ =
      ⟨(unrotate index first).x + (unrotate index last).x,
        (unrotate index first).y + (unrotate index last).y⟩ := by
  rcases indices index with rfl | rfl | rfl | rfl <;>
    simp only [-eq_self, -iff_self, unrotate_zero, unrotate_one, unrotate_two, unrotate_three] <;>
    apply Point.ext <;> ring1

/-- The same original inverse quarter rotation preserves an actual vector difference. -/
theorem unrotate_sub (index : Quadrant) (first last : Point Rational) :
    unrotate index ⟨first.x - last.x, first.y - last.y⟩ =
      ⟨(unrotate index first).x - (unrotate index last).x,
        (unrotate index first).y - (unrotate index last).y⟩ := by
  rcases indices index with rfl | rfl | rfl | rfl <;>
    simp only [-eq_self, -iff_self, unrotate_zero, unrotate_one, unrotate_two, unrotate_three] <;>
    apply Point.ext <;> ring1

/-- The original inverse quarter rotation preserves the actual affine interpolation of two original points. -/
theorem unrotate_affine (index : Quadrant) (start finish : Point Rational) (time : Rational) :
    unrotate index ⟨start.x + time * (finish.x - start.x), start.y + time * (finish.y - start.y)⟩ =
      ⟨(unrotate index start).x + time * ((unrotate index finish).x - (unrotate index start).x),
        (unrotate index start).y + time * ((unrotate index finish).y - (unrotate index start).y)⟩ := by
  rcases indices index with rfl | rfl | rfl | rfl <;>
    simp only [-eq_self, -iff_self, unrotate_zero, unrotate_one, unrotate_two, unrotate_three] <;>
    apply Point.ext <;> ring1

/-- The original inverse quarter rotation preserves the actual oriented coordinate determinant. -/
theorem unrotate_determinant (index : Quadrant) (start finish : Point Rational) :
    (unrotate index start).x * (unrotate index finish).y -
        (unrotate index start).y * (unrotate index finish).x = start.x * finish.y - start.y * finish.x := by
  rcases indices index with rfl | rfl | rfl | rfl <;>
    simp only [-eq_self, -iff_self, unrotate_zero, unrotate_one, unrotate_two, unrotate_three] <;> ring1

/-- Closed original quadrant membership checks the two actual coordinates after its same inverse rotation. -/
@[expose] def Contains (index : Quadrant) (point : Point Rational) : Prop :=
  0 ≤ (unrotate index point).x ∧ 0 ≤ (unrotate index point).y

/-- Decide the same two original closed quadrant comparisons by exact rational arithmetic. -/
instance containsDecidable (index : Quadrant) (point : Point Rational) : Decidable (Contains index point) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Choose one original closed coordinate quadrant for every original rational point. -/
@[expose] def select (point : Point Rational) : { index : Quadrant // Contains index point } :=
  if first : 0 ≤ point.x then
    if second : 0 ≤ point.y then ⟨0, first, second⟩
    else ⟨3, Arithmetic.neg_le_neg_direct (Arithmetic.lt_of_not_ge_direct second).le, first⟩
  else
    if second : 0 ≤ point.y then
      ⟨1, second, Arithmetic.neg_le_neg_direct (Arithmetic.lt_of_not_ge_direct first).le⟩
    else ⟨2, Arithmetic.neg_le_neg_direct (Arithmetic.lt_of_not_ge_direct first).le,
      Arithmetic.neg_le_neg_direct (Arithmetic.lt_of_not_ge_direct second).le⟩

/-- Every original coordinate point belongs to its same actual selected closed quadrant. -/
theorem select_contains (point : Point Rational) : Contains (select point).val point := (select point).property

/-- A positive coordinate factor preserves and reflects the same weak coordinate sign. -/
private theorem nonnegative_product (factor value : Rational) (positive : 0 < factor) :
    0 ≤ factor * value ↔ 0 ≤ value := by
  constructor
  · intro nonnegative
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := factor) _ positive
    exact ((show (0 : Rational) * factor = 0 by ring1).trans_le nonnegative).trans_eq (by ring1)
  · intro nonnegative
    exact Arithmetic.mul_nonneg_direct positive.le nonnegative

/-- Two strictly positive coordinate weights preserve the original selected quadrant, including every axis.

The same finite selector tests only the two weak coordinate signs. Exact
positive-factor cancellation preserves both tests; no quadrant choice or
angular comparison is a premise.
-/
theorem select_diagonal (point : Point Rational) (first last : Rational)
    (firstPositive : 0 < first) (lastPositive : 0 < last) :
    (select ⟨first * point.x, last * point.y⟩).val = (select point).val := by
  by_cases real : 0 ≤ point.x
  · have realImage := (nonnegative_product first point.x firstPositive).mpr real
    by_cases imaginary : 0 ≤ point.y
    · have imaginaryImage := (nonnegative_product last point.y lastPositive).mpr imaginary
      simp only [-eq_self, -iff_self, select,
        dite_eq_left real, dite_eq_left imaginary, dite_eq_left realImage, dite_eq_left imaginaryImage]
      rfl
    · have imaginaryImage : ¬ 0 ≤ last * point.y :=
        fun nonnegative => imaginary ((nonnegative_product last point.y lastPositive).mp nonnegative)
      simp only [-eq_self, -iff_self, select,
        dite_eq_left real, dite_eq_right imaginary, dite_eq_left realImage, dite_eq_right imaginaryImage]
      rfl
  · have realImage : ¬ 0 ≤ first * point.x :=
      fun nonnegative => real ((nonnegative_product first point.x firstPositive).mp nonnegative)
    by_cases imaginary : 0 ≤ point.y
    · have imaginaryImage := (nonnegative_product last point.y lastPositive).mpr imaginary
      simp only [-eq_self, -iff_self, select,
        dite_eq_right real, dite_eq_left imaginary, dite_eq_right realImage, dite_eq_left imaginaryImage]
      rfl
    · have imaginaryImage : ¬ 0 ≤ last * point.y :=
        fun nonnegative => imaginary ((nonnegative_product last point.y lastPositive).mp nonnegative)
      simp only [-eq_self, -iff_self, select,
        dite_eq_right real, dite_eq_right imaginary, dite_eq_right realImage, dite_eq_right imaginaryImage]
      rfl

/-- A nonzero point in an original closed quadrant has strictly positive local coordinate sum.

Both coordinates are nonnegative in the same retained inverse rotation.
Their simultaneous vanishing would give the original coordinate origin,
so their sum is a genuine positive radial denominator, including axes.
-/
theorem radius_positive (index : Quadrant) (point : Point Rational) (contains : Contains index point)
    (nonzero : point ≠ ⟨0, 0⟩) : 0 < (unrotate index point).x + (unrotate index point).y := by
  have localNonzero : unrotate index point ≠ ⟨0, 0⟩ :=
    fun same => nonzero ((unrotate_eq_origin index point).mp same)
  by_cases firstZero : (unrotate index point).x = 0
  · have positive : 0 < (unrotate index point).y := by
      refine ⟨contains.2, ?_⟩
      intro reverse
      exact localNonzero (Point.ext firstZero (Basic.le_antisymm _ _ reverse contains.2))
    exact Arithmetic.add_pos_of_nonneg_of_pos_direct contains.1 positive
  · have positive : 0 < (unrotate index point).x :=
      ⟨contains.1, fun reverse => firstZero (Basic.le_antisymm _ _ reverse contains.1)⟩
    exact Arithmetic.add_pos_of_pos_of_nonneg_direct positive contains.2

/-- The actual radial fraction of a nonzero point lies in its same original closed unit side.

The same genuine local coordinate sum is the positive denominator. These
bounds keep original quadrant and point owners and include both axis ends.
-/
theorem parameter_bounds (index : Quadrant) (point : Point Rational) (contains : Contains index point)
    (nonzero : point ≠ ⟨0, 0⟩) :
    0 ≤ (unrotate index point).y / ((unrotate index point).x + (unrotate index point).y) ∧
      (unrotate index point).y / ((unrotate index point).x + (unrotate index point).y) ≤ 1 := by
  have positive := radius_positive index point contains nonzero
  constructor
  · exact Field.div_nonneg_direct contains.2 positive.le
  · apply (Field.div_le_iff_pos positive).mpr
    have compared := Arithmetic.add_le_add_direct contains.1 (Basic.le_refl (unrotate index point).y)
    exact (show (unrotate index point).y = 0 + (unrotate index point).y by ring1).trans_le
      (compared.trans_eq (by ring1))

/-- Nonnegative scalar contraction preserves the same original closed quadrant coordinates. -/
theorem contains_scale (index : Quadrant) (point : Point Rational) (contains : Contains index point)
    (factor : Rational) (nonnegative : 0 ≤ factor) : Contains index (Point.Vector.scale factor point) := by
  change 0 ≤ (unrotate index (Point.Vector.scale factor point)).x ∧
    0 ≤ (unrotate index (Point.Vector.scale factor point)).y
  rewrite [unrotate_scale]
  exact ⟨Arithmetic.mul_nonneg_direct nonnegative contains.1,
    Arithmetic.mul_nonneg_direct nonnegative contains.2⟩

/-- The original coordinate origin belongs to every actual closed quadrant. -/
theorem contains_origin (index : Quadrant) : Contains index (⟨0, 0⟩ : Point Rational) := by
  rcases indices index with rfl | rfl | rfl | rfl <;> constructor <;> decide

/-- The next bounded quadrant is the actual counterclockwise successor, with the terminal quarter returning to zero. -/
@[expose] def next (index : Quadrant) : Quadrant :=
  if index.val = 0 then 1 else if index.val = 1 then 2 else if index.val = 2 then 3 else 0

/-- The reflected quadrant reverses the quarter-circle endpoint order. -/
@[expose] def reflected (index : Quadrant) : Quadrant :=
  if index.val = 0 then 3 else if index.val = 1 then 2 else if index.val = 2 then 1 else 0

/-- Reflecting the same original bounded quadrant twice restores its original index. -/
theorem reflected_reflected : ∀ index : Quadrant, reflected (reflected index) = index := by decide

/-- Reflection of the original rotated coordinates reverses the quadrant and swaps its two local coordinates. -/
theorem reflected_rotate (index : Quadrant) (point : Point Rational) :
    rotate (reflected index) ⟨point.y, point.x⟩ = ⟨(rotate index point).x, -(rotate index point).y⟩ := by
  rcases indices index with rfl | rfl | rfl | rfl
  · change rotate 3 ⟨point.y, point.x⟩ = ⟨point.x, -point.y⟩
    rfl
  · change rotate 2 ⟨point.y, point.x⟩ = ⟨-point.y, -point.x⟩
    rfl
  · change rotate 1 ⟨point.y, point.x⟩ = ⟨-point.x, -(-point.y)⟩
    rewrite [rotate_one]
    apply Point.ext <;> ring1
  · change rotate 0 ⟨point.y, point.x⟩ = ⟨point.y, -(-point.x)⟩
    rewrite [rotate_zero]
    apply Point.ext <;> ring1

/-- The original first axis rotated by the quadrant index is its initial unit ray. -/
@[expose] def axis (index : Quadrant) : Point Rational := rotate index ⟨1, 0⟩

/-- The next original unit axis is the same rotation of the second coordinate ray. -/
theorem next_axis (index : Quadrant) : axis (next index) = rotate index ⟨0, 1⟩ := by
  rcases indices index with rfl | rfl | rfl | rfl <;> decide

/-- The initial original axis of each quadrant has actual squared radius one. -/
theorem axis_radius (index : Quadrant) : (axis index).x * (axis index).x + (axis index).y * (axis index).y = 1 := by
  dsimp only [axis]
  rewrite [rotate_radius]
  decide

/-- Each original axis and its actual next axis have oriented determinant one. -/
theorem axis_determinant (index : Quadrant) :
    (axis index).x * (axis (next index)).y - (axis index).y * (axis (next index)).x = 1 := by
  have original := unrotate_determinant index (axis index) (axis (next index))
  rewrite [next_axis] at original
  dsimp only [axis] at original
  rewrite [unrotate_rotate, unrotate_rotate] at original
  have scalar : (1 : Rational) * 1 - 0 * 0 = 1 := by decide
  rewrite [next_axis]
  exact original.symm.trans scalar

/-- Rotating a point into the selected quadrant preserves exactly its two original nonnegative-coordinate conditions. -/
theorem contains_rotate (index : Quadrant) (point : Point Rational) :
    Contains index (rotate index point) ↔ 0 ≤ point.x ∧ 0 ≤ point.y := by
  change (0 ≤ (unrotate index (rotate index point)).x ∧
    0 ≤ (unrotate index (rotate index point)).y) ↔ _
  rewrite [unrotate_rotate]
  rfl

/-- A closed original quadrant contains every unit-parameter affine point between its supplied endpoints.

The same inverse quarter rotation preserves the true affine coordinates.
Their actual nonnegative endpoint bounds give a nonnegative convex
combination, including both axes, coincident endpoints and the origin.
-/
theorem contains_affine (index : Quadrant) (start finish : Point Rational)
    (first : Contains index start) (last : Contains index finish) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    Contains index ⟨start.x + time * (finish.x - start.x), start.y + time * (finish.y - start.y)⟩ := by
  have nonnegative {initial terminal : Rational} (first : 0 ≤ initial) (last : 0 ≤ terminal) :
      0 ≤ initial + time * (terminal - initial) := by
    have actual := Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct inside.2) first)
      (Arithmetic.mul_nonneg_direct inside.1 last)
    have zero : (0 : Rational) + 0 = 0 := by ring1
    rewrite [zero] at actual
    have scalar : (1 - time) * initial + time * terminal = initial + time * (terminal - initial) := by ring1
    rewrite [scalar] at actual
    exact actual
  change 0 ≤ (unrotate index _).x ∧ 0 ≤ (unrotate index _).y
  rewrite [unrotate_affine]
  exact ⟨nonnegative first.1 last.1, nonnegative first.2 last.2⟩

/-- The actual initial ray belongs to its same original closed quadrant. -/
theorem contains_axis (index : Quadrant) : Contains index (axis index) :=
  (contains_rotate index ⟨1, 0⟩).mpr (by constructor <;> decide)

/-- The actual terminal ray belongs to the same original closed quadrant. -/
theorem contains_next_axis (index : Quadrant) : Contains index (axis (next index)) := by
  rewrite [next_axis]
  exact (contains_rotate index ⟨0, 1⟩).mpr (by constructor <;> decide)

/-- Simultaneous nonnegative readings of a coordinate and its negation force that same original coordinate to zero. -/
private theorem coordinate_zero {value : Rational} (nonnegative : 0 ≤ value) (negative : 0 ≤ -value) : value = 0 := by
  have reflected := Arithmetic.neg_le_neg_direct negative
  have original : -(-value) = value := by ring1
  have zero : -(0 : Rational) = 0 := by ring1
  rewrite [original, zero] at reflected
  exact Fraction.Order.Basic.le_antisymm value 0 reflected nonnegative

/-- Different original closed coordinate quadrants meet only on the actual coordinate axes.

The four finite sign cases consume the two original inverse-rotation
comparisons of each region. Shared axes and the coordinate origin are kept;
there is no strict-domain or zero-exclusion premise.
-/
theorem intersection_axes (first second : Quadrant) (point : Point Rational) (different : first ≠ second)
    (firstContains : Contains first point) (secondContains : Contains second point) : point.x = 0 ∨ point.y = 0 := by
  rcases indices first with rfl | rfl | rfl | rfl <;>
    rcases indices second with rfl | rfl | rfl | rfl
  · exact False.elim (different rfl)
  · exact Or.inl (coordinate_zero firstContains.1 secondContains.2)
  · exact Or.inl (coordinate_zero firstContains.1 secondContains.1)
  · exact Or.inr (coordinate_zero firstContains.2 secondContains.1)
  · exact Or.inl (coordinate_zero secondContains.1 firstContains.2)
  · exact False.elim (different rfl)
  · exact Or.inr (coordinate_zero firstContains.1 secondContains.2)
  · exact Or.inl (coordinate_zero secondContains.2 firstContains.2)
  · exact Or.inl (coordinate_zero secondContains.1 firstContains.1)
  · exact Or.inr (coordinate_zero secondContains.1 firstContains.2)
  · exact False.elim (different rfl)
  · exact Or.inl (coordinate_zero secondContains.2 firstContains.1)
  · exact Or.inr (coordinate_zero secondContains.2 firstContains.1)
  · exact Or.inl (coordinate_zero firstContains.2 secondContains.2)
  · exact Or.inl (coordinate_zero firstContains.2 secondContains.1)
  · exact False.elim (different rfl)

/-- Two original closed quadrants containing an actual point off both axes have the same original index. -/
theorem eq_of_contains (first second : Quadrant) (point : Point Rational)
    (firstContains : Contains first point) (secondContains : Contains second point)
    (firstNonzero : point.x ≠ 0) (secondNonzero : point.y ≠ 0) : first = second := by
  by_cases same : first = second
  · exact same
  · rcases intersection_axes first second point same firstContains secondContains with zero | zero
    · exact (firstNonzero zero).elim
    · exact (secondNonzero zero).elim

/-- Undoing the next original quarter rotation swaps the local coordinates and negates the first. -/
theorem unrotate_next (index : Quadrant) (point : Point Rational) :
    unrotate (next index) point = ⟨(unrotate index point).y, -(unrotate index point).x⟩ := by
  rcases indices index with rfl | rfl | rfl | rfl
  · change unrotate 1 point = ⟨(unrotate 0 point).y, -(unrotate 0 point).x⟩
    rewrite [unrotate_one, unrotate_zero]
    rfl
  · change unrotate 2 point = ⟨(unrotate 1 point).y, -(unrotate 1 point).x⟩
    rewrite [unrotate_two, unrotate_one]
    rfl
  · change unrotate 3 point = ⟨(unrotate 2 point).y, -(unrotate 2 point).x⟩
    rewrite [unrotate_three, unrotate_two]
    apply Point.ext <;> ring1
  · change unrotate 0 point = ⟨(unrotate 3 point).y, -(unrotate 3 point).x⟩
    rewrite [unrotate_zero, unrotate_three]
    apply Point.ext <;> ring1

/-- Undoing two actual successive quarter rotations negates both original local coordinates. -/
theorem unrotate_opposite (index : Quadrant) (point : Point Rational) :
    unrotate (next (next index)) point = ⟨-(unrotate index point).x, -(unrotate index point).y⟩ := by
  rewrite [unrotate_next (next index), unrotate_next index]
  rfl

/-- Two actual bounded quadrants are equal, adjacent in one direction, or opposite. -/
private theorem alternatives : ∀ first second : Quadrant,
    first = second ∨ second = next first ∨ first = next second ∨ second = next (next first) := by decide

/-- Two closed quadrants meeting at a nonzero actual point agree or share one of their original adjacent axes. -/
theorem intersection_nonzero (first second : Quadrant) (point : Point Rational)
    (firstContains : Contains first point) (secondContains : Contains second point)
    (nonzero : point ≠ ⟨0, 0⟩) : first = second ∨ second = next first ∨ first = next second := by
  rcases alternatives first second with same | forward | backward | opposite
  · exact Or.inl same
  · exact Or.inr (Or.inl forward)
  · exact Or.inr (Or.inr backward)
  · have last : 0 ≤ (unrotate (next (next first)) point).x ∧
        0 ≤ (unrotate (next (next first)) point).y := by
      rewrite [← opposite]
      exact secondContains
    rewrite [unrotate_opposite] at last
    have horizontal := coordinate_zero firstContains.1 last.1
    have vertical := coordinate_zero firstContains.2 last.2
    exact (nonzero ((unrotate_eq_origin first point).mp (Point.ext horizontal vertical))).elim

/-- Two actual consecutive closed quadrants share the terminal axis of the first and initial axis of the second. -/
theorem intersection_forward (first second : Quadrant) (point : Point Rational)
    (adjacent : second = next first) (firstContains : Contains first point) (secondContains : Contains second point) :
    (unrotate first point).x = 0 ∧ (unrotate second point).y = 0 := by
  have last : 0 ≤ (unrotate (next first) point).x ∧ 0 ≤ (unrotate (next first) point).y := by
    rewrite [← adjacent]
    exact secondContains
  rewrite [unrotate_next] at last
  have horizontal := coordinate_zero firstContains.1 last.2
  refine ⟨horizontal, ?_⟩
  rewrite [adjacent, unrotate_next, horizontal]
  change -(0 : Rational) = 0
  decide

end Quadrant

end Purelib.Geometry.Plane
