module

public import Purelib.Geometry.Rational.Box.Boundary
public import Purelib.Geometry.Rational.Box.Subdivision
public import Purelib.Geometry.Rational.Box.Refinement
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Fraction

/-!
# Four rectangular strips surrounding a positive square

A larger concentric square supplies tangential clearance at every corner.
The four overlapping strips have their inner normal sides at half the
original radius. Their interiors cover the whole original boundary, while
every strip point has a common positive quadrance floor.
-/

public section

namespace Purelib.Geometry.Rational.Box.Square

open Purelib
open Purelib.Data
open Purelib.Data.Rat

set_option genInjectivity false in
/-- Two strictly nested positive square radii determining a finite rectangular boundary collar. -/
structure Collar where
  /-- The half-width of the original boundary square. -/
  radius : Fraction.Rational
  /-- The half-width of the larger square containing the strips. -/
  outerRadius : Fraction.Rational
  /-- The original square has positive half-width. -/
  positive : 0 < radius
  /-- The larger square leaves a strict margin around the original square. -/
  small : radius < outerRadius

constructive_injectivity Collar

namespace Collar

/-- The inner normal coordinate retained by each strip, halfway from the origin to the original side. -/
@[expose] def neck (collar : Collar) : Fraction.Rational := collar.radius / 2

/-- Each strip's inner normal coordinate is strictly positive. -/
theorem neck_positive (collar : Collar) : 0 < collar.neck :=
  Fraction.Order.Field.div_pos_direct collar.positive (by decide)

/-- Each inner normal side lies strictly between the origin and the original boundary side. -/
theorem neck_lt_radius (collar : Collar) : collar.neck < collar.radius := by
  apply (Fraction.Order.Field.div_lt_iff_pos (show (0 : Fraction.Rational) < 2 by decide)).mpr
  calc
    collar.radius = collar.radius * 1 := (Fraction.Field.mul_one_direct _).symm
    _ < collar.radius * 2 := Order.Arithmetic.mul_lt_mul_of_pos_left_direct collar.positive (by decide)

/-- The outer square has strictly positive half-width. -/
theorem outer_positive (collar : Collar) : 0 < collar.outerRadius := collar.positive.trans collar.small

/-- The original square whose entire boundary the four strips cover. -/
@[expose] def innerBox (collar : Collar) : Box := Box.symmetric collar.radius collar.positive.le

/-- The larger concentric square containing all four retained strips. -/
@[expose] def outerBox (collar : Collar) : Box := Box.symmetric collar.outerRadius collar.outer_positive.le

/-- The opposite endpoints of each full outer coordinate interval are strictly ordered. -/
theorem negative_lt_outer (collar : Collar) : -collar.outerRadius < collar.outerRadius :=
  (Order.Arithmetic.neg_lt_neg_direct collar.outer_positive).trans collar.outer_positive

/-- Every strip's inner normal side lies strictly inside its outer side. -/
theorem neck_lt_outer (collar : Collar) : collar.neck < collar.outerRadius :=
  collar.neck_lt_radius.trans collar.small

/-- The bottom, right, top and left strips, in the positive cyclic order of the original square sides. -/
@[expose] def box (collar : Collar) (index : Fin 4) : Box :=
  if index.val = 0 then
    ⟨-collar.outerRadius, collar.outerRadius, -collar.outerRadius, -collar.neck,
      (negative_lt_outer collar).le, (Order.Arithmetic.neg_lt_neg_direct (neck_lt_outer collar)).le⟩
  else if index.val = 1 then
    ⟨collar.neck, collar.outerRadius, -collar.outerRadius, collar.outerRadius,
      (neck_lt_outer collar).le, (negative_lt_outer collar).le⟩
  else if index.val = 2 then
    ⟨-collar.outerRadius, collar.outerRadius, collar.neck, collar.outerRadius,
      (negative_lt_outer collar).le, (neck_lt_outer collar).le⟩
  else
    ⟨-collar.outerRadius, -collar.neck, -collar.outerRadius, collar.outerRadius,
      (Order.Arithmetic.neg_lt_neg_direct (neck_lt_outer collar)).le, (negative_lt_outer collar).le⟩

/-- Each retained strip has strictly positive width in both coordinate directions. -/
theorem box_proper (collar : Collar) (index : Fin 4) : (collar.box index).Proper := by
  unfold box
  split
  · exact ⟨(negative_lt_outer collar), Order.Arithmetic.neg_lt_neg_direct (neck_lt_outer collar)⟩
  · split
    · exact ⟨(neck_lt_outer collar), (negative_lt_outer collar)⟩
    · split
      · exact ⟨(negative_lt_outer collar), (neck_lt_outer collar)⟩
      · exact ⟨Order.Arithmetic.neg_lt_neg_direct (neck_lt_outer collar), (negative_lt_outer collar)⟩

/-- All four retained strips refine the same outer square. -/
theorem refines_outer (collar : Collar) (index : Fin 4) : (collar.box index).Refines collar.outerBox := by
  have negative : -collar.outerRadius ≤ 0 := (Order.Arithmetic.neg_lt_neg_direct collar.outer_positive).le
  have negativeNeck : -collar.neck ≤ 0 := (Order.Arithmetic.neg_lt_neg_direct collar.neck_positive).le
  unfold box
  split
  · exact ⟨Fraction.Order.Basic.le_refl _, Fraction.Order.Basic.le_refl _,
      Fraction.Order.Basic.le_refl _, negativeNeck.trans collar.outer_positive.le⟩
  · split
    · exact ⟨negative.trans collar.neck_positive.le, Fraction.Order.Basic.le_refl _,
        Fraction.Order.Basic.le_refl _, Fraction.Order.Basic.le_refl _⟩
    · split
      · exact ⟨Fraction.Order.Basic.le_refl _, Fraction.Order.Basic.le_refl _,
          negative.trans collar.neck_positive.le, Fraction.Order.Basic.le_refl _⟩
      · exact ⟨Fraction.Order.Basic.le_refl _, negativeNeck.trans collar.outer_positive.le,
          Fraction.Order.Basic.le_refl _, Fraction.Order.Basic.le_refl _⟩

/-- Every point of the original boundary lies strictly inside one of the four retained strips, including corners. -/
theorem covers (collar : Collar) {point : Gaussian.Basic.Canonical}
    (onBoundary : Box.Boundary.OnBoxBoundary collar.innerBox point) :
    ∃ index : Fin 4, (collar.box index).StrictContains point := by
  have lower := Order.Arithmetic.neg_lt_neg_direct collar.small
  have realLower := lower.trans_le onBoundary.1.1
  have realUpper := onBoundary.1.2.1.trans_lt collar.small
  have imaginaryLower := lower.trans_le onBoundary.1.2.2.1
  have imaginaryUpper := onBoundary.1.2.2.2.trans_lt collar.small
  rcases onBoundary.2 with left | right | bottom | top
  · refine ⟨3, ?_⟩
    change -collar.outerRadius < point.re ∧ point.re < -collar.neck ∧
      -collar.outerRadius < point.im ∧ point.im < collar.outerRadius
    rw [left]
    exact ⟨lower, Order.Arithmetic.neg_lt_neg_direct collar.neck_lt_radius,
      imaginaryLower, imaginaryUpper⟩
  · refine ⟨1, ?_⟩
    change collar.neck < point.re ∧ point.re < collar.outerRadius ∧
      -collar.outerRadius < point.im ∧ point.im < collar.outerRadius
    rw [right]
    exact ⟨collar.neck_lt_radius, collar.small, imaginaryLower, imaginaryUpper⟩
  · refine ⟨0, ?_⟩
    change -collar.outerRadius < point.re ∧ point.re < collar.outerRadius ∧
      -collar.outerRadius < point.im ∧ point.im < -collar.neck
    rw [bottom]
    exact ⟨realLower, realUpper, lower, Order.Arithmetic.neg_lt_neg_direct collar.neck_lt_radius⟩
  · refine ⟨2, ?_⟩
    change -collar.outerRadius < point.re ∧ point.re < collar.outerRadius ∧
      collar.neck < point.im ∧ point.im < collar.outerRadius
    rw [top]
    exact ⟨realLower, realUpper, collar.neck_lt_radius, collar.small⟩

/-- Select an actual retained strip whose interior contains the supplied boundary point.

The four coordinate predicates are tested in their retained cyclic order.
Whole-boundary coverage proves that the final strip succeeds when the
first three are rejected; the result includes its exact containment proof.
-/
def locate (collar : Collar) (point : Gaussian.Basic.Canonical)
    (onBoundary : Box.Boundary.OnBoxBoundary collar.innerBox point) :
    { index : Fin 4 // (collar.box index).StrictContains point } := by
  letI (index : Fin 4) : Decidable ((collar.box index).StrictContains point) := by
    unfold Box.StrictContains
    infer_instance
  exact if first : (collar.box 0).StrictContains point then ⟨0, first⟩
    else if second : (collar.box 1).StrictContains point then ⟨1, second⟩
    else if third : (collar.box 2).StrictContains point then ⟨2, third⟩
    else ⟨3, by
      obtain ⟨index, inside⟩ := collar.covers onBoundary
      have notFirst : index.val ≠ 0 := by
        intro equal
        have same : index = 0 := Fin.ext equal
        exact first (same ▸ inside)
      have notSecond : index.val ≠ 1 := by
        intro equal
        have same : index = 1 := Fin.ext equal
        exact second (same ▸ inside)
      have notThird : index.val ≠ 2 := by
        intro equal
        have same : index = 2 := Fin.ext equal
        exact third (same ▸ inside)
      have same : index = 3 := by
        apply Fin.ext
        have bounded := index.isLt
        omega0
      exact same ▸ inside⟩

private theorem real_square_le (point : Gaussian.Basic.Canonical) :
    point.re ^ 2 ≤ Gaussian.Norm.Basic.normSq point := by
  have bound := Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl (point.re ^ 2))
    (Order.Arithmetic.sq_nonneg_direct point.im)
  have first : point.re ^ 2 + 0 = point.re ^ 2 := by ring1
  have last : point.re ^ 2 + point.im ^ 2 = Gaussian.Norm.Basic.normSq point := by
    rw [Gaussian.Norm.Basic.normSq_eq_canonical]
    change _ = point.re * point.re + point.im * point.im
    ring1
  exact first.symm.trans_le (bound.trans_eq last)

private theorem imaginary_square_le (point : Gaussian.Basic.Canonical) :
    point.im ^ 2 ≤ Gaussian.Norm.Basic.normSq point := by
  have bound := Order.Arithmetic.add_le_add_direct
    (Order.Arithmetic.sq_nonneg_direct point.re) (Fraction.Order.Basic.le_refl (point.im ^ 2))
  have first : 0 + point.im ^ 2 = point.im ^ 2 := by ring1
  have last : point.re ^ 2 + point.im ^ 2 = Gaussian.Norm.Basic.normSq point := by
    rw [Gaussian.Norm.Basic.normSq_eq_canonical]
    change _ = point.re * point.re + point.im * point.im
    ring1
  exact first.symm.trans_le (bound.trans_eq last)

private theorem negative_square_lower (collar : Collar) {coordinate : Fraction.Rational}
    (bound : coordinate ≤ -collar.neck) : collar.neck ^ 2 ≤ coordinate ^ 2 := by
  have reversed := Order.Arithmetic.neg_le_neg_direct bound
  have same : - -collar.neck = collar.neck := by ring1
  have ordered : collar.neck ≤ -coordinate := same.symm.trans_le reversed
  have powered := Order.Arithmetic.pow_le_pow_direct collar.neck_positive.le ordered 2
  have square : (-coordinate) ^ 2 = coordinate ^ 2 := by ring1
  exact powered.trans_eq square

/-- The same positive inner-normal quadrance floor holds everywhere in every retained strip. -/
theorem parameter_lower (collar : Collar) (index : Fin 4) {point : Gaussian.Basic.Canonical}
    (inside : (collar.box index).Contains point) : collar.neck ^ 2 ≤ Gaussian.Norm.Basic.normSq point := by
  unfold box at inside
  split at inside
  · exact ((negative_square_lower collar) inside.2.2.2).trans (imaginary_square_le point)
  · split at inside
    · exact (Order.Arithmetic.pow_le_pow_direct collar.neck_positive.le inside.1 2).trans
        (real_square_le point)
    · split at inside
      · exact (Order.Arithmetic.pow_le_pow_direct collar.neck_positive.le inside.2.2.1 2).trans
          (imaginary_square_le point)
      · exact ((negative_square_lower collar) inside.2.1).trans (real_square_le point)

end Collar

end Purelib.Geometry.Rational.Box.Square
