module

meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Algebra.Group.Basic
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! Exact incidence for vertical lines and boundary-centred circles in the upper half-plane. -/

public section

namespace Purelib.Geometry.Plane.Metric.UpperHalfPlane

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field
open Purelib.Data.Rat.Fraction.Order.Arithmetic

set_option genInjectivity false in
/-- The support of a half-plane geodesic in rational coordinates. -/
inductive Geodesic where
  /-- A vertical line with the displayed abscissa. -/
  | vertical (abscissa : Rational)
  /-- A circle orthogonal to the boundary, with rational centre and squared radius. -/
  | circle (centre radiusSq : Rational) (positive : 0 < radiusSq)

constructive_injectivity Geodesic

namespace Geodesic

/-- Exact incidence on the original line or circle at positive height. -/
@[expose] def Contains (geodesic : Geodesic) (point : Canonical) : Prop :=
  0 < point.im ∧ match geodesic with
    | .vertical abscissa => point.re = abscissa
    | .circle centre radiusSq _ => (point.re - centre) ^ 2 + point.im ^ 2 = radiusSq

/-- The circle centred on the boundary through a point of positive height. -/
private def circleAt (centre : Rational) (point : Canonical) (height : 0 < point.im) : Geodesic :=
  .circle centre ((point.re - centre) ^ 2 + point.im ^ 2)
    (add_pos_of_nonneg_of_pos_direct (sq_nonneg_direct _) (exact_rational_sq_pos height.ne'))

/-- The boundary abscissa equidistant from points with distinct abscissae. -/
private def equidistant (first second : Canonical) : Rational :=
  (first.re ^ 2 + first.im ^ 2 - (second.re ^ 2 + second.im ^ 2)) /
    (2 * (first.re - second.re))

/-- Construct a geodesic through two points at positive height. Coincident points select
their vertical line. -/
def through (first second : Canonical) (height : 0 < first.im) : Geodesic :=
  if first.re = second.re then .vertical first.re else circleAt (equidistant first second) first height

/-- The first point belongs to the constructed geodesic. -/
theorem through_first (first second : Canonical) (height : 0 < first.im) :
    (through first second height).Contains first := by
  unfold through
  split <;> exact ⟨height, rfl⟩

/-- Twice the difference of distinct rational coordinates is nonzero. -/
private theorem twice_diff_ne_zero {a b : Rational} (different : a ≠ b) :
    2 * (a - b) ≠ 0 :=
  mul_ne_zero_direct (by decide +kernel : (2 : Rational) ≠ 0)
    (fun zero => different (Purelib.Algebra.Group.eq_of_sub_eq_zero zero))

/-- Clearing the rational denominator gives the perpendicular-bisector equation. -/
private theorem equidistant_mul {first second : Canonical} (different : first.re ≠ second.re) :
    equidistant first second * (2 * (first.re - second.re)) =
      first.re ^ 2 + first.im ^ 2 - (second.re ^ 2 + second.im ^ 2) :=
  div_mul_cancel_of_ne _ _ (twice_diff_ne_zero different)

/-- The second point also belongs to the constructed geodesic. -/
theorem through_second (first second : Canonical) (firstHeight : 0 < first.im)
    (secondHeight : 0 < second.im) : (through first second firstHeight).Contains second := by
  unfold through
  split
  · rename_i same
    exact ⟨secondHeight, same.symm⟩
  · rename_i different
    refine ⟨secondHeight, ?_⟩
    change (second.re - equidistant first second) ^ 2 + second.im ^ 2 =
      (first.re - equidistant first second) ^ 2 + first.im ^ 2
    apply Purelib.Algebra.Group.eq_of_sub_eq_zero
    calc
      _ = equidistant first second * (2 * (first.re - second.re)) -
        (first.re ^ 2 + first.im ^ 2 - (second.re ^ 2 + second.im ^ 2)) := by ring1
      _ = 0 := by
        rw [equidistant_mul different]
        ring1

/-- Distinct points of positive height determine a unique geodesic support. -/
theorem eq_through {geodesic : Geodesic} {first second : Canonical} (different : first ≠ second)
    (firstOn : geodesic.Contains first) (secondOn : geodesic.Contains second) :
    geodesic = through first second firstOn.1 := by
  cases geodesic with
  | vertical abscissa =>
    have firstX : first.re = abscissa := firstOn.2
    have secondX : second.re = abscissa := secondOn.2
    rw [through, ite_eq_left (firstX.trans secondX.symm), firstX]
  | circle centre radiusSq positive =>
    have firstEq : (first.re - centre) ^ 2 + first.im ^ 2 = radiusSq := firstOn.2
    have secondEq : (second.re - centre) ^ 2 + second.im ^ 2 = radiusSq := secondOn.2
    have differentX : first.re ≠ second.re := by
      intro sameX
      have squares : first.im ^ 2 = second.im ^ 2 := by
        rw [sameX] at firstEq
        apply Purelib.Algebra.Group.eq_of_sub_eq_zero
        calc
          _ = ((second.re - centre) ^ 2 + first.im ^ 2) -
            ((second.re - centre) ^ 2 + second.im ^ 2) := by ring1
          _ = 0 := by
            rw [firstEq, secondEq]
            ring1
      have sameY : first.im = second.im := by
        apply Purelib.Algebra.Group.eq_of_sub_eq_zero
        apply mul_right_cancel_of_ne (add_pos_of_pos_of_nonneg_direct firstOn.1 secondOn.1.1).ne'
        calc
          _ = first.im ^ 2 - second.im ^ 2 := by ring1
          _ = 0 * (first.im + second.im) := by
            rw [squares]
            ring1
      exact different (Purelib.Data.Gaussian.Basic.ext sameX sameY)
    have centreEq : centre = equidistant first second := by
      apply mul_right_cancel_of_ne (twice_diff_ne_zero differentX)
      rw [equidistant_mul differentX]
      apply Purelib.Algebra.Group.eq_of_sub_eq_zero
      calc
        _ = ((second.re - centre) ^ 2 + second.im ^ 2) -
          ((first.re - centre) ^ 2 + first.im ^ 2) := by ring1
        _ = 0 := by
          rw [firstEq, secondEq]
          ring1
    rw [through, ite_eq_right differentX, ← centreEq, circleAt]
    cases firstEq
    rfl

/-- Swapping two points of positive height selects the same geodesic support. -/
theorem through_symm {first second : Canonical}
    (firstHeight : 0 < first.im) (secondHeight : 0 < second.im) :
    through first second firstHeight = through second first secondHeight := by
  by_cases same : first = second
  · subst same
    rfl
  · exact eq_through (Ne.symm same) (through_second first second firstHeight secondHeight)
      (through_first first second firstHeight)

end Geodesic

end Purelib.Geometry.Plane.Metric.UpperHalfPlane

end
