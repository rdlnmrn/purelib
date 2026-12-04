module
import Purelib.Data.Rat.Fraction
import Purelib.Algebra.Field.ExplicitField
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Plane.Line.Incidence
import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Plane.Point.Quadrance
public import Purelib.Geometry.Triangles.Containment
import Purelib.Geometry.Triangles.Quadrea.Basic
import Purelib.Geometry.Trigonometry.QuadTriple.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat

open Purelib.Data.Rat.Fraction.Order

open Purelib.Geometry

open Purelib.Geometry.Plane.Line

open Purelib.Geometry.Plane.Point

open Purelib.Geometry.Triangles

/-!
# Divine Proportions, Exercises 6.3--6.6

The common spread ratio and the two null-triangle formulas are finite
consequences of the Quadrea-spread identity.  The rational triangle inequality
is the statement that the coordinate-determinant square is nonnegative; no
absolute value, square root, compactness, or extremum is introduced.
-/

public section

namespace Purelib.Geometry.Triangles.Quadrance.Rational.Bounds

variable {K : Type*} [Purelib.Algebra.Field.ExplicitField K]
section

/-- Exercise 6.6 (Triangle inequality): for any three constructive-rational points, the Cross-law square is at most
`4Q₁Q₂`. -/
theorem cross_law_square_le (first second third :
  Purelib.Geometry.Plane.Point Fraction.Rational) :
    (Quadrance.quadrance second third + Quadrance.quadrance first third -
        Quadrance.quadrance first second) ^ 2 ≤
      4 * Quadrance.quadrance second third * Quadrance.quadrance first third := by
  have fourNonnegative : (0 : Fraction.Rational) ≤ 4 := by decide
  have determinantSquareNonnegative :
      (0 : Fraction.Rational) ≤ Incidence.pointDeterminant first second third ^ 2 :=
    Arithmetic.sq_nonneg_direct _
  have areaNonnegative : (0 : Fraction.Rational) ≤ Quadrea.Basic.quadrea first second third := by
    rw [Quadrea.Basic.quadrea_coordinate_formula]
    exact Arithmetic.mul_nonneg_direct
      fourNonnegative determinantSquareNonnegative
  apply Arithmetic.le_of_sub_nonneg_direct
  calc
    (0 : Fraction.Rational) ≤ Quadrea.Basic.quadrea first second third := areaNonnegative
    _ = 4 * Quadrance.quadrance second third * Quadrance.quadrance first third -
        (Quadrance.quadrance second third + Quadrance.quadrance first third -
          Quadrance.quadrance first second) ^ 2 := by
            unfold Quadrea.Basic.quadrea Trigonometry.QuadTriple.Basic.archimedesFunction
            ring1

/-- A closed triangle stays inside any common quadrance bound on its vertices.

The displayed barycentric weights may vanish and the vertices may coincide or
be collinear. The proof uses their actual sum and the nonnegative weighted
variance of the three vertex displacements from the tag.
-/
theorem quadrance_le_of_liesOnTriangle
    (tag point first second third : Plane.Point Fraction.Rational) (bound : Fraction.Rational)
    (member : LiesOnTriangle point first second third)
    (firstBound : Quadrance.quadrance tag first ≤ bound)
    (secondBound : Quadrance.quadrance tag second ≤ bound)
    (thirdBound : Quadrance.quadrance tag third ≤ bound) :
    Quadrance.quadrance tag point ≤ bound := by
  obtain ⟨a, b, c, ha, hb, hc, mass, readback⟩ := member
  have energy := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct firstBound ha)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct secondBound hb))
    (Arithmetic.mul_le_mul_of_nonneg_left_direct thirdBound hc)
  have energyBound : a * Quadrance.quadrance tag first + b * Quadrance.quadrance tag second +
      c * Quadrance.quadrance tag third ≤ bound := by
    apply energy.trans_eq
    calc
      a * bound + b * bound + c * bound = (a + b + c) * bound := by ring1
      _ = bound := by rewrite [mass]; ring1
  have nonnegative (p q : Plane.Point Fraction.Rational) :
      0 ≤ Quadrance.quadrance p q := by
    unfold Quadrance.quadrance
    have h := Arithmetic.add_le_add_direct
      (Arithmetic.sq_nonneg_direct (q.x - p.x))
      (Arithmetic.sq_nonneg_direct (q.y - p.y))
    exact (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le h
  have variance := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct ha hb) (nonnegative first second))
      (Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct ha hc) (nonnegative first third)))
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct hb hc) (nonnegative second third))
  have varianceNonnegative : 0 ≤
      a * b * Quadrance.quadrance first second + a * c * Quadrance.quadrance first third +
        b * c * Quadrance.quadrance second third :=
    (show (0 : Fraction.Rational) = (0 + 0) + 0 by ring1).trans_le variance
  apply (Arithmetic.le_of_sub_nonneg_direct ?_).trans energyBound
  have identity :
      (a * Quadrance.quadrance tag first + b * Quadrance.quadrance tag second +
        c * Quadrance.quadrance tag third) - Quadrance.quadrance tag point =
      a * b * Quadrance.quadrance first second + a * c * Quadrance.quadrance first third +
        b * c * Quadrance.quadrance second third := by
    rewrite [← readback]
    dsimp only [Quadrance.quadrance, Affine.affineCombinationThree]
    calc
      _ = (a + b + c) * (a * ((first.x - tag.x) ^ 2 + (first.y - tag.y) ^ 2) +
          b * ((second.x - tag.x) ^ 2 + (second.y - tag.y) ^ 2) +
          c * ((third.x - tag.x) ^ 2 + (third.y - tag.y) ^ 2)) -
          ((a * (first.x - tag.x) + b * (second.x - tag.x) + c * (third.x - tag.x)) ^ 2 +
           (a * (first.y - tag.y) + b * (second.y - tag.y) + c * (third.y - tag.y)) ^ 2) := by
             have hx : a * (first.x - tag.x) + b * (second.x - tag.x) + c * (third.x - tag.x) =
                 a * first.x + b * second.x + c * third.x - tag.x := by
               calc
                 _ = a * first.x + b * second.x + c * third.x - (a + b + c) * tag.x := by ring1
                 _ = _ := by rewrite [mass]; ring1
             have hy : a * (first.y - tag.y) + b * (second.y - tag.y) + c * (third.y - tag.y) =
                 a * first.y + b * second.y + c * third.y - tag.y := by
               calc
                 _ = a * first.y + b * second.y + c * third.y - (a + b + c) * tag.y := by ring1
                 _ = _ := by rewrite [mass]; ring1
             rewrite [mass, hx, hy]
             ring1
      _ = _ := by ring1
  exact identity.symm ▸ varianceNonnegative

end

end Purelib.Geometry.Triangles.Quadrance.Rational.Bounds

end
