module

public import Purelib.Geometry.Plane.Point.RationalMap
public import Purelib.Geometry.Rational.Box.Polynomial.Clearance
public import Purelib.Geometry.Polygons.SignedArea.CoordinateFan
import Purelib.RationalFunctions.Multivariate.Bounds
import Purelib.Geometry.Plane.Point.BoxBounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Original rational map displacement from certified denominator boxes

Each coordinate consumes its own retained finite denominator check.
The corresponding numerator fold and the same denominator sample supply
the original quotient variation. Their sum pays the whole point displacement.
-/

public section

namespace Purelib.Geometry.Plane.Point.RationalMap

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Norm
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Polynomial.Clearance
open Purelib.Geometry.Polygons.SignedArea.CoordinateFan (coordinate)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Rational.Bounds

set_option genInjectivity false in
/-- The two independent checks retain both original denominator tables and all their outcomes. -/
structure DenominatorChecks (map : RationalMap) (box : Box) where
  /-- The retained original denominator sample for the first coordinate. -/
  xSample : Sample map.x.denominator box
  /-- The clearance outcome for the first coordinate denominator sample. -/
  xOutcome : Outcome xSample
  /-- The retained original denominator sample for the second coordinate. -/
  ySample : Sample map.y.denominator box
  /-- The clearance outcome for the second coordinate denominator sample. -/
  yOutcome : Outcome ySample

/-- Run both original denominator checks on the same supplied physical box. -/
def checkDenominators (map : RationalMap) (box : Box) : DenominatorChecks map box :=
  let first := prepare map.x.denominator box
  let last := prepare map.y.denominator box
  ⟨first.1, first.2, last.1, last.2⟩

/-- Finish the ordinary quotient bound using an original denominator Horner cache and its paid floor. -/
private def scalarVariation (input : RationalFunction 2) (box : Box)
    (denominator : Horner) (original : denominator = Sparse.Bounds.bounds input.denominator box.coordinateSqBound)
    (floor : Rational) (positive : 0 < floor)
    (lower : ∀ point, box.Contains (coordinate point) → floor ≤ input.denominator.eval point.environment ^ 2) :
    {scale : Rational // 0 ≤ scale ∧ ∀ first last : Point Rational,
      box.Contains (coordinate first) → box.Contains (coordinate last) →
        (input.eval (Point.environment first) - input.eval (Point.environment last)) ^ 2 ≤
          scale * Basic.normSq (coordinate first - coordinate last)} := by
  let numerator := Sparse.Bounds.bounds input.numerator box.coordinateSqBound
  let scale := Quotient.differenceBound numerator denominator floor
  have top := Sparse.Bounds.nonnegative input.numerator box.coordinateSqBound box.coordinateSqBound_nonneg
  have bottom := Sparse.Bounds.nonnegative input.denominator box.coordinateSqBound box.coordinateSqBound_nonneg
  rw [← original] at bottom
  refine ⟨scale, Quotient.differenceBound_nonnegative _ _ _ positive top.1 top.2 bottom.1 bottom.2, ?_⟩
  intro first last firstInside lastInside
  exact input.difference_sq_le box.coordinateSqBound (Basic.normSq (coordinate first - coordinate last))
    box.coordinateSqBound_nonneg (Basic.normSq_nonneg _) numerator denominator rfl original
    floor positive (Point.environment first) (Point.environment last)
    (lower first firstInside) (lower last lastInside)
    (first.environment_sq_le_coordinateSqBound box firstInside)
    (last.environment_sq_le_coordinateSqBound box lastInside)
    (first.environment_sub_sq_le_normSq last)

/-- Combine the original two quotient secants on their common paid closed box.

Each independently supplied denominator Horner table is consumed unchanged.
The positive uniform floors concern those same original quotient
denominators throughout the box. Their evidence may come from separate
exact range arguments or original retained anchor checks.
-/
def displacementScaleOfFloors (map : RationalMap) (box : Box)
    (first last : Horner)
    (firstOriginal : first = Sparse.Bounds.bounds map.x.denominator box.coordinateSqBound)
    (lastOriginal : last = Sparse.Bounds.bounds map.y.denominator box.coordinateSqBound)
    (floorX floorY : Rational) (positiveX : 0 < floorX) (positiveY : 0 < floorY)
    (lowerX : ∀ point, box.Contains (coordinate point) → floorX ≤ map.x.denominator.eval point.environment ^ 2)
    (lowerY : ∀ point, box.Contains (coordinate point) → floorY ≤ map.y.denominator.eval point.environment ^ 2) :
    {scale : Rational // 0 ≤ scale ∧ ∀ firstPoint lastPoint : Point Rational,
      box.Contains (coordinate firstPoint) → box.Contains (coordinate lastPoint) →
      Basic.normSq (coordinate (map.eval firstPoint) - coordinate (map.eval lastPoint)) ≤
        scale * Basic.normSq (coordinate firstPoint - coordinate lastPoint)} := by
  let horizontal := scalarVariation map.x box first firstOriginal floorX positiveX lowerX
  let vertical := scalarVariation map.y box last lastOriginal floorY positiveY lowerY
  refine ⟨horizontal.val + vertical.val, ?_, ?_⟩
  · exact (show (0 : Rational) = 0 + 0 by decide).trans_le
      (Arithmetic.add_le_add_direct horizontal.property.1 vertical.property.1)
  · intro firstPoint lastPoint firstInside lastInside
    have firstPaid := horizontal.property.2 firstPoint lastPoint firstInside lastInside
    have lastPaid := vertical.property.2 firstPoint lastPoint firstInside lastInside
    exact (Arithmetic.add_le_add_direct firstPaid lastPaid).trans_eq (by ring1)

/-- Compute the whole-point variation from the two original successful denominator checks.

Each original numerator is folded once. The same saved denominator data
pay all pairs in the original box, keeping the actual point displacement
rather than replacing it with the full diagonal.
-/
def displacementScale (map : RationalMap) (box : Box)
    (first : Sample map.x.denominator box) (last : Sample map.y.denominator box)
    (firstCertified : Certified first) (lastCertified : Certified last) :
    {scale : Rational // 0 ≤ scale ∧ ∀ firstPoint lastPoint : Point Rational,
      box.Contains (coordinate firstPoint) → box.Contains (coordinate lastPoint) →
      Basic.normSq (coordinate (map.eval firstPoint) - coordinate (map.eval lastPoint)) ≤
        scale * Basic.normSq (coordinate firstPoint - coordinate lastPoint)} :=
  map.displacementScaleOfFloors box first.horner last.horner first.horner_eq last.horner_eq
    first.squaredFloor last.squaredFloor firstCertified.squaredFloor_pos lastCertified.squaredFloor_pos
    firstCertified.squaredFloor_le lastCertified.squaredFloor_le

/-- Successful denominator checks certify the actual two original map domains on the same box. -/
theorem defined_of_denominatorChecks (map : RationalMap) (box : Box)
    (first : Sample map.x.denominator box) (last : Sample map.y.denominator box)
    (firstCertified : Certified first) (lastCertified : Certified last)
    (point : Point Rational) (inside : box.Contains (coordinate point)) : map.Defined point := by
  have nonzero (polynomial : Sparse Rational 2) (sample : Sample polynomial box)
      (certified : Certified sample) : polynomial.eval (Point.environment point) ≠ 0 := by
    intro zero
    have positive := certified.squaredFloor_pos.trans_le (certified.squaredFloor_le point inside)
    rewrite [zero] at positive
    exact lt_irrefl (0 : Rational) positive
  exact ⟨nonzero _ first firstCertified, nonzero _ last lastCertified⟩

end Purelib.Geometry.Plane.Point.RationalMap
