module

import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Stationary
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Prepare
import Purelib.Polynomial.Dense.Evaluation

/-!
# Singleton winding on original paths

The axis and non-axis paths retain their own whole comparisons and positive
clearances. The zero path demonstrates that a nonexistent clearance cannot
be supplied to the singleton producer.
-/

namespace TestPurelib.Geometry.Rational.TurningStationaryResolution

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Events
open Purelib.Geometry.Rational.Plane.Turn
open Path.Winding

/-- The actual original interval. -/
private def bounds : Interval.Bounds := ⟨0, 1, by decide⟩

/-- The original positive imaginary-axis path. -/
private def axis : PolynomialEdge := ⟨⟨[]⟩, ⟨[1]⟩, 0, 1⟩

/-- The original non-axis path. -/
private def diagonal : PolynomialEdge := ⟨⟨[1]⟩, ⟨[1]⟩, 0, 1⟩

/-- The original zero path. -/
private def zero : PolynomialEdge := ⟨⟨[]⟩, ⟨[]⟩, 0, 1⟩

/-- The axis path's retained whole comparison uses the actual finite scanner. -/
private def axisWhole : Comparison axis (2 : Rational) :=
  Comparison.ofResolution (by decide) rfl rfl
    (.cell ((Prepare.cauchyEventResolution? axis.realPart axis.imagPart bounds).get (by decide)))

/-- The diagonal path's retained whole comparison uses the actual finite scanner. -/
private def diagonalWhole : Comparison diagonal (2 : Rational) :=
  Comparison.ofResolution (by decide) rfl rfl
    (.cell ((Prepare.cauchyEventResolution? diagonal.realPart diagonal.imagPart bounds).get (by decide)))

/-- The original axis path has positive clearance on its whole comparison interval. -/
private def axisClearance : Clearance.Pair.Basic.Certificate axis.realPart axis.imagPart axisWhole.interval :=
  ⟨1, by decide, by
    intro time _
    change (1 : Rational) ≤ (0 : Dense.Rational.Basic.CoordinatePolynomial).eval time ^ 2 +
      (DensePolynomial.constant (1 : Rational)).eval time ^ 2
    rw [DensePolynomial.eval_zero, DensePolynomial.eval_constant]
    decide⟩

/-- The original diagonal path has positive clearance on its whole comparison interval. -/
private def diagonalClearance : Clearance.Pair.Basic.Certificate diagonal.realPart diagonal.imagPart
    diagonalWhole.interval :=
  ⟨1, by decide, by
    intro time _
    change (1 : Rational) ≤ (DensePolynomial.constant (1 : Rational)).eval time ^ 2 +
      (DensePolynomial.constant (1 : Rational)).eval time ^ 2
    rw [DensePolynomial.eval_constant]
    decide⟩

/-- The axis path's original midpoint produces a zero-crossing singleton entry. -/
theorem axis_crossings :
    (Stationary.entry (by decide) axisWhole axisClearance (1 / 2) (by constructor <;> decide)).crossings = 0 :=
  Stationary.crossings _ _ _ _ _

/-- The non-axis path's original initial parameter produces a zero-crossing singleton entry. -/
theorem diagonal_crossings :
    (Stationary.entry (by decide) diagonalWhole diagonalClearance 0 (by constructor <;> decide)).crossings = 0 :=
  Stationary.crossings _ _ _ _ _

/-- The actual axis selector uses its nonzero imaginary coordinate. -/
theorem axis_selects_imaginary :
    (match Stationary.halfPlane axisWhole axisClearance (1 / 2) (by constructor <;> decide) with
    | .imaginary _ => true
    | _ => false) = true := by decide

/-- The actual diagonal selector uses its nonzero real coordinate. -/
theorem diagonal_selects_real :
    (match Stationary.halfPlane diagonalWhole diagonalClearance 0 (by constructor <;> decide) with
    | .real _ => true
    | _ => false) = true := by decide

/-- The axis singleton retains its original raw zero and zero lift. -/
theorem axis_raw : (axis.restrict (1 / 2) (1 / 2)).doubledWinding = 0 :=
  Stationary.raw (by decide) axisWhole axisClearance (1 / 2) (by constructor <;> decide)

/-- The diagonal singleton lift is the actual zero displacement. -/
theorem diagonal_turn :
    (Stationary.entry (by decide) diagonalWhole diagonalClearance 0 (by constructor <;> decide)).turn =
      Lifted.zero (by decide) :=
  Stationary.turn _ _ _ _ _

/-- The zero path cannot have a positive whole-interval pair clearance. -/
theorem zero_clearance_impossible
    (clearance : Clearance.Pair.Basic.Certificate zero.realPart zero.imagPart bounds) : False := by
  have nonzero := clearance.eval_ne_zero (x := 0) (by constructor <;> decide)
  cases nonzero with
  | inl real => exact real (by decide)
  | inr imaginary => exact imaginary (by decide)

end TestPurelib.Geometry.Rational.TurningStationaryResolution
