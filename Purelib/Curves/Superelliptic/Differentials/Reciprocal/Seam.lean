module

import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Seam.Increments
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Seam.Primitives
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring

/-!
# Drift from the original retained reciprocal-seam offset

The actual primitive values at the common origin align the same original
full-row primitives. Their paired increment estimate then pays the drift
relative to that offset on the same common subsegment.
-/

public section

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Region.Budget.Mesh.Coordinates

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {baseAmbient otherAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget}
  {otherCell : Geometry.Grid.ClearGrid.Cell curve.polynomial otherAmbient}
  {otherClearance : Clearance.Box.Region.RegionClearance curve.polynomial otherCell.box}
  {otherBudget : Region.Budget otherCell otherClearance degree} {otherMesh : Mesh otherBudget}
  {bank : EdgeBank mesh} {other : EdgeBank otherMesh} {edge : PreparedBoxBoundary.Edge}
  {seam : EdgeBank.Seam bank other edge} {firstCoordinates : Coordinates mesh}
  {lastCoordinates : Coordinates otherMesh}
  {firstLocation : EntryLocation firstCoordinates seam.first.1}
  {lastLocation : EntryLocation lastCoordinates seam.last.1}
  {sheet : Fin degree.value} {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
  {queries : EdgeBank.Seam.QueriesAt budget mesh bank otherBudget otherMesh other edge seam
    firstCoordinates lastCoordinates firstLocation lastLocation sheet time unit}
  {firstCurrent firstStart lastCurrent lastStart : Nat}
  {prepared : EdgeBank.Seam.QueriesAt.BoundaryPreparation queries firstCurrent firstStart lastCurrent lastStart}
  {segment : EdgeBank.Seam.QueriesAt.BoundaryPreparation.CommonSegment prepared}

namespace SeamPrimitives

variable {rows : curve.RowPolynomials coefficients} {tolerance : Fraction.Rational}
  {paid : rows.SeamPayment prepared segment tolerance}

/-- The same retained additive origin offset bounds actual primitive drift on the common seam subsegment.

Both full mixed polynomials and primitive values remain unchanged. Only
the stored difference of their actual origin evaluations translates the
second primitive. No non-tree period or closed-surface defect is discarded.
-/
theorem offset_drift_le (retained : rows.SeamPrimitives paid) (positive : 0 < tolerance)
    (firstInverse : EdgeBank.Entry.Coordinates mesh seam.first.1)
    (lastInverse : EdgeBank.Entry.Coordinates otherMesh seam.last.1)
    {parameter : Fraction.Rational} (parameterUnit : 0 ≤ parameter ∧ parameter ≤ 1) :
    normSq (retained.first.primitive.value.eval
        (Affine.line prepared.1.center (segment.finish - prepared.1.center) parameter) -
      (retained.offset + retained.last.primitive.value.eval
        (Affine.line prepared.1.center (segment.finish - prepared.1.center) parameter))) ≤
      24 * paid.coefficientBound * tolerance * normSq (segment.finish - prepared.1.center) * parameter ^ 2 := by
  have increment := retained.increment_gap_le positive firstInverse lastInverse
    (first := parameter) (last := 0) parameterUnit (by decide)
  let point := Affine.line prepared.1.center (segment.finish - prepared.1.center) parameter
  let firstPrimitive := retained.first.primitive.value
  let lastPrimitive := retained.last.primitive.value
  have originRead := Affine.line_zero prepared.1.center (segment.finish - prepared.1.center)
  have originNorm := congrArg
    (fun origin : Canonical => normSq ((firstPrimitive.eval point - firstPrimitive.eval origin) -
      (lastPrimitive.eval point - lastPrimitive.eval origin))) originRead
  have parameterRead : parameter - 0 = parameter := by ring1
  have boundRead := congrArg (fun difference : Fraction.Rational =>
    24 * paid.coefficientBound * tolerance * normSq (segment.finish - prepared.1.center) * difference ^ 2)
    parameterRead
  have normalized := originNorm.symm.trans_le (increment.trans_eq boundRead)
  have algebra (first firstOrigin last lastOrigin : Canonical) :
      first - ((firstOrigin - lastOrigin) + last) = (first - firstOrigin) - (last - lastOrigin) := by ring1
  have offsetRead := congrArg (fun offset : Canonical =>
    retained.first.primitive.value.eval
      (Affine.line prepared.1.center (segment.finish - prepared.1.center) parameter) -
      (offset + retained.last.primitive.value.eval
        (Affine.line prepared.1.center (segment.finish - prepared.1.center) parameter))) retained.2.2.property
  exact (congrArg normSq (offsetRead.trans (algebra _ _ _ _))).trans_le normalized

end SeamPrimitives

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
