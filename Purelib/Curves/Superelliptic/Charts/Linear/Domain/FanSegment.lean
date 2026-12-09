module

public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.Side.Angular
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Geometry.Rational.Box.Square.Reciprocal
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedSegmentCuts
import Purelib.Polynomial.Dense.Gaussian.Basic

/-!
# Whole original fan faces along a true reciprocal affine segment

The saved diagonal cut intervals partition the actual affine time. Two
linear coordinate-zero cuts suffice. Every closed interval has one
original fan face valid throughout, even at its shared ray endpoints.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanSegment

open Purelib.Data.Fin.Cyclic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Square
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RationalFunctions.Curve.Canonical.Line
open ReciprocalSector (diagonalCoordinates diagonalCoordinates_line)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}
  {saved : LinearCharts curve degree} {first last : Canonical}

/-- The original radial cut bank on the two affine diagonal coordinates. -/
abbrev Partition (first last : Canonical) :=
  AxisPartition 0 1 (Radial.cuts (diagonalCoordinates first) (diagonalCoordinates last))

/-- The actual starting and finishing reciprocal coordinates lie in the same admitted square. -/
abbrev Prepared (saved : LinearCharts curve degree) (first last : Canonical) :=
  let domain := Box.symmetric (reciprocalDomainRadius saved.radius)
    (reciprocalDomainRadius_positive saved.radius_positive).le
  {_partition : Partition first last // domain.Contains first ∧ domain.Contains last}

/-- Select the finite original cut bank after checking both supplied geometric endpoints. -/
def prepare (saved : LinearCharts curve degree) (first last : Canonical) :
    let domain := Box.symmetric (reciprocalDomainRadius saved.radius)
      (reciprocalDomainRadius_positive saved.radius_positive).le
    PSum (Prepared saved first last) (¬ domain.Contains first ∨ ¬ domain.Contains last) := by
  let domain := Box.symmetric (reciprocalDomainRadius saved.radius)
    (reciprocalDomainRadius_positive saved.radius_positive).le
  by_cases firstInside : domain.Contains first
  · by_cases lastInside : domain.Contains last
    · exact .inl ⟨Radial.partition (diagonalCoordinates first) (diagonalCoordinates last),
        firstInside, lastInside⟩
    · exact .inr (.inr lastInside)
  · exact .inr (.inl firstInside)

/-- The actual original reciprocal side of a retained closed time interval. -/
def side (first last : Canonical) (cell : Interval) : Fin 4 :=
  Successor.cyclicSuccessor (by decide) (Radial.quadrant (diagonalCoordinates first) (diagonalCoordinates last) cell)

/-- Every actual original affine reading in that time interval belongs to its selected closed sector. -/
theorem side_contains (partition : Partition first last) (time : UnitParameter)
    (located : AxisPartition.Located partition time.val) :
    ReciprocalSector (side first last located.interval) (Affine.line first (last - first) time.val) := by
  let a := diagonalCoordinates first
  let b := diagonalCoordinates last
  let point := Affine.line first (last - first) time.val
  have sign := Radial.quadrant_contains a b partition located.member time.val located.inside
  have reads : Radial.coordinates a b time.val = ⟨(diagonalCoordinates point).re, (diagonalCoordinates point).im⟩ := by
    change Purelib.Geometry.Plane.Point.mk (PreparedSegmentCuts.point a b time.val).re
      (PreparedSegmentCuts.point a b time.val).im = _
    rewrite [PreparedSegmentCuts.point_eq_line, ← diagonalCoordinates_line first last time.val]
    rfl
  exact ReciprocalSector.of_diagonalQuadrant point _ (reads ▸ sign)

namespace Prepared

/-- At most three original closed intervals suffice for the path. -/
theorem count_le (prepared : Prepared saved first last) : prepared.val.count ≤ 3 :=
  Radial.count_le (diagonalCoordinates first) (diagonalCoordinates last) prepared.val

/-- Locate an actual point in the original face chosen by this retained interval.

The shared endpoints may be read independently from either adjacent
interval, so a tie never forces a different fan side. The true zero
branch retains the apex in whichever interval supplied the occurrence.
-/
def locateIn (saved : LinearCharts curve degree) (prepared : Prepared saved first last) (time : UnitParameter)
    (located : AxisPartition.Located prepared.val time.val) :
    {fan : saved.FanLocation (Affine.line first (last - first) time.val) //
      fan.1 = side first last located.interval} :=
  saved.locateSmallReciprocalPointOnSide (side first last located.interval) (Affine.line first (last - first) time.val)
    (Box.contains_line prepared.property.1 prepared.property.2 time.property) (side_contains prepared.val time located)

/-- Choose an actual retained interval and obtain its original fan reading at every supplied time. -/
def locate (saved : LinearCharts curve degree) (prepared : Prepared saved first last) (time : UnitParameter) :
    (located : AxisPartition.Located prepared.val time.val) ×
      {fan : saved.FanLocation (Affine.line first (last - first) time.val) //
        fan.1 = side first last located.interval} :=
  let located := prepared.val.locate time.val time.property
  ⟨located, locateIn saved prepared time located⟩

end Prepared

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanSegment
