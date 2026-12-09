module

public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.FanSegment
public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.Side.ClockPath
import Purelib.Curves.Superelliptic.Charts.Linear.FaceCone.ContactSlide
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Geometry.Rational.Box.Square.Reciprocal
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Polynomial.Dense.Gaussian.Basic

/-!
# Restage an original retained reciprocal interval

The actual endpoints of one cell supply the local unit time. Its native
clock path reads the same original affine segment throughout the cell,
including the original approaches to a collapsed apex endpoint.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanSegment.Prepared

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Square
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}
  {saved : LinearCharts curve degree} {first last : Canonical}

/-- The actual interval is a member of the original retained partition. -/
abbrev Cell (prepared : Prepared saved first last) :=
  {interval : Interval // interval ∈ prepared.val.intervals}

namespace Cell

variable {prepared : Prepared saved first last}

/-- The same original lower endpoint in whole-segment unit time. -/
def start (cell : Cell prepared) : UnitParameter :=
  let bounds := prepared.val.interval_bounds cell.property
  ⟨cell.val.lower, bounds.1, cell.val.ordered.le.trans bounds.2⟩

/-- The same original upper endpoint in whole-segment unit time. -/
def finish (cell : Cell prepared) : UnitParameter :=
  let bounds := prepared.val.interval_bounds cell.property
  ⟨cell.val.upper, bounds.1.trans cell.val.ordered.le, bounds.2⟩

/-- Restage a local unit time into this same actual whole-segment interval. -/
@[expose] def sourceTime (cell : Cell prepared) (time : UnitParameter) : UnitParameter :=
  ContactSlide.interpolate cell.start cell.finish time

/-- The retained child time is the original affine interpolation of both stored interval endpoints. -/
theorem sourceTime_value (cell : Cell prepared) (time : UnitParameter) :
    (cell.sourceTime time).val = cell.val.lower + time.val * (cell.val.upper - cell.val.lower) :=
  (rfl)

/-- The same original interval contains every restaged time, including both directed endpoints. -/
def restaged (cell : Cell prepared) (time : UnitParameter) :
    AxisPartition.Located prepared.val (cell.sourceTime time).val := by
  let lower := cell.val.lower
  let upper := cell.val.upper
  let ordered : lower ≤ upper := cell.val.ordered.le
  refine ⟨cell.val, cell.property, ?_⟩
  change lower ≤ lower + time.val * (upper - lower) ∧ lower + time.val * (upper - lower) ≤ upper
  exact Box.coordinate_between ⟨Basic.le_refl _, ordered⟩ ⟨ordered, Basic.le_refl _⟩ time.property

/-- The true original affine reading at the retained lower endpoint. -/
@[expose] def firstPoint (cell : Cell prepared) : Canonical :=
  Affine.line first (last - first) cell.val.lower

/-- The true original affine reading at the retained upper endpoint. -/
@[expose] def lastPoint (cell : Cell prepared) : Canonical :=
  Affine.line first (last - first) cell.val.upper

/-- Local affine interpolation is the same original physical affine path at the restaged time. -/
theorem points_eq (cell : Cell prepared) (time : UnitParameter) :
    Affine.line cell.firstPoint (cell.lastPoint - cell.firstPoint) time.val =
      Affine.line first (last - first) (cell.sourceTime time).val :=
  Affine.line_interpolate first (last - first) cell.val.lower cell.val.upper time.val

/-- The actual retained closed sector holds throughout this restaged original cell. -/
theorem sector (cell : Cell prepared) (time : UnitParameter) :
    ReciprocalSector (side first last cell.val)
      (Affine.line cell.firstPoint (cell.lastPoint - cell.firstPoint) time.val) :=
  (cell.points_eq time).symm ▸ side_contains prepared.val (cell.sourceTime time) (cell.restaged time)

/-- Read one whole native program on the same original interval using its two actual physical endpoints. -/
def clockPath (saved : LinearCharts curve degree) (prepared : Prepared saved first last) (cell : Cell prepared) :
    ReciprocalSector.ClockPath saved (side first last cell.val) cell.firstPoint cell.lastPoint :=
  ReciprocalSector.lineClockPath saved cell.firstPoint cell.lastPoint (side first last cell.val)
    (Box.contains_line prepared.property.1 prepared.property.2 cell.start.property)
    (Box.contains_line prepared.property.1 prepared.property.2 cell.finish.property) cell.sector

/-- Use the supplied retained clock program to read the original whole-segment point. -/
def location (saved : LinearCharts curve degree) (cell : Cell prepared)
    (path : ReciprocalSector.ClockPath saved (side first last cell.val) cell.firstPoint cell.lastPoint)
    (time : UnitParameter) : saved.FanLocation (Affine.line first (last - first) (cell.sourceTime time).val) :=
  ⟨side first last cell.val, ⟨path.1 time, (path.2.property time).trans (cell.points_eq time)⟩⟩

/-- The location retains the same actual sector and the same supplied native clocks together. -/
theorem location_clocks (saved : LinearCharts curve degree) (cell : Cell prepared)
    (path : ReciprocalSector.ClockPath saved (side first last cell.val) cell.firstPoint cell.lastPoint)
    (time : UnitParameter) :
    (location saved cell path time).1 = side first last cell.val ∧
      (location saved cell path time).2.val = path.1 time :=
  ⟨rfl, rfl⟩

/-- The starting endpoint retains the local clock pair from the same whole program. -/
def startLocation (saved : LinearCharts curve degree) (cell : Cell prepared)
    (path : ReciprocalSector.ClockPath saved (side first last cell.val) cell.firstPoint cell.lastPoint) :
    saved.FanLocation cell.firstPoint :=
  let zero : UnitParameter := ⟨0, by decide, by decide⟩
  ⟨side first last cell.val, ⟨path.1 zero, (path.2.property zero).trans (Affine.line_zero _ _)⟩⟩

/-- The finishing endpoint retains the local clock pair from the same whole program. -/
def finishLocation (saved : LinearCharts curve degree) (cell : Cell prepared)
    (path : ReciprocalSector.ClockPath saved (side first last cell.val) cell.firstPoint cell.lastPoint) :
    saved.FanLocation cell.lastPoint :=
  let one : UnitParameter := ⟨1, by decide, by decide⟩
  ⟨side first last cell.val, ⟨path.1 one, (path.2.property one).trans (Affine.line_one _ _)⟩⟩

/-- Both endpoint clocks are exactly those of the supplied original path. -/
theorem endpoint_clocks (saved : LinearCharts curve degree) (cell : Cell prepared)
    (path : ReciprocalSector.ClockPath saved (side first last cell.val) cell.firstPoint cell.lastPoint) :
    (startLocation saved cell path).2.val = path.1 ⟨0, by decide, by decide⟩ ∧
      (finishLocation saved cell path).2.val = path.1 ⟨1, by decide, by decide⟩ :=
  ⟨rfl, rfl⟩

/-- Both endpoint locations retain the same selected original side. -/
theorem endpoint_sides (saved : LinearCharts curve degree) (cell : Cell prepared)
    (path : ReciprocalSector.ClockPath saved (side first last cell.val) cell.firstPoint cell.lastPoint) :
    (startLocation saved cell path).1 = side first last cell.val ∧
      (finishLocation saved cell path).1 = side first last cell.val :=
  ⟨rfl, rfl⟩

end Cell

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanSegment.Prepared
