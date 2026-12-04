module

public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Side.OneForm
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
import Purelib.Integration.Partition.Interval.Reading.Reversal
import Purelib.Tactic.Ring

/-! # Exact dyadic endpoint correction on the original paired square sides -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface.SquareSide

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Rational (Box)
open Purelib.Integration.Partition renaming Interval → SideCell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {loops : List (List (Point Rational))} {saved : Prepared loops} {triangles : Triangles saved}

/-- The original paired square sums differ by the exact ordered endpoint correction.

Both sides use the same native left-tag clock and the same original
physical one-form. Reversal keeps the original physical values and
compares both exact endpoint tags of the first directed occurrence.
-/
theorem Reversed.taggedPullback_add_eq {surface : triangles.Surface} {first last : SquareSide triangles}
    (reversed : Reversed surface first last)
    (firstExpr : RationalMap.Expressions (surface.squareMap first.1))
    (lastExpr : RationalMap.Expressions (surface.squareMap last.1))
    (forms : VectorData (RationalFunction 2) 2) (clock : QuarterPeriod.Quadrature)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 →
      ∀ component, (forms.get component).Defined (environment (last.point surface time))) :
    let coefficient (side : SquareSide triangles) (expressions : RationalMap.Expressions (surface.squareMap side.1))
        (time : Rational) :=
      (Box.unit.sideCoefficient
        (RationalMap.pullbackForm expressions (RationalMap.composeForm (surface.squareMap side.1) forms))
        side.2 time).re
    let a := coefficient first firstExpr
    let b := coefficient last lastExpr
    SideCell.taggedReading clock.cells a + SideCell.taggedReading clock.cells b =
      (1 / 2 : Rational) ^ clock.depth * (a 0 - a 1) := by
  let coefficient (side : SquareSide triangles) (expressions : RationalMap.Expressions (surface.squareMap side.1))
      (time : Rational) :=
    (Box.unit.sideCoefficient
      (RationalMap.pullbackForm expressions (RationalMap.composeForm (surface.squareMap side.1) forms))
      side.2 time).re
  let a := coefficient first firstExpr
  let b := coefficient last lastExpr
  have identity (time : Rational) (inside : QuarterPeriod.span.Contains time) :
      b time = -a (QuarterPeriod.span.lower + QuarterPeriod.span.upper - time) := by
    have reversedTime : QuarterPeriod.span.lower + QuarterPeriod.span.upper - time = 1 - time := by
      change 0 + 1 - time = 1 - time
      ring1
    rw [reversedTime]
    exact reversed.pullbackCoefficient_reverse firstExpr lastExpr forms time inside.1 inside.2
      (defined time inside.1 inside.2)
  have correction := SideCell.taggedReading_add_reverse_eq QuarterPeriod.span clock.depth a b identity
  have width : QuarterPeriod.span.width = 1 := by decide +kernel
  rw [width, Fraction.Field.one_mul] at correction
  exact clock.cells_eq.symm ▸ correction

end Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface.SquareSide

end
