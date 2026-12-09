module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Geometry.ClearPath

public import Purelib.Polynomial.Geometry.Grid.Axis.Span
import Purelib.Polynomial.Geometry.Grid.AxisWalks
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Geometry.Grid.Walks
public import Purelib.Polynomial.Geometry.Grid.CellBoundary
import Purelib.Data.Gaussian.Components.Basic

/-!
# Complete adjacent-axis walks and their exact edge sums

An axis containing both bounds visits every retained adjacent interval once.
Its executable spine is built directly from the ordered list, without four
independent endpoint searches when assembling an enclosing frame.
-/

namespace Purelib.Polynomial.Geometry.Grid.Axis.Full

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Data.List

namespace EdgeValues

variable {polynomial : ClearPath.GaussianPolynomial} {ambient : Box} {grid :
  ClearGrid polynomial ambient}

/-- Endpoint equality transport preserves a walk's edge-value sum. -/
public theorem walk_castEndpoints (values : CellBoundary.EdgeValues) {start finish first last :
  Gaussian.Basic.Canonical}
    (walk : Walks.Walk grid start finish) (startEq : start = first) (finishEq : finish = last) :
    values.walk (walk.castEndpoints startEq finishEq) = values.walk walk := by
  cases startEq
  cases finishEq
  rfl

/-- A horizontal increasing walk sums the readings of its actual retained intervals. -/
public theorem walk_horizontalIncreasing (values : CellBoundary.EdgeValues) (line :
  ClearGrid.HorizontalLine polynomial ambient) (member : line ∈ grid.horizontal) :
    {start finish : Fraction.Rational} → (walk : AxisWalks.IncreasingWalk grid.xIntervals start finish) →
    values.walk (Walks.Walk.horizontalIncreasing line member walk) =
      CellBoundary.sumValues (fun interval => values.horizontal interval.lower.coordinate
        interval.upper.coordinate line.coordinate) walk.edges
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ tail => congrArg (fun total => _ + total)
    (EdgeValues.walk_horizontalIncreasing values line member tail)

/-- A vertical increasing walk sums the readings of its actual retained intervals. -/
public theorem walk_verticalIncreasing (values : CellBoundary.EdgeValues) (line :
  ClearGrid.VerticalLine polynomial ambient) (member : line ∈ grid.vertical) :
    {start finish : Fraction.Rational} → (walk : AxisWalks.IncreasingWalk grid.yIntervals start finish) →
    values.walk (Walks.Walk.verticalIncreasing line member walk) =
      CellBoundary.sumValues (fun interval => values.vertical line.coordinate interval.lower.coordinate
        interval.upper.coordinate) walk.edges
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ tail => congrArg (fun total => _ + total)
    (EdgeValues.walk_verticalIncreasing values line member tail)

end EdgeValues

end Purelib.Polynomial.Geometry.Grid.Axis.Full
