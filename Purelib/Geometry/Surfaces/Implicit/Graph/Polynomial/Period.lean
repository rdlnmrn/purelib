module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Polynomial.Chart
public import Purelib.Geometry.Rational.Polygon.Vertical.Period.Reader
import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Side
import Purelib.Geometry.Rational.Polygon.Vertical.Triangulation

/-! # Periods on the original oriented polygon trim of a polynomial graph -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Polygon.Vertical
open Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface (SquareCell SquareSide)
open Purelib.Geometry.Triangles
open Purelib.Polynomial.Multivariate (Sparse)

variable {loops : List (List (Point Rational))}

/-- An actual generated square point stays in the original checked planar trim. -/
private theorem squarePoint_inTrim (region : Region loops) (cell : SquareCell region.triangles)
    (point : Point Rational) (inside : BarycentricSquare.Domain point) :
    region.sweep.Contains (region.surface.squarePoint cell point) := by
  let face := region.triangles.faces[cell.1.val]'cell.1.isLt
  have contained := (region.surface.squareImages cell (Triangles.Surface.mem_squareCells _ _) point inside).2
  rw [← region.surface.squarePoint_eq cell point inside] at contained
  exact (region.triangles.covers _).mpr ⟨face, List.getElem_mem _, contained⟩

/-- Lift the actual directed side clock of a checked polygon into the original trimmed sparse level.

The original square side retains its coordinate domain and direction. The
polynomial lift reads that same parameter at every point of its unit clock.
-/
public theorem polynomialSide_onTrim (height : Sparse Rational 2) (normal : Fin 3)
    (region : Region loops) (side : SquareSide region.triangles)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    PolynomialTrimmed height normal region.sweep.Contains
      (polynomialPosition height normal (side.physicalPoint region.surface time)) := by
  have inside := side.nativePoint_mem time lower upper
  have inTrim := squarePoint_inTrim region side.1 (side.nativePoint time) inside
  rw [region.surface.squarePoint_eq side.1 (side.nativePoint time) inside] at inTrim
  rw [side.physicalPoint_eq region.surface time lower upper]
  exact (polynomialChart height normal region.sweep.Contains).image_mem _ inTrim

/-- Prepare the original oriented planar trim with the polynomial graph's exact induced metric.

Every generated square receives the analytic unit floors of the same
polynomial height. The polygon sweep, winding checks and typed outcomes
remain those of the original input loops.
-/
public def preparePolynomialPeriod (height : Sparse Rational 2) (loops : List (List (Point Rational))) :
    Region.LoopsPeriodPreparation loops (polynomialMetric height) 0 :=
  Region.prepareLoopsPeriodUsing loops (polynomialMetric height) 0 fun region =>
    region.preparePeriodOfAdmissions (polynomialMetric height) 0 fun _ => polynomialMetric_admission height _

/-- Read the original polygon's signed area, directed smooth boundary and corners on the polynomial graph.

A paid reading uses the original induced metric and the independent
Euler count of the retained planar triangulation. Any failed or unresolved
preparation retains its original typed attempt.
-/
public def readPolynomialPeriod (height : Sparse Rational 2) (loops : List (List (Point Rational)))
    (request : Request) : Region.LoopsRequestedPeriodOutcome loops (polynomialMetric height) request 0 :=
  (preparePolynomialPeriod height loops).readRequested request

end Purelib.Geometry.Surfaces.Implicit.Graph
