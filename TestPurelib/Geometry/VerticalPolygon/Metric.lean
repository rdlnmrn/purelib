module

import Purelib.Geometry.Rational.Polygon.Vertical.Euclidean
import Purelib.Geometry.Rational.Polygon.Vertical.Exterior
meta import Purelib.Geometry.Rational.Polygon.Vertical.Exterior
import Purelib.Geometry.Rational.Polygon.Vertical.Period
meta import Purelib.Geometry.Rational.Polygon.Vertical.Period
import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Prepare
meta import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Prepare
import Purelib.Geometry.Plane.Metric.Field
meta import Purelib.Geometry.Plane.Metric.Field

/-! # Exact original-chart metric admission from a paid physical enclosure -/

namespace TestPurelib.Geometry.VerticalPolygon.Metric

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Rational.Polygon.Vertical

/-- The actual lower triangle of a unit square, ordered around its original directed seam. -/
private def lower : List (List (Point Rational)) := [[⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩]]

/-- The upper chart carries the actual opposite directed diagonal. -/
private def upper : List (List (Point Rational)) := [[⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩]]

/-- The physically varying second diagonal coefficient is the actual determinant of this field. -/
private def varying : Field :=
  ⟨.constant 1, .constant 0, .add (.constant 2) (.mul (.constant (1 / 16)) (.coordinate 0))⟩

/-- A paid physical enclosure supplies the same original composed field's floors at the requested depth. -/
private def checkVarying (loops : List (List (Point Rational))) : Option Bool :=
  match Region.prepare loops with
  | .ready region =>
    let surface := region.surface
    let hadUnresolved := (Triangles.Surface.squareCells region.triangles).any fun cell =>
      match surface.checkSquareMetric cell varying 1 with
      | .inconclusive _ => true
      | _ => false
    match region.preparePeriod varying 1 with
    | .ready sources =>
      if (Triangles.Surface.squareCells region.triangles).all (fun cell =>
          let admitted := sources.admission cell
          decide (0 < admitted.firstLower ∧ 0 < admitted.determinantLower))
      then some hadUnresolved else none
    | _ => none
  | _ => none

/-- A genuine native failure remains the selected original invalidity at the original physical image. -/
private def checkInvalid : Bool :=
  let invalid : Field := ⟨.constant (-1), .constant 0, .constant 1⟩
  match Region.prepare lower with
  | .ready region =>
    match region.preparePeriod invalid 1 with
    | .invalid _ _ point _ _ => decide ((invalid.formAt point).matrix.a = -1)
    | _ => false
  | _ => false

#guard checkVarying lower == some true
#guard (checkVarying upper).isSome
#guard checkInvalid

/-- Constant pulled-back metric quadrance and exterior winding contract on a positive-determinant frame. -/
example (direction : Point Rational) :
    (constantMetric ⟨2, 1, 0, 1⟩).quadrance direction =
      (Purelib.Geometry.Plane.Metric.Gram.ofCoefficients 1 0 1).quadrance
        (Purelib.Geometry.Plane.Point.Vector.transform ⟨2, 1, 0, 1⟩ direction) :=
  constantMetric_quadrance ⟨2, 1, 0, 1⟩ direction

/-- Quantified contract check for `Region.constantMetricExteriorWinding`. -/
example {loops : List (List (Point Rational))} (region : Region loops)
    (frame : Purelib.LinearAlgebra.Coordinates2.Matrix Rational) (positive : 0 < frame.determinant)
    (accepted : (region.frameFans frame positive).Accepted) :=
  region.constantMetricExteriorWinding frame positive accepted

end TestPurelib.Geometry.VerticalPolygon.Metric
