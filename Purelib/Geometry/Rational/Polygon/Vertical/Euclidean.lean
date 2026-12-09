module

public import Purelib.Geometry.Rational.Polygon.Vertical.Winding
import Purelib.Geometry.Plane.Metric.Pullback
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Plane.Point.Determinant

/-! Exterior winding in a rational frame for a constant polygon metric. -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (mul_pos_direct)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Point.Vector (displacement transform transform_displacement transform_determinant)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Topology.Surface.Triangulation

variable {loops : List (List (Purelib.Geometry.Plane.Point Rational))}

/-- The constant form seen in an original rational linear frame. -/
def constantMetric (frame : Matrix Rational) : Gram Rational :=
  (Gram.ofCoefficients 1 0 1).pullback frame

/-- Quadrance in the constant form is Euclidean quadrance of the same transformed direction. -/
theorem constantMetric_quadrance (frame : Matrix Rational) (direction : Purelib.Geometry.Plane.Point Rational) :
    (constantMetric frame).quadrance direction =
      (Gram.ofCoefficients 1 0 1).quadrance (transform frame direction) :=
  Gram.pullback_quadrance _ _ _

/-- A positive-determinant rational frame preserves all original face orientations. -/
private theorem frame_sector_positive (region : Region loops) (frame : Matrix Rational)
    (positive : 0 < frame.determinant) (corner : Corner region.triangles.mesh.triangulation) :
    0 < affineSectorDet (fun vertex => transform frame (region.vertexPoint vertex)) corner := by
  let first := region.vertexPoint corner.vertex
  let next := region.vertexPoint corner.next.vertex
  let previous := region.vertexPoint corner.previous.vertex
  change 0 < positionDeterminant
    (displacement (transform frame first) (transform frame next))
    (displacement (transform frame first) (transform frame previous))
  rw [transform_displacement frame first next, transform_displacement frame first previous, transform_determinant]
  exact mul_pos_direct positive (region.sector_positive corner)

/-- The original corner fan in the Euclidean coordinates of a positive rational frame. -/
def Region.frameRays (region : Region loops) (frame : Matrix Rational)
    (positive : 0 < frame.determinant) :
    AffineRays (fun vertex => transform frame (region.vertexPoint vertex)) 1
      region.triangles.mesh.triangulation :=
  AffineRays.ofOrientation (fun vertex => transform frame (region.vertexPoint vertex)) 1
    region.triangles.mesh.triangulation (frame_sector_positive region frame positive)

/-- Prepare the exact exterior fan without sampling angular values. -/
def Region.frameFans (region : Region loops) (frame : Matrix Rational) (positive : 0 < frame.determinant) :
    AffineRays.LinkReadings (region.frameRays frame positive) region.surface.manifold :=
  AffineRays.LinkReadings.ofManifold (region.frameRays frame positive) region.surface.manifold

/-- The exterior turn in the constant pulled-back metric is the original polygon's Euler turn. -/
theorem Region.constantMetricExteriorWinding (region : Region loops) (frame : Matrix Rational)
    (positive : 0 < frame.determinant) (accepted : (region.frameFans frame positive).Accepted) :
    let unit : (0 : Rational) < 1 := by decide +kernel
    Lifted.sum unit ((region.frameFans frame positive).exteriorTurn unit)
      (region.surface.boundary.decomposition.components.flatMap (fun component => component.nodes)) =
      Lifted.integerTurns unit region.triangles.mesh.triangulation.eulerCharacteristic :=
  (region.frameFans frame positive).exteriorWinding accepted (by decide +kernel) region.surface.boundary

end Purelib.Geometry.Rational.Polygon.Vertical

end
