module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar
public import Purelib.Geometry.Plane.Point.RationalMap.Affine.Ray
import Purelib.Geometry.Plane.Metric.Euclidean
import Purelib.Geometry.Plane.Metric.Positive
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Data.Fin.Cases
import Purelib.Tactic.Ring

/-! # Rational recovery of the original directed edge clock -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Topology.Surface.Triangulation (Corner)

/-- The two consecutive full edge displacements have the triangle's original positive determinant. -/
public theorem vertexMotion_positive (triangle : Triangle) (vertex : Fin 3) :
    0 < positionDeterminant
      (displacement (triangle.vertex (Corner.previousPosition vertex)) (triangle.vertex vertex))
      (displacement (triangle.vertex vertex) (triangle.vertex (Corner.nextPosition vertex))) := by
  rcases Purelib.Data.Fin.Cases.three vertex with rfl | rfl | rfl
  · exact triangle.positive.trans_eq (by
      change _ = positionDeterminant (displacement triangle.third triangle.first)
        (displacement triangle.first triangle.second)
      dsimp only [positionDeterminant, displacement]
      ring1)
  · exact triangle.positive.trans_eq (by
      change _ = positionDeterminant (displacement triangle.first triangle.second)
        (displacement triangle.second triangle.third)
      dsimp only [positionDeterminant, displacement]
      ring1)
  · exact triangle.positive.trans_eq (by
      change _ = positionDeterminant (displacement triangle.second triangle.third)
        (displacement triangle.third triangle.first)
      dsimp only [positionDeterminant, displacement]
      ring1)

/-- The directed displacement of the original outgoing edge at the selected vertex. -/
@[expose] public def edgeDirection (triangle : Triangle) (position : Fin 3) : Point Rational :=
  displacement (triangle.vertex position) (triangle.vertex (Corner.nextPosition position))

/-- The original positive triangle determinant excludes a degenerate directed edge. -/
public theorem edgeDirection_ne_zero (triangle : Triangle) (position : Fin 3) :
    triangle.edgeDirection position ≠ ⟨0, 0⟩ := by
  intro zero
  have positive := triangle.vertexMotion_positive position
  change 0 < positionDeterminant
    (displacement (triangle.vertex (Corner.previousPosition position)) (triangle.vertex position))
    (triangle.edgeDirection position) at positive
  rw [zero] at positive
  have absent : positionDeterminant
      (displacement (triangle.vertex (Corner.previousPosition position)) (triangle.vertex position))
      (⟨0, 0⟩ : Point Rational) = 0 := by
    unfold positionDeterminant
    dsimp only
    ring1
  rw [absent] at positive
  exact (by decide +kernel : ¬ (0 : Rational) < 0) positive

/-- The original edge expression is the affine ray from its actual vertex. -/
public theorem edge_ray (triangle : Triangle) (position : Fin 3) (time : Rational) :
    triangle.edge position time =
      RationalMap.Affine.rayPoint (triangle.vertex position) (triangle.edgeDirection position) time := by
  apply Point.ext <;>
    dsimp only [Triangle.edge, edgeDirection, displacement, Point.Affine.affineCombination,
      RationalMap.Affine.rayPoint] <;> ring1

/-- Recover the original scalar clock of the selected directed edge as a rational affine coordinate.

The first row projects onto the edge displacement and divides by its
positive squared Euclidean length. The second coordinate is zero.
-/
public def edgeClockMap (triangle : Triangle) (position : Fin 3) : RationalMap :=
  let start := triangle.vertex position
  let direction := triangle.edgeDirection position
  let inverse := (Gram.euclidean.quadrance direction)⁻¹
  RationalMap.Affine.ofMatrix ⟨direction.x * inverse, direction.y * inverse, 0, 0⟩
    ⟨-(direction.x * inverse * start.x + direction.y * inverse * start.y), 0⟩

/-- The directed affine projection is defined at every rational parameter point. -/
public theorem edgeClockMap_defined (triangle : Triangle) (position : Fin 3) (point : Point Rational) :
    (triangle.edgeClockMap position).Defined point :=
  RationalMap.Affine.defined _ _ point

/-- Evaluation at any point on the actual original directed edge recovers exactly its supplied scalar clock. -/
public theorem edgeClockMap_edge (triangle : Triangle) (position : Fin 3) (time : Rational) :
    ((triangle.edgeClockMap position).eval (triangle.edge position time)).x = time := by
  let direction := triangle.edgeDirection position
  let square := Gram.euclidean.quadrance direction
  have positive : 0 < square := Gram.euclidean.quadrance_pos Gram.euclidean_positive direction
    (triangle.edgeDirection_ne_zero position)
  have sum : square = direction.x * direction.x + direction.y * direction.y := by
    dsimp only [square, Gram.euclidean, Gram.quadrance, Gram.pairing, Gram.ofCoefficients, Gram.ofMatrix]
    ring1
  rw [edgeClockMap, RationalMap.Affine.eval, edge_ray]
  dsimp only [RationalMap.Affine.rayPoint, Point.Affine.translationPoint, Point.Vector.transform]
  calc
    _ = time * ((direction.x * direction.x + direction.y * direction.y) * square⁻¹) := by ring1
    _ = time := by
      rw [← sum, Purelib.Data.Rat.Fraction.Field.mul_inv_cancel _ positive.ne',
        Purelib.Data.Rat.Fraction.Field.mul_one_direct]

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle
