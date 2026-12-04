module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Lift.Bernstein.Spatial.Tangent
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Tactic.Ring

/-! # The actual quadratic side accelerations on an original contracted face -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.BernsteinFace.Subtriangle

open Purelib.Approximation.Rational.Bernstein
open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_neg_direct abs_of_nonnegative)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation (Corner)
open FaceLift (ConvexWeights)
open FaceLift.CrossingSample (coordinate_add coordinate_scale coordinate_sub reweightTangentRate)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {face : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {seed : FaceLift prepared face weights} {anchor reference : ConvexWeights} {depth clockDepth queryDepth : Nat}

/-- The original edge's start is the same retained local parameter vertex. -/
private theorem start_vertex (side : Fin 3) :
    Triangle.parameters.edge side 0 =
      ⟨parameter (subtriangleVertex side) 0, parameter (subtriangleVertex side) 1⟩ := by
  rw [Triangle.Quadratic.edge_coordinates, subtriangleVertex_parameter, subtriangleVertex_parameter]

/-- The original edge's finish is the same retained cyclic successor vertex. -/
private theorem finish_vertex (side : Fin 3) :
    Triangle.parameters.edge side 1 =
      ⟨parameter (subtriangleVertex (Corner.nextPosition side)) 0,
        parameter (subtriangleVertex (Corner.nextPosition side)) 1⟩ := by
  rw [Triangle.Quadratic.edge_coordinates, subtriangleVertex_parameter, subtriangleVertex_parameter]
  have cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
  rcases cases side with rfl | rfl | rfl <;> decide +kernel

/-- Every coordinate of each original unit edge direction has magnitude at most one. -/
private theorem direction_abs_le (side : Fin 3) :
    Fraction.abs (Triangle.parameters.edgeDirection side).x ≤ 1 ∧
      Fraction.abs (Triangle.parameters.edgeDirection side).y ≤ 1 := by
  rw [Triangle.Quadratic.direction_coordinates]
  have cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
  rcases cases side with rfl | rfl | rfl <;> decide +kernel

/-- The actual original side acceleration has the square of the parent contraction width.

The endpoint velocities are read from the same two normalized polynomial
tangents. Both of those tangents pay the retained first-order error
against the same original implicit reference frame.
-/
public theorem edgeAcceleration_abs_le (saved : Subtriangle seed anchor depth clockDepth)
    (query : (seed.withWeights (subtriangleWeights anchor depth reference)).CrossingSample queryDepth)
    (derivatives : DerivativeRanges equation (input.partition.leaves.get (divNat seed.cell)))
    (sufficient : (seed.withWeights (subtriangleWeights anchor depth reference)).interiorDepth ≤ queryDepth)
    (nodesDeep : depth + depth ≤ clockDepth) (queryDeep : depth + depth ≤ queryDepth)
    (side : Fin 3) (axis : Fin 3) :
    Fraction.abs (spatialCoordinate (saved.controls.accelerationOnEdge side) axis) ≤
      (4 * (12 * reweightTangentRate seed axis)) * ((1 / 2 : Rational) ^ depth) ^ 2 := by
  let width := (1 / 2 : Rational) ^ depth
  let rate := 12 * reweightTangentRate seed axis
  let early := Triangle.parameters.edge side 0
  let late := Triangle.parameters.edge side 1
  let heading := Triangle.parameters.edgeDirection side
  let original (direction : Fin 2) := spatialCoordinate (originalTangent query derivatives direction) axis
  let tangent (direction : Fin 2) (point : Point Rational) :=
    spatialCoordinate (saved.controls.tangent direction point) axis
  have widthPositive : 0 < width := Arithmetic.pow_pos_direct (by decide +kernel) depth
  have first (direction : Fin 2) :
      Fraction.abs (tangent direction early / width - original direction) ≤ rate * width := by
    unfold tangent early
    rw [start_vertex]
    exact saved.tangent_gap_le_halfPower query derivatives sufficient nodesDeep queryDeep
      (subtriangleVertex side) direction axis
  have last (direction : Fin 2) :
      Fraction.abs (tangent direction late / width - original direction) ≤ rate * width := by
    unfold tangent late
    rw [finish_vertex]
    exact saved.tangent_gap_le_halfPower query derivatives sufficient nodesDeep queryDeep
      (subtriangleVertex (Corner.nextPosition side)) direction axis
  have difference (direction : Fin 2) :
      Fraction.abs (tangent direction late - tangent direction early) ≤ 2 * rate * width ^ 2 := by
    let x := tangent direction late / width - original direction
    let y := tangent direction early / width - original direction
    have pay := (abs_add_le_direct x (-y)).trans (Arithmetic.add_le_add_direct (last direction)
      ((Bounds.Abs.abs_neg_direct y).trans_le (first direction)))
    have exactDifference : tangent direction late - tangent direction early = (x + -y) * width := by
      calc
        _ = (tangent direction late / width) * width - (tangent direction early / width) * width := by
          rw [Fraction.Field.div_mul_cancel_of_ne _ _ widthPositive.ne',
            Fraction.Field.div_mul_cancel_of_ne _ _ widthPositive.ne']
        _ = _ := by unfold x y; ring1
    rw [exactDifference, abs_mul_direct, abs_of_nonnegative widthPositive.le]
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct pay widthPositive.le).trans_eq (by ring1)
  have coordinate :
      spatialCoordinate (saved.controls.accelerationOnEdge side) axis =
        heading.x * (tangent 0 late - tangent 0 early) + heading.y * (tangent 1 late - tangent 1 early) := by
    rw [saved.controls.accelerationOnEdge_velocityDifference, coordinate_sub, saved.controls.velocityOnEdge_tangents,
      saved.controls.velocityOnEdge_tangents]
    dsimp only [Face.Chart.coordinates]
    rw [coordinate_add, coordinate_add, coordinate_scale, coordinate_scale, coordinate_scale, coordinate_scale]
    unfold heading tangent early late
    ring1
  rw [coordinate]
  refine (abs_add_le_direct _ _).trans ?_
  rw [abs_mul_direct, abs_mul_direct]
  have paid := direction_abs_le side
  have magnitude (scale : Rational) (direction : Fin 2) (inside : Fraction.abs scale ≤ 1) :
      Fraction.abs scale * Fraction.abs (tangent direction late - tangent direction early) ≤
        2 * rate * width ^ 2 :=
    ((Arithmetic.mul_le_mul_of_nonneg_right_direct inside (Arithmetic.abs_nonneg_direct _)).trans_eq
      (one_mul _)).trans (difference direction)
  exact (Arithmetic.add_le_add_direct (magnitude heading.x 0 paid.1)
    (magnitude heading.y 1 paid.2)).trans_eq (by ring1)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.BernsteinFace.Subtriangle
