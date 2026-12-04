module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Winding.Affine
import Purelib.Geometry.Triangles.Metric.Lifted
import Purelib.Geometry.Plane.Metric.Euclidean
import Purelib.Tactic.Ring

/-! # The original affine face's sector sum -/

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.AffineRays

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Triangles
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {points : Fin vertexCount → Point Rational}

/-- The original horizontal unit axis reads the two actual Euclidean coordinates of a ray. -/
private theorem euclidean_axis_turn (ray : Point Rational) :
    Gram.euclidean.turn ⟨1, 0⟩ ray = ⟨ray.x, ray.y⟩ := by
  apply Pair.ext <;>
    dsimp only [Gram.euclidean, Gram.turn, Gram.pairing, Gram.ofCoefficients, Gram.ofMatrix,
      positionDeterminant] <;> ring1

/-- The retained affine sector is the original Euclidean metric corner on those same two physical rays. -/
private theorem sector_eq_metric (saved : AffineRays points 1 owner) (positive : 0 < (1 : Rational))
    (corner : Corner owner) {a b c : Point Rational} (metric : Metric.Corner Gram.euclidean a b c)
    (left_eq : metric.left = displacement (points corner.vertex) (points corner.next.vertex))
    (right_eq : metric.right = displacement (points corner.vertex) (points corner.previous.vertex)) :
    sectorTurn positive saved.outgoing saved.backwards corner = metric.lifted Gram.euclidean_positive := by
  let axis : Point Rational := ⟨1, 0⟩
  have axisNonzero : axis ≠ ⟨0, 0⟩ := by decide +kernel
  have first : saved.outgoing corner =
      Gram.euclidean.direction Gram.euclidean_positive axis metric.left axisNonzero metric.vectors_nonzero.1 := by
    apply Direction.ext
    rw [saved.outgoing_value]
    change Direction.normalizedPair (edgeVelocity points corner.vertex corner.next.vertex) =
      Direction.normalizedPair (Gram.euclidean.turn axis metric.left)
    rw [euclidean_axis_turn, left_eq]
    rfl
  have last : saved.backwards corner =
      Gram.euclidean.direction Gram.euclidean_positive axis metric.right axisNonzero metric.vectors_nonzero.2 := by
    apply Direction.ext
    rw [saved.backwards_value]
    change Direction.normalizedPair (edgeVelocity points corner.vertex corner.previous.vertex) =
      Direction.normalizedPair (Gram.euclidean.turn axis metric.right)
    rw [euclidean_axis_turn, right_eq]
    rfl
  have relative : Direction.multiply positive (saved.outgoing corner).conjugate (saved.backwards corner) =
      metric.direction := by
    apply Direction.multiply_left_cancel positive (saved.outgoing corner)
    rw [← Direction.multiply_assoc, Direction.multiply_conjugate, Direction.one_multiply]
    rw [first, last, metric.direction_eq Gram.euclidean_positive]
    exact (Gram.euclidean.direction_compose Gram.euclidean_positive axis metric.left metric.right axisNonzero
      metric.vectors_nonzero.1 metric.vectors_nonzero.2).symm
  exact congrArg (Lifted.positiveTurn positive) relative

/-- The actual three sectors of an original positively oriented affine face sum to one half turn.

This uses the original face labels and their cached rays. The rational
Euclidean triangle dissection supplies the half turn, and the original
cyclic occurrence permutation preserves that complete lifted value.
-/
public theorem face_turns (saved : AffineRays points 1 owner) (positive : 0 < (1 : Rational))
    (face : Fin faceCount) :
    Lifted.sum positive (sectorTurn positive saved.outgoing saved.backwards) (Corner.faceEnumeration owner face) =
      Lifted.halfTurn positive := by
  let first : Corner owner := ⟨face, 0⟩
  let a := points first.vertex
  let b := points first.next.vertex
  let c := points first.previous.vertex
  have oriented : 0 < positionDeterminant (displacement a b) (displacement a c) := saved.proper first
  let triangle := Metric.Dissection.ofVertices Gram.euclidean Gram.euclidean_positive a b c oriented
  let value := sectorTurn positive saved.outgoing saved.backwards
  have firstTurn := sector_eq_metric saved positive first triangle.first triangle.first.left_eq triangle.first.right_eq
  have secondTurn := sector_eq_metric saved positive first.next triangle.second
    (triangle.second.left_eq.trans (by rw [Corner.next_next]))
    (triangle.second.right_eq.trans (by rw [Corner.previous_next]))
  have thirdTurn := sector_eq_metric saved positive first.previous triangle.third
    (triangle.third.left_eq.trans (by rw [Corner.next_previous]))
    (triangle.third.right_eq.trans (by rw [Corner.previous_previous]))
  have cycle : Lifted.sum positive value (Corner.faceEnumeration owner face) =
      Lifted.sum positive value [first, first.next, first.previous] :=
    Lifted.sum_permutation positive value (Corner.faceEnumeration_cycle first)
  apply cycle.trans
  change Lifted.compose (value first)
    (Lifted.compose (value first.next) (Lifted.compose (value first.previous) (Lifted.zero positive))) = _
  rw [Lifted.compose_zero, show value first = _ from firstTurn, show value first.next = _ from secondTurn,
    show value first.previous = _ from thirdTurn]
  exact (Lifted.compose_assoc (triangle.first.lifted Gram.euclidean_positive)
    (triangle.second.lifted Gram.euclidean_positive) (triangle.third.lifted Gram.euclidean_positive)).symm.trans
    (triangle.liftedSum_eq_halfTurn Gram.euclidean_positive)

end Purelib.Geometry.Surfaces.Triangulation.Turning.AffineRays
