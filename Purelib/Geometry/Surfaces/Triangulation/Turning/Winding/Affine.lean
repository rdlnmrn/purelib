module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Winding.Cut
public import Purelib.Geometry.Plane.Point.Vector
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Plane.Turn.Direction.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Topology.Surface.Triangulation.Link
import Purelib.Tactic.Ring

/-! # Exact vertex-link directions for original affine faces -/

namespace Purelib.Geometry.Surfaces.Triangulation.Turning

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {checked : Incidence gluing} {parameter : Rational}

/-- The actual affine tangent from one original physical vertex to another, in coordinate pair form. -/
@[expose] public def edgeVelocity (points : Fin vertexCount → Point Rational) (first last : Fin vertexCount) :
    Pair Rational parameter :=
  let value := Point.Vector.displacement (points first) (points last)
  ⟨value.x, value.y⟩

/-- The oriented determinant of the two actual affine edge rays from an original corner. -/
@[expose] public def affineSectorDet (points : Fin vertexCount → Point Rational) (corner : Corner owner) : Rational :=
  let first := edgeVelocity (parameter := 1) points corner.vertex corner.next.vertex
  let last := edgeVelocity (parameter := 1) points corner.vertex corner.previous.vertex
  first.re * last.im - last.re * first.im

/-- Cyclic rotation of one original affine face preserves its signed determinant. -/
public theorem affineSectorDet_next (points : Fin vertexCount → Point Rational) (corner : Corner owner) :
    affineSectorDet points corner.next = affineSectorDet points corner := by
  unfold affineSectorDet
  rw [Corner.next_next, Corner.previous_next]
  dsimp only [edgeVelocity, Point.Vector.displacement]
  ring1

/-- Positive original sector area proves the two original physical tangent rays nonzero. -/
public theorem affineSector_nonzero (points : Fin vertexCount → Point Rational) (corner : Corner owner)
    (proper : 0 < affineSectorDet points corner) :
    edgeVelocity (parameter := parameter) points corner.vertex corner.next.vertex ≠ 0 ∧
      edgeVelocity (parameter := parameter) points corner.vertex corner.previous.vertex ≠ 0 := by
  let first := edgeVelocity (parameter := parameter) points corner.vertex corner.next.vertex
  let last := edgeVelocity (parameter := parameter) points corner.vertex corner.previous.vertex
  change 0 < first.re * last.im - last.re * first.im at proper
  constructor
  · intro zero
    rw [show first = 0 from zero] at proper
    change 0 < 0 * last.im - last.re * 0 at proper
    rw [zero_mul, mul_zero, sub_self] at proper
    exact (lt_irrefl 0) proper
  · intro zero
    rw [show last = 0 from zero] at proper
    change 0 < first.re * 0 - 0 * first.im at proper
    rw [mul_zero, zero_mul, sub_self] at proper
    exact (lt_irrefl 0) proper

/-- Normalize exactly the actual two affine rays at one original positive corner. -/
@[expose] public def affineDirections (points : Fin vertexCount → Point Rational) (corner : Corner owner)
    (proper : 0 < affineSectorDet points corner) : Direction parameter × Direction parameter :=
  let nonzero := affineSector_nonzero (parameter := parameter) points corner proper
  (Direction.ofPair (edgeVelocity points corner.vertex corner.next.vertex) nonzero.1,
    Direction.ofPair (edgeVelocity points corner.vertex corner.previous.vertex) nonzero.2)

set_option genInjectivity false in
/-- Cached physical directions on the original affine triangle occurrences.

The same retained directions are used by the seam and cut checks. The
orientation field refers to the raw physical determinant of every original
corner. The table readback relates each retained direction to those same
original coordinates.
-/
public structure AffineRays (points : Fin vertexCount → Point Rational) (parameter : Rational)
    (owner : Stokes.Triangulation vertexCount faceCount) where
  /-- Positive area at every original bounded face corner. -/
  proper : ∀ corner : Corner owner, 0 < affineSectorDet points corner
  /-- The original outgoing and backwards incoming directions in original corner-code order. -/
  rays : VectorData (Direction parameter × Direction parameter) (faceCount * 3)
  /-- Every retained direction reads its actual original normalized physical edge tangent. -/
  original : ∀ corner : Corner owner,
    (rays corner.code).1.value = Direction.normalizedPair
      (edgeVelocity points corner.vertex corner.next.vertex) ∧
    (rays corner.code).2.value = Direction.normalizedPair
      (edgeVelocity points corner.vertex corner.previous.vertex)

namespace AffineRays

variable {points : Fin vertexCount → Point Rational}

set_option genInjectivity false in
/-- Preparation returns the original affine rays or the actual first nonpositive corner determinant. -/
public inductive Preparation (points : Fin vertexCount → Point Rational) (parameter : Rational)
    (owner : Stokes.Triangulation vertexCount faceCount) where
  /-- All actual affine corners are positively oriented. -/
  | prepared (rays : AffineRays points parameter owner)
  /-- The named original corner lacks positive orientation. -/
  | nonpositive (corner : Corner owner) (failure : ¬ 0 < affineSectorDet points corner)

/-- Cache the original affine rays using the supplied strict orientation of those same original corners. -/
@[expose] public def ofOrientation (points : Fin vertexCount → Point Rational) (parameter : Rational)
    (owner : Stokes.Triangulation vertexCount faceCount)
    (proper : ∀ corner : Corner owner, 0 < affineSectorDet points corner) : AffineRays points parameter owner :=
  let directions (index : Fin (faceCount * 3)) : Direction parameter × Direction parameter :=
    let corner := Corner.ofCode owner index
    affineDirections points corner (proper corner)
  { proper := proper
    rays := vectorOfFn directions
    original := fun corner =>
      let read := (vectorOfFn_apply directions corner.code).trans
        (congrArg (fun actual => affineDirections points actual (proper actual)) corner.ofCode_code)
      ⟨congrArg (fun pair : Direction parameter × Direction parameter => pair.1.value) read,
        congrArg (fun pair : Direction parameter × Direction parameter => pair.2.value) read⟩ }

/-- Observe the original affine face-corner determinants, then cache their genuine normalized rays. -/
@[expose] public def prepare (points : Fin vertexCount → Point Rational) (parameter : Rational)
    (owner : Stokes.Triangulation vertexCount faceCount) : Preparation points parameter owner :=
  match Data.Fin.Check.check (fun index => 0 < affineSectorDet points (Corner.ofCode owner index)) with
  | .invalid index failure => .nonpositive (Corner.ofCode owner index) failure
  | .valid proved =>
      .prepared (ofOrientation points parameter owner (fun corner => corner.ofCode_code ▸ proved corner.code))

/-- The first retained ray is the direction of the outgoing original edge at this corner. -/
@[expose] public def outgoing (saved : AffineRays points parameter owner) (corner : Corner owner) :
    Direction parameter := (saved.rays corner.code).1

/-- The second retained ray is the direction back along the incoming original edge at this corner. -/
@[expose] public def backwards (saved : AffineRays points parameter owner) (corner : Corner owner) :
    Direction parameter := (saved.rays corner.code).2

/-- The retained outgoing direction normalizes its actual original physical displacement. -/
public theorem outgoing_value (saved : AffineRays points parameter owner) (corner : Corner owner) :
    (saved.outgoing corner).value = Direction.normalizedPair
      (edgeVelocity points corner.vertex corner.next.vertex) :=
  (saved.original corner).1

/-- The retained backwards direction normalizes its actual original physical displacement. -/
public theorem backwards_value (saved : AffineRays points parameter owner) (corner : Corner owner) :
    (saved.backwards corner).value = Direction.normalizedPair
      (edgeVelocity points corner.vertex corner.previous.vertex) :=
  (saved.original corner).2

/-- Positive area preserves orientation in the exact normalized original rays. -/
public theorem sector_positive (saved : AffineRays points parameter owner) (corner : Corner owner) :
    0 < Direction.cross (saved.outgoing corner) (saved.backwards corner) := by
  let nonzero := affineSector_nonzero (parameter := parameter) points corner (saved.proper corner)
  have first : saved.outgoing corner = Direction.ofPair _ nonzero.1 :=
    Direction.ext (saved.outgoing_value corner)
  have last : saved.backwards corner = Direction.ofPair _ nonzero.2 :=
    Direction.ext (saved.backwards_value corner)
  rw [first, last, Direction.cross_ofPair]
  exact Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct
      (Field.inv_pos_direct (Pair.l1Norm_pos _ nonzero.1))
      (Field.inv_pos_direct (Pair.l1Norm_pos _ nonzero.2))) (saved.proper corner)

/-- An original glued affine edge joins the outgoing ray to its matching backwards incoming ray. -/
public theorem seam (saved : AffineRays points parameter owner)
    (first last : Corner owner) (successor : checked.successor first = some last) :
    saved.outgoing first = saved.backwards last := by
  have paired : checked.mate last.previous = some first := checked.predecessor_successor first last successor
  have edge := checked.mate_edge last.previous first paired
  have start : first.vertex = last.previous.next.vertex :=
    congrArg (fun edge : Stokes.OrientedEdge vertexCount => edge.start) edge
  have finish : first.next.vertex = last.previous.vertex :=
    congrArg (fun edge : Stokes.OrientedEdge vertexCount => edge.finish) edge
  rw [Corner.next_previous] at start
  apply Direction.ext
  rw [saved.outgoing_value, saved.backwards_value, start, finish]

/-- Read the exact native cut on the unmodified original affine vertex link. -/
@[expose] public def cut (saved : AffineRays points parameter owner) (order : LinkOrder owner)
    (ray : Direction parameter) : CutCheck (cutContains saved.outgoing saved.backwards order ray) :=
  CutCheck.ofLink saved.outgoing saved.backwards order ray

/-- The unique positive-axis cut reads one full turn on the actual original closed affine link. -/
public theorem closed_turns (saved : AffineRays points parameter owner) (positive : 0 < parameter)
    {vertex : Fin vertexCount} {order : LinkOrder owner} (link : VertexLink checked vertex order)
    (closed : order.closed = true) (index : Fin order.corners.length)
    (inside : cutContains saved.outgoing saved.backwards order Direction.one index)
    (only : ∀ other, cutContains saved.outgoing saved.backwards order Direction.one other → other = index) :
    Lifted.sum positive (sectorTurn positive saved.outgoing saved.backwards) order.corners =
      Lifted.fullTurn positive :=
  closed_link_turns_of_cut positive link closed saved.seam
    (fun position => saved.sector_positive (order.corners[position.val]'position.isLt)) index inside only

end AffineRays

end Purelib.Geometry.Surfaces.Triangulation.Turning
