module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Winding.Interior.Cut
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.SourceTriangle
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Edge.Tangent
import Purelib.Geometry.Rational.Plane.Turn.Direction.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Original open and closed vertex fan turns from strict chart separation -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Point.Vector (displacement transform)
open Point.Determinant (positionDeterminant)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Path.Winding (Comparison)
open Purelib.Topology.Surface.Triangulation

variable {bankCount vertexCount : Nat} {strips : Fin bankCount → GraphStrip}
  {cuts : Fin bankCount → List Rational} {points : Fin vertexCount → Point Rational}
  {layout : Sewing strips cuts points} {identifications : layout.Identifications}
  {vertex : Fin vertexCount} {order : LinkOrder layout.triangulation}
  (jets : EdgeJetBank layout)
  (outNonzero : ∀ corner, jets.outgoingVelocity (parameter := (1 : Rational)) corner ≠ 0)
  (backNonzero : ∀ corner, jets.backwardsVelocity (parameter := (1 : Rational)) corner ≠ 0)

/-- Adopt the original retained outgoing velocity as its checked physical ray. -/
@[expose] public def EdgeJetBank.outgoingDirection (corner : Corner layout.triangulation) : Direction 1 :=
  Direction.ofPair (jets.outgoingVelocity corner) (outNonzero corner)

/-- Adopt the original retained backwards velocity as its checked physical ray. -/
@[expose] public def EdgeJetBank.backwardsDirection (corner : Corner layout.triangulation) : Direction 1 :=
  Direction.ofPair (jets.backwardsVelocity corner) (backNonzero corner)

/-- The same original strip Jacobian preserves the strictly oriented original triangle sector. -/
public theorem EdgeJetBank.physical_orientation (corner : Corner layout.triangulation) :
    0 < positionDeterminant (jets.outgoingVector corner) (jets.backwardsVector corner) := by
  let bank := (layout.source corner.face).1
  let strip := strips bank
  let source := layout.sourcePoint corner
  let forward := RationalMap.Expressions.ofMap strip.forward
  let J := Matrix2.RationalFunctions.eval (Point.environment source) forward.jacobian
  have inside := layout.sourcePoint_inside corner
  have forwardDefined := strip.forward_defined (layout.regular bank) source inside
  have chartPositive : 0 < J.determinant := by
    have read := (forward.determinant_eval source forwardDefined).symm.trans
      (strip.determinant_eval (layout.regular bank) forward source inside)
    exact (Arithmetic.sub_pos_direct ((layout.regular bank).ordered source.x inside)).trans_eq read.symm
  have outward : jets.outgoingVector corner =
      transform J (displacement source (layout.sourcePoint corner.next)) :=
    (jets.atCorner corner).tangent_start forward
  have backwards : jets.backwardsVector corner =
      transform J (displacement source (layout.sourcePoint corner.previous)) := by
    have original := (jets.atCorner corner.previous).tangent_finish_reverse forward
    rw [Corner.next_previous] at original
    exact original
  rw [outward, backwards, Point.Vector.transform_determinant]
  exact Arithmetic.mul_pos_direct chartPositive (layout.sourceCorner_orientation corner)

/-- The actual outgoing source tangent is nonzero at the original corner. -/
public theorem EdgeJetBank.outgoingVelocity_ne (corner : Corner layout.triangulation) :
    jets.outgoingVelocity (parameter := (1 : Rational)) corner ≠ 0 := by
  intro zero
  have orientation := jets.physical_orientation corner
  dsimp only [outgoingVector, backwardsVector] at orientation
  rw [zero] at orientation
  have impossible : positionDeterminant (⟨0, 0⟩ : Point Rational) (jets.backwardsVector corner) = 0 := by
    dsimp only [positionDeterminant]
    ring1
  exact lt_irrefl 0 (orientation.trans_eq impossible)

/-- The actual backwards incoming source tangent is nonzero at the original corner. -/
public theorem EdgeJetBank.backwardsVelocity_ne (corner : Corner layout.triangulation) :
    jets.backwardsVelocity (parameter := (1 : Rational)) corner ≠ 0 := by
  intro zero
  have orientation := jets.physical_orientation corner
  dsimp only [outgoingVector, backwardsVector] at orientation
  rw [zero] at orientation
  have impossible : positionDeterminant (jets.outgoingVector corner) (⟨0, 0⟩ : Point Rational) = 0 := by
    dsimp only [positionDeterminant]
    ring1
  exact lt_irrefl 0 (orientation.trans_eq impossible)

/-- The checked normalized original tangent sector is strictly positive on every original corner. -/
public theorem EdgeJetBank.directions_proper (corner : Corner layout.triangulation) :
    0 < Direction.cross (jets.outgoingDirection jets.outgoingVelocity_ne corner)
      (jets.backwardsDirection jets.backwardsVelocity_ne corner) := by
  let first := jets.outgoingVelocity (parameter := (1 : Rational)) corner
  let last := jets.backwardsVelocity (parameter := (1 : Rational)) corner
  change 0 < Direction.cross (Direction.ofPair first (jets.outgoingVelocity_ne corner))
    (Direction.ofPair last (jets.backwardsVelocity_ne corner))
  rw [Direction.cross_ofPair]
  exact Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct (Field.inv_pos_direct (Pair.l1Norm_pos _ (jets.outgoingVelocity_ne corner)))
      (Field.inv_pos_direct (Pair.l1Norm_pos _ (jets.backwardsVelocity_ne corner))))
    (jets.physical_orientation corner)

/-- The retained positive physical sector at each original triangle corner. -/
@[expose] public def EdgeJetBank.nativeSector (corner : Corner layout.triangulation) : Lifted 1 :=
  sectorTurn (by decide +kernel) (jets.outgoingDirection jets.outgoingVelocity_ne)
    (jets.backwardsDirection jets.backwardsVelocity_ne) corner

/-- The last original outgoing ray is strictly covered by exactly its original last sector. -/
public theorem cut_only_last (disjoint : StrictImagesDisjoint layout)
    (link : VertexLink layout.incidence.property vertex order)
    (proper : ∀ corner, 0 < Direction.cross (jets.outgoingDirection outNonzero corner)
      (jets.backwardsDirection backNonzero corner))
    (other : Fin order.corners.length)
    (inside : cutContains (jets.outgoingDirection outNonzero) (jets.backwardsDirection backNonzero) order
      (jets.outgoingDirection outNonzero link.last) other) : other = link.lastIndex := by
  let first := order.corners[other.val]'other.isLt
  have same : first.vertex = link.last.vertex := (link.atVertex other).trans link.last_vertex.symm
  have final := open_link_has_cut link (proper link.last)
  have recognized := unique_cut_of_disjoint jets disjoint first link.last same outNonzero backNonzero
    (jets.outgoingDirection outNonzero link.last) (proper first) (proper link.last) inside final
  apply Fin.ext
  exact Purelib.Data.List.Nodup.getElem_index_injective link.unique other.isLt link.lastIndex.isLt recognized

namespace Preparation

variable (prepared : layout.Preparation identifications) (accepted : prepared.Accepted)
include prepared accepted

/-- The original proper tangent sectors of every closed link cover the full turn.

The geometric argument uses a cut on the last original outgoing ray.
That ray supplies a covering occurrence, and the actual disjoint chart
interiors prove its uniqueness. Original jet reversals give the adjacent
ray coincidences.
-/
public theorem closedFan_turn (disjoint : StrictImagesDisjoint layout)
    (link : VertexLink layout.incidence.property vertex order) (closed : order.closed = true)
    (proper : ∀ corner, 0 < Direction.cross (jets.outgoingDirection outNonzero corner)
      (jets.backwardsDirection backNonzero corner)) :
    Lifted.sum (by decide +kernel : (0 : Rational) < 1)
      (sectorTurn (by decide +kernel) (jets.outgoingDirection outNonzero) (jets.backwardsDirection backNonzero))
      order.corners = Lifted.fullTurn (by decide +kernel) :=
  closed_link_turns_at_cut (by decide +kernel) link closed (jets.outgoingDirection outNonzero link.last)
    (fun first last step => prepared.endpoint_directions_join accepted jets first last step
      (outNonzero first) (backNonzero last))
    (fun source => proper (order.corners[source.val]'source.isLt)) link.lastIndex
    (open_link_has_cut link (proper link.last)) (cut_only_last jets outNonzero backNonzero disjoint link proper)

/-- The actual open boundary affine scan is the signed complement of its original checked physical fan.

Every original adjacent ray pair is joined by its genuine sewn jets.
Strict separation gives exactly one original included-cut sector. The
actual endpoint readback and nonreversal of the affine connector include
strictly reflex angles and the exact zero angle on a smooth subdivision.
-/
public theorem openFan_turn {edge : PolynomialEdge} (disjoint : StrictImagesDisjoint layout)
    (link : VertexLink layout.incidence.property vertex order) (opened : order.closed = false)
    (proper : ∀ corner, 0 < Direction.cross (jets.outgoingDirection outNonzero corner)
      (jets.backwardsDirection backNonzero corner))
    (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (startTime : edge.start = 0) (stopTime : edge.stop = 1) (comparison : Comparison edge 1)
    (outward : jets.outgoingDirection outNonzero link.last = comparison.traversal.terminal.direction)
    (returning : jets.backwardsDirection backNonzero link.first = comparison.traversal.initial.direction.opposite)
    (noReversal : comparison.traversal.initial.direction.opposite ≠ comparison.traversal.terminal.direction) :
    comparison.traversal.turn = Lifted.compose (Lifted.halfTurn comparison.traversal.positive)
      (Lifted.sum comparison.traversal.positive
        (sectorTurn comparison.traversal.positive (jets.outgoingDirection outNonzero)
          (jets.backwardsDirection backNonzero)) order.corners).inverse :=
  open_link_affine_turn_of_cut link opened start finish real imaginary startTime stopTime comparison
    (fun first last step => prepared.endpoint_directions_join accepted jets first last step
      (outNonzero first) (backNonzero last))
    (fun source => proper (order.corners[source.val]'source.isLt)) outward returning noReversal
    link.lastIndex (cut_only_last jets outNonzero backNonzero disjoint link proper)

end Preparation

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
