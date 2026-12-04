module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Winding.Affine
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment.Directions
public import Purelib.Topology.Surface.Triangulation.Link.Endpoints
import Purelib.Polynomial.Dense.Gaussian.Path.Segment.Coordinate
import Purelib.Tactic.Ring

/-! # Original affine exterior scans of a checked vertex link -/

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.AffineRays

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn
open Path.Winding
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Gaussian.Path.Segment
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {checked : Incidence gluing} {parameter : Rational}
  {points : Fin vertexCount → Point Rational} {vertex : Fin vertexCount} {order : LinkOrder owner}

/-- The physical incoming velocity is the negative backwards ray of the first original incident corner. -/
@[expose] public def incomingVelocity (points : Fin vertexCount → Point Rational)
    (link : VertexLink checked vertex order) :
    Pair Rational parameter :=
  -edgeVelocity points link.first.vertex link.first.previous.vertex

/-- The physical outgoing velocity is the outgoing displacement at the last original incident corner. -/
@[expose] public def outgoingVelocity (points : Fin vertexCount → Point Rational)
    (link : VertexLink checked vertex order) :
    Pair Rational parameter :=
  edgeVelocity points link.last.vertex link.last.next.vertex

/-- Both original connector endpoints are nonzero by the actual positive sector determinants. -/
private theorem endpoints_nonzero (saved : AffineRays points parameter owner) (link : VertexLink checked vertex order) :
    incomingVelocity (parameter := parameter) points link ≠ 0 ∧
      outgoingVelocity (parameter := parameter) points link ≠ 0 := by
  have first := (affineSector_nonzero (parameter := parameter) points link.first (saved.proper link.first)).2
  refine ⟨?_, (affineSector_nonzero (parameter := parameter) points link.last (saved.proper link.last)).1⟩
  intro zero
  apply first
  have negZero : -(0 : Rational) = 0 := by decide +kernel
  apply Pair.ext
  · have value := congrArg Pair.re zero
    change -(edgeVelocity (parameter := parameter) points link.first.vertex link.first.previous.vertex).re = 0 at value
    exact (neg_neg _).symm.trans ((congrArg (fun value : Rational => -value) value).trans negZero)
  · have value := congrArg Pair.im zero
    change -(edgeVelocity (parameter := parameter) points link.first.vertex link.first.previous.vertex).im = 0 at value
    exact (neg_neg _).symm.trans ((congrArg (fun value : Rational => -value) value).trans negZero)

/-- The computed connector retains the original two full affine velocities. -/
@[expose] public def cornerEdge (points : Fin vertexCount → Point Rational) (link : VertexLink checked vertex order) :
    PolynomialEdge :=
  Comparison.raySegment (incomingVelocity (parameter := (1 : Rational)) points link)
    (outgoingVelocity (parameter := (1 : Rational)) points link)

/-- The connector's two original endpoint ray readbacks include the backwards orientation of the incoming ray. -/
private theorem endpoint_directions (saved : AffineRays points parameter owner)
    (link : VertexLink checked vertex order) :
    (Direction.ofPair (incomingVelocity points link) (endpoints_nonzero saved link).1).opposite =
        saved.backwards link.first ∧
      Direction.ofPair (outgoingVelocity points link) (endpoints_nonzero saved link).2 = saved.outgoing link.last := by
  let before := edgeVelocity (parameter := parameter) points link.first.vertex link.first.previous.vertex
  have beforeNonzero := (affineSector_nonzero (parameter := parameter) points link.first (saved.proper link.first)).2
  refine ⟨?_, ?_⟩
  · exact (congrArg Direction.opposite (Direction.ofPair_neg before beforeNonzero)).trans
      ((Direction.opposite_opposite _).trans (Direction.ext (saved.backwards_value link.first).symm))
  · exact Direction.ext (saved.outgoing_value link.last).symm

/-- A checked nonreversal exterior corner has an original finite affine turning scan. -/
public def cornerScan (saved : AffineRays points parameter owner) (positive : 0 < parameter)
    (link : VertexLink checked vertex order)
    (noReversal : saved.backwards link.first ≠ saved.outgoing link.last) :
    Comparison (cornerEdge points link) parameter :=
  let nonzero := endpoints_nonzero saved link
  let endpoints := endpoint_directions saved link
  Comparison.ofNonoppositeRays positive (incomingVelocity points link) (outgoingVelocity points link)
    nonzero.1 nonzero.2 (fun reverse => noReversal (endpoints.1.symm.trans (reverse.trans endpoints.2)))

/-- The actual affine exterior corner scan is the signed complement of its same original vertex fan. -/
public theorem cornerScan_turn (saved : AffineRays points parameter owner) (positive : 0 < parameter)
    (link : VertexLink checked vertex order) (opened : order.closed = false)
    (noReversal : saved.backwards link.first ≠ saved.outgoing link.last)
    (selected : Fin order.corners.length)
    (only : ∀ other, cutContains saved.outgoing saved.backwards order (saved.outgoing link.last) other →
      other = selected) :
    (saved.cornerScan positive link noReversal).traversal.turn =
      Lifted.compose (Lifted.halfTurn positive)
        (Lifted.sum positive (sectorTurn positive saved.outgoing saved.backwards) order.corners).inverse := by
  let start := incomingVelocity (parameter := parameter) points link
  let finish := outgoingVelocity (parameter := parameter) points link
  let before : Canonical := ⟨start.re, start.im⟩
  let after : Canonical := ⟨finish.re, finish.im⟩
  let comparison := saved.cornerScan positive link noReversal
  let given := endpoint_directions saved link
  have original := Comparison.raySegment_directions start finish (endpoints_nonzero saved link).1
    (endpoints_nonzero saved link).2 comparison
  have outward := (original.2.trans given.2).symm
  have returning := ((congrArg Direction.opposite original.1).trans given.1).symm
  exact open_link_affine_turn_of_cut link opened before after
    (coordinate_real before after) (coordinate_imaginary before after) (coordinate_parameters before after).1
    (coordinate_parameters before after).2 comparison saved.seam
    (fun index => saved.sector_positive (order.corners[index.val]'index.isLt)) outward returning
    (fun reverse => noReversal (returning.trans (reverse.trans outward.symm))) selected only

end Purelib.Geometry.Surfaces.Triangulation.Turning.AffineRays
