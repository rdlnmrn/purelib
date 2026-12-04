module

public import Purelib.Geometry.Space.Polytope.Boundary
public import Purelib.Geometry.Plane.Point.Determinant
public import Purelib.Geometry.Surfaces.Triangulation.Turning.ConvexFan
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Strict supporting rays in a common spatial facet chart -/

namespace Purelib.Geometry.Space.Polytope.Facet

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Triangles.Metric (Sector)
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Space.Face (Chart)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Polygon

/-- The signed spatial side reading in one affine chart is its planar determinant times the original oriented scale. -/
private theorem chart_signed_side
    (normal origin first second : Vector3 Rational) (base start finish : Point Rational) :
    let image := fun point => Vector3.add origin (Chart.coordinates first second point)
    Vector3.dot normal (Vector3.cross (Vector3.displacement (image base) (image start))
      (Vector3.displacement (image base) (image finish))) =
        Vector3.dot normal (Vector3.cross first second) *
          positionDeterminant (displacement base start) (displacement base finish) := by
  dsimp only
  unfold Chart.coordinates Vector3.dot Vector3.cross Vector3.displacement Vector3.add Vector3.scale
    positionDeterminant displacement
  ring0

/-- Every other displayed vertex lies strictly left of a checked original boundary edge in its common facet chart.

The supplied affine chart positions read the same original spatial vertices.
The actual facet normal fixes the chart orientation. The original strict
supporting-side proof gives the planar strict half-plane without any
triangulation, angular order, winding or flip-reachability premise.
-/
public theorem chart_edge_positive {vertexCount : Nat}
    (facet : Facet vertexCount) {positions : VectorData (Vector3 Rational) vertexCount}
    (support : ∀ edge ∈ facet.edges, ∀ vertex ∈ facet.vertices,
      vertex ≠ edge.start → vertex ≠ edge.finish → 0 < facet.edgeValue positions edge vertex)
    (origin first second : Vector3 Rational) (coordinates : Fin vertexCount → Point Rational)
    (readback : ∀ vertex ∈ facet.vertices,
      positions vertex = Vector3.add origin (Chart.coordinates first second (coordinates vertex)))
    (orient : 0 < Vector3.dot facet.normal (Vector3.cross first second))
    (edge : Stokes.OrientedEdge vertexCount) (edgeMember : edge ∈ facet.edges)
    (startMember : edge.start ∈ facet.vertices) (finishMember : edge.finish ∈ facet.vertices)
    (vertex : Fin vertexCount) (member : vertex ∈ facet.vertices)
    (notStart : vertex ≠ edge.start) (notFinish : vertex ≠ edge.finish) :
    0 < positionDeterminant
      (displacement (coordinates edge.start) (coordinates edge.finish))
      (displacement (coordinates edge.start) (coordinates vertex)) := by
  have side := support edge edgeMember vertex member notStart notFinish
  unfold Facet.edgeValue at side
  rewrite [readback edge.start startMember, readback edge.finish finishMember, readback vertex member,
    chart_signed_side] at side
  exact Arithmetic.pos_of_mul_pos_right_direct side orient.le

/-- A checked open link reads its outgoing and incoming edges from actual boundary slots. -/
private theorem link_boundary_edges {vertexCount faceCount : Nat}
    {owner : Stokes.Triangulation vertexCount faceCount} {gluing : Gluing owner} {checked : Incidence gluing}
    {vertex : Fin vertexCount} {order : LinkOrder owner}
    (link : VertexLink checked vertex order) (opened : order.closed = false) :
    link.last.edge ∈ owner.boundary ∧ link.first.previous.edge ∈ owner.boundary := by
  have fromSlot (corner : Corner owner) (index : Fin owner.boundary.length)
      (slot : checked.slot corner = .boundary index) : corner.edge ∈ owner.boundary := by
    have original := checked.slot_edge corner
    rewrite [slot] at original
    exact original ▸ List.getElem_mem index.isLt
  have absent := link.endpoints_of_path opened
  obtain ⟨outgoing, first⟩ := checked.slot_boundary_of_successor_none link.last absent.2
  obtain ⟨incoming, last⟩ := checked.slot_boundary_of_predecessor_none link.first absent.1
  exact ⟨fromSlot _ outgoing first, fromSlot _ incoming last⟩

/-- At a checked original facet vertex, two strictly supported outgoing edges have the same destination. -/
private theorem same_finish {vertexCount : Nat} (facet : Facet vertexCount)
    {positions : VectorData (Vector3 Rational) vertexCount}
    (support : ∀ edge ∈ facet.edges, ∀ vertex ∈ facet.vertices,
      vertex ≠ edge.start → vertex ≠ edge.finish → 0 < facet.edgeValue positions edge vertex)
    (first second : Stokes.OrientedEdge vertexCount)
    (firstBoundary : first ∈ facet.edges) (secondBoundary : second ∈ facet.edges)
    (firstMember : first.finish ∈ facet.vertices) (secondMember : second.finish ∈ facet.vertices)
    (firstDistinct : first.start ≠ first.finish) (secondDistinct : second.start ≠ second.finish)
    (same : first.start = second.start) : first.finish = second.finish := by
  by_cases equal : first.finish = second.finish
  · exact equal
  · have firstValue := support first firstBoundary second.finish secondMember
      (fun falseEq => secondDistinct (same.symm.trans falseEq.symm)) (fun reversed => equal reversed.symm)
    have secondValue := support second secondBoundary first.finish firstMember
      (fun falseEq => firstDistinct (same.trans falseEq.symm)) equal
    have opposite : facet.edgeValue positions first second.finish = -facet.edgeValue positions second first.finish := by
      unfold Facet.edgeValue
      rewrite [← same]
      unfold Vector3.dot Vector3.cross Vector3.displacement
      ring0
    have negative := Arithmetic.neg_lt_neg_direct secondValue
    rewrite [← opposite] at negative
    exact False.elim (negative.2 firstValue.le)

/-- At a checked original facet vertex, two strictly supported incoming edges have the same origin. -/
private theorem same_start {vertexCount : Nat} (facet : Facet vertexCount)
    {positions : VectorData (Vector3 Rational) vertexCount}
    (support : ∀ edge ∈ facet.edges, ∀ vertex ∈ facet.vertices,
      vertex ≠ edge.start → vertex ≠ edge.finish → 0 < facet.edgeValue positions edge vertex)
    (first second : Stokes.OrientedEdge vertexCount)
    (firstBoundary : first ∈ facet.edges) (secondBoundary : second ∈ facet.edges)
    (firstMember : first.start ∈ facet.vertices) (secondMember : second.start ∈ facet.vertices)
    (firstDistinct : first.start ≠ first.finish) (secondDistinct : second.start ≠ second.finish)
    (same : first.finish = second.finish) : first.start = second.start := by
  by_cases equal : first.start = second.start
  · exact equal
  · have firstValue := support first firstBoundary second.start secondMember (fun reversed => equal reversed.symm)
      (fun falseEq => secondDistinct (falseEq.trans same))
    have secondValue := support second secondBoundary first.start firstMember equal
      (fun falseEq => firstDistinct (falseEq.trans same.symm))
    have opposite : facet.edgeValue positions first second.start = -facet.edgeValue positions second first.start := by
      unfold Facet.edgeValue
      rewrite [← same]
      unfold Vector3.dot Vector3.cross Vector3.displacement
      ring0
    have negative := Arithmetic.neg_lt_neg_direct secondValue
    rewrite [← opposite] at negative
    exact False.elim (negative.2 firstValue.le)

/-- Two checked triangulations conforming to one strict facet boundary have the same actual endpoint labels.

Each original disk supplies its checked open link and a boundary
correspondence into the original facet cycle. Strict supporting sides force
the same incoming and outgoing boundary edges at that vertex. The two
native link orders and all distinct original corner occurrences are retained.
-/
public theorem link_endpoints_eq {vertexCount sourceCount targetCount : Nat} (facet : Facet vertexCount)
    {positions : VectorData (Vector3 Rational) vertexCount}
    (support : ∀ edge ∈ facet.edges, ∀ vertex ∈ facet.vertices,
      vertex ≠ edge.start → vertex ≠ edge.finish → 0 < facet.edgeValue positions edge vertex)
    {source : Stokes.Triangulation vertexCount sourceCount} {target : Stokes.Triangulation vertexCount targetCount}
    {sourceGluing : Gluing source} {targetGluing : Gluing target}
    {sourceChecked : Incidence sourceGluing} {targetChecked : Incidence targetGluing}
    {vertex : Fin vertexCount} {sourceOrder : LinkOrder source} {targetOrder : LinkOrder target}
    (left : VertexLink sourceChecked vertex sourceOrder) (right : VertexLink targetChecked vertex targetOrder)
    (leftOpen : sourceOrder.closed = false) (rightOpen : targetOrder.closed = false)
    (leftBoundary : ∀ edge ∈ source.boundary, edge ∈ facet.edges)
    (rightBoundary : ∀ edge ∈ target.boundary, edge ∈ facet.edges)
    (leftLabels : left.last.next.vertex ∈ facet.vertices ∧ left.first.previous.vertex ∈ facet.vertices)
    (rightLabels : right.last.next.vertex ∈ facet.vertices ∧ right.first.previous.vertex ∈ facet.vertices) :
    left.last.next.vertex = right.last.next.vertex ∧ left.first.previous.vertex = right.first.previous.vertex := by
  have leftEdges := link_boundary_edges left leftOpen
  have rightEdges := link_boundary_edges right rightOpen
  have outgoingStart : left.last.edge.start = right.last.edge.start :=
    left.last_vertex.trans right.last_vertex.symm
  have incomingFinish : left.first.previous.edge.finish = right.first.previous.edge.finish := by
    change left.first.previous.next.vertex = right.first.previous.next.vertex
    rewrite [Corner.next_previous, Corner.next_previous]
    exact left.first_vertex.trans right.first_vertex.symm
  exact ⟨same_finish facet support left.last.edge right.last.edge
      (leftBoundary _ leftEdges.1) (rightBoundary _ rightEdges.1) leftLabels.1 rightLabels.1
      (Corner.edge_nonloop sourceChecked.distinctFaces _) (Corner.edge_nonloop targetChecked.distinctFaces _)
      outgoingStart,
    same_start facet support left.first.previous.edge right.first.previous.edge
      (leftBoundary _ leftEdges.2) (rightBoundary _ rightEdges.2) leftLabels.2 rightLabels.2
      (Corner.edge_nonloop sourceChecked.distinctFaces _) (Corner.edge_nonloop targetChecked.distinctFaces _)
      incomingFinish⟩

/-- A checked open link of a strictly convex facet reads the opening of its two actual boundary rays.

The topology retains the original ordered corners, their actual endpoint
boundary slots, and the original adjacent rays. All these labels belong
to the same checked facet. The shared chart retains their original
spatial positions. The supporting-edge test rules out any terminal
ray on the initial boundary, since a positive corner would then
point outside the facet. Strict support belongs to the facet cycle and
requires no supporting half-space for a surrounding polyhedral surface.
-/
public theorem link_opening {vertexCount faceCount : Nat} (facet : Facet vertexCount)
    {positions : VectorData (Vector3 Rational) vertexCount}
    {owner : Stokes.Triangulation vertexCount faceCount}
    {gluing : Gluing owner} {checked : Incidence gluing}
    {vertex : Fin vertexCount} {order : LinkOrder owner}
    (support : ∀ edge ∈ facet.edges, ∀ vertex ∈ facet.vertices,
      vertex ≠ edge.start → vertex ≠ edge.finish → 0 < facet.edgeValue positions edge vertex)
    (link : VertexLink checked vertex order) (opened : order.closed = false)
    (boundary : ∀ edge ∈ owner.boundary, edge ∈ facet.edges)
    (labels : ∀ corner ∈ order.corners,
      corner.vertex ∈ facet.vertices ∧ corner.next.vertex ∈ facet.vertices ∧ corner.previous.vertex ∈ facet.vertices)
    (origin first second : Vector3 Rational) (coordinates : Fin vertexCount → Point Rational)
    (readback : ∀ vertex ∈ facet.vertices,
      positions vertex = Vector3.add origin (Chart.coordinates first second (coordinates vertex)))
    (orient : 0 < Vector3.dot facet.normal (Vector3.cross first second))
    {form : Gram Rational} (positive : form.Positive) (sectors : Corner owner → Sector form)
    (outgoing : ∀ corner ∈ order.corners,
      (sectors corner).corner.left = displacement (coordinates corner.vertex) (coordinates corner.next.vertex))
    (incoming : ∀ corner ∈ order.corners,
      (sectors corner).corner.right = displacement (coordinates corner.vertex) (coordinates corner.previous.vertex)) :
    Lifted.sum positive.2 (fun corner => (sectors corner).lifted positive) order.corners =
      Lifted.positiveTurn positive.2 (form.direction positive
        (sectors link.last).corner.left (sectors link.first).corner.right
        (sectors link.last).corner.vectors_nonzero.1 (sectors link.first).corner.vectors_nonzero.2) := by
  have lastMember : link.last ∈ order.corners := List.getElem_mem link.lastIndex.isLt
  have edgeMember := boundary link.last.edge (link_boundary_edges link opened).1
  have left_of_edge (label : Fin vertexCount) (member : label ∈ facet.vertices)
      (notStart : label ≠ link.last.vertex) (notFinish : label ≠ link.last.next.vertex) :
      0 < positionDeterminant (displacement (coordinates link.last.vertex) (coordinates link.last.next.vertex))
        (displacement (coordinates link.last.vertex) (coordinates label)) :=
    facet.chart_edge_positive support origin first second coordinates readback orient link.last.edge edgeMember
      (labels link.last lastMember).1 (labels link.last lastMember).2.1 label member notStart notFinish
  apply link.lifted_sum_of_halfPlane positive sectors coordinates outgoing incoming
  intro corner member
  have base : corner.vertex = link.last.vertex := (link.member_vertex corner member).trans link.last_vertex.symm
  have incomingDistinct := Corner.edge_nonloop checked.distinctFaces corner.previous
  rewrite [Corner.next_previous, base] at incomingDistinct
  have terminalDistinct : corner.previous.vertex ≠ link.last.next.vertex := by
    intro same
    have outgoingDistinct := (Corner.edge_nonloop checked.distinctFaces corner).symm
    rewrite [base] at outgoingDistinct
    have endpointsDistinct := Corner.edge_nonloop checked.distinctFaces corner.next
    rewrite [Corner.next_next, same] at endpointsDistinct
    have supported := left_of_edge corner.next.vertex (labels corner member).2.1 outgoingDistinct endpointsDistinct
    have actual := (sectors corner).corner.oriented
    rewrite [(sectors corner).corner.turn_eq, outgoing corner member, incoming corner member, base, same] at actual
    change 0 < positionDeterminant
      (displacement (coordinates link.last.vertex) (coordinates corner.next.vertex))
      (displacement (coordinates link.last.vertex) (coordinates link.last.next.vertex)) at actual
    have opposite :
        positionDeterminant (displacement (coordinates link.last.vertex) (coordinates corner.next.vertex))
          (displacement (coordinates link.last.vertex) (coordinates link.last.next.vertex)) =
          -positionDeterminant (displacement (coordinates link.last.vertex) (coordinates link.last.next.vertex))
            (displacement (coordinates link.last.vertex) (coordinates corner.next.vertex)) := by
      unfold positionDeterminant
      ring0
    rewrite [opposite] at actual
    have negative := Arithmetic.neg_lt_neg_direct supported
    exact negative.2 actual.le
  rewrite [outgoing link.last lastMember, incoming corner member, base]
  exact left_of_edge _ (labels corner member).2.2 incomingDistinct terminalDistinct

end Purelib.Geometry.Space.Polytope.Facet
