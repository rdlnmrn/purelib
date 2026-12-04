module

public import Purelib.Geometry.Triangles.Metric.Sector.Fan
public import Purelib.Topology.Surface.Triangulation.Link.Endpoints
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Reverse
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Openings of actual checked convex vertex links -/

public section

namespace Purelib.Topology.Surface.Triangulation.VertexLink

open Purelib.Data.List
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Point.Vector (displacement scale)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Triangles.Metric (Sector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Topology.Polygon

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {checked : Incidence gluing} {vertex : Fin vertexCount} {order : LinkOrder owner}

/-- The checked link step's incoming ray ends at the same original endpoint as its predecessor's outgoing ray. -/
private theorem successor_previous_vertex (source target : Corner owner)
    (stepped : checked.successor source = some target) : target.previous.vertex = source.next.vertex := by
  change (checked.mate source).map Corner.next = some target at stepped
  cases matched : checked.mate source with
  | none =>
    rewrite [matched] at stepped
    cases stepped
  | some paired =>
    rewrite [matched] at stepped
    have next := Option.some.inj stepped
    have endpoints := congrArg Stokes.OrientedEdge.start (checked.mate_edge source paired matched)
    have read : paired.vertex = source.next.vertex := endpoints
    have previous := congrArg Corner.previous next
    rewrite [Corner.previous_next] at previous
    exact (congrArg Corner.vertex previous).symm.trans read

/-- The checked original vertex link has the opening of its two actual endpoint rays in a convex chart.

Every retained native corner uses the same original label coordinates in
one positive metric chart. The checked incidence derives all consecutive
ray joins of the positive reverse traversal. The original terminal rays
lie strictly inside the first boundary ray's half-plane. The theorem uses
the original link word and requires neither a new order, coverage
uniqueness nor any flip path.
-/
theorem lifted_sum_of_halfPlane (link : VertexLink checked vertex order)
    {form : Gram Rational} (positive : form.Positive) (sectors : Corner owner → Sector form)
    (coordinates : Fin vertexCount → Point Rational)
    (outgoing : ∀ corner ∈ order.corners,
      (sectors corner).corner.left = displacement (coordinates corner.vertex) (coordinates corner.next.vertex))
    (incoming : ∀ corner ∈ order.corners,
      (sectors corner).corner.right = displacement (coordinates corner.vertex) (coordinates corner.previous.vertex))
    (inside : ∀ corner ∈ order.corners,
      0 < positionDeterminant (sectors link.last).corner.left (sectors corner).corner.right) :
    Lifted.sum positive.2 (fun corner => (sectors corner).lifted positive) order.corners =
      Lifted.positiveTurn positive.2 (form.direction positive
        (sectors link.last).corner.left (sectors link.first).corner.right
        (sectors link.last).corner.vectors_nonzero.1 (sectors link.first).corner.vectors_nonzero.2) := by
  let steps := link.lastIndex.val
  have length : steps + 1 = order.corners.reverse.length :=
    link.lastIndex_succ.trans (Reverse.length_reverse _).symm
  let items (index : Fin (steps + 1)) : Corner owner :=
    order.corners.reverse[index.val]'(length ▸ index.isLt)
  have word : List.ofFn items = order.corners.reverse :=
    (OfFn.Basic.ofFn_congr_size length items (fun index => order.corners.reverse[index.val]'index.isLt)
      (fun _ _ same => getElem_congr rfl same _)).trans (OfFn.Basic.ofFn_getElem _)
  have member (index : Fin (steps + 1)) : items index ∈ order.corners :=
    (Reverse.mem_reverse order.corners).mp (List.getElem_mem (length ▸ index.isLt))
  have originalSize : steps + 1 = order.corners.length := link.lastIndex_succ
  have get (index : Fin (steps + 1)) :
      items index = order.corners[order.corners.length - (index.val + 1)]'(by
        have bound := index.isLt
        omega0) :=
    Reverse.getElem_reverse order.corners index.val (originalSize ▸ index.isLt) _ _
  have first : items 0 = link.last := (get 0).trans rfl
  have last : items (Fin.last steps) = link.first :=
    (get (Fin.last steps)).trans (getElem_congr rfl (by change order.corners.length - (steps + 1) = 0; omega0) _)
  have joined (index : Fin steps) :
      (sectors (items index.succ)).corner.left = scale 1 (sectors (items index.castSucc)).corner.right := by
    have bound := index.isLt
    have following : order.corners.length - (index.val + 1 + 1) + 1 < order.corners.length := by omega0
    have stepped := link.successor_at ⟨order.corners.length - (index.val + 1 + 1), by omega0⟩ following
    have before : items index.succ = order.corners[order.corners.length - (index.val + 1 + 1)]'(by omega0) := get _
    have after : order.corners[order.corners.length - (index.val + 1 + 1) + 1]'following = items index.castSucc :=
      (getElem_congr rfl (by
        change order.corners.length - (index.val + 1 + 1) + 1 =
          order.corners.length - (index.val + 1)
        omega0) _).trans (get index.castSucc).symm
    rewrite [← before, after] at stepped
    have base := checked.successor_vertex _ _ stepped
    have endRay := successor_previous_vertex (checked := checked) _ _ stepped
    rewrite [outgoing _ (member index.succ), incoming _ (member index.castSucc), base, endRay]
    apply Point.ext <;> unfold scale <;> ring0
  have strict (index : Fin (steps + 1)) :
      0 < positionDeterminant (sectors (items 0)).corner.left (sectors (items index)).corner.right := by
    rewrite [first]
    exact inside _ (member index)
  have computed := Sector.lifted_sum_of_halfPlane positive (fun index => sectors (items index))
    (fun _ => 1) (fun _ => by decide) joined strict
  let opening (beginning ending : Corner owner) :=
    Lifted.positiveTurn positive.2 (form.direction positive (sectors beginning).corner.left
      (sectors ending).corner.right (sectors beginning).corner.vectors_nonzero.1
      (sectors ending).corner.vectors_nonzero.2)
  change Lifted.sum positive.2 (fun index => (sectors (items index)).lifted positive) (List.ofFn id) =
    opening (items 0) (items (Fin.last steps)) at computed
  have mapWord : (List.ofFn (id : Fin (steps + 1) → Fin (steps + 1))).map items = order.corners.reverse :=
    (OfFn.Basic.map_ofFn (function := id) (transform := items)).trans word
  have reversed := Lifted.sum_map positive.2 (fun corner => (sectors corner).lifted positive)
    items (List.ofFn id)
  rewrite [mapWord] at reversed
  exact (Lifted.sum_reverse positive.2 (fun corner => (sectors corner).lifted positive) order.corners).symm.trans
    (reversed.trans (computed.trans (congrArg₂ opening first last)))

end Purelib.Topology.Surface.Triangulation.VertexLink
