module

public import Purelib.Topology.Surface.Boundary.BoundaryCaps
import Purelib.Topology.Polygon.Stokes.Orientation
import Purelib.Topology.Polygon.Stokes.Map
import Purelib.Topology.Polygon.Stokes.Family
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.Fin
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Reverse
import Purelib.Data.Vector.Basic

/-! # A retained opposite fan disk in a common attachment vertex bank -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps

open Purelib.Data.List
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle Triangulation)
open Purelib.Topology.Surface.Sewing

variable {originalCount count : Nat}

/-- The local disk center becomes the displayed component's appended vertex. -/
private def diskVertex {vertices count : Nat} (component : Fin count) : Fin (vertices + 1) → Fin (vertices + count) :=
  Purelib.Data.Fin.addCases (Fin.castAdd count) (fun _ => Fin.natAdd vertices component)

/-- Each old local vertex uses the same initial inclusion as the attached host. -/
private theorem diskVertex_old {vertices count : Nat} (component : Fin count) (vertex : Fin vertices) :
    diskVertex component vertex.castSucc = vertex.castAdd count :=
  Purelib.Data.Fin.addCases_left _ _ vertex

/-- The local center uses the single appended index of the original component. -/
private theorem diskVertex_center {vertices count : Nat} (component : Fin count) :
    diskVertex component (Fin.last vertices) = Fin.natAdd vertices component := by
  have last : Fin.last vertices = Fin.natAdd vertices (0 : Fin 1) :=
    Fin.ext (Nat.add_zero vertices).symm
  exact (congrArg (diskVertex component) last).trans (Purelib.Data.Fin.addCases_right _ _ _)

/-- Mapping a signed boundary word preserves its opposite occurrence order. -/
private theorem map_opposite {first last : Nat} (vertex : Fin first → Fin last) (edges : List (OrientedEdge first)) :
    (edges.reverse.map OrientedEdge.reverse).map (VertexSewing.OrientedEdge.map vertex) =
      (edges.map (VertexSewing.OrientedEdge.map vertex)).reverse.map OrientedEdge.reverse := by
  let edgeMap := VertexSewing.OrientedEdge.map vertex
  exact (Map.map_map edgeMap OrientedEdge.reverse edges.reverse).trans
    ((Map.map_congr_left (fun edge _ => VertexSewing.OrientedEdge.map_reverse vertex edge)).trans
      ((Map.map_map OrientedEdge.reverse edgeMap edges.reverse).symm.trans
        (congrArg (List.map OrientedEdge.reverse) (Reverse.map_reverse edgeMap edges))))

/-- A disk with its own appended center and exact original signed rim.

Its indexed faces follow the original rim positions and read the opposite
orientation needed for attachment. The first vertex of every face is the
center corresponding to this disk's original family index.
-/
@[expose] public def Disk (component : Fin count) (rim : List (OrientedEdge originalCount)) : Type :=
  let word := rim.map (VertexSewing.OrientedEdge.map (Fin.castAdd count))
  (triangles : List (OrientedTriangle (originalCount + count))) ×
    {indexed : Indexed triangles //
      indexed.triangulation.boundary = word.reverse.map OrientedEdge.reverse ∧
      triangles = fan (Fin.natAdd originalCount component) word}

/-- Reverse and include a supplied exact fan while retaining its original bounded face order.

Its local center is the final label of its original vertex bank. The
original vertex prefix enters the common bank unchanged and that same
center enters at the original component's appended vertex index.
-/
public def Disk.ofFan (component : Fin count) (word : List (OrientedEdge originalCount))
    (fan : Triangulation (originalCount + 1) word.length)
    (fan_boundary : fan.boundary = word.map (VertexSewing.OrientedEdge.map Fin.castSucc))
    (fan_faces : ∀ index : Fin word.length,
      fan.faces index = ⟨Fin.last originalCount, (word.get index).start.castSucc, (word.get index).finish.castSucc⟩) :
    Disk component word := by
  let vertex := diskVertex (vertices := originalCount) component
  let inclusion := Fin.castAdd (n := originalCount) count
  let edgeMap := VertexSewing.OrientedEdge.map inclusion
  let opposite := fan.reverseOrientation
  let read := fun index : Fin word.length => VertexSewing.OrientedTriangle.map vertex (opposite.faces index)
  let faces := vectorOfFn read
  let mapped := opposite.mapWithFaces vertex faces (vectorOfFn_apply read)
  let triangles := List.ofFn (fun index => faces index)
  let length : word.length = triangles.length := OfFn.Basic.length_ofFn.symm
  let indexed := BoundaryCaps.Indexed.ofTriangulation triangles length faces rfl mapped
    (opposite.mapWithFaces_faces vertex faces (vectorOfFn_apply read))
  have rim (edge : OrientedEdge originalCount) :
      VertexSewing.OrientedEdge.map vertex (VertexSewing.OrientedEdge.map Fin.castSucc edge) = edgeMap edge :=
    congrArg₂ (fun start finish => (⟨start, finish⟩ : OrientedEdge (originalCount + count)))
      (diskVertex_old component edge.start) (diskVertex_old component edge.finish)
  have embedded : fan.boundary.map (VertexSewing.OrientedEdge.map vertex) = word.map edgeMap :=
    (congrArg (List.map (VertexSewing.OrientedEdge.map vertex))
      fan_boundary).trans
      ((Map.map_map (VertexSewing.OrientedEdge.map vertex) (VertexSewing.OrientedEdge.map Fin.castSucc) word).trans
        (Map.map_congr_left (fun edge _ => rim edge)))
  have indexedBoundary : indexed.triangulation.boundary = mapped.boundary :=
    (congrArg Triangulation.boundary (BoundaryCaps.Indexed.ofTriangulation_mesh _ _ _ _ _ _)).trans
      (Triangulation.cast_boundary length mapped)
  have boundaryRead : indexed.triangulation.boundary = (word.map edgeMap).reverse.map OrientedEdge.reverse :=
    indexedBoundary.trans ((opposite.mapWithFaces_boundary vertex faces (vectorOfFn_apply read)).trans
      ((congrArg (List.map (VertexSewing.OrientedEdge.map vertex)) fan.reverseOrientation_boundary).trans
        ((map_opposite vertex fan.boundary).trans
          (congrArg (fun edges => edges.reverse.map OrientedEdge.reverse) embedded))))
  let face (edge : OrientedEdge originalCount) : OrientedTriangle (originalCount + count) :=
    ⟨Fin.natAdd originalCount component, inclusion edge.finish, inclusion edge.start⟩
  have faceRead (index : Fin word.length) : read index = face (word.get index) := by
    have originalFace := (fan.reverseOrientation_faces index).trans
      (congrArg OrientedTriangle.reverse (fan_faces index))
    have labels := congrArg (VertexSewing.OrientedTriangle.map vertex) originalFace
    let edge := word.get index
    exact labels.trans (congrArg₂ (fun first (rest : Fin (originalCount + count) × Fin (originalCount + count)) =>
      (⟨first, rest.1, rest.2⟩ : OrientedTriangle (originalCount + count)))
      (diskVertex_center component)
      (congrArg₂ Prod.mk (diskVertex_old component edge.finish) (diskVertex_old component edge.start)))
  have listed : triangles = word.map face :=
    (OfFn.Basic.ofFn_congr (fun index => (vectorOfFn_apply read index).trans (faceRead index))).trans
      (OfFn.Basic.ofFn_map_cast word rfl face)
  let diskFace (edge : OrientedEdge (originalCount + count)) : OrientedTriangle (originalCount + count) :=
    ⟨Fin.natAdd originalCount component, edge.finish, edge.start⟩
  exact ⟨triangles, indexed, boundaryRead, listed.trans (Map.map_map diskFace edgeMap word).symm⟩


end Purelib.Topology.Surface.Boundary.BoundaryCaps
