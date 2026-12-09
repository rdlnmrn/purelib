module

public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily
import Purelib.Topology.Polygon.Stokes.Relabeling
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic

/-! # Ordered directed edge spine of the original source and cap face families -/

public section

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation

open Purelib.Data.List
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing

/-- The attached edge spine reads the mapped source edges, followed by the same cap edge blocks.

The saved family and each original Indexed row have the same materialized
faces. Flattening their triangle boundaries retains the original block
order and every directed occurrence.
-/
theorem edgeOccurrences_eq {original target sourceCount count : Nat}
    {source : Stokes.Triangulation original sourceCount} {vertex : Fin original → Fin target}
    {selected remaining : List (List (Stokes.OrientedEdge original))}
    {triangles : Fin count → List (Stokes.OrientedTriangle target)}
    (family : FamilyPreparation source vertex selected remaining count triangles)
    (indexed : (row : Fin count) → Indexed (triangles row)) :
    Stokes.triangleEdgeOccurrences family.attachment.indexed.triangulation.faces =
      ((Stokes.triangleEdgeOccurrences source.faces).map (VertexSewing.OrientedEdge.map vertex)) ++
        (List.ofFn fun row => Stokes.triangleEdgeOccurrences (indexed row).triangulation.faces).flatten := by
  let boundary := @Stokes.OrientedTriangle.boundary target
  let lifted := (List.ofFn source.faces).map (VertexSewing.OrientedTriangle.map vertex)
  let rows := List.ofFn triangles
  let block (row : Fin count) := Stokes.triangleEdgeOccurrences (indexed row).triangulation.faces
  let attached := family.attachment
  let indexedFace := attached.indexed
  have faceRead : List.ofFn indexedFace.triangulation.faces = lifted ++ rows.flatten :=
    (OfFn.Basic.ofFn_congr indexedFace.triangulation_faces).trans
      (indexedFace.faces_eq.trans (attached.triangles_eq.trans
        (congrArg (List.append lifted) family.caps_eq)))
  have liftedRead : lifted.flatMap boundary =
      (Stokes.triangleEdgeOccurrences source.faces).map (VertexSewing.OrientedEdge.map vertex) :=
    (congrArg (fun faces => faces.flatMap boundary) OfFn.Basic.map_ofFn).trans
      (Stokes.triangleEdgeOccurrences_map vertex source.faces)
  have rowRead (row : Fin count) : (triangles row).flatMap boundary = block row :=
    (congrArg (fun faces => faces.flatMap boundary)
      ((OfFn.Basic.ofFn_congr (indexed row).triangulation_faces).trans (indexed row).faces_eq)).symm
  have blockRead : rows.map (fun faces => faces.flatMap boundary) = List.ofFn block :=
    OfFn.Basic.map_ofFn.trans (OfFn.Basic.ofFn_congr rowRead)
  have flatRead : rows.flatten.flatMap boundary = (List.ofFn block).flatten := by
    calc
      rows.flatten.flatMap boundary = (rows.flatMap fun faces => faces).flatMap boundary :=
        congrArg (fun row => row.flatMap boundary) (Flatten.flatten_eq_flatMap rows)
      _ = rows.flatMap (fun faces => faces.flatMap boundary) := Flatten.flatMap_assoc_direct id boundary rows
      _ = (rows.map (fun faces => faces.flatMap boundary)).flatten := by
        rw [Flatten.flatten_eq_flatMap, Flatten.flatMap_map]
      _ = (List.ofFn block).flatten := congrArg List.flatten blockRead
  exact (congrArg (fun faces => faces.flatMap boundary) faceRead).trans
    ((Flatten.flatMap_append boundary lifted rows.flatten).trans (congrArg₂ List.append liftedRead flatRead))

end Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation

end
