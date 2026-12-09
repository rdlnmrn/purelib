module

public import Purelib.Topology.Surface.DiskClosure.NativePaths
public import Purelib.Topology.Surface.Sewing.SewnPrimitivePaths.Operations
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse

/-! # Concatenation and reversal of the same saved native cut paths -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure.NativePath

open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Cut.JumpPaths
open SewnPrimitiveContacts (SourceEdge)

variable {original faceCount count : Nat} {source : Triangulation original faceCount}
  {words : Fin count → List (OrientedEdge original)} {closed : DiskClosure source words}
  {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
  {polygon : SewingConnected.SewingForest.SinglePolygon forest}
  {first last edges : List (OrientedEdge polygon.patch.cut.count)}

/-- Concatenate the original cut, attached and native source caches. -/
public def append (left : NativePath closed polygon first) (right : NativePath closed polygon last) :
    NativePath closed polygon (first ++ last) :=
  let family := closed.2.val
  let project := family.projectNative (fun row => (closed.1.get row).2.val)
  let edgeMap := VertexSewing.OrientedEdge.map polygon.patch.cut.vertexLabels
  let sources := left.1.append right.1
  ⟨sources, left.2.val ++ right.2.val,
    (Map.map_append family.embedSource left.2.val right.2.val).trans
      ((congrArg₂ List.append left.2.property.1 right.2.property.1).trans
        (left.1.append_sources right.1).symm),
    (Map.map_append project left.2.val right.2.val).trans
      ((congrArg₂ List.append left.2.property.2 right.2.property.2).trans (Map.map_append edgeMap first last).symm)⟩

/-- The concatenated native path keeps the same original cut owners in both lists. -/
public theorem append_entries (left : NativePath closed polygon first) (right : NativePath closed polygon last) :
    (left.append right).1.entries = left.1.entries ++ right.1.entries :=
  left.1.append_entries right.1

/-- A native reversal retains the same source or appended face and swaps its two corners. -/
private def reverseNative : closed.2.val.NativeSource → closed.2.val.NativeSource
  | .inl edge => .inl edge.reverse
  | .inr position => .inr ⟨position.1, position.2.reverse⟩

/-- The original signed embedding commutes with swapping the same native corners. -/
private theorem embed_reverse (edge : closed.2.val.NativeSource) :
    closed.2.val.embedSource (reverseNative (closed := closed) edge) =
      (closed.2.val.embedSource edge).reverse := by
  cases edge with
  | inl source => rfl
  | inr position => cases position; rfl

/-- Read the reverse of a stored word through a map that preserves each reversal. -/
private theorem map_reversed {Alpha Beta : Type} (read : Alpha → Beta) (flip : Alpha → Alpha)
    (reverseRead : Beta → Beta) (commutes : ∀ entry, read (flip entry) = reverseRead (read entry))
    (word : List Alpha) :
    (word.reverse.map flip).map read = (word.map read).reverse.map reverseRead := by
  rewrite [Map.map_map, ← Reverse.map_reverse read, Map.map_map]
  exact Map.map_congr_left (fun entry _ => commutes entry)

/-- Reverse the same cached native path without decoding or selecting any original face again. -/
public def reverse (path : NativePath closed polygon edges) :
    NativePath closed polygon (CutPath.reverse edges) := by
  let family := closed.2.val
  let indexed := fun row => (closed.1.get row).2.val
  let project := family.projectNative indexed
  let edgeMap := VertexSewing.OrientedEdge.map polygon.patch.cut.vertexLabels
  let flip := reverseNative (closed := closed)
  let native := path.2.val.reverse.map flip
  let readback (word : List (OrientedEdge (original + count))) := word.reverse.map OrientedEdge.reverse
  have project_flip (edge : family.NativeSource) : project (flip edge) = (project edge).reverse :=
    (family.embedSource_project indexed (flip edge)).symm.trans
      ((congrArg (fun source => source.project family.attachment.indexed.triangulation.faces)
          (embed_reverse (closed := closed) edge)).trans
        ((SourceEdge.project_reverse (family.embedSource edge) family.attachment.indexed.triangulation.faces).trans
          (congrArg OrientedEdge.reverse (family.embedSource_project indexed edge))))
  refine ⟨path.1.reverse, native, ?_, ?_⟩
  · exact (map_reversed family.embedSource flip SourceEdge.reverse embed_reverse path.2.val).trans
      ((congrArg (fun word : List (SourceEdge family.attachment.triangles.length) =>
        word.reverse.map SourceEdge.reverse) path.2.property.1).trans path.1.reverse_sources.symm)
  · exact (map_reversed project flip OrientedEdge.reverse project_flip path.2.val).trans
      ((congrArg readback path.2.property.2).trans
        (map_reversed edgeMap OrientedEdge.reverse OrientedEdge.reverse
          (VertexSewing.OrientedEdge.map_reverse polygon.patch.cut.vertexLabels) edges).symm)

/-- The reversed native path uses the original retained cut owners with their traversal signs reversed. -/
public theorem reverse_entries (path : NativePath closed polygon edges) :
    path.reverse.1.entries = path.1.entries.reverse.map
      SewnPrimitivePaths.SewnPrimitiveFaces.OrientedOwner.reverse :=
  path.1.reverse_entries

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure.NativePath
