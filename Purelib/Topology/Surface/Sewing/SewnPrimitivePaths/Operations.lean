module

public import Purelib.Topology.Surface.Sewing.SewnPrimitivePaths
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse

/-! # Concatenation and reversal of the same retained cut source owners -/

namespace Purelib.Topology.Surface.Sewing.SewnPrimitivePaths.SewnPrimitiveFaces

open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle)
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Topology.Surface.Cut.JumpPaths
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {indices : List (Fin faceCount)} {boundary : List (OrientedEdge vertexCount)}
  {patch : CutPatch faces indices boundary}

namespace OrientedOwner

/-- Reverse the sign of the same retained triangle boundary owner. -/
@[expose] public def reverse (route : OrientedOwner patch) : OrientedOwner patch :=
  ⟨route.edge, route.owner, !route.reversed⟩

/-- The reversed owner projects to the same cut edge in the opposite direction. -/
public theorem reverse_cutEdge (route : OrientedOwner patch) :
    route.reverse.cutEdge = route.cutEdge.reverse := by
  rcases route with ⟨edge, owner, sign⟩
  cases sign
  · rfl
  · exact edge.reverse_reverse.symm

/-- Reversing the retained owner swaps only the two ordered corners of the same source face. -/
public theorem reverse_sourceEdge (route : OrientedOwner patch) :
    route.reverse.sourceEdge = route.sourceEdge.reverse := by
  rcases route with ⟨edge, owner, sign⟩
  cases sign <;> rfl

end OrientedOwner

namespace PathSources

variable {first last edges : List (OrientedEdge patch.count)}

/-- Concatenate the original owner and source caches in path order. -/
public def append (left : PathSources patch first) (right : PathSources patch last) :
    PathSources patch (first ++ last) :=
  ⟨left.entries ++ right.entries,
    (Map.map_append OrientedOwner.cutEdge left.entries right.entries).trans
      (congrArg₂ List.append left.edges_eq right.edges_eq),
    left.sources ++ right.sources,
    (congrArg₂ List.append left.sources_eq right.sources_eq).trans
      (Map.map_append OrientedOwner.sourceEdge left.entries right.entries).symm⟩

/-- The concatenated owner cache keeps both original lists. -/
public theorem append_entries (left : PathSources patch first) (right : PathSources patch last) :
    (left.append right).entries = left.entries ++ right.entries := (rfl)

/-- The concatenated source cache keeps both original lists. -/
public theorem append_sources (left : PathSources patch first) (right : PathSources patch last) :
    (left.append right).sources = left.sources ++ right.sources := (rfl)

/-- Reverse the saved owner list and the same cached source edges.

Each existing owner is kept with its sign toggled. Each cached source
keeps its face and swaps its two corner indices. Repeated occurrences
remain in the opposite order with their original multiplicities.
-/
@[inline] public def reverse (path : PathSources patch edges) : PathSources patch (CutPath.reverse edges) := by
  let entries := path.entries.reverse.map OrientedOwner.reverse
  let sources := path.sources.reverse.map SourceEdge.reverse
  refine ⟨entries, ?_, sources, ?_⟩
  · have read : entries.map OrientedOwner.cutEdge = CutPath.reverse (path.entries.map OrientedOwner.cutEdge) := by
      dsimp only [entries, CutPath.reverse]
      rewrite [Map.map_map, ← Reverse.map_reverse OrientedOwner.cutEdge, Map.map_map]
      exact Map.map_congr_left (fun route _ => route.reverse_cutEdge)
    exact read.trans (congrArg CutPath.reverse path.edges_eq)
  · change path.sources.reverse.map SourceEdge.reverse =
      (path.entries.reverse.map OrientedOwner.reverse).map OrientedOwner.sourceEdge
    rewrite [path.sources_eq, ← Reverse.map_reverse, Map.map_map, Map.map_map]
    exact Map.map_congr_left (fun route _ => route.reverse_sourceEdge.symm)

/-- The reversed path retains the same ordered owners with their signs toggled. -/
public theorem reverse_entries (path : PathSources patch edges) :
    path.reverse.entries = path.entries.reverse.map OrientedOwner.reverse := (rfl)

/-- The reversed source cache swaps the corners of each original source in reversed order. -/
public theorem reverse_sources (path : PathSources patch edges) :
    path.reverse.sources = path.sources.reverse.map SourceEdge.reverse := (rfl)

end PathSources

end Purelib.Topology.Surface.Sewing.SewnPrimitivePaths.SewnPrimitiveFaces
