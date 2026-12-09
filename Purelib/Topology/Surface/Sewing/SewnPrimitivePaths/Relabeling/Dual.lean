module

public import Purelib.Topology.Surface.Sewing.SewnPrimitivePaths.Relabeling
public import Purelib.Topology.Surface.Triangulation.Incidence.DualWeights
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Topology.Mesh.TriangleSourceUniqueness
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Data.List.Map
import Purelib.Data.List.Zip

/-! # Signed dual crossings of the original ordered sewn path occurrences -/

namespace Purelib.Topology.Surface.Sewing.SewnPrimitivePaths.SewnPrimitiveFaces.PathSources

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Topology.Mesh
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Topology.Surface.Triangulation
open Incidence (dualWeights dualSlotWeight dualSlotWeight_eq)

variable {original compactCount faceCount : Nat}
  {ambient : Triangulation original faceCount} {mesh : Triangulation compactCount faceCount}
  {indices : List (Fin faceCount)} {boundary : List (OrientedEdge original)}
  {patch : CutPatch ambient.faces indices boundary} {edges : List (OrientedEdge patch.count)}
  {gluing : Gluing mesh}

/-- Read the primal-first crossing at the cached source's original ordered corners. -/
private def readDualSource (checked : Incidence gluing) (weights : Fin mesh.internalEdges.length → Canonical)
    (reversed : Bool) (source : SewnPrimitiveContacts.SourceEdge faceCount) : Canonical :=
  if reversed then dualSlotWeight weights (checked.slot ⟨source.source, source.last⟩)
  else -dualSlotWeight weights (checked.slot ⟨source.source, source.first⟩)

/-- Sum the signed dual weights across the original ordered source occurrences of a sewn path.

The crossing reads the retained source list alongside its original
traversal bits. A forward primal side negates its outward slot weight.
The opposite traversal uses the saved end corner and switches that sign.
-/
public def dualCrossing (sources : PathSources patch edges) (checked : Incidence gluing)
    (weights : Fin mesh.internalEdges.length → Canonical) : Canonical :=
  (List.zipWith (fun route => readDualSource checked weights route.reversed)
    sources.entries sources.sources).foldr (· + ·) 0

/-- The positive source readback ends at the cyclic successor of its original starting corner. -/
private theorem last_eq_next (distinct : Corner.DistinctFaces ambient) (route : OrientedOwner patch) :
    let source := SewnPrimitiveContacts.TriangleEdgeOwner.sourceEdge route.owner
    source.last = Corner.nextPosition source.first := by
  let source := SewnPrimitiveContacts.TriangleEdgeOwner.sourceEdge route.owner
  have positive := TriangleSourceUniqueness.TriangleEdgeOwner.sourceEdge_positive route.owner
  obtain ⟨side, reading⟩ := (OrientedTriangle.boundary_mem_iff _ _).mp positive
  have faceEdge : (Corner.mk source.source side : Corner ambient).edge =
      (ambient.faces source.source).edge side := by
    rcases Corner.cyclic_positions 0 side with first | second | third
    · cases first
      rfl
    · cases second
      rfl
    · cases third
      rfl
  have endpoints := faceEdge.trans reading
  have first := Corner.vertex_injective distinct source.source side source.first (congrArg OrientedEdge.start endpoints)
  have last := Corner.vertex_injective distinct source.source (Corner.nextPosition side)
    source.last (congrArg OrientedEdge.finish endpoints)
  exact last.symm.trans (congrArg Corner.nextPosition first)

/-- The signed dual weight of one original source occurrence is the cochain reading of that oriented edge. -/
private theorem readDualSource_eq (checked : Incidence gluing) (closed : mesh.boundary = [])
    (distinct : Corner.DistinctFaces ambient) (value : OrientedEdge compactCount → Canonical)
    (anti : ∀ edge, value edge.reverse = -value edge) (route : OrientedOwner patch) :
    readDualSource checked (dualWeights value) route.reversed route.sourceEdge =
      value (route.sourceEdge.project mesh.faces) := by
  let source := SewnPrimitiveContacts.TriangleEdgeOwner.sourceEdge route.owner
  let corner : Corner mesh := ⟨source.source, source.first⟩
  have side : corner.edge = source.project mesh.faces :=
    congrArg (OrientedEdge.mk (SewnPrimitiveFaces.corner (mesh.faces source.source) source.first))
      (congrArg (SewnPrimitiveFaces.corner (mesh.faces source.source)) (last_eq_next distinct route).symm)
  have direct : -dualSlotWeight (dualWeights value) (checked.slot corner) = value (source.project mesh.faces) :=
    (congrArg Neg.neg (dualSlotWeight_eq closed value anti (checked.slot corner))).trans
      ((neg_neg _).trans (congrArg value ((checked.slot_edge corner).trans side)))
  unfold OrientedOwner.sourceEdge readDualSource
  by_cases reversed : route.reversed = true
  · rewrite [ite_eq_left reversed, ite_eq_left reversed]
    exact ((neg_neg _).symm.trans (congrArg Neg.neg direct)).trans (anti (source.project mesh.faces)).symm
  · rewrite [ite_eq_right reversed, ite_eq_right reversed]
    exact direct

/-- Crossing the retained dual slots with the same original path gives its ordinary cochain reading.

The comparison follows the cached source-entry order including repeated
positions and reversals. No endpoint search is used for crossings.
-/
public theorem dualCrossing_eq_wordValue (sources : PathSources patch edges) (checked : Incidence gluing)
    (closed : mesh.boundary = []) (distinct : Corner.DistinctFaces ambient)
    (value : OrientedEdge compactCount → Canonical) (anti : ∀ edge, value edge.reverse = -value edge) :
    sources.dualCrossing checked (dualWeights value) =
      SewingRetraction.wordValue value (sources.wordOnFaces mesh.faces) := by
  unfold dualCrossing
  rewrite [sources.wordOnFaces_sources, sources.sources_eq,
    Zip.zipWith_self_map, Map.map_map]
  induction sources.entries with
  | nil => rfl
  | cons route tail previous =>
    exact congrArg₂ (· + ·) (readDualSource_eq checked closed distinct value anti route) previous

end Purelib.Topology.Surface.Sewing.SewnPrimitivePaths.SewnPrimitiveFaces.PathSources
