module

public import Purelib.Geometry.Surfaces.Triangulation.Occurrence
public import Purelib.Geometry.Surfaces.Triangulation.Spatial

/-! # Spatial matching at original edge occurrences

The original occurrence incidence identifies the two slots of each internal
cell. Their reversed endpoints give equal displacement quadrances in the
original spatial face bank, including when vertex labels repeat.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Occurrence

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Gluing OccurrenceIncidence Slot)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {positions : VectorData (Vector3 Rational) vertexCount}

/-- The two slots of each original interior cell read oppositely oriented corner edges. -/
theorem interior_edges (incidence : OccurrenceIncidence gluing) (index : Fin owner.internalEdges.length) :
    (incidence.corner (.interior index true)).edge =
      (incidence.corner (.interior index false)).edge.reverse := by
  have first := incidence.slot_edge (incidence.corner (.interior index false))
  have second := incidence.slot_edge (incidence.corner (.interior index true))
  rewrite [incidence.slot_corner] at first second
  exact second.symm.trans ((Slot.opposite_edge index false).trans (congrArg Stokes.OrientedEdge.reverse first))

/-- Original spatial quadrance caches agree at both occurrences of every original interior cell. -/
theorem spatial_matched (incidence : OccurrenceIncidence gluing) (charts : Spatial.Charts owner positions)
    (index : Fin owner.internalEdges.length) : MatchedEdge incidence (Spatial.faceBank charts) index := by
  unfold MatchedEdge Realization.edgeQuadrance
  rewrite [Spatial.faceBank_quadrance, Spatial.faceBank_quadrance]
  have reversed := interior_edges incidence index
  have startEq := congrArg Stokes.OrientedEdge.start reversed
  have finishEq := congrArg Stokes.OrientedEdge.finish reversed
  change (incidence.corner (.interior index true)).vertex =
    (incidence.corner (.interior index false)).next.vertex at startEq
  change (incidence.corner (.interior index true)).next.vertex =
    (incidence.corner (.interior index false)).vertex at finishEq
  unfold Spatial.edge
  rewrite [startEq, finishEq]
  exact Vector3.quadrance_displacement_comm _ _

/-- Construct matching from the original chart bank and original occurrence incidence.

The retained face bank is precisely the spatial bank materialized from those
charts; no matching is inferred from equality of edge-cell endpoints.
-/
@[expose] def ofSpatial (incidence : OccurrenceIncidence gluing) (charts : Spatial.Charts owner positions) :
    Matching incidence (Spatial.inputs charts) :=
  ⟨Spatial.faceBank charts, spatial_matched incidence charts⟩

/-- The occurrence matching retains the original spatial face bank. -/
theorem ofSpatial_bank (incidence : OccurrenceIncidence gluing) (charts : Spatial.Charts owner positions) :
    (ofSpatial incidence charts).bank = Spatial.faceBank charts := rfl

/-- The original metric checker returns the matching derived from the same spatial charts. -/
theorem prepare_of_spatial (incidence : OccurrenceIncidence gluing) (charts : Spatial.Charts owner positions) :
    prepare incidence (Spatial.inputs charts) = .matching (ofSpatial incidence charts) :=
  prepare_of_conditions incidence (Spatial.admitted charts) (spatial_matched incidence charts)

end Purelib.Geometry.Surfaces.Triangulation.Occurrence
