module

import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Refinement
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
public import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences.Children
import Purelib.Curves.Superelliptic.Branches.Mesh.Occurrences
import Purelib.Data.Fin.Product.Code
import Purelib.Data.List.Flatten.Index
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk.Subdivision
import Purelib.Topology.Surface.Sewing.VertexSewing

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Data.List
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.FramedClearGrid (AmbientFrame)
open Purelib.Riemann.Branches
open Purelib.Topology.Surface.Sewing

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors

namespace Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources

variable {sheets depth extra : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {coarse : Refinement cells depth} {fine : Refinement cells (depth + extra)}
  {coarseExteriors : Exteriors coarse} {fineExteriors : Exteriors fine}
  {coarseSewing : coarseExteriors.Sewing} {fineSewing : fineExteriors.Sewing}
  {coarseVertices : VertexBank coarse} {fineVertices : VertexBank fine}
  {coarseIdentified : coarseSewing.Vertices coarseVertices}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {coarseMeshes : coarseIdentified.Meshes} {fineMeshes : fineIdentified.Meshes}
  {coarseAssembly : Incidence coarseMeshes} {fineAssembly : Incidence fineMeshes}
  {coarseNeighbors fineNeighbors : faces.NeighborBank}
  {coarseSides : coarseSewing.Sides coarseNeighbors} {fineSides : fineSewing.Sides fineNeighbors}
  {coarseBoundary : coarseAssembly.BoundaryPreparation coarseSides}
  {fineBoundary : fineAssembly.BoundaryPreparation fineSides}
  {frame : AmbientFrame bank.grid}
  {walk : Walks.Walk bank.grid
    (point bank.ambient.xLower bank.ambient.yLower)
    (point bank.ambient.xLower bank.ambient.yLower)}

/-- The fine position list counts each original source's full dyadic descendant block. -/
public theorem positions_length_refinement (original : coarseBoundary.FrameSources frame walk)
    (refined : fineBoundary.FrameSources frame walk) :
    refined.positions.length = 2 ^ extra * original.positions.length := by
  let descendants := PreparedBoxBoundary.descendants extra
  have lengthRead := Flatten.flatMap_length_of_constant original.keys descendants (2 ^ extra)
    (fun key _ => PreparedBoxBoundary.descendants_length extra key)
  calc
    refined.positions.length = refined.keys.length := refined.positions_length
    _ = (original.keys.flatMap descendants).length := congrArg List.length (keys_refinement original refined)
    _ = original.keys.length * 2 ^ extra := lengthRead
    _ = 2 ^ extra * original.positions.length :=
      (congrArg (fun count => count * 2 ^ extra) original.positions_length.symm).trans (Nat.mul_comm _ _)

/-- Read the actual fine residual position of a bounded original source and its bounded child. -/
public def refinementSource (original : coarseBoundary.FrameSources frame walk)
    (refined : fineBoundary.FrameSources frame walk)
    (source : Fin original.positions.length) (child : Fin (2 ^ extra)) : Fin refined.positions.length :=
  Fin.cast (positions_length_refinement original refined).symm (Fin.Product.Code.encode source child)

/-- The original product position keeps its exact row-major order in the saved fine residual list. -/
public theorem refinementSource_val (original : coarseBoundary.FrameSources frame walk)
    (refined : fineBoundary.FrameSources frame walk)
    (source : Fin original.positions.length) (child : Fin (2 ^ extra)) :
    (refinementSource original refined source child).val = 2 ^ extra * source.val + child.val := (rfl)

/-- Decode a retained fine residual source as an original source and one bounded dyadic child.

The inverse uses the same row-major index and the exact saved length of
the fine residual word. It reads the supplied position without a search.
-/
public def refinementCoordinates (original : coarseBoundary.FrameSources frame walk)
    (refined : fineBoundary.FrameSources frame walk) (position : Fin refined.positions.length) :
    Fin original.positions.length × Fin (2 ^ extra) :=
  let index := Fin.cast (positions_length_refinement original refined) position
  let positive : 0 < 2 ^ extra := Nat.pow_pos (by decide)
  (Fin.Product.Code.first positive index, Fin.Product.Code.second positive index)

/-- The original and bounded child coordinates encode back to the actual fine residual position. -/
public theorem refinementSource_coordinates (original : coarseBoundary.FrameSources frame walk)
    (refined : fineBoundary.FrameSources frame walk) (position : Fin refined.positions.length) :
    let coordinates := refinementCoordinates original refined position
    refinementSource original refined coordinates.1 coordinates.2 = position := by
  let index := Fin.cast (positions_length_refinement original refined) position
  let positive : 0 < 2 ^ extra := Nat.pow_pos (by decide)
  apply Fin.ext
  exact congrArg (fun entry : Fin (2 ^ extra * original.positions.length) => entry.val)
    (Fin.Product.Code.encode_decode positive index)

/-- The two decoded coordinates preserve the exact scalar source ordinal. -/
public theorem refinementCoordinates_ordinal (original : coarseBoundary.FrameSources frame walk)
    (refined : fineBoundary.FrameSources frame walk) (position : Fin refined.positions.length) :
    let coordinates := refinementCoordinates original refined position
    2 ^ extra * coordinates.1.val + coordinates.2.val = position.val :=
  let coordinates := refinementCoordinates original refined position
  (refinementSource_val original refined coordinates.1 coordinates.2).symm.trans
    (congrArg Fin.val (refinementSource_coordinates original refined position))

/-- Decoding an original row and bounded child recovers both input coordinates. -/
public theorem refinementCoordinates_source (original : coarseBoundary.FrameSources frame walk)
    (refined : fineBoundary.FrameSources frame walk)
    (source : Fin original.positions.length) (child : Fin (2 ^ extra)) :
    refinementCoordinates original refined (refinementSource original refined source child) = (source, child) := by
  let positive : 0 < 2 ^ extra := Nat.pow_pos (by decide)
  have index : Fin.cast (positions_length_refinement original refined)
      (refinementSource original refined source child) = Fin.Product.Code.encode source child := Fin.ext rfl
  exact Prod.ext ((congrArg (Fin.Product.Code.first positive) index).trans
    (Fin.Product.Code.first_encode positive source child)) ((congrArg (Fin.Product.Code.second positive) index).trans
      (Fin.Product.Code.second_encode positive source child))

/-- The actual residual source position reads its original signed descendant key. -/
public theorem refinementSource_key (original : coarseBoundary.FrameSources frame walk)
    (refined : fineBoundary.FrameSources frame walk)
    (source : Fin original.positions.length) (child : Fin (2 ^ extra)) :
    let fineSource := refinementSource original refined source child
    refined.keys[fineSource.val]'(fineSource.isLt.trans_eq refined.positions_length) =
      (PreparedBoxBoundary.descendants extra
        (original.keys[source.val]'(source.isLt.trans_eq original.positions_length)))[child.val]'
          (child.isLt.trans_eq (PreparedBoxBoundary.descendants_length extra _).symm) := by
  let descendants := PreparedBoxBoundary.descendants extra
  let coarseIndex := Fin.cast original.positions_length source
  let fineIndex := refinementSource original refined source child
  have lengths : ∀ key ∈ original.keys, (descendants key).length = 2 ^ extra :=
    fun key _ => PreparedBoxBoundary.descendants_length extra key
  have bound := Flatten.flatMap_index_lt original.keys descendants (2 ^ extra) lengths coarseIndex child
  have read := Flatten.getElem_flatMap_uniform original.keys descendants (2 ^ extra) lengths
    source.val coarseIndex.isLt child.val child.isLt bound
  have indexRead : fineIndex.val = source.val * 2 ^ extra + child.val :=
    (refinementSource_val original refined source child).trans
      (congrArg (fun offset => offset + child.val) (Nat.mul_comm (2 ^ extra) source.val))
  exact (getElem_congr (keys_refinement original refined) indexRead
    (fineIndex.isLt.trans_eq refined.positions_length)).trans read

variable {original : coarseBoundary.FrameSources frame walk}
  {refined : fineBoundary.FrameSources frame walk}

/-- The bounded fine residual occurrence is the actual cached subdivision child.

Both occurrences use the same fine exterior. Their ordered signed keys
therefore identify their full dependent face, location and move data.
-/
public theorem subdivision_child (originalOccurrences : original.SourceOccurrences)
    (refinedOccurrences : refined.SourceOccurrences) (source : Fin original.positions.length)
    {sheet : Fin degree.value} {intervals : List ClearSheetContinuation.Subdivision.ParameterEdge}
    (word : Occurrence.Subdivision fineExteriors (originalOccurrences.get source) extra sheet intervals)
    (child : Fin (2 ^ extra)) :
    refinedOccurrences.get (refinementSource original refined source child) =
      word.childOccurrence (Fin.cast word.edges_length.symm child) := by
  let fineIndex := refinementSource original refined source child
  let wordIndex := Fin.cast word.edges_length.symm child
  have actual := (refinedOccurrences.key_eq fineIndex).trans (refinementSource_key original refined source child)
  have wordKeys := word.keys_eq.trans (congrArg (PreparedBoxBoundary.descendants extra)
    (originalOccurrences.key_eq source))
  have keyBound : wordIndex.val < word.keys.length :=
    wordIndex.isLt.trans_eq (word.2.val.entries_length.trans word.2.val.1.entries_length)
  have retained := (word.childOccurrence_key wordIndex).trans
    (getElem_congr wordKeys (Eq.refl child.val) keyBound)
  exact Occurrence.eq_of_key _ _ (actual.trans retained.symm)

/-- The same residual child and propagated incoming label recover its original mapped fine lift.

The whole edge is formed in the supplied fine common vertex bank. Its
signed entry is the residual occurrence identified at that exact position.
-/
public theorem subdivision_child_edge (originalOccurrences : original.SourceOccurrences)
    (refinedOccurrences : refined.SourceOccurrences) (source : Fin original.positions.length)
    {sheet : Fin degree.value} {intervals : List ClearSheetContinuation.Subdivision.ParameterEdge}
    (word : Occurrence.Subdivision fineExteriors (originalOccurrences.get source) extra sheet intervals)
    (child : Fin (2 ^ extra)) :
    let index := Fin.cast word.edges_length.symm child
    fineIdentified.occurrenceEdge (refinedOccurrences.get (refinementSource original refined source child))
      (word.incoming index) =
      VertexSewing.OrientedEdge.map (fineIdentified.cellMap (originalOccurrences.get source).face)
        (word.edges[index.val]'index.isLt) := by
  let index := Fin.cast word.edges_length.symm child
  have occurrenceRead := subdivision_child originalOccurrences refinedOccurrences source word child
  exact (congrArg (fun occurrence => fineIdentified.occurrenceEdge occurrence (word.incoming index))
    occurrenceRead).trans (word.childOccurrence_edge fineIdentified index)

end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources

end PuncturedFaces.CellMeshes.Refinement.Exteriors

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
