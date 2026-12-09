module

public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Polynomial.Geometry.Grid.FramedClearGrid.BoundaryCells
import Purelib.Polynomial.Geometry.Grid.FramedClearGrid.BoundaryVertices
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup

/-! # Original fine frame start labels distinguish the source position and the source sheet -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.FramedClearGrid (AmbientFrame)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)

variable {chosenDepth sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

namespace Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources

variable {assembly : Incidence meshes} {neighbors : faces.NeighborBank} {sides : sewing.Sides neighbors}
  {prepared : assembly.BoundaryPreparation sides} {frame : AmbientFrame bank.grid}
  {walk : Walks.Walk bank.grid
    (Gaussian.Components.Basic.point bank.ambient.xLower bank.ambient.yLower)
    (Gaussian.Components.Basic.point bank.ambient.xLower bank.ambient.yLower)}
  {saved : prepared.FrameSources frame walk}

/-- The exact original retained fine frame keys have distinct geometric starts. -/
theorem keys_sources_nodup (saved : prepared.FrameSources frame walk) : (saved.keys.map Prod.fst).Nodup := by
  have native := saved.keys_eq.trans
    ((congrArg (fun entries => entries.flatMap
      (fun entry : ClearGrid.Cell curve.polynomial bank.ambient × GridSide => entry.2.edges chosenDepth entry.1.box))
        saved.entries_eq).trans (AmbientFrame.boundaryCells_refinedKeys frame chosenDepth saved.endpoints.1
          saved.endpoints.2.1 saved.endpoints.2.2.1 saved.endpoints.2.2.2))
  exact Eq.mpr (congrArg (fun keys : List PreparedBoxBoundary.Edge => (keys.map Prod.fst).Nodup) native)
    (frame.refinedKeys_sources_nodup bank.ambient_proper chosenDepth)

/-- Equality of two actual labeled starts identifies their original fine source and incoming sheet.

The common vertex's coordinate reads the original saved signed key start.
The complete frame's geometric source word has no repeated entry. On
that exact position, the native occurrence start map distinguishes sheets.
-/
theorem SourceOccurrences.start_injective (savedOccurrences : saved.SourceOccurrences)
    {first last : Fin saved.positions.length} {firstSheet lastSheet : Fin degree.value}
    (same : (identified.occurrenceEdge (savedOccurrences.get first) firstSheet).start =
      (identified.occurrenceEdge (savedOccurrences.get last) lastSheet).start) :
    first = last ∧ firstSheet = lastSheet := by
  let endpoints := saved.keys.map Prod.fst
  have read (source : Fin saved.positions.length) (sheet : Fin degree.value) :
      ∃ bound : source.val < endpoints.length,
        endpoints[source.val]'bound =
          vertices.coordinate (identified.occurrenceEdge (savedOccurrences.get source) sheet).start := by
    have before : source.val < saved.keys.length := source.isLt.trans_eq saved.positions_length
    have after := before.trans_eq (Map.length_map (Prod.fst : PreparedBoxBoundary.Edge → Canonical) saved.keys).symm
    have lookup := Map.getElem_map (Prod.fst : PreparedBoxBoundary.Edge → Canonical) saved.keys
      source.val before after
    have key := congrArg Prod.fst (savedOccurrences.key_eq source)
    have position := congrArg Prod.fst (identified.occurrenceEdge_coordinates (savedOccurrences.get source) sheet)
    exact ⟨after, lookup.trans (key.symm.trans position.symm)⟩
  obtain ⟨firstBound, firstRead⟩ := read first firstSheet
  obtain ⟨lastBound, lastRead⟩ := read last lastSheet
  have keys := firstRead.trans ((congrArg vertices.coordinate same).trans lastRead.symm)
  have indices : first = last :=
    Fin.ext (Nodup.getElem_index_injective saved.keys_sources_nodup firstBound lastBound keys)
  refine ⟨indices, ?_⟩
  have retagged := same.trans ((congrArg (fun source =>
    (identified.occurrenceEdge (savedOccurrences.get source) lastSheet).start) indices).symm)
  exact identified.occurrenceEdge_start_injective (savedOccurrences.get first) retagged

end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors

end
