module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.Images
public import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Refinement
import Purelib.Topology.Polygon.Stokes.Map.Boundary
import Purelib.Topology.Surface.Sewing.VertexSewing

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

/-! # Native outer boundary of the same saved refined cap -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Geometry.Rational (Box)
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {square : Box}
  {overlaps : BranchOverlaps cycle start square}
  {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : ParameterPath.Polygon path} {directions : polygon.CornerDirections}
  {collar : ParameterPath.Polygon.Collar polygon directions}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
  {blockSize_eq : collar.count = blockSizes block.val}

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

/-- The actual mapped cap boundary is the original refined outer word under the same saved global labels.

The unchanged native closure's boundary and the saved mapped face and
internal pair readbacks relate the same two retained incidences. The
result preserves all original outer occurrences.
-/
theorem native_boundary_reordering
    (prepared : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq) :
    let positive := polygon.joinedReadings_pos.trans_eq collar.count_eq.symm
    Stokes.EdgeReordering prepared.indexed.triangulation.boundary
      ((refinedOuterBoundary positive prepared.interior).map
        (VertexSewing.OrientedEdge.map prepared.labels)) := by
  let filling := SubdivisionTail.fillingTail prepared.subdivisionTail
  let closure := FillingTail.closureTail filling
  let labelled := ClosureTail.labelledResult closure
  let inner := filling.inner
  let rows := filling.rows
  let cut := filling.cut
  let pair := filling.pair
  let cancelled := filling.cancelled
  let inward := closure.inward
  let outer := closure.outerEdges
  let innerEdges := closure.innerEdges
  let closed := closure.closed
  let nativeCount := Fin.Family.total collar.count (fun _ => prepared.interior + 2) + (collar.count - 3 + 1)
  let embed := Fin.cast (show nativeCount = prepared.triangles.length from labelled.triangles_length.symm)
  let labels := prepared.labels
  let edgeMap := VertexSewing.OrientedEdge.map labels
  let positive := polygon.joinedReadings_pos.trans_eq collar.count_eq.symm
  have read (index : Fin nativeCount) :
      prepared.indexed.triangulation.faces (embed index) =
        VertexSewing.OrientedTriangle.map labels (closed.val.faces index) :=
    (prepared.indexed.triangulation_faces (embed index)).trans
      ((labelled.2.2.2.property.1 index).trans
        (congrArg (VertexSewing.OrientedTriangle.map labels) (closed.property.2 index).symm))
  have boundaryRead : closed.val.boundary = refinedOuterBoundary positive prepared.interior :=
    (congrArg Stokes.Triangulation.boundary closed.property.1).trans
      ((InnerFilling.closeRefinedBoundary_boundary polygon collar inner.1.val inner.1.property inner.2
        prepared.interior rows cut.val cut.property pair.val pair.property cancelled.val cancelled.property
        inward.val inward.property outer.val innerEdges.val outer.property innerEdges.property).trans outer.property)
  have mapped := Stokes.Triangulation.mapped_boundary_reordering closed.val prepared.indexed.triangulation
    labelled.triangles_length.symm labels read labelled.2.2.2.property.2.2
  exact mapped.trans (.ofPerm (.of_eq (congrArg (List.map edgeMap) boundaryRead)))

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
