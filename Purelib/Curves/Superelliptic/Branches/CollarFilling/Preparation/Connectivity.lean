module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.PreparedCap
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Refinement.Sewing
public import Purelib.Topology.Mesh.DualWalks
import Purelib.Topology.Mesh.DualWalks.Map
import Purelib.Topology.Surface.Sewing.VertexSewing

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

/-! # Dual paths through the retained refined cap -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Mesh.DualWalks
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

variable {cycle : lifted.Cycle base} {start : Nat} {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square}
  {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : ParameterPath.Polygon path} {directions : polygon.CornerDirections}
  {collar : ParameterPath.Polygon.Collar polygon directions}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
  {blockSize_eq : collar.count = blockSizes block.val}

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

/-- Connect any two actual mapped faces of the same retained finite cap.

The annular and inner paths use the original cut and ear trace. The
stored closed face equations and the same global label vector transport
the walk into the cap's existing Indexed triangulation.
-/
theorem paths_between
    (prepared : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (first last : Fin prepared.triangles.length) :
    Nonempty (DualWalk prepared.indexed.triangulation.faces first last) := by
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
  let labels := labelled.2.1.2.val
  let nativeCount := Fin.Family.total collar.count (fun _ => prepared.interior + 2) + (collar.count - 3 + 1)
  let toNative := Fin.cast (show prepared.triangles.length = nativeCount from labelled.triangles_length)
  let mapped := Fin.cast (show nativeCount = prepared.triangles.length from labelled.triangles_length.symm)
  have read (index : Fin nativeCount) :
      prepared.indexed.triangulation.faces (mapped index) =
        VertexSewing.OrientedTriangle.map labels (closed.val.faces index) :=
    (prepared.indexed.triangulation_faces (mapped index)).trans
      ((labelled.2.2.2.property.1 index).trans
        (congrArg (VertexSewing.OrientedTriangle.map labels) (closed.property.2 index).symm))
  have paths := InnerFilling.refined_paths polygon collar inner.1.val inner.1.property inner.2
    prepared.interior rows cut.val cut.property pair.val pair.property cancelled.val cancelled.property
    inward.val inward.property outer.val innerEdges.val outer.property innerEdges.property closed.val closed.property.1
  obtain ⟨fromFirst⟩ := paths (toNative first)
  obtain ⟨toLast⟩ := paths (toNative last)
  let actual := (fromFirst.reverse.append toLast).map prepared.indexed.triangulation.faces labels mapped read
  have firstRead : mapped (toNative first) = first := Fin.ext rfl
  have lastRead : mapped (toNative last) = last := Fin.ext rfl
  exact ⟨Eq.mp (congrArg₂ (DualWalk prepared.indexed.triangulation.faces) firstRead lastRead) actual⟩

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
