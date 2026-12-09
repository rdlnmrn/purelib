module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.PreparedCap
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Refinement
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Edges
import Purelib.Topology.Surface.Triangulation.Euler.Cells
import Purelib.Data.List.Map
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

/-! # Face and boundary counts of the retained refined cap -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh.IndexedQuadrilaterals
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

variable {cycle : lifted.Cycle base} {start : Nat} {square : Purelib.Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square}
  {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : ParameterPath.Polygon path} {directions : polygon.CornerDirections}
  {collar : ParameterPath.Polygon.Collar polygon directions}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
  {blockSize_eq : collar.count = blockSizes block.val}

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

/-- The saved global Indexed boundary has the original refined outer word's edge count.

Both retained incidences count the same faces. Their internal-edge lengths
agree by the stored global relabeling, so their boundary lengths agree too.
The original closure ends at the saved outer word.
-/
theorem boundary_length
    (prepared : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq) :
    prepared.indexed.triangulation.boundary.length = collar.count * (prepared.interior + 1) := by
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
  have closedBoundary : closed.val.boundary = outer.val :=
    (congrArg Stokes.Triangulation.boundary closed.property.1).trans
      (InnerFilling.closeRefinedBoundary_boundary polygon collar inner.1.val inner.1.property inner.2
        prepared.interior rows cut.val cut.property pair.val pair.property cancelled.val cancelled.property
        inward.val inward.property outer.val innerEdges.val outer.property innerEdges.property)
  have sameInternal : prepared.indexed.triangulation.internalEdges.length = closed.val.internalEdges.length :=
    (congrArg List.length labelled.2.2.2.property.2.2).trans (Map.length_map _ _)
  have originalCount : 3 * (Fin.Family.total collar.count (fun _ => prepared.interior + 2) +
      (collar.count - 3 + 1)) = closed.val.boundary.length + 2 * closed.val.internalEdges.length :=
    closed.val.cell_count
  have globalCount := (congrArg (3 * ·) prepared.triangles_length).symm.trans
    prepared.indexed.triangulation.cell_count
  have sameBoundary : prepared.indexed.triangulation.boundary.length = closed.val.boundary.length :=
    Nat.add_right_cancel (globalCount.symm.trans (originalCount.trans
      (congrArg (closed.val.boundary.length + ·) (congrArg (2 * ·) sameInternal.symm))))
  exact sameBoundary.trans ((congrArg List.length closedBoundary).trans
    ((congrArg List.length outer.property).trans (refinedOuterBoundary_length _ _)))

/-- The saved cap's face count balances its original interior vertices and actual outer boundary.

The annular rows contribute their refined outer edges and one extra face
per unrefined row. The same retained inner polygon contributes two fewer
faces than the number of introduced inner vertices.
-/
theorem disk_count
    (prepared : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq) :
    prepared.triangles.length + 2 = 2 * blockSizes block.val + prepared.indexed.triangulation.boundary.length := by
  have large : 3 ≤ collar.count :=
    (Nat.le_trans (by decide : 3 ≤ 4) polygon.joinedReadings_length_ge_four).trans_eq collar.count_eq.symm
  have rows := (CyclicOuterRefinement.faceCount_eq collar.count prepared.interior).trans
    (Nat.mul_succ collar.count (prepared.interior + 1))
  calc
    prepared.triangles.length + 2 =
        collar.count * (prepared.interior + 1) + collar.count + (collar.count - 3 + 1) + 2 :=
      congrArg (· + 2) (prepared.triangles_length.trans (congrArg (· + (collar.count - 3 + 1)) rows))
    _ = 2 * collar.count + collar.count * (prepared.interior + 1) := by omega0
    _ = 2 * blockSizes block.val + prepared.indexed.triangulation.boundary.length :=
      congrArg₂ Nat.add (congrArg (2 * ·) blockSize_eq) (prepared.boundary_length).symm

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
