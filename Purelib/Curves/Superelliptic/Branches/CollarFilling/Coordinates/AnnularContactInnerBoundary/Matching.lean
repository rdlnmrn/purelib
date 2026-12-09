module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularContact.SidePosition
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularContact.InnerBoundary
public import Purelib.Topology.Surface.Sewing.PrimitiveSewing
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.DirectedSides.Injectivity
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides.SharedSource
import Purelib.Data.Fin.Cyclic.Successor

/-! # Identify a native annular contact with the original filling seam -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicOuterRefinement (SidePosition)
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceContact SourceEdge)
open PrimitiveSewing (PrimitiveValues)
open Framed (ChartDomains)
open PuncturedFaces

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

/-- Closed statement identifying a native inward annular contact mismatch with the original filling seam. -/
@[expose] public def InnerBoundaryContactMismatchEqStatement : Prop :=
  ∀ {sheets : Nat} {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges} {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined} {neighbors : faces.HoleNeighborBank}
    {hole : Fin faces.holes.length} {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine} {fineSewing : fineExteriors.Sewing}
    {fineVertices : CellMeshes.Refinement.VertexBank fine} {cycle : lifted.Cycle base} {start : Nat}
    {requested : Fraction.Rational} {square : Purelib.Geometry.Rational.Box}
    {overlaps : BranchOverlaps cycle start square} {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (boundary : fineExteriors.HoleBoundary neighbors hole)
    (positive : 0 < G.collar.count)
    (row : Fin G.collar.count)
    (owner : cap.InnerBoundarySource (Fin.cast G.collar.count_eq row))
    (actual : SourceContact cap.indexed.faces)
    (leftOrder : actual.left.last = cyclicSuccessor (by decide) actual.left.first)
    (rightOrder : actual.right.last = cyclicSuccessor (by decide) actual.right.first)
    (values : Fin cap.triangles.length → PrimitiveValues 3)
    (located : actual.left = annularSideSource G cap positive (.innerBoundary row) ∨
      actual.right = annularSideSource G cap positive (.innerBoundary row)),
    actual.mismatch values =
      (innerBoundaryContact G cap (Fin.cast G.collar.count_eq row) owner).mismatch values

set_option cleanup.letToHave false in
/-- A native contact on the annulus's inward side has the original filling seam's mismatch.

The supplied filling owner has its original signed polygon index. The
annular source retains the same row even when the actual pair is read
from its opposite orientation.
-/
public theorem innerBoundaryContact_mismatch_eq : InnerBoundaryContactMismatchEqStatement := by
  intro sheets DegreeShape curve neighborhoods higher branchGrid domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified coarseBoundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap boundary positive row owner
    actual leftOrder rightOrder values located
  let countRead := G.collar.count_eq
  let index := Fin.cast countRead row
  let paid := innerBoundaryContact G cap index owner
  let original := annularSideSource G cap positive (.innerBoundary row)
  have rowRead : Fin.cast countRead.symm index = row := Fin.ext rfl
  let source (atRow : Fin G.collar.count) : SourceEdge cap.triangles.length :=
    ⟨cap.annularIndex atRow (Fin.last (cap.interior + 1)), 1, 2⟩
  have shared : paid.left = original := congrArg source rowRead
  have paidRight : paid.right.last = cyclicSuccessor (by decide) paid.right.first := owner.last_eq_cyclicSuccessor
  exact actual.mismatch_eq_of_shared_source paid leftOrder rightOrder rfl paidRight
    (cap.face_edge_indices_eq boundary) values original located (.inl shared)

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
