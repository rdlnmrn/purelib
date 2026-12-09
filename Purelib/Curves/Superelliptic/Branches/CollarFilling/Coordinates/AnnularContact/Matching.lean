module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularContact.SidePosition
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularContact.InsideRow
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularContact.Row
public import Purelib.Topology.Surface.Sewing.PrimitiveSewing
public import Purelib.Topology.Polygon.Stokes
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularContactInnerBoundary.Matching
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularContact.InnerBoundary
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularContact.OuterBoundary
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.DirectedSides.Injectivity
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides.SharedSource

/-! # Match original annular sides to their retained contacts -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicOuterRefinement (SidePosition)
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceContact SourceEdge)
open PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle)
open Framed (ChartDomains)
open PuncturedFaces

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

/-- A source with no original opposite side cannot belong to a positive contact. -/
private theorem absent_of_outer {vertices count : Nat} {native : Fin count → OrientedTriangle vertices}
    (actual : SourceContact native)
    (leftOrder : actual.left.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.left.first)
    (rightOrder : actual.right.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.right.first)
    (source : SourceEdge count)
    (forbidden : ∀ other side, (native other).edge side ≠ ((native source.source).edge source.first).reverse)
    (located : actual.left = source ∨ actual.right = source) : False := by
  have first := actual.left.project_eq_edge (faces := native) leftOrder
  have last := actual.right.project_eq_edge (faces := native) rightOrder
  cases located with
  | inl same =>
    cases same
    exact forbidden actual.right.source actual.right.first
      (last.symm.trans (actual.opposite.trans (congrArg OrientedEdge.reverse first)))
  | inr same =>
    cases same
    have opposite := ((congrArg OrientedEdge.reverse actual.opposite).trans
      (actual.left.project native).reverse_reverse).symm
    exact forbidden actual.left.source actual.left.first
      (first.symm.trans (opposite.trans (congrArg OrientedEdge.reverse last)))

/-- Zero-telescope dispatch identifying an annular side's mismatch across all eight positions. -/
private theorem annularSide_mismatch_dispatch {vertices count rows interior : Nat}
    {native : Fin count → OrientedTriangle vertices}
    (actual : SourceContact native)
    (leftOrder : actual.left.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.left.first)
    (rightOrder : actual.right.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.right.first)
    (unique : ∀ (first last : Fin count) (firstSide lastSide : Fin 3),
      (native first).edge firstSide = (native last).edge lastSide →
      first = last ∧ firstSide = lastSide)
    (values : Fin count → PrimitiveValues 3)
    (sideSource : SidePosition rows interior → SourceEdge count)
    (innerC rowC diagC : Fin rows → SourceContact native)
    (fanC : Fin rows → Fin interior → SourceContact native)
    (onOuter : ∀ r f other side,
      (native other).edge side ≠
        ((native (sideSource (.outerBoundary r f)).source).edge (sideSource (.outerBoundary r f)).first).reverse)
    (onInner : ∀ r,
      (actual.left = sideSource (.innerBoundary r) ∨ actual.right = sideSource (.innerBoundary r)) →
      actual.mismatch values = (innerC r).mismatch values)
    (rowCyclic : ∀ r, (rowC r).left.last = cyclicSuccessor (Nat.zero_lt_succ 2) (rowC r).left.first ∧
      (rowC r).right.last = cyclicSuccessor (Nat.zero_lt_succ 2) (rowC r).right.first)
    (rowEq : ∀ r, (rowC r).left = sideSource (.rowExit r) ∧ (rowC r).right = sideSource (.rowEntry r))
    (fanCyclic : ∀ r f, (fanC r f).left.last = cyclicSuccessor (Nat.zero_lt_succ 2) (fanC r f).left.first ∧
      (fanC r f).right.last = cyclicSuccessor (Nat.zero_lt_succ 2) (fanC r f).right.first)
    (fanEq : ∀ r f, (fanC r f).left = sideSource (.fanExit r f) ∧ (fanC r f).right = sideSource (.fanEntry r f))
    (diagCyclic : ∀ r, (diagC r).left.last = cyclicSuccessor (Nat.zero_lt_succ 2) (diagC r).left.first ∧
      (diagC r).right.last = cyclicSuccessor (Nat.zero_lt_succ 2) (diagC r).right.first)
    (diagEq : ∀ r, (diagC r).left = sideSource (.diagonalFan r) ∧
      (diagC r).right = sideSource (.diagonalSecond r))
    (position : SidePosition rows interior)
    (located : actual.left = sideSource position ∨ actual.right = sideSource position) :
    SidePosition.rec (motive := fun _ => Prop)
      (fun _ _ => False)
      (fun r => actual.mismatch values = (innerC r).mismatch values)
      (fun r => actual.mismatch values = (rowC r).mismatch values)
      (fun r => actual.mismatch values = (rowC r).mismatch values)
      (fun r f => actual.mismatch values = (fanC r f).mismatch values)
      (fun r f => actual.mismatch values = (fanC r f).mismatch values)
      (fun r => actual.mismatch values = (diagC r).mismatch values)
      (fun r => actual.mismatch values = (diagC r).mismatch values)
      position := by
  cases position with
  | outerBoundary r f =>
    exact absent_of_outer actual leftOrder rightOrder (sideSource (.outerBoundary r f)) (onOuter r f) located
  | innerBoundary r =>
    exact onInner r located
  | rowExit r =>
    exact actual.mismatch_eq_of_shared_source (rowC r) leftOrder rightOrder
      (rowCyclic r).1 (rowCyclic r).2 unique values (sideSource (.rowExit r)) located (.inl (rowEq r).1)
  | rowEntry r =>
    exact actual.mismatch_eq_of_shared_source (rowC r) leftOrder rightOrder
      (rowCyclic r).1 (rowCyclic r).2 unique values (sideSource (.rowEntry r)) located (.inr (rowEq r).2)
  | fanExit r f =>
    exact actual.mismatch_eq_of_shared_source (fanC r f) leftOrder rightOrder
      (fanCyclic r f).1 (fanCyclic r f).2 unique values (sideSource (.fanExit r f)) located (.inl (fanEq r f).1)
  | fanEntry r f =>
    exact actual.mismatch_eq_of_shared_source (fanC r f) leftOrder rightOrder
      (fanCyclic r f).1 (fanCyclic r f).2 unique values (sideSource (.fanEntry r f)) located (.inr (fanEq r f).2)
  | diagonalFan r =>
    exact actual.mismatch_eq_of_shared_source (diagC r) leftOrder rightOrder
      (diagCyclic r).1 (diagCyclic r).2 unique values (sideSource (.diagonalFan r)) located (.inl (diagEq r).1)
  | diagonalSecond r =>
    exact actual.mismatch_eq_of_shared_source (diagC r) leftOrder rightOrder
      (diagCyclic r).1 (diagCyclic r).2 unique values (sideSource (.diagonalSecond r)) located (.inr (diagEq r).2)

attribute [local irreducible]
  PreparedCapAt.triangles PreparedCapAt.indexed
  PreparedCapAt.interior PreparedCapAt.annularIndex PreparedCapAt.innerBoundaryContact
  SourceContact.mismatch

set_option cleanup.letToHave false in
/-- Closed statement identifying a retained annular side's mismatch with its original native pair. -/
@[expose] public def AnnularSideMismatchEqStatement : Prop :=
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
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq),
    fineExteriors.HoleBoundary neighbors hole →
    ∀ (positive : 0 < G.collar.count)
      (actual : SourceContact cap.indexed.faces.get),
      actual.left.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.left.first →
      actual.right.last = cyclicSuccessor (Nat.zero_lt_succ 2) actual.right.first →
      ∀ (values : Fin cap.triangles.length → PrimitiveValues 3)
        (position : SidePosition G.collar.count cap.interior),
        (actual.left = annularSideSource G cap positive position ∨
          actual.right = annularSideSource G cap positive position) →
        SidePosition.rec (motive := fun _ => Prop)
          (fun _ _ => False)
          (fun row =>
            let index := Fin.cast G.collar.count_eq row
            let owner := prepareInnerBoundarySource G cap index
            actual.mismatch values = (innerBoundaryContact G cap index owner).mismatch values)
          (fun row => actual.mismatch values = (rowContact G cap row).mismatch values)
          (fun row => actual.mismatch values = (rowContact G cap row).mismatch values)
          (fun row fan => actual.mismatch values = (fanContact G cap row fan).mismatch values)
          (fun row fan => actual.mismatch values = (fanContact G cap row fan).mismatch values)
          (fun row => actual.mismatch values = (diagonalContact G cap row).mismatch values)
          (fun row => actual.mismatch values = (diagonalContact G cap row).mismatch values)
          position

set_option cleanup.letToHave false in
/-- A retained annular side identifies the mismatch of its original native pair.

The supplied side may be either side of the actual positive contact.
The two possible boundary locations are distinguished. An outer side
has no opposite in this cap, and an inner side uses the original filling
host. The other positions recover the original spoke, fan or diagonal
pair.
-/
public theorem annularSide_mismatch_eq : AnnularSideMismatchEqStatement :=
  fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _}
    G {_} cap fineBoundary positive actual actualLeft actualRight values position located =>
    annularSide_mismatch_dispatch actual actualLeft actualRight
      (cap.face_edge_indices_eq fineBoundary) values (annularSideSource G cap positive)
      (fun row =>
        let index := Fin.cast G.collar.count_eq row
        innerBoundaryContact G cap index (prepareInnerBoundarySource G cap index))
      (rowContact G cap) (diagonalContact G cap) (fanContact G cap)
      (cap.annular_outer_ne_reverse fineBoundary)
      (fun row loc =>
        let index := Fin.cast G.collar.count_eq row
        innerBoundaryContact_mismatch_eq G cap fineBoundary positive row
          (prepareInnerBoundarySource G cap index) actual actualLeft actualRight values loc)
      (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩)
      (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)
      (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩)
      position located

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
