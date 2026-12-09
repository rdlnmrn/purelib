module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions.Indices
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.Images
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Edges
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.Rat.Fraction

/-! The native signed source occurrences of the original annular row diagonal. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.IndexedQuadrilaterals (CyclicOuterRefinement)
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)
open PuncturedFaces

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

/-- The original annular row has reversed diagonal sides after the same vertex map. -/
private theorem row_diagonal {count interior vertexCount : Nat} {positive : 0 < count}
    (rows : CyclicOuterRefinement positive interior) (index : Fin count)
    (labels : Fin (IndexedQuadrilaterals.refinedVertexCount count interior) → Fin vertexCount) :
    let fan := (⟨0, Nat.succ_pos interior⟩ : Fin (interior + 1)).castSucc
    let final := Fin.last (interior + 1)
    let first := VertexSewing.OrientedTriangle.map labels
      (rows.mesh.faces (Fin.Family.encode count (fun _ => interior + 2) ⟨index, fan⟩))
    let last := VertexSewing.OrientedTriangle.map labels
      (rows.mesh.faces (Fin.Family.encode count (fun _ => interior + 2) ⟨index, final⟩))
    (⟨last.first, last.second⟩ : Stokes.OrientedEdge vertexCount) =
      (⟨first.third, first.first⟩ : Stokes.OrientedEdge vertexCount).reverse := by
  intro fan final first last
  have before : fan.val < interior + 1 := Nat.succ_pos interior
  have zero : fan.val = 0 := rfl
  have terminal : ¬final.val < interior + 1 := Nat.lt_irrefl (interior + 1)
  let read (face : Fin (interior + 2)) := (rows.mesh_encoded_face index face).trans
    (CyclicOuterRefinement.row_face_read (rows.row index) face)
  dsimp only [first, last]
  rw [read fan, read final, dite_eq_left before, dite_eq_right terminal, dite_eq_left zero]
  rfl

set_option cleanup.letToHave false in
/-- Closed statement that the original first fan and second face meet oppositely on their shared diagonal. -/
@[expose] public def diagonal_oppositeStatement : Prop :=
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
    {requested : Fraction.Rational} {overlaps : BranchOverlaps cycle start}
    {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
    {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin G.collar.count),
    let fan := (⟨0, Nat.succ_pos cap.interior⟩ : Fin (cap.interior + 1)).castSucc
    let final := Fin.last (cap.interior + 1)
    (cap.indexed.faces (cap.annularIndex index final)).edge 0 =
      ((cap.indexed.faces (cap.annularIndex index fan)).edge 2).reverse

set_option cleanup.letToHave false in
/-- The original first fan and second face form a signed native contact on their shared diagonal.

The corner order is third to first on the fan and first to second on
the unchanged face. Both original source indices and their opposing
directed sides remain in the final labelled cap triangulation.
-/
public theorem diagonal_opposite : diagonal_oppositeStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing fineVertices _cycle _start _requested _overlaps _fineIdentified _blockCount
    _blockSizes blockTotal _blockTotal_eq _block _G _blockSize_eq cap index fan final
  let rows := cap.subdivisionTail.fillingTail.rows
  let firstSide (face : Stokes.OrientedTriangle (fineVertices.count + blockTotal)) :
      Stokes.OrientedEdge (fineVertices.count + blockTotal) := ⟨face.third, face.first⟩
  let lastSide (face : Stokes.OrientedTriangle (fineVertices.count + blockTotal)) :
      Stokes.OrientedEdge (fineVertices.count + blockTotal) := ⟨face.first, face.second⟩
  have firstRead := congrArg firstSide (PreparedCapAt.indexed_annular_face cap index fan)
  have lastRead := congrArg lastSide (PreparedCapAt.indexed_annular_face cap index final)
  exact lastRead.trans
    ((row_diagonal rows index cap.labels).trans (congrArg Stokes.OrientedEdge.reverse firstRead).symm)

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
