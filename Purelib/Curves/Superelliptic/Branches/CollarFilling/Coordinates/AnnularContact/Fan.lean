module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions.Indices
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.Images
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Edges
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.Rat.Fraction

/-! The native signed radial sides of successive annular fan faces. -/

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

/-- The original successive fan triangles have reversed radial sides after the same vertex map. -/
private theorem row_fan_seam {count interior vertexCount : Nat} {positive : 0 < count}
    (rows : CyclicOuterRefinement positive interior) (index : Fin count) (fan : Fin interior)
    (labels : Fin (IndexedQuadrilaterals.refinedVertexCount count interior) → Fin vertexCount) :
    let first := VertexSewing.OrientedTriangle.map labels
      (rows.mesh.faces (Fin.Family.encode count (fun _ => interior + 2) ⟨index, fan.castSucc.castSucc⟩))
    let last := VertexSewing.OrientedTriangle.map labels
      (rows.mesh.faces (Fin.Family.encode count (fun _ => interior + 2) ⟨index, fan.succ.castSucc⟩))
    (⟨last.third, last.first⟩ : Stokes.OrientedEdge vertexCount) =
      (⟨first.second, first.third⟩ : Stokes.OrientedEdge vertexCount).reverse := by
  intro first last
  have firstFront : fan.castSucc.castSucc.val < interior + 1 := Nat.lt_succ_of_lt fan.isLt
  have lastFront : fan.succ.castSucc.val < interior + 1 := Nat.succ_lt_succ fan.isLt
  have before : fan.castSucc.castSucc.val < interior := fan.isLt
  have nonzero : fan.succ.castSucc.val ≠ 0 := Nat.succ_ne_zero fan.val
  let read (face : Fin (interior + 2)) := (rows.mesh_encoded_face index face).trans
    (CyclicOuterRefinement.row_face_read (rows.row index) face)
  dsimp only [first, last]
  rw [read fan.castSucc.castSucc, read fan.succ.castSucc, dite_eq_left firstFront,
    dite_eq_left lastFront, dite_eq_left before, dite_eq_right nonzero]
  rfl

set_option cleanup.letToHave false in
/-- Closed statement that successive original fan faces meet with reversed radial sides in the same labelled cap. -/
@[expose] public def fan_seam_oppositeStatement : Prop :=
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
    (index : Fin G.collar.count) (fan : Fin cap.interior),
    (cap.indexed.faces (cap.annularIndex index fan.succ.castSucc)).edge 2 =
      ((cap.indexed.faces (cap.annularIndex index fan.castSucc.castSucc)).edge 1).reverse

set_option cleanup.letToHave false in
/-- Successive original fan faces meet with reversed radial sides in the same labelled cap.

The earlier fan uses its second-to-third side, and the following fan
uses its third-to-first side. The original source indices and mapped
corner labels are the ones retained by the cap construction.
-/
public theorem fan_seam_opposite : fan_seam_oppositeStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing fineVertices _cycle _start _requested _overlaps _fineIdentified _blockCount
    _blockSizes blockTotal _blockTotal_eq _block _G _blockSize_eq cap index fan
  let rows := cap.subdivisionTail.fillingTail.rows
  let firstSide (face : Stokes.OrientedTriangle (fineVertices.count + blockTotal)) :
      Stokes.OrientedEdge (fineVertices.count + blockTotal) := ⟨face.second, face.third⟩
  let lastSide (face : Stokes.OrientedTriangle (fineVertices.count + blockTotal)) :
      Stokes.OrientedEdge (fineVertices.count + blockTotal) := ⟨face.third, face.first⟩
  have firstRead := congrArg firstSide (PreparedCapAt.indexed_annular_face cap index fan.castSucc.castSucc)
  have lastRead := congrArg lastSide (PreparedCapAt.indexed_annular_face cap index fan.succ.castSucc)
  exact lastRead.trans
    ((row_fan_seam rows index fan cap.labels).trans (congrArg Stokes.OrientedEdge.reverse firstRead).symm)

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
