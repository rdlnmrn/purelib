module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.Images
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Edges
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.Rat.Fraction
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Data.Fin.Cyclic.Successor

/-! The original signed fan and diagonal contacts inside one annular row. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.IndexedQuadrilaterals (CyclicOuterRefinement)
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceContact)
open Framed (ChartDomains)
open PuncturedFaces

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

/-- Two successive fan faces share the same reversed radial side in their retained row. -/
private theorem fan_radial_opposite {count interior vertexCount : Nat} {positive : 0 < count}
    (rows : CyclicOuterRefinement positive interior) (index : Fin count) (fan : Fin interior)
    (labels : Fin (IndexedQuadrilaterals.refinedVertexCount count interior) → Fin vertexCount) :
    let first := VertexSewing.OrientedTriangle.map labels
      (rows.mesh.faces (Fin.Family.encode count (fun _ => interior + 2) ⟨index, fan.castSucc.castSucc⟩))
    let last := VertexSewing.OrientedTriangle.map labels
      (rows.mesh.faces (Fin.Family.encode count (fun _ => interior + 2) ⟨index, fan.succ.castSucc⟩))
    (⟨last.third, last.first⟩ : Stokes.OrientedEdge vertexCount) =
      (⟨first.second, first.third⟩ : Stokes.OrientedEdge vertexCount).reverse := by
  intro first last
  have firstFront : (fan.castSucc.castSucc : Fin (interior + 2)).val < interior + 1 :=
    Nat.lt_trans fan.isLt (Nat.lt_succ_self interior)
  have lastFront : (fan.succ.castSucc : Fin (interior + 2)).val < interior + 1 := Nat.succ_lt_succ fan.isLt
  have firstContinues : (fan.castSucc.castSucc : Fin (interior + 2)).val < interior := fan.isLt
  have notFirst : (fan.succ.castSucc : Fin (interior + 2)).val ≠ 0 := Nat.succ_ne_zero _
  let read (face : Fin (interior + 2)) :=
    (rows.mesh_encoded_face index face).trans (CyclicOuterRefinement.row_face_read (rows.row index) face)
  dsimp only [first, last]
  rw [read fan.castSucc.castSucc, read fan.succ.castSucc, dite_eq_left firstFront, dite_eq_left lastFront]
  rw [dite_eq_left firstContinues, dite_eq_right notFirst]; rfl

/-- The first fan and the unchanged second triangle share the original reversed diagonal. -/
private theorem diagonal_opposite {count interior vertexCount : Nat} {positive : 0 < count}
    (rows : CyclicOuterRefinement positive interior) (index : Fin count)
    (labels : Fin (IndexedQuadrilaterals.refinedVertexCount count interior) → Fin vertexCount) :
    let fan := (⟨0, Nat.succ_pos interior⟩ : Fin (interior + 1)).castSucc
    let second := Fin.last (interior + 1)
    let first := VertexSewing.OrientedTriangle.map labels
      (rows.mesh.faces (Fin.Family.encode count (fun _ => interior + 2) ⟨index, fan⟩))
    let last := VertexSewing.OrientedTriangle.map labels
      (rows.mesh.faces (Fin.Family.encode count (fun _ => interior + 2) ⟨index, second⟩))
    (⟨last.first, last.second⟩ : Stokes.OrientedEdge vertexCount) =
      (⟨first.third, first.first⟩ : Stokes.OrientedEdge vertexCount).reverse := by
  intro fan second first last
  have secondFace : ¬ (Fin.last (interior + 1)).val < interior + 1 := Nat.lt_irrefl _
  let read (face : Fin (interior + 2)) :=
    (rows.mesh_encoded_face index face).trans (CyclicOuterRefinement.row_face_read (rows.row index) face)
  have front : fan.val < interior + 1 := Nat.succ_pos interior
  have zero : fan.val = 0 := rfl
  dsimp only [first, last]
  rw [read fan, read second, dite_eq_left front, dite_eq_right secondFace, dite_eq_left zero]; rfl

variable
    {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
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
    {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
    {square : Purelib.Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)

set_option cleanup.letToHave false in
/-- The earlier annular fan and its next fan retain both original sides of their radial contact. -/
@[expose] public def fanContact
    (index : Fin G.collar.count) (fan : Fin cap.interior) :
    SourceContact cap.indexed.faces :=
  let first := fan.castSucc.castSucc
  let last := fan.succ.castSucc
  ⟨⟨cap.annularIndex index first, 1, 2⟩, ⟨cap.annularIndex index last, 2, 0⟩, by
    let rows := cap.subdivisionTail.fillingTail.rows
    let firstSide (face : Stokes.OrientedTriangle (fineVertices.count + blockTotal)) :
        Stokes.OrientedEdge (fineVertices.count + blockTotal) := ⟨face.second, face.third⟩
    let lastSide (face : Stokes.OrientedTriangle (fineVertices.count + blockTotal)) :
        Stokes.OrientedEdge (fineVertices.count + blockTotal) := ⟨face.third, face.first⟩
    have firstRead := congrArg firstSide (indexed_annular_face cap index first)
    have lastRead := congrArg lastSide (indexed_annular_face cap index last)
    exact lastRead.trans ((fan_radial_opposite rows index fan cap.labels).trans
      (congrArg Stokes.OrientedEdge.reverse firstRead).symm)⟩

set_option cleanup.letToHave false in
/-- The original first fan and the unchanged second triangle retain both signed diagonal occurrences. -/
@[expose] public def diagonalContact
    (index : Fin G.collar.count) : SourceContact cap.indexed.faces :=
  let first := (⟨0, Nat.succ_pos cap.interior⟩ : Fin (cap.interior + 1)).castSucc
  let last := Fin.last (cap.interior + 1)
  ⟨⟨cap.annularIndex index first, 2, 0⟩, ⟨cap.annularIndex index last, 0, 1⟩, by
    let rows := cap.subdivisionTail.fillingTail.rows
    let firstSide (face : Stokes.OrientedTriangle (fineVertices.count + blockTotal)) :
        Stokes.OrientedEdge (fineVertices.count + blockTotal) := ⟨face.third, face.first⟩
    let lastSide (face : Stokes.OrientedTriangle (fineVertices.count + blockTotal)) :
        Stokes.OrientedEdge (fineVertices.count + blockTotal) := ⟨face.first, face.second⟩
    have firstRead := congrArg firstSide (indexed_annular_face cap index first)
    have lastRead := congrArg lastSide (indexed_annular_face cap index last)
    exact lastRead.trans ((diagonal_opposite rows index cap.labels).trans
      (congrArg Stokes.OrientedEdge.reverse firstRead).symm)⟩

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
