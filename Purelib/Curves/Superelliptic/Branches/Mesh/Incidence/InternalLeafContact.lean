module

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts
public import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.InternalLeafDual
import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges.Side.Incoming
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.InternalLeafLocation
import Purelib.RootIsolation.Power.MeshCoords.LeafContacts.Rows
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides

/-! # Original paid sources of distinct-leaf ordinary adjacencies -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge)

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence

variable {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

/-- The actual signed incoming clock at a positive side recovers the original given face edge. -/
private theorem leafSource_project (assembly : Incidence meshes) (coordinates : Refinement.Coordinates refined)
    (cell : Fin faces.regulars.length) (leaf : Fin (coordinates.get cell).count) (sheet : Fin degree.value)
    (half : Fin 2) (side : Fin 3) {entry : Mesh.EdgeBank.Entry (refined.mesh cell).vertices}
    (location : Mesh.Coordinates.EntryLocation (coordinates.get cell) entry) (reversed : Bool)
    (positive : reversed = false) (row : location.1 = leaf)
    (halfRead : Mesh.Coordinates.sideHalf location.2.val = half)
    (sideRead : (Mesh.Coordinates.sideCorners location.2.val false).1 = side) :
    let incoming := Mesh.Coordinates.sideIncoming (refined.moves cell) (coordinates.get cell)
      location.1 location.2.val entry reversed sheet
    let source := Refinement.Coordinates.sourceOfSide coordinates assembly cell location reversed incoming
    source.project assembly.triangulation.faces =
      (assembly.triangulation.faces (assembly.encode cell
        (Mesh.Coordinates.encode (refined.mesh cell) (coordinates.get cell) ⟨leaf, sheet, half⟩))).edge side := by
  let incoming := Mesh.Coordinates.sideIncoming (refined.moves cell) (coordinates.get cell)
    location.1 location.2.val entry reversed sheet
  let source := Refinement.Coordinates.sourceOfSide coordinates assembly cell location reversed incoming
  let sourceIndex (row : Fin (coordinates.get cell).count) (half : Fin 2) := assembly.encode cell
    (Mesh.Coordinates.encode (refined.mesh cell) (coordinates.get cell) ⟨row, sheet, half⟩)
  let sourceSide (direction : Bool) := (Mesh.Coordinates.sideCorners location.2.val direction).1
  have read := Refinement.Coordinates.sourceOfSide_at_leaf_sheet coordinates assembly cell location reversed sheet
  have index : source.source = sourceIndex leaf half :=
    (congrArg SourceEdge.source read).trans (congrArg₂ sourceIndex row halfRead)
  have first : source.first = side :=
    (congrArg SourceEdge.first read).trans ((congrArg sourceSide positive).trans sideRead)
  have cyclic := Refinement.Coordinates.sourceOfSide_cyclic coordinates assembly cell location reversed incoming
    positive
  exact (source.project_eq_edge cyclic).trans (congrArg₂
    (fun face side => (assembly.triangulation.faces face).edge side) index first)

/-- A native adjacency between two distinct leaves is read at one actual paid internal contact.

The original leaf and perimeter side select the saved pair. Its signed
sheet inverse reads the first supplied edge from whichever side of that
pair has the required direction.
-/
public theorem internalLeaf_sourceContact_indexed (assembly : Incidence meshes)
    (coordinates : Refinement.Coordinates refined) (internal : coordinates.InternalContacts)
    (cell : Fin faces.regulars.length) (firstLeaf lastLeaf : Fin (coordinates.get cell).count)
    (distinct : firstLeaf ≠ lastLeaf)
    (firstSheet lastSheet : Fin degree.value) (firstHalf lastHalf : Fin 2) (firstSide lastSide : Fin 3) :
    let native := fun leaf sheet half => assembly.encode cell
      (Mesh.Coordinates.encode (refined.mesh cell) (coordinates.get cell) ⟨leaf, sheet, half⟩)
    let edge := (assembly.triangulation.faces (native firstLeaf firstSheet firstHalf)).edge firstSide
    (assembly.triangulation.faces (native lastLeaf lastSheet lastHalf)).edge lastSide = edge.reverse →
    ∃ (index : Fin (internal.get cell).geometry.pairs.length) (sheet : Fin degree.value),
      let paid := assembly.internalLeafSourceContact coordinates cell ((internal.get cell).get index).2 sheet
      edge = paid.left.project assembly.triangulation.faces ∨
        edge = paid.right.project assembly.triangulation.faces := by
  intro native edge opposite
  obtain ⟨side, index, halfRead, sideRead, located⟩ := assembly.internalLeaf_sourceLocation coordinates internal cell
    firstLeaf lastLeaf distinct firstSheet lastSheet firstHalf lastHalf firstSide lastSide opposite
  let paid := ((internal.get cell).get index).2
  rcases located with ⟨row, border⟩ | ⟨row, border⟩
  · let sheet := Mesh.Coordinates.sideIncoming (refined.moves cell) (coordinates.get cell)
      paid.firstLocation.1 paid.firstLocation.2.val paid.seam.first.1 paid.seam.first.2.val firstSheet
    have original := leafSource_project assembly coordinates cell firstLeaf firstSheet firstHalf firstSide
      paid.firstLocation paid.seam.first.2.val paid.firstReversed_eq row
      ((congrArg Mesh.Coordinates.sideHalf border).trans halfRead)
      ((congrArg (fun position => (Mesh.Coordinates.sideCorners position false).1) border).trans sideRead)
    have read := congrArg (fun source : SourceEdge assembly.count => source.project assembly.triangulation.faces)
      (assembly.internalLeafSourceContact_left coordinates cell paid sheet)
    exact ⟨index, sheet, .inl (read.trans original).symm⟩
  · let incoming := Mesh.Coordinates.sideIncoming (refined.moves cell) (coordinates.get cell)
      paid.lastLocation.1 paid.lastLocation.2.val paid.seam.last.1 paid.seam.last.2.val firstSheet
    obtain ⟨sheet, sheetRead⟩ := paid.seam.lastSheet_surjective incoming
    have original := leafSource_project assembly coordinates cell firstLeaf firstSheet firstHalf firstSide
      paid.lastLocation paid.seam.last.2.val paid.lastReversed_eq row
      ((congrArg Mesh.Coordinates.sideHalf border).trans halfRead)
      ((congrArg (fun position => (Mesh.Coordinates.sideCorners position false).1) border).trans sideRead)
    let project (sheet : Fin degree.value) :=
      (Refinement.Coordinates.sourceOfSide coordinates assembly cell paid.lastLocation
        paid.seam.last.2.val sheet).project assembly.triangulation.faces
    have read := congrArg (fun source : SourceEdge assembly.count => source.project assembly.triangulation.faces)
      (assembly.internalLeafSourceContact_right coordinates cell paid sheet)
    exact ⟨index, sheet, .inr (read.trans ((congrArg project sheetRead).trans original)).symm⟩

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
