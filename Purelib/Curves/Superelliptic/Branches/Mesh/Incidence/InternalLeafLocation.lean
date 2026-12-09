module

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.Faces
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.DirectedSides
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation.DirectedSides
import Purelib.RootIsolation.Power.MeshCoords.LeafContacts
import Purelib.RootIsolation.Power.MeshCoords.LeafContacts.Rows

import Purelib.Geometry.Rational.Box.Gaussian.Corners

-- perimeter_key reduces the opaque IndexedQuadrilateral.faceCorner table.
import Purelib.Topology.Mesh.IndexedQuadrilaterals

/-! # Locate a positive adjacency in the original dyadic leaf contacts -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Polygon.Stokes (OrientedEdge)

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

/-- A native leaf perimeter position gives the original ordered coordinate key. -/
private theorem perimeter_key (box : Box) (side : Fin 4) :
    PreparedBoxTriangulation.directedSide box (Mesh.Coordinates.sideHalf side)
      (Mesh.Coordinates.sideCorners side false).1 = (Corners.sideStart box side, Corners.sideFinish box side) := by
  dsimp only [PreparedBoxTriangulation.directedSide,
    Purelib.Topology.Mesh.IndexedQuadrilaterals.IndexedQuadrilateral.faceCorner]
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible)))) side <;> rfl

/-- An original perimeter key is a counterclockwise side of its own box. -/
private theorem perimeter_side (box : Box) (side : Fin 4) :
    PreparedBoxBoundary.Side box (Corners.sideStart box side, Corners.sideFinish box side) := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible)))) side
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))

/-- Two opposite edges between distinct leaves of one cell use a retained internal dyadic pair.

Both sides decode to original perimeter positions. The axis and order
of the original outer side word exclude its use by the opposite side
of a contained leaf. The selected retained pair keeps its original
location and direction.
-/
public theorem internalLeaf_sourceLocation (assembly : Incidence meshes)
    (coordinates : Refinement.Coordinates refined) (internal : coordinates.InternalContacts)
    (cell : Fin faces.regulars.length) (firstLeaf lastLeaf : Fin (coordinates.get cell).count)
    (distinct : firstLeaf ≠ lastLeaf)
    (firstSheet lastSheet : Fin degree.value) (firstHalf lastHalf : Fin 2) (firstSide lastSide : Fin 3) :
    let native := fun leaf sheet half => assembly.encode cell
      (Mesh.Coordinates.encode (refined.mesh cell) (coordinates.get cell) ⟨leaf, sheet, half⟩)
    (assembly.triangulation.faces (native lastLeaf lastSheet lastHalf)).edge lastSide =
      ((assembly.triangulation.faces (native firstLeaf firstSheet firstHalf)).edge firstSide).reverse →
    ∃ (side : Fin 4) (index : Fin (internal.get cell).geometry.pairs.length),
      Mesh.Coordinates.sideHalf side = firstHalf ∧ (Mesh.Coordinates.sideCorners side false).1 = firstSide ∧
        let paid := ((internal.get cell).get index).2
        (paid.firstLocation.1 = firstLeaf ∧ paid.firstLocation.2.val = side) ∨
          (paid.lastLocation.1 = firstLeaf ∧ paid.lastLocation.2.val = side) := by
  intro native opposite
  let firstEdge := (assembly.triangulation.faces (native firstLeaf firstSheet firstHalf)).edge firstSide
  let lastEdge := (assembly.triangulation.faces (native lastLeaf lastSheet lastHalf)).edge lastSide
  let key (edge : OrientedEdge vertices.count) := (vertices.coordinate edge.start, vertices.coordinate edge.finish)
  let localCoordinates := coordinates.get cell
  let mesh := refined.mesh cell
  let moves := refined.moves cell
  let contacts := internal.get cell
  let firstBox := (Mesh.Coordinates.leaf mesh localCoordinates firstLeaf).1
  let lastBox := (Mesh.Coordinates.leaf mesh localCoordinates lastLeaf).1
  have reverse : firstEdge = lastEdge.reverse :=
    ((congrArg OrientedEdge.reverse opposite).trans firstEdge.reverse_reverse).symm
  obtain ⟨side, startHalf, startSide⟩ :=
    assembly.opposite_leaf_perimeter coordinates cell firstLeaf lastLeaf distinct
      firstSheet lastSheet firstHalf lastHalf firstSide lastSide reverse
  obtain ⟨other, finishHalf, finishSide⟩ :=
    assembly.opposite_leaf_perimeter coordinates cell lastLeaf firstLeaf (fun same => distinct same.symm)
      lastSheet firstSheet lastHalf firstHalf lastSide firstSide opposite
  obtain ⟨code, codeRow⟩ := contacts.geometryRow_surjective firstLeaf
  let occurrence := localCoordinates.leafSideAt moves contacts.geometry (code, side)
  have position := contacts.geometrySide_position (code, side)
  have row : occurrence.row = firstLeaf := position.1.trans codeRow
  have sideRead : occurrence.side = side := position.2
  have occurrenceKey : occurrence.entry.key =
      (Corners.sideStart firstBox.val side, Corners.sideFinish firstBox.val side) :=
    occurrence.key_eq.trans (congrArg₂ (fun slot border =>
      let box := (Mesh.Coordinates.leaf mesh localCoordinates slot).1.val
      (Corners.sideStart box border, Corners.sideFinish box border)) row sideRead)
  have firstKey : key firstEdge = occurrence.entry.key :=
    (assembly.leaf_edge_coordinates coordinates cell firstLeaf firstSheet firstHalf firstSide).trans
      ((congrArg₂ (PreparedBoxTriangulation.directedSide firstBox.val) startHalf.symm startSide.symm).trans
        ((perimeter_key firstBox.val side).trans occurrenceKey.symm))
  have lastKey : key lastEdge = (Corners.sideStart lastBox.val other, Corners.sideFinish lastBox.val other) :=
    (assembly.leaf_edge_coordinates coordinates cell lastLeaf lastSheet lastHalf lastSide).trans
      ((congrArg₂ (PreparedBoxTriangulation.directedSide lastBox.val) finishHalf.symm finishSide.symm).trans
        (perimeter_key lastBox.val other))
  have reversedKey : occurrence.entry.key.swap = key lastEdge :=
    (congrArg Prod.swap firstKey).symm.trans (congrArg key opposite).symm
  have reversedSide : PreparedBoxBoundary.Side lastBox.val occurrence.entry.key.swap :=
    Eq.mpr (congrArg (PreparedBoxBoundary.Side lastBox.val) (reversedKey.trans lastKey))
      (perimeter_side lastBox.val other)
  rcases contacts.covered (code, side) with ⟨outer, member, border⟩ | ⟨index, earlier | later⟩
  · have proper := PreparedBoxPartitions.cells_proper _ (faces.regularAt cell).cell.box_proper lastBox.property
    have refines := PreparedBoxPartitions.cells_refine _ _ lastBox.property
    let read (border : Fin 4) := (localCoordinates.leafSideAt moves contacts.geometry (code, border)).entry.key
    have same := congrArg read border
    have wrong := Eq.mp (congrArg (PreparedBoxBoundary.Side lastBox.val) (congrArg Prod.swap same)) reversedSide
    exact (localCoordinates.leafSide_outer_not_reverse moves contacts.geometry contacts.1.property
      outer code member proper refines wrong).elim
  · let paid := (contacts.get index).2
    have loc := paid.firstLocation_position
    exact ⟨side, index, startHalf, startSide, .inl
      ⟨loc.1.trans ((congrArg Mesh.Coordinates.LeafSide.row earlier).symm.trans row),
        loc.2.trans ((congrArg Mesh.Coordinates.LeafSide.side earlier).symm.trans sideRead)⟩⟩
  · let paid := (contacts.get index).2
    have loc := paid.lastLocation_position
    exact ⟨side, index, startHalf, startSide, .inr
      ⟨loc.1.trans ((congrArg Mesh.Coordinates.LeafSide.row later).symm.trans row),
        loc.2.trans ((congrArg Mesh.Coordinates.LeafSide.side later).symm.trans sideRead)⟩⟩

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
