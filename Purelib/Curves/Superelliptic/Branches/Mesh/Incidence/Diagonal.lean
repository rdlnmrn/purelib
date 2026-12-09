module

public import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.DirectedSides
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.Hosts
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Faces.DirectedSides
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides
import Purelib.Data.Fin.Cyclic.Successor

/-! # Original opposite diagonal sides on a leaf of the ordinary incidence -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.List
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceContact SourceEdge)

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

/-- Opposite directed sides on one original ordinary leaf are its two native diagonal directions.

The original common vertex map is injective on this cell. The saved
local face decoder and the original root transport recover the shared
incoming sheet and both original diagonal positions.
-/
public theorem leaf_opposite_diagonal (assembly : Incidence meshes) (coordinates : Refinement.Coordinates refined)
    (cell : Fin faces.regulars.length) (leaf : Fin (coordinates.get cell).count)
    (firstSheet lastSheet : Fin degree.value) (firstHalf lastHalf : Fin 2) (firstSide lastSide : Fin 3) :
    let index := fun (sheet : Fin degree.value) (half : Fin 2) =>
      assembly.encode cell (Mesh.Coordinates.encode (refined.mesh cell) (coordinates.get cell) ⟨leaf, sheet, half⟩)
    (assembly.triangulation.faces (index firstSheet firstHalf)).edge firstSide =
      ((assembly.triangulation.faces (index lastSheet lastHalf)).edge lastSide).reverse →
    firstSheet = lastSheet ∧
      ((firstHalf = 0 ∧ firstSide = 2 ∧ lastHalf = 1 ∧ lastSide = 0) ∨
        (firstHalf = 1 ∧ firstSide = 0 ∧ lastHalf = 0 ∧ lastSide = 2)) := by
  intro index opposite
  let mesh := refined.mesh cell
  let localCoordinates := coordinates.get cell
  let native := fun (sheet : Fin degree.value) (half : Fin 2) =>
    Mesh.Coordinates.encode mesh localCoordinates ⟨leaf, sheet, half⟩
  let owner := (Mesh.Coordinates.leaf mesh localCoordinates leaf).2
  let readEdge (side : Fin 3) (triangle : Stokes.OrientedTriangle mesh.vertices.count) := triangle.edge side
  let lastEdge := readEdge lastSide (mesh.triangulation.faces (native lastSheet lastHalf))
  have firstRead := assembly.edge_encode cell (native firstSheet firstHalf) firstSide
  have lastRead := assembly.edge_encode cell (native lastSheet lastHalf) lastSide
  have reversed := (congrArg Stokes.OrientedEdge.reverse lastRead).trans
    (VertexSewing.OrientedEdge.map_reverse (identified.cellMap cell) lastEdge).symm
  have equal := VertexSewing.OrientedEdge.map_injective (identified.cellMap cell) (identified.cell_injective cell)
    (firstRead.symm.trans (opposite.trans reversed))
  have firstOwner := congrArg (readEdge firstSide)
    (Mesh.Coordinates.face_encode mesh localCoordinates ⟨leaf, firstSheet, firstHalf⟩)
  have lastOwner := congrArg (fun triangle => (readEdge lastSide triangle).reverse)
    (Mesh.Coordinates.face_encode mesh localCoordinates ⟨leaf, lastSheet, lastHalf⟩)
  exact owner.quadrilateralAt_opposite_diagonal mesh.vertices firstSheet lastSheet firstHalf lastHalf firstSide lastSide
    (firstOwner.symm.trans (equal.trans lastOwner))

/-- Recover the diagonal positions from the two actual encoded sources in one original leaf. -/
private theorem encoded_opposite_diagonal (assembly : Incidence meshes) (coordinates : Refinement.Coordinates refined)
    (contact : SourceContact assembly.triangulation.faces)
    (positions : (cell : Fin faces.regulars.length) × Mesh.Coordinates.FaceIndex (coordinates.get cell))
    (other : (cell : Fin faces.regulars.length) × Mesh.Coordinates.FaceIndex (coordinates.get cell))
    (firstIndex : assembly.encode positions.1
      (Mesh.Coordinates.encode (refined.mesh positions.1) (coordinates.get positions.1) positions.2) =
        contact.left.source)
    (lastIndex : assembly.encode other.1 (Mesh.Coordinates.encode (refined.mesh other.1) (coordinates.get other.1)
      other.2) = contact.right.source)
    (firstCyclic : contact.left.last = cyclicSuccessor (by decide) contact.left.first)
    (lastCyclic : contact.right.last = cyclicSuccessor (by decide) contact.right.first)
    (sameCell : positions.1 = other.1) (sameLeaf : positions.2.1.val = other.2.1.val) :
    positions.2.2.1 = other.2.2.1 ∧
      ((positions.2.2.2 = 0 ∧ contact.left.first = 2 ∧ other.2.2.2 = 1 ∧ contact.right.first = 0) ∨
        (positions.2.2.2 = 1 ∧ contact.left.first = 0 ∧ other.2.2.2 = 0 ∧ contact.right.first = 2)) := by
  obtain ⟨cell, leaf, firstSheet, firstHalf⟩ := positions
  obtain ⟨otherCell, otherLeaf, lastSheet, lastHalf⟩ := other
  change cell = otherCell at sameCell
  subst otherCell
  have leafEqual : leaf = otherLeaf := Fin.ext sameLeaf
  subst otherLeaf
  let edge (side : Fin 3) (index : Fin assembly.count) := (assembly.triangulation.faces index).edge side
  have first := congrArg (edge contact.left.first) firstIndex
  have last := congrArg (edge contact.right.first) lastIndex
  have firstRead := contact.left.project_eq_edge (faces := assembly.triangulation.faces) firstCyclic
  have lastRead := contact.right.project_eq_edge (faces := assembly.triangulation.faces) lastCyclic
  have reversed := (congrArg Stokes.OrientedEdge.reverse contact.opposite).trans
    (contact.left.project assembly.triangulation.faces).reverse_reverse
  have shared := first.trans (firstRead.symm.trans (reversed.symm.trans
    (congrArg Stokes.OrientedEdge.reverse (lastRead.trans last.symm))))
  exact assembly.leaf_opposite_diagonal coordinates cell leaf firstSheet lastSheet firstHalf lastHalf
    contact.left.first contact.right.first shared

/-- Two positive sources of one saved leaf read the same sheet and the two directions of its diagonal. -/
public theorem sameLeaf_opposite_diagonal (assembly : Incidence meshes)
    (coordinates : Refinement.Coordinates refined) (contact : SourceContact assembly.triangulation.faces)
    (firstCyclic : contact.left.last = cyclicSuccessor (by decide) contact.left.first)
    (lastCyclic : contact.right.last = cyclicSuccessor (by decide) contact.right.first)
    (sameCell : (Refinement.Coordinates.sourcePosition refined coordinates assembly contact.left).1 =
      (Refinement.Coordinates.sourcePosition refined coordinates assembly contact.right).1)
    (sameLeaf : (Refinement.Coordinates.sourcePosition refined coordinates assembly contact.left).2.1.val =
      (Refinement.Coordinates.sourcePosition refined coordinates assembly contact.right).2.1.val) :
    let first := Refinement.Coordinates.sourcePosition refined coordinates assembly contact.left
    let last := Refinement.Coordinates.sourcePosition refined coordinates assembly contact.right
    first.2.2.1 = last.2.2.1 ∧
      ((first.2.2.2 = 0 ∧ contact.left.first = 2 ∧ last.2.2.2 = 1 ∧ contact.right.first = 0) ∨
        (first.2.2.2 = 1 ∧ contact.left.first = 0 ∧ last.2.2.2 = 0 ∧ contact.right.first = 2)) :=
  encoded_opposite_diagonal assembly coordinates contact _ _
    (Refinement.Coordinates.sourcePosition_index refined coordinates assembly contact.left)
    (Refinement.Coordinates.sourcePosition_index refined coordinates assembly contact.right)
    firstCyclic lastCyclic sameCell sameLeaf

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
