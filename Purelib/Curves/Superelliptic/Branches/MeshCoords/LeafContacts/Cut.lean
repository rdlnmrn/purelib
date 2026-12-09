module

import Purelib.Data.Fin.Cyclic.Successor

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
public import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.InternalLeafDual
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.DirectedSides
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.InternalLeafContact

/-! # Recover the same-cell paid mismatch at the original cut seam -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Topology.Surface.Sewing
open PolygonSewing.PolygonStokes (BoundarySplit)
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveContacts (SourceContact)

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates.InternalContacts

open Exteriors.Sewing.Vertices.Meshes (Incidence)

variable {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes} {coordinates : Coordinates refined}

/-- A transport to the identical cell preserves both the encoded face and the original row number. -/
private theorem transport_position (coordinates : Coordinates refined) (assembly : Incidence meshes)
    {original target : Fin faces.regulars.length} (same : original = target)
    (position : Mesh.Coordinates.FaceIndex (coordinates.get original)) :
    let moved := Eq.mp (congrArg (fun cell => Mesh.Coordinates.FaceIndex (coordinates.get cell)) same) position
    assembly.encode target (Mesh.Coordinates.encode (refined.mesh target) (coordinates.get target) moved) =
      assembly.encode original (Mesh.Coordinates.encode (refined.mesh original) (coordinates.get original) position) ∧
        moved.1.val = position.1.val := by
  cases same
  exact ⟨rfl, rfl⟩

/-- Two positive ordinary sources in different leaves of one cell have the original paid mismatch.

The same signed source identities yield the saved dyadic contact and its
incoming sheet. The original primitive table can be used unchanged.
-/
public theorem native_contact_mismatch (internal : coordinates.InternalContacts) (assembly : Incidence meshes)
    (actual : SourceContact assembly.triangulation.faces)
    (actualOrder : actual.left.last = cyclicSuccessor (by decide) actual.left.first ∧
      actual.right.last = cyclicSuccessor (by decide) actual.right.first)
    (values : Fin assembly.count → PrimitiveValues 3) :
    let first := sourcePosition refined coordinates assembly actual.left
    let last := sourcePosition refined coordinates assembly actual.right
    first.1 = last.1 → first.2.1.val ≠ last.2.1.val →
      ∃ (index : Fin (internal.get first.1).geometry.pairs.length) (sheet : Fin degree.value),
        let paid := assembly.internalLeafSourceContact coordinates first.1 ((internal.get first.1).get index).2 sheet
        actual.mismatch values = paid.mismatch values := by
  let first := sourcePosition refined coordinates assembly actual.left
  let last := sourcePosition refined coordinates assembly actual.right
  change first.1 = last.1 → first.2.1.val ≠ last.2.1.val →
    ∃ (index : Fin (internal.get first.1).geometry.pairs.length) (sheet : Fin degree.value),
      let paid := assembly.internalLeafSourceContact coordinates first.1 ((internal.get first.1).get index).2 sheet
      actual.mismatch values = paid.mismatch values
  intro same distinct
  let moved := Eq.mp (congrArg (fun cell => Mesh.Coordinates.FaceIndex (coordinates.get cell)) same.symm) last.2
  have transported := transport_position coordinates assembly same.symm last.2
  have leaves : first.2.1 ≠ moved.1 := fun same => distinct ((congrArg Fin.val same).trans transported.2)
  have firstIndex := sourcePosition_index refined coordinates assembly actual.left
  have lastIndex := transported.1.trans (sourcePosition_index refined coordinates assembly actual.right)
  let encode (position : Mesh.Coordinates.FaceIndex (coordinates.get first.1)) :=
    assembly.encode first.1 (Mesh.Coordinates.encode (refined.mesh first.1) (coordinates.get first.1) position)
  let read (side : Fin 3) (index : Fin assembly.count) := (assembly.triangulation.faces index).edge side
  have firstEdge : actual.left.project assembly.triangulation.faces = read actual.left.first (encode first.2) :=
    (actual.left.project_eq_edge actualOrder.1).trans (congrArg (read actual.left.first) firstIndex).symm
  have lastEdge : actual.right.project assembly.triangulation.faces = read actual.right.first (encode moved) :=
    (actual.right.project_eq_edge actualOrder.2).trans (congrArg (read actual.right.first) lastIndex).symm
  have reversed := lastEdge.symm.trans (actual.opposite.trans (congrArg OrientedEdge.reverse firstEdge))
  obtain ⟨index, sheet, projected⟩ := assembly.internalLeaf_sourceContact_indexed coordinates internal first.1
    first.2.1 moved.1 leaves first.2.2.1 moved.2.1 first.2.2.2 moved.2.2 actual.left.first actual.right.first reversed
  let retained := ((internal.get first.1).get index).2
  let paid := assembly.internalLeafSourceContact coordinates first.1 retained sheet
  have order := assembly.internalLeafSourceContact_cyclic coordinates first.1 retained sheet
  refine ⟨index, sheet, actual.mismatch_eq_of_projected_side paid actualOrder.1 actualOrder.2 order.1 order.2
    (assembly.face_edge_injective coordinates) values ?_⟩
  exact projected.elim (fun first => .inl (firstEdge.trans first)) (fun last => .inr (firstEdge.trans last))

/-- A cut between different leaves of one ordinary cell has the mismatch of its actual paid leaf contact.

Both directions retain their original corner order and whole-face
indices. Reading the cut edge from the stored dyadic pair transfers the
same primitive value table at the original paid incoming sheet.
-/
public theorem cut_mismatch (internal : coordinates.InternalContacts) (assembly : Incidence meshes)
    {firstIndices lastIndices : List (Fin assembly.count)}
    {firstBoundary lastBoundary : List (OrientedEdge vertices.count)}
    {first : CutPatch assembly.triangulation.faces firstIndices firstBoundary}
    {last : CutPatch assembly.triangulation.faces lastIndices lastBoundary}
    {firstBase : BoundarySplit firstBoundary} {lastBase : BoundarySplit lastBoundary}
    (seam : CutPatch.Seam first last firstBase lastBase)
    (opposite : lastBase.edge = firstBase.edge.reverse) (values : Fin assembly.count → PrimitiveValues 3) :
    let actual := SourceContact.ofSeam seam opposite
    let first := sourcePosition refined coordinates assembly actual.left
    let last := sourcePosition refined coordinates assembly actual.right
    first.1 = last.1 → first.2.1.val ≠ last.2.1.val →
      ∃ (index : Fin (internal.get first.1).geometry.pairs.length) (sheet : Fin degree.value),
        let paid := assembly.internalLeafSourceContact coordinates first.1 ((internal.get first.1).get index).2 sheet
        actual.mismatch values = paid.mismatch values :=
  internal.native_contact_mismatch assembly (SourceContact.ofSeam seam opposite)
    (SourceContact.ofSeam_cyclic seam opposite) values

end PuncturedFaces.CellMeshes.Refinement.Coordinates.InternalContacts

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
