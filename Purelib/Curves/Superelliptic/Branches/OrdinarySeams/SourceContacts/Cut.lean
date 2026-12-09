module

import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.SourceContacts.Native
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.SourceContacts
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.DirectedSides
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides

/-! # Matching the original ordinary exterior contact to an actual cut seam -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveContacts (SourceEdge SourceContact)
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.ContactAt

open Vertices.Meshes (Incidence)

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {leafCoordinates : Refinement.Coordinates refined} {retained : Coordinates sewing leafCoordinates}
  {candidateIndex : Fin sewing.candidates.length}

/-- The original positive ordinary corners have cyclic order on their own triangle. -/
private theorem sideCorners_cyclic : ∀ side : Fin 4,
    (Mesh.Coordinates.sideCorners side false).2 =
      cyclicSuccessor (by decide) (Mesh.Coordinates.sideCorners side false).1
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨value + 4, bound⟩ => (Nat.not_lt_of_ge (Nat.le_add_left 4 value) bound).elim

/-- Both actual native sources of this retained ordinary contact use their own triangle's positive corners. -/
public theorem sourceContact_cyclic (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    (assembly : Incidence meshes) (sheet : Fin degree.value) :
    let source := contact.sourceContact assembly sheet
    source.left.last = cyclicSuccessor (by decide) source.left.first ∧
      source.right.last = cyclicSuccessor (by decide) source.right.first := by
  let corners (side : Fin 4) (reversed : Bool) := Mesh.Coordinates.sideCorners side reversed
  let positive (pair : Fin 3 × Fin 3) : Prop := pair.2 = cyclicSuccessor (by decide) pair.1
  have first := congrArg (corners contact.firstLocation.2.val) contact.firstSource_forward
  have last := congrArg (corners contact.lastLocation.2.val) contact.lastSource_forward
  exact ⟨Eq.mpr (congrArg positive first) (sideCorners_cyclic _),
    Eq.mpr (congrArg positive last) (sideCorners_cyclic _)⟩

/-- A cut across this actual ordinary exterior side reads the same paid source mismatch.

The cut can traverse either of the two original directions. Directed-side
uniqueness of the same ordinary incidence selects the exact signed
source-face corners and preserves the corresponding primitive increments.
-/
public theorem cut_mismatch_eq (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    (assembly : Incidence meshes) (sheet : Fin degree.value)
    {firstIndices lastIndices : List (Fin assembly.count)}
    {firstBoundary lastBoundary : List (Stokes.OrientedEdge vertices.count)}
    {first : CutPatch assembly.triangulation.faces firstIndices firstBoundary}
    {last : CutPatch assembly.triangulation.faces lastIndices lastBoundary}
    {firstBase : BoundarySplit firstBoundary} {lastBase : BoundarySplit lastBoundary}
    (seam : CutPatch.Seam first last firstBase lastBase)
    (opposite : lastBase.edge = firstBase.edge.reverse) (values : Fin assembly.count → PrimitiveValues 3) :
    let actual := SourceContact.ofSeam seam opposite
    let paid := contact.sourceContact assembly sheet
    actual.left.project assembly.triangulation.faces = paid.left.project assembly.triangulation.faces ∨
      actual.left.project assembly.triangulation.faces = paid.right.project assembly.triangulation.faces →
    actual.mismatch values = paid.mismatch values :=
  let order := contact.sourceContact_cyclic assembly sheet
  SourceContact.ofSeam_mismatch_eq seam opposite (contact.sourceContact assembly sheet) order.1 order.2
    (assembly.face_edge_injective leafCoordinates) values

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.ContactAt

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
