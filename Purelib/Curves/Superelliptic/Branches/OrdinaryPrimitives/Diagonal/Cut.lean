module

import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Diagonal
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.Diagonal
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Exact primitive cancellation on the original diagonal read from a cut -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_zero)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge SourceContact)
open Purelib.Topology.Surface.Cut.Patch (CutPatch)
open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

open Exteriors.Sewing.Vertices.Meshes (Incidence sizeAt)

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}

variable {coordinates : Coordinates refined} {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current start stage : Nat} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {models : LeafModels coordinates sources current start}

namespace LeafPrimitives

/-- The same original face and starting side on positive sources give the same projected edge. -/
private theorem source_project_eq {assembly : Incidence meshes} (first last : SourceEdge assembly.count)
    (firstCyclic : first.last = cyclicSuccessor (by decide) first.first)
    (lastCyclic : last.last = cyclicSuccessor (by decide) last.first)
    (face : first.source = last.source) (side : first.first = last.first) :
    first.project assembly.triangulation.faces = last.project assembly.triangulation.faces :=
  (first.project_eq_edge (faces := assembly.triangulation.faces) firstCyclic).trans
    ((congrArg₂ (fun face side => (assembly.triangulation.faces face).edge side) face side).trans
      (last.project_eq_edge (faces := assembly.triangulation.faces) lastCyclic).symm)

/-- Two original positive faces of the same leaf have exactly cancelling diagonal increments.

Their common lifted edge identifies the original two halves and the
same sheet. Both evaluate the same primitive at the same corner table.
-/
public theorem sameLeaf_contact_mismatch (primitives : LeafPrimitives rows models stage) (assembly : Incidence meshes)
    (actual : SourceContact assembly.triangulation.faces)
    (actualOrder : actual.left.last = cyclicSuccessor (by decide) actual.left.first ∧
      actual.right.last = cyclicSuccessor (by decide) actual.right.first) :
    let first := sourcePosition refined coordinates assembly actual.left
    let last := sourcePosition refined coordinates assembly actual.right
    first.1 = last.1 → first.2.1.val = last.2.1.val →
    actual.mismatch (primitives.cornerValues assembly) = 0 := by
  let first := sourcePosition refined coordinates assembly actual.left
  let last := sourcePosition refined coordinates assembly actual.right
  change first.1 = last.1 → first.2.1.val = last.2.1.val →
    actual.mismatch (primitives.cornerValues assembly) = 0
  intro sameCell sameLeaf
  let retained := diagonalContact coordinates assembly first.1 first.2.1 first.2.2.1
  let native (half : Fin 2) := assembly.encode first.1
    (Mesh.Coordinates.encode (refined.mesh first.1) (coordinates.get first.1) ⟨first.2.1, first.2.2.1, half⟩)
  have firstIndex : native first.2.2.2 = actual.left.source :=
    sourcePosition_index refined coordinates assembly actual.left
  have retainedRead := diagonalContact_sources coordinates assembly first.1 first.2.1 first.2.2.1
  let cyclic (edge : SourceEdge assembly.count) : Prop := edge.last = cyclicSuccessor (by decide) edge.first
  have retainedFirst : cyclic retained.left :=
    Eq.mpr (congrArg (fun pair : SourceEdge assembly.count × SourceEdge assembly.count => cyclic pair.1)
      retainedRead) rfl
  have retainedLast : cyclic retained.right :=
    Eq.mpr (congrArg (fun pair : SourceEdge assembly.count × SourceEdge assembly.count => cyclic pair.2)
      retainedRead) rfl
  have diagonal := assembly.sameLeaf_opposite_diagonal coordinates actual actualOrder.1 actualOrder.2 sameCell
    sameLeaf
  have alignment : actual.left.project assembly.triangulation.faces = retained.left.project assembly.triangulation.faces
      ∨ actual.left.project assembly.triangulation.faces = retained.right.project assembly.triangulation.faces := by
    rcases diagonal.2 with forward | backward
    · have indexRead := congrArg (fun pair : SourceEdge assembly.count × SourceEdge assembly.count => pair.1.source)
        retainedRead
      have sideRead := congrArg (fun pair : SourceEdge assembly.count × SourceEdge assembly.count => pair.1.first)
        retainedRead
      exact .inl (source_project_eq (assembly := assembly) actual.left retained.left actualOrder.1 retainedFirst
        (firstIndex.symm.trans ((congrArg native forward.1).trans indexRead.symm))
        (forward.2.1.trans sideRead.symm))
    · have indexRead := congrArg (fun pair : SourceEdge assembly.count × SourceEdge assembly.count => pair.2.source)
        retainedRead
      have sideRead := congrArg (fun pair : SourceEdge assembly.count × SourceEdge assembly.count => pair.2.first)
        retainedRead
      exact .inr (source_project_eq (assembly := assembly) actual.left retained.right actualOrder.1 retainedLast
        (firstIndex.symm.trans ((congrArg native backward.1).trans indexRead.symm))
        (backward.2.1.trans sideRead.symm))
  have mismatch := actual.mismatch_eq_of_projected_side retained actualOrder.1 actualOrder.2 retainedFirst retainedLast
    (assembly.face_edge_injective coordinates) (primitives.cornerValues assembly) alignment
  exact mismatch.trans (primitives.diagonal_mismatch assembly first.1 first.2.1 first.2.2.1)

/-- An actual ordinary cut seam within one original leaf has zero primitive mismatch.

The two positive cut occurrences decode to the original halves and
directions of its diagonal. Both retain the same full leaf primitive at
the supplied common stage.
-/
public theorem sameLeaf_cut_mismatch (primitives : LeafPrimitives rows models stage) (assembly : Incidence meshes)
    {firstIndices lastIndices : List (Fin assembly.count)}
    {firstBoundary lastBoundary : List (Stokes.OrientedEdge vertices.count)}
    {first : CutPatch assembly.triangulation.faces firstIndices firstBoundary}
    {last : CutPatch assembly.triangulation.faces lastIndices lastBoundary}
    {firstBase : BoundarySplit firstBoundary} {lastBase : BoundarySplit lastBoundary}
    (seam : CutPatch.Seam first last firstBase lastBase)
    (opposite : lastBase.edge = firstBase.edge.reverse) :
    let actual := SourceContact.ofSeam seam opposite
    let first := sourcePosition refined coordinates assembly actual.left
    let last := sourcePosition refined coordinates assembly actual.right
    first.1 = last.1 → first.2.1.val = last.2.1.val →
    actual.mismatch (primitives.cornerValues assembly) = 0 :=
  primitives.sameLeaf_contact_mismatch assembly (SourceContact.ofSeam seam opposite)
    (SourceContact.ofSeam_cyclic seam opposite)

end LeafPrimitives

end PuncturedFaces.CellMeshes.Refinement.Coordinates

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
