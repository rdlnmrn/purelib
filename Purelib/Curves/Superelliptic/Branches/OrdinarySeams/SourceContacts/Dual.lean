module
public import Purelib.Topology.Mesh.DualWalks

import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.SourceContacts.Native
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.SourceContacts
import Purelib.Topology.Mesh.DualWalks.Contact
import Purelib.Topology.Polygon.Stokes.Occurrences

/-! # The actual dual crossing of a saved ordinary-cell exterior contact -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation
open Region.Budget
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Mesh.DualWalks

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Roots.Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.ContactAt

open Vertices.Meshes (Incidence)

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {leafCoordinates : Refinement.Coordinates refined} {retained : Coordinates sewing leafCoordinates}
  {candidateIndex : Fin sewing.candidates.length}

/-- Cross the two original native sides at the stored incoming and transported sheets. -/
public def dualStep (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    (assembly : Incidence meshes) (sheet : Fin degree.value) :
    let joined := contact.sourceContact assembly sheet
    DualWalk assembly.triangulation.faces joined.left.source joined.right.source := by
  let joined := contact.sourceContact assembly sheet
  let faces := assembly.triangulation.faces
  have first : joined.left.project faces ∈ (faces joined.left.source).boundary :=
    (Stokes.OrientedTriangle.boundary_mem_iff _ _).mpr
      ⟨(Mesh.Coordinates.sideCorners contact.firstLocation.2.val false).1,
        (contact.firstSource_native assembly sheet).symm⟩
  have last : joined.right.project faces ∈ (faces joined.right.source).boundary :=
    (Stokes.OrientedTriangle.boundary_mem_iff _ _).mpr
      ⟨(Mesh.Coordinates.sideCorners contact.lastLocation.2.val false).1,
        (contact.lastSource_native assembly sheet).symm⟩
  exact DualWalk.ofContact joined first last

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.ContactAt

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
