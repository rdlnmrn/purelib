module
public import Purelib.Topology.Mesh.DualWalks

import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.SourceContacts.Dual
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.CellDual
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.LeafDual
import Purelib.Roots.Power.MeshCoords.Sides.Incoming

/-! # Propagate ordinary-cell dual paths through the original exterior contact -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Power.Frame.Preparation.Region.Budget
open Power.Frame.Preparation.Region.Budget.Mesh.Coordinates
open Purelib.Topology.Mesh.DualWalks

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth} {exteriors : refined.Exteriors}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.ContactAt

open Vertices.Meshes (Incidence)

variable {sewing : exteriors.Sewing} {vertices : VertexBank refined}
  {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {leafCoordinates : Refinement.Coordinates refined} {retained : Coordinates sewing leafCoordinates}
  {index : Fin sewing.candidates.length}

/-- A face property carried by ordinary dual walks transfers across either direction of the saved contact.

The original first and reversed second side locations select the two
real leaf rows. Every original target sheet is reached through the
stored matching. The same-cell paths extend that leaf coverage to the
entire target cell.
-/
public theorem cellDual_induction (contact : ContactAt sewing leafCoordinates retained index)
    (assembly : Incidence meshes) (internal : leafCoordinates.InternalContacts)
    (holds : Fin assembly.count → Prop)
    (step : ∀ {first last}, DualWalk assembly.triangulation.faces first last → holds first → holds last) :
    let candidate := sewing.candidateAt index
    let reaches (cell : Fin faces.regulars.length) :=
      ∀ position, holds
        (assembly.encode cell (Mesh.Coordinates.encode (refined.mesh cell) (leafCoordinates.get cell) position))
    reaches candidate.first.face ↔ reaches candidate.last.face := by
  let candidate := sewing.candidateAt index
  let firstCell := candidate.first.face
  let lastCell := candidate.last.face
  let firstMesh := refined.mesh firstCell
  let lastMesh := refined.mesh lastCell
  let firstCoordinates := leafCoordinates.get firstCell
  let lastCoordinates := leafCoordinates.get lastCell
  let firstBank := refined.moves firstCell
  let lastBank := refined.moves lastCell
  let seam := contact.seam
  let locate (cell : Fin faces.regulars.length) (position : FaceIndex (leafCoordinates.get cell)) :=
    assembly.encode cell (Mesh.Coordinates.encode (refined.mesh cell) (leafCoordinates.get cell) position)
  let first (incoming : Fin degree.value) := sidePosition firstBank firstCoordinates
    contact.firstLocation.1 contact.firstLocation.2.val seam.first.1 seam.first.2.val incoming
  let last (incoming : Fin degree.value) := sidePosition lastBank lastCoordinates
    contact.lastLocation.1 contact.lastLocation.2.val seam.last.1 seam.last.2.val (seam.lastSheet incoming)
  let reaches (cell : Fin faces.regulars.length) :=
    ∀ position, holds (locate cell position)
  have firstOnto : Function.Surjective (fun incoming => (first incoming).2.1) :=
    sideSheet_surjective firstBank firstCoordinates contact.firstLocation.1 contact.firstLocation.2.val
      seam.first.1 seam.first.2.val
  have lastOnto (desired : Fin degree.value) : ∃ incoming, (last incoming).2.1 = desired := by
    obtain ⟨target, targetRead⟩ := sideSheet_surjective lastBank lastCoordinates contact.lastLocation.1
      contact.lastLocation.2.val seam.last.1 seam.last.2.val desired
    obtain ⟨incoming, incomingRead⟩ := seam.lastSheet_surjective target
    exact ⟨incoming,
      (congrArg (sideSheet lastBank lastCoordinates contact.lastLocation.1 contact.lastLocation.2.val
        seam.last.1 seam.last.2.val) incomingRead).trans targetRead⟩
  change reaches firstCell ↔ reaches lastCell
  constructor
  · intro earlier
    apply assembly.cellDual_induction leafCoordinates internal lastCell holds (@step) contact.lastLocation.1
    intro desired
    obtain ⟨incoming, exactSheet⟩ := lastOnto desired
    let after := assembly.leafDual leafCoordinates lastCell contact.lastLocation.1
      (last incoming).2.1 (last incoming).2.2 0
    exact exactSheet ▸ step ((contact.dualStep assembly incoming).append after) (earlier (first incoming))
  · intro later
    apply assembly.cellDual_induction leafCoordinates internal firstCell holds (@step) contact.firstLocation.1
    intro desired
    obtain ⟨incoming, exactSheet⟩ := firstOnto desired
    let after := assembly.leafDual leafCoordinates firstCell contact.firstLocation.1
      (first incoming).2.1 (first incoming).2.2 0
    exact exactSheet ▸ step ((contact.dualStep assembly incoming).reverse.append after) (later (last incoming))

/-- Root reachability of all faces of either cell propagates to the other across its saved contact.

The original first and reversed second side locations select the two
real leaf rows. Every original target sheet is reached through the
stored matching. The same-cell paths extend that leaf coverage to the
entire target cell.
-/
public theorem cellDual (contact : ContactAt sewing leafCoordinates retained index)
    (assembly : Incidence meshes) (internal : leafCoordinates.InternalContacts) (root : Fin assembly.count) :
    let candidate := sewing.candidateAt index
    let reaches (cell : Fin faces.regulars.length) :=
      ∀ position, Nonempty (DualWalk assembly.triangulation.faces root
        (assembly.encode cell (Mesh.Coordinates.encode (refined.mesh cell) (leafCoordinates.get cell) position)))
    reaches candidate.first.face ↔ reaches candidate.last.face :=
  contact.cellDual_induction assembly internal
    (fun index => Nonempty (DualWalk assembly.triangulation.faces root index))
    (fun walk reached => Nonempty.elim reached (fun before => ⟨before.append walk⟩))

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.ContactAt

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
