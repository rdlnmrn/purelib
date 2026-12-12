module
public import Purelib.Topology.Mesh.DualWalks

import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.SourceContacts.CellDual
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts
import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides

/-! # Read the original retained contact across an actual coarse regular-cell match -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Power.Frame.Preparation.Region.Budget
open Power.Frame.Preparation.Region.Budget.Mesh.Coordinates
open Purelib.Topology.Mesh.DualWalks
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps (GridSide)

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth} {exteriors : refined.Exteriors}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Contacts

open Vertices.Meshes (Incidence)

variable {sewing : exteriors.Sewing} {vertices : VertexBank refined}
  {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {leafCoordinates : Refinement.Coordinates refined} {retained : Coordinates sewing leafCoordinates}

/-- Carry a face property between two actual coarse regular cells with a matched side.

A bounded fine occurrence on that side selects its opposite occurrence
and exact existing candidate. Both original orientation alternatives
use the saved contact cache and its native dual paths.
-/
public theorem cellDual_of_matches (contacts : Contacts sewing leafCoordinates retained)
    (assembly : Incidence meshes) (internal : leafCoordinates.InternalContacts)
    (holds : Fin assembly.count → Prop)
    (step : ∀ {first last}, DualWalk assembly.triangulation.faces first last → holds first → holds last)
    (first last : Fin faces.regulars.length) (side : GridSide)
    (matching : side.Matches (faces.regularAt first).cell.box (faces.regularAt last).cell.box) :
    let reaches (cell : Fin faces.regulars.length) :=
      ∀ position, holds
        (assembly.encode cell (Mesh.Coordinates.encode (refined.mesh cell) (leafCoordinates.get cell) position))
    reaches first ↔ reaches last := by
  let box := (faces.regularAt first).cell.box
  let word := side.edges chosenDepth box
  have positive : 0 < word.length := (side.edges_length chosenDepth box).symm ▸ Nat.pow_pos (by decide : 0 < 2)
  let edge := word[0]'positive
  have onSide : edge ∈ word := List.getElem_mem positive
  let original := Occurrence.atKey exteriors first edge
    (side.edges_mem_boundary chosenDepth box onSide)
  have opposite : original.val.key.swap ∈
      Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.boundaryEdges chosenDepth
        (faces.regularAt last).cell.box :=
    (congrArg Prod.swap original.property.2).symm ▸ side.opposite_mem_boundary chosenDepth matching onSide
  let shared := sewing.sharedSeam original.val last opposite
  let contact := contacts.atShared shared
  let reaches (cell : Fin faces.regulars.length) :=
    ∀ position, holds
      (assembly.encode cell (Mesh.Coordinates.encode (refined.mesh cell) (leafCoordinates.get cell) position))
  have saved := contact.cellDual_induction assembly internal holds (@step)
  let transfer (candidate : exteriors.Candidate) := reaches candidate.first.face ↔ reaches candidate.last.face
  have actual : transfer shared.pairing.val :=
    Eq.mp (congrArg transfer shared.location.property) saved
  change reaches first ↔ reaches last
  rcases shared.pairing.property with ⟨before, after⟩ | ⟨before, after⟩
  · have firstRead := (congrArg Occurrence.face before).trans original.property.1
    have lastRead := (congrArg Occurrence.face after).trans shared.last_face
    exact Eq.mp (congrArg₂ (fun a b => reaches a ↔ reaches b) firstRead lastRead) actual
  · have firstRead := (congrArg Occurrence.face before).trans shared.last_face
    have lastRead := (congrArg Occurrence.face after).trans original.property.1
    exact (Eq.mp (congrArg₂ (fun a b => reaches a ↔ reaches b) firstRead lastRead) actual).symm

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Contacts

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
