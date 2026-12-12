module
public import Purelib.Topology.Mesh.DualWalks

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.LeafDual
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.InternalLeafDual
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions.Connectivity
import Purelib.Roots.Power.MeshCoords.LeafContacts.Rows
import Purelib.Roots.Power.MeshCoords.Sides.Incoming
import Purelib.Data.List.Membership

/-! # Dual reachability across all leaves of one original ordinary cell -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence

open Purelib.Data
open Purelib.Data.List
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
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
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

/-- Connectivity along the native pair word is preserved by an exact retained geometry readback. -/
private theorem retained_connected {depth : Nat} (geometry : SideDecomposition depth)
    (same : geometry = decomposeSides depth) :
    ∀ (holds : Fin geometry.width → Prop),
      (∀ pair ∈ geometry.pairs, holds pair.1.1 ↔ holds pair.2.1) →
      ∀ start, holds start → ∀ finish, holds finish := by
  cases same
  exact decomposeSides_connected depth

/-- Propagate a face property along the actual paths from one original leaf.

The native pair word and original sheet transports propagate the
property to every sheet on both sides of each retained same-cell seam.
The saved diagonals extend it to both triangle halves.
-/
public theorem cellDual_induction (assembly : Incidence meshes) (coordinates : Refinement.Coordinates refined)
    (contacts : coordinates.InternalContacts) (cell : Fin faces.regulars.length)
    (holds : Fin assembly.count → Prop)
    (step : ∀ {first last}, DualWalk assembly.triangulation.faces first last → holds first → holds last)
    (seed : Fin (coordinates.get cell).count) :
    let occurrence := fun position =>
      assembly.encode cell (Mesh.Coordinates.encode (refined.mesh cell) (coordinates.get cell) position)
    (∀ sheet, holds (occurrence ⟨seed, sheet, 0⟩)) → ∀ position, holds (occurrence position) := by
  let mesh := refined.mesh cell
  let localCoordinates := coordinates.get cell
  let bank := refined.moves cell
  let saved := contacts.get cell
  let occurrence (position : FaceIndex localCoordinates) :=
    assembly.encode cell (Mesh.Coordinates.encode mesh localCoordinates position)
  let Reaches (position : FaceIndex localCoordinates) := holds (occurrence position)
  let ReachesRow (row : Fin localCoordinates.count) := ∀ sheet, Reaches ⟨row, sheet, 0⟩
  have extend (first last : FaceIndex localCoordinates)
      (path : DualWalk assembly.triangulation.faces (occurrence first) (occurrence last))
      (reached : Reaches ⟨first.1, first.2.1, 0⟩) : Reaches ⟨last.1, last.2.1, 0⟩ := by
    let before := assembly.leafDual coordinates cell first.1 first.2.1 0 first.2.2
    let after := assembly.leafDual coordinates cell last.1 last.2.1 last.2.2 0
    exact step (before.append (path.append after)) reached
  have pairCross (pair : SideOccurrence saved.geometry.width × SideOccurrence saved.geometry.width)
      (member : pair ∈ saved.geometry.pairs) :
      ReachesRow (saved.geometryRow pair.1.1) ↔ ReachesRow (saved.geometryRow pair.2.1) := by
    obtain ⟨ordinal, bound, reading⟩ := Membership.getElem_of_mem member
    subst pair
    let index : Fin saved.geometry.pairs.length := ⟨ordinal, bound⟩
    let contact := (saved.get index).2
    let seam := contact.seam
    let first := contact.firstPosition
    let last := contact.lastPosition
    have toFirst : Function.Surjective (fun incoming => (first incoming).2.1) :=
      sideSheet_surjective bank localCoordinates contact.firstLocation.1 contact.firstLocation.2.val
        seam.first.1 seam.first.2.val
    have toLast (desired : Fin degree.value) : ∃ incoming, (last incoming).2.1 = desired := by
      obtain ⟨target, exactSheet⟩ := sideSheet_surjective bank localCoordinates contact.lastLocation.1
        contact.lastLocation.2.val seam.last.1 seam.last.2.val desired
      obtain ⟨incoming, exactIncoming⟩ := seam.lastSheet_surjective target
      refine ⟨incoming, ?_⟩
      exact (congrArg (sideSheet bank localCoordinates contact.lastLocation.1 contact.lastLocation.2.val
        seam.last.1 seam.last.2.val) exactIncoming).trans exactSheet
    constructor
    · intro reached desired
      obtain ⟨incoming, exactSheet⟩ := toLast desired
      have rows := saved.positions_rows index incoming
      have start : Reaches ⟨(first incoming).1, (first incoming).2.1, 0⟩ :=
        rows.1.symm ▸ reached (first incoming).2.1
      have next := extend (first incoming) (last incoming)
        (assembly.internalLeafDualStep coordinates cell contact incoming) start
      exact Eq.mp (congrArg Reaches (congrArg₂ (fun row sheet => (⟨row, sheet, 0⟩ : FaceIndex localCoordinates))
        rows.2 exactSheet)) next
    · intro reached desired
      obtain ⟨incoming, exactSheet⟩ := toFirst desired
      have rows := saved.positions_rows index incoming
      have start : Reaches ⟨(last incoming).1, (last incoming).2.1, 0⟩ :=
        rows.2.symm ▸ reached (last incoming).2.1
      have next := extend (last incoming) (first incoming)
        (assembly.internalLeafDualStep coordinates cell contact incoming).reverse start
      exact Eq.mp (congrArg Reaches (congrArg₂ (fun row sheet => (⟨row, sheet, 0⟩ : FaceIndex localCoordinates))
        rows.1 exactSheet)) next
  change ReachesRow seed → ∀ finish, Reaches finish
  intro initial finish
  obtain ⟨start, seedRead⟩ := saved.geometryRow_surjective seed
  obtain ⟨target, targetRead⟩ := saved.geometryRow_surjective finish.1
  have initialCode : ReachesRow (saved.geometryRow start) := seedRead.symm ▸ initial
  have covered : ReachesRow (saved.geometryRow target) :=
    retained_connected saved.geometry saved.1.property
      (fun code => ReachesRow (saved.geometryRow code)) pairCross start initialCode target
  have reached : ReachesRow finish.1 := targetRead ▸ covered
  exact step (assembly.leafDual coordinates cell finish.1 finish.2.1 0 finish.2.2) (reached finish.2.1)

/-- Root paths reaching every sheet of one saved leaf reach every original face of that cell.

The native pair word and the original sheet transports propagate coverage
to every sheet on both sides of each retained same-cell seam. The saved
diagonals extend those walks to both triangle halves. The root can belong
to another original cell.
-/
public theorem cellDual_of_leaf (assembly : Incidence meshes) (coordinates : Refinement.Coordinates refined)
    (contacts : coordinates.InternalContacts) (cell : Fin faces.regulars.length)
    (root : Fin assembly.count) (seed : Fin (coordinates.get cell).count) :
    let occurrence := fun position =>
      assembly.encode cell (Mesh.Coordinates.encode (refined.mesh cell) (coordinates.get cell) position)
    (∀ sheet, Nonempty (DualWalk assembly.triangulation.faces root (occurrence ⟨seed, sheet, 0⟩))) →
      ∀ position, Nonempty (DualWalk assembly.triangulation.faces root (occurrence position)) :=
  assembly.cellDual_induction coordinates contacts cell
    (fun index => Nonempty (DualWalk assembly.triangulation.faces root index))
    (fun walk reached => Nonempty.elim reached (fun before => ⟨before.append walk⟩)) seed

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
