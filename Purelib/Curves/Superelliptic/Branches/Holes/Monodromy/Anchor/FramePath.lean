module

public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.BranchPath
import Purelib.Curves.Superelliptic.Branches.Holes.Monodromy.Anchor
public import Purelib.Curves.Superelliptic.Branches.Holes.Lift
public import Purelib.Curves.Superelliptic.Branches.Mesh.Corners
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Data.Gaussian.Basic
import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.Topology.Chain.PathBoundary.Cyclic

/-! # Read the original ordinary corner after a signed branch-frame walk -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Power.Grid

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {framed : Framed original} {faces : PuncturedFaces framed.bank}
  {frames : FrameBank framed.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells} {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}

/-- Read the original ordinary vertex reached by the same signed branch-frame walk.

The original EdgeBank follows both actual portions to the branch-cell
anchor. The inward return's first ordinary corner relabels that same
transported global sheet through its existing local classification.
-/
public def initialFrameVertex (boundary : exteriors.HoleBoundary neighbors hole)
    (path : framed.BranchFramePath (faces.holes[hole.val]'hole.isLt).index) (source : Fin sheets) :
    Fin (refined.mesh (boundary.turnCorner ⟨0, boundary.positive⟩ .bottom).face).vertices.count :=
  let corner := boundary.turnCorner ⟨0, boundary.positive⟩ .bottom
  corner.index ((path.matching edges).forward source)

namespace Continuations.Lift

variable {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {boundary : exteriors.HoleBoundary neighbors hole} {continuations : boundary.Continuations identified}

/-- The transported vertex is at the original branch anchor in its native refined face. -/
public theorem initialFrameVertex_coordinate (lifted : continuations.Lift)
    (path : framed.BranchFramePath (faces.holes[hole.val]'hole.isLt).index) (source : Fin sheets) :
    (refined.mesh (boundary.turnCorner ⟨0, boundary.positive⟩ .bottom).face).vertices.coordinate
      (boundary.initialFrameVertex path source) =
      (framed.bank.cell (faces.holes[hole.val]'hole.isLt).index).box.anchor :=
  ((boundary.turnCorner ⟨0, boundary.positive⟩ .bottom).index_coordinate
    ((path.matching edges).forward source)).trans lifted.initialTurn_anchor

/-- The first signed hole occurrence starts at the exact ordinary vertex reached by the saved frame path.

The path action pays the grid sheet, and the original corner supplies
its own local label. The initial signed source index retains that same
label at the same anchor before mapping to the common vertex bank.
-/
public theorem initialOccurrence_start (lifted : continuations.Lift)
    (path : framed.BranchFramePath (faces.holes[hole.val]'hole.isLt).index) (source : Fin sheets) :
    let first : Fin boundary.keys.length := ⟨0, boundary.positive⟩
    let corner := boundary.turnCorner first .bottom
    let paid := (path.matching edges).forward source
    (identified.occurrenceEdge (boundary.occurrence first) (corner.label paid)).start =
      identified.cellMap corner.face (boundary.initialFrameVertex path source) := by
  let first : Fin boundary.keys.length := ⟨0, boundary.positive⟩
  let occurrence := boundary.occurrence first
  let corner := boundary.turnCorner first .bottom
  let paid := (path.matching edges).forward source
  let mesh := refined.mesh occurrence.face
  let inwardLabel := corner.label paid
  let original := faces.holes[hole.val]'hole.isLt
  have key := (congrArg Prod.fst (boundary.key_eq first)).trans (boundary.keys_closed.get_first first rfl)
  have readAnchor := congrArg (fun cell => cell.box.anchor) original.cell_eq
  have atCorner : occurrence.key.1 = corner.point :=
    key.trans (readAnchor.trans lifted.initialTurn_anchor.symm)
  have start := (occurrence.entry.1.indexedEdge_endpoints occurrence.entry.2 inwardLabel).1
  let vertex := mesh.vertices
  have index_congr {first last : Canonical} (eq : first = last)
      (firstMember : first ∈ vertex.coordinates) (lastMember : last ∈ vertex.coordinates) :
      vertex.index first firstMember inwardLabel = vertex.index last lastMember inwardLabel := by
    cases eq
    rfl
  have same := index_congr atCorner (occurrence.entry.1.signedFirstMember occurrence.entry.2) corner.member
  exact congrArg (identified.cellMap occurrence.face) (start.trans same)

end Continuations.Lift

/-- The transported ordinary vertex retains the original grid-root name at the selected native corner.

The original corner comparison supplies the equivalence after the signed
path has determined the original grid label. No new root is selected.
-/
public def initialFrameVertex_equivalent (boundary : exteriors.HoleBoundary neighbors hole)
    (path : framed.BranchFramePath (faces.holes[hole.val]'hole.isLt).index) (source : Fin sheets) :
    let corner := boundary.turnCorner ⟨0, boundary.positive⟩ .bottom
    NamedEquivalent (corner.gridValue ((path.matching edges).forward source)).name
      ((refined.mesh corner.face).vertices.value (boundary.initialFrameVertex path source)).name :=
  (boundary.turnCorner ⟨0, boundary.positive⟩ .bottom).index_equivalent
    ((path.matching edges).forward source)

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
