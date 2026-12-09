module

public import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
public import Purelib.Curves.Superelliptic.Branches.Punctures.Neighbors
public import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.RootIsolation.Power.Grid.FrameBank
import Purelib.RootIsolation.Power.Grid.EdgeBank
import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Geometry.Grid.FramedClearGrid

/-! Every original cached exterior occurrence retains its exact dyadic side
and that side's same cached ordinary, branch-hole or exterior classification.
Adjacent cells retain opposite subedges at the common refinement depth;
ambient occurrences retain their actual frame endpoint equalities.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial.Geometry.Grid.FramedClearGrid (AmbientFrame)
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)
open PuncturedFaces (FaceNeighbors NeighborBank)

variable {chosenDepth : Nat}

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}

namespace Exteriors.Occurrence

/-- The original side containing this same retained coordinate subedge at the actual common refinement depth. -/
@[expose] def Side (occurrence : exteriors.Occurrence) : Type :=
  {side : GridSide // occurrence.key ∈ side.edges chosenDepth (faces.regularAt occurrence.face).cell.box}

/-- Classify a cached original subedge using its same coordinates and original proper-boundary certificate. -/
def locateSide (occurrence : exteriors.Occurrence) : occurrence.Side :=
  GridSide.classify chosenDepth (faces.regularAt occurrence.face).cell.box
    (faces.regularAt occurrence.face).cell.box_proper occurrence.key occurrence.boundary_member

/-- The original dyadic side and its exact same cached neighbor classification.

The input occurrence remains the parent, retaining its original face,
bounded exterior position and signed move. The neighbor equation identifies
the actual stored side result rather than merely an equivalent classification.
-/
@[expose] def Classification (occurrence : exteriors.Occurrence) (neighbors : faces.NeighborBank) : Type :=
  (selected : occurrence.Side) ×
    {neighbor : faces.SideNeighbor (faces.regularAt occurrence.face) selected.val //
      neighbor = FaceNeighbors.get (NeighborBank.get neighbors occurrence.face)
        selected.val}

/-- Select the same original side once and read its actual retained neighbor without repeating either preparation. -/
def classify (occurrence : exteriors.Occurrence) (neighbors : faces.NeighborBank) :
    occurrence.Classification neighbors :=
  let selected := occurrence.locateSide
  let neighbor := FaceNeighbors.get (NeighborBank.get neighbors occurrence.face)
    selected.val
  ⟨selected, neighbor, rfl⟩

namespace Classification

variable {occurrence : exteriors.Occurrence} {neighbors : faces.NeighborBank}

/-- Read the same retained original rectangle side. -/
@[expose] def side (classified : occurrence.Classification neighbors) : GridSide := classified.1.val

/-- The same original coordinate occurrence belongs to its retained side word at the original common depth. -/
theorem side_member (classified : occurrence.Classification neighbors) :
    occurrence.key ∈ classified.side.edges chosenDepth (faces.regularAt occurrence.face).cell.box :=
  classified.1.property

/-- The retained side is the exact scalar direction of the same original cached coordinate subedge. -/
theorem side_eq (classified : occurrence.Classification neighbors) :
    classified.side = GridSide.edgeSide occurrence.key :=
  (GridSide.edgeSide_eq classified.side chosenDepth (faces.regularAt occurrence.face).cell.box
    (faces.regularAt occurrence.face).cell.box_proper classified.side_member).symm

/-- Read the actual cached neighbor certificate at the same original face and retained side. -/
@[expose] def neighbor (classified : occurrence.Classification neighbors) :
    faces.SideNeighbor (faces.regularAt occurrence.face) classified.side := classified.2.val

/-- The classification stores the exact original side-cache result. -/
theorem neighbor_eq (classified : occurrence.Classification neighbors) :
    classified.neighbor =
      FaceNeighbors.get (NeighborBank.get neighbors occurrence.face) classified.side :=
  classified.2.property

/-- An adjacent target's actual complete boundary contains the same original oppositely oriented coordinate subedge. -/
@[expose] def AdjacentBoundary (classified : occurrence.Classification neighbors) : Prop :=
  match classified.neighbor.geometry with
  | .adjacent other _ _ => occurrence.key.swap ∈ PreparedBoxBoundary.boundaryEdges chosenDepth other.box
  | .exterior _ => True

/-- The original retained side matching constructs the adjacent occurrence membership at the same common depth. -/
theorem adjacent_boundary (classified : occurrence.Classification neighbors) : classified.AdjacentBoundary := by
  unfold AdjacentBoundary
  cases classified.neighbor.geometry with
  | adjacent other member matching =>
      exact classified.side.opposite_mem_boundary chosenDepth matching classified.side_member
  | exterior equal => exact True.intro

/-- Both actual endpoints of an ambient occurrence retain the original selected frame coordinate. -/
@[expose] def ExteriorBoundary (classified : occurrence.Classification neighbors) : Prop :=
  match classified.neighbor.geometry with
  | .adjacent _ _ _ => True
  | .exterior _ => classified.side.FrameEdge
      (bank.ambient) occurrence.key

/-- An original ambient-side classification constructs both actual endpoint equalities internally. -/
theorem exterior_boundary (classified : occurrence.Classification neighbors) : classified.ExteriorBoundary := by
  unfold ExteriorBoundary
  cases classified.neighbor.geometry with
  | adjacent other member matching => exact True.intro
  | exterior equal =>
      exact classified.side.edges_on_frame chosenDepth
        (faces.regularAt occurrence.face).cell.box_proper classified.side_member equal

/-- The actual indexed regular or branch-hole target contains the opposite subedge, or the source lies on its frame.

The adjacent branches use the retained analytic-cache position and its exact
cell equality. The exterior branch retains both original frame endpoint
equalities. Each conclusion concerns the same original coordinate occurrence.
-/
@[expose] def TargetBoundary (classified : occurrence.Classification neighbors) : Prop :=
  match classified.neighbor with
  | ⟨.adjacent _ _ _, .regular position _⟩ => occurrence.key.swap ∈
      PreparedBoxBoundary.boundaryEdges chosenDepth (faces.regulars[position.val]'position.isLt).cell.box
  | ⟨.adjacent _ _ _, .hole position _⟩ => occurrence.key.swap ∈
      PreparedBoxBoundary.boundaryEdges chosenDepth (faces.holes[position.val]'position.isLt).cell.box
  | ⟨.exterior _, _⟩ => classified.side.FrameEdge
      (bank.ambient) occurrence.key

/-- Transport the opposite occurrence to its original bounded analytic-cache owner in every classification case. -/
theorem target_boundary (classified : occurrence.Classification neighbors) : classified.TargetBoundary := by
  unfold TargetBoundary
  cases classified.neighbor with
  | mk geometry location =>
      cases geometry with
      | adjacent other member matching =>
          cases location with
          | regular position equal =>
              cases equal
              exact classified.side.opposite_mem_boundary chosenDepth matching classified.side_member
          | hole position equal =>
              cases equal
              exact classified.side.opposite_mem_boundary chosenDepth matching classified.side_member
      | exterior equal =>
          exact classified.side.edges_on_frame chosenDepth
            (faces.regularAt occurrence.face).cell.box_proper classified.side_member equal

/-- The same stored side classification has a branch-hole or frame target rather than a regular target. -/
@[expose] def NotRegular (classified : occurrence.Classification neighbors) : Prop :=
  match classified.neighbor with
  | ⟨.adjacent _ _ _, .regular _ _⟩ => False
  | ⟨.adjacent _ _ _, .hole _ _⟩ => True
  | ⟨.exterior _, _⟩ => True

/-- A bounded original branch-hole target with its exact cached location and opposite coordinate occurrence. -/
@[expose] def HoleTarget (classified : occurrence.Classification neighbors)
    (position : Fin faces.holes.length) : Prop :=
  match classified.neighbor with
  | ⟨.adjacent _ _ _, .hole original _⟩ => position = original ∧ occurrence.key.swap ∈
      PreparedBoxBoundary.boundaryEdges chosenDepth (faces.holes[position.val]'position.isLt).cell.box
  | ⟨.adjacent _ _ _, .regular _ _⟩ => False
  | ⟨.exterior _, _⟩ => False

/-- An actual frame classification retains both same original coordinate endpoints on its selected ambient side. -/
@[expose] def FrameTarget (classified : occurrence.Classification neighbors) : Prop :=
  match classified.neighbor with
  | ⟨.adjacent _ _ _, _⟩ => False
  | ⟨.exterior _, _⟩ => classified.side.FrameEdge
      (bank.ambient) occurrence.key

/-- The actual branch-hole or frame attachment belonging to the same stored side classification.

The hole branch keeps the original bounded hole-cache position, its exact
classification identity and opposite subedge. The frame branch keeps the
original selected side and both endpoint equalities through its parent.
-/
@[expose] def Attachment (classified : occurrence.Classification neighbors) : Type :=
  {position : Fin faces.holes.length // classified.HoleTarget position} ⊕
    {_unit : PUnit.{1} // classified.FrameTarget}

/-- Recover the same original hole or frame certificate after regular targets have been excluded. -/
def attachment (classified : occurrence.Classification neighbors) (notRegular : classified.NotRegular) :
    classified.Attachment := by
  have target := classified.target_boundary
  unfold NotRegular at notRegular
  unfold TargetBoundary at target
  unfold Attachment HoleTarget FrameTarget
  generalize neighborEqual : classified.neighbor = neighbor at notRegular target ⊢
  clear neighborEqual
  cases neighbor with
  | mk geometry location =>
      cases geometry with
      | adjacent other member matching =>
          cases location with
          | regular position equal => exact notRegular.elim
          | hole position equal => exact .inl ⟨position, rfl, target⟩
      | exterior equal => exact .inr ⟨⟨⟩, target⟩

/-- The actual stored seam connection for a regular target, with no additional data for a branch hole or frame.

A regular case retains the opposite occurrence at its identical bounded
analytic-cache face, both original signed entries, their actual orientation
and the exact position of the already materialized endpoint comparison.
-/
@[expose] def RegularSeam (classified : occurrence.Classification neighbors) (sewing : exteriors.Sewing) : Type 1 :=
  match classified.neighbor with
  | ⟨.adjacent _ _ _, .regular position _⟩ => sewing.SharedSeam occurrence position
  | ⟨.adjacent _ _ _, .hole _ _⟩ => PUnit
  | ⟨.exterior _, _⟩ => PUnit

/-- Find each regular target's opposite cached occurrence and stored comparison without preparing another seam. -/
def regularSeam (classified : occurrence.Classification neighbors) (sewing : exteriors.Sewing) :
    classified.RegularSeam sewing := by
  unfold RegularSeam
  cases classified.neighbor with
  | mk geometry location =>
      cases geometry with
      | adjacent other member matching =>
          cases location with
          | regular position equal =>
              cases equal
              exact sewing.sharedSeam occurrence position
                (classified.side.opposite_mem_boundary chosenDepth matching classified.side_member)
          | hole position equal => exact ⟨⟩
      | exterior equal => exact ⟨⟩

end Classification

end Exteriors.Occurrence

namespace Exteriors.Sewing

/-- One materialized side and original neighbor classification for every same retained exterior occurrence.

The existing complete occurrence cache supplies every bounded position.
Each result retains that exact occurrence and reads the same original
four-side neighbor bank; no exterior or geometric pairing is recomputed.
-/
@[expose] def Sides (sewing : exteriors.Sewing) (neighbors : faces.NeighborBank) : Type 1 :=
  DependentVector fun index => (sewing.occurrences[index.val]'index.isLt).Classification neighbors

/-- Materialize the original occurrence classifications once from the same complete sewing and side caches. -/
def classifySides (sewing : exteriors.Sewing) (neighbors : faces.NeighborBank) : sewing.Sides neighbors :=
  DependentVector.ofFn fun index => (sewing.occurrences[index.val]'index.isLt).classify neighbors

namespace Sides

variable {sewing : exteriors.Sewing} {neighbors : faces.NeighborBank}

/-- Read the same stored side classification of an original bounded exterior occurrence. -/
@[expose] def get (sides : sewing.Sides neighbors) (index : Fin sewing.occurrences.length) :
    (sewing.occurrences[index.val]'index.isLt).Classification neighbors := DependentVector.get sides index

/-- Every same retained side classification's regular-target connection into the original materialized seam bank. -/
@[expose] def RegularSeams (sides : sewing.Sides neighbors) : Type 2 :=
  DependentVector fun index => (sides.get index).RegularSeam sewing

/-- Materialize regular-target seam locations while reusing the existing occurrence and comparison caches. -/
def regularSeams (sides : sewing.Sides neighbors) : sides.RegularSeams :=
  DependentVector.ofFn fun index => (sides.get index).regularSeam sewing

/-- Read one same stored connection at its original side-classification position. -/
@[expose] def RegularSeams.get {sides : sewing.Sides neighbors} (seams : sides.RegularSeams)
    (index : Fin sewing.occurrences.length) : (sides.get index).RegularSeam sewing :=
  DependentVector.get seams index

end Sides

end Exteriors.Sewing

end PuncturedFaces.CellMeshes.Refinement

namespace LiftedMeshes.VertexPreparation

open PuncturedFaces.CellMeshes (Refinement)

variable {degree : Nat.Positive.RootDegree} {prepared : LiftedMeshes bank degree}
  {refinement : (depth : Nat) × Refinement prepared.cells depth}

/-- The retained original face-neighbor bank and every same cached exterior occurrence's side classification. -/
@[expose] def SidePreparation (realized : prepared.VertexPreparation refinement) : Type 1 :=
  (neighbors : prepared.faces.NeighborBank) × realized.sewn.2.Sides neighbors

/-- Construct the original side bank and classify all retained subedges from the same meshes and seam comparisons. -/
def prepareSides (realized : prepared.VertexPreparation refinement) (frame : AmbientFrame bank.grid) :
    realized.SidePreparation :=
  let neighbors := NeighborBank.ofFaces prepared.faces frame
  let sides := realized.sewn.2.classifySides neighbors
  ⟨neighbors, sides⟩

namespace SidePreparation

variable {realized : prepared.VertexPreparation refinement}

/-- Read the same retained original four-side face bank. -/
@[expose] def neighbors (preparedSides : realized.SidePreparation) := preparedSides.1

/-- Read the same materialized classifications of all original retained exterior occurrences. -/
@[expose] def sides (preparedSides : realized.SidePreparation) := preparedSides.2

end SidePreparation

end LiftedMeshes.VertexPreparation

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
