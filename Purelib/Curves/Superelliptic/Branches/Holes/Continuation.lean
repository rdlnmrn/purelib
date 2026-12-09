module

public import Purelib.Curves.Superelliptic.Branches.Holes
import Purelib.Curves.Superelliptic.Branches.Mesh.Corners
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.RootIsolation.Power.Mesh.Edges
import Purelib.RootIsolation.Power.Grid.FrameBank
import Purelib.RootIsolation.Power.Grid.EdgeBank
import Purelib.Riemann.Meshes.GridLiftedDualSteps
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Vector.Dependent
import Purelib.Topology.Chain.PathBoundary.Cyclic

/-! Consecutive original inward hole occurrences continue through the same
local sheet on one side and through the retained grid-corner classifications
at a turn. The constructed bijection identifies actual mapped endpoints.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Fin.Cyclic
open Purelib.Polynomial
open Purelib.Geometry.Rectangle.Partition
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells} {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}

/-- The original counterclockwise hole side opposite this retained inward source occurrence. -/
@[expose] def side (boundary : exteriors.HoleBoundary neighbors hole) (index : Fin boundary.keys.length) : GridSide :=
  GridSide.edgeSide (boundary.keys[index.val]'index.isLt).swap

/-- The reversed original source key belongs to its same retained hole-side word. -/
theorem side_member (boundary : exteriors.HoleBoundary neighbors hole) (index : Fin boundary.keys.length) :
    (boundary.occurrence index).key.swap ∈
      (boundary.side index).edges cells.depth (faces.holes[hole.val]'hole.isLt).cell.box := by
  have member := boundary.key_hole_member index
  rewrite [boundary.key_eq index] at member ⊢
  exact GridSide.edgeSide_mem cells.depth _ (faces.holes[hole.val]'hole.isLt).cell.box_proper member

/-- Read the same original source cell corner facing a second hole-side line. -/
@[expose] def turnCorner (boundary : exteriors.HoleBoundary neighbors hole) (index : Fin boundary.keys.length)
    (other : GridSide) : refined.Corner :=
  let flags := (boundary.side index).neighborCorner other
  ⟨(boundary.occurrence index).face, flags.1, flags.2⟩

/-- Positions on one retained hole side select the same original neighbor corner facing a fixed second side. -/
theorem turnCorner_eq (boundary : exteriors.HoleBoundary neighbors hole) (first last : Fin boundary.keys.length)
    (other : GridSide) (sameSide : boundary.side first = boundary.side last) :
    boundary.turnCorner first other = boundary.turnCorner last other := by
  have sameFace : (boundary.occurrence first).face = (boundary.occurrence last).face :=
    (boundary.face_eq first).trans
      ((congrArg (fun direction => ((neighbors.get hole).get direction).val) sameSide).trans
        (boundary.face_eq last).symm)
  have faceStep := congrArg (fun face => (face, (boundary.side first).neighborCorner other)) sameFace
  have sideStep := congrArg (fun direction => ((boundary.occurrence last).face, direction.neighborCorner other))
    sameSide
  exact faceStep.trans sideStep

/-- Two distinct retained hole-side lines identify the actual corner of the original ordinary source cell. -/
theorem turnCorner_point (boundary : exteriors.HoleBoundary neighbors hole) (index : Fin boundary.keys.length)
    (other : GridSide) (different : boundary.side index ≠ other) {point : Gaussian.Basic.Canonical}
    (firstLine : (boundary.side index).OnLine (faces.holes[hole.val]'hole.isLt).cell.box point)
    (lastLine : other.OnLine (faces.holes[hole.val]'hole.isLt).cell.box point) :
    (boundary.turnCorner index other).point = point := by
  have matching := ((neighbors.get hole).get (boundary.side index)).property
  have corner := (boundary.side index).matching_corner other (faces.holes[hole.val]'hole.isLt).cell.box_proper
    different matching firstLine lastLine
  change (⟨if ((boundary.side index).neighborCorner other).1 then
      (faces.regularAt (boundary.occurrence index).face).cell.box.xUpper else
      (faces.regularAt (boundary.occurrence index).face).cell.box.xLower,
    if ((boundary.side index).neighborCorner other).2 then
      (faces.regularAt (boundary.occurrence index).face).cell.box.yUpper else
      (faces.regularAt (boundary.occurrence index).face).cell.box.yLower⟩ : Gaussian.Basic.Canonical) = point
  rewrite [boundary.face_eq index]
  exact corner.symm

/-- Transport between two meeting inward sources through their original signed move and cached corner relabelling.

On one side, the original move already has the next source's labels. At a
turn, the original two corner classifications relabel its target. The
coordinate meeting certificate keeps that relabelling at the same point.
-/
@[expose] def transport (boundary : exteriors.HoleBoundary neighbors hole) (first last : Fin boundary.keys.length)
    (continuous : (boundary.occurrence first).key.2 = (boundary.occurrence last).key.1) :
    Fin.Bijection degree.value degree.value :=
  let left := boundary.occurrence first
  let action := EdgeBank.signedMatching left.entry.1 left.entry.2
  if sameSide : boundary.side first = boundary.side last then action
  else
    let firstCorner := boundary.turnCorner first (boundary.side last)
    let lastCorner := boundary.turnCorner last (boundary.side first)
    have firstLines := (boundary.side first).edges_on_line cells.depth
      (faces.holes[hole.val]'hole.isLt).cell.box_proper (boundary.side_member first)
    have lastLines := (boundary.side last).edges_on_line cells.depth
      (faces.holes[hole.val]'hole.isLt).cell.box_proper (boundary.side_member last)
    have firstPoint : firstCorner.point = left.key.2 := boundary.turnCorner_point first (boundary.side last)
      sameSide firstLines.1 (continuous.symm ▸ lastLines.2)
    have lastPoint : lastCorner.point = (boundary.occurrence last).key.1 :=
      boundary.turnCorner_point last (boundary.side first)
        (Ne.symm sameSide) lastLines.2 (continuous ▸ firstLines.1)
    let relabel := firstCorner.transport lastCorner (firstPoint.trans (continuous.trans lastPoint.symm))
    relabel.comp action

/-- Along one original hole side, the computed source transport is its same retained signed move. -/
theorem transport_same (boundary : exteriors.HoleBoundary neighbors hole) (first last : Fin boundary.keys.length)
    (continuous : (boundary.occurrence first).key.2 = (boundary.occurrence last).key.1)
    (sameSide : boundary.side first = boundary.side last) :
    boundary.transport first last continuous =
      EdgeBank.signedMatching (boundary.occurrence first).entry.1 (boundary.occurrence first).entry.2 := by
  unfold transport
  rewrite [dite_eq_left sameSide]
  rfl

/-- At a side turn, the same signed move is followed by the original source inverse and target corner label maps. -/
theorem transport_turn (boundary : exteriors.HoleBoundary neighbors hole) (first last : Fin boundary.keys.length)
    (continuous : (boundary.occurrence first).key.2 = (boundary.occurrence last).key.1)
    (different : boundary.side first ≠ boundary.side last) (sheet : Fin degree.value) :
    (boundary.transport first last continuous).forward sheet =
      (boundary.turnCorner last (boundary.side first)).label
        ((boundary.turnCorner first (boundary.side last)).unlabel
          ((EdgeBank.signedMatching (boundary.occurrence first).entry.1
            (boundary.occurrence first).entry.2).forward sheet)) := by
  unfold transport
  rewrite [dite_eq_right different]
  rfl

variable {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}

/-- The original computed source transport with its coordinate meeting and literal indexed endpoint agreement. -/
@[expose] def Continuation (boundary : exteriors.HoleBoundary neighbors hole) (identified : sewing.Vertices vertices)
    (first last : Fin boundary.keys.length) : Type :=
  {matching : Fin.Bijection degree.value degree.value //
    (∃ continuous : (boundary.occurrence first).key.2 = (boundary.occurrence last).key.1,
      matching = boundary.transport first last continuous) ∧
    ∀ sheet : Fin degree.value,
      (identified.occurrenceEdge (boundary.occurrence first) sheet).finish =
        (identified.occurrenceEdge (boundary.occurrence last) (matching.forward sheet)).start}

/-- The original computed transport joins actual mapped indexed endpoints at every retained source sheet. -/
private theorem transport_endpoints (boundary : exteriors.HoleBoundary neighbors hole)
    (identified : sewing.Vertices vertices)
    (first last : Fin boundary.keys.length)
    (continuous : (boundary.occurrence first).key.2 = (boundary.occurrence last).key.1) (sheet : Fin degree.value) :
    (identified.occurrenceEdge (boundary.occurrence first) sheet).finish =
      (identified.occurrenceEdge (boundary.occurrence last)
        ((boundary.transport first last continuous).forward sheet)).start := by
  let left := boundary.occurrence first
  let right := boundary.occurrence last
  let action := EdgeBank.signedMatching left.entry.1 left.entry.2
  by_cases sameSide : boundary.side first = boundary.side last
  · have selected : boundary.transport first last continuous = action := by
      unfold transport
      rewrite [dite_eq_left sameSide]
      rfl
    rewrite [selected]
    have sameFace : left.face = right.face := (boundary.face_eq first).trans
      ((congrArg (fun direction => ((neighbors.get hole).get direction).val) sameSide).trans
        (boundary.face_eq last).symm)
    have middle := identified.pointMap_congr sameFace continuous
      (left.entry.1.signedLastMember left.entry.2) (right.entry.1.signedFirstMember right.entry.2)
      (action.forward sheet)
    have firstEndpoint := congrArg (identified.cellMap left.face)
      (left.entry.1.indexedEdge_endpoints left.entry.2 sheet).2
    have lastEndpoint := congrArg (identified.cellMap right.face)
      (right.entry.1.indexedEdge_endpoints right.entry.2 (action.forward sheet)).1
    exact firstEndpoint.trans (middle.trans lastEndpoint.symm)
  ·
    let firstCorner := boundary.turnCorner first (boundary.side last)
    let lastCorner := boundary.turnCorner last (boundary.side first)
    have firstLines := (boundary.side first).edges_on_line cells.depth
      (faces.holes[hole.val]'hole.isLt).cell.box_proper (boundary.side_member first)
    have lastLines := (boundary.side last).edges_on_line cells.depth
      (faces.holes[hole.val]'hole.isLt).cell.box_proper (boundary.side_member last)
    have firstPoint : firstCorner.point = left.key.2 := boundary.turnCorner_point first (boundary.side last)
      sameSide firstLines.1 (continuous.symm ▸ lastLines.2)
    have lastPoint : lastCorner.point = right.key.1 := boundary.turnCorner_point last (boundary.side first)
      (Ne.symm sameSide) lastLines.2 (continuous ▸ firstLines.1)
    have samePoint : firstCorner.point = lastCorner.point := firstPoint.trans (continuous.trans lastPoint.symm)
    let relabel := firstCorner.transport lastCorner samePoint
    have selected : boundary.transport first last continuous = relabel.comp action := by
      unfold transport
      rewrite [dite_eq_right sameSide]
      rfl
    rewrite [selected]
    have firstAligned := identified.pointMap_congr rfl firstPoint.symm
      (left.entry.1.signedLastMember left.entry.2) firstCorner.member (action.forward sheet)
    have middle := identified.corner_transport firstCorner lastCorner samePoint (action.forward sheet)
    have lastAligned := identified.pointMap_congr rfl lastPoint lastCorner.member
      (right.entry.1.signedFirstMember right.entry.2) (relabel.forward (action.forward sheet))
    have firstEndpoint := congrArg (identified.cellMap left.face)
      (left.entry.1.indexedEdge_endpoints left.entry.2 sheet).2
    have lastEndpoint := congrArg (identified.cellMap right.face)
      (right.entry.1.indexedEdge_endpoints right.entry.2 (relabel.forward (action.forward sheet))).1
    exact firstEndpoint.trans (firstAligned.trans (middle.trans (lastAligned.trans lastEndpoint.symm)))

/-- Retain the original computed source transport and certify its actual common indexed endpoint agreement.

The coordinate meeting certificate supplies the same original corner
relabelling. The retained equality identifies the actual computed matching,
so endpoint identifications alone cannot select another permutation.
-/
def connect (boundary : exteriors.HoleBoundary neighbors hole) (identified : sewing.Vertices vertices)
    (first last : Fin boundary.keys.length)
    (continuous : (boundary.occurrence first).key.2 = (boundary.occurrence last).key.1) :
    boundary.Continuation identified first last :=
  let matching := boundary.transport first last continuous
  ⟨matching, ⟨continuous, rfl⟩, fun sheet => boundary.transport_endpoints identified first last continuous sheet⟩

namespace Continuation

/-- Read the same retained source-to-source sheet bijection without reconstructing a corner relabelling. -/
@[expose] def matching {boundary : exteriors.HoleBoundary neighbors hole} {first last : Fin boundary.keys.length}
    (continuation : boundary.Continuation identified first last) : Fin.Bijection degree.value degree.value :=
  continuation.val

/-- Every retained source matching is the actual original move and corner transport at that same meeting point. -/
theorem matching_eq {boundary : exteriors.HoleBoundary neighbors hole} {first last : Fin boundary.keys.length}
    (continuation : boundary.Continuation identified first last)
    (continuous : (boundary.occurrence first).key.2 = (boundary.occurrence last).key.1) :
    continuation.matching = boundary.transport first last continuous := by
  obtain ⟨_, same⟩ := continuation.property.1
  exact same

/-- The actual original indexed edge endpoints agree at the same retained transported source label. -/
theorem edge_eq {boundary : exteriors.HoleBoundary neighbors hole} {first last : Fin boundary.keys.length}
    (continuation : boundary.Continuation identified first last) (sheet : Fin degree.value) :
    (identified.occurrenceEdge (boundary.occurrence first) sheet).finish =
      (identified.occurrenceEdge (boundary.occurrence last) (continuation.matching.forward sheet)).start :=
  continuation.property.2 sheet

end Continuation

/-- Every retained inward hole word has a strictly positive number of original coordinate occurrences. -/
theorem positive (boundary : exteriors.HoleBoundary neighbors hole) : 0 < boundary.keys.length := by
  rewrite [boundary.keys_length]
  exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)

/-- Advance one original bounded inward-word position, returning the final position to the same first occurrence. -/
@[expose] def next (boundary : exteriors.HoleBoundary neighbors hole) (index : Fin boundary.keys.length) :
    Fin boundary.keys.length := Successor.cyclicSuccessor boundary.positive index

/-- Every original inward source key meets its same actual cyclic successor in the retained closed hole word. -/
theorem key_adjacent (boundary : exteriors.HoleBoundary neighbors hole) (index : Fin boundary.keys.length) :
    (boundary.occurrence index).key.2 = (boundary.occurrence (boundary.next index)).key.1 :=
  (congrArg Prod.snd (boundary.key_eq index)).trans
    ((boundary.keys_closed.cyclic_get boundary.positive index).trans
      (congrArg Prod.fst (boundary.key_eq (boundary.next index))).symm)

/-- One stored source-sheet continuation for every original cyclic position of the same inward hole word. -/
@[expose] def Continuations (boundary : exteriors.HoleBoundary neighbors hole)
    (identified : sewing.Vertices vertices) : Type 1 :=
  DependentVector fun index => boundary.Continuation identified index (boundary.next index)

/-- Materialize all original cyclic continuations once from the same retained moves and corner classifications.

The original coordinate closure supplies every meeting-point equality,
including the last-to-first join. Each stored row retains the actual move
matching and, at a turn, the constructed original corner relabelling.
-/
def continueAll (boundary : exteriors.HoleBoundary neighbors hole) (identified : sewing.Vertices vertices) :
    boundary.Continuations identified :=
  DependentVector.ofFn fun index =>
    boundary.connect identified index (boundary.next index) (boundary.key_adjacent index)

namespace Continuations

/-- Read one same stored cyclic continuation without another side test or corner relabelling. -/
@[expose] def get {boundary : exteriors.HoleBoundary neighbors hole}
    (continuations : boundary.Continuations identified) (index : Fin boundary.keys.length) :
    boundary.Continuation identified index (boundary.next index) := DependentVector.get continuations index

end Continuations

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
