module

public import Purelib.Curves.Superelliptic.Branches.Holes.Lift
import Purelib.Curves.Superelliptic.Branches.Holes
import Purelib.Curves.Superelliptic.Branches.Holes.Continuation
import Purelib.RootIsolation.Power.Grid.FrameBank
import Purelib.RootIsolation.Power.Grid.EdgeBank
import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
import Purelib.Riemann.Meshes.GridLiftedDualSteps
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Data.List.Split.Map
import Purelib.Data.List.Map
import Purelib.Data.List.Append
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Fin.Bijection.Path

/-! The retained inward hole word splits into its original left, top,
right and bottom source segments. Every segment keeps its actual bounded
occurrences, exact directed coordinate word and shared positional endpoints.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.Geometry.Rectangle.Partition
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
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
  {boundary : exteriors.HoleBoundary neighbors hole}

/-- The same inward word traverses left upward, top rightward, right downward and bottom leftward in order. -/
theorem keys_sides (boundary : exteriors.HoleBoundary neighbors hole) :
    let box := (faces.holes[hole.val]'hole.isLt).cell.box
    boundary.keys = PreparedBoxBoundary.verticalEdges cells.depth box.xLower box.yLower box.yUpper ++
      (PreparedBoxBoundary.horizontalEdges cells.depth box.xLower box.xUpper box.yUpper ++
        (PreparedBoxBoundary.reverseEdges
          (PreparedBoxBoundary.verticalEdges cells.depth box.xUpper box.yLower box.yUpper) ++
          PreparedBoxBoundary.reverseEdges
            (PreparedBoxBoundary.horizontalEdges cells.depth box.xLower box.xUpper box.yLower))) := by
  rewrite [boundary.keys_eq, PreparedBoxBoundary.boundaryEdges, PreparedBoxBoundary.reverseEdges_append,
    PreparedBoxBoundary.reverseEdges_append, PreparedBoxBoundary.reverseEdges_append,
    PreparedBoxBoundary.reverseEdges_reverseEdges, PreparedBoxBoundary.reverseEdges_reverseEdges,
    Append.append_assoc, Append.append_assoc]
  rfl

/-- Every original source in a segment with one inward side readback has that same retained hole-side classification. -/
theorem side_of_mem (boundary : exteriors.HoleBoundary neighbors hole) (side : GridSide)
    {positions : List (Fin boundary.keys.length)}
    (readback : positions.map (fun index => (boundary.occurrence index).key) =
      PreparedBoxBoundary.reverseEdges (side.edges cells.depth (faces.holes[hole.val]'hole.isLt).cell.box))
    {index : Fin boundary.keys.length} (member : index ∈ positions) : boundary.side index = side := by
  have included : (boundary.occurrence index).key ∈
      PreparedBoxBoundary.reverseEdges (side.edges cells.depth (faces.holes[hole.val]'hole.isLt).cell.box) :=
    readback ▸ Map.mem_map_of_mem member
  have original := (PreparedBoxBoundary.mem_reverseEdges
    (side.edges cells.depth (faces.holes[hole.val]'hole.isLt).cell.box)
      (boundary.occurrence index).key.swap).mp included
  change GridSide.edgeSide (boundary.keys[index.val]'index.isLt).swap = side
  rewrite [← boundary.key_eq index]
  exact GridSide.edgeSide_eq side cells.depth _ (faces.holes[hole.val]'hole.isLt).cell.box_proper original

/-- The first retained positional source of a complete inward side has that same original side classification.

The exact side length is positive at every finite dyadic depth. Its
positional path therefore contains its original first source, whose key
has the displayed inward side readback.
-/
theorem side_start (boundary : exteriors.HoleBoundary neighbors hole) (side : GridSide)
    {positions : List (Fin boundary.keys.length)} {first last : Fin boundary.keys.length}
    (path : PathEndpoints (fun index => index) boundary.next positions first last)
    (readback : positions.map (fun index => (boundary.occurrence index).key) =
      PreparedBoxBoundary.reverseEdges (side.edges cells.depth (faces.holes[hole.val]'hole.isLt).cell.box)) :
    boundary.side first = side := by
  have length : positions.length = 2 ^ cells.depth :=
    (Map.length_map _ positions).symm.trans ((congrArg List.length readback).trans
      ((PreparedBoxBoundary.reverseEdges_length _).trans (side.edges_length cells.depth _)))
  have positive : 0 < positions.length := length.symm ▸ Nat.two_pow_pos cells.depth
  have member : first ∈ positions := by
    cases path with
    | nil => exact (Nat.lt_irrefl 0 positive).elim
    | cons _ => exact List.mem_cons_self
  exact boundary.side_of_mem side readback member

/-- A retained inward side segment composes its same original neighbor's cached coordinate transports in order.

The side readback identifies the actual cached ordinary neighbor at every
bounded source occurrence. Its signed matching agrees with lookup in that
same move bank, and mapping the retained keys preserves the complete fold.
-/
theorem side_matching (boundary : exteriors.HoleBoundary neighbors hole) (side : GridSide)
    (positions : List (Fin boundary.keys.length))
    (readback : positions.map (fun index => (boundary.occurrence index).key) =
      PreparedBoxBoundary.reverseEdges (side.edges cells.depth (faces.holes[hole.val]'hole.isLt).cell.box))
    (sheet : Fin degree.value) :
    (Fin.Bijection.along (fun index => EdgeBank.signedMatching
      (boundary.occurrence index).entry.1 (boundary.occurrence index).entry.2) positions).forward sheet =
      (Fin.Bijection.along (fun edge => EdgeBank.lookup edge.1 edge.2
        (refined.moves ((neighbors.get hole).get side).val).entries)
          (PreparedBoxBoundary.reverseEdges
            (side.edges cells.depth (faces.holes[hole.val]'hole.isLt).cell.box))).forward sheet := by
  let reading := fun index => (boundary.occurrence index).key
  let face := ((neighbors.get hole).get side).val
  let step := fun edge : PreparedBoxBoundary.Edge => EdgeBank.lookup edge.1 edge.2 (refined.moves face).entries
  have sameFace (index : Fin boundary.keys.length) (member : index ∈ positions) :
      (boundary.occurrence index).face = face :=
    (boundary.face_eq index).trans (congrArg (fun direction => ((neighbors.get hole).get direction).val)
      (boundary.side_of_mem side readback member))
  have retained : ∀ index ∈ positions, ∀ label,
      (EdgeBank.signedMatching (boundary.occurrence index).entry.1
        (boundary.occurrence index).entry.2).forward label = (step (reading index)).forward label := by
    intro index member label
    exact ((boundary.occurrence index).matching_lookup label).symm.trans
      (congrArg (fun source => (EdgeBank.lookup (reading index).1 (reading index).2
        (refined.moves source).entries).forward label) (sameFace index member))
  have actual := Fin.Bijection.along_congr _ _ positions retained sheet
  exact actual.trans ((Fin.Bijection.along_map step reading positions sheet).symm.trans
    (congrArg (fun word => (Fin.Bijection.along step word).forward sheet) readback))

variable {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {continuations : boundary.Continuations identified}

namespace Continuations

/-- A one-side positional block composes its original signed moves before its single terminal corner relabelling.

Every retained source position has the starting side, and the final
position belongs to a different side. Intermediate continuations therefore
use their actual signed moves. The terminal turn uses the same original
source inverse and target corner classifications, independently of where
the block is subdivided.
-/
theorem along_side (continuations : boundary.Continuations identified)
    {positions : List (Fin boundary.keys.length)} {first last : Fin boundary.keys.length}
    (path : PathEndpoints (fun index => index) boundary.next positions first last)
    (oneSide : ∀ index ∈ positions, boundary.side index = boundary.side first)
    (different : boundary.side first ≠ boundary.side last) (sheet : Fin degree.value) :
    (Fin.Bijection.along (fun index => (continuations.get index).matching) positions).forward sheet =
      (boundary.turnCorner last (boundary.side first)).label
        ((boundary.turnCorner first (boundary.side last)).unlabel
          ((Fin.Bijection.along (fun index => EdgeBank.signedMatching
            (boundary.occurrence index).entry.1 (boundary.occurrence index).entry.2) positions).forward sheet)) := by
  let raw := fun index => EdgeBank.signedMatching
    (boundary.occurrence index).entry.1 (boundary.occurrence index).entry.2
  change (Fin.Bijection.along (fun index => (continuations.get index).matching) positions).forward sheet =
    (boundary.turnCorner last (boundary.side first)).label
      ((boundary.turnCorner first (boundary.side last)).unlabel ((Fin.Bijection.along raw positions).forward sheet))
  revert oneSide different sheet
  induction path with
  | nil index =>
      intro _ different _
      exact (different rfl).elim
  | @cons index remaining last tail ih =>
      intro oneSide different sheet
      by_cases same : boundary.side index = boundary.side (boundary.next index)
      · have step : (continuations.get index).matching = raw index :=
          ((continuations.get index).matching_eq (boundary.key_adjacent index)).trans
            (boundary.transport_same index (boundary.next index) (boundary.key_adjacent index) same)
        have remainder := ih
          (fun next member => (oneSide next (List.mem_cons_of_mem index member)).trans same)
          (fun equal => different (same.trans equal)) ((raw index).forward sheet)
        have corners := boundary.turnCorner_eq index (boundary.next index) (boundary.side last) same
        rewrite [← same, ← corners] at remainder
        change (Fin.Bijection.along (fun index => (continuations.get index).matching) remaining).forward
          ((continuations.get index).matching.forward sheet) = _
        rewrite [step]
        exact remainder
      · have empty : remaining = [] := by
          cases remaining with
          | nil => rfl
          | cons next rest =>
              have nextPosition := tail.cons_start
              have onSide := oneSide next (List.mem_cons_of_mem index List.mem_cons_self)
              exact (same ((congrArg boundary.side nextPosition).trans onSide).symm).elim
        cases empty
        have finish := tail.nil_eq
        change (continuations.get index).matching.forward sheet =
          (boundary.turnCorner last (boundary.side index)).label
            ((boundary.turnCorner index (boundary.side last)).unlabel ((raw index).forward sheet))
        rewrite [(continuations.get index).matching_eq (boundary.key_adjacent index)]
        have actual := boundary.transport_turn index (boundary.next index) (boundary.key_adjacent index) same sheet
        exact actual.trans (congrArg (fun endpoint =>
          (boundary.turnCorner endpoint (boundary.side index)).label
            ((boundary.turnCorner index (boundary.side endpoint)).unlabel ((raw index).forward sheet))) finish)

/-- A complete inward side block follows its original cached neighbor transport and the same terminal corner turn.

The actual positional path and full side readback determine every source
classification. Its composed signed moves read the same neighbor bank,
and its final continuation relabels through the retained corner inverse
and target classification.
-/
theorem side_transport (continuations : boundary.Continuations identified) (side : GridSide)
    {positions : List (Fin boundary.keys.length)} {first last : Fin boundary.keys.length}
    (path : PathEndpoints (fun index => index) boundary.next positions first last)
    (readback : positions.map (fun index => (boundary.occurrence index).key) =
      PreparedBoxBoundary.reverseEdges (side.edges cells.depth (faces.holes[hole.val]'hole.isLt).cell.box))
    (different : side ≠ boundary.side last) (sheet : Fin degree.value) :
    (Fin.Bijection.along (fun index => (continuations.get index).matching) positions).forward sheet =
      (boundary.turnCorner last side).label
        ((boundary.turnCorner first (boundary.side last)).unlabel
          ((Fin.Bijection.along (fun edge => EdgeBank.lookup edge.1 edge.2
            (refined.moves ((neighbors.get hole).get side).val).entries)
              (PreparedBoxBoundary.reverseEdges
                (side.edges cells.depth (faces.holes[hole.val]'hole.isLt).cell.box))).forward sheet)) := by
  have firstSide := boundary.side_start side path readback
  have result := continuations.along_side path
    (fun index member => (boundary.side_of_mem side readback member).trans firstSide.symm)
    (fun equal => different (firstSide.symm.trans equal)) sheet
  rewrite [firstSide] at result
  exact result.trans (congrArg (fun label => (boundary.turnCorner last side).label
    ((boundary.turnCorner first (boundary.side last)).unlabel label))
      (boundary.side_matching side positions readback sheet))

end Continuations

namespace Continuations.Lift

/-- Reading every stored bounded source key in order recovers the same original inward coordinate word. -/
theorem positions_keys (lifted : continuations.Lift) :
    lifted.positions.map (fun index => (boundary.occurrence index).key) = boundary.keys := by
  rewrite [lifted.positions_eq, OfFn.Basic.map_ofFn]
  exact (OfFn.Basic.ofFn_congr (fun index => boundary.key_eq index)).trans (OfFn.Basic.ofFn_getElem boundary.keys)

/-- Four actual contiguous source segments, their directed side words and their same shared positional endpoints.

The original lift and its bounded position spine remain the owners. The
segments concatenate to that exact spine; every original occurrence keeps
its full key readback and belongs to its original positional path. Each
cut index retains the actual side at the start of its next segment.
-/
@[expose] def SideSegments (lifted : continuations.Lift) : Prop :=
  let box := (faces.holes[hole.val]'hole.isLt).cell.box
  let reading := fun index => (boundary.occurrence index).key
  ∃ (left top right bottom : List (Fin boundary.keys.length))
    (upperLeft upperRight lowerRight : Fin boundary.keys.length),
    lifted.positions = left ++ (top ++ (right ++ bottom)) ∧
    left.map reading = PreparedBoxBoundary.verticalEdges cells.depth box.xLower box.yLower box.yUpper ∧
    top.map reading = PreparedBoxBoundary.horizontalEdges cells.depth box.xLower box.xUpper box.yUpper ∧
    right.map reading = PreparedBoxBoundary.reverseEdges
      (PreparedBoxBoundary.verticalEdges cells.depth box.xUpper box.yLower box.yUpper) ∧
    bottom.map reading = PreparedBoxBoundary.reverseEdges
      (PreparedBoxBoundary.horizontalEdges cells.depth box.xLower box.xUpper box.yLower) ∧
    boundary.side ⟨0, boundary.positive⟩ = .left ∧ boundary.side upperLeft = .top ∧
    boundary.side upperRight = .right ∧ boundary.side lowerRight = .bottom ∧
    PathEndpoints (fun index => index) boundary.next left ⟨0, boundary.positive⟩ upperLeft ∧
    PathEndpoints (fun index => index) boundary.next top upperLeft upperRight ∧
    PathEndpoints (fun index => index) boundary.next right upperRight lowerRight ∧
    PathEndpoints (fun index => index) boundary.next bottom lowerRight ⟨0, boundary.positive⟩

/-- Split the same original bounded inward spine into its actual four ordered side paths without replacing an entry. -/
theorem side_segments (lifted : continuations.Lift) : lifted.SideSegments := by
  let reading := fun index => (boundary.occurrence index).key
  have readback := lifted.positions_keys.trans boundary.keys_sides
  obtain ⟨left, remaining, firstSplit, leftKeys, remainingKeys⟩ := Split.map_append reading lifted.positions readback
  obtain ⟨top, remaining, secondSplit, topKeys, remainingKeys⟩ := Split.map_append reading remaining remainingKeys
  obtain ⟨right, bottom, thirdSplit, rightKeys, bottomKeys⟩ := Split.map_append reading remaining remainingKeys
  have whole : lifted.positions = left ++ (top ++ (right ++ bottom)) :=
    firstSplit.trans (congrArg (List.append left) (secondSplit.trans (congrArg (List.append top) thirdSplit)))
  have original : PathEndpoints (fun index => index) boundary.next lifted.positions
      ⟨0, boundary.positive⟩ ⟨0, boundary.positive⟩ :=
    lifted.positions_eq.symm ▸ PathEndpoints.cyclic_indices boundary.positive
  obtain ⟨upperLeft, leftPath, remainingPath⟩ := PathEndpoints.split_append
    (first := left) (second := top ++ (right ++ bottom)) (whole ▸ original)
  obtain ⟨upperRight, topPath, remainingPath⟩ := PathEndpoints.split_append
    (first := top) (second := right ++ bottom) remainingPath
  obtain ⟨lowerRight, rightPath, bottomPath⟩ := PathEndpoints.split_append
    (first := right) (second := bottom) remainingPath
  have leftSide := boundary.side_start .left leftPath
    (leftKeys.trans (PreparedBoxBoundary.reverseEdges_reverseEdges _).symm)
  have topSide := boundary.side_start .top topPath
    (topKeys.trans (PreparedBoxBoundary.reverseEdges_reverseEdges _).symm)
  have rightSide := boundary.side_start .right rightPath rightKeys
  have bottomSide := boundary.side_start .bottom bottomPath bottomKeys
  exact ⟨left, top, right, bottom, upperLeft, upperRight, lowerRight, whole,
    leftKeys, topKeys, rightKeys, bottomKeys, leftSide, topSide, rightSide, bottomSide,
    leftPath, topPath, rightPath, bottomPath⟩

end Continuations.Lift

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
