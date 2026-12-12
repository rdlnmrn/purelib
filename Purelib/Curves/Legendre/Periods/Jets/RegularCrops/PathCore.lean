module

public import
  Purelib.Curves.Legendre.Periods.Jets.RegularCrops.BoundaryJoins
import Purelib.Roots.OwnerTracePath.Concatenation
import Purelib.Roots.OwnerTraceReadings
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.Routes.Winding
import Purelib.Roots.SquareRoot.Grid.RootFrames
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Roots.Continuation

/-! # Ordered native paths from the same physical fragment and seam caches

Each part reads its already retained anchor bridge. Whole frame readbacks
and the same leaf's proved sheet agreement reindex its endpoints; no query,
Point, root comparison or face connector is prepared again. The parent
fold retains every internal seam, then the outer fold uses the SAME last
parent path and literal closing bridge. Primitive offsets and comparison
with a saved grid word remain separate from these native path operations.
-/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell

namespace PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

open Purelib
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits (PrimitiveAxes PrimitiveSplits)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List (DependentProduct)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces)
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (RequestedParents)

variable {parameter : Canonical} {frame : Paths.Frame parameter} {basis : Differential 1}
variable {count floor : Nat} {sheet : Fin 2}
variable {baseStart baseFinish : LiftedPoint 2} {original : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {targets : CellEndpoints.Targets original stage}

variable {branches : BranchIsolation.Data (Fibre.frameCurve frame)}
variable {higher : 1 < (Fibre.frameCurve frame).polynomial.natDegree}
variable {bank : BranchCellBank (Fibre.frameCurve frame) branches higher} {faces : PuncturedFaces bank}
variable {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {axes : PrimitiveAxes bank.grid}
variable {parents : List (CenteredEdge (Fibre.frameCurve frame) basis)} {splits : PrimitiveSplits axes parents}
variable (located : LocatedPrimitiveSplits axes splits)
variable (classified : LocatedPrimitiveSplits.Classifications faces located)
variable (regular : LocatedPrimitiveSplits.RegularLocations located faces classified)
variable {localCount : Nat} {target : Rational} (requests : RequestedParents localCount target parents)
variable (occurrences : DependentProduct parents (fun index =>
  ParentOccurrence (frame := frame) (basis := basis) (count := count) (floor := floor)
    (sheet := sheet) (targets := targets) (parents[index.val]'index.isLt)))
variable (domains : FaceDomainBank frames faces.regulars)

open Purelib.Data.Vector (DependentVector)

variable {located classified regular requests occurrences domains}
variable (kept : RegularCrops located classified regular requests occurrences domains)

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements (CenteredPathChain)
open Purelib.Curves.Hyperelliptic.Topology.PreparedRefinementRootChains (RootChain Named)

open Purelib.Roots.OwnerTracePath (OwnerPath)
open Purelib.Roots.OwnerTraceReadings (Owner)
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.ClearGrid.Cell (Contacts relativePotential)
open Purelib.Polynomial.Clearance.Box.Region (RegionClearance)
open Purelib.Polynomial.Geometry.Grid.Walks (Walk)
open Purelib.Polynomial.Winding.Polygon.Basic (chainRaw)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathWinding
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathWinding.ClearPath (rawWinding)

/-- Read the actual retained fragment cell anchor at the two original bounded occurrence indices. -/
@[expose] def anchor (index : Fin parents.length)
    (position : Fin (splits.partitionAt index).intervals.length) : Canonical :=
  (DependentProduct.get (splits.partitionAt index).intervals
    (DependentProduct.get parents regular index) position).val.face.cell.box.anchor

/-- Read the original lower Point's reached sheet in that SAME cell's shared grid frame. -/
@[expose] def anchorOwner (index : Fin parents.length)
    (position : Fin (splits.partitionAt index).intervals.length) :
    Owner ((Fibre.frameCurve frame).polynomial.eval
      (anchor (frame := frame) (basis := basis) (regular := regular) index position)) :=
  let location := (DependentProduct.get (splits.partitionAt index).intervals
    (DependentProduct.get parents regular index) position).val
  let lower := PrimitiveFragmentCells.regularAt (requests.get index) (located.fragmentsAt index)
    (located.classificationsAt faces classified index)
    (located.comparisonsAt requests classified kept.compared index) position location
    (DependentProduct.get (splits.partitionAt index).intervals
      (DependentProduct.get parents regular index) position).property
  (frames.frameAt location.face.cell.box.anchor (location.face.cell.anchor_mem location.face.member)).owners
    lower.compared.acquired.entry.sheet

/-- The actual cell's lower-end potential corrected by the SAME parent's preceding parameter winding. -/
private def potential (index : Fin parents.length)
    (position : Fin (splits.partitionAt index).intervals.length) : Int :=
  let parent := parents[index.val]'index.isLt
  let interval := (splits.partitionAt index).intervals[position.val]'position.isLt
  let location := (DependentProduct.get (splits.partitionAt index).intervals
    (DependentProduct.get parents regular index) position).val
  relativePotential location.face.cell (parent.edge.point interval.lower) -
    ClearSegment.intervalWinding parent.edge.localSegment 0 interval.lower

/-- The actual retained face clearance reads the source-parameter interval's original winding. -/
private theorem interval_potential (index : Fin parents.length)
    (position : Fin (splits.partitionAt index).intervals.length) :
    let parent := parents[index.val]'index.isLt
    let interval := (splits.partitionAt index).intervals[position.val]'position.isLt
    let location := (DependentProduct.get (splits.partitionAt index).intervals
      (DependentProduct.get parents regular index) position).val
    ClearSegment.intervalWinding parent.edge.localSegment
        interval.lower interval.upper =
      relativePotential location.face.cell (parent.edge.point interval.upper) -
        relativePotential location.face.cell (parent.edge.point interval.lower) := by
  let parent := parents[index.val]'index.isLt
  let interval := (splits.partitionAt index).intervals[position.val]'position.isLt
  let fragment := (located.fragmentsAt index).fragmentAt position
  let location := (DependentProduct.get (splits.partitionAt index).intervals
    (DependentProduct.get parents regular index) position).val
  let clearance := Eq.mp (congrArg (fun cell : ClearGrid.Cell (Fibre.frameCurve frame).polynomial
      (Cuts.Ambient (Fibre.frameCurve frame)) => RegionClearance (Fibre.frameCurve frame).polynomial cell.box)
    location.cell_eq) location.face.clearance
  have actual := fragment.interval_winding clearance
  have same := congrArg (fun cell : ClearGrid.Cell (Fibre.frameCurve frame).polynomial
      (Cuts.Ambient (Fibre.frameCurve frame)) =>
    relativePotential cell (parent.edge.point interval.upper) -
      relativePotential cell (parent.edge.point interval.lower)) location.cell_eq
  exact actual.trans same.symm

namespace Consecutive

variable {kept} {parentIndex : Fin parents.length}
variable {position : Fin ((splits.partitionAt parentIndex).intervals.length - 1)}
variable (step : Consecutive (kept := kept) (parentIndex := parentIndex) (position := position))

/-- Forward the SAME internal anchor bridge in the original common frame and actual lower-sheet indices. -/
def path : OwnerPath (Fibre.frameCurve frame).polynomial
    (anchor (frame := frame) (basis := basis) (regular := regular) parentIndex (leftSlot parentIndex position))
      (anchorOwner (kept := kept) parentIndex (leftSlot parentIndex position))
    (anchor (frame := frame) (basis := basis) (regular := regular) parentIndex (rightSlot parentIndex position))
      (anchorOwner (kept := kept) parentIndex (rightSlot parentIndex position)) := by
  let left := kept.leaf parentIndex (leftSlot parentIndex position)
  let leftRequest := PrimitiveFragmentCells.regularAt (requests.get parentIndex) (located.fragmentsAt parentIndex)
    (located.classificationsAt faces classified parentIndex)
    (located.comparisonsAt requests classified kept.compared parentIndex) (leftSlot parentIndex position)
    (DependentProduct.get (splits.partitionAt parentIndex).intervals
      (DependentProduct.get parents regular parentIndex) (leftSlot parentIndex position)).val
    (DependentProduct.get (splits.partitionAt parentIndex).intervals
      (DependentProduct.get parents regular parentIndex) (leftSlot parentIndex position)).property
  let rightRequest := PrimitiveFragmentCells.regularAt (requests.get parentIndex) (located.fragmentsAt parentIndex)
    (located.classificationsAt faces classified parentIndex)
    (located.comparisonsAt requests classified kept.compared parentIndex) (rightSlot parentIndex position)
    (DependentProduct.get (splits.partitionAt parentIndex).intervals
      (DependentProduct.get parents regular parentIndex) (rightSlot parentIndex position)).val
    (DependentProduct.get (splits.partitionAt parentIndex).intervals
      (DependentProduct.get parents regular parentIndex) (rightSlot parentIndex position)).property
  let first := (congrArg (fun sheet => leftRequest.compared.shared.models.frame.owners sheet)
    left.sheet_eq.symm).trans
    (congrArg (fun actual => actual.owners leftRequest.compared.acquired.entry.sheet)
      leftRequest.compared.shared.models.frame_eq)
  let last := congrArg (fun actual => actual.owners rightRequest.compared.acquired.entry.sheet)
    rightRequest.compared.shared.models.frame_eq
  exact step.bridge.val.reindexOwners first last

/-- Whole original-frame transport preserves every ordered vertex of the SAME retained internal bridge. -/
theorem path_vertices : step.path.vertices = step.bridge.val.vertices := by
  unfold path
  exact OwnerPath.reindexOwners_vertices _ _ _

local notation "leftLocation" =>
  Subtype.val (DependentProduct.get
    (Purelib.Geometry.Rectangle.AxisPartition.intervals (PrimitiveSplits.partitionAt splits parentIndex))
    (DependentProduct.get parents regular parentIndex) (leftSlot parentIndex position))
local notation "rightLocation" =>
  Subtype.val (DependentProduct.get
    (Purelib.Geometry.Rectangle.AxisPartition.intervals (PrimitiveSplits.partitionAt splits parentIndex))
    (DependentProduct.get parents regular parentIndex) (rightSlot parentIndex position))
local notation "leftFragment" => PrimitiveFragmentCells.fragmentAt
  (LocatedPrimitiveSplits.fragmentsAt located parentIndex) (leftSlot parentIndex position)

/-- The SAME internal native bridge reads the exact winding of its given saved contact walk. -/
theorem path_winding
    (contact : Contacts (leftLocation).face.cell (rightLocation).face.cell (leftFragment).last)
    (walk : Walk bank.grid (leftLocation).face.cell.box.anchor (rightLocation).face.cell.box.anchor)
    (walkEq : walk = contact.anchorWalk (leftLocation).face.member (rightLocation).face.member) :
    chainRaw (Fibre.frameCurve frame).polynomial
      (anchor (frame := frame) (basis := basis) (regular := regular) parentIndex (leftSlot parentIndex position))
      step.path.vertices = rawWinding walk.path :=
  (congrArg (chainRaw (Fibre.frameCurve frame).polynomial
      (anchor (frame := frame) (basis := basis) (regular := regular) parentIndex (leftSlot parentIndex position)))
    step.path_vertices).trans
    (ParentOccurrence.CroppedLeaf.Joined.winding_eq_contact (parameter := parameter) (frame := frame) (basis :=
      basis) (count := count)
      (floor := floor) (sheet := sheet) (targets := targets) (retainedJoin := step.seam.2)
      (contact := contact) (walk := walk) (walkEq := walkEq) (cached := step.bridge))

/-- Each actual internal bridge is the exact difference of the SAME two original corrected cell potentials. -/
private theorem path_difference :
    chainRaw (Fibre.frameCurve frame).polynomial
      (anchor (frame := frame) (basis := basis) (regular := regular) parentIndex (leftSlot parentIndex position))
      step.path.vertices =
        potential (frame := frame) (basis := basis) (regular := regular) parentIndex (leftSlot parentIndex position)
          -
          potential (frame := frame) (basis := basis) (regular := regular) parentIndex (rightSlot parentIndex
            position) := by
  let parent := parents[parentIndex.val]'parentIndex.isLt
  let first := (splits.partitionAt parentIndex).intervals[(leftSlot parentIndex position).val]'
    (leftSlot parentIndex position).isLt
  let last := (splits.partitionAt parentIndex).intervals[(rightSlot parentIndex position).val]'
    (rightSlot parentIndex position).isLt
  let firstFragment := (located.fragmentsAt parentIndex).fragmentAt (leftSlot parentIndex position)
  let lastFragment := (located.fragmentsAt parentIndex).fragmentAt (rightSlot parentIndex position)
  have actual := (congrArg (chainRaw (Fibre.frameCurve frame).polynomial
      (anchor (frame := frame) (basis := basis) (regular := regular) parentIndex (leftSlot parentIndex position)))
    step.path_vertices).trans
      (ParentOccurrence.CroppedLeaf.Joined.winding_eq_potentials (parameter := parameter) (frame := frame) (basis :=
        basis) (count := count)
      (floor := floor) (sheet := sheet) (targets := targets)
        (retainedJoin := step.seam.2) (cached := step.bridge))
  change chainRaw (Fibre.frameCurve frame).polynomial
      (anchor (frame := frame) (basis := basis) (regular := regular) parentIndex (leftSlot parentIndex position))
      step.path.vertices = relativePotential (leftLocation).face.cell firstFragment.last -
        relativePotential (rightLocation).face.cell lastFragment.first at actual
  rewrite [firstFragment.last_eq, lastFragment.first_eq] at actual
  have interval := interval_potential (frame := frame) (basis := basis) (regular := regular)
    parentIndex (leftSlot parentIndex position)
  have split := ClearSegment.intervalWinding_add parent.edge.localSegment
    0 first.lower first.upper
  have seam := (splits.partitionAt parentIndex).consecutive position.val (rightSlot parentIndex position).isLt
  have prefixEq := congrArg
    (ClearSegment.intervalWinding parent.edge.localSegment 0) seam
  change ClearSegment.intervalWinding parent.edge.localSegment 0 first.upper =
    ClearSegment.intervalWinding parent.edge.localSegment 0 last.lower at prefixEq
  rewrite [prefixEq] at split
  unfold potential
  change chainRaw (Fibre.frameCurve frame).polynomial
      (anchor (frame := frame) (basis := basis) (regular := regular) parentIndex (leftSlot parentIndex position))
      step.path.vertices =
    (relativePotential (leftLocation).face.cell (parent.edge.point first.lower) -
      ClearSegment.intervalWinding parent.edge.localSegment 0 first.lower) -
    (relativePotential (rightLocation).face.cell (parent.edge.point last.lower) -
      ClearSegment.intervalWinding parent.edge.localSegment 0 last.lower)
  dsimp only [parent, first, last] at actual interval split prefixEq ⊢
  omega0

end Consecutive

namespace ParentBank

variable {kept} (banked : ParentBank (kept := kept))

/-- The native first-to-last path type on the original selected endpoint roles of one retained parent. -/
@[expose] def Path (index : Fin parents.length) : Type :=
  OwnerPath (Fibre.frameCurve frame).polynomial
    (anchor (frame := frame) (basis := basis) (regular := regular) index (banked.first index).selected.position)
      (anchorOwner (kept := kept) index (banked.first index).selected.position)
    (anchor (frame := frame) (basis := basis) (regular := regular) index (banked.last index).selected.position)
      (anchorOwner (kept := kept) index (banked.last index).selected.position)

/-- Fold each already cached internal bridge once, keeping the original first and last interval roles. -/
def path (index : Fin parents.length) : Path (banked := banked) index := by
  let first := (banked.first index).selected.position
  let last := (banked.last index).selected.position
  let length := (splits.partitionAt index).intervals.length - 1
  have bounded : first.val + length < (splits.partitionAt index).intervals.length := by
    have initial := (banked.first index).position_zero
    have final := (banked.last index).position_last
    have present := last.isLt
    change (banked.first index).selected.position.val +
      ((splits.partitionAt index).intervals.length - 1) < (splits.partitionAt index).intervals.length
    omega0
  let joined := OwnerPath.concatenateTransitions (polynomial := (Fibre.frameCurve frame).polynomial)
    (points := anchor (frame := frame) (basis := basis) (regular := regular) index)
    (owners := anchorOwner (kept := kept) index)
    (parts := fun position => ((banked.internal index).val.get position).path) first length bounded
  have lastEq : (⟨first.val + length, bounded⟩ : Fin (splits.partitionAt index).intervals.length) = last := by
    apply Fin.ext
    have initial := (banked.first index).position_zero
    have final := (banked.last index).position_last
    change (banked.first index).selected.position.val +
      ((splits.partitionAt index).intervals.length - 1) = (banked.last index).selected.position.val
    omega0
  exact OwnerPath.castFinishIndex (polynomial := (Fibre.frameCurve frame).polynomial)
    (points := anchor (frame := frame) (basis := basis) (regular := regular) index)
    (owners := anchorOwner (kept := kept) index) lastEq joined

/-- The SAME parent path telescopes the corrected potentials of its actual first and final retained intervals. -/
private theorem path_difference (index : Fin parents.length) :
    chainRaw (Fibre.frameCurve frame).polynomial
      (anchor (frame := frame) (basis := basis) (regular := regular) index (banked.first index).selected.position)
      (path (banked := banked) index).vertices =
    potential (frame := frame) (basis := basis) (regular := regular) index (banked.first index).selected.position -
      potential (frame := frame) (basis := basis) (regular := regular) index (banked.last index).selected.position
        := by
  let first := (banked.first index).selected.position
  let last := (banked.last index).selected.position
  let points := anchor (frame := frame) (basis := basis) (regular := regular) index
  let owners := anchorOwner (kept := kept) index
  let parts := fun position => ((banked.internal index).val.get position).path
  let values := potential (frame := frame) (basis := basis) (regular := regular) index
  let length := (splits.partitionAt index).intervals.length - 1
  have bounded : first.val + length < (splits.partitionAt index).intervals.length := by
    have initial := (banked.first index).position_zero
    have final := (banked.last index).position_last
    have present := last.isLt
    change (banked.first index).selected.position.val +
      ((splits.partitionAt index).intervals.length - 1) < (splits.partitionAt index).intervals.length
    omega0
  have lastEq : (⟨first.val + length, bounded⟩ : Fin (splits.partitionAt index).intervals.length) = last := by
    apply Fin.ext
    have initial := (banked.first index).position_zero
    have final := (banked.last index).position_last
    change (banked.first index).selected.position.val +
      ((splits.partitionAt index).intervals.length - 1) = (banked.last index).selected.position.val
    omega0
  have joined := OwnerPath.concatenateTransitions_difference (polynomial := (Fibre.frameCurve frame).polynomial)
    (points :=
    points) (owners := owners) (parts := parts) values
    (fun position => Consecutive.path_difference (step := (banked.internal index).val.get position)) first length
      bounded
  have unchanged := OwnerPath.castFinishIndex_vertices (polynomial := (Fibre.frameCurve frame).polynomial) (points
    :=
    points) (owners := owners) lastEq
    (OwnerPath.concatenateTransitions (polynomial := (Fibre.frameCurve frame).polynomial) (points := points) (owners
      := owners)
      (parts := parts) first length bounded)
  have read := (congrArg (chainRaw (Fibre.frameCurve frame).polynomial (points first)) unchanged).trans joined
  have final := congrArg values lastEq
  change chainRaw (Fibre.frameCurve frame).polynomial (points first)
      (OwnerPath.castFinishIndex (polynomial := (Fibre.frameCurve frame).polynomial) (points := points) (owners :=
        owners) lastEq
        (OwnerPath.concatenateTransitions (polynomial := (Fibre.frameCurve frame).polynomial) (points := points)
          (owners :=
          owners) (parts := parts) first length bounded)).vertices = values first - values last
  exact read.trans (congrArg (fun value : Int => values first - value) final)

/-- The actual parent path reads its complete original source winding with the two true endpoint-cell potentials.

The original first/last fraction laws and exact interval-winding additivity
supply every endpoint term. Repeated or stationary physical coordinates
are kept as their original parameter occurrences; no primitive offset or
closed-path return is inferred from this scalar statement alone.
-/
theorem path_winding (index : Fin parents.length) :
    let parent := parents[index.val]'index.isLt
    chainRaw (Fibre.frameCurve frame).polynomial
        (anchor (frame := frame) (basis := basis) (regular := regular) index (banked.first index).selected.position)
        (path (banked := banked) index).vertices +
      relativePotential (banked.last index).selected.location.face.cell (parent.edge.point 1) =
    relativePotential (banked.first index).selected.location.face.cell (parent.edge.point 0) +
      ClearSegment.rawWinding parent.edge.localSegment := by
  let parent := parents[index.val]'index.isLt
  let first := (splits.partitionAt index).intervals[(banked.first index).selected.position.val]'
    (banked.first index).selected.position.isLt
  let last := (splits.partitionAt index).intervals[(banked.last index).selected.position.val]'
    (banked.last index).selected.position.isLt
  let front : Rational → Int := fun fraction =>
    relativePotential (banked.first index).selected.location.face.cell (parent.edge.point fraction)
  let back : Rational → Int := fun fraction =>
    relativePotential (banked.last index).selected.location.face.cell (parent.edge.point fraction)
  let winding : Rational → Rational → Int :=
    ClearSegment.intervalWinding parent.edge.localSegment
  have balance := path_difference (banked := banked) index
  change chainRaw (Fibre.frameCurve frame).polynomial
      (anchor (frame := frame) (basis := basis) (regular := regular) index (banked.first index).selected.position)
      (path (banked := banked) index).vertices =
    (front first.lower - winding 0 first.lower) - (back last.lower - winding 0 last.lower) at balance
  have lower : first.lower = 0 := (banked.first index).lower_eq
  have zero : winding 0 0 = 0 :=
    ClearSegment.intervalWinding_self parent.edge.localSegment 0
  rewrite [lower, zero] at balance
  have final := interval_potential (frame := frame) (basis := basis) (regular := regular)
    index (banked.last index).selected.position
  change winding last.lower last.upper = back last.upper - back last.lower at final
  have upper : last.upper = 1 := (banked.last index).upper_eq
  rewrite [upper] at final
  have split := ClearSegment.intervalWinding_add parent.edge.localSegment
    0 last.lower 1
  change winding 0 last.lower + winding last.lower 1 = winding 0 1 at split
  have full := ClearSegment.intervalWinding_zero_one parent.edge.localSegment
  change winding 0 1 =
    ClearSegment.rawWinding parent.edge.localSegment at full
  change chainRaw (Fibre.frameCurve frame).polynomial
      (anchor (frame := frame) (basis := basis) (regular := regular) index (banked.first index).selected.position)
      (path (banked := banked) index).vertices + back 1 = front 0 +
    ClearSegment.rawWinding parent.edge.localSegment
  omega0

/-- The complete actual parent-path bank with the whole original ordered-fold factory. -/
@[expose] def PathCache :=
  {value : DependentProduct parents (fun index => Path (banked := banked) index) //
    value = DependentProduct.ofFn parents (fun index => path (banked := banked) index)}

/-- Materialize each parent's native path once from the SAME retained internal comparison and bridge caches. -/
def paths : PathCache (banked := banked) :=
  let value := DependentProduct.ofFn parents (fun index => path (banked := banked) index)
  ⟨value, rfl⟩

/-- Read the whole original parent path through its exact retained product factory. -/
private theorem paths_get (native : PathCache (banked := banked)) (index : Fin parents.length) :
    DependentProduct.get parents native.val index = path (banked := banked) index :=
  (congrArg (fun stored : DependentProduct parents (fun index => Path (banked := banked) index) =>
    DependentProduct.get parents stored index) native.property).trans
      (DependentProduct.get_ofFn parents (fun index => path (banked := banked) index) index)

/-- The actual first-cell potential with the SAME full original source prefix removed. -/
private def sourcePotential (index : Fin parents.length) : Int :=
  let parent := parents[index.val]'index.isLt
  relativePotential (banked.first index).selected.location.face.cell (parent.edge.point 0) -
    LocatedPrimitiveSplits.sourceWinding (parents.take index.val)

section Adjacent

variable (position : Fin (parents.length - 1))
variable {sourceName finishName : Named} {start finish : LiftedPoint 2}
variable {geometry : CenteredPathChain parents (start := start) (finish := finish)}
variable {roots : RootChain parents sourceName finishName}

/-- Forward the actual adjacent-parent bridge with both original endpoints in their common grid frame. -/
def adjacentPath (step : Adjacent (banked := banked) (position := position) (geometry := geometry) (roots := roots))
  :
    OwnerPath (Fibre.frameCurve frame).polynomial
      (anchor (frame := frame) (basis := basis) (regular := regular) (Fin.mk position.val
        (Nat.lt_of_lt_of_le position.isLt (Nat.sub_le _ _)) : Fin parents.length) ((ParentBank.last
        (kept := kept) banked (Fin.mk position.val (Nat.lt_of_lt_of_le position.isLt
        (Nat.sub_le _ _)) : Fin parents.length))).selected.position)
        (anchorOwner (kept := kept) (Fin.mk position.val (Nat.lt_of_lt_of_le position.isLt
          (Nat.sub_le _ _)) : Fin parents.length) ((ParentBank.last (kept := kept) banked
          (Fin.mk position.val (Nat.lt_of_lt_of_le position.isLt
          (Nat.sub_le _ _)) : Fin parents.length))).selected.position)
      (anchor (frame := frame) (basis := basis) (regular := regular) (Fin.mk (position.val + 1)
        (Nat.add_lt_of_lt_sub position.isLt) : Fin parents.length) ((ParentBank.first
        (kept := kept) banked (Fin.mk (position.val + 1)
        (Nat.add_lt_of_lt_sub position.isLt) : Fin parents.length))).selected.position)
        (anchorOwner (kept := kept) (Fin.mk (position.val + 1)
          (Nat.add_lt_of_lt_sub position.isLt) : Fin parents.length) ((ParentBank.first
          (kept := kept) banked (Fin.mk (position.val + 1)
          (Nat.add_lt_of_lt_sub position.isLt) : Fin parents.length))).selected.position) := by
  let leftIndex :=
    (Fin.mk position.val (Nat.lt_of_lt_of_le position.isLt (Nat.sub_le _ _)) : Fin parents.length)
  let rightIndex :=
    (Fin.mk (position.val + 1) (Nat.add_lt_of_lt_sub position.isLt) : Fin parents.length)
  let leftEnd := ParentBank.last (kept := kept) banked leftIndex
  let rightEnd := ParentBank.first (kept := kept) banked rightIndex
  let first := (congrArg (fun sheet => (leftEnd).selected.request.compared.shared.models.frame.owners sheet)
    (leftEnd).selected.leaf.sheet_eq.symm).trans
    (congrArg (fun actual => actual.owners (leftEnd).selected.request.compared.acquired.entry.sheet)
      (leftEnd).selected.request.compared.shared.models.frame_eq)
  let last := congrArg (fun actual => actual.owners (rightEnd).selected.request.compared.acquired.entry.sheet)
    (rightEnd).selected.request.compared.shared.models.frame_eq
  exact step.bridge.val.reindexOwners first last

/-- Whole original-frame transport preserves every ordered vertex of the actual adjacent-parent bridge. -/
theorem adjacentPath_vertices (step : Adjacent (banked := banked) (position := position) (geometry := geometry)
  (roots := roots)) :
    (adjacentPath (banked := banked) (position := position) step).vertices = step.bridge.val.vertices := by
  unfold adjacentPath
  exact OwnerPath.reindexOwners_vertices _ _ _

/-- The actual adjacent native bridge reads the two original endpoint-cell potential terms. -/
private theorem adjacentPath_winding (step : Adjacent (banked := banked) (position := position) (geometry :=
  geometry) (roots := roots)) :
    chainRaw (Fibre.frameCurve frame).polynomial
        (anchor (frame := frame) (basis := basis) (regular := regular) (Fin.mk position.val
          (Nat.lt_of_lt_of_le position.isLt (Nat.sub_le _ _)) : Fin parents.length) ((ParentBank.last
          (kept := kept) banked (Fin.mk position.val (Nat.lt_of_lt_of_le position.isLt
          (Nat.sub_le _ _)) : Fin parents.length))).selected.position)
        (adjacentPath (banked := banked) (position := position) step).vertices =
      relativePotential ((ParentBank.last (kept := kept) banked (Fin.mk position.val
        (Nat.lt_of_lt_of_le position.isLt (Nat.sub_le _ _)) : Fin parents.length))).selected.location.face.cell
          ((parents[((Fin.mk position.val (Nat.lt_of_lt_of_le position.isLt
            (Nat.sub_le _ _)) : Fin parents.length)).val]'((Fin.mk position.val
            (Nat.lt_of_lt_of_le position.isLt (Nat.sub_le _ _)) : Fin parents.length)).isLt).edge.point 1) -
        relativePotential ((ParentBank.first (kept := kept) banked (Fin.mk (position.val + 1)
          (Nat.add_lt_of_lt_sub position.isLt) : Fin parents.length))).selected.location.face.cell
          ((parents[((Fin.mk (position.val + 1)
            (Nat.add_lt_of_lt_sub position.isLt) : Fin parents.length)).val]'((Fin.mk
            (position.val + 1)
            (Nat.add_lt_of_lt_sub position.isLt) : Fin parents.length)).isLt).edge.point 0) := by
  let leftIndex :=
    (Fin.mk position.val (Nat.lt_of_lt_of_le position.isLt (Nat.sub_le _ _)) : Fin parents.length)
  let rightIndex :=
    (Fin.mk (position.val + 1) (Nat.add_lt_of_lt_sub position.isLt) : Fin parents.length)
  let leftEnd := ParentBank.last (kept := kept) banked leftIndex
  let rightEnd := ParentBank.first (kept := kept) banked rightIndex
  have actual := (congrArg (chainRaw (Fibre.frameCurve frame).polynomial
      (anchor (frame := frame) (basis := basis) (regular := regular) leftIndex (leftEnd).selected.position))
    (adjacentPath_vertices (banked := banked) (position := position) step)).trans
      (ParentOccurrence.CroppedLeaf.Joined.winding_eq_potentials (parameter := parameter) (frame := frame) (basis :=
        basis) (count := count)
      (floor := floor) (sheet := sheet) (targets := targets)
        (retainedJoin := step.joined) (cached := step.bridge))
  have first := (leftEnd).selected.fragment.last_eq.trans
    (congrArg (parents[(leftIndex).val]'(leftIndex).isLt).edge.point (leftEnd).upper_eq)
  have last := (rightEnd).selected.fragment.first_eq.trans
    (congrArg (parents[(rightIndex).val]'(rightIndex).isLt).edge.point (rightEnd).lower_eq)
  exact actual.trans (congrArg₂ (fun first last : Int => first - last)
    (congrArg (relativePotential (leftEnd).selected.location.face.cell) first)
    (congrArg (relativePotential (rightEnd).selected.location.face.cell) last))

/-- One actual parent path and its retained outgoing seam read the difference of the original prefix potentials. -/
private theorem part_difference (native : PathCache (banked := banked))
    (adjacent : AdjacentBank (banked := banked) (geometry := geometry) (roots := roots)) :
    chainRaw (Fibre.frameCurve frame).polynomial
      (anchor (frame := frame) (basis := basis) (regular := regular) (Fin.mk position.val
        (Nat.lt_of_lt_of_le position.isLt (Nat.sub_le _ _)) : Fin parents.length)
        (banked.first (Fin.mk position.val (Nat.lt_of_lt_of_le position.isLt
          (Nat.sub_le _ _)) : Fin parents.length)).selected.position)
      ((DependentProduct.get parents native.val (Fin.mk position.val (Nat.lt_of_lt_of_le position.isLt
        (Nat.sub_le _ _)) : Fin parents.length)).append
        (adjacentPath (banked := banked) (position := position) (adjacent.val.get position))).vertices =
      sourcePotential (banked := banked) (Fin.mk position.val (Nat.lt_of_lt_of_le position.isLt
        (Nat.sub_le _ _)) : Fin parents.length) - sourcePotential (banked := banked) (Fin.mk
        (position.val + 1) (Nat.add_lt_of_lt_sub position.isLt) : Fin parents.length) := by
  let leftIndex :=
    (Fin.mk position.val (Nat.lt_of_lt_of_le position.isLt (Nat.sub_le _ _)) : Fin parents.length)
  let rightIndex :=
    (Fin.mk (position.val + 1) (Nat.add_lt_of_lt_sub position.isLt) : Fin parents.length)
  let current := parents[leftIndex.val]'leftIndex.isLt
  let front : Int := relativePotential (banked.first leftIndex).selected.location.face.cell
    (current.edge.point 0)
  let back : Int := relativePotential (banked.last leftIndex).selected.location.face.cell
    (current.edge.point 1)
  let next : Int := relativePotential (banked.first rightIndex).selected.location.face.cell
    ((parents[rightIndex.val]'rightIndex.isLt).edge.point 0)
  let part := DependentProduct.get parents native.val leftIndex
  let bridge := adjacentPath (banked := banked) (position := position) (adjacent.val.get position)
  have original := paths_get (banked := banked) native leftIndex
  have read := congrArg (fun actual : Path (banked := banked) leftIndex =>
    chainRaw (Fibre.frameCurve frame).polynomial
      (anchor (frame := frame) (basis := basis) (regular := regular) leftIndex
        (banked.first leftIndex).selected.position) actual.vertices) original
  change chainRaw (Fibre.frameCurve frame).polynomial
      (anchor (frame := frame) (basis := basis) (regular := regular) leftIndex
        (banked.first leftIndex).selected.position) part.vertices =
    chainRaw (Fibre.frameCurve frame).polynomial
      (anchor (frame := frame) (basis := basis) (regular := regular) leftIndex
        (banked.first leftIndex).selected.position) (path (banked := banked) leftIndex).vertices at read
  have parent := path_winding (banked := banked) leftIndex
  change chainRaw (Fibre.frameCurve frame).polynomial
      (anchor (frame := frame) (basis := basis) (regular := regular) leftIndex
        (banked.first leftIndex).selected.position) (path (banked := banked) leftIndex).vertices + back =
    front + ClearSegment.rawWinding current.edge.localSegment at parent
  have seam := adjacentPath_winding (banked := banked) (position := position) (adjacent.val.get position)
  change chainRaw (Fibre.frameCurve frame).polynomial
      (anchor (frame := frame) (basis := basis) (regular := regular) leftIndex
        (banked.last leftIndex).selected.position) bridge.vertices = back - next at seam
  have joined := RootPathTransport.OwnerPath.append_winding part bridge
  have prefixEq := LocatedPrimitiveSplits.sourceWinding_take_succ parents leftIndex
  change LocatedPrimitiveSplits.sourceWinding (parents.take rightIndex.val) =
    LocatedPrimitiveSplits.sourceWinding (parents.take leftIndex.val) +
      ClearSegment.rawWinding current.edge.localSegment at prefixEq
  change chainRaw (Fibre.frameCurve frame).polynomial
      (anchor (frame := frame) (basis := basis) (regular := regular) leftIndex
        (banked.first leftIndex).selected.position) (part.append bridge).vertices =
    (front - LocatedPrimitiveSplits.sourceWinding (parents.take leftIndex.val)) -
      (next - LocatedPrimitiveSplits.sourceWinding (parents.take rightIndex.val))
  omega0

end Adjacent

section Closing

variable (firstIndex lastIndex : Fin parents.length)
variable (atFirst : firstIndex.val = 0) (atLast : lastIndex.val + 1 = parents.length)
variable {root : Named} {point : LiftedPoint 2}
variable {geometry : CenteredPathChain parents (start := point) (finish := point)}
variable {roots : RootChain parents root root}

local notation "lastEnd" => ParentBank.last (kept := kept) banked lastIndex
local notation "firstEnd" => ParentBank.first (kept := kept) banked firstIndex

/-- Forward the SAME literal closing bridge with both distinct original endpoint roles retained. -/
def closingPath (step : Closing (banked := banked) (firstIndex := firstIndex) (lastIndex := lastIndex)
    (atFirst := atFirst) (atLast := atLast) (geometry := geometry) (roots := roots)) :
    OwnerPath (Fibre.frameCurve frame).polynomial
      (anchor (frame := frame) (basis := basis) (regular := regular) lastIndex (lastEnd).selected.position)
        (anchorOwner (kept := kept) lastIndex (lastEnd).selected.position)
      (anchor (frame := frame) (basis := basis) (regular := regular) firstIndex (firstEnd).selected.position)
        (anchorOwner (kept := kept) firstIndex (firstEnd).selected.position) := by
  let first := (congrArg (fun sheet => (lastEnd).selected.request.compared.shared.models.frame.owners sheet)
    (lastEnd).selected.leaf.sheet_eq.symm).trans
    (congrArg (fun actual => actual.owners (lastEnd).selected.request.compared.acquired.entry.sheet)
      (lastEnd).selected.request.compared.shared.models.frame_eq)
  let last := congrArg (fun actual => actual.owners (firstEnd).selected.request.compared.acquired.entry.sheet)
    (firstEnd).selected.request.compared.shared.models.frame_eq
  exact step.bridge.val.reindexOwners first last

/-- The literal same closing cache retains its complete ordered vertices after whole original-frame transport. -/
theorem closingPath_vertices (step : Closing (banked := banked) (firstIndex := firstIndex) (lastIndex := lastIndex)
    (atFirst := atFirst) (atLast := atLast) (geometry := geometry) (roots := roots)) :
    (closingPath (banked := banked) (firstIndex := firstIndex) (lastIndex := lastIndex)
    (atFirst := atFirst) (atLast := atLast) step).vertices = step.bridge.val.vertices := by
  unfold closingPath
  exact OwnerPath.reindexOwners_vertices _ _ _

/-- The SAME literal closing native bridge reads both original endpoint-cell potential terms. -/
private theorem closingPath_winding (step : Closing (banked := banked) (firstIndex := firstIndex) (lastIndex :=
  lastIndex)
    (atFirst := atFirst) (atLast := atLast) (geometry := geometry) (roots := roots)) :
    chainRaw (Fibre.frameCurve frame).polynomial
        (anchor (frame := frame) (basis := basis) (regular := regular) lastIndex (lastEnd).selected.position)
        (closingPath (banked := banked) (firstIndex := firstIndex) (lastIndex := lastIndex)
    (atFirst := atFirst) (atLast := atLast) step).vertices =
      relativePotential (lastEnd).selected.location.face.cell
          ((parents[lastIndex.val]'lastIndex.isLt).edge.point 1) -
        relativePotential (firstEnd).selected.location.face.cell
          ((parents[firstIndex.val]'firstIndex.isLt).edge.point 0) := by
  have actual := (congrArg (chainRaw (Fibre.frameCurve frame).polynomial
      (anchor (frame := frame) (basis := basis) (regular := regular) lastIndex (lastEnd).selected.position))
    (closingPath_vertices (banked := banked) (firstIndex := firstIndex) (lastIndex := lastIndex)
    (atFirst := atFirst) (atLast := atLast) step)).trans
      (ParentOccurrence.CroppedLeaf.Joined.winding_eq_potentials (parameter := parameter) (frame := frame) (basis :=
        basis) (count := count)
      (floor := floor) (sheet := sheet) (targets := targets)
        (retainedJoin := step.joined) (cached := step.bridge))
  have first := (lastEnd).selected.fragment.last_eq.trans
    (congrArg (parents[lastIndex.val]'lastIndex.isLt).edge.point (lastEnd).upper_eq)
  have last := (firstEnd).selected.fragment.first_eq.trans
    (congrArg (parents[firstIndex.val]'firstIndex.isLt).edge.point (firstEnd).lower_eq)
  exact actual.trans (congrArg₂ (fun first last : Int => first - last)
    (congrArg (relativePotential (lastEnd).selected.location.face.cell) first)
    (congrArg (relativePotential (firstEnd).selected.location.face.cell) last))

include atFirst atLast in
/-- Compose the retained parent paths and adjacent seams up to the SAME actual final parent source. -/
def prefixPath (native : PathCache (banked := banked)) (adjacent : AdjacentBank (banked := banked) (geometry :=
  geometry) (roots := roots)) :
    OwnerPath (Fibre.frameCurve frame).polynomial
      (anchor (frame := frame) (basis := basis) (regular := regular) firstIndex
        (banked.first firstIndex).selected.position)
        (anchorOwner (kept := kept) firstIndex (banked.first firstIndex).selected.position)
      (anchor (frame := frame) (basis := basis) (regular := regular) lastIndex
        (banked.first lastIndex).selected.position)
        (anchorOwner (kept := kept) lastIndex (banked.first lastIndex).selected.position) := by
  let points := fun index : Fin parents.length =>
    anchor (frame := frame) (basis := basis) (regular := regular) index (banked.first index).selected.position
  let owners := fun index : Fin parents.length => anchorOwner (kept := kept) index (banked.first
    index).selected.position
  let length := parents.length - 1
  have bounded : firstIndex.val + length < parents.length := by
    have present := lastIndex.isLt
    change firstIndex.val + (parents.length - 1) < parents.length
    omega0
  let joined := OwnerPath.concatenateTransitions (polynomial := (Fibre.frameCurve frame).polynomial) (points :=
    points) (owners
    := owners)
    (parts := fun position =>
      (DependentProduct.get parents native.val
        (⟨position.val, Nat.lt_of_lt_of_le position.isLt (Nat.sub_le _ _)⟩ : Fin parents.length)).append
        (adjacentPath (banked := banked) (position := position) (adjacent.val.get position))) firstIndex length
          bounded
  have lastEq : (⟨firstIndex.val + length, bounded⟩ : Fin parents.length) = lastIndex := by
    apply Fin.ext
    change firstIndex.val + (parents.length - 1) = lastIndex.val
    have present := lastIndex.isLt
    omega0
  exact OwnerPath.castFinishIndex (polynomial := (Fibre.frameCurve frame).polynomial) (points := points) (owners :=
    owners) lastEq joined

include atFirst atLast in
/-- The SAME retained parent-prefix path telescopes its actual original source-prefix potential. -/
private theorem prefixPath_difference (native : PathCache (banked := banked)) (adjacent : AdjacentBank (banked :=
  banked) (geometry := geometry) (roots := roots)) :
    chainRaw (Fibre.frameCurve frame).polynomial
      (anchor (frame := frame) (basis := basis) (regular := regular) firstIndex
        (banked.first firstIndex).selected.position)
      (prefixPath (banked := banked) (firstIndex := firstIndex) (lastIndex := lastIndex)
    (atFirst := atFirst) (atLast := atLast) native adjacent).vertices =
      sourcePotential (banked := banked) firstIndex - sourcePotential (banked := banked) lastIndex := by
  let points := fun index : Fin parents.length =>
    anchor (frame := frame) (basis := basis) (regular := regular) index (banked.first index).selected.position
  let owners := fun index : Fin parents.length => anchorOwner (kept := kept) index (banked.first
    index).selected.position
  let parts := fun position : Fin (parents.length - 1) =>
    (DependentProduct.get parents native.val
      (⟨position.val, Nat.lt_of_lt_of_le position.isLt (Nat.sub_le _ _)⟩ : Fin parents.length)).append
      (adjacentPath (banked := banked) (position := position) (adjacent.val.get position))
  let values := sourcePotential (banked := banked)
  let length := parents.length - 1
  have bounded : firstIndex.val + length < parents.length := by
    have present := lastIndex.isLt
    change firstIndex.val + (parents.length - 1) < parents.length
    omega0
  have lastEq : (⟨firstIndex.val + length, bounded⟩ : Fin parents.length) = lastIndex := by
    apply Fin.ext
    have present := lastIndex.isLt
    change firstIndex.val + (parents.length - 1) = lastIndex.val
    omega0
  have joined := OwnerPath.concatenateTransitions_difference (polynomial := (Fibre.frameCurve frame).polynomial)
    (points :=
    points) (owners := owners) (parts := parts) values
    (fun position => part_difference (banked := banked) (position := position) native adjacent) firstIndex length
      bounded
  have unchanged := OwnerPath.castFinishIndex_vertices (polynomial := (Fibre.frameCurve frame).polynomial) (points
    :=
    points) (owners := owners) lastEq
    (OwnerPath.concatenateTransitions (polynomial := (Fibre.frameCurve frame).polynomial) (points := points) (owners
      := owners)
      (parts := parts) firstIndex length bounded)
  have read := (congrArg (chainRaw (Fibre.frameCurve frame).polynomial (points firstIndex)) unchanged).trans joined
  have final := congrArg values lastEq
  change chainRaw (Fibre.frameCurve frame).polynomial (points firstIndex)
      (OwnerPath.castFinishIndex (polynomial := (Fibre.frameCurve frame).polynomial) (points := points) (owners :=
        owners) lastEq
        (OwnerPath.concatenateTransitions (polynomial := (Fibre.frameCurve frame).polynomial) (points := points)
          (owners :=
          owners) (parts := parts) firstIndex length bounded)).vertices =
    values firstIndex - values lastIndex
  exact read.trans (congrArg (fun value : Int => values firstIndex - value) final)

end Closing

section Closed

variable {root : Named} {point : LiftedPoint 2}
variable (geometry : CenteredPathChain parents (start := point) (finish := point))
variable (roots : RootChain parents root root)

/-- The actual native closed anchor path, or the original empty root comparison with no fabricated Point. -/
@[expose] def ClosedPath : Type :=
  match same : parents with
  | [] =>
      {value : NamedEquivalent root root //
        value = RootChain.emptyEquivalent
          (Eq.mp (congrArg (fun children : List (CenteredEdge (Fibre.frameCurve frame) basis) =>
            RootChain children root root) same) roots)}
  | _parent :: remaining =>
      let lengths := congrArg List.length same
      let index : Fin parents.length :=
        ⟨0, Eq.mpr (congrArg (fun length => 0 < length) lengths) (Nat.zero_lt_succ remaining.length)⟩
      OwnerPath (Fibre.frameCurve frame).polynomial
        (anchor (frame := frame) (basis := basis) (regular := regular) index (banked.first index).selected.position)
          (anchorOwner (kept := kept) index (banked.first index).selected.position)
        (anchor (frame := frame) (basis := basis) (regular := regular) index (banked.first index).selected.position)
          (anchorOwner (kept := kept) index (banked.first index).selected.position)

/-- Assemble the entire original-order native path from GIVEN internal, adjacent and closing caches.

The parent-path product is computed once. Every internal/adjacent bridge
is consumed at its original occurrence, and the SAME terminal parent cache
is followed by the retained literal closing bridge. The empty case reads
the existing emptyEquivalent; it selects no face, coordinate or Owner.
-/
def closedPath (joined : ClosedJoins (banked := banked) (geometry := geometry) (roots := roots)) : ClosedPath
  (banked := banked) (roots := roots) := by
  cases parents with
  | nil => exact joined.closing
  | cons parent remaining =>
      let first : Fin (parent :: remaining).length := ⟨0, Nat.zero_lt_succ remaining.length⟩
      let last : Fin (parent :: remaining).length := ⟨remaining.length, Nat.lt_succ_self remaining.length⟩
      let native := paths (banked := banked)
      let before := prefixPath (banked := banked) (firstIndex := first) (lastIndex := last) (atFirst := rfl) (atLast
        := rfl) native joined.adjacent
      let final := DependentProduct.get (parent :: remaining) native.val last
      let closing := closingPath (banked := banked) (firstIndex := first) (lastIndex := last) (atFirst := rfl)
        (atLast := rfl) joined.closing
      exact before.append (final.append closing)

namespace ClosedPath

/-- The exact original OwnerPath type at a supplied first-parent index and its retained first crop/frame.

This names the existing path carrier using the selected whole cell and
its original lower request's sheet. It constructs no path, frame or Owner.
-/
@[expose] def AtFirst (index : Fin parents.length) : Type :=
  let endpoint := banked.first index
  OwnerPath (Fibre.frameCurve frame).polynomial endpoint.selected.location.face.cell.box.anchor
    ((frames.frameAt endpoint.selected.location.face.cell.box.anchor
      (endpoint.selected.location.face.cell.anchor_mem endpoint.selected.location.face.member)).owners
        endpoint.selected.request.compared.acquired.entry.sheet)
    endpoint.selected.location.face.cell.box.anchor
      ((frames.frameAt endpoint.selected.location.face.cell.box.anchor
        (endpoint.selected.location.face.cell.anchor_mem endpoint.selected.location.face.member)).owners
          endpoint.selected.request.compared.acquired.entry.sheet)

/-- View the GIVEN native closed path at the supplied bounded zero index, preserving its complete original data.

Only equality elimination identifies the supplied Fin index with the
original match's zero index. The empty case consumes that index's actual
impossibility; no Point or Owner is selected there.
-/
def atFirst (native : ClosedPath (banked := banked) (roots := roots))
    (index : Fin parents.length) (atFirst : index.val = 0) : AtFirst (banked := banked) index := by
  clear geometry
  cases parents with
  | nil => exact Fin.elim0 index
  | cons parent remaining =>
      have same : index = (⟨0, Nat.zero_lt_succ remaining.length⟩ : Fin (parent :: remaining).length) :=
        Fin.ext atFirst
      cases same
      exact native

/-- Read the actual closed native path's winding; the literal empty word reads zero without selecting a Point. -/
def winding (native : ClosedPath (banked := banked) (roots := roots)) : Int := by
  cases parents with
  | nil => exact 0
  | cons parent remaining =>
      let first : Fin (parent :: remaining).length := ⟨0, Nat.zero_lt_succ remaining.length⟩
      exact chainRaw (Fibre.frameCurve frame).polynomial
        (anchor (frame := frame) (basis := basis) (regular := regular) first
          (banked.first first).selected.position) native.vertices

/-- The bounded first-index view reads exactly the winding of the SAME supplied native closed path. -/
theorem atFirst_winding (native : ClosedPath (banked := banked) (roots := roots))
    (index : Fin parents.length) (atFirst : index.val = 0) :
    chainRaw (Fibre.frameCurve frame).polynomial (banked.first index).selected.location.face.cell.box.anchor
      (ClosedPath.atFirst (banked := banked) (roots := roots) native index atFirst).vertices =
        winding (banked := banked) (geometry := geometry) (roots := roots) native := by
  cases parents with
  | nil => exact Fin.elim0 index
  | cons parent remaining =>
      have same : index = (⟨0, Nat.zero_lt_succ remaining.length⟩ : Fin (parent :: remaining).length) :=
        Fin.ext atFirst
      cases same
      rfl

end ClosedPath

/-- Seven scalar readings cancel the two endpoint potentials and retain the full signed source winding. -/
private theorem closed_balance
    {front middle back prior lastWinding prefixValue current retained gap tail total source : Int}
    (prefixEq : prefixValue = front - 0 - (middle - prior))
    (currentEq : current + back = middle + lastWinding)
    (retainedEq : retained = current)
    (gapEq : gap = back - front)
    (tailEq : tail = retained + gap)
    (totalEq : total = prefixValue + tail)
    (sourceEq : source = prior + lastWinding) : total = source := by
  omega0

/-- The whole native path has exactly the source winding of the SAME original closed parent list.

Internal and cross-parent endpoint-cell terms telescope, and the literal
closing bridge cancels the actual first/last terms. Every source parent,
including stationary and repeated occurrences, contributes its original
local-segment winding. The literal empty winding is zero and the returned
construction still retains its genuine emptyEquivalent without a Point.
-/
theorem closedPath_winding (joined : ClosedJoins (banked := banked) (geometry := geometry) (roots := roots)) :
    ClosedPath.winding (banked := banked) (geometry := geometry) (roots := roots)
      (closedPath (banked := banked) (geometry := geometry) (roots := roots) joined) =
      LocatedPrimitiveSplits.sourceWinding parents := by
  cases parents with
  | nil => rfl
  | cons parent remaining =>
      let first : Fin (parent :: remaining).length := ⟨0, Nat.zero_lt_succ remaining.length⟩
      let last : Fin (parent :: remaining).length := ⟨remaining.length, Nat.lt_succ_self remaining.length⟩
      let native := paths (banked := banked)
      let before := prefixPath (banked := banked) (firstIndex := first) (lastIndex := last) (atFirst := rfl) (atLast
        := rfl) native joined.adjacent
      let final := DependentProduct.get (parent :: remaining) native.val last
      let closing := closingPath (banked := banked) (firstIndex := first) (lastIndex := last) (atFirst := rfl)
        (atLast := rfl) joined.closing
      have prefixEq := prefixPath_difference (banked := banked) (firstIndex := first) (lastIndex := last) (atFirst :=
        rfl) (atLast := rfl) native joined.adjacent
      unfold sourcePotential at prefixEq
      have current := path_winding (banked := banked) last
      have retained := paths_get (banked := banked) native last
      have read := congrArg (fun actual : Path (banked := banked) last =>
        chainRaw (Fibre.frameCurve frame).polynomial
          (anchor (frame := frame) (basis := basis) (regular := regular) last
            (banked.first last).selected.position) actual.vertices) retained
      have ending := closingPath_winding (banked := banked) (firstIndex := first) (lastIndex := last) (atFirst :=
        rfl) (atLast := rfl) joined.closing
      have lastAppend := RootPathTransport.OwnerPath.append_winding final closing
      have complete := RootPathTransport.OwnerPath.append_winding
        before (final.append closing)
      have source := LocatedPrimitiveSplits.sourceWinding_take_succ (parent :: remaining) last
      change LocatedPrimitiveSplits.sourceWinding ((parent :: remaining).take (parent :: remaining).length) =
        LocatedPrimitiveSplits.sourceWinding ((parent :: remaining).take last.val) +
          ClearSegment.rawWinding
            ((parent :: remaining)[last.val]'last.isLt).edge.localSegment at source
      rewrite [List.take_length] at source
      change chainRaw (Fibre.frameCurve frame).polynomial
        (anchor (frame := frame) (basis := basis) (regular := regular) first
          (banked.first first).selected.position) (before.append (final.append closing)).vertices =
            LocatedPrimitiveSplits.sourceWinding (parent :: remaining)
      change chainRaw (Fibre.frameCurve frame).polynomial
          (anchor (frame := frame) (basis := basis) (regular := regular) first
            (banked.first first).selected.position) before.vertices =
        relativePotential (banked.first first).selected.location.face.cell (parent.edge.point 0) - 0 -
          (relativePotential (banked.first last).selected.location.face.cell
            (((parent :: remaining)[last.val]'last.isLt).edge.point 0) -
              LocatedPrimitiveSplits.sourceWinding ((parent :: remaining).take last.val)) at prefixEq
      exact closed_balance prefixEq current read ending lastAppend complete source

/-- Read the original source winding from a cached instance of the same native fold. -/
theorem cachedPath_winding
    (joined : ClosedJoins (banked := banked) (geometry := geometry) (roots := roots))
    (native : ClosedPath (banked := banked) (roots := roots))
    (factory : native = closedPath (banked := banked) (geometry := geometry) (roots := roots) joined) :
    ClosedPath.winding (banked := banked) (geometry := geometry) (roots := roots) native =
      LocatedPrimitiveSplits.sourceWinding parents := by
  exact (congrArg (ClosedPath.winding (banked := banked) (geometry := geometry) (roots := roots)) factory).trans
    (closedPath_winding (banked := banked) (geometry := geometry) (roots := roots) joined)

end Closed

end ParentBank

end PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

end Purelib.Curves.Legendre.Periods.Jets.Source.Cell

end
