module

public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Joins
import Purelib.Roots.SquareRoot.Grid.Walk.OwnerPath
public import Purelib.Polynomial.Geometry.Grid.CellContacts.Routes.Winding
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries.Interior
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.LoopMonodromy
import Purelib.Polynomial.Winding.Polygon.Stationary
import Purelib.Curves.Hyperelliptic.Paths.ClearBoxPathWinding
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Roots.Continuation

/-! # Actual source-seam paths between the retained regular-cell anchors

The left upper acquisition and right lower acquisition supply their old
anchor/Point connectors. The real source-seam OwnerJoin joins those exact
Point Owners. Their retained path has the winding of the given original
contact walk, deriving that walk's actual sheet transition without another
corner route, root selection, query or analytic-domain construction.
-/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell

namespace PreparedParents.Trace.Physical.Spine.Sources.ParentOccurrence.CroppedLeaf.Joined

open Purelib
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits (PrimitiveAxes)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells (PrimitiveFragmentCell)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.PrimitiveFragmentCell (RegularRequest)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.PrimitiveFragmentCell.RegularRequest
  (UpperEndpoint)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Polynomial.Winding.Polygon.Basic (chainRaw)
open Purelib.Curves.Hyperelliptic.Integration.PreparedConstantModels (PreparedEdge)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces RegularLocation)
open Purelib.Roots.OwnerTracePath (OwnerPath)
open Purelib.Roots.Continuation.PreparedSubdivisionTrace.PreparedTraceBudget.Trace (CropComparisons)
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (LocalRequest)

variable {parameter : Canonical} {frame : Paths.Frame parameter} {basis : Differential 1}
variable {count floor : Nat} {sheet : Fin 2}
variable {baseStart baseFinish : LiftedPoint 2} {original : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {targets : CellEndpoints.Targets original stage}
variable {parent : CenteredEdge (Fibre.frameCurve frame) basis}
variable (occurrence : ParentOccurrence (frame := frame) (basis := basis) (count := count) (floor := floor)
  (sheet := sheet) (targets := targets) parent)
variable {branches : BranchIsolation.Data (Fibre.frameCurve frame)}
variable {higher : 1 < (Fibre.frameCurve frame).polynomial.natDegree}
variable {bank : BranchCellBank (Fibre.frameCurve frame) branches higher} {faces : PuncturedFaces bank}
variable {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {axes : PrimitiveAxes bank.grid}
variable {localCount : Nat} {target : Rational} {request : LocalRequest parent localCount target}
variable {cuts : List Rational} {partition : AxisPartition 0 1 cuts} {interval : Interval}
variable {domains : FaceDomainBank frames faces.regulars}
variable {fragment : PrimitiveFragmentCell axes parent partition interval}
variable {location : RegularLocation faces.regulars fragment.cell}
variable {retained : RegularRequest domains request fragment location}

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries.FaceModels (Entry)
open Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements (CenteredPathChain)
open Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot (ContinuedNeighborhood)
open Purelib.Roots.OwnerTraceReadings (OwnerJoin)
open Purelib.Curves.Hyperelliptic.Topology.PreparedRefinementRootChains (RootChain Named)
open Purelib.Curves.Hyperelliptic.Topology.PreparedBankRootChains.RootChain (castChildren)

variable {occurrence}

variable {rightParent : CenteredEdge (Fibre.frameCurve frame) basis}
variable {rightCount : Nat} {rightTarget : Rational}
variable {rightRequest : LocalRequest rightParent rightCount rightTarget}
variable {rightCuts : List Rational} {rightPartition : AxisPartition 0 1 rightCuts} {rightInterval : Interval}
variable {rightFragment : PrimitiveFragmentCell axes rightParent rightPartition rightInterval}
variable {rightLocation : RegularLocation faces.regulars rightFragment.cell}
variable {rightRetained : RegularRequest domains rightRequest rightFragment rightLocation}
variable {rightOccurrence : ParentOccurrence (frame := frame) (basis := basis) (count := count) (floor := floor)
  (sheet := sheet) (targets := targets) rightParent}
variable (left : CroppedLeaf occurrence retained) (right : CroppedLeaf rightOccurrence rightRetained)

open Purelib.Polynomial.Geometry.Grid.ClearGrid (Cell)
open Purelib.Polynomial.Geometry.Grid.ClearGrid.Cell (Contacts relativePotential)
open Purelib.Polynomial.Geometry.Grid.Walks (Walk)
open Purelib.Polynomial.Geometry.Grid.FromStates (ContainsVertex)
open Purelib.Polynomial.Winding.Polygon.Stationary (chainRaw_cons_self)
open Purelib.Roots.OwnerTracePath (OwnerLink)
open Purelib.Roots.OwnerTraceReadings (Owner)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathWinding.ClearPath (rawWinding)
open Purelib.Curves.Hyperelliptic.Paths.ClearBoxPathWinding.ClearBoxPaths (windingPotential)
open Purelib.Roots.SquareRoot.Grid
open Purelib.Curves.Hyperelliptic.RootContinuation

variable {left right}
variable {pointEq : fragment.last = rightFragment.first}
variable {comparison : NamedEquivalent left.upper.sample.certificate.value.name
  rightRetained.sample.certificate.value.name}
variable (retainedJoin : Joined left pointEq comparison)

/-- Connect the actual two face anchors through their retained source-seam Point Owners.

The existing outward and inward transport caches remain the two moving
parts. The supplied genuine source-seam join is the only middle link.
Whole Point/Owner transport changes its exact physical start index only.
-/
def anchorPath : OwnerPath (Fibre.frameCurve frame).polynomial
    location.face.cell.box.anchor
      (retained.compared.shared.models.frame.owners left.upper.acquired.entry.sheet)
    rightLocation.face.cell.box.anchor
      (rightRetained.compared.shared.models.frame.owners rightRetained.compared.acquired.entry.sheet) :=
  let incoming := rightRetained.sampleToAnchor.castEndpoints pointEq.symm rfl retainedJoin.owner_heq HEq.rfl
  let seam := OwnerPath.cons
    (OwnerLink.stationary (Fibre.frameCurve frame).polynomial fragment.last retainedJoin.joined)
    (OwnerPath.nil fragment.last retainedJoin.sample.owner)
  left.upper.acquired.anchorToOwner.append (seam.append incoming)

/-- Exact endpoint/Owner transport preserves the path's actual raw winding. -/
theorem cast_winding {first last nextFirst nextLast : Canonical}
    {firstOwner : Owner ((Fibre.frameCurve frame).polynomial.eval first)}
    {lastOwner : Owner ((Fibre.frameCurve frame).polynomial.eval last)}
    {nextFirstOwner : Owner ((Fibre.frameCurve frame).polynomial.eval nextFirst)}
    {nextLastOwner : Owner ((Fibre.frameCurve frame).polynomial.eval nextLast)}
    (firstEq : first = nextFirst) (lastEq : last = nextLast)
    (firstOwnerEq : HEq firstOwner nextFirstOwner) (lastOwnerEq : HEq lastOwner nextLastOwner)
    (path : OwnerPath (Fibre.frameCurve frame).polynomial first firstOwner last lastOwner) :
    chainRaw (Fibre.frameCurve frame).polynomial nextFirst
      (path.castEndpoints firstEq lastEq firstOwnerEq lastOwnerEq).vertices =
        chainRaw (Fibre.frameCurve frame).polynomial first path.vertices := by
  cases firstEq
  cases lastEq
  exact congrArg (chainRaw (Fibre.frameCurve frame).polynomial first)
    (OwnerPath.castEndpoints_vertices rfl rfl firstOwnerEq lastOwnerEq path)

/-- The real source-seam path retains both old route windings and the genuine zero-winding stationary join. -/
theorem anchorPath_winding :
    chainRaw (Fibre.frameCurve frame).polynomial location.face.cell.box.anchor
      retainedJoin.anchorPath.vertices = rawWinding left.upper.acquired.outward.path +
        rawWinding rightRetained.compared.acquired.inward.path := by
  let incoming := rightRetained.sampleToAnchor.castEndpoints pointEq.symm rfl retainedJoin.owner_heq HEq.rfl
  let seam := OwnerPath.cons
    (OwnerLink.stationary (Fibre.frameCurve frame).polynomial fragment.last retainedJoin.joined)
    (OwnerPath.nil fragment.last retainedJoin.sample.owner)
  have inward : chainRaw (Fibre.frameCurve frame).polynomial fragment.last incoming.vertices =
      rawWinding rightRetained.compared.acquired.inward.path :=
    (cast_winding pointEq.symm rfl retainedJoin.owner_heq HEq.rfl rightRetained.sampleToAnchor).trans
      rightRetained.sampleToAnchor_winding
  have stationary : chainRaw (Fibre.frameCurve frame).polynomial fragment.last seam.vertices = 0 := by
    change chainRaw (Fibre.frameCurve frame).polynomial fragment.last [fragment.last] = 0
    rewrite [chainRaw_cons_self (Fibre.frameCurve frame).polynomial fragment.last
      left.upper.sample.owner.parameterNonzero []]
    rfl
  change chainRaw (Fibre.frameCurve frame).polynomial location.face.cell.box.anchor
    (left.upper.acquired.anchorToOwner.append (seam.append incoming)).vertices = _
  rewrite [RootPathTransport.OwnerPath.append_winding, RootPathTransport.OwnerPath.append_winding,
    left.upper.acquired.anchorToOwner_winding, stationary, inward, Int.zero_add]
  rfl

/-- The complete physical source-seam path and its whole factory, ready to be forwarded unchanged. -/
@[expose] def AnchorBridge :=
  {value : OwnerPath (Fibre.frameCurve frame).polynomial
      location.face.cell.box.anchor
        (retained.compared.shared.models.frame.owners left.upper.acquired.entry.sheet)
      rightLocation.face.cell.box.anchor
        (rightRetained.compared.shared.models.frame.owners rightRetained.compared.acquired.entry.sheet) //
    value = retainedJoin.anchorPath}

/-- Construct and retain the source-seam path once from the supplied original endpoint and join caches. -/
def anchorBridge : AnchorBridge retainedJoin :=
  let path := retainedJoin.anchorPath
  ⟨path, rfl⟩

/-- The SAME native bridge has the exact discrepancy of its two original face-anchor potentials.

Both endpoint caches, clearances and their independent source Owners stay
unchanged. Each original route is read once in the proof; the scalar law
neither prepares a route nor substitutes a primitive offset or root sheet.
-/
theorem winding_eq_potentials (cached : AnchorBridge retainedJoin) :
    chainRaw (Fibre.frameCurve frame).polynomial location.face.cell.box.anchor cached.val.vertices =
      relativePotential location.face.cell fragment.last -
        relativePotential rightLocation.face.cell rightFragment.first := by
  have front := Curves.Hyperelliptic.Paths.ClearBoxPathWinding.Route.winding location.face.clearance
    (BranchIsolation.degreePositive (Fibre.frameCurve frame)) left.upper.acquired.outward
    location.face.cell.box.contains_anchor
  have back := Curves.Hyperelliptic.Paths.ClearBoxPathWinding.Route.winding rightLocation.face.clearance
    (BranchIsolation.degreePositive (Fibre.frameCurve frame)) rightRetained.compared.acquired.inward
    (rightFragment.regular_endpoints rightLocation).1
  have retained := (congrArg (fun path : OwnerPath (Fibre.frameCurve frame).polynomial
      location.face.cell.box.anchor
        (retained.compared.shared.models.frame.owners left.upper.acquired.entry.sheet)
      rightLocation.face.cell.box.anchor
        (rightRetained.compared.shared.models.frame.owners rightRetained.compared.acquired.entry.sheet) =>
      chainRaw (Fibre.frameCurve frame).polynomial location.face.cell.box.anchor path.vertices)
    cached.property).trans retainedJoin.anchorPath_winding
  unfold relativePotential
  rewrite [front, back] at retained
  omega0

variable (contact : Contacts location.face.cell rightLocation.face.cell fragment.last)
variable (walk : Walk bank.grid location.face.cell.box.anchor rightLocation.face.cell.box.anchor)
variable (walkEq : walk = contact.anchorWalk location.face.member rightLocation.face.member)

include contact walkEq in
/-- Actual face clearances identify the native source-seam path's winding with the SAME saved contact walk. -/
theorem winding_eq_contact (cached : AnchorBridge retainedJoin) :
    chainRaw (Fibre.frameCurve frame).polynomial location.face.cell.box.anchor cached.val.vertices =
      rawWinding walk.path := by
  have rightInside : rightLocation.face.cell.box.Contains fragment.last :=
    Eq.mpr (congrArg rightLocation.face.cell.box.Contains pointEq)
      (rightFragment.regular_endpoints rightLocation).1
  have front := Curves.Hyperelliptic.Paths.ClearBoxPathWinding.Route.winding location.face.clearance
    (BranchIsolation.degreePositive (Fibre.frameCurve frame)) left.upper.acquired.outward
    location.face.cell.box.contains_anchor
  have back := Curves.Hyperelliptic.Paths.ClearBoxPathWinding.Route.winding rightLocation.face.clearance
    (BranchIsolation.degreePositive (Fibre.frameCurve frame)) rightRetained.compared.acquired.inward
    (rightFragment.regular_endpoints rightLocation).1
  have raw := contact.anchorWalk_winding location.face.member rightLocation.face.member
    location.face.clearance rightLocation.face.clearance (BranchIsolation.degreePositive (Fibre.frameCurve frame))
    (fragment.regular_endpoints location).2 rightInside
  have retained := (congrArg (fun path : OwnerPath (Fibre.frameCurve frame).polynomial
      location.face.cell.box.anchor
        (retained.compared.shared.models.frame.owners left.upper.acquired.entry.sheet)
      rightLocation.face.cell.box.anchor
        (rightRetained.compared.shared.models.frame.owners rightRetained.compared.acquired.entry.sheet) =>
      chainRaw (Fibre.frameCurve frame).polynomial location.face.cell.box.anchor path.vertices)
    cached.property).trans retainedJoin.anchorPath_winding
  have saved := congrArg (fun value : Walk bank.grid location.face.cell.box.anchor
    rightLocation.face.cell.box.anchor => rawWinding value.path) walkEq
  have pointPotential := congrArg
    (windingPotential (Fibre.frameCurve frame).polynomial rightLocation.face.cell.box) pointEq
  rewrite [front, back, ← pointPotential] at retained
  exact retained.trans (by
    rewrite [saved, raw]
    omega0)

include contact walkEq in
/-- The actual source-seam path derives the saved mesh contact's genuine sheet transition.

Both old model frames are transported by their original whole frame
factories to the same retained grid frame. No numerical primitive offsets,
integrals, homology classes or canonical cut cycles are identified here.
-/
theorem target_eq (edges : RootEdgeBank frames) (cached : AnchorBridge retainedJoin) :
    EdgeBank.RootEdgeBank.target edges walk left.upper.acquired.entry.sheet =
      rightRetained.compared.acquired.entry.sheet := by
  let firstMember := location.face.cell.anchor_mem location.face.member
  let lastMember := rightLocation.face.cell.anchor_mem rightLocation.face.member
  let reference := (Curves.Hyperelliptic.Meshes.PuncturedGrid.LoopMonodromy.BranchCellBank.referenceAt bank
    location.face.cell.box.anchor firstMember).toLoop
  let firstOwner := congrArg (fun frame => frame.owners left.upper.acquired.entry.sheet)
    retained.compared.shared.models.frame_eq
  let lastOwner := congrArg (fun frame => frame.owners rightRetained.compared.acquired.entry.sheet)
    rightRetained.compared.shared.models.frame_eq
  let framed := cached.val.reindexOwners firstOwner lastOwner
  have winding := (congrArg (chainRaw (Fibre.frameCurve frame).polynomial location.face.cell.box.anchor)
    (OwnerPath.reindexOwners_vertices firstOwner lastOwner cached.val)).trans
      (winding_eq_contact retainedJoin contact walk walkEq cached)
  exact EdgeBank.RootEdgeBank.target_eq_of_ownerPath edges reference walk firstMember lastMember
    left.upper.acquired.entry.sheet rightRetained.compared.acquired.entry.sheet framed winding

end PreparedParents.Trace.Physical.Spine.Sources.ParentOccurrence.CroppedLeaf.Joined

end Purelib.Curves.Legendre.Periods.Jets.Source.Cell

end
