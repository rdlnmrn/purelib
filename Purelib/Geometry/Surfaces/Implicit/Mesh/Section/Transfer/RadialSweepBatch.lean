module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialSweep
import Purelib.Data.List.Membership
import Purelib.Data.List.FilterMap
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Stage.Batch
import Purelib.Topology.Surface.Triangulation.Link

/-! # Batched conformance of a rooted source mesh to centered target cones -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.RadialSweep

open Purelib.Data.List.FilterMap (mem_filterMap)
open Purelib.Data.List.Membership (mem_append)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (Stage)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input nextInput : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
  {mesh : SectionMesh proposal} {next : Prepared nextInput equation} {center : Vector3 Rational}

/-- The actual adjacent original source parents in original corner order. -/
private def originalNeighbours (mesh : SectionMesh proposal) (parent : Fin prepared.flat.faceCount) :
    List (Fin prepared.flat.faceCount) :=
  (List.ofFn fun slot : Fin 3 => slot).filterMap fun slot =>
    (mesh.manifold.incidence.mate ⟨parent, slot⟩).map (·.face)

/-- Retain the original graph once for selecting independent source parents in each round. -/
private def neighbourBank (mesh : SectionMesh proposal) :=
  DependentVector.ofFn fun parent => originalNeighbours mesh parent

/-- Read the exact crossing from a pending original source child when it has a requested cut. -/
private def crossingRequest {saved : State mesh} {cones : TargetCones next center}
    {parent : Fin prepared.flat.faceCount} (pending : saved.Pending cones parent) :
    Option (State.Request saved cones) :=
  match pending.2.val with
  | .crossing crossing => some ⟨pending.1.val, crossing⟩
  | .placed .. | .uncovered .. | .centerSign .. | .ray .. => none

/-- Select crossed original parents in order, skipping mates of already selected parents.

Each admitted parent spends one submitted cut. The stage subsequently checks
each requested conformance on the actual resulting mesh.
-/
private def selectRequests (neighbours : Fin prepared.flat.faceCount → List (Fin prepared.flat.faceCount))
    (saved : State mesh) (cones : TargetCones next center) :
    List (Fin prepared.flat.faceCount) → Nat → List (State.Request saved cones) →
      List (State.Request saved cones) × Nat
  | [], left, selected => (selected, left)
  | _ :: _, 0, selected => (selected, 0)
  | parent :: rest, fuel + 1, selected =>
    if selected.any (fun request => (neighbours parent).any fun adjacent => decide (adjacent = request.parent)) then
      selectRequests neighbours saved cones rest (fuel + 1) selected
    else
      match (saved.firstPending cones parent).bind crossingRequest with
      | some request => selectRequests neighbours saved cones rest fuel (request :: selected)
      | none => selectRequests neighbours saved cones rest (fuel + 1) selected
termination_by structural sourceParents _ _ => sourceParents

/-- Read the actual requested plane for the indicated source parent. -/
private def planeAt {saved : State mesh} {cones : TargetCones next center}
    (parent : Fin prepared.flat.faceCount) : List (State.Request saved cones) → Option (Plane3 Rational)
  | [] => none
  | request :: rest =>
    if request.parent = parent then some request.crossing.plane else planeAt parent rest

/-- Attach the retained parent to its requested plane. -/
private def parentPlane (planes : Fin prepared.flat.faceCount → Option (Plane3 Rational))
    (parent : Fin prepared.flat.faceCount) : Option (Fin prepared.flat.faceCount × Plane3 Rational) :=
  (planes parent).map fun plane => (parent, plane)

/-- The exact original parents and planes submitted in one round. -/
private def submitted (planes : Fin prepared.flat.faceCount → Option (Plane3 Rational)) :
    List (Fin prepared.flat.faceCount × Plane3 Rational) :=
  (List.ofFn fun parent => parent).filterMap (parentPlane planes)

/-- Every retained submission reads the corresponding actual plane from the bank. -/
private theorem submitted_reads {planes : Fin prepared.flat.faceCount → Option (Plane3 Rational)}
    {checked : Fin prepared.flat.faceCount × Plane3 Rational} (member : checked ∈ submitted planes) :
    planes checked.1 = some checked.2 := by
  obtain ⟨parent, _, read⟩ := mem_filterMap.mp member
  unfold parentPlane at read
  cases query : planes parent with
  | none =>
    rw [query] at read
    cases read
  | some plane =>
    rw [query] at read
    have same : (parent, plane) = checked := Option.some.inj read
    cases same
    exact query

/-- Adopt the actual accepted batch and preserve every conformance of the original parents. -/
private def advanceBatch (saved : State mesh) (planes : Fin prepared.flat.faceCount → Option (Plane3 Rational))
    (step : Stage.BatchStep saved.stage planes) (ready : step.Accepted) : State mesh where
  stage := step.accept ready
  processed := submitted planes ++ saved.processed
  conforms := by
    intro checked member child reads
    rcases mem_append.mp member with added | prior
    · exact step.accept_conforms ready child
        ((congrArg planes reads).trans (submitted_reads added))
    · exact (saved.conforms checked prior (step.acceptParent ready child)
        ((step.accept_parent ready child).symm.trans reads)).refines (step.acceptCoordinate ready child)

/-- Spend the finite round allowance on the actual compatible requests, preserving the single-cut fallback. -/
private def runBatches (neighbours : Fin prepared.flat.faceCount → List (Fin prepared.flat.faceCount))
    (scope : List (Fin prepared.flat.faceCount)) (cones : TargetCones next center) :
    Nat → Nat → State mesh → Result mesh cones
  | 0, fuel, saved => resume saved cones fuel
  | rounds + 1, fuel, saved =>
    let (selected, left) := selectRequests neighbours saved cones scope fuel []
    match selected with
    | [] => resume saved cones fuel
    | [_] => resume saved cones fuel
    | _ :: _ :: _ =>
      let bank := DependentVector.ofFn fun parent => planeAt parent selected
      let step := saved.stage.cutBatch bank.get
      match step.outcome with
      | .accepted ready => runBatches neighbours scope cones rounds left (advanceBatch saved bank.get step ready)
      | _ => resume saved cones fuel
termination_by structural rounds _ _ => rounds

/-- Refine independent original source parents in a shared exact edge schedule.

Rounds spend one cut per selected parent. A proposed round is used only
after its actual endpoint conforms to every requested plane. If a round
cannot be used, the original ordered sweep continues from the last
accepted source subdivision and retains its ordinary stop evidence.
-/
public def sweepBatched (mesh : SectionMesh proposal) (cones : TargetCones next center) (budget : Nat) :
    Result mesh cones :=
  let neighbours := neighbourBank mesh
  runBatches neighbours.get (List.ofFn fun parent => parent) cones budget budget (State.start mesh)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.RadialSweep
