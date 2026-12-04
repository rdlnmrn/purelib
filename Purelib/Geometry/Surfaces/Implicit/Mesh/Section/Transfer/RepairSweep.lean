module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RepairInventory
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.Target
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.ProjectionFacet
import Purelib.Data.Fin.Check
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.AffineCut.Common.Budget
import Purelib.Data.List.CountWhere
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Membership
import Purelib.Tactic.QuotientFreeOmega

/-! # Bounded exact right-facet completion attempts -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.RightFacetSweep

open Purelib.Data.Fin (Check)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Index TriangleLocation)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Geometry.Surfaces.Triangulation
open AffineCut (AffineCoordinates Stage faceCorners)
open Purelib.Polynomial.Multivariate (Sparse)
open TransferSurvey (CutOutcome CutTransition ProjectionFacetFailure RightFacetFailure rerunCut)
open SectionVolume (TriangleTransfer)

variable {box : Box} {input nextInput : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source} {mesh : SectionMesh proposal}
  {next : Prepared nextInput equation} {shared : CommonRefinement input.partition nextInput.partition}
  {original : Fin prepared.flat.faceCount → Fin 3 → Rational}

set_option genInjectivity false in
/-- A located source stage, original directions, and its retained attempted transfers. -/
public structure State (next : Prepared nextInput equation)
    (shared : CommonRefinement input.partition nextInput.partition)
    (original : Fin prepared.flat.faceCount → Fin 3 → Rational) where
  /-- The exact rooted triangulation of the current stage. -/
  stage : Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal)
  /-- The actual common location bank of this stage. -/
  locations : Survey shared stage
  /-- Every current triangle has both original tetrahedron locations. -/
  located : ∀ child, (locations.get child).Located
  /-- Each child has a retained direction used for its actual attempted transfer. -/
  directions : Fin stage.faceCount → Fin 3 → Rational
  /-- Directions read the original source occurrence through actual ancestry. -/
  inherited : InheritedDirections stage original directions
  /-- The retained projection results, including actual typed refusals. -/
  transfers : TransferSurvey next locations located directions

namespace State

/-- Start the retry from a located common stage, with directions read from its original face parents. -/
public def start
    (stage : Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal)) (locations : Survey shared stage)
    (located : ∀ child, (locations.get child).Located) (original : Fin prepared.flat.faceCount → Fin 3 → Rational) :
    State (mesh := mesh) next shared original :=
  let direction (child : Fin stage.faceCount) := DependentVector.ofFn (original (stage.parent child))
  let stored := DependentVector.ofFn direction
  let directions (child : Fin stage.faceCount) (axis : Fin 3) := (stored.get child).get axis
  have inherited : InheritedDirections stage original directions := fun child axis =>
    (congrArg (fun ray : DependentVector (fun _ : Fin 3 => Rational) => ray.get axis)
      (DependentVector.ofFn_get direction child)).trans (DependentVector.ofFn_get _ axis)
  ⟨stage, locations, located, directions, inherited, inspectTransfers next locations located directions⟩

/-- The original direction initialization retains the exact supplied common stage. -/
public theorem start_stage (stage : Stage mesh.owner (AffineFaceCut.oldPosition prepared proposal))
    (locations : Survey shared stage) (located : ∀ child, (locations.get child).Located)
    (original : Fin prepared.flat.faceCount → Fin 3 → Rational) :
    (start (next := next) stage locations located original).stage = stage := (rfl)

end State

variable {state : State (mesh := mesh) next shared original}

set_option genInjectivity false in
/-- The retained failed triangle needs the original target facet or the exact pulled-back target edge cut. -/
public inductive CutRequest (state : State (mesh := mesh) next shared original) where
  /-- An actual transferred corner fell outside its selected target mesh face. -/
  | right (failure : RightFacetFailure state.transfers)
  /-- An actual projected corner crossed a target tetrahedron facet with a checked original mate. -/
  | tetrahedron (child : Fin state.stage.faceCount) (failure : ProjectionFacetFailure state.transfers child)
      (corner : Fin 3) (positive : 0 < failure.level corner)
      (mate : { cell : Index nextInput.partition // ∀ slot, failure.MateFacet next.checkedFaces cell slot })

namespace CutRequest

/-- Use the exact source plane of the retained failed original row. -/
@[expose] public def plane : CutRequest state → Plane3 Rational
  | .right failure => failure.plane
  | .tetrahedron _ failure _ _ _ => failure.plane

/-- The genuine failure plane is fresh in the original accepted stage history. -/
public theorem fresh (request : CutRequest state) : request.plane ∉ state.stage.planes := by
  cases request with
  | right failure => exact failure.fresh
  | tetrahedron _ failure corner positive _ => exact failure.fresh corner positive

/-- Retain the immediately inherited target except on the exterior branch of the repaired child. -/
public def target (request : CutRequest state) (cut : CutTransition state.stage request.plane) :
    Fin cut.after.faceCount → Index nextInput.partition :=
  let inherited (parent : Fin state.stage.faceCount) := (state.transfers.get parent).1
  match request with
  | .right _ => fun child => inherited (cut.parent child)
  | .tetrahedron failed failure _ _ mate =>
    let plane := failure.plane
    fun child =>
      let parent := cut.parent child
      if parent = failed then
        match Check.check (fun slot =>
            AffineCut.level plane (faceCorners cut.after.owner cut.after.point child slot) ≤ 0) with
        | .valid _ => mate.val
        | .invalid .. => inherited parent
      else inherited parent

/-- Run the real cut along the request and retain the actual retries in the selected target tetrahedra. -/
public def rerun (request : CutRequest state) :
    CutOutcome next (stage := state.stage) shared request.plane state.locations state.located
      state.directions state.transfers request.target :=
  rerunCut next shared state.stage request.plane state.locations state.located
    state.directions state.transfers request.target

/-- The genuine request reads one indexed plane from the fixed original inventory. -/
public theorem mem_repairPlanes (request : CutRequest state) : request.plane ∈ repairPlanes next original := by
  rw [repairPlanes_read]
  cases request with
  | right failure =>
    exact Membership.mem_append.mpr (.inl (failure_mem_candidates failure state.inherited))
  | tetrahedron _ failure _ _ _ =>
    exact Membership.mem_append.mpr (.inr (projection_mem_candidates failure state.inherited))

/-- Add the exact fresh request to a stage history with the same original plane owners. -/
public theorem extend_history (request : CutRequest state) (initial : List (Plane3 Rational))
    (unique : state.stage.planes.Nodup)
    (inside : ∀ plane, plane ∈ state.stage.planes → plane ∈ initial ++ repairPlanes next original) :
    (request.plane :: state.stage.planes).Nodup ∧
      (∀ plane, plane ∈ request.plane :: state.stage.planes → plane ∈ initial ++ repairPlanes next original) := by
  refine ⟨List.pairwise_cons.mpr ⟨fun _ earlier same => request.fresh (same ▸ earlier), unique⟩, ?_⟩
  intro plane included
  rcases Membership.mem_cons.mp included with same | earlier
  · exact same.symm ▸ Membership.mem_append.mpr (.inr request.mem_repairPlanes)
  · exact inside plane earlier

end CutRequest

/-- Replace only the selected original child row in the same retained transfer bank. -/
public def State.replaceAttempt (state : State (mesh := mesh) next shared original) (child : Fin state.stage.faceCount)
    (attempt : TransferAttempt next child (state.locations.get child) (state.located child) (state.directions child)) :
    TransferSurvey next state.locations state.located state.directions :=
  DependentVector.ofFn fun current =>
    if same : child = current then same ▸ attempt else state.transfers.get current

/-- Read the actual inspection's refusal tag in its own original target tetrahedron. -/
private def rowRefused {points : Fin 3 → Fin 3 → Rational} {leaf : Fin input.partition.leaves.length}
    {source : TriangleLocation input.partition leaf points} {targetLeaf : Fin nextInput.partition.leaves.length}
    {targetCell : Fin 6} {direction : Fin 3 → Rational}
    (row : TriangleTransfer.Inspection prepared.sections next.sections prepared.proper source
      targetLeaf targetCell direction) : Bool :=
  match row with
  | .transferred .. => false
  | .obstructed .. => true

/-- Read a refusal in the actual retained bank. -/
private def refuses (state : State (mesh := mesh) next shared original) (child : Fin state.stage.faceCount) : Bool :=
  rowRefused (state.transfers.get child).2

/-- Count the actual original child rows that still retain a refusal. -/
public def State.refusalCount (state : State (mesh := mesh) next shared original) : Nat :=
  CountWhere.listCountWhere (List.ofFn fun child : Fin state.stage.faceCount => child) (refuses state)

/-- The number of failures is bounded by the exact current finite face count. -/
public theorem State.refusalCount_le (state : State (mesh := mesh) next shared original) :
    state.refusalCount ≤ state.stage.faceCount := by
  unfold State.refusalCount
  let rows := List.ofFn fun child : Fin state.stage.faceCount => child
  let accepted := CountWhere.listCountWhere rows (fun child => !refuses state child)
  have total : CountWhere.listCountWhere rows (refuses state) + accepted = state.stage.faceCount :=
    (CountWhere.listCountWhere_add_complement rows (refuses state)).trans OfFn.Basic.length_ofFn
  exact (Nat.le_add_right _ _).trans_eq total

set_option genInjectivity false in
/-- The exact unchanged-direction mate attempt for an exterior source triangle. -/
public structure ExteriorAttempt (state : State (mesh := mesh) next shared original) where
  /-- The original child of this same stage. -/
  child : Fin state.stage.faceCount
  /-- The actual outside target weight reported for that child. -/
  failure : ProjectionFacetFailure state.transfers child
  /-- Every corner remains on the exterior weak side of that target facet. -/
  exterior : ∀ corner, failure.level corner ≤ 0
  /-- The original target tetrahedron with exactly the same facet. -/
  mate : { cell : Index nextInput.partition // ∀ slot, failure.MateFacet next.checkedFaces cell slot }
  /-- The actual attempt in the original mate along the same direction. -/
  attempted : TransferAttempt next child (state.locations.get child) (state.located child) (state.directions child)
  /-- The retained whole attempt has the exact selected target and unchanged direction. -/
  reads : attempted = ⟨mate.val, (state.locations.get child).inspectTransferAt next child (state.located child)
    (state.directions child) mate.val⟩
  /-- The actual transfer bank with this one exact candidate installed. -/
  replacement : TransferSurvey next state.locations state.located state.directions
  /-- The replacement keeps every other original child row. -/
  replacement_eq : replacement = state.replaceAttempt child attempted

namespace ExteriorAttempt

/-- The retained mate attempt has accepted the entire exterior source triangle. -/
@[expose] public def Accepted (saved : ExteriorAttempt state) : Prop :=
  saved.replacement.Transferred saved.child

/-- Read the stored original attempt's exact disposition without replaying it. -/
public instance (saved : ExteriorAttempt state) : Decidable saved.Accepted := by
  unfold Accepted
  infer_instance

/-- Adopt the exact retained mate result only for this same original child. -/
@[expose] public def assign (saved : ExteriorAttempt state) (_ : saved.Accepted) :
    State (mesh := mesh) next shared original :=
  {state with transfers := saved.replacement}

/-- Same-stage assignment keeps all original source geometry and plane history. -/
public theorem assign_stage (saved : ExteriorAttempt state) (ready : saved.Accepted) :
    (saved.assign ready).stage = state.stage := (rfl)

/-- The reassigned original child now uses its exact checked mate result. -/
public theorem assign_get (saved : ExteriorAttempt state) (ready : saved.Accepted) :
    (saved.assign ready).transfers.get saved.child = saved.attempted := by
  change saved.replacement.get saved.child = saved.attempted
  rw [saved.replacement_eq]
  unfold State.replaceAttempt
  rw [DependentVector.ofFn_get, dite_eq_left rfl]

/-- Every other original child keeps exactly the same attempted row and target. -/
public theorem assign_other (saved : ExteriorAttempt state) (ready : saved.Accepted)
    (child : Fin state.stage.faceCount) (different : saved.child ≠ child) :
    (saved.assign ready).transfers.get child = state.transfers.get child := by
  change saved.replacement.get child = state.transfers.get child
  rw [saved.replacement_eq]
  unfold State.replaceAttempt
  rw [DependentVector.ofFn_get, dite_eq_right different]

/-- The adopted mate replaces a genuinely refused row of the prior bank. -/
public theorem before_refused (saved : ExteriorAttempt state) :
    ¬ state.transfers.Transferred saved.child := by
  unfold TransferSurvey.Transferred
  rw [saved.failure.reads]
  exact id

/-- The reassigned child now has a complete transfer in the same retained incidence. -/
public theorem assign_transferred (saved : ExteriorAttempt state) (ready : saved.Accepted) :
    (saved.assign ready).transfers.Transferred saved.child := by
  exact ready

/-- The exact one-row adoption reduces the number of refused original children by one. -/
public theorem count_assign (saved : ExteriorAttempt state) (ready : saved.Accepted) :
    (saved.assign ready).refusalCount + 1 = state.refusalCount := by
  let rows := List.ofFn fun child : Fin state.stage.faceCount => child
  let before := refuses state
  let after := refuses (saved.assign ready)
  let selected (child : Fin state.stage.faceCount) := decide (child = saved.child)
  let indicator (test : Fin state.stage.faceCount → Bool) (child : Fin state.stage.faceCount) : Nat :=
    if test child then 1 else 0
  have original : before saved.child = true := by
    unfold before refuses rowRefused
    rw [saved.failure.reads]
  have accepted : after saved.child = false := by
    have retained := saved.assign_transferred ready
    unfold after refuses rowRefused
    cases found : ((saved.assign ready).transfers.get saved.child).2 with
    | transferred => rfl
    | obstructed =>
      unfold TransferSurvey.Transferred at retained
      rw [found] at retained
      exact retained.elim
  have reads (child : Fin state.stage.faceCount) :
      indicator before child = indicator after child + indicator selected child := by
    by_cases same : child = saved.child
    · subst child
      unfold indicator selected
      rw [original, accepted, decide_eq_true rfl]
      rfl
    · let tag (row : TransferAttempt next child (state.locations.get child)
          (state.located child) (state.directions child)) := rowRefused row.2
      have preserved : after child = before child :=
        congrArg tag (saved.assign_other ready child (Ne.symm same))
      unfold indicator selected
      rw [preserved, decide_eq_false same]
      exact (Nat.add_zero _).symm
  have split : CountWhere.listCountWhere rows before =
      CountWhere.listCountWhere rows after + CountWhere.listCountWhere rows selected := by
    rw [CountWhere.listCountWhere_eq_foldr_indicators,
      CountWhere.listCountWhere_eq_foldr_indicators rows after,
      CountWhere.listCountWhere_eq_foldr_indicators rows selected]
    change (rows.map (indicator before)).foldr Nat.add 0 =
      (rows.map (indicator after)).foldr Nat.add 0 + (rows.map (indicator selected)).foldr Nat.add 0
    rw [← Fold.foldr_add_map_pointwise_add]
    exact congrArg (fun values : List Nat => values.foldr Nat.add 0)
      (Map.map_congr_left (fun child _ => reads child))
  have one : CountWhere.listCountWhere rows selected = 1 :=
    CountWhere.listCountWhere_eq_one_of_eq_target inferInstance rows
      (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same)) saved.child
      (OfFn.Basic.mem_ofFn.mpr ⟨saved.child, rfl⟩)
  rw [one] at split
  exact split.symm

end ExteriorAttempt

set_option genInjectivity false in
/-- The actual terminal observation on a retained stage before requesting another geometric cut. -/
public inductive Observation (state : State (mesh := mesh) next shared original) where
  /-- An original transfer refused the indicated child. -/
  | projection (child : Fin state.stage.faceCount) (failed : ¬ state.transfers.Transferred child)
  /-- The original finite target scan supplies no checked mate of the rejected exact facet. -/
  | noMate (child : Fin state.stage.faceCount) (failure : ProjectionFacetFailure state.transfers child)
      (searched : failure.findMate next.checkedFaces = none)
  /-- The triangle is exterior and its exact original mate also retains a refusal. -/
  | exterior (attempt : ExteriorAttempt state) (failed : ¬ attempt.Accepted)
  /-- The actual paired source edge has incompatible transferred endpoints. -/
  | seam (accepted : ∀ child, state.transfers.Transferred child) (pair : Fin state.stage.owner.internalEdges.length)
      (failed : ¬ state.transfers.SeamMatches accepted pair)
  /-- The right inspection retained one corner without an affine representation in its chosen face. -/
  | offPlane (accepted : ∀ child, state.transfers.Transferred child)
      (joined : ∀ pair, state.transfers.SeamMatches accepted pair)
      (bank : TargetBank (state.transfers.targetImages accepted)) (child : Fin state.stage.faceCount) (slot : Fin 3)
      (failed : AffineCoordinates (bank.get child).1.corners
        (TargetFace.targetCorner (state.transfers.transferAt child (accepted child)) slot) → False)
      (reads : (bank.get child).2.corners.get slot = .offPlane failed)
  /-- Every actual transferred child has a target face and all its original convex coordinates. -/
  | placed (accepted : ∀ child, state.transfers.Transferred child)
      (joined : ∀ pair, state.transfers.SeamMatches accepted pair)
      (bank : TargetBank (state.transfers.targetImages accepted)) (ready : ∀ child, bank.Located child)

set_option genInjectivity false in
/-- The current exact checks either stop or request the precise reported source cut. -/
public inductive Inspection (state : State (mesh := mesh) next shared original) where
  /-- One retained projection, incidence, or target assignment disposition. -/
  | observed (result : Observation state)
  /-- The exact retained mate accepts this entire exterior child without a cut. -/
  | assign (attempt : ExteriorAttempt state) (ready : attempt.Accepted)
  /-- The actual failed signed row authorizes another cut of the same source stage. -/
  | cut (request : CutRequest state)

/-- Read the actual outside diagnostic and request its exact cut when both sides need retaining. -/
private def inspectProjection (state : State (mesh := mesh) next shared original)
    (child : Fin state.stage.faceCount) (obstructed : ¬ state.transfers.Transferred child) : Inspection state := by
  match ProjectionFacetFailure.read state.transfers child with
  | none => exact .observed (.projection child obstructed)
  | some failure =>
    match searched : failure.findMate next.checkedFaces with
    | none => exact .observed (.noMate child failure searched)
    | some mate =>
      match failure.checkSides with
      | .crosses corner positive => exact .cut (.tetrahedron child failure corner positive mate)
      | .exterior side =>
        let attempted := (state.locations.get child).inspectTransferAt next child (state.located child)
          (state.directions child) mate.val
        let attempt := (⟨mate.val, attempted⟩ : TransferAttempt next child
          (state.locations.get child) (state.located child) (state.directions child))
        let saved : ExteriorAttempt state :=
          ⟨child, failure, side, mate, attempt, rfl, state.replaceAttempt child attempt, rfl⟩
        if ready : saved.Accepted then exact .assign saved ready
        else exact .observed (.exterior saved ready)

/-- Inspect the retained projections, gluing, and right target assignments of the current stage. -/
public def inspect (state : State (mesh := mesh) next shared original) : Inspection state := by
  match state.transfers.checkIncidence with
  | .obstructed child failed => exact inspectProjection state child failed
  | .seam accepted pair failed => exact .observed (.seam accepted pair failed)
  | .glued accepted joined =>
    let bank := state.transfers.inspectTargets accepted
    match bank.verify with
    | .located ready => exact .observed (.placed accepted joined bank ready)
    | .rejected child slot failed =>
      match reads : (bank.get child).2.corners.get slot with
      | .offPlane noRow => exact .observed (.offPlane accepted joined bank child slot noRow reads)
      | .outside row facet negative rejected =>
        exact .cut (.right ⟨child, accepted child, (bank.get child).1, (bank.get child).2, slot, facet,
          row, negative, rejected, reads⟩)
      | .located _ =>
        rw [reads] at failed
        exact (failed True.intro).elim

/-- The actual retry result can seed another iteration exactly when all new triangles have original locations. -/
@[expose] public def CanContinue {request : CutRequest state} :
    CutOutcome next (stage := state.stage) shared request.plane state.locations state.located
      state.directions state.transfers request.target → Prop
  | .retried _ _ _ (.transfers ..) => True
  | _ => False

set_option genInjectivity false in
/-- A bounded attempt retains the same observed stop, refused retry, or outstanding facet. -/
public inductive Terminal (state : State (mesh := mesh) next shared original) (fuel : Nat) where
  /-- Current exact projection, gluing, or target assignment result. -/
  | observed (result : Observation state)
  /-- The actual repair refused the cut or kept an unresolved common location. -/
  | repair (request : CutRequest state)
      (outcome : CutOutcome next (stage := state.stage) shared request.plane state.locations state.located
      state.directions state.transfers request.target)
      (reads : request.rerun = outcome) (blocked : ¬ CanContinue (request := request) outcome)
  /-- A genuine original facet remains when the supplied finite budget has reached zero. -/
  | exhausted (none : fuel = 0) (request : CutRequest state)

set_option genInjectivity false in
/-- The actual ordered right-facet cuts, followed by their retained terminal observation. -/
public inductive Trace : State (mesh := mesh) next shared original → Nat → Type 2 where
  /-- Stop with the actual remaining allowance and its retained observation. -/
  | terminal {state fuel} (reason : Terminal state fuel) : Trace state fuel
  /-- Install the accepted original mate and retain its exact unchanged-stage continuation. -/
  | reassigned {state fuel} (attempt : ExteriorAttempt state) (ready : attempt.Accepted)
      (after : State (mesh := mesh) next shared original) (reads : after = attempt.assign ready)
      (tail : Trace after fuel) : Trace state fuel
  /-- Accept another fresh cut and continue from its retained inherited-projection bank. -/
  | advanced {state fuel} (request : CutRequest state) (cut : CutTransition state.stage request.plane)
      (after : State (mesh := mesh) next shared original) (reads : after.stage = cut.after)
      (tail : Trace after fuel) : Trace state (fuel + 1)

/-- Process a finite assignment pass on this unchanged stage before trying another actual cut. -/
private def choices (budget : Nat)
    (onCut : (state : State (mesh := mesh) next shared original) → CutRequest state → Trace state budget) :
    (moves : Nat) → (state : State (mesh := mesh) next shared original) →
      state.refusalCount ≤ moves → Trace state budget
  | moves, state, sufficient =>
    match inspect state with
    | .observed observed => .terminal (.observed observed)
    | .cut request => onCut state request
    | .assign attempt ready =>
      let after := attempt.assign ready
      have uses : after.refusalCount + 1 ≤ moves := (attempt.count_assign ready) ▸ sufficient
      match moves with
      | 0 => False.elim (Nat.not_succ_le_zero _ uses)
      | rest + 1 =>
        .reassigned attempt ready after rfl
          (choices budget onCut rest after (Nat.le_of_succ_le_succ uses))
termination_by structural moves _ _ => moves

/-- Run the bounded source cuts, reassigning at most one accepted candidate per original child between cuts. -/
public def sweep : (fuel : Nat) → (state : State (mesh := mesh) next shared original) → Trace state fuel
  | 0, state =>
    choices 0 (fun _ request => .terminal (.exhausted rfl request)) state.stage.faceCount state state.refusalCount_le
  | fuel + 1, state =>
    let advance (state : State (mesh := mesh) next shared original) (request : CutRequest state) :
        Trace state (fuel + 1) :=
      match reads : request.rerun with
      | .straddles step child missing => .terminal (.repair request (.straddles step child missing) reads id)
      | .coordinates step child missing => .terminal (.repair request (.coordinates step child missing) reads id)
      | .retried cut locations exactLocations (.unlocated child missing) =>
        .terminal (.repair request (.retried cut locations exactLocations (.unlocated child missing)) reads id)
      | .retried cut locations _ (.transfers located checked _) =>
        let after : State (mesh := mesh) next shared original := ⟨cut.after, locations, located,
          cut.directions state.directions, inherits_cut_directions cut state.inherited, checked⟩
        .advanced request cut after rfl (sweep fuel after)
    choices (fuel + 1) advance state.stage.faceCount state state.refusalCount_le
termination_by structural fuel _ => fuel

namespace Trace

/-- Read the exact terminal stage, remaining allowance and final observation from the retained trace. -/
public def result : (state : State (mesh := mesh) next shared original) → {fuel : Nat} → Trace state fuel →
    (endpoint : State (mesh := mesh) next shared original) × (remaining : Nat) × Terminal endpoint remaining
  | state, fuel, .terminal reason => ⟨state, fuel, reason⟩
  | _, _, .reassigned _ _ after _ tail => result after tail
  | _, _, .advanced _ _ after _ tail => result after tail

/-- A terminal trace reads its exact supplied stage, allowance and observation. -/
public theorem result_terminal {fuel : Nat} (reason : Terminal state fuel) :
    result state (.terminal reason) = ⟨state, fuel, reason⟩ := (rfl)

/-- A same-stage reassignment reads the exact endpoint of its retained continuation. -/
public theorem result_reassigned {fuel : Nat} (attempt : ExteriorAttempt state) (ready : attempt.Accepted)
    (after : State (mesh := mesh) next shared original) (reads : after = attempt.assign ready)
    (tail : Trace after fuel) :
    result state (.reassigned attempt ready after reads tail) = result after tail := (rfl)

/-- An advanced trace reads the exact endpoint of its retained tail. -/
public theorem result_advanced {fuel : Nat} (request : CutRequest state)
    (cut : CutTransition state.stage request.plane) (after : State (mesh := mesh) next shared original)
    (reads : after.stage = cut.after) (tail : Trace after fuel) :
    result state (.advanced request cut after reads tail) = result after tail := (rfl)

/-- Count each accepted actual cut in the unique retained history against the same finite inventory. -/
public theorem history (initial : List (Plane3 Rational)) :
    ∀ {state : State (mesh := mesh) next shared original} {fuel : Nat}, (actual : Trace state fuel) →
      state.stage.planes.Nodup →
      (∀ plane, plane ∈ state.stage.planes → plane ∈ initial ++ repairPlanes next original) →
      let final := result state actual
      final.1.stage.planes.Nodup ∧
        (∀ plane, plane ∈ final.1.stage.planes → plane ∈ initial ++ repairPlanes next original) ∧
        final.1.stage.planes.length + final.2.1 = state.stage.planes.length + fuel
  | _, _, .terminal reason, unique, inside => by
    rw [result_terminal]
    exact ⟨unique, inside, rfl⟩
  | state, _, .reassigned attempt ready after reads tail, unique, inside => by
    rw [result_reassigned]
    have same : after.stage = state.stage := (congrArg State.stage reads).trans (attempt.assign_stage ready)
    have retained : after.stage.planes.Nodup := same.symm ▸ unique
    have covered : ∀ plane, plane ∈ after.stage.planes → plane ∈ initial ++ repairPlanes next original := by
      rw [same]
      exact inside
    obtain ⟨distinct, bounded, counted⟩ := history initial tail retained covered
    rw [same] at counted
    exact ⟨distinct, bounded, counted⟩
  | state, _, .advanced request cut after reads tail, unique, inside => by
    rw [result_advanced]
    have retained : after.stage.planes = request.plane :: state.stage.planes :=
      (congrArg Stage.planes reads).trans cut.planes_read
    have extended := request.extend_history initial unique inside
    rw [← retained] at extended
    have final := history initial tail extended.1 extended.2
    have counted := final.2.2
    rw [retained, List.length_cons] at counted
    exact ⟨final.1, final.2.1, counted.trans (by omega0)⟩

end Trace

namespace Terminal

/-- Exhaustion means the exact terminal result still retains a genuine outstanding exact source cut. -/
@[expose] public def Exhausted {fuel : Nat} : Terminal state fuel → Prop
  | .exhausted .. => True
  | _ => False

end Terminal

/-- The actual bounded trace cannot use all the fixed original target-facet allowance and still need another cut. -/
public theorem Trace.sufficientFuel_not_exhausted {fuel : Nat} (actual : Trace state fuel)
    (unique : state.stage.planes.Nodup)
    (enough : transferFuel prepared.flat.faceCount next.flat.faceCount (nextInput.partition.leaves.length * 6) ≤
      fuel) :
    ¬ (actual.result state).2.2.Exhausted := by
  let initial := state.stage.planes
  let endpoint := actual.result state
  have inside (plane : Plane3 Rational) (member : plane ∈ state.stage.planes) :
      plane ∈ initial ++ repairPlanes next original := Membership.mem_append.mpr (.inl member)
  have history := actual.history initial unique inside
  have paid : initial.length +
      transferFuel prepared.flat.faceCount next.flat.faceCount (nextInput.partition.leaves.length * 6) ≤
      endpoint.1.stage.planes.length + endpoint.2.1 :=
    (Nat.add_le_add_left enough initial.length).trans_eq history.2.2.symm
  change ¬ endpoint.2.2.Exhausted
  intro exhausted
  cases outcome : endpoint.2.2 with
  | observed _ | repair _ _ _ _ =>
    rw [outcome] at exhausted
    exact exhausted
  | exhausted none request =>
    obtain ⟨fresh, contained⟩ := request.extend_history initial history.1 history.2.1
    have room := planeHistory_length_le (request.plane :: endpoint.1.stage.planes)
      (initial ++ repairPlanes next original) fresh contained
    rw [List.length_cons, List.length_append, repairPlanes_length] at room
    rw [none, Nat.add_zero] at paid
    exact (Nat.not_lt_of_ge paid) room

/-- Run with enough original-index fuel to reach an actual terminal decision other than exhaustion.

Projection, gluing, face assignment, and actual cut obstructions retain
all their original dispositions. The inventory is used only in the
proof; the runner computes its finite size without enumerating planes.
-/
public def complete (state : State (mesh := mesh) next shared original) (unique : state.stage.planes.Nodup) :
    { actual : Trace state
        (transferFuel prepared.flat.faceCount next.flat.faceCount (nextInput.partition.leaves.length * 6)) //
      ¬ (actual.result state).2.2.Exhausted } :=
  let budget := transferFuel prepared.flat.faceCount next.flat.faceCount (nextInput.partition.leaves.length * 6)
  let actual := sweep budget state
  ⟨actual, actual.sufficientFuel_not_exhausted unique (Nat.le_refl _)⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.RightFacetSweep
