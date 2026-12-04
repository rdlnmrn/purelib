module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.HomotopyMeshPhases
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.HomotopyMeshComponentsChanged
import Purelib.Data.Fin.Check
import Purelib.Data.List.Filter
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega

/-! # Checked replacement across the entire original clock partition -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples

open Purelib.Data.Fin (Check)
open Purelib.Data.List.Filter (mem_filter)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {sourcePartition targetPartition : box.Partition} {equation : Sparse Rational 3}
  {source : SectionVolume equation sourcePartition} {target : SectionVolume equation targetPartition}
  {shared : CommonRefinement sourcePartition targetPartition} {saved : Samples source target shared}
  {proper : box.Proper}

namespace AtTime

variable {time : Rational} {sample : AtTime saved time}

/-- Read the Euler count only from the already retained successful original mesh. -/
public def MeshCheck.euler? (attempt : MeshCheck sample proper) : Option Int :=
  attempt.retain.map (fun phase => phase.mesh.euler)

/-- The Euler read of the original attempt agrees with its exact successful retained mesh. -/
public theorem RetainedMesh.euler?_eq {attempt : MeshCheck sample proper} (phase : RetainedMesh attempt) :
    attempt.euler? = some phase.mesh.euler :=
  congrArg (Option.map (fun stored : RetainedMesh attempt => stored.mesh.euler)) phase.retain_eq

end AtTime

namespace PhaseMeshes

/-- Read the mesh attempt immediately before the actual common clock. -/
public abbrev previousAttempt (phases : PhaseMeshes saved proper)
    (pair : Fin (phases.clocks.intervals.length - 1)) :=
  phases.attempts.get (phases.clocks.previousIndex pair)

/-- Read the mesh attempt immediately after the actual common clock. -/
public abbrev nextAttempt (phases : PhaseMeshes saved proper)
    (pair : Fin (phases.clocks.intervals.length - 1)) :=
  phases.attempts.get (phases.clocks.nextIndex pair)

/-- The exact adjacent phases already prove a unique in-range event window. -/
public theorem eventWindow (phases : PhaseMeshes saved proper)
    (pair : Fin (phases.clocks.intervals.length - 1)) :
    AtTime.EventWindow saved
      (sampleTime (phases.clocks.intervals.get (phases.clocks.previousIndex pair)))
      (phases.eventTime pair)
      (sampleTime (phases.clocks.intervals.get (phases.clocks.nextIndex pair))) := by
  refine ⟨phases.eventTime_between pair, ?_⟩
  intro vertex
  unfold AtTime.NoOtherEvent
  cases event : saved.event vertex with
  | none => exact True.intro
  | some time =>
    intro between
    exact phases.eventTime_unique_between pair ((saved.mem_events time).mpr ⟨vertex, event⟩)
      between.1 between.2

set_option genInjectivity false in
/-- An axial attempt keeps the exact regional inspection and any ensuing mesh comparison.

The region is indexed by the shared event of two consecutive original
clock intervals. The comparison consumes the same stored phase meshes.
-/
public inductive AxisAttempt (phases : PhaseMeshes saved proper)
    (pair : Fin (phases.clocks.intervals.length - 1)) (axis : Fin 3) where
  /-- The original typed regional attempt did not reach a replacement comparison. -/
  | inspection (checked : RegionInspection saved (phases.eventTime pair) axis)
  /-- The exact checked region and the comparison of the two original phase attempts. -/
  | replacement (region : EventRegion saved (phases.eventTime pair) axis)
      (checked : AtTime.ReplacementCheck region (phases.previousAttempt pair) (phases.nextAttempt pair))

/-- Attempt one coordinate direction at the actual event between two original phases. -/
public def checkAxis (phases : PhaseMeshes saved proper)
    (pair : Fin (phases.clocks.intervals.length - 1)) (axis : Fin 3) : phases.AxisAttempt pair axis :=
  match saved.inspectEventRegion (phases.eventTime pair) axis with
  | .ready region =>
    .replacement region (AtTime.checkReplacementInWindow region
      (phases.previousAttempt pair) (phases.nextAttempt pair) (phases.eventWindow pair))
  | inspection => .inspection inspection

/-- Recover the comparison of the two actual Euler counts from an accepted original replacement. -/
public def AxisAttempt.eulerAgreement {phases : PhaseMeshes saved proper}
    {pair : Fin (phases.clocks.intervals.length - 1)} {axis : Fin 3} :
    phases.AxisAttempt pair axis →
      Option (PLift ((phases.previousAttempt pair).euler? = (phases.nextAttempt pair).euler?))
  | .replacement _ (.compared early late _ (.accepted ready)) =>
    let same := early.mesh.euler_eq_owner.trans (ready.euler_eq.symm.trans late.mesh.euler_eq_owner.symm)
    some ⟨early.euler?_eq.trans ((congrArg some same).trans late.euler?_eq.symm)⟩
  | _ => none

/-- Read the first successful direction directly from the retained original three attempts. -/
private def firstAxis {phases : PhaseMeshes saved proper} {pair : Fin (phases.clocks.intervals.length - 1)}
    (attempts : DependentVector (fun axis : Fin 3 => phases.AxisAttempt pair axis)) :
    Option { axis : Fin 3 // (attempts.get axis).eulerAgreement.isSome = true } := by
  match Check.check (fun axis => (attempts.get axis).eulerAgreement.isSome = false) with
  | .valid _ => exact none
  | .invalid axis absent =>
    cases seen : (attempts.get axis).eulerAgreement.isSome with
    | false => exact (absent seen).elim
    | true => exact some ⟨axis, seen⟩

set_option genInjectivity false in
/-- The paid axial comparison or an actual changed-cell fallback using the same phase meshes. -/
public inductive EventCheck (phases : PhaseMeshes saved proper)
    (pair : Fin (phases.clocks.intervals.length - 1))
    (directions : DependentVector (fun axis : Fin 3 => phases.AxisAttempt pair axis)) where
  /-- An actual indexed axial comparison already paid for this event. -/
  | axial (axis : Fin 3) (paid : (directions.get axis).eulerAgreement.isSome = true)
  /-- The original previous phase was not ready for the changed-cell comparison. -/
  | previous (missing : (phases.previousAttempt pair).retain = none)
  /-- The original following phase was not ready for the changed-cell comparison. -/
  | following (first : AtTime.RetainedMesh (phases.previousAttempt pair))
      (missing : (phases.nextAttempt pair).retain = none)
  /-- The actual changed-cell comparison kept both original phase meshes. -/
  | changed (first : AtTime.RetainedMesh (phases.previousAttempt pair))
      (last : AtTime.RetainedMesh (phases.nextAttempt pair))
      (checked : AtTime.ChangedReplacementCheck first last (phases.eventTime pair))
      (original : checked = AtTime.checkChangedReplacement (phases.eventWindow pair) first last)

/-- Use the changing original tetrahedra when no original axial comparison succeeds. -/
public def checkEvent (phases : PhaseMeshes saved proper) (pair : Fin (phases.clocks.intervals.length - 1))
    (directions : DependentVector (fun axis : Fin 3 => phases.AxisAttempt pair axis)) :
    phases.EventCheck pair directions := by
  match firstAxis directions with
  | some paid => exact .axial paid.val paid.property
  | none =>
    match earlier : (phases.previousAttempt pair).retain with
    | none => exact .previous earlier
    | some first =>
      match later : (phases.nextAttempt pair).retain with
      | none => exact .following first later
      | some last => exact .changed first last (AtTime.checkChangedReplacement (phases.eventWindow pair) first last) rfl

/-- Read the two same original phase Euler counts from either kind of checked event replacement. -/
public def EventCheck.eulerAgreement {phases : PhaseMeshes saved proper}
    {pair : Fin (phases.clocks.intervals.length - 1)}
    {directions : DependentVector (fun axis : Fin 3 => phases.AxisAttempt pair axis)} :
    phases.EventCheck pair directions →
      Option (PLift ((phases.previousAttempt pair).euler? = (phases.nextAttempt pair).euler?))
  | .axial axis _ => (directions.get axis).eulerAgreement
  | .changed first last checked _ =>
    match checked.eulerAgreement with
    | none => none
    | some paid =>
      let same := first.mesh.euler_eq_owner.trans (paid.down.trans last.mesh.euler_eq_owner.symm)
      some ⟨first.euler?_eq.trans ((congrArg some same).trans last.euler?_eq.symm)⟩
  | _ => none

set_option genInjectivity false in
/-- Original attempts on each of the three axes at every actual interior event.

An unresolved event keeps all three original results, including any
precise region or replacement obstruction. The phase bank remains the
original owner of the attempted meshes.
-/
public structure Chain (phases : PhaseMeshes saved proper) where
  /-- Three actual axial attempts per original consecutive pair of clock intervals. -/
  attempts : DependentVector (fun pair : Fin (phases.clocks.intervals.length - 1) =>
    DependentVector (fun axis : Fin 3 => phases.AxisAttempt pair axis))
  /-- Each scheduled pair consumed the same original phase meshes on each axis. -/
  attempts_eq : ∀ pair axis, (attempts.get pair).get axis = phases.checkAxis pair axis
  /-- The actual preferred result at each original event, reusing its three directional attempts. -/
  events : DependentVector (fun pair : Fin (phases.clocks.intervals.length - 1) =>
    phases.EventCheck pair (attempts.get pair))
  /-- Each preferred result came from the actual retained directional attempts and phase meshes. -/
  events_eq : ∀ pair, events.get pair = phases.checkEvent pair (attempts.get pair)

namespace Chain

variable {phases : PhaseMeshes saved proper}

/-- Compare all original events in the same retained phase bank. -/
public def build (phases : PhaseMeshes saved proper) : phases.Chain := by
  let checkPair (pair : Fin (phases.clocks.intervals.length - 1)) :=
    DependentVector.ofFn (phases.checkAxis pair)
  let directions := DependentVector.ofFn checkPair
  let event (pair : Fin (phases.clocks.intervals.length - 1)) := phases.checkEvent pair (directions.get pair)
  refine ⟨directions, ?_, DependentVector.ofFn event, DependentVector.ofFn_get event⟩
  intro pair axis
  change (directions.get pair).get axis = _
  unfold directions
  rw [DependentVector.ofFn_get checkPair pair]
  exact DependentVector.ofFn_get _ axis

/-- Read the first checked direction for this actual event, if one of the original attempts succeeded. -/
public def acceptedAxis (chain : phases.Chain) (pair : Fin (phases.clocks.intervals.length - 1)) :
    Option { axis : Fin 3 // ((chain.attempts.get pair).get axis).eulerAgreement.isSome = true } :=
  firstAxis (chain.attempts.get pair)

/-- Read a paid Euler comparison for the actual event from its original axial or changed-cell assessment. -/
public def acceptedEvent (chain : phases.Chain) (pair : Fin (phases.clocks.intervals.length - 1)) :
    Option (PLift ((phases.previousAttempt pair).euler? = (phases.nextAttempt pair).euler?)) :=
  (chain.events.get pair).eulerAgreement

/-- The selected original direction gives an Euler equality for the same two stored phase attempts. -/
private theorem adjacentEuler (chain : phases.Chain) (pair : Fin (phases.clocks.intervals.length - 1))
    (axis : { axis : Fin 3 // ((chain.attempts.get pair).get axis).eulerAgreement.isSome = true }) :
    (phases.previousAttempt pair).euler? = (phases.nextAttempt pair).euler? := by
  cases read : ((chain.attempts.get pair).get axis.val).eulerAgreement with
  | none =>
    have impossible := (congrArg Option.isSome read).symm.trans axis.property
    cases impossible
  | some agreement => exact agreement.down

/-- Compose the actual adjacent Euler comparisons along the complete original ordered phase bank. -/
public theorem euler_eq_of_adjacent
    (adjacent : ∀ pair : Fin (phases.clocks.intervals.length - 1),
      (phases.previousAttempt pair).euler? = (phases.nextAttempt pair).euler?)
    (first last : Fin phases.clocks.intervals.length) :
    (phases.attempts.get first).euler? = (phases.attempts.get last).euler? := by
  let count := phases.clocks.intervals.length
  let zero : Fin count := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le first.val) first.isLt⟩
  have fromStart : ∀ index (inside : index < count),
      (phases.attempts.get zero).euler? = (phases.attempts.get ⟨index, inside⟩).euler? := by
    intro index
    induction index with
    | zero =>
      intro inside
      rfl
    | succ index retained =>
      intro inside
      let pair : Fin (count - 1) := ⟨index, by omega0⟩
      have firstInside : index < count := Nat.lt_trans (Nat.lt_succ_self index) inside
      exact (retained firstInside).trans (adjacent pair)
  exact (fromStart first.val first.isLt).symm.trans (fromStart last.val last.isLt)

/-- When every actual intervening event has a checked replacement, all original phase Euler reads agree. -/
public theorem euler_eq (chain : phases.Chain)
    (accepted : ∀ pair, (chain.acceptedAxis pair).isSome = true)
    (first last : Fin phases.clocks.intervals.length) :
    (phases.attempts.get first).euler? = (phases.attempts.get last).euler? :=
  euler_eq_of_adjacent (fun pair => by
    cases chosen : chain.acceptedAxis pair with
    | none =>
      have impossible := (congrArg Option.isSome chosen).symm.trans (accepted pair)
      cases impossible
    | some axis => exact chain.adjacentEuler pair axis) first last

/-- All unresolved original phases, retaining the original midpoint indices in clock order. -/
public def unresolvedPhases (_chain : phases.Chain) : List (Fin phases.clocks.intervals.length) :=
  (List.ofFn fun phase => phase).filter (fun phase => decide ((phases.attempts.get phase).euler?.isSome = false))

/-- Every and only original phase with no successfully retained mesh is listed. -/
public theorem mem_unresolvedPhases (chain : phases.Chain) (phase : Fin phases.clocks.intervals.length) :
    phase ∈ chain.unresolvedPhases ↔ (phases.attempts.get phase).euler?.isSome = false := by
  unfold unresolvedPhases
  exact ⟨fun member => of_decide_eq_true (mem_filter.mp member).2,
    fun failure => mem_filter.mpr ⟨mem_ofFn.mpr ⟨phase, rfl⟩, decide_eq_true failure⟩⟩

/-- All original interior event slots with unresolved axial and changed-cell comparisons. -/
public def unresolvedEvents (chain : phases.Chain) : List (Fin (phases.clocks.intervals.length - 1)) :=
  (List.ofFn fun pair => pair).filter (fun pair => decide ((chain.acceptedEvent pair).isSome = false))

/-- Every and only original event lacking a checked replacement is listed. -/
public theorem mem_unresolvedEvents (chain : phases.Chain) (pair : Fin (phases.clocks.intervals.length - 1)) :
    pair ∈ chain.unresolvedEvents ↔ (chain.acceptedEvent pair).isSome = false := by
  unfold unresolvedEvents
  exact ⟨fun member => of_decide_eq_true (mem_filter.mp member).2,
    fun failure => mem_filter.mpr ⟨mem_ofFn.mpr ⟨pair, rfl⟩, decide_eq_true failure⟩⟩

/-- Every original phase prepared and every interior event has a checked replacement. -/
public structure Agreement (chain : phases.Chain) : Prop where
  /-- Each original clock interval retained a successful midpoint mesh. -/
  ready : ∀ phase, (phases.attempts.get phase).euler?.isSome = true
  /-- Each original interior clock retained an accepted replacement. -/
  crossed : ∀ pair, (chain.acceptedEvent pair).isSome = true

set_option genInjectivity false in
/-- The finished phase comparison or an original unresolved mesh or event.

The result is indexed by the entire original chain. All unresolved midpoint
and event indices remain available, together with their attempted meshes
and their full directional inspection or comparison records.
-/
public inductive Verification (chain : phases.Chain) where
  /-- An original midpoint could not retain a ready mesh. -/
  | phase (index : Fin phases.clocks.intervals.length) (failure : index ∈ chain.unresolvedPhases)
  /-- All original midpoints retained ready meshes, but a particular original event remains unresolved. -/
  | event (index : Fin (phases.clocks.intervals.length - 1)) (failure : index ∈ chain.unresolvedEvents)
  /-- Each original midpoint and event is covered by the retained observations. -/
  | agrees (agreement : chain.Agreement)

/-- Check that all original open-phase meshes and all actual interior events succeeded. -/
public def verify (chain : phases.Chain) : chain.Verification := by
  match Check.check (fun phase => (phases.attempts.get phase).euler?.isSome = true) with
  | .invalid index missing =>
    refine .phase index ((chain.mem_unresolvedPhases index).mpr ?_)
    cases read : (phases.attempts.get index).euler?.isSome with
    | false => rfl
    | true => exact (missing read).elim
  | .valid ready =>
    match Check.check (fun pair => (chain.acceptedEvent pair).isSome = true) with
    | .invalid index missing =>
      refine .event index ((chain.mem_unresolvedEvents index).mpr ?_)
      cases read : (chain.acceptedEvent index).isSome with
      | false => rfl
      | true => exact (missing read).elim
    | .valid crossed => exact .agrees ⟨ready, crossed⟩

/-- Recover the actual original mesh from any accepted open phase without running the mesh builder. -/
public def Agreement.meshAt {chain : phases.Chain} (agreement : chain.Agreement)
    (phase : Fin phases.clocks.intervals.length) : AtTime.RetainedMesh (phases.attempts.get phase) := by
  cases read : (phases.attempts.get phase).retain with
  | some original => exact original
  | none =>
    have ready := agreement.ready phase
    unfold AtTime.MeshCheck.euler? at ready
    rw [read] at ready
    cases ready

/-- All actual original open-phase meshes have the same Euler characteristic after every checked replacement. -/
public theorem Agreement.euler_eq {chain : phases.Chain} (agreement : chain.Agreement)
    (first last : Fin phases.clocks.intervals.length) :
    (agreement.meshAt first).mesh.euler = (agreement.meshAt last).mesh.euler :=
  Option.some.inj ((agreement.meshAt first).euler?_eq.symm.trans
    ((euler_eq_of_adjacent (fun pair => by
      cases verified : chain.acceptedEvent pair with
      | some equality => exact equality.down
      | none =>
        have impossible := (congrArg Option.isSome verified).symm.trans (agreement.crossed pair)
        cases impossible) first last).trans (agreement.meshAt last).euler?_eq))

end Chain

end PhaseMeshes

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples
