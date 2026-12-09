module

public import Purelib.Data.Vector.Dependent
public import Purelib.RootIsolation.Newton.Band.Build
import Purelib.RootIsolation.Progressive.Power.Unit.Move.Overlap.Preparation
import Purelib.RootIsolation.Refinement.Basic
public import Purelib.RootIsolation.Refinement.Source

public import Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Matching
public import Purelib.RootIsolation.Progressive.Power.Frame.Preparation
public import Purelib.RootIsolation.Progressive.Power.Unit.Move.Track.Preparation
public import Purelib.RootIsolation.Exact.Ownership.Replay
import Purelib.RootIsolation.Power.Isolation
import Purelib.Data.Gaussian.Norm.Nonzero
import Purelib.Polynomial.Power.Gaussian.Reference

/-! # Original transported-to-target owner matching from retained partition and track caches -/

public section

namespace Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Matching.Preparation

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Nonzero (nonzero_of_normSq_eq_one)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Polynomial
open Purelib.Polynomial.Power.Gaussian

/-- Restore the complete original transported owner selection from actual retained caches.

The target partition includes its original track and remainder cells. The
transported source track and its actual assignment-radius refinement are
retained independently; their readbacks identify the original deterministic
selection and preserve its source and target occurrences.
-/
@[expose] def fromCaches {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (index : Fin (Power.Gaussian.reference target degree).degree)
    (targetFrame : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (cachedTrack : { value : RootIsolation.Track.Basic.WindingOneTrack
      (Power.Gaussian.rootPolynomial target degree)
      (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = Move.Track.unitTransportedFrameTrack sourceUnit targetUnit degree degreeTwo small index })
    (refined : Exact.Ownership.Replay.Refined targetFrame.isolation cachedTrack.val) :
    Exact.Ownership.Basic.OwnerSelection
      (Power.Isolation.isolationResult (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo).boxes.isolation
      (Move.Track.unitTransportedFrameTrack sourceUnit targetUnit degree degreeTwo small index) :=
  let input := Power.Isolation.isolationInput (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo
  Exact.Ownership.Replay.fromReadbacks input.degreeAtLeastTwo input.squarefree input.elimination _ _
    (Move.Track.unitTransportedFrameTrack_supported sourceUnit targetUnit degree degreeTwo small index)
    targetFrame.isolation targetFrame.isolation_eq cachedTrack.val cachedTrack.property refined

/-- Restored partition, track and refinement caches give the complete original owner selection. -/
theorem fromCaches_eq {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (index : Fin (Power.Gaussian.reference target degree).degree)
    (targetFrame : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (cachedTrack : { value : RootIsolation.Track.Basic.WindingOneTrack
      (Power.Gaussian.rootPolynomial target degree)
      (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = Move.Track.unitTransportedFrameTrack sourceUnit targetUnit degree degreeTwo small index })
    (refined : Exact.Ownership.Replay.Refined targetFrame.isolation cachedTrack.val) :
    fromCaches sourceUnit targetUnit degree degreeTwo small index targetFrame cachedTrack refined =
      unitTransportedOwnerSelection sourceUnit targetUnit degree degreeTwo small index :=
  Exact.Ownership.Replay.fromReadbacks_eq _ _ _ _ _ _ _ _ _ _ _

/-- A retained complete selection with its original deterministic assignment readback. -/
abbrev Selection {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (index : Fin (Power.Gaussian.reference target degree).degree) :=
  { value : Exact.Ownership.Basic.OwnerSelection
      (Power.Isolation.isolationResult (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo).boxes.isolation
      (Move.Track.unitTransportedFrameTrack sourceUnit targetUnit degree degreeTwo small index) //
    value = unitTransportedOwnerSelection sourceUnit targetUnit degree degreeTwo small index }

/-- Read the selected occurrence directly from the actual retained complete matching. -/
@[expose] def selected {source target : Canonical}
    {sourceUnit : normSq source = 1} {targetUnit : normSq target = 1}
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo}
    {index : Fin (Power.Gaussian.reference target degree).degree}
    (selection : Selection sourceUnit targetUnit degree degreeTwo small index) :
    Fin (Power.Gaussian.reference target degree).degree :=
  Fin.cast (unitTargetTrackCountEq targetUnit degree degreeTwo) selection.val.owner

/-- The actual retained occurrence is the original finite owner-assignment map. -/
theorem selected_eq {source target : Canonical}
    {sourceUnit : normSq source = 1} {targetUnit : normSq target = 1}
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo}
    {index : Fin (Power.Gaussian.reference target degree).degree}
    (selection : Selection sourceUnit targetUnit degree degreeTwo small index) :
    selected selection = unitRebaseMap sourceUnit targetUnit degree degreeTwo small index :=
  congrArg (fun selected => Fin.cast (unitTargetTrackCountEq targetUnit degree degreeTwo)
    (Exact.Ownership.Basic.OwnerSelection.owner selected)) selection.property

/-- An actual certified assignment of the original transported raw owner and target partition.

The source is the original transported owner before tolerance-one extraction.
Its actual supplied refinement is retained without a canonical-state equality.
-/
abbrev Assignment {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (index : Fin (Power.Gaussian.reference target degree).degree) :=
  Exact.Ownership.Basic.Assignment
    (Power.Isolation.isolationResult (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo).boxes.isolation
    (Move.Track.unitTransportedRawState sourceUnit targetUnit degree degreeTwo small
      (Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo index))

/-- Assign an actual refinement of the original transported raw owner to the retained target partition.

The original raw box and occurrence remain the source. The supplied state
already pays the exact partition assignment radius; no intermediate
canonical track or tolerance-one extraction is evaluated.
-/
@[expose] def fromRawRefinement {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (index : Fin (Power.Gaussian.reference target degree).degree)
    (targetFrame : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (refinement : RootIsolation.Refinement
      (Move.Track.unitTransportedRawState sourceUnit targetUnit degree degreeTwo small
        (Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo index))
      (Exact.Ownership.Radius.assignmentRadius _ _ targetFrame.isolation)) :
    Assignment sourceUnit targetUnit degree degreeTwo small index :=
  let input := targetFrame.input
  Exact.Ownership.Prepare.fromRawReadbacks input.degreeAtLeastTwo input.squarefree targetFrame.elimination _ _
    (Move.Track.Preparation.raw_supported sourceUnit targetUnit degree degreeTwo small index)
    targetFrame.isolation targetFrame.isolation_eq _ rfl refinement

/-- Assign a supplied refinement using complete retained raw-owner and target-partition readbacks.

The cached source can be the exact value returned by `rawFromFrame`. Both
complete equalities transport the original owners, while the actual successful
state and its numerical bound are consumed without recomputation.
-/
@[expose] def fromRawReadbacks {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (index : Fin (Power.Gaussian.reference target degree).degree)
    (targetFrame : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (cachedRaw : { value : Move.Track.Preparation.Raw target degree //
      value = Move.Track.unitTransportedRawState sourceUnit targetUnit degree degreeTwo small
        (Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo index) })
    (refinement : RootIsolation.Refinement cachedRaw.val
      (Exact.Ownership.Radius.assignmentRadius _ _ targetFrame.isolation)) :
    Assignment sourceUnit targetUnit degree degreeTwo small index :=
  let input := targetFrame.input
  Exact.Ownership.Prepare.fromRawReadbacks input.degreeAtLeastTwo input.squarefree targetFrame.elimination _ _
    (Move.Track.Preparation.raw_supported sourceUnit targetUnit degree degreeTwo small index)
    targetFrame.isolation targetFrame.isolation_eq cachedRaw.val cachedRaw.property refinement

/-- Raw-owner assignment retains the complete supplied winding-one state. -/
theorem fromRawRefinement_state {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (index : Fin (Power.Gaussian.reference target degree).degree)
    (targetFrame : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (refinement : RootIsolation.Refinement
      (Move.Track.unitTransportedRawState sourceUnit targetUnit degree degreeTwo small
        (Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo index))
      (Exact.Ownership.Radius.assignmentRadius _ _ targetFrame.isolation)) :
    (fromRawRefinement sourceUnit targetUnit degree degreeTwo small index targetFrame refinement).refinement.state =
      refinement.state := by
  rcases targetFrame with ⟨frame, isolation, input, elimination, ⟨frameEq, isolationEq, inputEq, eliminationEq⟩⟩
  cases isolationEq
  rfl

/-- Complete raw-source and partition readbacks retain the actual supplied numerical state. -/
theorem fromRawReadbacks_state {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (index : Fin (Power.Gaussian.reference target degree).degree)
    (targetFrame : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (cachedRaw : { value : Move.Track.Preparation.Raw target degree //
      value = Move.Track.unitTransportedRawState sourceUnit targetUnit degree degreeTwo small
        (Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo index) })
    (refinement : RootIsolation.Refinement cachedRaw.val
      (Exact.Ownership.Radius.assignmentRadius _ _ targetFrame.isolation)) :
    (fromRawReadbacks sourceUnit targetUnit degree degreeTwo small index targetFrame
      cachedRaw refinement).refinement.state =
      refinement.state := by
  rcases targetFrame with ⟨frame, isolation, input, elimination, ⟨frameEq, isolationEq, inputEq, eliminationEq⟩⟩
  rcases cachedRaw with ⟨raw, rawEq⟩
  cases isolationEq
  cases rawEq
  rfl

/-- Assign the original transported occurrence using its actual certified refinement and retained target partition.

The locator consumes the supplied state, original assignment radius and full
partition cache. Owner agreement is derived internally from finite winding
counts, not accepted as an input relation or canonical-state equality.
-/
@[expose] def fromRefinement {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (index : Fin (Power.Gaussian.reference target degree).degree)
    (targetFrame : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (cachedTrack : { value : RootIsolation.Track.Basic.WindingOneTrack
      (Power.Gaussian.rootPolynomial target degree)
      (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = Move.Track.unitTransportedFrameTrack sourceUnit targetUnit degree degreeTwo small index })
    (refinement : RootIsolation.Refinement cachedTrack.val.initial.raw
      (Exact.Ownership.Radius.assignmentRadius _ _ targetFrame.isolation)) :
    Assignment sourceUnit targetUnit degree degreeTwo small index :=
  let raw := Move.Track.unitTransportedRawState sourceUnit targetUnit degree degreeTwo small
    (Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo index)
  have contained : cachedTrack.val.initial.box.Refines raw.box := by
    rewrite [cachedTrack.property]
    exact Move.Track.Preparation.track_initial_refines_raw sourceUnit targetUnit degree degreeTwo small index
  fromRawRefinement sourceUnit targetUnit degree degreeTwo small index targetFrame
    (refinement.withSource raw contained)

namespace Assignment

/-- Read the original bounded target occurrence from the actual assignment. -/
@[expose] def selected {source target : Canonical}
    {sourceUnit : normSq source = 1} {targetUnit : normSq target = 1}
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo}
    {index : Fin (Power.Gaussian.reference target degree).degree}
    (assignment : Assignment sourceUnit targetUnit degree degreeTwo small index) :
    Fin (Power.Gaussian.reference target degree).degree :=
  Fin.cast (unitTargetTrackCountEq targetUnit degree degreeTwo) assignment.owner

/-- The actual selected occurrence equals the original finite owner-assignment map.

The actual and canonical refinements are both strictly inside the same
original transported winding-four owner. Their finite count comparison
identifies only the owner index, retaining the actual supplied state.
-/
theorem selected_eq {source target : Canonical}
    {sourceUnit : normSq source = 1} {targetUnit : normSq target = 1}
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo}
    {index : Fin (Power.Gaussian.reference target degree).degree}
    (assignment : Assignment sourceUnit targetUnit degree degreeTwo small index) :
    selected assignment = unitRebaseMap sourceUnit targetUnit degree degreeTwo small index := by
  let input := Power.Isolation.isolationInput (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo
  let raw := Move.Track.unitTransportedRawState sourceUnit targetUnit degree degreeTwo small
    (Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo index)
  let canonical := (unitTransportedOwnerSelection sourceUnit targetUnit degree degreeTwo small index).toAssignment
  let retained : Exact.Ownership.Basic.Assignment _ raw :=
    { refinement := canonical.refinement.withSource raw
        (Move.Track.Preparation.track_initial_refines_raw sourceUnit targetUnit degree degreeTwo small index)
      owner := canonical.owner
      strict := canonical.strict }
  have same := Exact.Ownership.Prepare.same_owner input.degreeAtLeastTwo input.squarefree input.elimination
    (Move.Track.Preparation.raw_windingFour sourceUnit targetUnit degree degreeTwo small index) assignment retained
  exact congrArg (fun owner => Fin.cast (unitTargetTrackCountEq targetUnit degree degreeTwo) owner) same

end Assignment

/-- Original transported track stages and complete owner selection using one saved target preparation.

The raw source, accuracy-one band, winding-one state and Newton track remain
the original values. The final selection retains the exact original
assignment-radius refinement of that same stored track.
-/
@[expose] def Transported {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (index : Fin (Power.Gaussian.reference target degree).degree)
    (targetFrame : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo) :=
  (_bridge : {value : Owner.Bridge.Basic.OwnerBridge
      (Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo).polynomial
      (Move.Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small).polynomial //
    value = Move.Overlap.unitMoveBridge sourceUnit targetUnit degree degreeTwo small
      (Fin.cast (Move.Frame.unitMoveCountEq sourceUnit targetUnit degree degreeTwo).symm index)}) ×
  (raw : {value : Move.Track.Preparation.Raw target degree //
    value = Move.Track.unitTransportedRawState sourceUnit targetUnit degree degreeTwo small
      (Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo index)}) ×
    (_band : {value : Newton.Band.Basic.Output targetFrame.input.squarefree raw.val 1 //
      value = Newton.Band.Build.extract targetFrame.input.degreeAtLeastTwo targetFrame.input.squarefree
        targetFrame.elimination raw.val (by decide : (0 : Data.Rat.Fraction.Rational) < 1)}) ×
    (_state : {value : Move.Track.Preparation.State target degree //
      value = Move.Track.unitTransportedIsolatedState sourceUnit targetUnit degree degreeTwo small
        (Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo index)}) ×
    (track : {value : Track.Basic.WindingOneTrack (Power.Gaussian.rootPolynomial target degree)
        (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target degree)) //
      value = Move.Track.unitTransportedFrameTrack sourceUnit targetUnit degree degreeTwo small index}) ×
    {selection : Selection sourceUnit targetUnit degree degreeTwo small index //
      selection.val.refined = track.val.refine track.val.initial
        (Exact.Ownership.Radius.assignmentRadius _ _ targetFrame.isolation)
        (Exact.Ownership.Radius.assignmentRadius_pos _ _ targetFrame.isolation)}

/-- Prepare an original transported track and selection from the actual saved robust source owner.

The saved target input, elimination and partition are executable arguments.
The accuracy-one extraction and subsequent assignment-radius refinement keep
the original requests and numerical results; no canonical target input or
isolation producer is evaluated by this construction.
-/
def prepareFromOwner {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (index : Fin (Power.Gaussian.reference target degree).degree)
    (targetFrame : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (sourceOwner : Owner.Local.Preparation.Prepared
      ((Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo).owner
        (Fin.cast (Move.Frame.unitMoveCountEq sourceUnit targetUnit degree degreeTwo).symm index)))
    (radius : Data.Rat.Fraction.Rational)
    (radiusEq : radius = Exact.Ownership.Radius.assignmentRadius _ _ targetFrame.isolation)
    (positive : 0 < radius) :
    Transported sourceUnit targetUnit degree degreeTwo small index targetFrame := by
  let sourceIndex := Fin.cast (Move.Frame.unitMoveCountEq sourceUnit targetUnit degree degreeTwo).symm index
  let firstBridge := Move.Overlap.Preparation.fromSource sourceUnit targetUnit degree degreeTwo small
    sourceIndex sourceOwner
  let raw := Move.Track.Preparation.rawFromBridge sourceUnit targetUnit degree degreeTwo small index firstBridge
  let band := Newton.Band.Build.extract targetFrame.input.degreeAtLeastTwo targetFrame.input.squarefree
    targetFrame.elimination raw.val (by decide : (0 : Data.Rat.Fraction.Rational) < 1)
  let state := Move.Track.Preparation.stateFromCachedBand sourceUnit targetUnit degree degreeTwo small
    (Move.Track.unitMoveSourceDegreeIndex sourceUnit targetUnit degree degreeTwo index)
    targetFrame.input targetFrame.input_eq targetFrame.elimination targetFrame.elimination_eq raw band rfl
  let track := Move.Track.Preparation.frameTrackFromCachedState sourceUnit targetUnit degree degreeTwo small
    index targetFrame.input targetFrame.input_eq targetFrame.elimination targetFrame.elimination_eq state
  let saved : Exact.Ownership.Replay.Refined targetFrame.isolation track.val :=
    ⟨track.val.refine track.val.initial radius positive, by cases radiusEq; rfl⟩
  let selected := Exact.Ownership.Replay.fromReadbacks targetFrame.input.degreeAtLeastTwo
    targetFrame.input.squarefree targetFrame.elimination _ _
    (Move.Track.unitTransportedFrameTrack_supported sourceUnit targetUnit degree degreeTwo small index)
    targetFrame.isolation targetFrame.isolation_eq track.val track.property saved
  have selectedEq : selected = unitTransportedOwnerSelection sourceUnit targetUnit degree degreeTwo small index := by
    have retained : selected = fromCaches sourceUnit targetUnit degree degreeTwo small index
        targetFrame track saved := by
      rcases targetFrame with ⟨frame, isolation, input, elimination, ⟨frameEq, isolationEq, inputEq, eliminationEq⟩⟩
      cases inputEq
      cases eliminationEq
      rfl
    exact retained.trans (fromCaches_eq sourceUnit targetUnit degree degreeTwo small index targetFrame track saved)
  have stateEq : selected.refined = saved.val :=
    Exact.Ownership.Replay.fromReadbacks_refined targetFrame.input.degreeAtLeastTwo targetFrame.input.squarefree
      targetFrame.elimination _ _
      (Move.Track.unitTransportedFrameTrack_supported sourceUnit targetUnit degree degreeTwo small index)
      targetFrame.isolation targetFrame.isolation_eq track.val track.property saved
  exact ⟨firstBridge, raw, ⟨band, rfl⟩, state, track, ⟨selected, selectedEq⟩,
    stateEq.trans saved.property⟩

namespace Transported

variable {source target : Canonical} {sourceUnit : normSq source = 1} {targetUnit : normSq target = 1}
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo}
    {index : Fin (Power.Gaussian.reference target degree).degree}
    {targetFrame : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo}

/-- Read the same retained forward bridge before any target extraction or rebase refinement. -/
@[expose] def bridge (entry : Transported sourceUnit targetUnit degree degreeTwo small index targetFrame) := entry.1

/-- Read the same stored raw transported owner, before either numerical extraction. -/
@[expose] def raw (entry : Transported sourceUnit targetUnit degree degreeTwo small index targetFrame) := entry.2.1

/-- Read the same stored accuracy-one Newton band and its complete original readback. -/
@[expose] def band (entry : Transported sourceUnit targetUnit degree degreeTwo small index targetFrame) := entry.2.2.1

/-- Read the same stored winding-one state at the original accuracy-one request. -/
@[expose] def state (entry : Transported sourceUnit targetUnit degree degreeTwo small index targetFrame) :=
  entry.2.2.2.1

/-- Read the same actual original transported Newton track. -/
@[expose] def track (entry : Transported sourceUnit targetUnit degree degreeTwo small index targetFrame) :=
  entry.2.2.2.2.1

/-- Read the same complete original partition selection and its saved refined state. -/
@[expose] def selection (entry : Transported sourceUnit targetUnit degree degreeTwo small index targetFrame) :
    Selection sourceUnit targetUnit degree degreeTwo small index := entry.2.2.2.2.2.val

/-- The selected bridge state is exactly the refinement of the actual stored track at the original radius. -/
theorem selection_refined (entry : Transported sourceUnit targetUnit degree degreeTwo small index targetFrame) :
    entry.selection.val.refined = entry.track.val.refine entry.track.val.initial
      (Exact.Ownership.Radius.assignmentRadius _ _ targetFrame.isolation)
      (Exact.Ownership.Radius.assignmentRadius_pos _ _ targetFrame.isolation) := entry.2.2.2.2.2.property

/-- The stored selected occurrence remains the original deterministic owner-assignment index. -/
theorem selected_eq (entry : Transported sourceUnit targetUnit degree degreeTwo small index targetFrame) :
    selected entry.selection = unitRebaseMap sourceUnit targetUnit degree degreeTwo small index :=
  Matching.Preparation.selected_eq entry.selection

end Transported

/-- Materialize the complete original rebase matching from saved owner selections.

The executable count and stored selections supply every forward reading.
The original bounded preimage search supplies the inverse in the same index
order, while pointwise original-selection laws prove injectivity.
-/
def matchingFromSelections {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (count : Nat) (countEq : count = (Power.Gaussian.reference target degree).degree)
    (entries : Data.Vector.DependentVector (fun index : Fin count =>
      Selection sourceUnit targetUnit degree degreeTwo small (Fin.cast countEq index))) :
    Data.Fin.Bijection (Power.Gaussian.reference target degree).degree
      (Power.Gaussian.reference target degree).degree := by
  let forward := fun index : Fin count => Fin.cast countEq.symm (selected (entries.get index))
  have injective : Function.Injective forward := by
    intro left right same
    have selectedSame : selected (entries.get left) = selected (entries.get right) := by
      apply Fin.ext
      exact congrArg (fun index : Fin count => index.val) same
    have originalSame := (selected_eq (entries.get left)).symm.trans
      (selectedSame.trans (selected_eq (entries.get right)))
    have indices := unitRebaseMap_injective sourceUnit targetUnit degree degreeTwo small originalSame
    apply Fin.ext
    exact congrArg (fun index : Fin (Power.Gaussian.reference target degree).degree => index.val) indices
  exact Data.Fin.Bijection.reindex countEq (Data.Fin.Bijection.ofInjectiveEndomap forward injective)

/-- The saved complete matching reads its supplied selected occurrence at every source. -/
theorem matchingFromSelections_forward {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (count : Nat) (countEq : count = (Power.Gaussian.reference target degree).degree)
    (entries : Data.Vector.DependentVector (fun index : Fin count =>
      Selection sourceUnit targetUnit degree degreeTwo small (Fin.cast countEq index)))
    (index : Fin (Power.Gaussian.reference target degree).degree) :
    (matchingFromSelections sourceUnit targetUnit degree degreeTwo small count countEq entries).forward index =
      selected (entries.get (Fin.cast countEq.symm index)) := by
  unfold matchingFromSelections
  apply Fin.ext
  exact congrArg (fun value : Fin count => value.val)
    (Data.Fin.Bijection.reindex_forward_original countEq _ index)

/-- Every forward reading agrees with the original rebase matching without equating functions. -/
theorem matchingFromSelections_same {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (count : Nat) (countEq : count = (Power.Gaussian.reference target degree).degree)
    (entries : Data.Vector.DependentVector (fun index : Fin count =>
      Selection sourceUnit targetUnit degree degreeTwo small (Fin.cast countEq index))) :
    Data.Fin.Bijection.Same
      (matchingFromSelections sourceUnit targetUnit degree degreeTwo small count countEq entries)
      (unitRebaseMatching sourceUnit targetUnit degree degreeTwo small) := by
  intro index
  have original := selected_eq (entries.get (Fin.cast countEq.symm index))
  have scalar : Fin.cast countEq (Fin.cast countEq.symm index) = index := by apply Fin.ext; rfl
  exact (matchingFromSelections_forward sourceUnit targetUnit degree degreeTwo small count countEq entries index).trans
    (original.trans (congrArg (unitRebaseMap sourceUnit targetUnit degree degreeTwo small) scalar))

/-- The inverse query preserves the original selected preimage at every target occurrence. -/
theorem matchingFromSelections_backward {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (count : Nat) (countEq : count = (Power.Gaussian.reference target degree).degree)
    (entries : Data.Vector.DependentVector (fun index : Fin count =>
      Selection sourceUnit targetUnit degree degreeTwo small (Fin.cast countEq index)))
    (index : Fin (Power.Gaussian.reference target degree).degree) :
    (matchingFromSelections sourceUnit targetUnit degree degreeTwo small count countEq entries).backward index =
      (unitRebaseMatching sourceUnit targetUnit degree degreeTwo small).backward index :=
  Data.Fin.Bijection.Basic.reverse_same
    (matchingFromSelections_same sourceUnit targetUnit degree degreeTwo small count countEq entries) index

end Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Matching.Preparation

end
