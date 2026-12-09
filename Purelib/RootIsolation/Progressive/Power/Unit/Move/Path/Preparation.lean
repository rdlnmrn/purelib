module

import Purelib.RootIsolation.Progressive.Power.Unit.Move.Overlap.Preparation
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.RootIsolation.Owner.Bridge.Basic

public import Purelib.RootIsolation.Progressive.Power.Unit.Move.Path
public import Purelib.RootIsolation.Progressive.Power.Frame.Preparation
public import Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Overlap.Preparation
public import Purelib.RootIsolation.Progressive.Power.Unit.Frame.Overlap.Preparation

open Purelib.RootIsolation.Power.Unit
open Purelib.RootIsolation.Progressive.Power.Unit.Frame
open Purelib.RootIsolation.Progressive.Power.Unit.Rebase

/-! # Original unit-power paths consuming their retained complete target frame -/

public section

namespace Purelib.RootIsolation.Progressive.Power.Unit.Move.Path.Preparation

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Nonzero (nonzero_of_normSq_eq_one)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.RootIsolation.Progressive.Chamber.Overlap (ChamberOverlap)
open Purelib.RootIsolation.Progressive.Chamber.Path.Basic (ChamberPath)

/-- Build the exact original three-overlap path with its saved independently isolated target frame.

All original overlap matchings and bridge selectors remain their original
complete records, transported only along the retained whole-frame equality.
The explicit body lets owner-cache construction follow these same three
original cons cells without materializing the canonical target isolation.
-/
@[expose] def fromFrame {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (prepared : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo) :
    { value : ChamberPath
      (Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo)
      (Frame.robustChamberFrame (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo) //
      value = unitSmallMovePath sourceUnit targetUnit degree degreeTwo small } :=
  let second : ChamberOverlap (Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small)
      prepared.frame := prepared.frame_eq.symm ▸
    Rebase.Overlap.unitRebaseOverlap sourceUnit targetUnit degree degreeTwo small
  let third : ChamberOverlap prepared.frame
      (Frame.robustChamberFrame (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo) :=
    (Overlap.Preparation.fromFrame
      (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo prepared).val
  let path := ChamberPath.cons (Overlap.unitMoveOverlap sourceUnit targetUnit degree degreeTwo small)
    (.cons second (.cons third (.nil _)))
  ⟨path, by
    rcases prepared with ⟨frame, _, _, _, ⟨same, _, _, _⟩⟩
    cases same
    rfl⟩

/-- The retained path has exactly the original three overlap occurrences. -/
theorem fromFrame_stepCount {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (prepared : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo) :
    (fromFrame sourceUnit targetUnit degree degreeTwo small prepared).val.stepCount = 3 := rfl

/-- Build three original endpoint overlaps using the actual retained middle assignment.

The first move and final robust rebase remain original overlaps. Only the
selected middle bridge uses the supplied certified refinement; its cached
matching preserves original owner indices pointwise, without identifying
this path with the canonical path's different numerical bridges.
-/
@[expose] def fromAssignment {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (index : (Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit)
      sourceUnit degree degreeTwo).Index)
    (prepared : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (assignment : Matching.Preparation.Assignment sourceUnit targetUnit degree degreeTwo small
      (Fin.cast (Move.Frame.unitMoveCountEq sourceUnit targetUnit degree degreeTwo) index)) :
    ChamberPath
      (Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo)
      (Frame.robustChamberFrame (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo) :=
  let second : ChamberOverlap (Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small)
      prepared.frame := prepared.frame_eq.symm ▸ Overlap.Preparation.overlapFromAssignment assignment
  let third := (Overlap.Preparation.fromFrame
    (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo prepared).val
  .cons (Overlap.unitMoveOverlap sourceUnit targetUnit degree degreeTwo small)
    (.cons second (.cons third (.nil _)))

/-- The actual assignment path retains all three ordered overlap occurrences. -/
theorem fromAssignment_stepCount {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (index : (Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit)
      sourceUnit degree degreeTwo).Index)
    (prepared : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (assignment : Matching.Preparation.Assignment sourceUnit targetUnit degree degreeTwo small
      (Fin.cast (Move.Frame.unitMoveCountEq sourceUnit targetUnit degree degreeTwo) index)) :
    (fromAssignment sourceUnit targetUnit degree degreeTwo small index prepared assignment).stepCount = 3 := rfl

/-- The final occurrence reads the actual assignment's cached selected index. -/
theorem fromAssignment_finalIndex {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (index : (Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit)
      sourceUnit degree degreeTwo).Index)
    (prepared : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (assignment : Matching.Preparation.Assignment sourceUnit targetUnit degree degreeTwo small
      (Fin.cast (Move.Frame.unitMoveCountEq sourceUnit targetUnit degree degreeTwo) index)) :
    (fromAssignment sourceUnit targetUnit degree degreeTwo small index prepared assignment).finalIndex index =
      Fin.cast (Frame.Overlap.isolationRobustCountEq (nonzero_of_normSq_eq_one targetUnit)
        targetUnit degree degreeTwo) assignment.selected := by
  rcases prepared with ⟨frame, _, _, _, ⟨same, _, _, _⟩⟩
  cases same
  unfold fromAssignment
  simp only [ChamberPath.finalIndex_cons, ChamberPath.finalIndex_nil,
    Overlap.unitMoveOverlap, Overlap.Preparation.fromFrame, Purelib.Data.Fin.Bijection.cast_forward]
  let rebaseCount := Frame.Overlap.isolationRobustCountEq (nonzero_of_normSq_eq_one targetUnit)
    targetUnit degree degreeTwo
  let moveCount := Move.Frame.unitMoveCountEq sourceUnit targetUnit degree degreeTwo
  let rebased := (Overlap.Preparation.overlapFromAssignment assignment).matching.forward
    (Fin.cast moveCount index)
  have selected : rebased = assignment.selected :=
    Overlap.Preparation.overlapFromAssignment_forward assignment
  change (Data.Fin.Bijection.cast rebaseCount).forward
      ((Overlap.Preparation.overlapFromAssignment assignment).matching.forward
        ((Data.Fin.Bijection.cast moveCount).forward index)) = Fin.cast rebaseCount assignment.selected
  rewrite [Data.Fin.Bijection.cast_forward moveCount index]
  exact (Data.Fin.Bijection.cast_forward rebaseCount rebased).trans (congrArg (Fin.cast rebaseCount) selected)

/-- Pointwise matching preserves the original final occurrence without a whole-path equality. -/
theorem fromAssignment_finalIndex_eq {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (index : (Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit)
      sourceUnit degree degreeTwo).Index)
    (prepared : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (assignment : Matching.Preparation.Assignment sourceUnit targetUnit degree degreeTwo small
      (Fin.cast (Move.Frame.unitMoveCountEq sourceUnit targetUnit degree degreeTwo) index)) :
    (fromAssignment sourceUnit targetUnit degree degreeTwo small index prepared assignment).finalIndex index =
      (unitSmallMovePath sourceUnit targetUnit degree degreeTwo small).finalIndex index := by
  rewrite [fromAssignment_finalIndex]
  have original := congrArg Fin.val
    (unitSmallMovePath_finalIndex_degree sourceUnit targetUnit degree degreeTwo small index)
  apply Fin.ext
  exact (congrArg Fin.val assignment.selected_eq).trans original.symm

open Purelib.RootIsolation.Progressive.Chamber.Frame (ChamberFrame)
open Purelib.Polynomial.Power.Gaussian

/-- Three retained overlap matchings carry the original scalar final-index action.

Only the supplied bridge vector, saved selections and final source vector
are read. The proof compares their three pointwise matching laws before
any complete edge preparation is supplied.
-/
private theorem fromCachedOverlaps_finalIndex {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (sourceFrame : {actual : ChamberFrame //
      actual = Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo})
    (targetFrame : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (targetRobust : {actual : ChamberFrame //
      actual = Frame.robustChamberFrame (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo})
    (bridges : Data.Vector (Owner.Bridge.Basic.OwnerBridge
      (Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo).polynomial
      (Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small).polynomial) sourceFrame.val.degree)
    (read : ∀ index : sourceFrame.val.Index, bridges index =
      Overlap.unitMoveBridge sourceUnit targetUnit degree degreeTwo small
        (Fin.cast (congrArg ChamberFrame.degree sourceFrame.property) index))
    (count : Nat) (countEq : count = (reference target degree).degree)
    (selections : Data.Vector.DependentVector (fun index : Fin count =>
      Matching.Preparation.Selection sourceUnit targetUnit degree degreeTwo small (Fin.cast countEq index)))
    (targetSources : Data.Vector.DependentVector (fun index : Fin degree.value =>
      Source.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo index))
    (index : sourceFrame.val.Index) :
    Fin.cast (congrArg ChamberFrame.degree targetRobust.property)
      ((ChamberPath.cons
        (Overlap.Preparation.fromBridges sourceUnit targetUnit degree degreeTwo small sourceFrame bridges read)
        (.cons
          (Eq.mpr (congrArg (fun frame : ChamberFrame =>
            ChamberOverlap (Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small) frame)
              targetFrame.frame_eq)
            (Overlap.Preparation.fromSelections count countEq selections))
          (.cons
            (Overlap.Preparation.fromSources (nonzero_of_normSq_eq_one targetUnit) targetUnit
              degree degreeTwo targetFrame targetRobust targetSources)
            (.nil targetRobust.val)))).finalIndex index) =
      (unitSmallMovePath sourceUnit targetUnit degree degreeTwo small).finalIndex
        (Fin.cast (congrArg ChamberFrame.degree sourceFrame.property) index) := by
  have compare
      {a b c d : ChamberFrame}
      (first originalFirst : ChamberOverlap a b) (second originalSecond : ChamberOverlap b c)
      (third originalThird : ChamberOverlap c d)
      (sameFirst : Data.Fin.Bijection.Same first.matching originalFirst.matching)
      (sameSecond : Data.Fin.Bijection.Same second.matching originalSecond.matching)
      (sameThird : Data.Fin.Bijection.Same third.matching originalThird.matching) (index : a.Index) :
      ((ChamberPath.cons first (.cons second (.cons third (.nil d)))).finalIndex index).val =
        ((ChamberPath.cons originalFirst
          (.cons originalSecond (.cons originalThird (.nil d)))).finalIndex index).val := by
    apply congrArg (fun actual : d.Index => actual.val)
    change third.matching.forward (second.matching.forward (first.matching.forward index)) =
      originalThird.matching.forward (originalSecond.matching.forward (originalFirst.matching.forward index))
    exact (congrArg (fun current => third.matching.forward (second.matching.forward current)) (sameFirst index)).trans
      ((congrArg third.matching.forward (sameSecond (originalFirst.matching.forward index))).trans
        (sameThird (originalSecond.matching.forward (originalFirst.matching.forward index))))
  rcases sourceFrame with ⟨sourceActual, sourceEq⟩
  cases sourceEq
  rcases targetRobust with ⟨targetActual, targetEq⟩
  cases targetEq
  rcases targetFrame with ⟨actual, isolation, input, elimination, ⟨frameEq, isolationEq, inputEq, eliminationEq⟩⟩
  cases frameEq
  unfold unitSmallMovePath
  dsimp only [Fin.cast]
  apply Fin.ext
  apply compare
  · intro current
    rewrite [Overlap.Preparation.fromBridges_matching]
    rfl
  · exact Overlap.Preparation.fromSelections_matching_same _ _ _
  · intro current
    rewrite [Overlap.Preparation.fromSources_matching]
    rfl

/-- Actual transported stages and one three-overlap path between the saved robust frames.

Every original source degree occurrence owns its raw state, accuracy-one
band, track and complete target selection. The path retains the three
ordered overlaps, including the same construction for a stationary join.
Its erased scalar invariant ties every saved path index to the original
unit-move action through the two retained whole-frame identities.
-/
@[expose] def Prepared {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (sourceFrame : {actual : ChamberFrame //
      actual = Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo})
    (targetFrame : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (targetRobust : {actual : ChamberFrame //
      actual = Frame.robustChamberFrame (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo}) :=
  (_entries : Data.Vector.DependentVector (fun index : Fin degree.value =>
    Matching.Preparation.Transported sourceUnit targetUnit degree degreeTwo small
      (Fin.cast (reference_degree target degree).symm
        index) targetFrame)) ×
    {path : ChamberPath sourceFrame.val targetRobust.val //
      ∀ index : sourceFrame.val.Index,
        Fin.cast (congrArg ChamberFrame.degree targetRobust.property) (path.finalIndex index) =
          (unitSmallMovePath sourceUnit targetUnit degree degreeTwo small).finalIndex
            (Fin.cast (congrArg ChamberFrame.degree sourceFrame.property) index)}

/-- The exact three overlap values retained in one prepared unit-move path.

The same path contains these values in move, rebase and robust order. Their
intermediate frames remain the original transported and isolated frames.
-/
@[expose] def Prepared.Phases {source target : Canonical}
    {sourceUnit : normSq source = 1} {targetUnit : normSq target = 1}
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo}
    {sourceFrame : {actual : ChamberFrame //
      actual = Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo}}
    {targetFrame : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo}
    {targetRobust : {actual : ChamberFrame //
      actual = Frame.robustChamberFrame (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo}}
    (prepared : Prepared sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust) :=
  (move : ChamberOverlap sourceFrame.val
    (Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small)) ×
  (rebase : ChamberOverlap (Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small)
    targetFrame.frame) ×
  {robust : ChamberOverlap targetFrame.frame targetRobust.val //
    prepared.2.val = .cons move (.cons rebase (.cons robust (.nil targetRobust.val)))}

/-- Prepare the original edge stages and three ordered overlaps from saved endpoint owner/source caches.

The root degree, actual endpoint frames, target input/elimination/partition
and supplied owner/source vectors are value arguments. Each original source
occurrence is extracted and assigned once before either matching direction
or a bridge query reads that stored entry.
-/
def prepareWithPhases {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (sourceFrame : {actual : ChamberFrame //
      actual = Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo})
    (targetFrame : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (targetRobust : {actual : ChamberFrame //
      actual = Frame.robustChamberFrame (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo})
    (sourceOwners : Data.Vector.DependentVector (fun index : sourceFrame.val.Index =>
      Owner.Local.Preparation.Prepared (sourceFrame.val.owner index)))
    (targetSources : Data.Vector.DependentVector (fun index : Fin degree.value =>
      Source.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo index)) :
    (prepared : Prepared sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust) ×
      Prepared.Phases prepared := by
  let originalOwners := Eq.mp (congrArg (fun frame : ChamberFrame =>
    (index : frame.Index) → Owner.Local.Preparation.Prepared (frame.owner index)) sourceFrame.property)
      (fun index => sourceOwners.get index)
  let count := degree.value
  let countEq := (reference_degree
    target degree).symm
  let radius := Exact.Ownership.Radius.assignmentRadius _ _ targetFrame.isolation
  have radiusPositive := Exact.Ownership.Radius.assignmentRadius_pos _ _ targetFrame.isolation
  let entries := Data.Vector.DependentVector.ofFn (fun index : Fin count =>
    let current := Fin.cast countEq index
    Matching.Preparation.prepareFromOwner sourceUnit targetUnit degree degreeTwo small current targetFrame
      (originalOwners (Fin.cast (Move.Frame.unitMoveCountEq sourceUnit targetUnit degree degreeTwo).symm current))
      radius rfl radiusPositive)
  let selections := Data.Vector.DependentVector.ofFn (fun index : Fin count => (entries.get index).selection)
  let sourceDegree := (congrArg ChamberFrame.degree sourceFrame.property).trans
    (Frame.robustChamberFrame_degree (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo)
  let firstBridges := Data.Vector.Basic.vectorOfFn (fun index : sourceFrame.val.Index =>
    (entries.get (Fin.cast sourceDegree index)).bridge.val)
  have firstRead (index : sourceFrame.val.Index) : firstBridges index =
      Overlap.unitMoveBridge sourceUnit targetUnit degree degreeTwo small
        (Fin.cast (congrArg ChamberFrame.degree sourceFrame.property) index) := by
    have scalar : Fin.cast (Move.Frame.unitMoveCountEq sourceUnit targetUnit degree degreeTwo).symm
        (Fin.cast countEq (Fin.cast sourceDegree index)) =
          Fin.cast (congrArg ChamberFrame.degree sourceFrame.property) index := by apply Fin.ext; rfl
    exact (Data.Vector.Basic.vectorOfFn_apply _ _).trans
      ((entries.get (Fin.cast sourceDegree index)).bridge.property.trans
        (congrArg (Overlap.unitMoveBridge sourceUnit targetUnit degree degreeTwo small) scalar))
  let first := Overlap.Preparation.fromBridges sourceUnit targetUnit degree degreeTwo small
    sourceFrame firstBridges firstRead
  let middle := Overlap.Preparation.fromSelections count countEq selections
  let second := Eq.mpr (congrArg (fun frame : ChamberFrame =>
    ChamberOverlap (Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small) frame)
      targetFrame.frame_eq) middle
  let third := Overlap.Preparation.fromSources (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo
    targetFrame targetRobust targetSources
  let prepared : Prepared sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust :=
    ⟨entries, ⟨.cons first (.cons second (.cons third (.nil targetRobust.val))), fun index =>
      fromCachedOverlaps_finalIndex sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame
        targetRobust firstBridges firstRead count countEq selections targetSources index⟩⟩
  exact ⟨prepared, first, second, ⟨third, rfl⟩⟩

/-- Prepare the original transported entries and three-overlap path from the saved endpoint caches.

The returned edge uses the original unit-move construction and keeps its
existing public type. The same source and target cache inputs determine the
stored entries and path.
-/
def prepare {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (sourceFrame : {actual : ChamberFrame //
      actual = Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo})
    (targetFrame : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (targetRobust : {actual : ChamberFrame //
      actual = Frame.robustChamberFrame (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo})
    (sourceOwners : Data.Vector.DependentVector (fun index : sourceFrame.val.Index =>
      Owner.Local.Preparation.Prepared (sourceFrame.val.owner index)))
    (targetSources : Data.Vector.DependentVector (fun index : Fin degree.value =>
      Source.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo index)) :
    Prepared sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust :=
  (prepareWithPhases sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust
    sourceOwners targetSources).1

/-- The phase-producing operation retains the existing complete prepared edge. -/
theorem prepareWithPhases_prepared {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (sourceFrame : {actual : ChamberFrame //
      actual = Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo})
    (targetFrame : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (targetRobust : {actual : ChamberFrame //
      actual = Frame.robustChamberFrame (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo})
    (sourceOwners : Data.Vector.DependentVector (fun index : sourceFrame.val.Index =>
      Owner.Local.Preparation.Prepared (sourceFrame.val.owner index)))
    (targetSources : Data.Vector.DependentVector (fun index : Fin degree.value =>
      Source.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo index)) :
    (prepareWithPhases sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust
      sourceOwners targetSources).1 =
      prepare sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust
        sourceOwners targetSources := (rfl)

namespace Prepared

variable {source target : Canonical} {sourceUnit : normSq source = 1} {targetUnit : normSq target = 1}
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo}
    {sourceFrame : {actual : ChamberFrame //
      actual = Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo}}
    {targetFrame : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo}
    {targetRobust : {actual : ChamberFrame //
      actual = Frame.robustChamberFrame (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo}}

/-- Read the same retained transported entry at its original source degree occurrence. -/
@[expose] def get
    (prepared : Prepared sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust)
    (index : Fin degree.value) := prepared.1.get index

/-- Read the same actual three-overlap edge path without invoking a path or isolation producer. -/
@[expose] def path
    (prepared : Prepared sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust) :
    ChamberPath sourceFrame.val targetRobust.val := prepared.2.val

/-- Read the move overlap retained in the original three-step path. -/
@[expose] def Phases.moveOverlap
    {prepared : Prepared sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust}
    (phases : Phases prepared) :
    ChamberOverlap sourceFrame.val (Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small) :=
  phases.1

/-- Read the transported-to-isolated overlap retained in the original path. -/
@[expose] def Phases.rebaseOverlap
    {prepared : Prepared sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust}
    (phases : Phases prepared) :
    ChamberOverlap (Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small) targetFrame.frame :=
  phases.2.1

/-- Read the isolated-to-robust overlap retained in the original path. -/
@[expose] def Phases.robustOverlap
    {prepared : Prepared sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust}
    (phases : Phases prepared) : ChamberOverlap targetFrame.frame targetRobust.val := phases.2.2.val

/-- The prepared path has these same three original overlap values in order. -/
theorem Phases.path_overlaps
    {prepared : Prepared sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust}
    (phases : Phases prepared) :
    prepared.path = .cons phases.moveOverlap
      (.cons phases.rebaseOverlap (.cons phases.robustOverlap (.nil targetRobust.val))) := phases.2.2.property

/-- The actual transported-frame index selected by the retained move overlap. -/
@[expose] def Phases.moveIndex
    {prepared : Prepared sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust}
    (phases : Phases prepared) (index : sourceFrame.val.Index) :
    (Frame.unitTransportedFrame sourceUnit targetUnit degree degreeTwo small).Index :=
  phases.moveOverlap.matching.forward index

/-- The actual isolated-frame index selected by the retained rebase overlap. -/
@[expose] def Phases.rebaseIndex
    {prepared : Prepared sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust}
    (phases : Phases prepared) (index : sourceFrame.val.Index) : targetFrame.frame.Index :=
  phases.rebaseOverlap.matching.forward (phases.moveIndex index)

/-- The actual target-frame index selected by the retained robust overlap. -/
@[expose] def Phases.targetIndex
    {prepared : Prepared sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust}
    (phases : Phases prepared) (index : sourceFrame.val.Index) : targetRobust.val.Index :=
  phases.robustOverlap.matching.forward (phases.rebaseIndex index)

/-- Read the actual move bridge at the original source-frame occurrence. -/
@[expose] def Phases.moveBridge
    {prepared : Prepared sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust}
    (phases : Phases prepared) (index : sourceFrame.val.Index) :=
  phases.moveOverlap.bridge index

/-- Read the actual rebase bridge at the selected transported-frame occurrence. -/
@[expose] def Phases.rebaseBridge
    {prepared : Prepared sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust}
    (phases : Phases prepared) (index : sourceFrame.val.Index) :=
  phases.rebaseOverlap.bridge (phases.moveIndex index)

/-- Read the actual robust bridge at the selected isolated-frame occurrence. -/
@[expose] def Phases.robustBridge
    {prepared : Prepared sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust}
    (phases : Phases prepared) (index : sourceFrame.val.Index) :=
  phases.robustOverlap.bridge (phases.rebaseIndex index)

/-- The selected three-phase target is the final index of the exact retained path. -/
theorem Phases.targetIndex_eq_finalIndex
    {prepared : Prepared sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust}
    (phases : Phases prepared) (index : sourceFrame.val.Index) :
    phases.targetIndex index = prepared.path.finalIndex index := by
  rewrite [phases.path_overlaps, ChamberPath.finalIndex_cons, ChamberPath.finalIndex_cons,
    ChamberPath.finalIndex_cons, ChamberPath.finalIndex_nil]
  rfl

section ProducerReadbacks

variable (sourceOwners : Data.Vector.DependentVector (fun index : sourceFrame.val.Index =>
    Owner.Local.Preparation.Prepared (sourceFrame.val.owner index)))
  (targetSources : Data.Vector.DependentVector (fun index : Fin degree.value =>
    Source.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo index))
  (retained : {value : (prepared : Prepared sourceUnit targetUnit degree degreeTwo small
      sourceFrame targetFrame targetRobust) × Phases prepared //
    value = prepareWithPhases sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust
      sourceOwners targetSources})

/-- The first actual bridge is the supplied entry's original stored move bridge. -/
theorem Phases.prepared_moveBridge (index : sourceFrame.val.Index) :
    retained.val.2.moveBridge index =
      ((retained.val.1.get (Fin.cast ((congrArg ChamberFrame.degree sourceFrame.property).trans
        (Frame.robustChamberFrame_degree (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo))
        index)).bridge.val).cast (congrArg ChamberFrame.polynomial sourceFrame.property).symm rfl := by
  rcases retained with ⟨actual, same⟩
  cases same
  dsimp only [prepareWithPhases, Phases.moveBridge, Phases.moveOverlap, get]
  rewrite [Overlap.Preparation.fromBridges_bridge, Data.Vector.Basic.vectorOfFn_apply]
  rfl

/-- The retained move index reads the original source occurrence in the entry bank. -/
theorem Phases.prepared_moveIndex (index : sourceFrame.val.Index) :
    Fin.cast (reference_degree target degree) (retained.val.2.moveIndex index) =
      Fin.cast ((congrArg ChamberFrame.degree sourceFrame.property).trans
        (Frame.robustChamberFrame_degree (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo)) index := by
  rcases retained with ⟨actual, same⟩
  cases same
  dsimp only [prepareWithPhases, Phases.moveIndex, Phases.moveOverlap]
  rewrite [Overlap.Preparation.fromBridges_matching, Data.Fin.Bijection.cast_forward]
  apply Fin.ext
  rfl

/-- The rebase bridge reads the same selection stored in the supplied entry. -/
theorem Phases.prepared_rebaseBridge (index : sourceFrame.val.Index) :
    HEq (retained.val.2.rebaseBridge index)
      (Overlap.Preparation.fromSelection
        ((retained.val.1.get (Fin.cast (reference_degree target degree)
          (retained.val.2.moveIndex index))).selection)).val := by
  rcases retained with ⟨actual, same⟩
  cases same
  have bridgeTransport {left actual original : ChamberFrame} (read : actual = original)
      (overlap : ChamberOverlap left original) (source : left.Index) :
      HEq ((Eq.mpr (congrArg (fun frame : ChamberFrame => ChamberOverlap left frame) read)
        overlap).bridge source) (overlap.bridge source) := by
    cases read
    rfl
  dsimp only [prepareWithPhases, Phases.rebaseBridge, Phases.rebaseOverlap, get]
  apply HEq.trans (bridgeTransport targetFrame.frame_eq _ _)
  refine HEq.trans (heq_of_eq (Overlap.Preparation.fromSelections_bridge
    (sourceUnit := sourceUnit) (targetUnit := targetUnit) (degree := degree) (degreeTwo := degreeTwo)
    (small := small) degree.value (reference_degree target degree).symm _ _)) ?_
  rewrite [Data.Vector.DependentVector.ofFn_get]
  exact HEq.rfl

/-- The selected isolated-frame index is the same retained entry selection. -/
theorem Phases.prepared_rebaseIndex (index : sourceFrame.val.Index) :
    Fin.cast (congrArg ChamberFrame.degree targetFrame.frame_eq) (retained.val.2.rebaseIndex index) =
      Matching.Preparation.selected
        ((retained.val.1.get (Fin.cast (reference_degree target degree)
          (retained.val.2.moveIndex index))).selection) := by
  rcases retained with ⟨actual, same⟩
  cases same
  have forwardTransport {left actual original : ChamberFrame} (read : actual = original)
      (overlap : ChamberOverlap left original) (source : left.Index) :
      Fin.cast (congrArg ChamberFrame.degree read)
        ((Eq.mpr (congrArg (fun frame : ChamberFrame => ChamberOverlap left frame) read)
          overlap).matching.forward source) = overlap.matching.forward source := by
    cases read
    rfl
  dsimp only [prepareWithPhases, Phases.rebaseIndex, Phases.rebaseOverlap, get]
  rewrite [forwardTransport targetFrame.frame_eq]
  refine (Overlap.Preparation.fromSelections_forward
    (sourceUnit := sourceUnit) (targetUnit := targetUnit) (degree := degree) (degreeTwo := degreeTwo)
    (small := small) degree.value (reference_degree target degree).symm _ _).trans ?_
  rewrite [Data.Vector.DependentVector.ofFn_get]
  rfl

/-- The third actual bridge reads the supplied source at the selected isolated-frame index. -/
theorem Phases.prepared_robustBridge (index : sourceFrame.val.Index) :
    retained.val.2.robustBridge index =
      ((Frame.Overlap.Preparation.fromSource
        (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo
        (Fin.cast (congrArg ChamberFrame.degree targetFrame.frame_eq) (retained.val.2.rebaseIndex index))
        (targetSources.get (Fin.cast ((congrArg ChamberFrame.degree targetFrame.frame_eq).trans
          (Frame.Basic.chamberFrame_degree (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo))
          (retained.val.2.rebaseIndex index)))).val).cast
        (congrArg ChamberFrame.polynomial targetFrame.frame_eq).symm
        (congrArg ChamberFrame.polynomial targetRobust.property).symm := by
  rcases retained with ⟨actual, same⟩
  cases same
  dsimp only [prepareWithPhases, Phases.robustBridge, Phases.robustOverlap]
  exact Overlap.Preparation.fromSources_bridge (nonzero_of_normSq_eq_one targetUnit) targetUnit
    degree degreeTwo targetFrame targetRobust targetSources _

end ProducerReadbacks

/-- Every retained path carries the original unit-move action at each source index.

The bounded indices pass through the two saved whole-frame identities.
No equality of paths, matching functions or independently prepared bridges
is used.
-/
theorem finalIndex
    (prepared : Prepared sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust)
    (index : sourceFrame.val.Index) :
    Fin.cast (congrArg ChamberFrame.degree targetRobust.property) (prepared.path.finalIndex index) =
      (unitSmallMovePath sourceUnit targetUnit degree degreeTwo small).finalIndex
        (Fin.cast (congrArg ChamberFrame.degree sourceFrame.property) index) := prepared.2.property index

end Prepared

/-- A retained edge always contains the original three ordered overlap occurrences. -/
theorem prepare_stepCount {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (sourceFrame : {actual : ChamberFrame //
      actual = Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo})
    (targetFrame : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (targetRobust : {actual : ChamberFrame //
      actual = Frame.robustChamberFrame (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo})
    (sourceOwners : Data.Vector.DependentVector (fun index : sourceFrame.val.Index =>
      Owner.Local.Preparation.Prepared (sourceFrame.val.owner index)))
    (targetSources : Data.Vector.DependentVector (fun index : Fin degree.value =>
      Source.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo index)) :
    (prepare sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust sourceOwners
      targetSources).path.stepCount = 3 := by rfl

/-- Saved endpoint frames and selections preserve the original edge's selected owner at every source index.

The conclusion compares actual bounded indices through only the two retained
whole-frame identities. It does not identify bridge functions or chamber
paths by extensionality and applies unchanged to stationary unit joins.
-/
theorem prepare_finalIndex {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeTwo)
    (sourceFrame : {actual : ChamberFrame //
      actual = Frame.robustChamberFrame (nonzero_of_normSq_eq_one sourceUnit) sourceUnit degree degreeTwo})
    (targetFrame : Frame.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) degree degreeTwo)
    (targetRobust : {actual : ChamberFrame //
      actual = Frame.robustChamberFrame (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo})
    (sourceOwners : Data.Vector.DependentVector (fun index : sourceFrame.val.Index =>
      Owner.Local.Preparation.Prepared (sourceFrame.val.owner index)))
    (targetSources : Data.Vector.DependentVector (fun index : Fin degree.value =>
      Source.Preparation.Prepared (nonzero_of_normSq_eq_one targetUnit) targetUnit degree degreeTwo index))
    (index : sourceFrame.val.Index) :
    Fin.cast (congrArg ChamberFrame.degree targetRobust.property)
      ((prepare sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust sourceOwners
        targetSources).path.finalIndex index) =
      (unitSmallMovePath sourceUnit targetUnit degree degreeTwo small).finalIndex
        (Fin.cast (congrArg ChamberFrame.degree sourceFrame.property) index) :=
  (prepare sourceUnit targetUnit degree degreeTwo small sourceFrame targetFrame targetRobust sourceOwners
    targetSources).finalIndex index

end Purelib.RootIsolation.Progressive.Power.Unit.Move.Path.Preparation

end
