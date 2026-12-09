module

public import Purelib.Integration.Cell.Numerical.Common.Operational
public import Purelib.Computation.Query.Boundary
public import Purelib.Data.List.GetD
public import Purelib.Computation.Query.CertifiedBatch
public import Purelib.Data.List.Map
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Observing independent numerical common-point readings

Each common child retains both original frontier owners. Its two point
observations use those owners' actual saved states and rational tags; a
separate joint comparison can then consume the returned observations.
-/

public section

namespace Purelib.Integration.NumericalFrontier.Common.Observation.Independent

open Purelib.Approximation
open Purelib.Computation.Query
open Purelib.Data.Rat
open Purelib.Integration.Partition

universe u v w x

/-- One retained occurrence in the original common partition. -/
abbrev Occurrence {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) :=
  {entry // entry ∈ (Unit.Common.commonRefinement left.partition right.partition).entries}

/-- The exact ordered occurrences in the original common partition. -/
@[expose] def occurrences {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) : List (Occurrence left right) :=
  (Unit.Common.commonRefinement left.partition right.partition).entries.attach

/-- An index preserves the original occurrence even when child intervals coincide. -/
abbrev Index {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) :=
  Fin (occurrences left right).length

/-- The original indexed common child and its membership certificate. -/
@[expose] def entry {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (index : Index left right) :=
  (occurrences left right).get index

/-- Every original common occurrence is a valid positive-length unit interval. -/
theorem occurrenceValid {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (occurrence : Occurrence left right) :
    occurrence.val.child.Valid := by
  let refinement := Unit.Common.commonRefinement left.partition right.partition
  have member : occurrence.val.child ∈ refinement.partition.intervals := by
    rw [← refinement.children_eq]
    exact (Purelib.Data.List.Map.mem_map).mpr ⟨occurrence.val, occurrence.property, rfl⟩
  exact refinement.partition.valid _ member

/-- Every indexed original common child is a valid positive-length unit interval. -/
theorem entryValid {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (index : Index left right) :
    (entry left right index).val.child.Valid := occurrenceValid left right (entry left right index)

/-- The original left parent point for one indexed common child. -/
@[expose] def leftParent {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (index : Index left right) :
    NumericalPoint leftSource :=
  (left.partitioned.cellAtOwner (entry left right index).val.leftOwner).val.item

/-- The original right parent point for one indexed common child. -/
@[expose] def rightParent {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (index : Index left right) :
    NumericalPoint rightSource :=
  (right.partitioned.cellAtOwner (entry left right index).val.rightOwner).val.item

/-- The exact left observation selected at the common child's original starting tag. -/
@[expose] def leftPoint {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    (index : Index left right) : NumericalPoint leftSource :=
  (leftParent left right index).retag (entry left right index).val.child (entry left right index).val.child.start
    le_rfl (entryValid left right index).2.1.le request

/-- The exact right observation selected at the common child's original starting tag. -/
@[expose] def rightPoint {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    (index : Index left right) : NumericalPoint rightSource :=
  (rightParent left right index).retag (entry left right index).val.child (entry left right index).val.child.start
    le_rfl (entryValid left right index).2.1.le request

/-- A returned left point is certified against its original owner and indexed child. -/
abbrev LeftSelected {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    (index : Index left right) := {point : NumericalPoint leftSource // point = leftPoint left right request index}

/-- A returned right point is certified against its original owner and indexed child. -/
abbrev RightSelected {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    (index : Index left right) := {point : NumericalPoint rightSource // point = rightPoint left right request index}

/-- A displayed request identifies one original owner and occurrence. -/
abbrev Query {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) :=
  Sum (Index left right) (Index left right)

set_option genInjectivity false in
/-- A left point reply carries the original common-occurrence index. -/
structure LeftReply {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest) where
  /-- The actual original common occurrence. -/ index : Index left right
  /-- The point returned for that occurrence. -/ point : LeftSelected left right request index

constructive_injectivity LeftReply

set_option genInjectivity false in
/-- A right point reply carries the original common-occurrence index. -/
structure RightReply {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest) where
  /-- The actual original common occurrence. -/ index : Index left right
  /-- The point returned for that occurrence. -/ point : RightSelected left right request index

constructive_injectivity RightReply

/-- Replies retain which original source owner produced the point. -/
abbrev Reply {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest) :=
  Sum (LeftReply left right request) (RightReply left right request)

set_option genInjectivity false in
/-- A returned point identifies the wrong source owner or common occurrence. -/
inductive Failure {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) where
  /-- The reply belongs to the other original source. -/ | owner (requested : Query left right)
  /-- The returned original occurrence differs from the requested occurrence. -/ | index
      (requested reported : Index left right) (different : reported ≠ requested)

constructive_injectivity Failure

/-- The two original sources answer their own indexed point requests. -/
@[expose] def originalReply {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest) :
    Query left right → Reply left right request
  | .inl index => .inl ⟨index, ⟨leftPoint left right request index, rfl⟩⟩
  | .inr index => .inr ⟨index, ⟨rightPoint left right request index, rfl⟩⟩

/-- The original common occurrence makes both parent-point observations at its starting tag. -/
@[expose] def occurrenceChild {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    (occurrence : Occurrence left right) : CommonReading left right request :=
  readCommon left right request occurrence.val (occurrenceValid left right occurrence)
    occurrence.val.child.start ⟨le_rfl, (occurrenceValid left right occurrence).2.1.le⟩

/-- The indexed original common child retains both original parent observations. -/
@[expose] def originalChild {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    (index : Index left right) : CommonReading left right request :=
  occurrenceChild left right request (entry left right index)

/-- Assemble one original common child from its two returned original-owner points. -/
@[expose] def returnedChild {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    (index : Index left right) (first : LeftSelected left right request index)
    (second : RightSelected left right request index) : CommonReading left right request :=
  readCommonFromPair left right request (entry left right index).val (entryValid left right index)
    (entry left right index).val.child.start ⟨le_rfl, (entryValid left right index).2.1.le⟩
    ⟨⟨leftParent left right index, first.val, first.property⟩,
      ⟨rightParent left right index, second.val, second.property⟩⟩

/-- The returned points build the same original common child and retain both parent occurrences. -/
theorem returnedChild_eq {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    (index : Index left right) (first : LeftSelected left right request index)
    (second : RightSelected left right request index) :
    returnedChild left right request index first second = originalChild left right request index := by
  cases first with
  | mk first first_eq =>
    cases second with
    | mk second second_eq =>
      cases first_eq
      cases second_eq
      rfl

/-- Ordered common children certified against their actual original occurrence indices. -/
abbrev Batch {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    (indices : List (Index left right)) :=
  {readings : List (CommonReading left right request) // readings = indices.map (originalChild left right request)}

/-- Prepend the returned observations to the already returned common children. -/
@[expose] def prepend {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    (index : Index left right) (remaining : List (Index left right))
    (first : LeftSelected left right request index) (second : RightSelected left right request index)
    (tail : Batch left right request remaining) : Batch left right request (index :: remaining) :=
  ⟨returnedChild left right request index first second :: tail.val,
    congrArg₂ List.cons (returnedChild_eq left right request index first second) tail.property⟩

/-- Every ordered indexed occurrence rebuilds exactly the original common refinement's readings. -/
theorem originalChildren {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest) :
    (Purelib.Data.List.indices (occurrences left right)).map (originalChild left right request) =
      (commonReadings left right request).readings := by
  change (Purelib.Data.List.indices (occurrences left right)).map
    ((occurrenceChild left right request) ∘ (occurrences left right).get) = _
  rw [← Purelib.Data.List.Map.map_map, Purelib.Data.List.indices_get]
  rfl

/-- Execute a retained selection through a supplied point action only when that selection requests it. -/
@[expose] def decisionWithAction {M : Type → Type u} [Monad M] {Error : Type}
    {source : Fraction.Rational → BoundProcess}
    (interval : Partition.Interval) (tag : Fraction.Rational)
    (start_le : interval.start ≤ tag) (point_le_finish : tag ≤ interval.finish) (request : AccuracyRequest)
    (decision : NumericalPoint.Selection source tag request) (target : NumericalPoint source)
    (targetEq : (decision.resolve interval start_le point_le_finish).val = target)
    (observe : Unit → M (Except Error {point : NumericalPoint source // point = target})) :
    M (Except Error {point : NumericalPoint source // point = target}) := by
  cases decision with
  | reuse retained same accurate =>
      let selected := retained.move interval tag start_le point_le_finish same
      have selectedEq : selected = target := targetEq
      exact pure (.ok ⟨selected, selectedEq⟩)
  | request _ => exact observe ()

/-- Matching requested point actions preserve the whole selected-point execution and its trace. -/
theorem decisionWithAction_run {OuterQuestion : Type u} {OuterReply : Type v}
    {InnerQuestion : Type w} {InnerReply : Type x} {Transport : Type*} {Error : Type}
    {source : Fraction.Rational → BoundProcess}
    (interval : Partition.Interval) (tag : Fraction.Rational)
    (start_le : interval.start ≤ tag) (point_le_finish : tag ≤ interval.finish) (request : AccuracyRequest)
    (decision : NumericalPoint.Selection source tag request) (target : NumericalPoint source)
    (targetEq : (decision.resolve interval start_le point_le_finish).val = target)
    (recorded : Unit → CheckedRecording OuterQuestion OuterReply InnerQuestion InnerReply Transport
      (Except Error {point : NumericalPoint source // point = target}))
    (direct : Unit → Protocol InnerQuestion InnerReply (Except Error {point : NumericalPoint source // point = target}))
    (outer : OuterQuestion → OuterReply) (inner : InnerQuestion → InnerReply)
    (same : ((recorded ()).run outer).value = .ok ((direct ()).run inner)) :
    ((decisionWithAction interval tag start_le point_le_finish request decision target targetEq recorded).run
      outer).value = .ok ((decisionWithAction interval tag start_le point_le_finish request decision target targetEq
        direct).run inner) := by
  cases decision with
  | reuse retained same accurate => rfl
  | request previous => exact same

/-- Execute the original retag selection through its actual requested point action. -/
@[expose] def pointWithAction {M : Type → Type u} [Monad M] {Error : Type}
    {source : Fraction.Rational → BoundProcess}
    (retained : NumericalPoint source) (interval : Partition.Interval) (tag : Fraction.Rational)
    (start_le : interval.start ≤ tag) (point_le_finish : tag ≤ interval.finish) (request : AccuracyRequest)
    (observe : Unit → M (Except Error
      {point : NumericalPoint source // point = retained.retag interval tag start_le point_le_finish request})) :
    M (Except Error {point : NumericalPoint source //
      point = retained.retag interval tag start_le point_le_finish request}) :=
  decisionWithAction interval tag start_le point_le_finish request (retained.selectSaved tag request)
    (retained.retag interval tag start_le point_le_finish request)
    (NumericalPoint.selectSaved_resolve_eq_retag retained interval tag start_le point_le_finish request) observe

/-- Matching requested retag actions preserve the complete selected-point execution. -/
theorem pointWithAction_run {OuterQuestion : Type u} {OuterReply : Type v}
    {InnerQuestion : Type w} {InnerReply : Type x} {Transport : Type*} {Error : Type}
    {source : Fraction.Rational → BoundProcess}
    (retained : NumericalPoint source) (interval : Partition.Interval) (tag : Fraction.Rational)
    (start_le : interval.start ≤ tag) (point_le_finish : tag ≤ interval.finish) (request : AccuracyRequest)
    (recorded : Unit → CheckedRecording OuterQuestion OuterReply InnerQuestion InnerReply Transport
      (Except Error {point : NumericalPoint source //
        point = retained.retag interval tag start_le point_le_finish request}))
    (direct : Unit → Protocol InnerQuestion InnerReply (Except Error {point : NumericalPoint source //
      point = retained.retag interval tag start_le point_le_finish request}))
    (outer : OuterQuestion → OuterReply) (inner : InnerQuestion → InnerReply)
    (same : ((recorded ()).run outer).value = .ok ((direct ()).run inner)) :
    ((pointWithAction retained interval tag start_le point_le_finish request recorded).run outer).value =
      .ok ((pointWithAction retained interval tag start_le point_le_finish request direct).run inner) := by
  unfold pointWithAction
  exact decisionWithAction_run interval tag start_le point_le_finish request _ _ _ recorded direct outer inner same

/-- Execute a retained point decision, consuming a returned point only for a requested branch. -/
@[expose] def pointWithDecision {source : Fraction.Rational → BoundProcess}
    {Question : Type u} {Reply : Type v} {Error : Type} [DecidableEq Question]
    (interval : Partition.Interval) (tag : Fraction.Rational)
    (start_le : interval.start ≤ tag) (point_le_finish : tag ≤ interval.finish) (request : AccuracyRequest)
    (decision : NumericalPoint.Selection source tag request) (target : NumericalPoint source)
    (targetEq : (decision.resolve interval start_le point_le_finish).val = target) (question : Question)
    (decode : Reply → Except Error {point : NumericalPoint source // point = target}) :
    Protocol Question Reply (Except Error {point : NumericalPoint source // point = target}) :=
  decisionWithAction interval tag start_le point_le_finish request decision target targetEq
    (fun _ => (Protocol.query question).map decode)

/-- Original replies give the exact target of a retained point decision. -/
theorem pointWithDecision_original {source : Fraction.Rational → BoundProcess}
    {Question : Type u} {Reply : Type v} {Error : Type}
    [DecidableEq Question] (interval : Partition.Interval) (tag : Fraction.Rational)
    (start_le : interval.start ≤ tag) (point_le_finish : tag ≤ interval.finish) (request : AccuracyRequest)
    (decision : NumericalPoint.Selection source tag request) (target : NumericalPoint source)
    (targetEq : (decision.resolve interval start_le point_le_finish).val = target) (question : Question)
    (decode : Reply → Except Error {point : NumericalPoint source // point = target}) (oracle : Question → Reply)
    (response : decode (oracle question) = .ok ⟨target, rfl⟩) :
    let program := pointWithDecision interval tag start_le point_le_finish request decision target targetEq
      question decode
    (program.run oracle).value = .ok ⟨target, rfl⟩ := by
  cases decision with
  | reuse retained same accurate =>
      apply congrArg Except.ok
      apply Subtype.ext
      exact targetEq
  | request previous => exact response

/-- Reuse a sufficient parent point or consume a returned observation of its actual retag request.

The original retag's selection determines whether a source request is needed.
The saved branch consumes its retained point; the requested branch consumes the
returned reply without repeating the point request. -/
@[expose] def point {source : Fraction.Rational → BoundProcess}
    {Question : Type u} {Reply : Type v} {Error : Type} [DecidableEq Question]
    (retained : NumericalPoint source) (interval : Partition.Interval) (tag : Fraction.Rational)
    (start_le : interval.start ≤ tag) (point_le_finish : tag ≤ interval.finish) (request : AccuracyRequest)
    (question : Question)
    (decode : Reply → Except Error
      {point : NumericalPoint source // point = retained.retag interval tag start_le point_le_finish request}) :
    Protocol Question Reply (Except Error
      {point : NumericalPoint source // point = retained.retag interval tag start_le point_le_finish request}) :=
  pointWithDecision interval tag start_le point_le_finish request (retained.selectSaved tag request)
    (retained.retag interval tag start_le point_le_finish request)
    (NumericalPoint.selectSaved_resolve_eq_retag retained interval tag start_le point_le_finish request) question decode

/-- An original point reply returns the exact original retag, including its selected predecessor and readback. -/
theorem point_original {source : Fraction.Rational → BoundProcess}
    {Question : Type u} {Reply : Type v} {Error : Type}
    [DecidableEq Question] (retained : NumericalPoint source) (interval : Partition.Interval)
    (tag : Fraction.Rational) (start_le : interval.start ≤ tag) (point_le_finish : tag ≤ interval.finish)
    (request : AccuracyRequest) (question : Question)
    (decode : Reply → Except Error
      {point : NumericalPoint source // point = retained.retag interval tag start_le point_le_finish request})
    (oracle : Question → Reply)
    (response : decode (oracle question) =
      .ok ⟨retained.retag interval tag start_le point_le_finish request, rfl⟩) :
    ((point retained interval tag start_le point_le_finish request question decode).run oracle).value =
      .ok ⟨retained.retag interval tag start_le point_le_finish request, rfl⟩ := by
  exact pointWithDecision_original interval tag start_le point_le_finish request
    (retained.selectSaved tag request) (retained.retag interval tag start_le point_le_finish request)
    (NumericalPoint.selectSaved_resolve_eq_retag retained interval tag start_le point_le_finish request)
    question decode oracle response

/-- Decode a left reply only for the original requested owner and occurrence. -/
@[expose] def decodeLeft {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    (index : Index left right) (reply : Reply left right request) :
    Except (Failure left right) (LeftSelected left right request index) :=
  match reply with
  | .inr _ => .error (.owner (.inl index))
  | .inl returned =>
      if same : returned.index = index then .ok (same ▸ returned.point)
      else .error (.index index returned.index same)

/-- Decode a right reply only for the original requested owner and occurrence. -/
@[expose] def decodeRight {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    (index : Index left right) (reply : Reply left right request) :
    Except (Failure left right) (RightSelected left right request index) :=
  match reply with
  | .inl _ => .error (.owner (.inr index))
  | .inr returned =>
      if same : returned.index = index then .ok (same ▸ returned.point)
      else .error (.index index returned.index same)

/-- Observe the original left parent point at its retained common occurrence. -/
@[expose] def leftRequest {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    (index : Index left right) : Protocol (Query left right) (Reply left right request)
      (Except (Failure left right) (LeftSelected left right request index)) :=
  point (leftParent left right index) (entry left right index).val.child
    (entry left right index).val.child.start le_rfl (entryValid left right index).2.1.le request
    (.inl index) (decodeLeft left right request index)

/-- Observe the original right parent point at its retained common occurrence. -/
@[expose] def rightRequest {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    (index : Index left right) : Protocol (Query left right) (Reply left right request)
      (Except (Failure left right) (RightSelected left right request index)) :=
  point (rightParent left right index) (entry left right index).val.child
    (entry left right index).val.child.start le_rfl (entryValid left right index).2.1.le request
    (.inr index) (decodeRight left right request index)

/-- Original execution returns the exact left parent-point observation. -/
theorem leftRequest_original {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    (index : Index left right) :
    ((leftRequest left right request index).run (originalReply left right request)).value =
      .ok ⟨leftPoint left right request index, rfl⟩ := by
  apply point_original
  change decodeLeft left right request index
    (.inl ⟨index, ⟨leftPoint left right request index, rfl⟩⟩) =
      .ok ⟨leftPoint left right request index, rfl⟩
  unfold decodeLeft
  dsimp only
  rw [dite_eq_left rfl]

/-- Original execution returns the exact right parent-point observation. -/
theorem rightRequest_original {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    (index : Index left right) :
    ((rightRequest left right request index).run (originalReply left right request)).value =
      .ok ⟨rightPoint left right request index, rfl⟩ := by
  apply point_original
  change decodeRight left right request index
    (.inr ⟨index, ⟨rightPoint left right request index, rfl⟩⟩) =
      .ok ⟨rightPoint left right request index, rfl⟩
  unfold decodeRight
  dsimp only
  rw [dite_eq_left rfl]

/-- A pair of returned points retains the two original owners at one common occurrence. -/
abbrev SelectedPair {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    (index : Index left right) := LeftSelected left right request index × RightSelected left right request index

/-- Sequence two supplied original-owner point actions, stopping at the first domain failure. -/
@[expose] def pairWithRequests {M : Type → Type u} [Monad M] {Error : Type}
    {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    (readLeft : (index : Index left right) → M (Except Error (LeftSelected left right request index)))
    (readRight : (index : Index left right) → M (Except Error (RightSelected left right request index)))
    (index : Index left right) : M (Except Error (SelectedPair left right request index)) := do
  let first ← readLeft index
  match first with
  | .error invalid => pure (.error invalid)
  | .ok first => (fun second => second.map fun second => (first, second)) <$> readRight index

/-- Matching owner-specific point executions preserve a pair's complete execution and failure trace. -/
theorem pairWithRequests_run {OuterQuestion : Type u} {OuterReply : Type v}
    {InnerQuestion : Type w} {InnerReply : Type x} {Transport : Type*} {Error : Type}
    {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    (recordedLeft : (index : Index left right) → CheckedRecording OuterQuestion OuterReply InnerQuestion InnerReply
      Transport (Except Error (LeftSelected left right request index)))
    (recordedRight : (index : Index left right) → CheckedRecording OuterQuestion OuterReply InnerQuestion InnerReply
      Transport (Except Error (RightSelected left right request index)))
    (directLeft : (index : Index left right) → Protocol InnerQuestion InnerReply
      (Except Error (LeftSelected left right request index)))
    (directRight : (index : Index left right) → Protocol InnerQuestion InnerReply
      (Except Error (RightSelected left right request index)))
    (outer : OuterQuestion → OuterReply) (inner : InnerQuestion → InnerReply)
    (sameLeft : ∀ index, ((recordedLeft index).run outer).value = .ok ((directLeft index).run inner))
    (sameRight : ∀ index, ((recordedRight index).run outer).value = .ok ((directRight index).run inner))
    (index : Index left right) :
    ((pairWithRequests left right request recordedLeft recordedRight index).run outer).value =
      .ok ((pairWithRequests left right request directLeft directRight index).run inner) := by
  unfold pairWithRequests
  apply CheckedRecording.bind_run_agreement
  · exact sameLeft index
  · cases ((directLeft index).run inner).value with
    | error invalid => rfl
    | ok first => exact CheckedRecording.map_run_agreement _ _ _ outer inner (sameRight index)

/-- Observe the left and right original parent points in their actual construction order. -/
@[expose] def pair {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    (index : Index left right) : Protocol (Query left right) (Reply left right request)
      (Except (Failure left right) (SelectedPair left right request index)) :=
  pairWithRequests left right request (leftRequest left right request) (rightRequest left right request) index

/-- Original execution returns the two original parent-point observations in order. -/
theorem pair_original {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    (index : Index left right) :
    ((pair left right request index).run (originalReply left right request)).value =
      .ok (⟨leftPoint left right request index, rfl⟩, ⟨rightPoint left right request index, rfl⟩) := by
  unfold pair pairWithRequests
  change ((Protocol.bind (leftRequest left right request index) _).run _).value = _
  rw [Protocol.bind_run_value, leftRequest_original]
  change ((Protocol.map _ (rightRequest left right request index)).run _).value = _
  rw [Protocol.map_run_value, rightRequest_original]
  rfl

/-- Observe common occurrences in order, stopping at the first invalid point reply. -/
@[expose] def batch {leftSource rightSource : Fraction.Rational → BoundProcess}
    {Question : Type u} {Response : Type v} {Error : Type}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    (pair : (index : Index left right) → Protocol Question Response
      (Except Error (SelectedPair left right request index)))
    (indices : List (Index left right)) : Protocol Question Response
      (Except Error (Batch left right request indices)) :=
  Protocol.certifiedBatch (originalChild left right request) (SelectedPair left right request)
    (fun index points => returnedChild left right request index points.1 points.2)
    (fun index points => returnedChild_eq left right request index points.1 points.2) (fun _ _ failure => failure)
    pair indices

/-- Original point replies build every requested common child in its original order. -/
theorem batch_original {leftSource rightSource : Fraction.Rational → BoundProcess}
    {Question : Type u} {Response : Type v} {Error : Type}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    (pair : (index : Index left right) → Protocol Question Response
      (Except Error (SelectedPair left right request index)))
    (oracle : Question → Response)
    (correct : ∀ index, ((pair index).run oracle).value =
      .ok (⟨leftPoint left right request index, rfl⟩, ⟨rightPoint left right request index, rfl⟩))
    (indices : List (Index left right)) :
    ((batch left right request pair indices).run oracle).value =
      .ok ⟨indices.map (originalChild left right request), rfl⟩ :=
  Protocol.certifiedBatch_original (originalChild left right request) (SelectedPair left right request)
    (fun index points => returnedChild left right request index points.1 points.2)
    (fun index points => returnedChild_eq left right request index points.1 points.2) (fun _ _ failure => failure)
    pair oracle
    (fun index => (⟨leftPoint left right request index, rfl⟩, ⟨rightPoint left right request index, rfl⟩))
    correct indices

/-- Acquire a certified independent batch while retaining the enclosing and inner query traces. -/
@[expose] def batchWith {OuterQuestion : Type u} {OuterReply : Type v}
    {InnerQuestion : Type w} {InnerReply : Type x} {Transport : Type*} {Error : Type}
    {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    (readPair : (index : Index left right) → CheckedRecording OuterQuestion OuterReply InnerQuestion InnerReply
      Transport (Except Error (SelectedPair left right request index))) (indices : List (Index left right)) :
    CheckedRecording OuterQuestion OuterReply InnerQuestion InnerReply Transport
      (Except Error (Batch left right request indices)) :=
  CheckedRecording.certifiedBatch (originalChild left right request) (SelectedPair left right request)
    (fun index points => returnedChild left right request index points.1 points.2)
    (fun index points => returnedChild_eq left right request index points.1 points.2) (fun _ _ invalid => invalid)
    readPair indices

/-- Matching pair executions preserve a complete independent batch and its inner failure prefix. -/
theorem batchWith_run {OuterQuestion : Type u} {OuterReply : Type v}
    {InnerQuestion : Type w} {InnerReply : Type x} {Transport : Type*} {Error : Type}
    {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    (recorded : (index : Index left right) → CheckedRecording OuterQuestion OuterReply InnerQuestion InnerReply
      Transport (Except Error (SelectedPair left right request index)))
    (direct : (index : Index left right) → Protocol InnerQuestion InnerReply
      (Except Error (SelectedPair left right request index)))
    (outer : OuterQuestion → OuterReply) (inner : InnerQuestion → InnerReply)
    (same : ∀ index, ((recorded index).run outer).value = .ok ((direct index).run inner))
    (indices : List (Index left right)) :
    ((batchWith left right request recorded indices).run outer).value =
      .ok ((batch left right request direct indices).run inner) := by
  unfold batchWith batch
  exact CheckedRecording.certifiedBatch_run _ _ _ _ _ recorded direct outer inner same indices

/-- Construct the original common refinement from its returned point observations. -/
@[expose] def assemble {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    (returned : Batch left right request (Purelib.Data.List.indices (occurrences left right))) :
    CommonReadings left right request := by
  have entries_eq : returned.val.map CommonReading.entry =
      (Unit.Common.commonRefinement left.partition right.partition).entries := by
    rw [returned.property, originalChildren]
    exact (commonReadings left right request).entries_eq
  exact ⟨Unit.Common.commonRefinement left.partition right.partition, returned.val, entries_eq⟩

/-- Returned observations assemble to the complete original independently read common refinement. -/
theorem assemble_eq {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    (returned : Batch left right request (Purelib.Data.List.indices (occurrences left right))) :
    assemble left right request returned = commonReadings left right request := by
  refine CommonReadings.ext _ _ rfl ?_
  exact returned.property.trans (originalChildren left right request)

/-- Observe the original independent common readings in their actual occurrence order. -/
@[expose] def computation {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest) :
    Protocol (Query left right) (Reply left right request)
      (Except (Failure left right) (CommonReadings left right request)) :=
  (batch left right request (pair left right request) (Purelib.Data.List.indices (occurrences left right))).map
    fun result => result.map (assemble left right request)

/-- Original owner replies construct the complete original independently read common refinement. -/
theorem computation_original {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest) :
    ((computation left right request).run (originalReply left right request)).value =
      .ok (commonReadings left right request) := by
  unfold computation
  rw [Protocol.map_run_value,
    batch_original left right request (pair left right request) (originalReply left right request)
      (pair_original left right request)]
  apply congrArg Except.ok
  exact assemble_eq left right request _

/-- Exact replay returns the complete common refinement without repeating either point source. -/
theorem computation_replay {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest) :
    (computation left right request).replayExact
      ((computation left right request).run (originalReply left right request)).trace =
        .ok (.ok (commonReadings left right request)) := by
  rw [(computation left right request).replayExact_run, computation_original]

/-- Replies outside the actual owner-specific request trace preserve its complete returned refinement and trace. -/
theorem payload_erasure {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest)
    {Payload : Type} (payload : Payload) (outside : Payload → Query left right → Reply left right request) :
    (computation left right request).run (Boundary.Trace.overlay
      ((computation left right request).run (originalReply left right request)).trace (outside payload)) =
      (computation left right request).run (originalReply left right request) :=
  (computation left right request).annotation_erasure (originalReply left right request) payload outside

/-- An original occurrence paired with the actual returned common reading for that occurrence. -/
abbrev Tagged {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest) :=
  Σ index : Index left right, {reading : CommonReading left right request //
    reading = originalChild left right request index}

/-- Original occurrence indices decide equality of their certified common readings. -/
instance {leftSource rightSource : Fraction.Rational → BoundProcess}
    {left : NumericalFrontier leftSource} {right : NumericalFrontier rightSource} {request : AccuracyRequest} :
    DecidableEq (Tagged left right request) := by
  intro first second
  cases first with
  | mk firstIndex firstReading =>
    cases second with
    | mk secondIndex secondReading =>
      by_cases sameIndex : firstIndex = secondIndex
      · cases sameIndex
        have sameReading : firstReading = secondReading :=
          Subtype.ext (firstReading.property.trans secondReading.property.symm)
        cases sameReading
        exact isTrue rfl
      · exact isFalse (fun equal => sameIndex (congrArg Sigma.fst equal))

/-- Attach each retained common reading to its own original occurrence index. -/
@[expose] def tag {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest) :
    (indices : List (Index left right)) → Batch left right request indices → List (Tagged left right request) := by
  intro indices
  induction indices with
  | nil =>
      intro _
      exact []
  | cons index remaining induction =>
      intro returned
      cases returned with
      | mk readings same =>
        cases readings with
        | nil => cases same
        | cons reading tail =>
            have headEq : reading = originalChild left right request index := (List.cons.inj same).1
            have tailEq : tail = remaining.map (originalChild left right request) := (List.cons.inj same).2
            exact ⟨index, ⟨reading, headEq⟩⟩ :: induction ⟨tail, tailEq⟩

/-- Tagging preserves the exact returned common readings and their original order. -/
theorem tag_readings {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest) :
    ∀ (indices : List (Index left right)) (returned : Batch left right request indices),
      (tag left right request indices returned).map (fun entry => entry.2.val) = returned.val := by
  intro indices
  induction indices with
  | nil =>
      intro returned
      cases returned with
      | mk readings same =>
        cases readings with
        | nil => rfl
        | cons _ _ => cases same
  | cons index remaining induction =>
      intro returned
      cases returned with
      | mk readings same =>
        cases readings with
        | nil => cases same
        | cons reading tail =>
            change reading :: (tag left right request remaining ⟨tail, (List.cons.inj same).2⟩).map
              (fun entry => entry.2.val) = reading :: tail
            exact congrArg (List.cons reading) (induction ⟨tail, (List.cons.inj same).2⟩)

namespace Joint

/-- An original point request or a joint request carrying its actual returned common reading. -/
abbrev Query {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest) :=
  Sum (Independent.Query left right) (Tagged left right request)

/-- A joint scheduler result certified for the same returned common reading. -/
abbrev Selected {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request budget : AccuracyRequest)
    (equivalent : ∀ point, 0 ≤ point → point ≤ 1 → OperationalEquivalence (leftSource point) (rightSource point))
    (leftCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (leftSource point).Coherent)
    (rightCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (rightSource point).Coherent)
    (child : Tagged left right request) :=
  {result : JointReading left right request budget //
    result = jointForReading budget equivalent leftCoherent rightCoherent child.2.val}

set_option genInjectivity false in
/-- A returned joint scheduler state and the actual common reading it consumes. -/
structure JointReply {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request budget : AccuracyRequest)
    (equivalent : ∀ point, 0 ≤ point → point ≤ 1 → OperationalEquivalence (leftSource point) (rightSource point))
    (leftCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (leftSource point).Coherent)
    (rightCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (rightSource point).Coherent) where
  /-- The actual original common occurrence and returned reading. -/ child : Tagged left right request
  /-- The joint scheduler result for that same reading. -/ result :
    Selected left right request budget equivalent leftCoherent rightCoherent child

constructive_injectivity JointReply

/-- A reply belongs to an original point request or to a joint scheduler request. -/
abbrev Reply {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request budget : AccuracyRequest)
    (equivalent : ∀ point, 0 ≤ point → point ≤ 1 → OperationalEquivalence (leftSource point) (rightSource point))
    (leftCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (leftSource point).Coherent)
    (rightCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (rightSource point).Coherent) :=
  Sum (Independent.Reply left right request)
    (JointReply left right request budget equivalent leftCoherent rightCoherent)

set_option genInjectivity false in
/-- A point or joint reply is invalid at its original operation or occurrence. -/
inductive Failure {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request : AccuracyRequest) where
  /-- The reply belongs to the other displayed operation. -/ | operation (requested : Query left right request)
  /-- A point reply has the wrong original owner or occurrence. -/ | point (invalid : Independent.Failure left right)
  /-- A joint reply names a different original common occurrence. -/ | joint
      (requested reported : Tagged left right request) (different : reported ≠ requested)

constructive_injectivity Failure

section

variable {leftSource rightSource : Fraction.Rational → BoundProcess}
  (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request budget : AccuracyRequest)
  (equivalent : ∀ point, 0 ≤ point → point ≤ 1 → OperationalEquivalence (leftSource point) (rightSource point))
  (leftCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (leftSource point).Coherent)
  (rightCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (rightSource point).Coherent)

/-- Execute each original point or joint request at its retained input. -/
@[expose] def originalReply {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request budget : AccuracyRequest)
    (equivalent : ∀ point, 0 ≤ point → point ≤ 1 → OperationalEquivalence (leftSource point) (rightSource point))
    (leftCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (leftSource point).Coherent)
    (rightCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (rightSource point).Coherent) :
    Query left right request → Reply left right request budget equivalent leftCoherent rightCoherent
  | .inl question => .inl (Independent.originalReply left right request question)
  | .inr child => .inr ⟨child, ⟨jointForReading budget equivalent leftCoherent rightCoherent child.2.val, rfl⟩⟩

/-- Validate a raw left-point reply after the original combined exchange has been recorded. -/
@[expose] def checkLeft (index : Index left right)
    (response : Reply left right request budget equivalent leftCoherent rightCoherent) :
    Except (Failure left right request) (LeftSelected left right request index) :=
  match response with
  | .inr _ => .error (.operation (.inl (.inl index)))
  | .inl point => (Independent.decodeLeft left right request index point).mapError Failure.point

/-- Observe the original left point through the combined finite query boundary. -/
@[expose] def leftRequest (index : Index left right) :
    Protocol (Query left right request) (Reply left right request budget equivalent leftCoherent rightCoherent)
      (Except (Failure left right request) (LeftSelected left right request index)) :=
  Independent.pointWithAction (leftParent left right index) (entry left right index).val.child
    (entry left right index).val.child.start le_rfl (entryValid left right index).2.1.le request
    (fun _ => (Protocol.query (.inl (.inl index))).map (checkLeft left right request budget equivalent
      leftCoherent rightCoherent index))

/-- Original combined replies return the actual original left selected point. -/
theorem leftRequest_original (index : Index left right) :
    ((leftRequest left right request budget equivalent leftCoherent rightCoherent index).run
      (originalReply left right request budget equivalent leftCoherent rightCoherent)).value =
        .ok ⟨leftPoint left right request index, rfl⟩ := by
  unfold leftRequest
  apply Independent.point_original
  change (Independent.decodeLeft left right request index
    (Independent.originalReply left right request (.inl index))).mapError Failure.point = _
  dsimp only [Independent.decodeLeft, Independent.originalReply]
  rw [dite_eq_left rfl]
  rfl

/-- Forward the needed original left point and retain the raw combined exchange before validation. -/
@[expose] def leftRequestWith {OuterQuestion : Type u} {OuterReply : Type v} {Transport : Type w}
    (forward : Query left right request → Protocol OuterQuestion OuterReply
      (Except Transport (Reply left right request budget equivalent leftCoherent rightCoherent)))
    (index : Index left right) :
    CheckedRecording OuterQuestion OuterReply (Query left right request)
      (Reply left right request budget equivalent leftCoherent rightCoherent) Transport
      (Except (Failure left right request) (LeftSelected left right request index)) :=
  Independent.pointWithAction (leftParent left right index) (entry left right index).val.child
    (entry left right index).val.child.start le_rfl (entryValid left right index).2.1.le request
    (fun _ => CheckedRecording.map (checkLeft left right request budget equivalent leftCoherent rightCoherent index)
      (CheckedRecording.query forward (.inl (.inl index))))

/-- Successful forwarding preserves the complete left-point execution, including invalid replies. -/
theorem leftRequestWith_run {OuterQuestion : Type u} {OuterReply : Type v} {Transport : Type w}
    (forward : Query left right request → Protocol OuterQuestion OuterReply
      (Except Transport (Reply left right request budget equivalent leftCoherent rightCoherent)))
    (outer : OuterQuestion → OuterReply)
    (inner : Query left right request → Reply left right request budget equivalent leftCoherent rightCoherent)
    (agrees : ∀ question, ((forward question).run outer).value = .ok (inner question))
    (index : Index left right) :
    ((leftRequestWith left right request budget equivalent leftCoherent rightCoherent forward index).run outer).value =
      .ok ((leftRequest left right request budget equivalent leftCoherent rightCoherent index).run inner) := by
  unfold leftRequestWith leftRequest
  apply Independent.pointWithAction_run
  apply CheckedRecording.map_run_agreement
  rw [CheckedRecording.query_run_value, agrees]
  rfl

/-- Validate a raw right-point reply after the original combined exchange has been recorded. -/
@[expose] def checkRight (index : Index left right)
    (response : Reply left right request budget equivalent leftCoherent rightCoherent) :
    Except (Failure left right request) (RightSelected left right request index) :=
  match response with
  | .inr _ => .error (.operation (.inl (.inr index)))
  | .inl point => (Independent.decodeRight left right request index point).mapError Failure.point

/-- Observe the original right point through the combined finite query boundary. -/
@[expose] def rightRequest (index : Index left right) :
    Protocol (Query left right request) (Reply left right request budget equivalent leftCoherent rightCoherent)
      (Except (Failure left right request) (RightSelected left right request index)) :=
  Independent.pointWithAction (rightParent left right index) (entry left right index).val.child
    (entry left right index).val.child.start le_rfl (entryValid left right index).2.1.le request
    (fun _ => (Protocol.query (.inl (.inr index))).map (checkRight left right request budget equivalent
      leftCoherent rightCoherent index))

/-- Original combined replies return the actual original right selected point. -/
theorem rightRequest_original (index : Index left right) :
    ((rightRequest left right request budget equivalent leftCoherent rightCoherent index).run
      (originalReply left right request budget equivalent leftCoherent rightCoherent)).value =
        .ok ⟨rightPoint left right request index, rfl⟩ := by
  unfold rightRequest
  apply Independent.point_original
  change (Independent.decodeRight left right request index
    (Independent.originalReply left right request (.inr index))).mapError Failure.point = _
  dsimp only [Independent.decodeRight, Independent.originalReply]
  rw [dite_eq_left rfl]
  rfl

/-- Forward the needed original right point and retain the raw combined exchange before validation. -/
@[expose] def rightRequestWith {OuterQuestion : Type u} {OuterReply : Type v} {Transport : Type w}
    (forward : Query left right request → Protocol OuterQuestion OuterReply
      (Except Transport (Reply left right request budget equivalent leftCoherent rightCoherent)))
    (index : Index left right) :
    CheckedRecording OuterQuestion OuterReply (Query left right request)
      (Reply left right request budget equivalent leftCoherent rightCoherent) Transport
      (Except (Failure left right request) (RightSelected left right request index)) :=
  Independent.pointWithAction (rightParent left right index) (entry left right index).val.child
    (entry left right index).val.child.start le_rfl (entryValid left right index).2.1.le request
    (fun _ => CheckedRecording.map (checkRight left right request budget equivalent leftCoherent rightCoherent index)
      (CheckedRecording.query forward (.inl (.inr index))))

/-- Successful forwarding preserves the complete right-point execution, including invalid replies. -/
theorem rightRequestWith_run {OuterQuestion : Type u} {OuterReply : Type v} {Transport : Type w}
    (forward : Query left right request → Protocol OuterQuestion OuterReply
      (Except Transport (Reply left right request budget equivalent leftCoherent rightCoherent)))
    (outer : OuterQuestion → OuterReply)
    (inner : Query left right request → Reply left right request budget equivalent leftCoherent rightCoherent)
    (agrees : ∀ question, ((forward question).run outer).value = .ok (inner question))
    (index : Index left right) :
    ((rightRequestWith left right request budget equivalent leftCoherent rightCoherent forward index).run outer).value =
      .ok ((rightRequest left right request budget equivalent leftCoherent rightCoherent index).run inner) := by
  unfold rightRequestWith rightRequest
  apply Independent.pointWithAction_run
  apply CheckedRecording.map_run_agreement
  rw [CheckedRecording.query_run_value, agrees]
  rfl

/-- Acquire both original points in order through the shared checked pair construction. -/
@[expose] def pair (index : Index left right) :
    Protocol (Query left right request) (Reply left right request budget equivalent leftCoherent rightCoherent)
      (Except (Failure left right request) (SelectedPair left right request index)) :=
  Independent.pairWithRequests left right request
    (leftRequest left right request budget equivalent leftCoherent rightCoherent) (rightRequest left right
      request budget equivalent leftCoherent rightCoherent) index

/-- Original combined replies return both actual original point selections. -/
theorem pair_original (index : Index left right) :
    ((pair left right request budget equivalent leftCoherent rightCoherent index).run (originalReply left right
      request budget equivalent leftCoherent rightCoherent)).value =
      .ok (⟨leftPoint left right request index, rfl⟩, ⟨rightPoint left right request index, rfl⟩) := by
  unfold pair Independent.pairWithRequests
  change ((Protocol.bind (leftRequest left right request budget equivalent leftCoherent rightCoherent index)
    _).run _).value = _
  rw [Protocol.bind_run_value, leftRequest_original]
  change ((Protocol.map _ (rightRequest left right request budget equivalent leftCoherent rightCoherent
    index)).run _).value = _
  rw [Protocol.map_run_value, rightRequest_original]
  rfl

/-- Forward an original point pair while retaining every combined inner exchange. -/
@[expose] def pairWith {OuterQuestion : Type u} {OuterReply : Type v} {Transport : Type w}
    (forward : Query left right request → Protocol OuterQuestion OuterReply
      (Except Transport (Reply left right request budget equivalent leftCoherent rightCoherent))) (index : Index
        left right) :
    CheckedRecording OuterQuestion OuterReply (Query left right request)
      (Reply left right request budget equivalent leftCoherent rightCoherent) Transport
      (Except (Failure left right request) (SelectedPair left right request index)) :=
  Independent.pairWithRequests left right request
    (leftRequestWith left right request budget equivalent leftCoherent rightCoherent forward)
    (rightRequestWith left right request budget equivalent leftCoherent rightCoherent forward) index

/-- Matching raw replies preserve the entire ordered original-owner point pair. -/
theorem pairWith_run {OuterQuestion : Type u} {OuterReply : Type v} {Transport : Type w}
    (forward : Query left right request → Protocol OuterQuestion OuterReply
      (Except Transport (Reply left right request budget equivalent leftCoherent rightCoherent)))
    (outer : OuterQuestion → OuterReply)
    (inner : Query left right request → Reply left right request budget equivalent leftCoherent rightCoherent)
    (agrees : ∀ question, ((forward question).run outer).value = .ok (inner question))
    (index : Index left right) :
    ((pairWith left right request budget equivalent leftCoherent rightCoherent forward index).run outer).value =
      .ok ((pair left right request budget equivalent leftCoherent rightCoherent index).run inner) := by
  unfold pairWith pair
  exact Independent.pairWithRequests_run left right request _ _ _ _ outer inner
    (leftRequestWith_run left right request budget equivalent leftCoherent rightCoherent forward outer inner agrees)
    (rightRequestWith_run left right request budget equivalent leftCoherent rightCoherent forward outer inner
      agrees) index

/-- The joint result retains the exact common reading supplied to its scheduler. -/
theorem selected_reading {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request budget : AccuracyRequest)
    (equivalent : ∀ point, 0 ≤ point → point ≤ 1 → OperationalEquivalence (leftSource point) (rightSource point))
    (leftCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (leftSource point).Coherent)
    (rightCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (rightSource point).Coherent)
    (child : Tagged left right request)
    (result : Selected left right request budget equivalent leftCoherent rightCoherent child) :
    result.val.reading = child.2.val :=
  congrArg JointReading.reading result.property

/-- Validate a raw scheduler reply against its actual original common occurrence. -/
@[expose] def checkJoint (child : Tagged left right request)
    (response : Reply left right request budget equivalent leftCoherent rightCoherent) :
    Except (Failure left right request) (Selected left right request budget equivalent leftCoherent rightCoherent
      child) :=
  match response with
  | .inl _ => .error (.operation (.inr child))
  | .inr returned =>
      if same : returned.child = child then .ok (same ▸ returned.result)
      else .error (.joint child returned.child same)

/-- Observe one scheduler request using the actual returned common reading. -/
@[expose] def jointRequest (child : Tagged left right request) :
    Protocol (Query left right request) (Reply left right request budget equivalent leftCoherent rightCoherent)
      (Except (Failure left right request) (Selected left right request budget equivalent leftCoherent
        rightCoherent child)) :=
  (Protocol.query (.inr child)).map (checkJoint left right request budget equivalent leftCoherent rightCoherent child)

/-- Original joint replies return the scheduler result for the actual retained reading. -/
theorem jointRequest_original (child : Tagged left right request) :
    ((jointRequest left right request budget equivalent leftCoherent rightCoherent child).run (originalReply left
      right request budget equivalent leftCoherent rightCoherent)).value =
      .ok ⟨jointForReading budget equivalent leftCoherent rightCoherent child.2.val, rfl⟩ := by
  unfold jointRequest
  rw [Protocol.map_run_value]
  change (if same : child = child then .ok (same ▸
    (⟨jointForReading budget equivalent leftCoherent rightCoherent child.2.val, rfl⟩ : Selected left right
      request budget equivalent leftCoherent rightCoherent child))
    else Except.error (Failure.joint child child same) :
      Except (Failure left right request)
        (Selected left right request budget equivalent leftCoherent rightCoherent child)) = _
  rw [dite_eq_left rfl]

/-- Forward a scheduler request and retain its raw combined exchange before validation. -/
@[expose] def jointRequestWith {OuterQuestion : Type u} {OuterReply : Type v} {Transport : Type w}
    (forward : Query left right request → Protocol OuterQuestion OuterReply
      (Except Transport (Reply left right request budget equivalent leftCoherent rightCoherent))) (child : Tagged
        left right request) :
    CheckedRecording OuterQuestion OuterReply (Query left right request)
      (Reply left right request budget equivalent leftCoherent rightCoherent) Transport
      (Except (Failure left right request) (Selected left right request budget equivalent leftCoherent
        rightCoherent child)) :=
  CheckedRecording.map (checkJoint left right request budget equivalent leftCoherent rightCoherent child)
    (CheckedRecording.query forward (.inr child))

/-- Matching raw replies preserve the complete scheduler request execution and its failure. -/
theorem jointRequestWith_run {OuterQuestion : Type u} {OuterReply : Type v} {Transport : Type w}
    (forward : Query left right request → Protocol OuterQuestion OuterReply
      (Except Transport (Reply left right request budget equivalent leftCoherent rightCoherent)))
    (outer : OuterQuestion → OuterReply)
    (inner : Query left right request → Reply left right request budget equivalent leftCoherent rightCoherent)
    (agrees : ∀ question, ((forward question).run outer).value = .ok (inner question))
    (child : Tagged left right request) :
    ((jointRequestWith left right request budget equivalent leftCoherent rightCoherent forward child).run outer).value =
      .ok ((jointRequest left right request budget equivalent leftCoherent rightCoherent child).run inner) := by
  unfold jointRequestWith jointRequest
  apply CheckedRecording.map_run_agreement
  rw [CheckedRecording.query_run_value, agrees]
  rfl

/-- Ordered joint results certified against each supplied original common occurrence. -/
abbrev Batch {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request budget : AccuracyRequest)
    (equivalent : ∀ point, 0 ≤ point → point ≤ 1 → OperationalEquivalence (leftSource point) (rightSource point))
    (leftCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (leftSource point).Coherent)
    (rightCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (rightSource point).Coherent)
    (children : List (Tagged left right request)) :=
  {results : List (JointReading left right request budget) //
    results = children.map (fun child => jointForReading budget equivalent leftCoherent rightCoherent child.2.val)}

/-- Prepend the returned scheduler result to the already retained joint readings. -/
@[expose] def prepend {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request budget : AccuracyRequest)
    (equivalent : ∀ point, 0 ≤ point → point ≤ 1 → OperationalEquivalence (leftSource point) (rightSource point))
    (leftCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (leftSource point).Coherent)
    (rightCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (rightSource point).Coherent)
    (child : Tagged left right request) (remaining : List (Tagged left right request))
    (result : Selected left right request budget equivalent leftCoherent rightCoherent child)
    (tail : Batch left right request budget equivalent leftCoherent rightCoherent remaining) :
    Batch left right request budget equivalent leftCoherent rightCoherent (child :: remaining) :=
  ⟨result.val :: tail.val, congrArg₂ List.cons result.property tail.property⟩

/-- Request the scheduler for each actual returned common reading in its original order. -/
@[expose] def batch (children : List (Tagged left right request)) :
    Protocol (Query left right request) (Reply left right request budget equivalent leftCoherent rightCoherent)
      (Except (Failure left right request) (Batch left right request budget equivalent leftCoherent rightCoherent
        children)) :=
  Protocol.certifiedBatch
    (fun child => jointForReading budget equivalent leftCoherent rightCoherent child.2.val)
    (Selected left right request budget equivalent leftCoherent rightCoherent) (fun _ result => result.val) (fun
      _ result => result.property)
    (fun _ _ invalid => invalid) (jointRequest left right request budget equivalent leftCoherent rightCoherent) children

/-- Original replies return all scheduler results in the actual common-reading order. -/
theorem batch_original (children : List (Tagged left right request)) :
    ((batch left right request budget equivalent leftCoherent rightCoherent children).run (originalReply left
      right request budget equivalent leftCoherent rightCoherent)).value =
      .ok ⟨children.map (fun child => jointForReading budget equivalent leftCoherent rightCoherent child.2.val),
        rfl⟩ := by
  unfold batch
  apply Protocol.certifiedBatch_original
  intro child
  exact jointRequest_original left right request budget equivalent leftCoherent rightCoherent child

/-- Forward the original finite scheduler batch, retaining both traces through its first failure. -/
@[expose] def batchWith {OuterQuestion : Type u} {OuterReply : Type v} {Transport : Type w}
    (forward : Query left right request → Protocol OuterQuestion OuterReply
      (Except Transport (Reply left right request budget equivalent leftCoherent rightCoherent))) (children :
        List (Tagged left right request)) :
    CheckedRecording OuterQuestion OuterReply (Query left right request)
      (Reply left right request budget equivalent leftCoherent rightCoherent) Transport
      (Except (Failure left right request) (Batch left right request budget equivalent leftCoherent rightCoherent
        children)) :=
  CheckedRecording.certifiedBatch
    (fun child => jointForReading budget equivalent leftCoherent rightCoherent child.2.val)
    (Selected left right request budget equivalent leftCoherent rightCoherent) (fun _ result => result.val) (fun
      _ result => result.property)
    (fun _ _ invalid => invalid) (jointRequestWith left right request budget equivalent leftCoherent
      rightCoherent forward) children

/-- Matching scheduler replies preserve the complete finite inner batch execution. -/
theorem batchWith_run {OuterQuestion : Type u} {OuterReply : Type v} {Transport : Type w}
    (forward : Query left right request → Protocol OuterQuestion OuterReply
      (Except Transport (Reply left right request budget equivalent leftCoherent rightCoherent)))
    (outer : OuterQuestion → OuterReply)
    (inner : Query left right request → Reply left right request budget equivalent leftCoherent rightCoherent)
    (agrees : ∀ question, ((forward question).run outer).value = .ok (inner question))
    (children : List (Tagged left right request)) :
    ((batchWith left right request budget equivalent leftCoherent rightCoherent forward children).run outer).value =
      .ok ((batch left right request budget equivalent leftCoherent rightCoherent children).run inner) := by
  unfold batchWith batch
  apply CheckedRecording.certifiedBatch_run
  exact jointRequestWith_run left right request budget equivalent leftCoherent rightCoherent forward outer inner agrees

/-- Assemble the returned joint scheduler results against the same returned common refinement. -/
@[expose] def assembleJoint {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request budget : AccuracyRequest)
    (equivalent : ∀ point, 0 ≤ point → point ≤ 1 → OperationalEquivalence (leftSource point) (rightSource point))
    (leftCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (leftSource point).Coherent)
    (rightCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (rightSource point).Coherent)
    (points : Independent.Batch left right request (Purelib.Data.List.indices (occurrences left right)))
    (joint : Batch left right request budget equivalent leftCoherent rightCoherent
      (tag left right request (Purelib.Data.List.indices (occurrences left right)) points)) :
    JointReadings (Independent.assemble left right request points) budget := by
  have readingEq : joint.val.map JointReading.reading = (Independent.assemble left right request points).readings := by
    rw [joint.property, Purelib.Data.List.Map.map_map]
    change (tag left right request (Purelib.Data.List.indices (occurrences left right)) points).map
      (fun child => child.2.val) = points.val
    exact tag_readings left right request _ points
  exact ⟨joint.val, readingEq⟩

/-- The returned joint results are the original scheduler applied to the same retained common readings. -/
theorem assembleJoint_eq {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request budget : AccuracyRequest)
    (equivalent : ∀ point, 0 ≤ point → point ≤ 1 → OperationalEquivalence (leftSource point) (rightSource point))
    (leftCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (leftSource point).Coherent)
    (rightCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (rightSource point).Coherent)
    (points : Independent.Batch left right request (Purelib.Data.List.indices (occurrences left right)))
    (joint : Batch left right request budget equivalent leftCoherent rightCoherent
      (tag left right request (Purelib.Data.List.indices (occurrences left right)) points)) :
    assembleJoint left right request budget equivalent leftCoherent rightCoherent points joint =
      requestJointReadings (Independent.assemble left right request points) budget equivalent leftCoherent
        rightCoherent := by
  have same : joint.val = (requestJointReadings (Independent.assemble left right request points)
      budget equivalent leftCoherent rightCoherent).readings := by
    rw [joint.property]
    change (tag left right request (Purelib.Data.List.indices (occurrences left right)) points).map
      ((jointForReading budget equivalent leftCoherent rightCoherent) ∘ (fun child => child.2.val)) =
        points.val.map (jointForReading budget equivalent leftCoherent rightCoherent)
    rw [← Purelib.Data.List.Map.map_map, tag_readings]
  cases joint with
  | mk values property =>
    cases same
    rfl

/-- The actual common refinement and its associated returned joint scheduler results. -/
abbrev Result {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request budget : AccuracyRequest) :=
  Σ common : CommonReadings left right request, JointReadings common budget

/-- Retain the actual returned common and joint readings together. -/
@[expose] def assembleComparison {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request budget : AccuracyRequest)
    (equivalent : ∀ point, 0 ≤ point → point ≤ 1 → OperationalEquivalence (leftSource point) (rightSource point))
    (leftCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (leftSource point).Coherent)
    (rightCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (rightSource point).Coherent)
    (points : Independent.Batch left right request (Purelib.Data.List.indices (occurrences left right)))
    (joint : Batch left right request budget equivalent leftCoherent rightCoherent
      (tag left right request (Purelib.Data.List.indices (occurrences left right)) points)) :
    Result left right request budget :=
  ⟨Independent.assemble left right request points,
    assembleJoint left right request budget equivalent leftCoherent rightCoherent points joint⟩

/-- The returned comparison is the original common refinement and its joint scheduler results. -/
theorem assembleComparison_eq {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request budget : AccuracyRequest)
    (equivalent : ∀ point, 0 ≤ point → point ≤ 1 → OperationalEquivalence (leftSource point) (rightSource point))
    (leftCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (leftSource point).Coherent)
    (rightCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (rightSource point).Coherent)
    (points : Independent.Batch left right request (Purelib.Data.List.indices (occurrences left right)))
    (joint : Batch left right request budget equivalent leftCoherent rightCoherent
      (tag left right request (Purelib.Data.List.indices (occurrences left right)) points)) :
    assembleComparison left right request budget equivalent leftCoherent rightCoherent points joint =
      ⟨commonReadings left right request,
        requestJointReadings (commonReadings left right request) budget equivalent leftCoherent rightCoherent⟩ := by
  unfold assembleComparison
  rw [assembleJoint_eq, Independent.assemble_eq]

/-- Acquire all actual original-owner point pairs through the combined boundary. -/
@[expose] def points :
    Protocol (Query left right request) (Reply left right request budget equivalent leftCoherent rightCoherent)
      (Except (Failure left right request)
        (Independent.Batch left right request (Purelib.Data.List.indices (occurrences left right)))) :=
  Independent.batch left right request (pair left right request budget equivalent leftCoherent rightCoherent)
    (Purelib.Data.List.indices (occurrences left right))

/-- Original combined point replies return the complete original common-point batch. -/
theorem points_original :
    ((points left right request budget equivalent leftCoherent rightCoherent).run (originalReply left right
      request budget equivalent leftCoherent rightCoherent)).value =
      .ok ⟨(Purelib.Data.List.indices (occurrences left right)).map (originalChild left right request), rfl⟩ :=
  Independent.batch_original left right request _ _ (pair_original left right request budget equivalent
    leftCoherent rightCoherent) _

/-- Forward all original-owner point pairs while recording the combined query domain. -/
@[expose] def pointsWith {OuterQuestion : Type u} {OuterReply : Type v} {Transport : Type w}
    (forward : Query left right request → Protocol OuterQuestion OuterReply
      (Except Transport (Reply left right request budget equivalent leftCoherent rightCoherent))) :
    CheckedRecording OuterQuestion OuterReply (Query left right request)
      (Reply left right request budget equivalent leftCoherent rightCoherent) Transport
      (Except (Failure left right request)
        (Independent.Batch left right request (Purelib.Data.List.indices (occurrences left right)))) :=
  Independent.batchWith left right request (pairWith left right request budget equivalent leftCoherent
    rightCoherent forward)
    (Purelib.Data.List.indices (occurrences left right))

/-- Matching raw point replies preserve the complete acquisition execution and every ordered exchange. -/
theorem pointsWith_run {OuterQuestion : Type u} {OuterReply : Type v} {Transport : Type w}
    (forward : Query left right request → Protocol OuterQuestion OuterReply
      (Except Transport (Reply left right request budget equivalent leftCoherent rightCoherent)))
    (outer : OuterQuestion → OuterReply)
    (inner : Query left right request → Reply left right request budget equivalent leftCoherent rightCoherent)
    (agrees : ∀ question, ((forward question).run outer).value = .ok (inner question)) :
    ((pointsWith left right request budget equivalent leftCoherent rightCoherent forward).run outer).value = .ok
      ((points left right request budget equivalent leftCoherent rightCoherent).run inner) := by
  unfold pointsWith points
  apply Independent.batchWith_run
  exact pairWith_run left right request budget equivalent leftCoherent rightCoherent forward outer inner agrees

/-- Acquire original source readings, then request joint admission at those same returned readings. -/
@[expose] def computation :
    Protocol (Query left right request) (Reply left right request budget equivalent leftCoherent rightCoherent)
      (Except (Failure left right request) (Result left right request budget)) :=
  (points left right request budget equivalent leftCoherent rightCoherent).bind fun first => match first with
    | .error invalid => .pure (.error invalid)
    | .ok points => (batch left right request budget equivalent leftCoherent rightCoherent
        (tag left right request (Purelib.Data.List.indices (occurrences left right)) points)).map
          (fun result => result.map (assembleComparison left right request budget equivalent leftCoherent
            rightCoherent points))

/-- Original replies return the complete original common and joint comparison. -/
theorem computation_original :
    ((computation left right request budget equivalent leftCoherent rightCoherent).run (originalReply left right
      request budget equivalent leftCoherent rightCoherent)).value =
      .ok ⟨commonReadings left right request,
        requestJointReadings (commonReadings left right request) budget equivalent leftCoherent rightCoherent⟩ := by
  unfold computation
  rw [Protocol.bind_run_value, points_original]
  rw [Protocol.map_run_value, batch_original]
  apply congrArg Except.ok
  exact assembleComparison_eq left right request budget equivalent leftCoherent rightCoherent _ _

/-- Forward the finite comparison while retaining its complete inner execution and physical outer trace. -/
@[expose] def computationWith {OuterQuestion : Type u} {OuterReply : Type v} {Transport : Type w}
    (forward : Query left right request → Protocol OuterQuestion OuterReply
      (Except Transport (Reply left right request budget equivalent leftCoherent rightCoherent))) :
    CheckedRecording OuterQuestion OuterReply (Query left right request)
      (Reply left right request budget equivalent leftCoherent rightCoherent) Transport
      (Except (Failure left right request) (Result left right request budget)) :=
  CheckedRecording.bind (pointsWith left right request budget equivalent leftCoherent rightCoherent forward) fun
    first => match first with
    | .error invalid => CheckedRecording.pure (.error invalid)
    | .ok points => CheckedRecording.map
        (fun result => result.map (assembleComparison left right request budget equivalent leftCoherent
          rightCoherent points))
        (batchWith left right request budget equivalent leftCoherent rightCoherent forward
          (tag left right request (Purelib.Data.List.indices (occurrences left right)) points))

/-- Successful raw forwarding preserves the entire direct comparison execution, including typed failures. -/
theorem computationWith_run {OuterQuestion : Type u} {OuterReply : Type v} {Transport : Type w}
    (forward : Query left right request → Protocol OuterQuestion OuterReply
      (Except Transport (Reply left right request budget equivalent leftCoherent rightCoherent)))
    (outer : OuterQuestion → OuterReply)
    (inner : Query left right request → Reply left right request budget equivalent leftCoherent rightCoherent)
    (agrees : ∀ question, ((forward question).run outer).value = .ok (inner question)) :
    ((computationWith left right request budget equivalent leftCoherent rightCoherent forward).run outer).value =
      .ok ((computation left right request budget equivalent leftCoherent rightCoherent).run inner) := by
  unfold computationWith computation
  apply CheckedRecording.bind_run_agreement
  · exact pointsWith_run left right request budget equivalent leftCoherent rightCoherent forward outer inner agrees
  · cases ((points left right request budget equivalent leftCoherent rightCoherent).run inner).value with
    | error invalid => rfl
    | ok points =>
        apply CheckedRecording.map_run_agreement
        exact batchWith_run left right request budget equivalent leftCoherent rightCoherent forward outer inner agrees _

/-- Exact replay returns the complete original comparison without repeating point or joint requests. -/
theorem computation_replay {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request budget : AccuracyRequest)
    (equivalent : ∀ point, 0 ≤ point → point ≤ 1 → OperationalEquivalence (leftSource point) (rightSource point))
    (leftCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (leftSource point).Coherent)
    (rightCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (rightSource point).Coherent) :
    let program := computation left right request budget equivalent leftCoherent rightCoherent
    let oracle := originalReply left right request budget equivalent leftCoherent rightCoherent
    program.replayExact (program.run oracle).trace =
      .ok (.ok ⟨commonReadings left right request,
        requestJointReadings (commonReadings left right request) budget equivalent leftCoherent rightCoherent⟩) := by
  let program := computation left right request budget equivalent leftCoherent rightCoherent
  let oracle := originalReply left right request budget equivalent leftCoherent rightCoherent
  change program.replayExact (program.run oracle).trace = _
  rw [program.replayExact_run, computation_original]

/-- Replies outside the executed combined trace preserve its complete comparison and ordered requests. -/
theorem payload_erasure {leftSource rightSource : Fraction.Rational → BoundProcess}
    (left : NumericalFrontier leftSource) (right : NumericalFrontier rightSource) (request budget : AccuracyRequest)
    (equivalent : ∀ point, 0 ≤ point → point ≤ 1 → OperationalEquivalence (leftSource point) (rightSource point))
    (leftCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (leftSource point).Coherent)
    (rightCoherent : ∀ point, 0 ≤ point → point ≤ 1 → (rightSource point).Coherent) {Payload : Type} (payload : Payload)
    (outside : Payload → Query left right request →
      Reply left right request budget equivalent leftCoherent rightCoherent) :
    let program := computation left right request budget equivalent leftCoherent rightCoherent
    let oracle := originalReply left right request budget equivalent leftCoherent rightCoherent
    program.run (Boundary.Trace.overlay (program.run oracle).trace (outside payload)) =
      program.run oracle :=
  (computation left right request budget equivalent leftCoherent rightCoherent).annotation_erasure
    (originalReply left right request budget equivalent leftCoherent rightCoherent) payload outside

end

end Joint

end Purelib.Integration.NumericalFrontier.Common.Observation.Independent

end
