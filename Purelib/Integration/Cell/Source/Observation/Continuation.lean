module
public import Purelib.Data.List.Attach
public import Purelib.Integration.Cell.Source.Observation
public import Purelib.Integration.Cell.Source.Producer
public import Purelib.Data.List.Map
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Observing persistent exact-source producer requests

A concrete producer supplies its actual finite fresh-result query protocol.
The continuation exposes its cached common-point reads and builds the original
intersection from their returned values. The original source and producer
preparation remain fixed inputs.
-/

public section

namespace Purelib.Integration.SourceFrontier.Observation.Continuation

open Purelib.Approximation
open Purelib.Computation.Query
open Purelib.Data.Rat
open Purelib.Integration.Partition

/-- A fresh partition occurrence or one rational common-refinement tag. -/
abbrev Query (partition : Unit.Normalized) := Sum (Entry partition) Fraction.Rational

set_option genInjectivity false in
/-- An invalid source reply at a fresh or common rational point. -/
inductive Failure (partition : Unit.Normalized) where
  /-- The fresh reply carries the wrong tag. -/ | source (invalid : InvalidTag partition)
  /-- The common reply carries the wrong tag. -/ | common
      (requested reported : Fraction.Rational) (different : reported ≠ requested)

constructive_injectivity Failure

/-- Read the original source at any displayed rational tag. -/
@[expose] def originalPoint (source : Fraction.Rational → Fraction.Rational) (point : Fraction.Rational) :
    SourcePoint source :=
  SourcePoint.observe source ⟨point, point⟩ point le_rfl le_rfl

/-- Run the original source at either the fresh-mesh or common-point boundary. -/
@[expose] def originalReplyAll {source : Fraction.Rational → Fraction.Rational}
    (partition : Unit.Normalized) : Query partition → SourcePoint source
  | .inl entry => SourceFrontier.Observation.originalReply source partition entry
  | .inr point => originalPoint source point

/-- Check a returned common-source tag and retain the actual matching point. -/
@[expose] def checkCommonPoint {source : Fraction.Rational → Fraction.Rational}
    (partition : Unit.Normalized) (point : Fraction.Rational) (reply : SourcePoint source) :
    Except (Failure partition) {retained : SourcePoint source // retained.point = point} :=
  if same : reply.point = point then .ok ⟨reply, same⟩
  else .error (.common point reply.point same)

/-- Reuse a bank hit or obtain one common point through the supplied finite request operation. -/
@[expose] def commonPointWithQuery {M : Type → Type u} [Monad M]
    {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (cached : List (SourcePoint source)) (query : Query partition → M (SourcePoint source))
    (point : Fraction.Rational) :
    M (Except (Failure partition) {retained : SourcePoint source // retained.point = point}) :=
  match SourcePoint.findCached cached point with
  | some retained => pure (.ok retained)
  | none => checkCommonPoint partition point <$> query (.inr point)

/-- Read one common rational tag from the saved bank or from one displayed source request. -/
@[expose] def commonPoint {source : Fraction.Rational → Fraction.Rational}
    (partition : Unit.Normalized) (cached : List (SourcePoint source))
    (point : Fraction.Rational) : Protocol (Query partition) (SourcePoint source)
      (Except (Failure partition) {retained : SourcePoint source // retained.point = point}) :=
  commonPointWithQuery partition cached Protocol.query point

/-- The point selected by the original source and saved bank at a common tag. -/
@[expose] def originalCommonPoint {source : Fraction.Rational → Fraction.Rational}
    (cached : List (SourcePoint source)) (point : Fraction.Rational) :
    {retained : SourcePoint source // retained.point = point} :=
  match SourcePoint.findCached cached point with
  | some retained => retained
  | none => ⟨originalPoint source point, rfl⟩

/-- The common-point protocol returns the actual bank hit or original source reply. -/
theorem commonPoint_original {source : Fraction.Rational → Fraction.Rational}
    (partition : Unit.Normalized) (cached : List (SourcePoint source))
    (point : Fraction.Rational) :
    ((commonPoint partition cached point).run (originalReplyAll partition)).value =
      .ok (originalCommonPoint cached point) := by
  unfold commonPoint commonPointWithQuery originalCommonPoint
  cases found : SourcePoint.findCached cached point with
  | some retained => rfl
  | none =>
      change ((Protocol.map (checkCommonPoint partition point) (Protocol.query (.inr point))).run
        (originalReplyAll partition)).value = _
      rw [Protocol.map_run_value]
      change checkCommonPoint partition point (originalPoint source point) = _
      unfold checkCommonPoint
      rw [dite_eq_left (show (originalPoint source point).point = point from rfl)]

/-- Read one common tag with checked forwarding and retain its original inner exchange. -/
@[expose] def commonPointRecordedWith {source : Fraction.Rational → Fraction.Rational}
    {OuterQuery OuterReply Transport : Type} (partition : Unit.Normalized)
    (cached : List (SourcePoint source))
    (forward : Query partition → Protocol OuterQuery OuterReply (Except Transport (SourcePoint source)))
    (point : Fraction.Rational) :
    CheckedRecording OuterQuery OuterReply (Query partition) (SourcePoint source) Transport
      (Except (Failure partition) {retained : SourcePoint source // retained.point = point}) :=
  commonPointWithQuery partition cached (CheckedRecording.query forward) point

/-- Matching raw forwarding preserves the complete common-point execution, including tag errors. -/
theorem commonPointRecordedWith_run {source : Fraction.Rational → Fraction.Rational}
    {OuterQuery OuterReply Transport : Type} (partition : Unit.Normalized)
    (cached : List (SourcePoint source))
    (forward : Query partition → Protocol OuterQuery OuterReply (Except Transport (SourcePoint source)))
    (outer : OuterQuery → OuterReply) (inner : Query partition → SourcePoint source)
    (agrees : ∀ question, ((forward question).run outer).value = .ok (inner question))
    (point : Fraction.Rational) :
    ((commonPointRecordedWith partition cached forward point).run outer).value =
      .ok ((commonPoint partition cached point).run inner) := by
  unfold commonPointRecordedWith commonPoint commonPointWithQuery
  cases found : SourcePoint.findCached cached point with
  | some retained => rfl
  | none =>
      apply CheckedRecording.map_run_agreement
      rw [CheckedRecording.query_run_value, agrees]
      rfl

/-- One indexed child occurrence of an already retained common refinement. -/
abbrev CommonEntry {source : Fraction.Rational → Fraction.Rational} (left right : SourceFrontier source)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition) :=
  {entry // entry ∈ refinement.entries}

/-- Every retained common child is a valid unit interval. -/
theorem commonValid {source : Fraction.Rational → Fraction.Rational} {left right : SourceFrontier source}
    (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (entry : CommonEntry left right refinement) :
    entry.val.child.Valid := by
  have member : entry.val.child ∈ refinement.partition.intervals := by
    rw [← refinement.children_eq]
    exact (Purelib.Data.List.Map.mem_map).mpr ⟨entry.val, entry.property, rfl⟩
  exact refinement.partition.valid entry.val.child member

/-- The original common-child reading at its own left endpoint. -/
@[expose] def originalCommon {source : Fraction.Rational → Fraction.Rational} (left right : SourceFrontier source)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (entry : CommonEntry left right refinement) :
    CommonReading left right :=
  readCommon left right entry.val (commonValid refinement entry) entry.val.child.start
    ⟨le_rfl, (commonValid refinement entry).2.1.le⟩

/-- Build one common child directly from the returned exact reading at its tag. -/
@[expose] def returnedCommon {source : Fraction.Rational → Fraction.Rational} (left right : SourceFrontier source)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (entry : CommonEntry left right refinement)
    (point : {retained : SourcePoint source // retained.point = entry.val.child.start}) : CommonReading left right :=
  readCommonWith left right (cachedPair [point.val]) entry.val (commonValid refinement entry) entry.val.child.start
    ⟨le_rfl, (commonValid refinement entry).2.1.le⟩

/-- The returned point supplies the same original common child and both indexed parents. -/
theorem returnedCommon_eq {source : Fraction.Rational → Fraction.Rational} (left right : SourceFrontier source)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (entry : CommonEntry left right refinement)
    (point : {retained : SourcePoint source // retained.point = entry.val.child.start}) :
    returnedCommon left right refinement entry point = originalCommon left right refinement entry :=
  readCommonWith_eq left right (cachedPair [point.val]) entry.val (commonValid refinement entry) entry.val.child.start
    ⟨le_rfl, (commonValid refinement entry).2.1.le⟩

/-- Ordered returned common children certified against their exact original indexed occurrences. -/
abbrev CommonBatch {source : Fraction.Rational → Fraction.Rational} (left right : SourceFrontier source)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (entries : List (CommonEntry left right refinement)) :=
  {readings : List (CommonReading left right) // readings = entries.map (originalCommon left right refinement)}

/-- Add one returned common point to the already returned ordered common children. -/
@[expose] def prependCommon {source : Fraction.Rational → Fraction.Rational} (left right : SourceFrontier source)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (entry : CommonEntry left right refinement)
    (remaining : List (CommonEntry left right refinement))
    (point : {retained : SourcePoint source // retained.point = entry.val.child.start})
    (tail : CommonBatch left right refinement remaining) : CommonBatch left right refinement (entry :: remaining) :=
  ⟨returnedCommon left right refinement entry point :: tail.val,
    congrArg₂ List.cons (returnedCommon_eq left right refinement entry point) tail.property⟩

/-- Traverse the finite common-child list with one shared checked point operation.

Direct and forwarded executions use the same cache selection, branch order
and returned child builder. A failed tag stops before the remaining list. -/
@[expose] def commonBatchWithPoint {M : Type → Type u} [Monad M]
    {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (left right : SourceFrontier source) (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (point : (tag : Fraction.Rational) →
      M (Except (Failure partition) {retained : SourcePoint source // retained.point = tag})) :
    (entries : List (CommonEntry left right refinement)) →
      M (Except (Failure partition) (CommonBatch left right refinement entries))
  | [] => pure (.ok ⟨[], rfl⟩)
  | entry :: remaining => do
      let result ← point entry.val.child.start
      match result with
      | .error invalid => pure (.error invalid)
      | .ok selected =>
          (fun after => after.map (prependCommon left right refinement entry remaining selected)) <$>
            commonBatchWithPoint partition left right refinement point remaining

/-- Observe each common child using its actual retained or returned source point. -/
@[expose] def commonBatch {source : Fraction.Rational → Fraction.Rational}
    (partition : Unit.Normalized) (cached : List (SourcePoint source))
    (left right : SourceFrontier source) (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (entries : List (CommonEntry left right refinement)) :
    Protocol (Query partition) (SourcePoint source)
      (Except (Failure partition) (CommonBatch left right refinement entries)) :=
  commonBatchWithPoint partition left right refinement (commonPoint partition cached) entries

/-- Original-source common-point execution returns all original children in their indexed order. -/
theorem commonBatch_original {source : Fraction.Rational → Fraction.Rational}
    (partition : Unit.Normalized) (cached : List (SourcePoint source))
    (left right : SourceFrontier source) (refinement : Unit.Common.CommonRefinement left.partition right.partition) :
    ∀ entries : List (CommonEntry left right refinement),
      ((commonBatch partition cached left right refinement entries).run (originalReplyAll partition)).value =
        .ok ⟨entries.map (originalCommon left right refinement), rfl⟩
  | [] => rfl
  | entry :: remaining => by
      change (((commonPoint partition cached entry.val.child.start).bind fun result =>
        match result with
        | .error invalid => .pure (.error invalid)
        | .ok point => (commonBatch partition cached left right refinement remaining).map
            (fun after => after.map (prependCommon left right refinement entry remaining point))).run
          (originalReplyAll partition)).value = _
      rw [Protocol.bind_run_value, commonPoint_original]
      rw [Protocol.map_run_value,
        commonBatch_original partition cached left right refinement remaining]
      apply congrArg Except.ok
      apply Subtype.ext
      change returnedCommon left right refinement entry (originalCommonPoint cached entry.val.child.start) :: _ = _
      rewrite [returnedCommon_eq]
      rfl

/-- Point-execution agreement preserves the complete finite common-child execution and inner trace. -/
theorem commonBatchWithPoint_run {source : Fraction.Rational → Fraction.Rational}
    {OuterQuery OuterReply Transport : Type} (partition : Unit.Normalized)
    (left right : SourceFrontier source) (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (recorded : (tag : Fraction.Rational) →
      CheckedRecording OuterQuery OuterReply (Query partition) (SourcePoint source) Transport
        (Except (Failure partition) {retained : SourcePoint source // retained.point = tag}))
    (direct : (tag : Fraction.Rational) → Protocol (Query partition) (SourcePoint source)
      (Except (Failure partition) {retained : SourcePoint source // retained.point = tag}))
    (outer : OuterQuery → OuterReply) (inner : Query partition → SourcePoint source)
    (agrees : ∀ tag, ((recorded tag).run outer).value = .ok ((direct tag).run inner)) :
    ∀ entries, ((commonBatchWithPoint partition left right refinement recorded entries).run outer).value =
      .ok ((commonBatchWithPoint partition left right refinement direct entries).run inner)
  | [] => rfl
  | entry :: remaining => by
      change ((CheckedRecording.bind (recorded entry.val.child.start) (fun result => match result with
        | .error invalid => CheckedRecording.pure (.error invalid)
        | .ok selected => CheckedRecording.map
            (fun (after : Except (Failure partition) (CommonBatch left right refinement remaining)) =>
              after.map (prependCommon left right refinement entry remaining selected))
            (commonBatchWithPoint partition left right refinement recorded remaining))).run outer).value =
        .ok (((direct entry.val.child.start).bind fun result => match result with
          | .error invalid => .pure (.error invalid)
          | .ok selected => (commonBatchWithPoint partition left right refinement direct remaining).map fun after =>
              after.map (prependCommon left right refinement entry remaining selected)).run inner)
      apply CheckedRecording.bind_run_agreement _ _ _ _ outer inner (agrees entry.val.child.start)
      cases ((direct entry.val.child.start).run inner).value with
      | error invalid => rfl
      | ok selected =>
          exact CheckedRecording.map_run_agreement _ _ _ outer inner
            (commonBatchWithPoint_run partition left right refinement recorded direct outer inner agrees remaining)

/-- Traverse the actual common-child list using checked forwarding for each missing source point. -/
@[expose] def commonBatchRecordedWith {source : Fraction.Rational → Fraction.Rational}
    {OuterQuery OuterReply Transport : Type} (partition : Unit.Normalized)
    (cached : List (SourcePoint source)) (left right : SourceFrontier source)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (forward : Query partition → Protocol OuterQuery OuterReply (Except Transport (SourcePoint source)))
    (entries : List (CommonEntry left right refinement)) :
    CheckedRecording OuterQuery OuterReply (Query partition) (SourcePoint source) Transport
      (Except (Failure partition) (CommonBatch left right refinement entries)) :=
  commonBatchWithPoint partition left right refinement (commonPointRecordedWith partition cached forward) entries

/-- Matching forwarding preserves all common children, errors and ordered inner exchanges. -/
theorem commonBatchRecordedWith_run {source : Fraction.Rational → Fraction.Rational}
    {OuterQuery OuterReply Transport : Type} (partition : Unit.Normalized)
    (cached : List (SourcePoint source)) (left right : SourceFrontier source)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (forward : Query partition → Protocol OuterQuery OuterReply (Except Transport (SourcePoint source)))
    (outer : OuterQuery → OuterReply) (inner : Query partition → SourcePoint source)
    (agrees : ∀ question, ((forward question).run outer).value = .ok (inner question))
    (entries : List (CommonEntry left right refinement)) :
    ((commonBatchRecordedWith partition cached left right refinement forward entries).run outer).value =
      .ok ((commonBatch partition cached left right refinement entries).run inner) :=
  commonBatchWithPoint_run partition left right refinement
    (commonPointRecordedWith partition cached forward) (commonPoint partition cached) outer inner
    (commonPointRecordedWith_run partition cached forward outer inner agrees) entries

/-- Assemble the common refinement from the returned certified children without another source read. -/
@[expose] def assembleCommon {source : Fraction.Rational → Fraction.Rational} (left right : SourceFrontier source)
    (returned : CommonBatch left right (Unit.Common.commonRefinement left.partition right.partition)
      (Unit.Common.commonRefinement left.partition right.partition).entries.attach) : CommonReadings left right := by
  let refinement := Unit.Common.commonRefinement left.partition right.partition
  have entries_eq : returned.val.map CommonReading.entry = refinement.entries := by
    rw [returned.property, Purelib.Data.List.Map.map_map]
    change refinement.entries.attach.map Subtype.val = refinement.entries
    exact Purelib.Data.List.attach_map_subtype_val _
  exact ⟨refinement, returned.val, entries_eq⟩

/-- Returned common children assemble to the exact original common refinement. -/
theorem assembleCommon_eq {source : Fraction.Rational → Fraction.Rational} (left right : SourceFrontier source)
    (returned : CommonBatch left right (Unit.Common.commonRefinement left.partition right.partition)
      (Unit.Common.commonRefinement left.partition right.partition).entries.attach) :
    assembleCommon left right returned = commonReadings left right := by
  refine CommonReadings.ext _ _ ?_ ?_
  · rfl
  · exact returned.property

/-- A returned common refinement certified as the original common construction. -/
abbrev CertifiedCommon {source : Fraction.Rational → Fraction.Rational} (left right : SourceFrontier source) :=
  {common : CommonReadings left right // common = commonReadings left right}

/-- Return the original common refinement from its actual cached or returned source readings. -/
@[expose] def certifiedCommon {source : Fraction.Rational → Fraction.Rational}
    (partition : Unit.Normalized) (cached : List (SourcePoint source))
    (left right : SourceFrontier source) :
    Protocol (Query partition) (SourcePoint source) (Except (Failure partition) (CertifiedCommon left right)) :=
  let refinement := Unit.Common.commonRefinement left.partition right.partition
  (commonBatch partition cached left right refinement refinement.entries.attach).map fun returned =>
    returned.map fun batch => ⟨assembleCommon left right batch, assembleCommon_eq left right batch⟩

/-- Original-source common execution returns the exact original indexed common refinement. -/
theorem certifiedCommon_original {source : Fraction.Rational → Fraction.Rational}
    (partition : Unit.Normalized) (cached : List (SourcePoint source))
    (left right : SourceFrontier source) :
    ((certifiedCommon partition cached left right).run (originalReplyAll partition)).value =
      .ok ⟨commonReadings left right, rfl⟩ := by
  unfold certifiedCommon
  rw [Protocol.map_run_value, commonBatch_original]
  apply congrArg Except.ok
  apply Subtype.ext
  exact assembleCommon_eq left right _

/-- Return the certified common refinement with its actual checked inner execution.

A forwarding error retains the outer failure trace. Successful forwarding
records each original common question and reply, including a source-tag error
that stops construction before later children. -/
@[expose] def certifiedCommonRecordedWith {source : Fraction.Rational → Fraction.Rational}
    {OuterQuery OuterReply Transport : Type} (partition : Unit.Normalized)
    (cached : List (SourcePoint source)) (left right : SourceFrontier source)
    (forward : Query partition → Protocol OuterQuery OuterReply (Except Transport (SourcePoint source))) :
    CheckedRecording OuterQuery OuterReply (Query partition) (SourcePoint source) Transport
      (Except (Failure partition) (CertifiedCommon left right)) :=
  let refinement := Unit.Common.commonRefinement left.partition right.partition
  CheckedRecording.map (fun returned => returned.map fun batch =>
    ⟨assembleCommon left right batch, assembleCommon_eq left right batch⟩)
    (commonBatchRecordedWith partition cached left right refinement forward refinement.entries.attach)

/-- Matching forwarding retains the full direct certified-common execution at its original owners. -/
theorem certifiedCommonRecordedWith_run {source : Fraction.Rational → Fraction.Rational}
    {OuterQuery OuterReply Transport : Type} (partition : Unit.Normalized)
    (cached : List (SourcePoint source)) (left right : SourceFrontier source)
    (forward : Query partition → Protocol OuterQuery OuterReply (Except Transport (SourcePoint source)))
    (outer : OuterQuery → OuterReply) (inner : Query partition → SourcePoint source)
    (agrees : ∀ question, ((forward question).run outer).value = .ok (inner question)) :
    ((certifiedCommonRecordedWith partition cached left right forward).run outer).value =
      .ok ((certifiedCommon partition cached left right).run inner) := by
  unfold certifiedCommonRecordedWith certifiedCommon
  exact CheckedRecording.map_run_agreement _ _ _ outer inner
    (commonBatchRecordedWith_run partition cached left right _ forward outer inner agrees _)

/-- A fresh output certified as the exact cache-aware request of the original producer. -/
abbrev Fresh {source : Fraction.Rational → Fraction.Rational} (producer : Producer source)
    (cached : List (SourcePoint source)) (request : AccuracyRequest) :=
  {output : producer.Output // output = producer.requestCached cached request}

/-- Assemble a refined continuation from the actual returned fresh result and common readings. -/
@[expose] def fromCertified {source : Fraction.Rational → Fraction.Rational} (producer : Producer source)
    (previous : SourceFrontier source) (cached : List (SourcePoint source)) (request : AccuracyRequest)
    (fresh : Fresh producer (Producer.effectiveBank previous cached) request)
    (common : CertifiedCommon previous (producer.frontier fresh.val)) :
    Producer.Continuation producer previous := by
  have split : IntegrationFrontierRefines common.val.intersection.cells previous.cells := by
    rw [common.property]
    exact CommonReadings.commonReadings_intersection_refines previous (producer.frontier fresh.val)
  exact .refined request cached fresh.val fresh.property common.val split

/-- The returned certified data assemble to the original cache-aware producer continuation. -/
theorem fromCertified_eq {source : Fraction.Rational → Fraction.Rational} (producer : Producer source)
    (previous : SourceFrontier source) (cached : List (SourcePoint source)) (request : AccuracyRequest)
    (fresh : Fresh producer (Producer.effectiveBank previous cached) request)
    (common : CertifiedCommon previous (producer.frontier fresh.val))
    (notAccurate : ¬ (integralBound previous.cells).width < request.tolerance) :
    fromCertified producer previous cached request fresh common = producer.advanceCached cached previous request := by
  cases fresh with
  | mk fresh fresh_eq =>
    cases fresh_eq
    cases common with
    | mk common common_eq =>
      let fresh := producer.requestCached (Producer.effectiveBank previous cached) request
      let available := (producer.frontier fresh).cells.map (fun cell => cell.item) ++
        previous.cells.map (fun cell => cell.item) ++ Producer.effectiveBank previous cached
      have same : common = commonReadingsCached previous (producer.frontier fresh) available :=
        common_eq.trans (commonReadingsCached_eq previous (producer.frontier fresh) available).symm
      cases same
      unfold fromCertified Producer.advanceCached Producer.advanceWithBank
      rw [dite_eq_right notAccurate]

/-- Compose a refining continuation from one retained observation bank and fresh protocol.

The effective bank is linked to the original cached readings and is supplied
to both the fresh construction and the common refinement without rebuilding it. -/
@[expose] def refiningPrepared {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (producer : Producer source) (previous : SourceFrontier source) (cached : List (SourcePoint source))
    (request : AccuracyRequest) (effective : List (SourcePoint source))
    (effectiveEq : effective = Producer.effectiveBank previous cached)
    (fresh : Protocol (Query partition) (SourcePoint source)
      (Except (InvalidTag partition) (Fresh producer effective request))) :
    Protocol (Query partition) (SourcePoint source)
      (Except (Failure partition) (Producer.Continuation producer previous)) :=
  fresh.bind fun result =>
    match result with
    | .error invalid => .pure (.error (.source invalid))
    | .ok returned =>
        let available := (producer.frontier returned.val).cells.map (fun cell => cell.item) ++
          previous.cells.map (fun cell => cell.item) ++ effective
        (certifiedCommon partition available previous (producer.frontier returned.val)).map fun common =>
          common.map fun common => by
            have split : IntegrationFrontierRefines common.val.intersection.cells previous.cells := by
              rw [common.property]
              exact CommonReadings.commonReadings_intersection_refines previous (producer.frontier returned.val)
            exact .refined request cached returned.val
              (returned.property.trans (congrArg (fun bank => producer.requestCached bank request) effectiveEq))
              common.val split

/-- Compose a concrete original fresh protocol with the cached common refinement and saved frontier. -/
@[expose] def computation {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (producer : Producer source) (previous : SourceFrontier source) (cached : List (SourcePoint source))
    (request : AccuracyRequest)
    (fresh : Protocol (Query partition) (SourcePoint source)
      (Except (InvalidTag partition) (Fresh producer (Producer.effectiveBank previous cached) request))) :
    Protocol (Query partition) (SourcePoint source)
      (Except (Failure partition) (Producer.Continuation producer previous)) := by
  if accurate : (integralBound previous.cells).width < request.tolerance then
    exact .pure (.ok (.reused request accurate))
  else
    exact refiningPrepared partition producer previous cached request
      (Producer.effectiveBank previous cached) rfl fresh

/-- An already accurate saved frontier returns without any displayed source request. -/
theorem computation_reused {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (producer : Producer source) (previous : SourceFrontier source) (cached : List (SourcePoint source))
    (request : AccuracyRequest)
    (fresh : Protocol (Query partition) (SourcePoint source)
      (Except (InvalidTag partition) (Fresh producer (Producer.effectiveBank previous cached) request)))
    (accurate : (integralBound previous.cells).width < request.tolerance)
    (oracle : Query partition → SourcePoint source) :
    ((computation partition producer previous cached request fresh).run oracle).value =
      .ok (.reused request accurate) ∧
      ((computation partition producer previous cached request fresh).run oracle).trace = [] := by
  unfold computation
  rw [dite_eq_left accurate]
  exact ⟨rfl, rfl⟩

/-- Original-source execution returns the original continuation when the concrete fresh protocol returns its output. -/
theorem computation_original {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (producer : Producer source) (previous : SourceFrontier source) (cached : List (SourcePoint source))
    (request : AccuracyRequest)
    (fresh : Protocol (Query partition) (SourcePoint source)
      (Except (InvalidTag partition) (Fresh producer (Producer.effectiveBank previous cached) request)))
    (freshOriginal : (fresh.run (originalReplyAll partition)).value =
      .ok ⟨producer.requestCached (Producer.effectiveBank previous cached) request, rfl⟩) :
    ((computation partition producer previous cached request fresh).run (originalReplyAll partition)).value =
      .ok (producer.advanceCached cached previous request) := by
  unfold computation
  by_cases accurate : (integralBound previous.cells).width < request.tolerance
  · rw [dite_eq_left accurate]
    unfold Producer.advanceCached Producer.advanceWithBank
    rw [dite_eq_left accurate]
    rfl
  · rw [dite_eq_right accurate]
    unfold refiningPrepared
    rw [Protocol.bind_run_value, freshOriginal]
    rw [Protocol.map_run_value, certifiedCommon_original]
    apply congrArg Except.ok
    exact fromCertified_eq producer previous cached request _ _ accurate

/-- Exact replay recovers the complete original continuation without repeating displayed source requests. -/
theorem computation_replay {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (producer : Producer source) (previous : SourceFrontier source) (cached : List (SourcePoint source))
    (request : AccuracyRequest)
    (fresh : Protocol (Query partition) (SourcePoint source)
      (Except (InvalidTag partition) (Fresh producer (Producer.effectiveBank previous cached) request)))
    (freshOriginal : (fresh.run (originalReplyAll partition)).value =
      .ok ⟨producer.requestCached (Producer.effectiveBank previous cached) request, rfl⟩) :
    (computation partition producer previous cached request fresh).replayExact
      ((computation partition producer previous cached request fresh).run (originalReplyAll partition)).trace =
        .ok (.ok (producer.advanceCached cached previous request)) := by
  rw [(computation partition producer previous cached request fresh).replayExact_run,
    computation_original partition producer previous cached request fresh freshOriginal]

/-- Replies outside the executed continuation trace preserve its complete result and ordered trace. -/
theorem payload_erasure {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (producer : Producer source) (previous : SourceFrontier source) (cached : List (SourcePoint source))
    (request : AccuracyRequest)
    (fresh : Protocol (Query partition) (SourcePoint source)
      (Except (InvalidTag partition) (Fresh producer (Producer.effectiveBank previous cached) request)))
    {Payload : Type} (payload : Payload) (outside : Payload → Query partition → SourcePoint source) :
    (computation partition producer previous cached request fresh).run (Boundary.Trace.overlay
      ((computation partition producer previous cached request fresh).run (originalReplyAll partition)).trace
      (outside payload)) =
      (computation partition producer previous cached request fresh).run (originalReplyAll partition) :=
  (computation partition producer previous cached request fresh).annotation_erasure
    (originalReplyAll partition) payload outside

/-- Continue a refining history using its actual retained and effective banks.

The equalities identify the supplied banks with the saved history and its
frontier. The fresh protocol and common construction consume the same bank. -/
@[expose] def historyRefiningPrepared {source : Fraction.Rational → Fraction.Rational}
    (partition : Unit.Normalized) (producer : Producer source) (state : producer.integrationProcess.State)
    (request : AccuracyRequest) (cached : List (SourcePoint source))
    (_cachedEq : cached = producer.retainedReadings state.2) (effective : List (SourcePoint source))
    (effectiveEq : effective = Producer.effectiveBank state.1 cached)
    (fresh : Protocol (Query partition) (SourcePoint source)
      (Except (InvalidTag partition) (Fresh producer effective request))) :
    Protocol (Query partition) (SourcePoint source) (Except (Failure partition) producer.integrationProcess.State) :=
  (refiningPrepared partition producer state.1 cached request effective effectiveEq fresh).map fun returned =>
    returned.map fun step => ⟨step.frontier, RefiningController.History.next state.2 step⟩

/-- Observe a persistent request, deferring its fresh protocol until refinement is needed.

The callback receives the actual saved and effective banks with their exact
ownership equalities. An already accurate frontier does not evaluate it. -/
@[expose] def historyComputationWithBank {source : Fraction.Rational → Fraction.Rational}
    (partition : Unit.Normalized) (producer : Producer source) (state : producer.integrationProcess.State)
    (request : AccuracyRequest)
    (fresh : (cached : List (SourcePoint source)) → cached = producer.retainedReadings state.2 →
      (effective : List (SourcePoint source)) → effective = Producer.effectiveBank state.1 cached →
      Protocol (Query partition) (SourcePoint source)
        (Except (InvalidTag partition) (Fresh producer effective request))) :
    Protocol (Query partition) (SourcePoint source) (Except (Failure partition) producer.integrationProcess.State) := by
  if accurate : (integralBound state.1.cells).width < request.tolerance then
    exact .pure (.ok ⟨state.1, RefiningController.History.next state.2 (.reused request accurate)⟩)
  else
    let cached := producer.retainedReadings state.2
    let effective := Producer.effectiveBank state.1 cached
    exact historyRefiningPrepared partition producer state request cached rfl effective rfl
      (fresh cached rfl effective rfl)

/-- Observe a public persistent request from its actual retained history and concrete fresh protocol. -/
@[expose] def historyComputation {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (producer : Producer source) (state : producer.integrationProcess.State) (request : AccuracyRequest)
    (fresh : Protocol (Query partition) (SourcePoint source)
      (Except (InvalidTag partition)
        (Fresh producer (Producer.effectiveBank state.1 (producer.retainedReadings state.2)) request))) :
    Protocol (Query partition) (SourcePoint source) (Except (Failure partition) producer.integrationProcess.State) := by
  if accurate : (integralBound state.1.cells).width < request.tolerance then
    exact .pure (.ok ⟨state.1, RefiningController.History.next state.2 (.reused request accurate)⟩)
  else
    let cached := producer.retainedReadings state.2
    exact (computation partition producer state.1 cached request fresh).map fun returned =>
      returned.map fun step => ⟨step.frontier, RefiningController.History.next state.2 step⟩

/-- The deferred history agrees with the original composed continuation on both branches. -/
theorem historyComputation_eq {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (producer : Producer source) (state : producer.integrationProcess.State) (request : AccuracyRequest)
    (fresh : Protocol (Query partition) (SourcePoint source)
      (Except (InvalidTag partition)
        (Fresh producer (Producer.effectiveBank state.1 (producer.retainedReadings state.2)) request))) :
    historyComputation partition producer state request fresh =
      (computation partition producer state.1 (producer.retainedReadings state.2) request fresh).map
        (fun returned => returned.map fun step => ⟨step.frontier, RefiningController.History.next state.2 step⟩) := by
  unfold historyComputation
  by_cases accurate : (integralBound state.1.cells).width < request.tolerance
  · rw [dite_eq_left accurate]
    unfold computation
    rw [dite_eq_left accurate]
    rfl
  · rw [dite_eq_right accurate]
    rfl

/-- Original execution returns the complete next public source-integration state. -/
theorem historyComputation_original {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (producer : Producer source) (state : producer.integrationProcess.State) (request : AccuracyRequest)
    (fresh : Protocol (Query partition) (SourcePoint source)
      (Except (InvalidTag partition)
        (Fresh producer (Producer.effectiveBank state.1 (producer.retainedReadings state.2)) request)))
    (freshOriginal : (fresh.run (originalReplyAll partition)).value =
      .ok ⟨producer.requestCached (Producer.effectiveBank state.1 (producer.retainedReadings state.2)) request, rfl⟩) :
    ((historyComputation partition producer state request fresh).run (originalReplyAll partition)).value =
      .ok (producer.integrationProcess.request state request.tolerance request.positive) := by
  rw [historyComputation_eq]
  let cached := producer.retainedReadings state.2
  change (((computation partition producer state.1 cached request fresh).map fun returned =>
    returned.map fun step => (⟨step.frontier, RefiningController.History.next state.2 step⟩ :
      producer.integrationProcess.State)).run (originalReplyAll partition)).value = _
  rw [Protocol.map_run_value,
    computation_original partition producer state.1 cached request fresh freshOriginal]
  rfl

/-- Exact replay recovers the complete public source-integration history. -/
theorem historyComputation_replay {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (producer : Producer source) (state : producer.integrationProcess.State) (request : AccuracyRequest)
    (fresh : Protocol (Query partition) (SourcePoint source)
      (Except (InvalidTag partition)
        (Fresh producer (Producer.effectiveBank state.1 (producer.retainedReadings state.2)) request)))
    (freshOriginal : (fresh.run (originalReplyAll partition)).value =
      .ok ⟨producer.requestCached (Producer.effectiveBank state.1 (producer.retainedReadings state.2)) request, rfl⟩) :
    (historyComputation partition producer state request fresh).replayExact
      ((historyComputation partition producer state request fresh).run (originalReplyAll partition)).trace =
        .ok (.ok (producer.integrationProcess.request state request.tolerance request.positive)) := by
  rw [(historyComputation partition producer state request fresh).replayExact_run,
    historyComputation_original partition producer state request fresh freshOriginal]

/-- Replies outside the public request trace preserve the complete next state and ordered trace. -/
theorem historyComputation_payload_erasure {source : Fraction.Rational → Fraction.Rational}
    (partition : Unit.Normalized) (producer : Producer source) (state : producer.integrationProcess.State)
    (request : AccuracyRequest) (fresh : Protocol (Query partition) (SourcePoint source)
      (Except (InvalidTag partition)
        (Fresh producer (Producer.effectiveBank state.1 (producer.retainedReadings state.2)) request)))
    {Payload : Type} (payload : Payload) (outside : Payload → Query partition → SourcePoint source) :
    (historyComputation partition producer state request fresh).run (Boundary.Trace.overlay
      ((historyComputation partition producer state request fresh).run (originalReplyAll partition)).trace
      (outside payload)) =
      (historyComputation partition producer state request fresh).run (originalReplyAll partition) :=
  (historyComputation partition producer state request fresh).annotation_erasure
    (originalReplyAll partition) payload outside

end Purelib.Integration.SourceFrontier.Observation.Continuation

end
