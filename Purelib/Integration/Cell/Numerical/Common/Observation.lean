module
public import Purelib.Data.List.Attach
public import Purelib.Integration.Cell.Numerical.Common
public import Purelib.Computation.Query.Boundary
public import Purelib.Data.List.Map
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Observing cached numerical common refinements

The source, finite point bank, two frontiers and accuracy request are fixed.
Every common child uses one observation of its original point process on both
sides. A sufficient saved state makes no request; otherwise the returned point
retains the actual selected predecessor and supplies the common construction.
-/

public section

namespace Purelib.Integration.NumericalFrontier.Common.Observation

open Purelib.Approximation
open Purelib.Computation.Query
open Purelib.Data.Rat
open Purelib.Integration.Partition

universe u v w x y z

/-- A common-child interval whose left endpoint is the requested rational tag. -/
abbrev Query := {interval : Partition.Interval // interval.Valid}

/-- A point observation certified as the actual cache-selected request for one interval. -/
abbrev Selected {source : Fraction.Rational → BoundProcess} (cached : List (NumericalPoint source))
    (request : AccuracyRequest) (query : Query) :=
  {point : NumericalPoint.Observation source query.val query.val.start request //
    point = NumericalPoint.atStartCached source cached query.val query.property request}

set_option genInjectivity false in
/-- A returned point observation and its original requested interval. -/
structure Reply {source : Fraction.Rational → BoundProcess} (cached : List (NumericalPoint source))
    (request : AccuracyRequest) where
  /-- The valid original common-child interval for the returned observation. -/ query : Query
  /-- The actual selected numerical state, interval and saved predecessor. -/ point : Selected cached request query

constructive_injectivity Reply

set_option genInjectivity false in
/-- A numerical point reply for an interval other than the requested common child. -/
structure Invalid where
  /-- The requested common-child interval. -/ requested : Query
  /-- The returned common-child interval. -/ reported : Query
  /-- The returned interval differs from the requested interval. -/ different : reported ≠ requested

constructive_injectivity Invalid

/-- The original cache-selected point for each displayed common-child interval. -/
@[expose] def originalReply {source : Fraction.Rational → BoundProcess} (cached : List (NumericalPoint source))
    (request : AccuracyRequest) (query : Query) : Reply cached request :=
  ⟨query, ⟨NumericalPoint.atStartCached source cached query.val query.property request, rfl⟩⟩

/-- Validate a returned point against its original requested interval. -/
@[expose] def checkReply {source : Fraction.Rational → BoundProcess} (cached : List (NumericalPoint source))
    (request : AccuracyRequest) (query : Query) (reply : Reply cached request) :
    Except Invalid (Selected cached request query) :=
  if same : reply.query = query then .ok (same ▸ reply.point)
  else .error ⟨query, reply.query, same⟩

/-- Reuse a sufficient saved state or request the original common-child point exactly once. -/
@[expose] def point {source : Fraction.Rational → BoundProcess} (cached : List (NumericalPoint source))
    (request : AccuracyRequest) (query : Query) :
    Protocol Query (Reply cached request) (Except Invalid (Selected cached request query)) :=
  match NumericalPoint.findSufficient cached query.val.start request with
  | some _ => .pure (.ok ⟨NumericalPoint.atStartCached source cached query.val query.property request, rfl⟩)
  | none => (Protocol.query query).map (checkReply cached request query)

/-- Original execution returns the exact point selected from the retained bank. -/
theorem point_original {source : Fraction.Rational → BoundProcess} (cached : List (NumericalPoint source))
    (request : AccuracyRequest) (query : Query) :
    ((point cached request query).run (originalReply cached request)).value =
      .ok ⟨NumericalPoint.atStartCached source cached query.val query.property request, rfl⟩ := by
  unfold point
  cases found : NumericalPoint.findSufficient cached query.val.start request with
  | some retained => rfl
  | none =>
      rw [Protocol.map_run_value]
      change checkReply cached request query (originalReply cached request query) = _
      unfold checkReply
      have same : (originalReply cached request query).query = query := rfl
      rw [dite_eq_left same]
      rfl

/-- A sufficient original state is reused with no displayed point request. -/
theorem point_hit_trace {source : Fraction.Rational → BoundProcess} (cached : List (NumericalPoint source))
    (request : AccuracyRequest) (query : Query)
    (retained : {point : NumericalPoint source // point.point = query.val.start ∧
      point.reading.width < request.tolerance})
    (found : NumericalPoint.findSufficient cached query.val.start request = some retained)
    (oracle : Query → Reply cached request) : ((point cached request query).run oracle).trace = [] := by
  unfold point
  rewrite [found]
  rfl

/-- Forward a needed common point once, retaining both its request trace and the outer forwarding trace. -/
@[expose] def pointWith {source : Fraction.Rational → BoundProcess}
    {OuterQuery : Type u} {OuterReply : Type v} {Error : Type w}
    (cached : List (NumericalPoint source)) (request : AccuracyRequest)
    (forward : Query → Protocol OuterQuery OuterReply (Except Error (Reply cached request))) (query : Query) :
    CheckedRecording OuterQuery OuterReply Query (Reply cached request) Error
      (Except Invalid (Selected cached request query)) :=
  match NumericalPoint.findSufficient cached query.val.start request with
  | some _ => CheckedRecording.pure
      (.ok ⟨NumericalPoint.atStartCached source cached query.val query.property request, rfl⟩)
  | none => CheckedRecording.map (checkReply cached request query) (CheckedRecording.query forward query)

/-- Successful point forwarding retains the complete execution of the corresponding direct observation. -/
theorem pointWith_run {source : Fraction.Rational → BoundProcess}
    {OuterQuery : Type u} {OuterReply : Type v} {Error : Type w}
    (cached : List (NumericalPoint source)) (request : AccuracyRequest)
    (forward : Query → Protocol OuterQuery OuterReply (Except Error (Reply cached request))) (query : Query)
    (outerOracle : OuterQuery → OuterReply) (innerOracle : Query → Reply cached request)
    (agrees : ∀ question, ((forward question).run outerOracle).value = .ok (innerOracle question)) :
    ((pointWith cached request forward query).run outerOracle).value =
      .ok ((point cached request query).run innerOracle) := by
  unfold pointWith point
  cases found : NumericalPoint.findSufficient cached query.val.start request with
  | some retained => rfl
  | none =>
      apply CheckedRecording.map_run_agreement
      rw [CheckedRecording.query_run_value, agrees]
      rfl

/-- An indexed common-child occurrence in the original retained refinement. -/
abbrev Entry {source : Fraction.Rational → BoundProcess} (left right : NumericalFrontier source)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition) :=
  {entry // entry ∈ refinement.entries}

/-- Every original common child is a valid unit interval. -/
theorem entryValid {source : Fraction.Rational → BoundProcess} {left right : NumericalFrontier source}
    (refinement : Unit.Common.CommonRefinement left.partition right.partition) (entry : Entry left right refinement) :
    entry.val.child.Valid := by
  have member : entry.val.child ∈ refinement.partition.intervals := by
    rw [← refinement.children_eq]
    exact (Purelib.Data.List.Map.mem_map).mpr ⟨entry.val, entry.property, rfl⟩
  exact refinement.partition.valid entry.val.child member

/-- The requested child interval retains its original validity certificate. -/
@[expose] def entryQuery {source : Fraction.Rational → BoundProcess} {left right : NumericalFrontier source}
    (refinement : Unit.Common.CommonRefinement left.partition right.partition) (entry : Entry left right refinement) :
    Query := ⟨entry.val.child, entryValid refinement entry⟩

/-- The original common child selects one saved or continued point for both original parent owners. -/
@[expose] def originalChild {source : Fraction.Rational → BoundProcess}
    (cached : List (NumericalPoint source)) (left right : NumericalFrontier source) (request : AccuracyRequest)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition) (entry : Entry left right refinement) :
    CommonReading left right request :=
  readCommonWith left right request entry.val (entryValid refinement entry) entry.val.child.start
    ⟨le_rfl, (entryValid refinement entry).2.1.le⟩
    (cachedPair cached entry.val.child (entryValid refinement entry) entry.val.child.start
      ⟨le_rfl, (entryValid refinement entry).2.1.le⟩ request)

/-- Construct both common-child views from the same returned numerical point observation. -/
@[expose] def returnedChild {source : Fraction.Rational → BoundProcess}
    (cached : List (NumericalPoint source)) (left right : NumericalFrontier source) (request : AccuracyRequest)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition) (entry : Entry left right refinement)
    (selected : Selected cached request (entryQuery refinement entry)) : CommonReading left right request :=
  readCommonFromPair left right request entry.val (entryValid refinement entry) entry.val.child.start
    ⟨le_rfl, (entryValid refinement entry).2.1.le⟩
    (pairFromObservation entry.val.child entry.val.child.start ⟨le_rfl, (entryValid refinement entry).2.1.le⟩
      request selected.val)

/-- Returned point data construct the exact original cached common child. -/
theorem returnedChild_eq {source : Fraction.Rational → BoundProcess}
    (cached : List (NumericalPoint source)) (left right : NumericalFrontier source) (request : AccuracyRequest)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition) (entry : Entry left right refinement)
    (selected : Selected cached request (entryQuery refinement entry)) :
    returnedChild cached left right request refinement entry selected =
      originalChild cached left right request refinement entry := by
  unfold returnedChild originalChild readCommonWith cachedPair
  rw [selected.property]
  rfl

/-- Ordered returned numerical children certified against their original indexed occurrences. -/
abbrev Batch {source : Fraction.Rational → BoundProcess} (cached : List (NumericalPoint source))
    (left right : NumericalFrontier source) (request : AccuracyRequest)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (entries : List (Entry left right refinement)) :=
  {readings : List (CommonReading left right request) //
    readings = entries.map (originalChild cached left right request refinement)}

/-- Prepend an observed common child to the already returned ordered children. -/
@[expose] def prepend {source : Fraction.Rational → BoundProcess} (cached : List (NumericalPoint source))
    (left right : NumericalFrontier source) (request : AccuracyRequest)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition) (entry : Entry left right refinement)
    (remaining : List (Entry left right refinement)) (selected : Selected cached request (entryQuery refinement entry))
    (tail : Batch cached left right request refinement remaining) :
    Batch cached left right request refinement (entry :: remaining) :=
  ⟨returnedChild cached left right request refinement entry selected :: tail.val,
    congrArg₂ List.cons (returnedChild_eq cached left right request refinement entry selected) tail.property⟩

/-- Observe original common-child occurrences through a supplied point procedure.

The list recursion preserves each original occurrence, prepends its returned
point through the common-child constructor and stops on the first failure. -/
@[expose] def batchWithPoint {source : Fraction.Rational → BoundProcess}
    {Error : Type v} {M : Type v → Type u} [Monad M]
    (cached : List (NumericalPoint source)) (left right : NumericalFrontier source) (request : AccuracyRequest)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (observe : (entry : Entry left right refinement) →
      M (Except Error (Selected cached request (entryQuery refinement entry)))) :
    (entries : List (Entry left right refinement)) →
      M (Except Error (Batch cached left right request refinement entries))
  | [] => pure (.ok ⟨[], rfl⟩)
  | entry :: remaining => Bind.bind (observe entry) fun result =>
      match result with
      | .error invalid => pure (.error invalid)
      | .ok selected => Functor.map
          (fun (after : Except Error (Batch cached left right request refinement remaining)) =>
            after.map (prepend cached left right request refinement entry remaining selected))
          (batchWithPoint cached left right request refinement observe remaining)

/-- Matching supplied point executions preserve every value and inner exchange of the common-child batch. -/
theorem batchWithPoint_run {source : Fraction.Rational → BoundProcess}
    {OuterQuery : Type u} {OuterReply : Type v} {InnerQuery : Type w} {InnerReply : Type x}
    {TransportError : Type y} {Error : Type z}
    (cached : List (NumericalPoint source)) (left right : NumericalFrontier source) (request : AccuracyRequest)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (recorded : (entry : Entry left right refinement) →
      CheckedRecording OuterQuery OuterReply InnerQuery InnerReply TransportError
        (Except Error (Selected cached request (entryQuery refinement entry))))
    (direct : (entry : Entry left right refinement) →
      Protocol InnerQuery InnerReply (Except Error (Selected cached request (entryQuery refinement entry))))
    (outerOracle : OuterQuery → OuterReply) (innerOracle : InnerQuery → InnerReply)
    (agrees : ∀ entry, ((recorded entry).run outerOracle).value = .ok ((direct entry).run innerOracle)) :
    ∀ entries : List (Entry left right refinement),
      ((batchWithPoint cached left right request refinement recorded entries).run outerOracle).value =
        .ok ((batchWithPoint cached left right request refinement direct entries).run innerOracle)
  | [] => rfl
  | entry :: remaining => by
      change ((CheckedRecording.bind (recorded entry) (fun result => match result with
        | .error invalid => CheckedRecording.pure (.error invalid)
        | .ok selected => CheckedRecording.map
            (fun (after : Except Error (Batch cached left right request refinement remaining)) =>
              after.map (prepend cached left right request refinement entry remaining selected))
            (batchWithPoint cached left right request refinement recorded remaining))).run outerOracle).value =
        .ok (((direct entry).bind fun result => match result with
          | .error invalid => .pure (.error invalid)
          | .ok selected => (batchWithPoint cached left right request refinement direct remaining).map fun after =>
              after.map (prepend cached left right request refinement entry remaining selected)).run innerOracle)
      apply CheckedRecording.bind_run_agreement _ _ _ _ outerOracle innerOracle (agrees entry)
      cases ((direct entry).run innerOracle).value with
      | error invalid => rfl
      | ok selected =>
          exact CheckedRecording.map_run_agreement _ _ _ outerOracle innerOracle
            (batchWithPoint_run cached left right request refinement recorded direct outerOracle innerOracle
              agrees remaining)

/-- Original supplied point replies return the ordered original common children. -/
theorem batchWithPoint_original {source : Fraction.Rational → BoundProcess}
    {InnerQuery : Type u} {InnerReply : Type v} {Error : Type w}
    (cached : List (NumericalPoint source)) (left right : NumericalFrontier source) (request : AccuracyRequest)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (observe : (entry : Entry left right refinement) →
      Protocol InnerQuery InnerReply (Except Error (Selected cached request (entryQuery refinement entry))))
    (oracle : InnerQuery → InnerReply)
    (agrees : ∀ entry, ((observe entry).run oracle).value =
      .ok (originalReply cached request (entryQuery refinement entry)).point) :
    ∀ entries : List (Entry left right refinement),
      ((batchWithPoint cached left right request refinement observe entries).run oracle).value =
        .ok ⟨entries.map (originalChild cached left right request refinement), rfl⟩
  | [] => rfl
  | entry :: remaining => by
      change (((observe entry).bind fun result => match result with
        | .error invalid => .pure (.error invalid)
        | .ok selected => (batchWithPoint cached left right request refinement observe remaining).map fun after =>
            after.map (prepend cached left right request refinement entry remaining selected)).run oracle).value = _
      rw [Protocol.bind_run_value, agrees]
      rw [Protocol.map_run_value,
        batchWithPoint_original cached left right request refinement observe oracle agrees remaining]
      apply congrArg Except.ok
      apply Subtype.ext
      change returnedChild cached left right request refinement entry _ :: _ = _
      erw [returnedChild_eq]
      rfl

/-- Observe original common-child point states in order, stopping on the first wrong interval. -/
@[expose] def batch {source : Fraction.Rational → BoundProcess} (cached : List (NumericalPoint source))
    (left right : NumericalFrontier source) (request : AccuracyRequest)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition) :
    (entries : List (Entry left right refinement)) → Protocol Query (Reply cached request)
      (Except Invalid (Batch cached left right request refinement entries)) :=
  batchWithPoint cached left right request refinement (fun entry => point cached request (entryQuery refinement entry))

/-- Original execution returns every actual common child in its original order. -/
theorem batch_original {source : Fraction.Rational → BoundProcess} (cached : List (NumericalPoint source))
    (left right : NumericalFrontier source) (request : AccuracyRequest)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (entries : List (Entry left right refinement)) :
    ((batch cached left right request refinement entries).run (originalReply cached request)).value =
      .ok ⟨entries.map (originalChild cached left right request refinement), rfl⟩ :=
  batchWithPoint_original cached left right request refinement _ (originalReply cached request)
    (fun entry => point_original cached request (entryQuery refinement entry)) entries

/-- Forward the ordered common-child observations, stopping at the first transport or interval failure. -/
@[expose] def batchWith {source : Fraction.Rational → BoundProcess}
    {OuterQuery : Type u} {OuterReply : Type v} {Error : Type w}
    (cached : List (NumericalPoint source)) (left right : NumericalFrontier source) (request : AccuracyRequest)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (forward : Query → Protocol OuterQuery OuterReply (Except Error (Reply cached request))) :
    (entries : List (Entry left right refinement)) →
      CheckedRecording OuterQuery OuterReply Query (Reply cached request) Error
        (Except Invalid (Batch cached left right request refinement entries)) :=
  batchWithPoint cached left right request refinement
    (fun entry => pointWith cached request forward (entryQuery refinement entry))

/-- Successful batch forwarding retains the actual direct values and every ordered inner exchange. -/
theorem batchWith_run {source : Fraction.Rational → BoundProcess}
    {OuterQuery : Type u} {OuterReply : Type v} {Error : Type w}
    (cached : List (NumericalPoint source)) (left right : NumericalFrontier source) (request : AccuracyRequest)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (forward : Query → Protocol OuterQuery OuterReply (Except Error (Reply cached request)))
    (outerOracle : OuterQuery → OuterReply) (innerOracle : Query → Reply cached request)
    (agrees : ∀ question, ((forward question).run outerOracle).value = .ok (innerOracle question))
    (entries : List (Entry left right refinement)) :
    ((batchWith cached left right request refinement forward entries).run outerOracle).value =
      .ok ((batch cached left right request refinement entries).run innerOracle) :=
  batchWithPoint_run cached left right request refinement _ _ outerOracle innerOracle
    (fun entry => pointWith_run cached request forward (entryQuery refinement entry) outerOracle innerOracle agrees)
    entries

/-- Assemble the original common refinement from its returned observations without another point request. -/
@[expose] def assemble {source : Fraction.Rational → BoundProcess} (cached : List (NumericalPoint source))
    (left right : NumericalFrontier source) (request : AccuracyRequest)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (returned : Batch cached left right request refinement refinement.entries.attach) :
    CommonReadings left right request := by
  have entries_eq : returned.val.map CommonReading.entry = refinement.entries := by
    rw [returned.property, Purelib.Data.List.Map.map_map]
    change refinement.entries.attach.map Subtype.val = refinement.entries
    exact Purelib.Data.List.attach_map_subtype_val _
  exact ⟨refinement, returned.val, entries_eq⟩

/-- Assembly retains the supplied refinement and the returned ordered readings. -/
theorem assemble_retained {source : Fraction.Rational → BoundProcess} (cached : List (NumericalPoint source))
    (left right : NumericalFrontier source) (request : AccuracyRequest)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (returned : Batch cached left right request refinement refinement.entries.attach) :
    (assemble cached left right request refinement returned).refinement = refinement ∧
      (assemble cached left right request refinement returned).readings = returned.val :=
  ⟨rfl, rfl⟩

/-- Returned point data assemble into the original complete cached common refinement. -/
theorem assemble_eq {source : Fraction.Rational → BoundProcess} (cached : List (NumericalPoint source))
    (left right : NumericalFrontier source) (request : AccuracyRequest)
    (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (same : refinement = Unit.Common.commonRefinement left.partition right.partition)
    (returned : Batch cached left right request refinement refinement.entries.attach) :
    assemble cached left right request refinement returned = commonReadingsCached left right cached request := by
  cases same
  refine CommonReadings.ext _ _ ?_ ?_
  · rfl
  · exact returned.property

/-- A returned common refinement certified as the exact original cached construction. -/
abbrev Certified {source : Fraction.Rational → BoundProcess} (cached : List (NumericalPoint source))
    (left right : NumericalFrontier source) (request : AccuracyRequest) :=
  {common : CommonReadings left right request // common = commonReadingsCached left right cached request}

/-- Assemble the certified original common refinement through a supplied point procedure. -/
@[expose] def certifiedWithPoint {source : Fraction.Rational → BoundProcess}
    {Error : Type v} {M : Type v → Type u} [Monad M]
    (cached : List (NumericalPoint source)) (left right : NumericalFrontier source) (request : AccuracyRequest)
    (observe : (entry : Entry left right (Unit.Common.commonRefinement left.partition right.partition)) →
      M (Except Error (Selected cached request (entryQuery _ entry)))) :
    M (Except Error (Certified cached left right request)) :=
  let refinement := Unit.Common.commonRefinement left.partition right.partition
  Functor.map (fun (returned : Except Error
      (Batch cached left right request refinement refinement.entries.attach)) => returned.map fun children =>
      (⟨assemble cached left right request refinement children,
        assemble_eq cached left right request refinement rfl children⟩ : Certified cached left right request))
    (batchWithPoint cached left right request refinement observe refinement.entries.attach)

/-- Matching point procedures retain the complete certified common execution and its inner trace. -/
theorem certifiedWithPoint_run {source : Fraction.Rational → BoundProcess}
    {OuterQuery : Type u} {OuterReply : Type v} {InnerQuery : Type w} {InnerReply : Type x}
    {TransportError : Type y} {Error : Type z}
    (cached : List (NumericalPoint source)) (left right : NumericalFrontier source) (request : AccuracyRequest)
    (recorded : (entry : Entry left right (Unit.Common.commonRefinement left.partition right.partition)) →
      CheckedRecording OuterQuery OuterReply InnerQuery InnerReply TransportError
        (Except Error (Selected cached request (entryQuery _ entry))))
    (direct : (entry : Entry left right (Unit.Common.commonRefinement left.partition right.partition)) →
      Protocol InnerQuery InnerReply (Except Error (Selected cached request (entryQuery _ entry))))
    (outerOracle : OuterQuery → OuterReply) (innerOracle : InnerQuery → InnerReply)
    (agrees : ∀ entry, ((recorded entry).run outerOracle).value = .ok ((direct entry).run innerOracle)) :
    ((certifiedWithPoint cached left right request recorded).run outerOracle).value =
      .ok ((certifiedWithPoint cached left right request direct).run innerOracle) := by
  unfold certifiedWithPoint
  apply CheckedRecording.map_run_agreement
  exact batchWithPoint_run cached left right request _ recorded direct outerOracle innerOracle agrees _

/-- Original supplied point observations build the exact original certified cached common refinement. -/
theorem certifiedWithPoint_original {source : Fraction.Rational → BoundProcess}
    {InnerQuery : Type u} {InnerReply : Type v} {Error : Type w}
    (cached : List (NumericalPoint source)) (left right : NumericalFrontier source) (request : AccuracyRequest)
    (observe : (entry : Entry left right (Unit.Common.commonRefinement left.partition right.partition)) →
      Protocol InnerQuery InnerReply (Except Error (Selected cached request (entryQuery _ entry))))
    (oracle : InnerQuery → InnerReply)
    (agrees : ∀ entry, ((observe entry).run oracle).value =
      .ok (originalReply cached request (entryQuery _ entry)).point) :
    ((certifiedWithPoint cached left right request observe).run oracle).value =
      .ok ⟨commonReadingsCached left right cached request, rfl⟩ := by
  unfold certifiedWithPoint
  dsimp only
  change ((Protocol.map _ (batchWithPoint cached left right request _ observe _)).run oracle).value = _
  rw [Protocol.map_run_value, batchWithPoint_original cached left right request _ observe oracle agrees]
  apply congrArg Except.ok
  apply Subtype.ext
  exact assemble_eq cached left right request _ rfl _

/-- Construct the original certified common refinement from returned numerical observations. -/
@[expose] def certifiedComputation {source : Fraction.Rational → BoundProcess}
    (cached : List (NumericalPoint source)) (left right : NumericalFrontier source) (request : AccuracyRequest) :
    Protocol Query (Reply cached request) (Except Invalid (Certified cached left right request)) :=
  certifiedWithPoint cached left right request (fun entry => point cached request (entryQuery _ entry))

/-- Forward all common-point requests while retaining the certified result and its complete direct execution. -/
@[expose] def certifiedComputationWith {source : Fraction.Rational → BoundProcess}
    {OuterQuery : Type u} {OuterReply : Type v} {Error : Type w}
    (cached : List (NumericalPoint source)) (left right : NumericalFrontier source) (request : AccuracyRequest)
    (forward : Query → Protocol OuterQuery OuterReply (Except Error (Reply cached request))) :
    CheckedRecording OuterQuery OuterReply Query (Reply cached request) Error
      (Except Invalid (Certified cached left right request)) :=
  certifiedWithPoint cached left right request (fun entry => pointWith cached request forward (entryQuery _ entry))

/-- Successful forwarding retains the complete certified common execution, including its inner request trace. -/
theorem certifiedComputationWith_run {source : Fraction.Rational → BoundProcess}
    {OuterQuery : Type u} {OuterReply : Type v} {Error : Type w}
    (cached : List (NumericalPoint source)) (left right : NumericalFrontier source) (request : AccuracyRequest)
    (forward : Query → Protocol OuterQuery OuterReply (Except Error (Reply cached request)))
    (outerOracle : OuterQuery → OuterReply) (innerOracle : Query → Reply cached request)
    (agrees : ∀ question, ((forward question).run outerOracle).value = .ok (innerOracle question)) :
    ((certifiedComputationWith cached left right request forward).run outerOracle).value =
      .ok ((certifiedComputation cached left right request).run innerOracle) :=
  certifiedWithPoint_run cached left right request _ _ outerOracle innerOracle
    (fun entry => pointWith_run cached request forward (entryQuery _ entry) outerOracle innerOracle agrees)

/-- Original point replies return the complete certified cached common refinement. -/
theorem certified_original {source : Fraction.Rational → BoundProcess} (cached : List (NumericalPoint source))
    (left right : NumericalFrontier source) (request : AccuracyRequest) :
    ((certifiedComputation cached left right request).run (originalReply cached request)).value =
      .ok ⟨commonReadingsCached left right cached request, rfl⟩ :=
  certifiedWithPoint_original cached left right request _ (originalReply cached request)
    (fun entry => point_original cached request (entryQuery _ entry))

/-- Observe the original cached common refinement, retaining its actual source-process states. -/
@[expose] def computation {source : Fraction.Rational → BoundProcess} (cached : List (NumericalPoint source))
    (left right : NumericalFrontier source) (request : AccuracyRequest) :
    Protocol Query (Reply cached request) (Except Invalid (CommonReadings left right request)) :=
  let refinement := Unit.Common.commonRefinement left.partition right.partition
  (batch cached left right request refinement refinement.entries.attach).map fun returned =>
    returned.map (assemble cached left right request refinement)

/-- Original execution returns the complete actual cached common refinement. -/
theorem computation_original {source : Fraction.Rational → BoundProcess} (cached : List (NumericalPoint source))
    (left right : NumericalFrontier source) (request : AccuracyRequest) :
    ((computation cached left right request).run (originalReply cached request)).value =
      .ok (commonReadingsCached left right cached request) := by
  unfold computation
  rw [Protocol.map_run_value, batch_original]
  apply congrArg Except.ok
  exact assemble_eq cached left right request _ rfl _

/-- Exact replay returns the original common refinement without point-process requests. -/
theorem computation_replay {source : Fraction.Rational → BoundProcess} (cached : List (NumericalPoint source))
    (left right : NumericalFrontier source) (request : AccuracyRequest) :
    (computation cached left right request).replayExact
      ((computation cached left right request).run (originalReply cached request)).trace =
        .ok (.ok (commonReadingsCached left right cached request)) := by
  rw [(computation cached left right request).replayExact_run, computation_original]

/-- Replies outside the actual common-point trace preserve its complete returned result and ordered trace. -/
theorem payload_erasure {source : Fraction.Rational → BoundProcess} (cached : List (NumericalPoint source))
    (left right : NumericalFrontier source) (request : AccuracyRequest)
    {Payload : Type} (payload : Payload) (outside : Payload → Query → Reply cached request) :
    (computation cached left right request).run (Boundary.Trace.overlay
      ((computation cached left right request).run (originalReply cached request)).trace (outside payload)) =
      (computation cached left right request).run (originalReply cached request) :=
  (computation cached left right request).annotation_erasure (originalReply cached request) payload outside

end Purelib.Integration.NumericalFrontier.Common.Observation

end
