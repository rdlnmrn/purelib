module
public import Purelib.Data.List.Attach
public import Purelib.Integration.Cell.Source.Continuous.Observation
public import Purelib.Integration.Cell.Source.Continuous.Producer
public import Purelib.Data.List.Map
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Observing persistent continuous exact-source requests

The original request, saved frontier and point bank are fixed inputs. A
continuation exposes missing source readings for the fresh mesh and common
refinement, retaining every returned point in the construction that consumes
it. Source laws and the finite modulus preparation remain fixed inputs.
-/

public section

namespace Purelib.Integration.SourceFrontier.Continuous.Observation.Continuation

open Purelib.Approximation
open Purelib.Computation.Query
open Purelib.Data.Rat
open Purelib.Integration.Partition

universe u

/-- A fresh-mesh occurrence or one rational common-refinement tag. -/
abbrev Query {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) := Sum (Entry prepared) Fraction.Rational

set_option genInjectivity false in
/-- An invalid exact source reply at one of the two displayed request boundaries. -/
inductive Failure {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) where
  /-- A fresh-mesh reply has a tag different from its original interval start. -/ | source
      (invalid : InvalidTag prepared)
  /-- A common-point reply has a tag different from the requested rational tag. -/ | common
      (requested reported : Fraction.Rational) (different : reported ≠ requested)

constructive_injectivity Failure

/-- Read the original source at any displayed rational tag. -/
@[expose] def originalPoint (source : Fraction.Rational → Fraction.Rational) (point : Fraction.Rational) :
    SourcePoint source :=
  SourcePoint.observe source ⟨point, point⟩ point le_rfl le_rfl

/-- Run the original source at either the fresh-mesh or common-point boundary. -/
@[expose] def originalReplyAll {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} (prepared : Preparation modulus) : Query prepared → SourcePoint source
  | .inl entry => originalReply prepared entry
  | .inr point => originalPoint source point

/-- Read a common tag through the supplied finite effect, reusing its original saved bank first. -/
@[expose] def commonPointWithQuery {M : Type → Type u} [Monad M]
    {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (query : Query prepared → M (SourcePoint source)) (point : Fraction.Rational) :
    M (Except (Failure prepared) {retained : SourcePoint source // retained.point = point}) :=
  match SourcePoint.findCached cached point with
  | some retained => pure (.ok retained)
  | none => (fun reply => if same : reply.point = point then .ok ⟨reply, same⟩
      else .error (.common point reply.point same)) <$> query (.inr point)

/-- Read one common rational tag from the saved bank or from one displayed source request. -/
@[expose] def commonPoint {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (point : Fraction.Rational) : Protocol (Query prepared) (SourcePoint source)
      (Except (Failure prepared) {retained : SourcePoint source // retained.point = point}) :=
  commonPointWithQuery prepared cached Protocol.query point

/-- Matching forwarded replies preserve the complete common-point execution and its tag failure. -/
theorem commonPointWithQuery_run {OuterQuestion OuterReply Transport : Type}
    {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (forward : Query prepared → Protocol OuterQuestion OuterReply (Except Transport (SourcePoint source)))
    (outer : OuterQuestion → OuterReply) (inner : Query prepared → SourcePoint source)
    (agrees : ∀ question, ((forward question).run outer).value = .ok (inner question))
    (point : Fraction.Rational) :
    ((commonPointWithQuery prepared cached (CheckedRecording.query forward) point).run outer).value =
      .ok ((commonPoint prepared cached point).run inner) := by
  unfold commonPoint commonPointWithQuery
  cases found : SourcePoint.findCached cached point with
  | some retained => rfl
  | none =>
      apply CheckedRecording.map_run_agreement
      rw [CheckedRecording.query_run_value, agrees]
      rfl

/-- The point selected by the original source and saved bank at a common tag. -/
@[expose] def originalCommonPoint {source : Fraction.Rational → Fraction.Rational}
    (cached : List (SourcePoint source)) (point : Fraction.Rational) :
    {retained : SourcePoint source // retained.point = point} :=
  match SourcePoint.findCached cached point with
  | some retained => retained
  | none => ⟨originalPoint source point, rfl⟩

/-- The common-point program returns the actual bank hit or original source reply. -/
theorem commonPoint_original {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (point : Fraction.Rational) :
    ((commonPoint prepared cached point).run (originalReplyAll prepared)).value =
      .ok (originalCommonPoint cached point) := by
  unfold commonPoint commonPointWithQuery originalCommonPoint
  cases found : SourcePoint.findCached cached point with
  | some retained => rfl
  | none =>
      simp only [Functor.map]
      rw [Protocol.map_run_value]
      have same : (originalPoint source point).point = point := rfl
      change (if same : (originalPoint source point).point = point then
        (Except.ok (⟨originalPoint source point, same⟩ : {p : SourcePoint source // p.point = point}) :
          Except (Failure prepared) _) else Except.error (Failure.common point _ same)) = _
      rw [dite_eq_left same]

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

/-- Traverse the original common-child occurrences through a supplied checked point effect. -/
@[expose] def commonBatchWithPoint {M : Type → Type u} [Monad M]
    {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus)
    (point : (tag : Fraction.Rational) → M
      (Except (Failure prepared) {retained : SourcePoint source // retained.point = tag}))
    (left right : SourceFrontier source) (refinement : Unit.Common.CommonRefinement left.partition right.partition) :
    (entries : List (CommonEntry left right refinement)) →
      M (Except (Failure prepared) (CommonBatch left right refinement entries))
  | [] => pure (.ok ⟨[], rfl⟩)
  | entry :: remaining => do
      let result ← point entry.val.child.start
      match result with
      | .error invalid => pure (.error invalid)
      | .ok selected =>
          (fun after => after.map (prependCommon left right refinement entry remaining selected)) <$>
            commonBatchWithPoint prepared point left right refinement remaining

/-- Observe each common child using its actual retained or returned source point. -/
@[expose] def commonBatch {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (left right : SourceFrontier source) (refinement : Unit.Common.CommonRefinement left.partition right.partition)
    (entries : List (CommonEntry left right refinement)) : Protocol (Query prepared) (SourcePoint source)
      (Except (Failure prepared) (CommonBatch left right refinement entries)) :=
  commonBatchWithPoint prepared (commonPoint prepared cached) left right refinement entries

/-- Point execution agreement preserves all returned common children and both trace prefixes. -/
theorem commonBatchWithPoint_run {OuterQuestion OuterReply Transport : Type}
    {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus)
    (recorded : (tag : Fraction.Rational) → CheckedRecording OuterQuestion OuterReply
      (Query prepared) (SourcePoint source) Transport
        (Except (Failure prepared) {retained : SourcePoint source // retained.point = tag}))
    (direct : (tag : Fraction.Rational) → Protocol (Query prepared) (SourcePoint source)
      (Except (Failure prepared) {retained : SourcePoint source // retained.point = tag}))
    (outer : OuterQuestion → OuterReply) (inner : Query prepared → SourcePoint source)
    (agrees : ∀ tag, ((recorded tag).run outer).value = .ok ((direct tag).run inner))
    (left right : SourceFrontier source) (refinement : Unit.Common.CommonRefinement left.partition right.partition) :
    ∀ entries, ((commonBatchWithPoint prepared recorded left right refinement entries).run outer).value =
      .ok ((commonBatchWithPoint prepared direct left right refinement entries).run inner)
  | [] => rfl
  | entry :: remaining => by
      change ((CheckedRecording.bind (recorded entry.val.child.start) (fun result => match result with
        | .error invalid => CheckedRecording.pure (.error invalid)
        | .ok selected => CheckedRecording.map
            (fun after => after.map (prependCommon left right refinement entry remaining selected))
            (commonBatchWithPoint prepared recorded left right refinement remaining))).run outer).value =
        .ok ((Protocol.bind (direct entry.val.child.start) (fun result => match result with
          | .error invalid => Protocol.pure (.error invalid)
          | .ok selected => Protocol.map
              (fun after => after.map (prependCommon left right refinement entry remaining selected))
              (commonBatchWithPoint prepared direct left right refinement remaining))).run inner)
      apply CheckedRecording.bind_run_agreement _ _ _ _ outer inner (agrees entry.val.child.start)
      cases ((direct entry.val.child.start).run inner).value with
      | error invalid => rfl
      | ok selected =>
          exact CheckedRecording.map_run_agreement _ _ _ outer inner
            (commonBatchWithPoint_run prepared recorded direct outer inner agrees left right refinement remaining)

/-- Original-source common-point execution returns all original children in their indexed order. -/
theorem commonBatch_original {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (left right : SourceFrontier source) (refinement : Unit.Common.CommonRefinement left.partition right.partition) :
    ∀ entries : List (CommonEntry left right refinement),
      ((commonBatch prepared cached left right refinement entries).run (originalReplyAll prepared)).value =
        .ok ⟨entries.map (originalCommon left right refinement), rfl⟩
  | [] => rfl
  | entry :: remaining => by
      change ((Protocol.bind (commonPoint prepared cached entry.val.child.start) (fun result =>
        match result with
        | .error invalid => Protocol.pure (.error invalid)
        | .ok point => Protocol.map
            (fun after => after.map (prependCommon left right refinement entry remaining point))
            (commonBatch prepared cached left right refinement remaining))).run
          (originalReplyAll prepared)).value = _
      rw [Protocol.bind_run_value, commonPoint_original]
      rw [Protocol.map_run_value,
        commonBatch_original prepared cached left right refinement remaining]
      apply congrArg Except.ok
      apply Subtype.ext
      change returnedCommon left right refinement entry (originalCommonPoint cached entry.val.child.start) :: _ = _
      rewrite [returnedCommon_eq]
      rfl

/-- Traverse retained common children with a callback that records its actual requests.

The supplied bank is checked before each request. A callback failure or an
invalid returned tag stops the traversal while retaining the exchanges already
made, including the exchange that produced a semantic failure. -/
@[expose] def commonBatchRecordedUsing {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source}
    {OuterQuery OuterReply InnerQuery InnerReply Error SourceError StageQuery StageReply : Type}
    (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (forward : Fraction.Rational → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error
      (Except SourceError (Basic.Execution StageQuery StageReply (SourcePoint source))))
    (left right : SourceFrontier source) (refinement : Unit.Common.CommonRefinement left.partition right.partition) :
    (entries : List (CommonEntry left right refinement)) →
      CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error
        (Except SourceError (Basic.Execution StageQuery StageReply
          (Except (Failure prepared) (CommonBatch left right refinement entries))))
  | [] => CheckedRecording.pure (.ok ⟨.ok ⟨[], rfl⟩, []⟩)
  | entry :: remaining =>
      let point := entry.val.child.start
      let resume (retained : {p : SourcePoint source // p.point = point})
          (trace : Basic.Trace StageQuery StageReply) :=
        CheckedRecording.map (fun after => after.map fun execution =>
          ⟨execution.value.map (prependCommon left right refinement entry remaining retained),
            trace ++ execution.trace⟩)
          (commonBatchRecordedUsing prepared cached forward left right refinement remaining)
      match SourcePoint.findCached cached point with
      | some retained => resume retained []
      | none => CheckedRecording.bind (forward point) fun returned => match returned with
        | .error failure => CheckedRecording.pure (.error failure)
        | .ok execution =>
            if same : execution.value.point = point then
              resume ⟨execution.value, same⟩ execution.trace
            else CheckedRecording.pure
              (.ok ⟨.error (.common point execution.value.point same), execution.trace⟩)

/-- Original replies produce the indexed original common children with their actual traces. -/
theorem commonBatchRecordedUsing_original {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source}
    {OuterQuery OuterReply InnerQuery InnerReply Error SourceError StageQuery StageReply : Type}
    (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (forward : Fraction.Rational → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error
      (Except SourceError (Basic.Execution StageQuery StageReply (SourcePoint source))))
    (oracle : OuterQuery → OuterReply)
    (answers : ∀ point, SourcePoint.findCached cached point = none → ∃ innerTrace stageTrace,
      ((forward point).run oracle).value = .ok ⟨.ok ⟨originalPoint source point, stageTrace⟩, innerTrace⟩)
    (left right : SourceFrontier source) (refinement : Unit.Common.CommonRefinement left.partition right.partition) :
    ∀ entries : List (CommonEntry left right refinement), ∃ innerTrace stageTrace,
      ((commonBatchRecordedUsing prepared cached forward left right refinement entries).run oracle).value =
        .ok ⟨.ok ⟨.ok ⟨entries.map (originalCommon left right refinement), rfl⟩, stageTrace⟩, innerTrace⟩
  | [] => ⟨[], [], rfl⟩
  | entry :: remaining => by
      obtain ⟨tailInner, tailStage, tail⟩ :=
        commonBatchRecordedUsing_original prepared cached forward oracle answers left right refinement remaining
      cases found : SourcePoint.findCached cached entry.val.child.start with
      | some retained =>
          refine ⟨tailInner, tailStage, ?_⟩
          rewrite [commonBatchRecordedUsing]
          dsimp only
          rw [found, CheckedRecording.map_run_value, tail]
          dsimp only [Except.map, List.nil_append]
          congr 3
          apply congrArg (fun children : CommonBatch left right refinement (entry :: remaining) =>
            (⟨.ok children, tailStage⟩ : Basic.Execution StageQuery StageReply
              (Except (Failure prepared) (CommonBatch left right refinement (entry :: remaining)))))
          apply Subtype.ext
          simp only [prependCommon]
          rw [returnedCommon_eq]
          rfl
      | none =>
          obtain ⟨firstInner, firstStage, first⟩ := answers entry.val.child.start found
          refine ⟨firstInner ++ tailInner, firstStage ++ tailStage, ?_⟩
          rewrite [commonBatchRecordedUsing]
          dsimp only
          rw [found, CheckedRecording.bind_run_success _ _ _ _ first]
          dsimp only
          have same : (originalPoint source entry.val.child.start).point = entry.val.child.start := rfl
          rw [dite_eq_left same, CheckedRecording.map_run_value, tail]
          dsimp only [Except.map]
          congr 3
          apply congrArg (fun children : CommonBatch left right refinement (entry :: remaining) =>
            (⟨.ok children, firstStage ++ tailStage⟩ : Basic.Execution StageQuery StageReply
              (Except (Failure prepared) (CommonBatch left right refinement (entry :: remaining)))))
          apply Subtype.ext
          simp only [prependCommon]
          rw [returnedCommon_eq]
          rfl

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
    {modulus : Rational.Uniform.Modulus source} (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (left right : SourceFrontier source) :
    Protocol (Query prepared) (SourcePoint source) (Except (Failure prepared) (CertifiedCommon left right)) :=
  let refinement := Unit.Common.commonRefinement left.partition right.partition
  (commonBatch prepared cached left right refinement refinement.entries.attach).map fun returned =>
    returned.map fun batch => ⟨assembleCommon left right batch, assembleCommon_eq left right batch⟩

/-- Original-source common execution returns the exact original indexed common refinement. -/
theorem certifiedCommon_original {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (left right : SourceFrontier source) :
    ((certifiedCommon prepared cached left right).run (originalReplyAll prepared)).value =
      .ok ⟨commonReadings left right, rfl⟩ := by
  unfold certifiedCommon
  rw [Protocol.map_run_value, commonBatch_original]
  apply congrArg Except.ok
  apply Subtype.ext
  exact assembleCommon_eq left right _

/-- Display one original fresh-mesh request within the composed continuation boundary. -/
@[expose] def freshHandler {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) (entry : Entry prepared) :
    Protocol (Query prepared) (SourcePoint source) (Except Empty (SourcePoint source)) :=
  (Protocol.query (.inl entry)).map Except.ok

/-- Construct a fresh certified result through the supplied source-query effect.

The retained preparation fixes the original entries. The returned cells and
points are consumed directly by the original result assembler. -/
@[expose] def freshWithQuery {M : Type → Type u} [Monad M]
    {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (cached : List (SourcePoint source)) (request : AccuracyRequest)
    (prepared : Preparation modulus) (same : prepared = Preparation.prepare modulus request)
    (query : Entry prepared → M (SourcePoint source)) :
    M (Except (InvalidTag prepared) (CertifiedResult modulus cached request)) :=
  (fun returned => returned.map fun cells =>
    ⟨resultFromCells prepared cached cells, by
      cases same
      exact resultFromCells_eq_build modulus cached request cells⟩) <$>
    cellsWithPoint prepared cached (pointWithQuery prepared cached query) prepared.partition.intervals.attach

/-- Matching forwarded replies preserve the whole fresh execution and its first invalid-tag prefix. -/
theorem freshWithQuery_run {OuterQuestion OuterReply Transport : Type}
    {InnerQuestion InnerReply : Type} {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (cached : List (SourcePoint source)) (request : AccuracyRequest)
    (prepared : Preparation modulus) (same : prepared = Preparation.prepare modulus request)
    (recorded : Entry prepared → CheckedRecording OuterQuestion OuterReply InnerQuestion InnerReply Transport
      (SourcePoint source))
    (direct : Entry prepared → Protocol InnerQuestion InnerReply (SourcePoint source))
    (outer : OuterQuestion → OuterReply) (inner : InnerQuestion → InnerReply)
    (agrees : ∀ entry, ((recorded entry).run outer).value = .ok ((direct entry).run inner)) :
    ((freshWithQuery modulus cached request prepared same recorded).run outer).value =
      .ok ((freshWithQuery modulus cached request prepared same direct).run inner) := by
  unfold freshWithQuery
  apply CheckedRecording.map_run_agreement
  apply cellsWithPoint_run
  intro entry
  unfold pointWithQuery
  cases found : SourcePoint.findCached cached entry.val.start with
  | some retained => rfl
  | none => exact CheckedRecording.map_run_agreement _ _ _ outer inner (agrees entry)

/-- Original fresh requests return the same cache-selected certified result. -/
theorem freshWithQuery_original {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (cached : List (SourcePoint source)) (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    ((freshWithQuery modulus cached request prepared rfl
      (fun entry => Protocol.query (.inl entry : Query prepared))).run (originalReplyAll prepared)).value =
      .ok ⟨buildCached modulus cached request, rfl⟩ := by
  let prepared := Preparation.prepare modulus request
  let query : Entry prepared → Protocol (Query prepared) (SourcePoint source) (SourcePoint source) :=
    fun entry => Protocol.query (.inl entry)
  have points : ∀ entry, ((pointWithQuery prepared cached query entry).run (originalReplyAll prepared)).value =
      .ok (⟨SourcePoint.atStartCached source cached entry.val
        (prepared.partition.valid entry.val entry.property), rfl⟩ : CachedPoint prepared cached entry) := by
    intro entry
    unfold pointWithQuery
    cases found : SourcePoint.findCached cached entry.val.start with
    | some retained =>
        apply congrArg Except.ok
        apply Subtype.ext
        exact acquired_eq_cached prepared cached entry retained.val retained.property
    | none =>
        dsimp only
        change ((Protocol.map (checkPoint prepared cached entry) (query entry)).run
          (originalReplyAll prepared)).value = _
        rw [Protocol.map_run_value]
        have same : (originalReply prepared entry).point = entry.val.start := rfl
        change checkPoint prepared cached entry (originalReply prepared entry) = _
        rw [checkPoint, dite_eq_left same]
        apply congrArg Except.ok
        apply Subtype.ext
        exact acquired_eq_cached prepared cached entry (originalReply prepared entry) same
  have cells : ∀ entries, ((cellsWithPoint prepared cached (pointWithQuery prepared cached query) entries).run
      (originalReplyAll prepared)).value =
      .ok (⟨entries.map (SourceFrontier.rangeCellCached source cached prepared.partition
        (readingRange prepared.variation prepared.variationPositive.le)), rfl⟩ :
          CachedCells prepared cached entries) := by
    intro entries
    induction entries with
    | nil => rfl
    | cons entry remaining ih =>
        simp only [cellsWithPoint, Bind.bind, Pure.pure, Functor.map]
        rw [Protocol.bind_run_value, points, Protocol.map_run_value, ih]
        apply congrArg Except.ok
        apply Subtype.ext
        rfl
  unfold freshWithQuery
  change ((Protocol.map _ (cellsWithPoint prepared cached (pointWithQuery prepared cached query)
    prepared.partition.intervals.attach)).run (originalReplyAll prepared)).value = _
  rw [Protocol.map_run_value, cells]
  apply congrArg Except.ok
  apply Subtype.ext
  exact resultFromCells_eq_build modulus cached request _

/-- Compose a fresh result and displayed source requests using one retained preparation. -/
@[expose] def freshProgramPrepared {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (cached : List (SourcePoint source)) (request : AccuracyRequest)
    (prepared : Preparation modulus) (same : prepared = Preparation.prepare modulus request) :
    Protocol (Query prepared) (SourcePoint source) (Except Empty
      (Basic.Execution (Entry prepared) (SourcePoint source) (Except (InvalidTag prepared)
        (CertifiedResult modulus cached request)))) :=
  certifiedResultRecordedPreparedWith modulus cached request prepared same (freshHandler prepared)

/-- Compose the actual cache-aware fresh result with its displayed rational source requests. -/
@[expose] def freshProgram {source : Fraction.Rational → Fraction.Rational} (modulus : Rational.Uniform.Modulus source)
    (cached : List (SourcePoint source)) (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    Protocol (Query prepared) (SourcePoint source) (Except Empty
      (Basic.Execution (Entry prepared) (SourcePoint source) (Except (InvalidTag prepared)
        (CertifiedResult modulus cached request)))) :=
  freshProgramPrepared modulus cached request (Preparation.prepare modulus request) rfl

/-- Fresh composition retains the complete original execution and its ordered outer source trace. -/
theorem freshProgram_original {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source)
    (cached : List (SourcePoint source)) (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    ((freshProgram modulus cached request).run (originalReplyAll prepared)).value =
      .ok ((certifiedResultComputation modulus cached request).run (originalReply prepared)) := by
  let prepared := Preparation.prepare modulus request
  change ((freshProgram modulus cached request).run (originalReplyAll prepared)).value = _
  unfold freshProgram freshProgramPrepared
  apply certifiedResultRecordedPreparedWith_run
  intro entry
  unfold freshHandler
  rw [Protocol.map_run_value]
  rfl

/-- Direct fresh requests and their recorded expansion return the same result and ordered outer exchanges.

The inner recording keeps the original prepared-entry domain. The direct
view displays those exact entries at the fresh side of the continuation
boundary, including any invalid reply and the prefix at which it stops. -/
theorem freshProgramPrepared_correspondence {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (cached : List (SourcePoint source)) (request : AccuracyRequest)
    (prepared : Preparation modulus) (same : prepared = Preparation.prepare modulus request)
    (oracle : Query prepared → SourcePoint source) :
    (((freshProgramPrepared modulus cached request prepared same).run oracle).value.map Basic.Execution.value =
        .ok ((freshWithQuery modulus cached request prepared same
          (fun entry => Protocol.query (.inl entry : Query prepared))).run oracle).value) ∧
      ((freshProgramPrepared modulus cached request prepared same).run oracle).trace =
        ((freshWithQuery modulus cached request prepared same
          (fun entry => Protocol.query (.inl entry : Query prepared))).run oracle).trace := by
  let inner : Entry prepared → SourcePoint source := fun entry => oracle (.inl entry)
  let translate : Basic.Exchange (Entry prepared) (SourcePoint source) →
      Basic.Exchange (Query prepared) (SourcePoint source) :=
    fun exchange => ⟨.inl exchange.query, exchange.reply⟩
  let directPoint := pointWithQuery prepared cached
    (fun entry => Protocol.query (.inl entry : Query prepared))
  have values : ∀ entry, ((directPoint entry).run oracle).value =
      ((cachedPoint prepared cached entry).run inner).value := by
    intro entry
    unfold directPoint cachedPoint pointWithQuery
    cases found : SourcePoint.findCached cached entry.val.start with
    | some retained => rfl
    | none => rfl
  have traces : ∀ entry, ((directPoint entry).run oracle).trace =
      ((cachedPoint prepared cached entry).run inner).trace.map translate := by
    intro entry
    unfold directPoint cachedPoint pointWithQuery
    cases found : SourcePoint.findCached cached entry.val.start with
    | some retained => rfl
    | none => rfl
  obtain ⟨cellValues, cellTraces⟩ := cellsWithPoint_correspondence prepared cached directPoint
    (cachedPoint prepared cached) oracle inner translate values traces prepared.partition.intervals.attach
  have freshValues :
      ((freshWithQuery modulus cached request prepared same
        (fun entry => Protocol.query (.inl entry : Query prepared))).run oracle).value =
        ((certifiedResultPrepared modulus cached request prepared same).run inner).value := by
    unfold freshWithQuery certifiedResultPrepared certifiedCells
    simp only [Functor.map, Protocol.map_run_value]
    rw [cellValues]
  have freshTraces :
      ((freshWithQuery modulus cached request prepared same
        (fun entry => Protocol.query (.inl entry : Query prepared))).run oracle).trace =
        ((certifiedResultPrepared modulus cached request prepared same).run inner).trace.map translate := by
    unfold freshWithQuery certifiedResultPrepared certifiedCells
    simp only [Functor.map, Protocol.map_run_trace]
    exact cellTraces
  have forwarded : ∀ entry, ((freshHandler prepared entry).run oracle).value = .ok (inner entry) := by
    intro entry
    rfl
  have recordedValues :
      ((freshProgramPrepared modulus cached request prepared same).run oracle).value =
        .ok ((certifiedResultPrepared modulus cached request prepared same).run inner) :=
    certifiedResultRecordedPreparedWith_run modulus cached request prepared same
      (freshHandler prepared) oracle inner forwarded
  have pointTraces : ∀ entry,
      ((cachedPointRecordedWith prepared cached (freshHandler prepared) entry).run oracle).trace =
        ((cachedPoint prepared cached entry).run inner).trace.map translate := by
    intro entry
    unfold cachedPointRecordedWith cachedPoint pointWithQuery
    cases found : SourcePoint.findCached cached entry.val.start with
    | some retained => rfl
    | none => rfl
  have recordedTraces :
      ((freshProgramPrepared modulus cached request prepared same).run oracle).trace =
        ((certifiedResultPrepared modulus cached request prepared same).run inner).trace.map translate := by
    unfold freshProgramPrepared certifiedResultRecordedPreparedWith certifiedCellsRecordedWith
      certifiedResultPrepared certifiedCells
    rw [CheckedRecording.map_run_trace, Protocol.map_run_trace]
    exact cellsWithPoint_run_trace prepared cached (cachedPointRecordedWith prepared cached (freshHandler prepared))
      (cachedPoint prepared cached) oracle inner translate
      (cachedPointRecordedWith_run prepared cached (freshHandler prepared) oracle inner forwarded)
      pointTraces prepared.partition.intervals.attach
  constructor
  · rw [recordedValues]
    change Except.ok ((certifiedResultPrepared modulus cached request prepared same).run inner).value = _
    rw [freshValues]
  · exact recordedTraces.trans freshTraces.symm

/-- Assemble one actual refined continuation from the returned producer result and common observations. -/
@[expose] def fromCertified {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (previous : SourceFrontier source) (cached : List (SourcePoint source))
    (request : AccuracyRequest) (fresh : CertifiedResult modulus (Producer.effectiveBank previous cached) request)
    (common : CertifiedCommon previous fresh.val.frontier) :
    Producer.Continuation (producer modulus) previous := by
  have split : IntegrationFrontierRefines common.val.intersection.cells previous.cells := by
    rw [common.property]
    exact CommonReadings.commonReadings_intersection_refines previous fresh.val.frontier
  exact .refined request cached fresh.val fresh.property common.val split

/-- The assembled continuation is the exact result of the original cache-aware producer request. -/
theorem fromCertified_eq_advance {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (previous : SourceFrontier source) (cached : List (SourcePoint source))
    (request : AccuracyRequest) (fresh : CertifiedResult modulus (Producer.effectiveBank previous cached) request)
    (common : CertifiedCommon previous fresh.val.frontier)
    (notAccurate : ¬ (integralBound previous.cells).width < request.tolerance) :
    fromCertified modulus previous cached request fresh common =
      (producer modulus).advanceCached cached previous request := by
  cases fresh with
  | mk fresh fresh_eq =>
    cases fresh_eq
    cases common with
    | mk common common_eq =>
      let fresh := buildCached modulus (Producer.effectiveBank previous cached) request
      let available := fresh.frontier.cells.map (fun cell => cell.item) ++
        previous.cells.map (fun cell => cell.item) ++ Producer.effectiveBank previous cached
      have same : common = commonReadingsCached previous fresh.frontier available :=
        common_eq.trans (commonReadingsCached_eq previous fresh.frontier available).symm
      cases same
      unfold fromCertified Producer.advanceCached Producer.advanceWithBank
      rw [dite_eq_right notAccurate]
      rfl

/-- A returned continuation certified against the original cache-aware producer request. -/
abbrev CertifiedStep {source : Fraction.Rational → Fraction.Rational} (modulus : Rational.Uniform.Modulus source)
    (previous : SourceFrontier source) (cached : List (SourcePoint source)) (request : AccuracyRequest) :=
  {step : Producer.Continuation (producer modulus) previous //
    step = (producer modulus).advanceCached cached previous request}

/-- Construct the saved continuation from finite recorded source occurrences.

The saved frontier and bank determine all cache hits. On refinement, fresh
cells and common children retain the callback's ordered traces, and the first
source, tag or callback failure stops the construction. -/
@[expose] def certifiedRecordedUsing {source : Fraction.Rational → Fraction.Rational}
    {OuterQuery OuterReply InnerQuery InnerReply Error SourceError StageQuery StageReply : Type}
    (modulus : Rational.Uniform.Modulus source) (previous : SourceFrontier source)
    (cached : List (SourcePoint source)) (request : AccuracyRequest)
    (forward : Query (Preparation.prepare modulus request) →
      CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error
        (Except SourceError (Basic.Execution StageQuery StageReply (SourcePoint source)))) :
    CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error
      (Except SourceError (Basic.Execution StageQuery StageReply
        (Except (Failure (Preparation.prepare modulus request)) (CertifiedStep modulus previous cached request)))) := by
  let prepared := Preparation.prepare modulus request
  if accurate : (integralBound previous.cells).width < request.tolerance then
    have same : (Producer.Continuation.reused request accurate : Producer.Continuation (producer modulus) previous) =
        (producer modulus).advanceCached cached previous request := by
      unfold Producer.advanceCached Producer.advanceWithBank
      rw [dite_eq_left accurate]
    exact CheckedRecording.pure (.ok ⟨.ok ⟨.reused request accurate, same⟩, []⟩)
  else
    let effective := Producer.effectiveBank previous cached
    exact CheckedRecording.bind
      (certifiedCellsRecordedUsing prepared effective Failure.source
        (fun entry => CheckedRecording.map (fun result => result.map fun execution =>
          ⟨.ok execution.value, execution.trace⟩) (forward (.inl entry)))
        prepared.partition.intervals.attach) fun result => match result with
      | .error failure => CheckedRecording.pure (.error failure)
      | .ok execution => match execution.value with
        | .error invalid => CheckedRecording.pure (.ok ⟨.error invalid, execution.trace⟩)
        | .ok cells =>
            let fresh : CertifiedResult modulus effective request :=
              ⟨resultFromCells prepared effective cells, resultFromCells_eq_build modulus effective request cells⟩
            let available := fresh.val.frontier.cells.map (fun cell => cell.item) ++
              previous.cells.map (fun cell => cell.item) ++ effective
            let refinement := Unit.Common.commonRefinement previous.partition fresh.val.frontier.partition
            CheckedRecording.map (fun result => result.map fun commonExecution =>
              ⟨commonExecution.value.map (fun children =>
                let common : CertifiedCommon previous fresh.val.frontier :=
                  ⟨assembleCommon previous fresh.val.frontier children,
                    assembleCommon_eq previous fresh.val.frontier children⟩
                ⟨fromCertified modulus previous cached request fresh common,
                  fromCertified_eq_advance modulus previous cached request fresh common accurate⟩),
                execution.trace ++ commonExecution.trace⟩)
              (commonBatchRecordedUsing prepared available (fun point => forward (.inr point)) previous
                fresh.val.frontier refinement refinement.entries.attach)

/-- Original source replies return the certified saved continuation with its actual traces. -/
theorem certifiedRecordedUsing_original {source : Fraction.Rational → Fraction.Rational}
    {OuterQuery OuterReply InnerQuery InnerReply Error SourceError StageQuery StageReply : Type}
    (modulus : Rational.Uniform.Modulus source) (previous : SourceFrontier source)
    (cached : List (SourcePoint source)) (request : AccuracyRequest)
    (forward : Query (Preparation.prepare modulus request) →
      CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error
        (Except SourceError (Basic.Execution StageQuery StageReply (SourcePoint source))))
    (oracle : OuterQuery → OuterReply)
    (answers : ∀ question, ∃ innerTrace stageTrace,
      ((forward question).run oracle).value =
        .ok ⟨.ok ⟨originalReplyAll (Preparation.prepare modulus request) question, stageTrace⟩, innerTrace⟩) :
    ∃ innerTrace stageTrace, ((certifiedRecordedUsing modulus previous cached request forward).run oracle).value =
      .ok ⟨.ok ⟨.ok ⟨(producer modulus).advanceCached cached previous request, rfl⟩, stageTrace⟩, innerTrace⟩ := by
  let prepared := Preparation.prepare modulus request
  by_cases accurate : (integralBound previous.cells).width < request.tolerance
  · unfold certifiedRecordedUsing
    rw [dite_eq_left accurate]
    refine ⟨[], [], ?_⟩
    rw [CheckedRecording.pure_run_value]
    congr 4
    apply congrArg Except.ok
    apply Subtype.ext
    change Producer.Continuation.reused request accurate = (producer modulus).advanceCached cached previous request
    unfold Producer.advanceCached Producer.advanceWithBank
    rw [dite_eq_left accurate]
  · let effective := Producer.effectiveBank previous cached
    have freshAnswers : ∀ entry : Entry prepared, SourcePoint.findCached effective entry.val.start = none →
        ∃ innerTrace stageTrace,
          ((CheckedRecording.map (fun result => result.map fun execution =>
            (⟨.ok execution.value, execution.trace⟩ : Basic.Execution StageQuery StageReply
              (Except (Failure prepared) (SourcePoint source)))) (forward (.inl entry))).run oracle).value =
            .ok ⟨.ok ⟨.ok (originalReply prepared entry), stageTrace⟩, innerTrace⟩ := by
      intro entry _
      obtain ⟨innerTrace, stageTrace, returned⟩ := answers (.inl entry)
      refine ⟨innerTrace, stageTrace, ?_⟩
      rw [CheckedRecording.map_run_value, returned]
      rfl
    obtain ⟨freshInner, freshStage, fresh⟩ := certifiedCellsRecordedUsing_original prepared effective
      Failure.source (fun entry => CheckedRecording.map (fun result => result.map fun execution =>
        ⟨.ok execution.value, execution.trace⟩) (forward (.inl entry))) oracle freshAnswers
      prepared.partition.intervals.attach
    let cells : CachedCells prepared effective prepared.partition.intervals.attach :=
      ⟨prepared.partition.intervals.attach.map (SourceFrontier.rangeCellCached source effective prepared.partition
        (readingRange prepared.variation prepared.variationPositive.le)), rfl⟩
    let freshResult : CertifiedResult modulus effective request :=
      ⟨resultFromCells prepared effective cells, resultFromCells_eq_build modulus effective request cells⟩
    let available := freshResult.val.frontier.cells.map (fun cell => cell.item) ++
      previous.cells.map (fun cell => cell.item) ++ effective
    let refinement := Unit.Common.commonRefinement previous.partition freshResult.val.frontier.partition
    have commonAnswers : ∀ point, SourcePoint.findCached available point = none → ∃ innerTrace stageTrace,
        ((forward (.inr point)).run oracle).value =
          .ok ⟨.ok ⟨originalPoint source point, stageTrace⟩, innerTrace⟩ := by
      intro point _
      exact answers (.inr point)
    obtain ⟨commonInner, commonStage, common⟩ := commonBatchRecordedUsing_original prepared available
      (fun point => forward (.inr point)) oracle commonAnswers previous freshResult.val.frontier refinement
      refinement.entries.attach
    refine ⟨freshInner ++ commonInner, freshStage ++ commonStage, ?_⟩
    unfold certifiedRecordedUsing
    rw [dite_eq_right accurate]
    dsimp only
    rw [CheckedRecording.bind_run_success _ _ _ _ fresh]
    dsimp only
    rw [CheckedRecording.map_run_value, common]
    dsimp only [Except.map]
    congr 4
    apply congrArg Except.ok
    apply Subtype.ext
    exact fromCertified_eq_advance modulus previous cached request _ _ accurate

/-- Construct the certified continuation through its supplied finite source-query effect.

A satisfied request does not evaluate its delayed bank. Refinement evaluates
the bank once, consumes the actual fresh cells, then traverses the original
common-child occurrences using those returned points and cached readings. -/
@[expose] def certifiedWithQuery {M : Type → Type u} [Monad M]
    {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (previous : SourceFrontier source)
    (cachedBank : Unit → List (SourcePoint source)) (request : AccuracyRequest)
    (query : Query (Preparation.prepare modulus request) → M (SourcePoint source)) :
    M (Except (Failure (Preparation.prepare modulus request))
      (CertifiedStep modulus previous (cachedBank ()) request)) := by
  if accurate : (integralBound previous.cells).width < request.tolerance then
    have same : (Producer.Continuation.reused request accurate : Producer.Continuation (producer modulus) previous) =
        (producer modulus).advanceCached (cachedBank ()) previous request := by
      unfold Producer.advanceCached Producer.advanceWithBank
      rw [dite_eq_left accurate]
    exact pure (.ok ⟨.reused request accurate, same⟩)
  else
    let cached := cachedBank ()
    let effective := Producer.effectiveBank previous cached
    let prepared := Preparation.prepare modulus request
    exact (freshWithQuery modulus effective request prepared rfl (fun entry => query (.inl entry))) >>= fun result =>
      match result with
      | .error invalid => pure (.error (.source invalid))
      | .ok fresh =>
          let available := fresh.val.frontier.cells.map (fun cell => cell.item) ++
            previous.cells.map (fun cell => cell.item) ++ effective
          let refinement := Unit.Common.commonRefinement previous.partition fresh.val.frontier.partition
          (fun returned => returned.map fun children =>
            let common : CertifiedCommon previous fresh.val.frontier :=
              ⟨assembleCommon previous fresh.val.frontier children,
                assembleCommon_eq previous fresh.val.frontier children⟩
            ⟨fromCertified modulus previous cached request fresh common,
              fromCertified_eq_advance modulus previous cached request fresh common accurate⟩) <$>
            commonBatchWithPoint prepared (commonPointWithQuery prepared available query) previous
              fresh.val.frontier refinement refinement.entries.attach

/-- Matching source forwarding preserves the entire certified continuation, including its first failure prefix. -/
theorem certifiedWithQuery_run {OuterQuestion OuterReply Transport : Type}
    {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (previous : SourceFrontier source)
    (cachedBank : Unit → List (SourcePoint source)) (request : AccuracyRequest)
    (forward : Query (Preparation.prepare modulus request) →
      Protocol OuterQuestion OuterReply (Except Transport (SourcePoint source)))
    (outer : OuterQuestion → OuterReply)
    (inner : Query (Preparation.prepare modulus request) → SourcePoint source)
    (agrees : ∀ question, ((forward question).run outer).value = .ok (inner question)) :
    ((certifiedWithQuery modulus previous cachedBank request (CheckedRecording.query forward)).run outer).value =
      .ok ((certifiedWithQuery modulus previous cachedBank request Protocol.query).run inner) := by
  unfold certifiedWithQuery
  by_cases accurate : (integralBound previous.cells).width < request.tolerance
  · simp only [dite_eq_left accurate]
    rfl
  · simp only [dite_eq_right accurate]
    simp only [Bind.bind, Pure.pure, Functor.map]
    apply CheckedRecording.bind_run_agreement
    · apply freshWithQuery_run
      intro entry
      rw [CheckedRecording.query_run_value, agrees]
      rfl
    · cases ((freshWithQuery modulus (Producer.effectiveBank previous (cachedBank ())) request
        (Preparation.prepare modulus request) rfl
        (fun entry => Protocol.query (.inl entry))).run inner).value with
      | error invalid => rfl
      | ok fresh =>
          apply CheckedRecording.map_run_agreement
          apply commonBatchWithPoint_run
          intro tag
          exact commonPointWithQuery_run _ _ forward outer inner agrees tag

/-- Execute the original continuous producer continuation through its actual rational source requests.

A satisfied request returns the saved frontier without a source request.
Otherwise returned fresh cells and common children supply the original common
mesh, both indexed parents and their intersection. -/
@[expose] def certifiedComputationWithBank {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (previous : SourceFrontier source)
    (cachedBank : Unit → List (SourcePoint source)) (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    Protocol (Query prepared) (SourcePoint source)
      (Except (Failure prepared) (CertifiedStep modulus previous (cachedBank ()) request)) :=
  certifiedWithQuery modulus previous cachedBank request Protocol.query

/-- Execute the original continuation with the supplied cached point bank. -/
@[expose] def certifiedComputation {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (previous : SourceFrontier source)
    (cached : List (SourcePoint source)) (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    Protocol (Query prepared) (SourcePoint source)
      (Except (Failure prepared) (CertifiedStep modulus previous cached request)) :=
  certifiedComputationWithBank modulus previous (fun _ => cached) request

/-- Execute a continuation while delaying its retained bank until refinement is needed. -/
@[expose] def computationWithBank {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (previous : SourceFrontier source)
    (cachedBank : Unit → List (SourcePoint source)) (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    Protocol (Query prepared) (SourcePoint source)
      (Except (Failure prepared) (Producer.Continuation (producer modulus) previous)) :=
  (certifiedComputationWithBank modulus previous cachedBank request).map fun returned => returned.map Subtype.val

/-- Execute the original continuation through its exact returned source observations. -/
@[expose] def computation {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (previous : SourceFrontier source) (cached : List (SourcePoint source))
    (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    Protocol (Query prepared) (SourcePoint source)
      (Except (Failure prepared) (Producer.Continuation (producer modulus) previous)) :=
  (certifiedComputation modulus previous cached request).map fun returned => returned.map Subtype.val

/-- A satisfied saved frontier returns immediately with an empty source trace. -/
theorem computation_reused {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (previous : SourceFrontier source) (cached : List (SourcePoint source))
    (request : AccuracyRequest) (accurate : (integralBound previous.cells).width < request.tolerance)
    (oracle : Query (Preparation.prepare modulus request) → SourcePoint source) :
    ((computation modulus previous cached request).run oracle).value = .ok (.reused request accurate) ∧
      ((computation modulus previous cached request).run oracle).trace = [] := by
  unfold computation certifiedComputation certifiedComputationWithBank certifiedWithQuery
  rw [dite_eq_left accurate]
  exact ⟨rfl, rfl⟩

/-- A successful refined execution retains the fresh requests followed by its actual common-point requests. -/
theorem computation_refined_trace {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (previous : SourceFrontier source) (cached : List (SourcePoint source))
    (request : AccuracyRequest) (notAccurate : ¬ (integralBound previous.cells).width < request.tolerance)
    (oracle : Query (Preparation.prepare modulus request) → SourcePoint source)
    (outer : Basic.Execution (Entry (Preparation.prepare modulus request)) (SourcePoint source)
      (Except (InvalidTag (Preparation.prepare modulus request))
        (CertifiedResult modulus (Producer.effectiveBank previous cached) request)))
    (fresh : CertifiedResult modulus (Producer.effectiveBank previous cached) request)
    (freshRun : ((freshProgram modulus (Producer.effectiveBank previous cached) request).run oracle).value =
      .ok outer)
    (success : outer.value = .ok fresh) :
    let available := fresh.val.frontier.cells.map (fun cell => cell.item) ++
      previous.cells.map (fun cell => cell.item) ++ Producer.effectiveBank previous cached
    ((computation modulus previous cached request).run oracle).trace =
      ((freshProgram modulus (Producer.effectiveBank previous cached) request).run oracle).trace ++
        ((certifiedCommon (Preparation.prepare modulus request) available previous fresh.val.frontier).run
          oracle).trace := by
  let prepared := Preparation.prepare modulus request
  let effective := Producer.effectiveBank previous cached
  have correspondence :=
    freshProgramPrepared_correspondence modulus effective request prepared rfl oracle
  change ((freshProgramPrepared modulus effective request prepared rfl).run oracle).value = .ok outer at freshRun
  have observed := congrArg (fun returned : Except Empty
      (Basic.Execution (Entry prepared) (SourcePoint source)
        (Except (InvalidTag prepared) (CertifiedResult modulus effective request))) =>
    returned.map Basic.Execution.value) freshRun
  rw [correspondence.1] at observed
  have freshValue :
      ((freshWithQuery modulus effective request prepared rfl
        (fun entry => Protocol.query (.inl entry : Query prepared))).run oracle).value = .ok fresh :=
    (Except.ok.inj observed).trans success
  unfold computation
  rw [Protocol.map_run_trace]
  unfold certifiedComputation certifiedComputationWithBank certifiedWithQuery
  rw [dite_eq_right notAccurate]
  dsimp only
  simp only [Bind.bind, Functor.map]
  rw [Protocol.bind_run_trace, freshValue]
  dsimp only
  rw [Protocol.map_run_trace]
  rw [← correspondence.2]
  unfold freshProgram certifiedCommon commonBatch
  rw [Protocol.map_run_trace]
  rfl

/-- Original-source execution returns the certified cache-aware producer continuation. -/
theorem certifiedComputation_original {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (previous : SourceFrontier source) (cached : List (SourcePoint source))
    (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    ((certifiedComputation modulus previous cached request).run (originalReplyAll prepared)).value =
      .ok ⟨(producer modulus).advanceCached cached previous request, rfl⟩ := by
  let prepared := Preparation.prepare modulus request
  change ((certifiedComputation modulus previous cached request).run (originalReplyAll prepared)).value = _
  unfold certifiedComputation certifiedComputationWithBank certifiedWithQuery
  by_cases accurate : (integralBound previous.cells).width < request.tolerance
  · rw [dite_eq_left accurate]
    apply congrArg Except.ok
    apply Subtype.ext
    change Producer.Continuation.reused request accurate = (producer modulus).advanceCached cached previous request
    unfold Producer.advanceCached Producer.advanceWithBank
    rw [dite_eq_left accurate]
  · rw [dite_eq_right accurate]
    dsimp only
    simp only [Bind.bind, Pure.pure, Functor.map]
    rw [Protocol.bind_run_value, freshWithQuery_original]
    dsimp only
    rw [Protocol.map_run_value]
    let fresh := buildCached modulus (Producer.effectiveBank previous cached) request
    let available := fresh.frontier.cells.map (fun cell => cell.item) ++
      previous.cells.map (fun cell => cell.item) ++ Producer.effectiveBank previous cached
    let refinement := Unit.Common.commonRefinement previous.partition fresh.frontier.partition
    have common := commonBatch_original prepared available previous fresh.frontier refinement refinement.entries.attach
    unfold commonBatch commonPoint at common
    rw [common]
    apply congrArg Except.ok
    apply Subtype.ext
    exact fromCertified_eq_advance modulus previous cached request _ _ accurate

/-- Original-source execution returns the complete actual continuous producer continuation. -/
theorem computation_original {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (previous : SourceFrontier source) (cached : List (SourcePoint source))
    (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    ((computation modulus previous cached request).run (originalReplyAll prepared)).value =
      .ok ((producer modulus).advanceCached cached previous request) := by
  change (((certifiedComputation modulus previous cached request).map fun returned =>
    returned.map Subtype.val).run
      (originalReplyAll (Preparation.prepare modulus request))).value = _
  rw [Protocol.map_run_value, certifiedComputation_original]
  rfl

/-- Exact replay returns the complete original continuation without repeating its displayed source requests. -/
theorem computation_replay {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (previous : SourceFrontier source) (cached : List (SourcePoint source))
    (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    let program := computation modulus previous cached request
    program.replayExact (program.run (originalReplyAll prepared)).trace =
      .ok (.ok ((producer modulus).advanceCached cached previous request)) := by
  let prepared := Preparation.prepare modulus request
  let program := computation modulus previous cached request
  change program.replayExact (program.run (originalReplyAll prepared)).trace = _
  rw [program.replayExact_run, computation_original]

/-- Changes outside the actual displayed source requests preserve the complete continuation and ordered trace. -/
theorem payload_erasure {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (previous : SourceFrontier source) (cached : List (SourcePoint source))
    (request : AccuracyRequest) {Payload : Type} (payload : Payload)
    (outside : Payload → Query (Preparation.prepare modulus request) → SourcePoint source) :
    let prepared := Preparation.prepare modulus request
    let program := computation modulus previous cached request
    program.run (Boundary.Trace.overlay (program.run (originalReplyAll prepared)).trace
      (outside payload)) = program.run (originalReplyAll prepared) :=
  (computation modulus previous cached request).annotation_erasure
    (originalReplyAll (Preparation.prepare modulus request)) payload outside

/-- Observe a persistent request through the supplied finite source-query effect. -/
@[expose] def historyWithQuery {M : Type → Type u} [Monad M]
    {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (state : (producer modulus).integrationProcess.State)
    (request : AccuracyRequest)
    (query : Query (Preparation.prepare modulus request) → M (SourcePoint source)) :
    M (Except (Failure (Preparation.prepare modulus request)) (producer modulus).integrationProcess.State) :=
  (fun returned => returned.map fun certified =>
    let step := certified.val
    (⟨step.frontier, RefiningController.History.next state.2 step⟩ :
      (producer modulus).integrationProcess.State)) <$>
    certifiedWithQuery modulus state.1 (fun _ => (producer modulus).retainedReadings state.2) request query

/-- Forward a public persistent request and retain its complete original source execution. -/
@[expose] def historyComputationWith {OuterQuestion OuterReply Transport : Type}
    {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (state : (producer modulus).integrationProcess.State)
    (request : AccuracyRequest)
    (forward : Query (Preparation.prepare modulus request) →
      Protocol OuterQuestion OuterReply (Except Transport (SourcePoint source))) :
    CheckedRecording OuterQuestion OuterReply (Query (Preparation.prepare modulus request)) (SourcePoint source)
      Transport (Except (Failure (Preparation.prepare modulus request)) (producer modulus).integrationProcess.State) :=
  historyWithQuery modulus state request (CheckedRecording.query forward)

/-- Observe one request of the public persistent integration process from its actual retained history. -/
@[expose] def historyComputation {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (state : (producer modulus).integrationProcess.State)
    (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    Protocol (Query prepared) (SourcePoint source)
      (Except (Failure prepared) (producer modulus).integrationProcess.State) :=
  historyWithQuery modulus state request Protocol.query

/-- Matching forwarding preserves the whole persistent state execution and ordered source trace. -/
theorem historyComputationWith_run {OuterQuestion OuterReply Transport : Type}
    {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (state : (producer modulus).integrationProcess.State)
    (request : AccuracyRequest)
    (forward : Query (Preparation.prepare modulus request) →
      Protocol OuterQuestion OuterReply (Except Transport (SourcePoint source)))
    (outer : OuterQuestion → OuterReply)
    (inner : Query (Preparation.prepare modulus request) → SourcePoint source)
    (agrees : ∀ question, ((forward question).run outer).value = .ok (inner question)) :
    ((historyComputationWith modulus state request forward).run outer).value =
      .ok ((historyComputation modulus state request).run inner) := by
  unfold historyComputationWith historyComputation historyWithQuery
  apply CheckedRecording.map_run_agreement
  exact certifiedWithQuery_run modulus state.1 _ request forward outer inner agrees

/-- Original-source execution returns the complete state produced by the public persistent integration request. -/
theorem historyComputation_original {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (state : (producer modulus).integrationProcess.State)
    (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    ((historyComputation modulus state request).run (originalReplyAll prepared)).value =
      .ok ((producer modulus).integrationProcess.request state request.tolerance request.positive) := by
  let prepared := Preparation.prepare modulus request
  let cached := (producer modulus).retainedReadings state.2
  unfold historyComputation historyWithQuery
  change ((Protocol.map (fun returned => returned.map fun certified =>
    let step := certified.val
    (⟨step.frontier, RefiningController.History.next state.2 step⟩ :
      (producer modulus).integrationProcess.State))
    (certifiedComputation modulus state.1 cached request)).run (originalReplyAll prepared)).value = _
  rw [Protocol.map_run_value, certifiedComputation_original]
  rfl

/-- Exact replay returns the complete public integration state without repeating the displayed source requests. -/
theorem historyComputation_replay {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (state : (producer modulus).integrationProcess.State)
    (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    let program := historyComputation modulus state request
    program.replayExact (program.run (originalReplyAll prepared)).trace =
      .ok (.ok ((producer modulus).integrationProcess.request state request.tolerance request.positive)) := by
  let prepared := Preparation.prepare modulus request
  let program := historyComputation modulus state request
  change program.replayExact (program.run (originalReplyAll prepared)).trace = _
  rw [program.replayExact_run, historyComputation_original]

/-- Replies outside the displayed public request trace preserve its complete state and ordered trace. -/
theorem historyComputation_payload_erasure {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (state : (producer modulus).integrationProcess.State)
    (request : AccuracyRequest) {Payload : Type} (payload : Payload)
    (outside : Payload → Query (Preparation.prepare modulus request) → SourcePoint source) :
    let prepared := Preparation.prepare modulus request
    let program := historyComputation modulus state request
    program.run (Boundary.Trace.overlay (program.run (originalReplyAll prepared)).trace
      (outside payload)) = program.run (originalReplyAll prepared) :=
  (historyComputation modulus state request).annotation_erasure
    (originalReplyAll (Preparation.prepare modulus request)) payload outside

/-! Agreement of validated source effects preserves the same finite traversal. -/

/-- Matching validated first actions and continuations preserve the complete recorded execution. -/
private theorem except_bind_run {OQ OR IQ IR Transport Error A B : Type}
    (recorded : ExceptT Error (CheckedRecording OQ OR IQ IR Transport) A)
    (direct : ExceptT Error (Protocol IQ IR) A)
    (next : A → ExceptT Error (CheckedRecording OQ OR IQ IR Transport) B)
    (other : A → ExceptT Error (Protocol IQ IR) B)
    (outer : OQ → OR) (inner : IQ → IR)
    (before : (recorded.run.run outer).value = .ok (direct.run.run inner))
    (after : ∀ value, ((next value).run.run outer).value = .ok ((other value).run.run inner)) :
    ((ExceptT.bind recorded next).run.run outer).value =
      .ok ((ExceptT.bind direct other).run.run inner) := by
  simp only [ExceptT.bind, ExceptT.run, ExceptT.mk, Bind.bind]
  apply CheckedRecording.bind_run_agreement _ _ _ _ outer inner before
  cases (direct.run.run inner).value with
  | error invalid => rfl
  | ok value => exact after value

/-- Mapping a validated action preserves its complete recorded value and inner trace. -/
private theorem except_map_run {OQ OR IQ IR Transport Error A B : Type}
    (function : A → B)
    (recorded : ExceptT Error (CheckedRecording OQ OR IQ IR Transport) A)
    (direct : ExceptT Error (Protocol IQ IR) A) (outer : OQ → OR) (inner : IQ → IR)
    (agrees : (recorded.run.run outer).value = .ok (direct.run.run inner)) :
    ((ExceptT.map function recorded).run.run outer).value =
      .ok ((ExceptT.map function direct).run.run inner) := by
  simp only [ExceptT.map, ExceptT.run, ExceptT.mk, Bind.bind, Pure.pure]
  apply CheckedRecording.bind_run_agreement _ _ _ _ outer inner agrees
  cases (direct.run.run inner).value <;> rfl

/-- Successful validated actions and continuations preserve the direct returned value. -/
private theorem except_bind_value {OQ OR IQ IR Error A B : Type}
    (checked : ExceptT Error (Protocol OQ OR) A) (direct : Protocol IQ IR A)
    (next : A → ExceptT Error (Protocol OQ OR) B) (other : A → Protocol IQ IR B)
    (outer : OQ → OR) (inner : IQ → IR)
    (before : (checked.run.run outer).value = .ok (direct.run inner).value)
    (after : ∀ value, ((next value).run.run outer).value = .ok ((other value).run inner).value) :
    ((ExceptT.bind checked next).run.run outer).value =
      .ok ((Protocol.bind direct other).run inner).value := by
  change Protocol OQ OR (Except Error A) at checked
  change (A → Protocol OQ OR (Except Error B)) at next
  change (checked.run outer).value = .ok (direct.run inner).value at before
  change ∀ value, ((next value).run outer).value = .ok ((other value).run inner).value at after
  simp only [ExceptT.bind, ExceptT.run, ExceptT.mk, Bind.bind]
  rw [Protocol.bind_run_value, before, Protocol.bind_run_value]
  exact after _

/-- Mapping a successful validated action preserves its direct returned value. -/
private theorem except_map_value {OQ OR IQ IR Error A B : Type}
    (function : A → B) (checked : ExceptT Error (Protocol OQ OR) A) (direct : Protocol IQ IR A)
    (outer : OQ → OR) (inner : IQ → IR)
    (agrees : (checked.run.run outer).value = .ok (direct.run inner).value) :
    ((ExceptT.map function checked).run.run outer).value =
      .ok ((Protocol.map function direct).run inner).value := by
  change Protocol OQ OR (Except Error A) at checked
  change (checked.run outer).value = .ok (direct.run inner).value at agrees
  simp only [ExceptT.map, ExceptT.run, ExceptT.mk, Bind.bind, Pure.pure]
  rw [Protocol.bind_run_value, agrees, Protocol.map_run_value]
  rfl

/-- Validated point agreement preserves the complete finite cell execution. -/
private theorem cellsWithPoint_except_run {OQ OR IQ IR Transport Error Invalid : Type}
    {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (recorded : (entry : Entry prepared) → ExceptT Error (CheckedRecording OQ OR IQ IR Transport)
      (Except Invalid (CachedPoint prepared cached entry)))
    (direct : (entry : Entry prepared) → ExceptT Error (Protocol IQ IR)
      (Except Invalid (CachedPoint prepared cached entry)))
    (outer : OQ → OR) (inner : IQ → IR)
    (agrees : ∀ entry, ((recorded entry).run.run outer).value = .ok ((direct entry).run.run inner)) :
    ∀ entries, ((cellsWithPoint prepared cached recorded entries).run.run outer).value =
      .ok ((cellsWithPoint prepared cached direct entries).run.run inner)
  | [] => rfl
  | entry :: remaining => by
      simp only [cellsWithPoint, Bind.bind, Pure.pure, Functor.map]
      apply except_bind_run _ _ _ _ outer inner (agrees entry)
      intro result
      cases result with
      | error invalid => rfl
      | ok selected =>
          exact except_map_run _ _ _ outer inner
            (cellsWithPoint_except_run prepared cached recorded direct outer inner agrees remaining)

/-- Successful validated point actions preserve the direct finite cell result. -/
private theorem cellsWithPoint_except_value {OQ OR IQ IR Error Invalid : Type}
    {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (checked : (entry : Entry prepared) → ExceptT Error (Protocol OQ OR)
      (Except Invalid (CachedPoint prepared cached entry)))
    (direct : (entry : Entry prepared) → Protocol IQ IR (Except Invalid (CachedPoint prepared cached entry)))
    (outer : OQ → OR) (inner : IQ → IR)
    (agrees : ∀ entry, ((checked entry).run.run outer).value = .ok ((direct entry).run inner).value) :
    ∀ entries, ((cellsWithPoint prepared cached checked entries).run.run outer).value =
      .ok ((cellsWithPoint prepared cached direct entries).run inner).value
  | [] => rfl
  | entry :: remaining => by
      simp only [cellsWithPoint, Bind.bind, Pure.pure, Functor.map]
      apply except_bind_value _ _ _ _ outer inner (agrees entry)
      intro result
      cases result with
      | error invalid => rfl
      | ok selected =>
          exact except_map_value _ _ _ outer inner
            (cellsWithPoint_except_value prepared cached checked direct outer inner agrees remaining)

/-- Matching validated fresh queries preserve their complete execution. -/
private theorem freshWithQuery_except_run {OQ OR IQ IR Transport Error : Type}
    {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (cached : List (SourcePoint source)) (request : AccuracyRequest)
    (prepared : Preparation modulus) (same : prepared = Preparation.prepare modulus request)
    (recorded : Entry prepared → ExceptT Error (CheckedRecording OQ OR IQ IR Transport) (SourcePoint source))
    (direct : Entry prepared → ExceptT Error (Protocol IQ IR) (SourcePoint source))
    (outer : OQ → OR) (inner : IQ → IR)
    (agrees : ∀ entry, ((recorded entry).run.run outer).value = .ok ((direct entry).run.run inner)) :
    ((freshWithQuery modulus cached request prepared same recorded).run.run outer).value =
      .ok ((freshWithQuery modulus cached request prepared same direct).run.run inner) := by
  unfold freshWithQuery
  apply except_map_run
  apply cellsWithPoint_except_run
  intro entry
  unfold pointWithQuery
  cases found : SourcePoint.findCached cached entry.val.start with
  | some retained => rfl
  | none => exact except_map_run _ _ _ outer inner (agrees entry)

/-- Successful validated fresh queries preserve the direct fresh result. -/
private theorem freshWithQuery_except_value {OQ OR IQ IR Error : Type}
    {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (cached : List (SourcePoint source)) (request : AccuracyRequest)
    (prepared : Preparation modulus) (same : prepared = Preparation.prepare modulus request)
    (checked : Entry prepared → ExceptT Error (Protocol OQ OR) (SourcePoint source))
    (direct : Entry prepared → Protocol IQ IR (SourcePoint source))
    (outer : OQ → OR) (inner : IQ → IR)
    (agrees : ∀ entry, ((checked entry).run.run outer).value = .ok ((direct entry).run inner).value) :
    ((freshWithQuery modulus cached request prepared same checked).run.run outer).value =
      .ok ((freshWithQuery modulus cached request prepared same direct).run inner).value := by
  unfold freshWithQuery
  apply except_map_value
  apply cellsWithPoint_except_value
  intro entry
  unfold pointWithQuery
  cases found : SourcePoint.findCached cached entry.val.start with
  | some retained => rfl
  | none => exact except_map_value _ _ _ outer inner (agrees entry)

/-- Matching validated common points preserve their complete finite traversal. -/
private theorem commonBatchWithPoint_except_run {OQ OR IQ IR Transport Error : Type}
    {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus)
    (recorded : (tag : Fraction.Rational) → ExceptT Error (CheckedRecording OQ OR IQ IR Transport)
      (Except (Failure prepared) {point : SourcePoint source // point.point = tag}))
    (direct : (tag : Fraction.Rational) → ExceptT Error (Protocol IQ IR)
      (Except (Failure prepared) {point : SourcePoint source // point.point = tag}))
    (outer : OQ → OR) (inner : IQ → IR)
    (agrees : ∀ tag, ((recorded tag).run.run outer).value = .ok ((direct tag).run.run inner))
    (left right : SourceFrontier source) (refinement : Unit.Common.CommonRefinement left.partition right.partition) :
    ∀ entries, ((commonBatchWithPoint prepared recorded left right refinement entries).run.run outer).value =
      .ok ((commonBatchWithPoint prepared direct left right refinement entries).run.run inner)
  | [] => rfl
  | entry :: remaining => by
      simp only [commonBatchWithPoint, Bind.bind, Pure.pure, Functor.map]
      apply except_bind_run _ _ _ _ outer inner (agrees entry.val.child.start)
      intro result
      cases result with
      | error invalid => rfl
      | ok selected =>
          exact except_map_run _ _ _ outer inner
            (commonBatchWithPoint_except_run prepared recorded direct outer inner agrees
              left right refinement remaining)

/-- Successful validated common points preserve the direct common-child result. -/
private theorem commonBatchWithPoint_except_value {OQ OR IQ IR Error : Type}
    {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus)
    (checked : (tag : Fraction.Rational) → ExceptT Error (Protocol OQ OR)
      (Except (Failure prepared) {point : SourcePoint source // point.point = tag}))
    (direct : (tag : Fraction.Rational) → Protocol IQ IR
      (Except (Failure prepared) {point : SourcePoint source // point.point = tag}))
    (outer : OQ → OR) (inner : IQ → IR)
    (agrees : ∀ tag, ((checked tag).run.run outer).value = .ok ((direct tag).run inner).value)
    (left right : SourceFrontier source) (refinement : Unit.Common.CommonRefinement left.partition right.partition) :
    ∀ entries, ((commonBatchWithPoint prepared checked left right refinement entries).run.run outer).value =
      .ok ((commonBatchWithPoint prepared direct left right refinement entries).run inner).value
  | [] => rfl
  | entry :: remaining => by
      simp only [commonBatchWithPoint, Bind.bind, Pure.pure, Functor.map]
      apply except_bind_value _ _ _ _ outer inner (agrees entry.val.child.start)
      intro result
      cases result with
      | error invalid => rfl
      | ok selected =>
          exact except_map_value _ _ _ outer inner
            (commonBatchWithPoint_except_value prepared checked direct outer inner agrees
              left right refinement remaining)

/-- Matching validated source effects preserve the complete certified continuation. -/
private theorem certifiedWithQuery_except_run {OQ OR IQ IR Transport Error : Type}
    {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (previous : SourceFrontier source)
    (cachedBank : Unit → List (SourcePoint source)) (request : AccuracyRequest)
    (recorded : Query (Preparation.prepare modulus request) →
      ExceptT Error (CheckedRecording OQ OR IQ IR Transport) (SourcePoint source))
    (direct : Query (Preparation.prepare modulus request) → ExceptT Error (Protocol IQ IR) (SourcePoint source))
    (outer : OQ → OR) (inner : IQ → IR)
    (agrees : ∀ question, ((recorded question).run.run outer).value = .ok ((direct question).run.run inner)) :
    ((certifiedWithQuery modulus previous cachedBank request recorded).run.run outer).value =
      .ok ((certifiedWithQuery modulus previous cachedBank request direct).run.run inner) := by
  unfold certifiedWithQuery
  by_cases accurate : (integralBound previous.cells).width < request.tolerance
  · simp only [dite_eq_left accurate]
    rfl
  · simp only [dite_eq_right accurate]
    simp only [Bind.bind, Pure.pure, Functor.map]
    apply except_bind_run
    · exact freshWithQuery_except_run _ _ _ _ _ _ _ outer inner (fun entry => agrees (.inl entry))
    · intro result
      cases result with
      | error invalid => rfl
      | ok fresh =>
          apply except_map_run
          apply commonBatchWithPoint_except_run
          intro tag
          unfold commonPointWithQuery
          cases SourcePoint.findCached _ tag with
          | some retained => rfl
          | none => exact except_map_run _ _ _ outer inner (agrees (.inr tag))

/-- Successful validated source effects preserve the direct certified continuation result. -/
private theorem certifiedWithQuery_except_value {OQ OR Error : Type}
    {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (previous : SourceFrontier source)
    (cachedBank : Unit → List (SourcePoint source)) (request : AccuracyRequest)
    (checked : Query (Preparation.prepare modulus request) → ExceptT Error (Protocol OQ OR) (SourcePoint source))
    (outer : OQ → OR) (inner : Query (Preparation.prepare modulus request) → SourcePoint source)
    (agrees : ∀ question, ((checked question).run.run outer).value = .ok (inner question)) :
    ((certifiedWithQuery modulus previous cachedBank request checked).run.run outer).value =
      .ok ((certifiedWithQuery modulus previous cachedBank request Protocol.query).run inner).value := by
  unfold certifiedWithQuery
  by_cases accurate : (integralBound previous.cells).width < request.tolerance
  · simp only [dite_eq_left accurate]
    rfl
  · simp only [dite_eq_right accurate]
    simp only [Bind.bind, Pure.pure, Functor.map]
    apply except_bind_value
    · exact freshWithQuery_except_value _ _ _ _ _ _ _ outer inner (fun entry => agrees (.inl entry))
    · intro result
      cases result with
      | error invalid => rfl
      | ok fresh =>
          apply except_map_value
          apply commonBatchWithPoint_except_value
          intro tag
          unfold commonPointWithQuery
          cases SourcePoint.findCached _ tag with
          | some retained => rfl
          | none => exact except_map_value _ _ _ outer inner (agrees (.inr tag))

/-- Validated forwarding preserves the complete persistent state execution and its original inner trace.

Validation errors stop the same finite traversal before subsequent requests.
The comparison retains the actual state, source-tag failures and inner exchanges.
-/
theorem historyWithQuery_except_run {OQ OR IQ IR Transport Error : Type}
    {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (state : (producer modulus).integrationProcess.State)
    (request : AccuracyRequest)
    (recorded : Query (Preparation.prepare modulus request) →
      ExceptT Error (CheckedRecording OQ OR IQ IR Transport) (SourcePoint source))
    (direct : Query (Preparation.prepare modulus request) → ExceptT Error (Protocol IQ IR) (SourcePoint source))
    (outer : OQ → OR) (inner : IQ → IR)
    (agrees : ∀ question, ((recorded question).run.run outer).value = .ok ((direct question).run.run inner)) :
    ((historyWithQuery modulus state request recorded).run.run outer).value =
      .ok ((historyWithQuery modulus state request direct).run.run inner) := by
  unfold historyWithQuery
  apply except_map_run
  exact certifiedWithQuery_except_run modulus state.1 _ request recorded direct outer inner agrees

/-- Successful validated forwarding returns the original persistent state or original source-tag failure. -/
theorem historyWithQuery_except_value {OQ OR Error : Type}
    {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (state : (producer modulus).integrationProcess.State)
    (request : AccuracyRequest)
    (query : Query (Preparation.prepare modulus request) → ExceptT Error (Protocol OQ OR) (SourcePoint source))
    (outer : OQ → OR) (inner : Query (Preparation.prepare modulus request) → SourcePoint source)
    (agrees : ∀ question, ((query question).run.run outer).value = .ok (inner question)) :
    ((historyWithQuery modulus state request query).run.run outer).value =
      .ok ((historyComputation modulus state request).run inner).value := by
  unfold historyWithQuery historyComputation
  apply except_map_value
  exact certifiedWithQuery_except_value modulus state.1 _ request query outer inner agrees

end Purelib.Integration.SourceFrontier.Continuous.Observation.Continuation

end
