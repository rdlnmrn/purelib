module
import Purelib.Data.List.Append
public import Purelib.Integration.Cell.Source.Continuous
public import Purelib.Computation.Query.Boundary
import Purelib.Data.List.Map
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Observing original continuous exact-source readings

The prepared partition supplies the ordered query list. Each original reply
is its exact rational tag and cached source reading. Rebuilding cells uses
those returned readings directly.
-/

public section

namespace Purelib.Integration.SourceFrontier.Continuous.Observation

universe u

open Purelib.Approximation
open Purelib.Computation.Query
open Purelib.Data.Rat
open Purelib.Data.List

/-- One original interval occurrence in the prepared partition. -/
abbrev Entry {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) := {interval // interval ∈ prepared.partition.intervals}

/-- The original finite exact-source reading construction over the prepared partition. -/
@[expose] def computation {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) :
    Protocol (Entry prepared) (SourcePoint source) (List (Entry prepared × SourcePoint source)) :=
  Protocol.queryList prepared.partition.intervals.attach

/-- Read the original source at an actual retained partition occurrence. -/
@[expose] def originalReply {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) (entry : Entry prepared) : SourcePoint source :=
  SourcePoint.atStart source entry.val (prepared.partition.valid entry.val entry.property)

/-- Rebuild one cell from its original interval occurrence and already-returned source tag. -/
@[expose] def cachedCell {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) (entry : Entry prepared × SourcePoint source) :
    IntegrationCell (SourcePoint source) :=
  let bound := readingRange prepared.variation prepared.variationPositive.le entry.2
  { item := entry.2
    weight := entry.1.val.signedLength
    weight_nonnegative :=
      (Partition.Interval.signedLength_pos (prepared.partition.valid entry.1.val entry.1.property)).le
    lower := bound.lower
    upper := bound.upper
    range_valid := bound.valid }

set_option genInjectivity false in
/-- A source reply whose original rational tag differs from the requested partition start. -/
structure InvalidTag {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) where
  /-- The original partition occurrence whose reading was requested. -/ entry : Entry prepared
  /-- The rational tag actually returned by the source reply. -/ reported : Fraction.Rational
  /-- The reported tag is not the requested original interval start. -/ different : reported ≠ entry.val.start

constructive_injectivity InvalidTag

/-- Place an already returned exact source reading at its matching original interval start. -/
@[expose] def acquired {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) (entry : Entry prepared) (reply : SourcePoint source)
    (same : reply.point = entry.val.start) : SourcePoint source :=
  ⟨entry.val, entry.val.start, le_rfl, (prepared.partition.valid entry.val entry.property).2.1.le,
    reply.reading, reply.reading_eq.trans (congrArg source same)⟩

/-- An acquired matching source reading is the same exact point as the original fresh request. -/
theorem acquired_eq_start {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) (entry : Entry prepared) (reply : SourcePoint source)
    (same : reply.point = entry.val.start) :
    acquired prepared entry reply same = SourcePoint.atStart source entry.val
      (prepared.partition.valid entry.val entry.property) := by
  unfold acquired SourcePoint.atStart SourcePoint.observe
  simp only [-eq_self, -iff_self, reply.reading_eq, same]
  rfl

/-- Every matching acquired point equals the original preparation's cache-selected start point. -/
theorem acquired_eq_cached {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) (cached : List (SourcePoint source)) (entry : Entry prepared)
    (reply : SourcePoint source) (same : reply.point = entry.val.start) :
    acquired prepared entry reply same = SourcePoint.atStartCached source cached entry.val
      (prepared.partition.valid entry.val entry.property) :=
  (acquired_eq_start prepared entry reply same).trans
    (SourcePoint.atStartCached_eq source cached entry.val (prepared.partition.valid entry.val entry.property)).symm

/-- A returned point certified as the actual cache-selected observation of one original occurrence. -/
abbrev CachedPoint {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) (cached : List (SourcePoint source)) (entry : Entry prepared) :=
  {point : SourcePoint source // point = SourcePoint.atStartCached source cached entry.val
    (prepared.partition.valid entry.val entry.property)}

/-- Validate a returned source tag and retain that same point at its original occurrence. -/
@[expose] def checkPoint {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (entry : Entry prepared) (reply : SourcePoint source) :
    Except (InvalidTag prepared) (CachedPoint prepared cached entry) :=
  if same : reply.point = entry.val.start then .ok ⟨acquired prepared entry reply same,
    acquired_eq_cached prepared cached entry reply same⟩
  else .error ⟨entry, reply.point, same⟩

/-- Select an actual retained point or execute one supplied source request at a cache miss. -/
@[expose] def pointWithQuery {M : Type → Type u} [Monad M]
    {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (query : Entry prepared → M (SourcePoint source)) (entry : Entry prepared) :
    M (Except (InvalidTag prepared) (CachedPoint prepared cached entry)) :=
  match SourcePoint.findCached cached entry.val.start with
  | some retained => pure (.ok ⟨acquired prepared entry retained.val retained.property,
      acquired_eq_cached prepared cached entry retained.val retained.property⟩)
  | none => checkPoint prepared cached entry <$> query entry

/-- Read one prepared interval start from the saved bank or one displayed finite source request. -/
@[expose] def cachedPoint {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (entry : Entry prepared) : Protocol (Entry prepared) (SourcePoint source) (Except (InvalidTag prepared)
      (CachedPoint prepared cached entry)) :=
  pointWithQuery prepared cached Protocol.query entry

/-- Request only source readings absent from the original retained exact bank.

Each cache hit supplies the saved source point directly. A miss requests the
actual partition occurrence, checks its returned tag, and consumes the same
reply when constructing the cell list. An invalid tag stops before later
source requests. -/
@[expose] def cachedComputation {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} (prepared : Preparation modulus) (cached : List (SourcePoint source)) :
    List (Entry prepared) → Protocol (Entry prepared) (SourcePoint source)
      (Except (InvalidTag prepared) (List (Entry prepared × SourcePoint source)))
  | [] => .pure (.ok [])
  | entry :: remaining =>
      (cachedPoint prepared cached entry).bind fun result =>
        match result with
        | .error invalid => .pure (.error invalid)
        | .ok point => (cachedComputation prepared cached remaining).map
            (fun after => after.map (fun rest => (entry, point.val) :: rest))

/-- Original-source execution of one cached lookup returns the actual point used by the prepared frontier. -/
theorem cachedPoint_original {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) (cached : List (SourcePoint source)) (entry : Entry prepared) :
    ((cachedPoint prepared cached entry).run (originalReply prepared)).value =
      .ok ⟨SourcePoint.atStartCached source cached entry.val (prepared.partition.valid entry.val entry.property),
        rfl⟩ := by
  unfold cachedPoint pointWithQuery
  cases found : SourcePoint.findCached cached entry.val.start with
  | none =>
      dsimp only
      change ((Protocol.map (checkPoint prepared cached entry) (Protocol.query entry)).run
        (originalReply prepared)).value = _
      rw [Protocol.map_run_value]
      have same : (originalReply prepared entry).point = entry.val.start := rfl
      change checkPoint prepared cached entry (originalReply prepared entry) = _
      rw [checkPoint, dite_eq_left same]
      apply congrArg Except.ok
      apply Subtype.ext
      exact acquired_eq_cached prepared cached entry (originalReply prepared entry) same
  | some retained =>
      apply congrArg Except.ok
      apply Subtype.ext
      exact acquired_eq_cached prepared cached entry retained.val retained.property

/-- The exact ordered cells selected for a displayed list of original partition occurrences. -/
abbrev CachedCells {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) (cached : List (SourcePoint source)) (entries : List (Entry prepared)) :=
  {cells : List (IntegrationCell (SourcePoint source)) // cells = entries.map
    (SourceFrontier.rangeCellCached source cached prepared.partition
      (readingRange prepared.variation prepared.variationPositive.le))}

/-- Add one returned point to the already returned and certified remaining cells. -/
@[expose] def prependCell {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) (cached : List (SourcePoint source)) (entry : Entry prepared)
    (remaining : List (Entry prepared)) (point : CachedPoint prepared cached entry)
    (tail : CachedCells prepared cached remaining) : CachedCells prepared cached (entry :: remaining) := by
  let cell := cachedCell prepared (entry, point.val)
  have same : cell = SourceFrontier.rangeCellCached source cached prepared.partition
      (readingRange prepared.variation prepared.variationPositive.le) entry := by
    change cachedCell prepared (entry, point.val) = _
    rw [point.property]
    rfl
  exact ⟨cell :: tail.val, congrArg₂ List.cons same tail.property⟩

/-- Assemble the finite cell list through the supplied checked point operation.

The list fixes the complete traversal. Both direct and recorded execution use
this same branch logic and consume the actual returned points and tails. -/
@[expose] def cellsWithPoint {M : Type → Type u} [Monad M] {Error : Type}
    {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (point : (entry : Entry prepared) → M (Except Error (CachedPoint prepared cached entry))) :
    (entries : List (Entry prepared)) → M (Except Error (CachedCells prepared cached entries))
  | [] => pure (.ok ⟨[], rfl⟩)
  | entry :: remaining => do
      let result ← point entry
      match result with
      | .error invalid => pure (.error invalid)
      | .ok selected =>
          (fun after => after.map (prependCell prepared cached entry remaining selected)) <$>
            cellsWithPoint prepared cached point remaining

/-- Point-execution agreement preserves the complete finite cell execution and inner trace. -/
theorem cellsWithPoint_run {OuterQuestion : Type} {OuterReply : Type}
    {InnerQuestion : Type} {InnerReply : Type} {Transport : Type} {Error : Type}
    {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (recorded : (entry : Entry prepared) → CheckedRecording OuterQuestion OuterReply InnerQuestion InnerReply
      Transport (Except Error (CachedPoint prepared cached entry)))
    (direct : (entry : Entry prepared) → Protocol InnerQuestion InnerReply
      (Except Error (CachedPoint prepared cached entry)))
    (outer : OuterQuestion → OuterReply) (inner : InnerQuestion → InnerReply)
    (agrees : ∀ entry, ((recorded entry).run outer).value = .ok ((direct entry).run inner)) :
    ∀ entries, ((cellsWithPoint prepared cached recorded entries).run outer).value =
      .ok ((cellsWithPoint prepared cached direct entries).run inner)
  | [] => rfl
  | entry :: remaining => by
      change ((CheckedRecording.bind (recorded entry) (fun result => match result with
        | .error invalid => CheckedRecording.pure (.error invalid)
        | .ok selected => CheckedRecording.map
            (fun (after : Except Error (CachedCells prepared cached remaining)) =>
              after.map (prependCell prepared cached entry remaining selected))
            (cellsWithPoint prepared cached recorded remaining))).run outer).value =
        .ok (((direct entry).bind fun result => match result with
          | .error invalid => .pure (.error invalid)
          | .ok selected => (cellsWithPoint prepared cached direct remaining).map fun after =>
              after.map (prependCell prepared cached entry remaining selected)).run inner)
      apply CheckedRecording.bind_run_agreement _ _ _ _ outer inner (agrees entry)
      cases ((direct entry).run inner).value with
      | error invalid => rfl
      | ok selected =>
          exact CheckedRecording.map_run_agreement _ _ _ outer inner
            (cellsWithPoint_run prepared cached recorded direct outer inner agrees remaining)

/-- Pointwise result and translated-trace agreement preserves the entire ordered cell traversal. -/
theorem cellsWithPoint_correspondence {LeftQuestion LeftReply RightQuestion RightReply Error : Type}
    {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (left : (entry : Entry prepared) → Protocol LeftQuestion LeftReply
      (Except Error (CachedPoint prepared cached entry)))
    (right : (entry : Entry prepared) → Protocol RightQuestion RightReply
      (Except Error (CachedPoint prepared cached entry)))
    (leftOracle : LeftQuestion → LeftReply) (rightOracle : RightQuestion → RightReply)
    (translate : Basic.Exchange RightQuestion RightReply → Basic.Exchange LeftQuestion LeftReply)
    (values : ∀ entry, ((left entry).run leftOracle).value = ((right entry).run rightOracle).value)
    (traces : ∀ entry, ((left entry).run leftOracle).trace = ((right entry).run rightOracle).trace.map translate) :
    ∀ entries,
      ((cellsWithPoint prepared cached left entries).run leftOracle).value =
          ((cellsWithPoint prepared cached right entries).run rightOracle).value ∧
        ((cellsWithPoint prepared cached left entries).run leftOracle).trace =
          ((cellsWithPoint prepared cached right entries).run rightOracle).trace.map translate
  | [] => ⟨rfl, rfl⟩
  | entry :: remaining => by
      obtain ⟨tailValue, tailTrace⟩ :=
        cellsWithPoint_correspondence prepared cached left right leftOracle rightOracle
          translate values traces remaining
      constructor
      · simp only [cellsWithPoint, Bind.bind, Pure.pure, Functor.map]
        rw [Protocol.bind_run_value, Protocol.bind_run_value, values]
        cases result : ((right entry).run rightOracle).value with
        | error invalid => rfl
        | ok selected => rw [Protocol.map_run_value, Protocol.map_run_value, tailValue]
      · simp only [cellsWithPoint, Bind.bind, Pure.pure, Functor.map]
        rw [Protocol.bind_run_trace, Protocol.bind_run_trace, values, traces]
        cases result : ((right entry).run rightOracle).value with
        | error invalid =>
            change ((right entry).run rightOracle).trace.map translate ++ [] =
              (((right entry).run rightOracle).trace ++ []).map translate
            rw [Append.append_nil, Append.append_nil]
        | ok selected =>
            rw [Protocol.map_run_trace, Protocol.map_run_trace, tailTrace, Map.map_append]

/-- Recorded point values and translated outer traces preserve both observations of the cell traversal. -/
theorem cellsWithPoint_run_trace {OuterQuestion OuterReply InnerQuestion InnerReply Transport Error : Type}
    {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (recorded : (entry : Entry prepared) → CheckedRecording OuterQuestion OuterReply InnerQuestion InnerReply
      Transport (Except Error (CachedPoint prepared cached entry)))
    (direct : (entry : Entry prepared) → Protocol InnerQuestion InnerReply
      (Except Error (CachedPoint prepared cached entry)))
    (outer : OuterQuestion → OuterReply) (inner : InnerQuestion → InnerReply)
    (translate : Basic.Exchange InnerQuestion InnerReply → Basic.Exchange OuterQuestion OuterReply)
    (agrees : ∀ entry, ((recorded entry).run outer).value = .ok ((direct entry).run inner))
    (traces : ∀ entry, ((recorded entry).run outer).trace = ((direct entry).run inner).trace.map translate) :
    ∀ entries, ((cellsWithPoint prepared cached recorded entries).run outer).trace =
      ((cellsWithPoint prepared cached direct entries).run inner).trace.map translate
  | [] => rfl
  | entry :: remaining => by
      simp only [cellsWithPoint, Bind.bind, Pure.pure, Functor.map]
      apply CheckedRecording.bind_run_trace_agreement _ _ _ _ outer inner translate (agrees entry) (traces entry)
      cases ((direct entry).run inner).value with
      | error invalid => rfl
      | ok selected =>
          exact CheckedRecording.map_run_trace_agreement _ _ _ outer inner translate
            (cellsWithPoint_run_trace prepared cached recorded direct outer inner translate agrees traces remaining)

/-- Construct certified cells from the same ordered cache hits and actual returned source points. -/
@[expose] def certifiedCells {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (entries : List (Entry prepared)) :
    Protocol (Entry prepared) (SourcePoint source)
      (Except (InvalidTag prepared) (CachedCells prepared cached entries)) :=
  cellsWithPoint prepared cached (cachedPoint prepared cached) entries

/-- Read one original occurrence from its retained bank or a checked finite request. -/
@[expose] def cachedPointRecordedWith {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} {OuterQuery OuterReply Error : Type}
    (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (forward : Entry prepared → Protocol OuterQuery OuterReply (Except Error (SourcePoint source)))
    (entry : Entry prepared) :
    CheckedRecording OuterQuery OuterReply (Entry prepared) (SourcePoint source) Error
      (Except (InvalidTag prepared) (CachedPoint prepared cached entry)) :=
  pointWithQuery prepared cached (CheckedRecording.query forward) entry

/-- Matching forwarded raw replies preserve the entire direct point execution, including tag failures. -/
theorem cachedPointRecordedWith_run {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} {OuterQuery OuterReply Error : Type}
    (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (forward : Entry prepared → Protocol OuterQuery OuterReply (Except Error (SourcePoint source)))
    (outer : OuterQuery → OuterReply) (inner : Entry prepared → SourcePoint source)
    (agrees : ∀ entry, ((forward entry).run outer).value = .ok (inner entry)) (entry : Entry prepared) :
    ((cachedPointRecordedWith prepared cached forward entry).run outer).value =
      .ok ((cachedPoint prepared cached entry).run inner) := by
  unfold cachedPointRecordedWith cachedPoint pointWithQuery
  cases found : SourcePoint.findCached cached entry.val.start with
  | some retained => rfl
  | none =>
      apply CheckedRecording.map_run_agreement
      rw [CheckedRecording.query_run_value, agrees]
      rfl

/-- Construct certified cells by traversing the actual finite occurrence list.

Cache hits are reused directly; a miss records the forwarded exchange and an
invalid tag stops the traversal before subsequent requests. -/
@[expose] def certifiedCellsRecordedWith {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} {OuterQuery OuterReply Error : Type}
    (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (forward : Entry prepared → Protocol OuterQuery OuterReply (Except Error (SourcePoint source))) :
    (entries : List (Entry prepared)) →
      CheckedRecording OuterQuery OuterReply (Entry prepared) (SourcePoint source) Error
        (Except (InvalidTag prepared) (CachedCells prepared cached entries)) :=
  cellsWithPoint prepared cached (cachedPointRecordedWith prepared cached forward)

/-- Matching raw forwarding preserves the complete direct finite cell execution and its failure prefix. -/
theorem certifiedCellsRecordedWith_run {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} {OuterQuery OuterReply Error : Type}
    (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (forward : Entry prepared → Protocol OuterQuery OuterReply (Except Error (SourcePoint source)))
    (outer : OuterQuery → OuterReply) (inner : Entry prepared → SourcePoint source)
    (agrees : ∀ entry, ((forward entry).run outer).value = .ok (inner entry)) (entries : List (Entry prepared)) :
    ((certifiedCellsRecordedWith prepared cached forward entries).run outer).value =
      .ok ((certifiedCells prepared cached entries).run inner) :=
  cellsWithPoint_run prepared cached (cachedPointRecordedWith prepared cached forward) (cachedPoint prepared cached)
    outer inner (cachedPointRecordedWith_run prepared cached forward outer inner agrees) entries

/-- Construct certified cells using a callback that retains its own source-stage execution.

The outer recording keeps each forwarded exchange, including an exchange that
returns a semantic failure. The source-stage trace is retained separately and
the first invalid tag or callback failure stops the finite traversal. -/
@[expose] def certifiedCellsRecordedUsing {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source}
    {OuterQuery OuterReply InnerQuery InnerReply Error SourceError StageQuery StageReply StageError : Type}
    (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (invalidTag : InvalidTag prepared → StageError)
    (forward : Entry prepared → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error
      (Except SourceError (Basic.Execution StageQuery StageReply (Except StageError (SourcePoint source))))) :
    (entries : List (Entry prepared)) →
      CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error
        (Except SourceError (Basic.Execution StageQuery StageReply
          (Except StageError (CachedCells prepared cached entries))))
  | [] => CheckedRecording.pure (.ok ⟨.ok ⟨[], rfl⟩, []⟩)
  | entry :: remaining =>
      let resume (point : CachedPoint prepared cached entry) (trace : Basic.Trace StageQuery StageReply) :=
        CheckedRecording.map (fun after => after.map fun execution =>
          ⟨execution.value.map (prependCell prepared cached entry remaining point), trace ++ execution.trace⟩)
          (certifiedCellsRecordedUsing prepared cached invalidTag forward remaining)
      match SourcePoint.findCached cached entry.val.start with
      | some retained => resume ⟨acquired prepared entry retained.val retained.property,
          acquired_eq_cached prepared cached entry retained.val retained.property⟩ []
      | none => CheckedRecording.bind (forward entry) fun returned => match returned with
        | .error failure => CheckedRecording.pure (.error failure)
        | .ok execution => match execution.value with
          | .error failure => CheckedRecording.pure (.ok ⟨.error failure, execution.trace⟩)
          | .ok reply =>
              if same : reply.point = entry.val.start then
                resume ⟨acquired prepared entry reply same, acquired_eq_cached prepared cached entry reply same⟩
                  execution.trace
              else CheckedRecording.pure (.ok ⟨.error (invalidTag ⟨entry, reply.point, same⟩), execution.trace⟩)

/-- Original replies at misses return all cells through the recorded callback. -/
theorem certifiedCellsRecordedUsing_original {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source}
    {OuterQuery OuterReply InnerQuery InnerReply Error SourceError StageQuery StageReply StageError : Type}
    (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (invalidTag : InvalidTag prepared → StageError)
    (forward : Entry prepared → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error
      (Except SourceError (Basic.Execution StageQuery StageReply (Except StageError (SourcePoint source)))))
    (oracle : OuterQuery → OuterReply)
    (answers : ∀ entry, SourcePoint.findCached cached entry.val.start = none → ∃ innerTrace stageTrace,
      ((forward entry).run oracle).value = .ok ⟨.ok ⟨.ok (originalReply prepared entry), stageTrace⟩, innerTrace⟩) :
    ∀ entries : List (Entry prepared), ∃ innerTrace stageTrace,
      ((certifiedCellsRecordedUsing prepared cached invalidTag forward entries).run oracle).value =
        .ok ⟨.ok ⟨.ok ⟨entries.map (SourceFrontier.rangeCellCached source cached prepared.partition
          (readingRange prepared.variation prepared.variationPositive.le)), rfl⟩, stageTrace⟩, innerTrace⟩
  | [] => ⟨[], [], rfl⟩
  | entry :: remaining => by
      obtain ⟨tailInner, tailStage, tail⟩ :=
        certifiedCellsRecordedUsing_original prepared cached invalidTag forward oracle answers remaining
      change ∃ innerTrace stageTrace, ((show CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Error
          (Except SourceError (Basic.Execution StageQuery StageReply
            (Except StageError (CachedCells prepared cached (entry :: remaining))))) from
        match SourcePoint.findCached cached entry.val.start with
        | some retained => CheckedRecording.map (fun after => after.map fun execution =>
            ⟨execution.value.map (prependCell prepared cached entry remaining
              ⟨acquired prepared entry retained.val retained.property,
                acquired_eq_cached prepared cached entry retained.val retained.property⟩),
              [] ++ execution.trace⟩)
            (certifiedCellsRecordedUsing prepared cached invalidTag forward remaining)
        | none => CheckedRecording.bind (forward entry) fun returned => match returned with
          | .error failure => CheckedRecording.pure (.error failure)
          | .ok execution => match execution.value with
            | .error failure => CheckedRecording.pure (.ok ⟨.error failure, execution.trace⟩)
            | .ok reply =>
                if same : reply.point = entry.val.start then
                  CheckedRecording.map (fun after => after.map fun tail =>
                    ⟨tail.value.map (prependCell prepared cached entry remaining
                      ⟨acquired prepared entry reply same, acquired_eq_cached prepared cached entry reply same⟩),
                      execution.trace ++ tail.trace⟩)
                    (certifiedCellsRecordedUsing prepared cached invalidTag forward remaining)
                else CheckedRecording.pure (.ok ⟨.error (invalidTag ⟨entry, reply.point, same⟩), execution.trace⟩)
        ).run oracle).value =
          .ok ⟨.ok ⟨.ok ⟨(entry :: remaining).map (SourceFrontier.rangeCellCached source cached
            prepared.partition (readingRange prepared.variation prepared.variationPositive.le)), rfl⟩,
            stageTrace⟩, innerTrace⟩
      cases found : SourcePoint.findCached cached entry.val.start with
      | some retained =>
          refine ⟨tailInner, tailStage, ?_⟩
          rw [CheckedRecording.map_run_value, tail]
          dsimp only [Except.map, List.nil_append]
          congr 3
          apply congrArg (fun cells : CachedCells prepared cached (entry :: remaining) =>
            (⟨.ok cells, tailStage⟩ : Basic.Execution StageQuery StageReply
              (Except StageError (CachedCells prepared cached (entry :: remaining)))))
          apply Subtype.ext
          simp only [prependCell, -eq_self, -iff_self]
          rw [acquired_eq_cached prepared cached entry retained.val retained.property]
          rfl
      | none =>
          obtain ⟨firstInner, firstStage, first⟩ := answers entry found
          refine ⟨firstInner ++ tailInner, firstStage ++ tailStage, ?_⟩
          rw [CheckedRecording.bind_run_success _ _ _ _ first]
          dsimp only
          have same : (originalReply prepared entry).point = entry.val.start := rfl
          rw [dite_eq_left same, CheckedRecording.map_run_value, tail]
          dsimp only [Except.map]
          congr 3
          apply congrArg (fun cells : CachedCells prepared cached (entry :: remaining) =>
            (⟨.ok cells, firstStage ++ tailStage⟩ : Basic.Execution StageQuery StageReply
              (Except StageError (CachedCells prepared cached (entry :: remaining)))))
          apply Subtype.ext
          simp only [prependCell, -eq_self, -iff_self]
          rw [acquired_eq_cached prepared cached entry (originalReply prepared entry) same]
          rfl

/-- Original replies at cache misses return the retained cache-selected point. -/
theorem cachedPointRecordedWith_original {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} {OuterQuery OuterReply Error : Type}
    (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (forward : Entry prepared → Protocol OuterQuery OuterReply (Except Error (SourcePoint source)))
    (oracle : OuterQuery → OuterReply)
    (answers : ∀ entry, SourcePoint.findCached cached entry.val.start = none →
      ((forward entry).run oracle).value = .ok (originalReply prepared entry))
    (entry : Entry prepared) :
    ∃ trace, ((cachedPointRecordedWith prepared cached forward entry).run oracle).value =
      .ok ⟨.ok ⟨SourcePoint.atStartCached source cached entry.val
        (prepared.partition.valid entry.val entry.property), rfl⟩, trace⟩ := by
  unfold cachedPointRecordedWith pointWithQuery
  cases found : SourcePoint.findCached cached entry.val.start with
  | some retained =>
      refine ⟨[], ?_⟩
      dsimp only
      change Except.ok (⟨.ok _, []⟩ : Basic.Execution (Entry prepared) (SourcePoint source)
        (Except (InvalidTag prepared) (CachedPoint prepared cached entry))) = _
      congr 3
      apply Subtype.ext
      exact acquired_eq_cached prepared cached entry retained.val retained.property
  | none =>
      refine ⟨[⟨entry, originalReply prepared entry⟩], ?_⟩
      dsimp only
      change ((CheckedRecording.map (checkPoint prepared cached entry)
        (CheckedRecording.query forward entry)).run oracle).value = _
      rw [CheckedRecording.map_run_value, CheckedRecording.query_run_value, answers entry found]
      dsimp only
      have same : (originalReply prepared entry).point = entry.val.start := rfl
      rw [checkPoint, dite_eq_left same]
      congr 3
      apply Subtype.ext
      exact acquired_eq_cached prepared cached entry (originalReply prepared entry) same

/-- Original replies at misses produce the complete certified cell list. -/
theorem certifiedCellsRecordedWith_original {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} {OuterQuery OuterReply Error : Type}
    (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (forward : Entry prepared → Protocol OuterQuery OuterReply (Except Error (SourcePoint source)))
    (oracle : OuterQuery → OuterReply)
    (answers : ∀ entry, SourcePoint.findCached cached entry.val.start = none →
      ((forward entry).run oracle).value = .ok (originalReply prepared entry)) :
    ∀ entries : List (Entry prepared), ∃ trace,
      ((certifiedCellsRecordedWith prepared cached forward entries).run oracle).value =
        .ok ⟨.ok ⟨entries.map (SourceFrontier.rangeCellCached source cached prepared.partition
          (readingRange prepared.variation prepared.variationPositive.le)), rfl⟩, trace⟩
  | [] => ⟨[], rfl⟩
  | entry :: remaining => by
      obtain ⟨firstTrace, first⟩ := cachedPointRecordedWith_original prepared cached forward oracle answers entry
      obtain ⟨tailTrace, tail⟩ := certifiedCellsRecordedWith_original prepared cached forward oracle answers remaining
      refine ⟨firstTrace ++ tailTrace, ?_⟩
      simp only [certifiedCellsRecordedWith, cellsWithPoint, Bind.bind, Pure.pure, Functor.map]
      change ((cellsWithPoint prepared cached (cachedPointRecordedWith prepared cached forward) remaining).run
        oracle).value = _ at tail
      rw [CheckedRecording.bind_run_success _ _ _ _ first]
      rw [CheckedRecording.map_run_value, tail]
      congr 3

/-- Original-source execution returns the exact selected cells with their retained construction certificate. -/
theorem certifiedCells_original {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} (prepared : Preparation modulus) (cached : List (SourcePoint source)) :
    ∀ entries : List (Entry prepared),
      ((certifiedCells prepared cached entries).run (originalReply prepared)).value =
        .ok ⟨entries.map (SourceFrontier.rangeCellCached source cached prepared.partition
          (readingRange prepared.variation prepared.variationPositive.le)), rfl⟩
  | [] => rfl
  | entry :: remaining => by
      simp only [certifiedCells, cellsWithPoint, Bind.bind, Pure.pure, Functor.map]
      rw [Protocol.bind_run_value, cachedPoint_original]
      rw [Protocol.map_run_value]
      have tail := certifiedCells_original prepared cached remaining
      change ((cellsWithPoint prepared cached (cachedPoint prepared cached) remaining).run
        (originalReply prepared)).value = _ at tail
      rw [tail]
      apply congrArg Except.ok
      apply Subtype.ext
      rfl

/-- Assemble the original complete continuous result from returned certified cells without rereading the source. -/
@[expose] def resultFromCells {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (returned : CachedCells prepared cached prepared.partition.intervals.attach) : Result modulus := by
  have cells_eq : returned.val = (prepared.frontierCached cached).cells := returned.property
  let frontier : SourceFrontier source :=
    { partition := prepared.partition
      cells := returned.val
      domains_eq := (congrArg (List.map (fun cell : IntegrationCell (SourcePoint source) => cell.item.interval))
        cells_eq).trans (prepared.frontierCached cached).domains_eq
      weight_eq := by
        intro cell member
        have original : cell ∈ (prepared.frontierCached cached).cells := cells_eq ▸ member
        exact (prepared.frontierCached cached).weight_eq cell original
      source_range := by
        intro cell member point lower upper
        have original : cell ∈ (prepared.frontierCached cached).cells := cells_eq ▸ member
        exact (prepared.frontierCached cached).source_range cell original point lower upper }
  have same : frontier = prepared.frontier :=
    (SourceFrontier.ext frontier (prepared.frontierCached cached) rfl cells_eq).trans
      (prepared.frontierCached_eq cached)
  exact ⟨prepared, frontier, same, same.symm ▸ prepared.frontier_width_lt⟩

/-- Any returned certified cells assemble to the actual original cache-aware producer result. -/
theorem resultFromCells_eq_build {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (cached : List (SourcePoint source)) (request : AccuracyRequest)
    (returned : CachedCells (Preparation.prepare modulus request) cached
      (Preparation.prepare modulus request).partition.intervals.attach) :
    resultFromCells (Preparation.prepare modulus request) cached returned = buildCached modulus cached request := by
  refine Result.ext _ _ ?_ ?_
  · rfl
  · refine SourceFrontier.ext _ _ ?_ ?_
    · rfl
    · exact returned.property

/-- A complete continuous result certified as the actual cache-aware producer output. -/
abbrev CertifiedResult {source : Fraction.Rational → Fraction.Rational} (modulus : Rational.Uniform.Modulus source)
    (cached : List (SourcePoint source)) (request : AccuracyRequest) :=
  {result : Result modulus // result = buildCached modulus cached request}

/-- Construct the original certified result from one retained preparation and its returned source points. -/
@[expose] def certifiedResultPrepared {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (cached : List (SourcePoint source)) (request : AccuracyRequest)
    (prepared : Preparation modulus) (same : prepared = Preparation.prepare modulus request) :
    Protocol (Entry prepared) (SourcePoint source)
      (Except (InvalidTag prepared) (CertifiedResult modulus cached request)) :=
  (certifiedCells prepared cached prepared.partition.intervals.attach).map fun returned =>
    returned.map fun cells =>
      ⟨resultFromCells prepared cached cells, by
        cases same
        exact resultFromCells_eq_build modulus cached request cells⟩

/-- Forward a complete certified result while retaining the actual supplied preparation and both traces. -/
@[expose] def certifiedResultRecordedPreparedWith {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (cached : List (SourcePoint source)) (request : AccuracyRequest)
    (prepared : Preparation modulus) (same : prepared = Preparation.prepare modulus request)
    {OuterQuery OuterReply Error : Type}
    (forward : Entry prepared → Protocol OuterQuery OuterReply (Except Error (SourcePoint source))) :
    CheckedRecording OuterQuery OuterReply (Entry prepared) (SourcePoint source) Error
      (Except (InvalidTag prepared) (CertifiedResult modulus cached request)) :=
  CheckedRecording.map (fun returned => returned.map fun cells =>
    ⟨resultFromCells prepared cached cells, by
      cases same
      exact resultFromCells_eq_build modulus cached request cells⟩)
    (certifiedCellsRecordedWith prepared cached forward prepared.partition.intervals.attach)

/-- Matching forwarding preserves the complete prepared result execution, including source-tag failures. -/
theorem certifiedResultRecordedPreparedWith_run {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (cached : List (SourcePoint source)) (request : AccuracyRequest)
    (prepared : Preparation modulus) (same : prepared = Preparation.prepare modulus request)
    {OuterQuery OuterReply Error : Type}
    (forward : Entry prepared → Protocol OuterQuery OuterReply (Except Error (SourcePoint source)))
    (outer : OuterQuery → OuterReply) (inner : Entry prepared → SourcePoint source)
    (agrees : ∀ entry, ((forward entry).run outer).value = .ok (inner entry)) :
    ((certifiedResultRecordedPreparedWith modulus cached request prepared same forward).run outer).value =
      .ok ((certifiedResultPrepared modulus cached request prepared same).run inner) := by
  unfold certifiedResultRecordedPreparedWith certifiedResultPrepared
  apply CheckedRecording.map_run_agreement
  exact certifiedCellsRecordedWith_run prepared cached forward outer inner agrees _

/-- Construct the certified source result from the finite checked occurrence traversal. -/
@[expose] def certifiedResultRecordedWith {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (cached : List (SourcePoint source)) (request : AccuracyRequest)
    {OuterQuery OuterReply Error : Type}
    (forward : Entry (Preparation.prepare modulus request) →
      Protocol OuterQuery OuterReply (Except Error (SourcePoint source))) :
    CheckedRecording OuterQuery OuterReply (Entry (Preparation.prepare modulus request)) (SourcePoint source) Error
      (Except (InvalidTag (Preparation.prepare modulus request)) (CertifiedResult modulus cached request)) :=
  certifiedResultRecordedPreparedWith modulus cached request (Preparation.prepare modulus request) rfl forward

/-- Original replies at misses return the certified cache-aware source result. -/
theorem certifiedResultRecordedWith_original {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (cached : List (SourcePoint source)) (request : AccuracyRequest)
    {OuterQuery OuterReply Error : Type}
    (forward : Entry (Preparation.prepare modulus request) →
      Protocol OuterQuery OuterReply (Except Error (SourcePoint source))) (oracle : OuterQuery → OuterReply)
    (answers : ∀ entry, SourcePoint.findCached cached entry.val.start = none →
      ((forward entry).run oracle).value = .ok (originalReply (Preparation.prepare modulus request) entry)) :
    ∃ trace, ((certifiedResultRecordedWith modulus cached request forward).run oracle).value =
      .ok ⟨.ok ⟨buildCached modulus cached request, rfl⟩, trace⟩ := by
  obtain ⟨trace, returned⟩ := certifiedCellsRecordedWith_original
    (Preparation.prepare modulus request) cached forward oracle answers _
  refine ⟨trace, ?_⟩
  rw [certifiedResultRecordedWith, certifiedResultRecordedPreparedWith, CheckedRecording.map_run_value, returned]
  congr 3

/-- Return the original producer result together with its exact cache-aware construction certificate. -/
@[expose] def certifiedResultComputation {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (cached : List (SourcePoint source)) (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    Protocol (Entry prepared) (SourcePoint source)
      (Except (InvalidTag prepared) (CertifiedResult modulus cached request)) :=
  certifiedResultPrepared modulus cached request (Preparation.prepare modulus request) rfl

/-- The certified result construction returns the exact original cache-aware result under its original source. -/
theorem certifiedResult_original {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (cached : List (SourcePoint source)) (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    ((certifiedResultComputation modulus cached request).run (originalReply prepared)).value =
      .ok ⟨buildCached modulus cached request, rfl⟩ := by
  let prepared := Preparation.prepare modulus request
  change ((certifiedResultComputation modulus cached request).run (originalReply prepared)).value = _
  unfold certifiedResultComputation certifiedResultPrepared
  rw [Protocol.map_run_value, certifiedCells_original]
  apply congrArg Except.ok
  apply Subtype.ext
  exact resultFromCells_eq_build modulus cached request _

/-- Construct the complete original result from cache hits and the actual returned exact source replies. -/
@[expose] def cachedResultComputation {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} (prepared : Preparation modulus) (cached : List (SourcePoint source)) :
    Protocol (Entry prepared) (SourcePoint source) (Except (InvalidTag prepared) (Result modulus)) :=
  (certifiedCells prepared cached prepared.partition.intervals.attach).map
    (fun returned => returned.map (resultFromCells prepared cached))

/-- Original-source execution returns the complete actual cache-aware continuous producer result. -/
theorem cachedResult_original {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (cached : List (SourcePoint source)) (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    ((cachedResultComputation prepared cached).run (originalReply prepared)).value =
      .ok (buildCached modulus cached request) := by
  let prepared := Preparation.prepare modulus request
  change ((cachedResultComputation prepared cached).run (originalReply prepared)).value = _
  unfold cachedResultComputation
  rw [Protocol.map_run_value, certifiedCells_original]
  apply congrArg Except.ok
  refine Result.ext _ _ ?_ ?_
  · rfl
  · refine SourceFrontier.ext _ _ ?_ ?_
    · rfl
    · rfl

/-- The complete result construction retains the same ordered source trace as its returned certified cells. -/
theorem cachedResult_trace {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (oracle : Entry prepared → SourcePoint source) :
    ((cachedResultComputation prepared cached).run oracle).trace =
      ((certifiedCells prepared cached prepared.partition.intervals.attach).run oracle).trace := by
  unfold cachedResultComputation
  rw [Protocol.map_run_trace]

/-- Exact replay returns the complete original cache-aware continuous result without source requests. -/
theorem cachedResult_replay {source : Fraction.Rational → Fraction.Rational}
    (modulus : Rational.Uniform.Modulus source) (cached : List (SourcePoint source)) (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    let program := cachedResultComputation prepared cached
    program.replayExact (program.run (originalReply prepared)).trace =
      .ok (.ok (buildCached modulus cached request)) := by
  let prepared := Preparation.prepare modulus request
  let program := cachedResultComputation prepared cached
  change program.replayExact (program.run (originalReply prepared)).trace = _
  rw [program.replayExact_run, cachedResult_original]

/-- Replies outside the executed cache-aware result trace preserve the complete result and ordered trace. -/
theorem cachedResult_payload_erasure {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} (prepared : Preparation modulus) (cached : List (SourcePoint source))
    {Payload : Type} (payload : Payload) (outside : Payload → Entry prepared → SourcePoint source) :
    let program := cachedResultComputation prepared cached
    program.run (Boundary.Trace.overlay (program.run (originalReply prepared)).trace
      (outside payload)) = program.run (originalReply prepared) :=
  (cachedResultComputation prepared cached).annotation_erasure (originalReply prepared) payload outside

/-- Original-source execution returns the actual cache-selected points in the original occurrence order. -/
theorem cachedComputation_original {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} (prepared : Preparation modulus) (cached : List (SourcePoint source)) :
    ∀ entries : List (Entry prepared),
      ((cachedComputation prepared cached entries).run (originalReply prepared)).value =
        .ok (entries.map (fun entry => (entry, SourcePoint.atStartCached source cached entry.val
          (prepared.partition.valid entry.val entry.property))))
  | [] => rfl
  | entry :: remaining => by
      change (((cachedPoint prepared cached entry).bind fun result =>
        match result with
        | .error invalid => .pure (.error invalid)
        | .ok point => (cachedComputation prepared cached remaining).map
            (fun after => after.map (fun rest => (entry, point.val) :: rest))).run
          (originalReply prepared)).value = _
      rw [Protocol.bind_run_value, cachedPoint_original]
      rw [Protocol.map_run_value, cachedComputation_original prepared cached remaining]
      rfl

/-- Original cached execution rebuilds the exact cells consumed by the actual prepared frontier. -/
theorem cached_original_cells {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} (prepared : Preparation modulus) (cached : List (SourcePoint source)) :
    (((cachedComputation prepared cached prepared.partition.intervals.attach).run
      (originalReply prepared)).value.map (List.map (cachedCell prepared))) =
        .ok (prepared.frontierCached cached).cells := by
  rw [cachedComputation_original]
  change Except.ok (((prepared.partition.intervals.attach.map fun entry =>
    (entry, SourcePoint.atStartCached source cached entry.val (prepared.partition.valid entry.val entry.property))).map
      (cachedCell prepared))) = _
  rw [Purelib.Data.List.Map.map_map]
  rfl

/-- Replaying the original cached trace rebuilds the same complete prepared cell list without source requests. -/
theorem cached_replay_cells {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} (prepared : Preparation modulus) (cached : List (SourcePoint source)) :
    let program := cachedComputation prepared cached prepared.partition.intervals.attach
    ((program.replayExact (program.run (originalReply prepared)).trace).map
      (fun result => result.map (List.map (cachedCell prepared)))) =
        .ok (.ok (prepared.frontierCached cached).cells) := by
  let program := cachedComputation prepared cached prepared.partition.intervals.attach
  change (program.replayExact (program.run (originalReply prepared)).trace).map
    (fun result => result.map (List.map (cachedCell prepared))) = _
  rw [program.replayExact_run]
  change Except.ok (((program.run (originalReply prepared)).value).map (List.map (cachedCell prepared))) = _
  rw [cached_original_cells]

/-- Changes outside the actual cached-source requests preserve the complete ordered execution. -/
theorem cached_payload_erasure {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} (prepared : Preparation modulus) (cached : List (SourcePoint source))
    {Payload : Type} (payload : Payload) (outside : Payload → Entry prepared → SourcePoint source) :
    let program := cachedComputation prepared cached prepared.partition.intervals.attach
    program.run (Boundary.Trace.overlay (program.run (originalReply prepared)).trace
      (outside payload)) =
      program.run (originalReply prepared) :=
  (cachedComputation prepared cached prepared.partition.intervals.attach).annotation_erasure
    (originalReply prepared) payload outside

/-- A cache hit produces no displayed source request for the actual original partition occurrence. -/
theorem cachedPoint_hit_trace {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (entry : Entry prepared) (retained : {point : SourcePoint source // point.point = entry.val.start})
    (found : SourcePoint.findCached cached entry.val.start = some retained)
    (oracle : Entry prepared → SourcePoint source) :
    ((cachedPoint prepared cached entry).run oracle).trace = [] := by
  unfold cachedPoint pointWithQuery
  rewrite [found]
  rfl

/-- A cache miss makes exactly one displayed source request, including when the returned tag is invalid. -/
theorem cachedPoint_miss_trace {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (entry : Entry prepared) (missing : SourcePoint.findCached cached entry.val.start = none)
    (oracle : Entry prepared → SourcePoint source) :
    ((cachedPoint prepared cached entry).run oracle).trace = [⟨entry, oracle entry⟩] := by
  unfold cachedPoint pointWithQuery
  rw [missing]
  change ((Protocol.map (checkPoint prepared cached entry) (Protocol.query entry)).run oracle).trace = _
  rw [Protocol.map_run_trace]
  rfl

/-- A cache miss with the wrong returned tag reports that exact finite obstruction. -/
theorem cachedPoint_invalid {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (entry : Entry prepared) (missing : SourcePoint.findCached cached entry.val.start = none)
    (oracle : Entry prepared → SourcePoint source) (different : (oracle entry).point ≠ entry.val.start) :
    ((cachedPoint prepared cached entry).run oracle).value =
      .error ⟨entry, (oracle entry).point, different⟩ := by
  unfold cachedPoint pointWithQuery
  rw [missing]
  change ((Protocol.map (checkPoint prepared cached entry) (Protocol.query entry)).run oracle).value = _
  rw [Protocol.map_run_value]
  change checkPoint prepared cached entry (oracle entry) = _
  rw [checkPoint, dite_eq_right different]

/-- An invalid first reply stops the cached computation before requesting any later interval. -/
theorem cachedComputation_invalid_first {source : Fraction.Rational → Fraction.Rational}
    {modulus : Rational.Uniform.Modulus source} (prepared : Preparation modulus) (cached : List (SourcePoint source))
    (entry : Entry prepared) (remaining : List (Entry prepared))
    (missing : SourcePoint.findCached cached entry.val.start = none)
    (oracle : Entry prepared → SourcePoint source) (different : (oracle entry).point ≠ entry.val.start) :
    ((cachedComputation prepared cached (entry :: remaining)).run oracle).value =
        .error ⟨entry, (oracle entry).point, different⟩ ∧
      ((cachedComputation prepared cached (entry :: remaining)).run oracle).trace =
        [⟨entry, oracle entry⟩] := by
  constructor
  · change (((cachedPoint prepared cached entry).bind fun result =>
      match result with
      | .error invalid => .pure (.error invalid)
      | .ok point => (cachedComputation prepared cached remaining).map
          (fun after => after.map (fun rest => (entry, point.val) :: rest))).run oracle).value = _
    rw [Protocol.bind_run_value,
      cachedPoint_invalid prepared cached entry missing oracle different]
    rfl
  · change (((cachedPoint prepared cached entry).bind fun result =>
      match result with
      | .error invalid => .pure (.error invalid)
      | .ok point => (cachedComputation prepared cached remaining).map
          (fun after => after.map (fun rest => (entry, point.val) :: rest))).run oracle).trace = _
    rw [Protocol.bind_run_trace,
      cachedPoint_invalid prepared cached entry missing oracle different,
      cachedPoint_miss_trace prepared cached entry missing oracle]
    rfl

/-- The complete original trace is the ordered prepared intervals paired with their original source replies. -/
theorem original_trace {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) :
    ((computation prepared).run (originalReply prepared)).trace =
      prepared.partition.intervals.attach.map (fun entry => ⟨entry, originalReply prepared entry⟩) :=
  Protocol.queryList_run_trace (originalReply prepared) prepared.partition.intervals.attach

/-- Original-source execution rebuilds exactly the cells used by the original exact-source frontier. -/
theorem original_cells {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) :
    (((computation prepared).run (originalReply prepared)).value.map (cachedCell prepared)) =
      prepared.frontier.cells := by
  unfold computation
  rw [Protocol.queryList_run_value, Purelib.Data.List.Map.map_map]
  rfl

/-- Exact replay of recorded source reads returns the same complete retained replies. -/
theorem recorded_replay {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) :
    (computation prepared).replayExact
        ((computation prepared).run (originalReply prepared)).trace =
      .ok ((computation prepared).run (originalReply prepared)).value :=
  (computation prepared).replayExact_run (originalReply prepared)

/-- Rebuilding from exact replay recovers the original complete cell list without source calls. -/
theorem replay_cells {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) :
    ((computation prepared).replayExact
      ((computation prepared).run (originalReply prepared)).trace).map (List.map (cachedCell prepared)) =
        .ok prepared.frontier.cells := by
  rw [recorded_replay]
  change Except.ok (((computation prepared).run (originalReply prepared)).value.map
    (cachedCell prepared)) = Except.ok prepared.frontier.cells
  rw [original_cells]

/-- Replies outside the recorded exact-source trace do not change the complete original execution. -/
theorem payload_erasure {source : Fraction.Rational → Fraction.Rational} {modulus : Rational.Uniform.Modulus source}
    (prepared : Preparation modulus) {Payload : Type} (payload : Payload)
    (outside : Payload → Entry prepared → SourcePoint source) :
    (computation prepared).run (Boundary.Trace.overlay
      ((computation prepared).run (originalReply prepared)).trace (outside payload)) =
        (computation prepared).run (originalReply prepared) :=
  (computation prepared).annotation_erasure (originalReply prepared) payload outside

end Purelib.Integration.SourceFrontier.Continuous.Observation

end
