module
public import Purelib.Integration.Cell.Source
public import Purelib.Computation.Query.Boundary
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Observing finite source-derived range frontiers

A finite partition, its range constructor and its source-validity law are
fixed inputs. Source requests expose only missing rational interval-start
readings. Returned points build the same ordered source-derived cells and
frontier as the original cached range construction.
-/

public section

namespace Purelib.Integration.SourceFrontier.Observation

universe u

open Purelib.Computation.Query
open Purelib.Data.Rat
open Purelib.Integration.Partition

/-- One exact occurrence of an interval in the original finite partition. -/
abbrev Entry (partition : Unit.Normalized) := {interval // interval ∈ partition.intervals}

/-- The source-admission law required by the original range-frontier constructor. -/
abbrev RangeValid (source : Fraction.Rational → Fraction.Rational) (partition : Unit.Normalized)
    (range : SourcePoint source → Purelib.Data.Rat.Interval) :=
  ∀ (interval : Partition.Interval) (member : interval ∈ partition.intervals) (point : Fraction.Rational),
    interval.start ≤ point → point ≤ interval.finish →
      (range (SourcePoint.atStart source interval (partition.valid interval member))).Contains (source point)

set_option genInjectivity false in
/-- A source reply at a tag other than the requested original interval start. -/
structure InvalidTag (partition : Unit.Normalized) where
  /-- The original interval occurrence whose start was requested. -/ entry : Entry partition
  /-- The rational tag actually returned. -/ reported : Fraction.Rational
  /-- The reported tag differs from the requested start. -/ different : reported ≠ entry.val.start

constructive_injectivity InvalidTag

/-- The original source observation at an actual partition occurrence. -/
@[expose] def originalReply (source : Fraction.Rational → Fraction.Rational) (partition : Unit.Normalized)
    (entry : Entry partition) : SourcePoint source :=
  SourcePoint.atStart source entry.val (partition.valid entry.val entry.property)

/-- Retain the supplied source reply at its matching original interval occurrence. -/
@[expose] def acquired {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (entry : Entry partition) (reply : SourcePoint source) (same : reply.point = entry.val.start) :
    SourcePoint source :=
  ⟨entry.val, entry.val.start, le_rfl, (partition.valid entry.val entry.property).2.1.le,
    reply.reading, reply.reading_eq.trans (congrArg source same)⟩

/-- A returned matching point is exactly the original cache-selected interval-start observation. -/
theorem acquired_eq_cached {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (cached : List (SourcePoint source)) (entry : Entry partition) (reply : SourcePoint source)
    (same : reply.point = entry.val.start) :
    acquired partition entry reply same =
      SourcePoint.atStartCached source cached entry.val (partition.valid entry.val entry.property) := by
  unfold acquired SourcePoint.atStartCached
  simp only [-eq_self, -iff_self, SourcePoint.readCached_eq, reply.reading_eq, same]
  rfl

/-- A returned exact point certified as the cache-selected original interval-start observation. -/
abbrev CachedPoint {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (cached : List (SourcePoint source)) (entry : Entry partition) :=
  {point : SourcePoint source // point = SourcePoint.atStartCached source cached entry.val
    (partition.valid entry.val entry.property)}

/-- Check a returned tag and retain the same reading at the original interval occurrence. -/
@[expose] def checkPoint {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (cached : List (SourcePoint source)) (entry : Entry partition) (reply : SourcePoint source) :
    Except (InvalidTag partition) (CachedPoint partition cached entry) :=
  if same : reply.point = entry.val.start then .ok ⟨acquired partition entry reply same,
    acquired_eq_cached partition cached entry reply same⟩
  else .error ⟨entry, reply.point, same⟩

/-- Select a retained point or use the supplied request once at a cache miss.

The original interval occurrence selects the saved point. A requested reply
is checked and its actual reading is retained by the point constructor. -/
@[expose] def pointWithQuery {M : Type → Type u} [Monad M]
    {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (cached : List (SourcePoint source)) (query : Entry partition → M (SourcePoint source))
    (entry : Entry partition) : M (Except (InvalidTag partition) (CachedPoint partition cached entry)) :=
  match SourcePoint.findCached cached entry.val.start with
  | some retained => pure (.ok ⟨acquired partition entry retained.val retained.property,
      acquired_eq_cached partition cached entry retained.val retained.property⟩)
  | none => checkPoint partition cached entry <$> query entry

/-- Reuse a saved point at the original interval start or request its exact rational reading. -/
@[expose] def cachedPoint {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (cached : List (SourcePoint source)) (entry : Entry partition) :
    Protocol (Entry partition) (SourcePoint source)
      (Except (InvalidTag partition) (CachedPoint partition cached entry)) :=
  pointWithQuery partition cached Protocol.query entry

/-- The original source returns the exact cache-selected point for one original occurrence. -/
theorem cachedPoint_original {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (cached : List (SourcePoint source)) (entry : Entry partition) :
    ((cachedPoint partition cached entry).run (originalReply source partition)).value =
      .ok ⟨SourcePoint.atStartCached source cached entry.val (partition.valid entry.val entry.property), rfl⟩ := by
  unfold cachedPoint pointWithQuery
  cases found : SourcePoint.findCached cached entry.val.start with
  | some retained =>
      apply congrArg Except.ok
      apply Subtype.ext
      exact acquired_eq_cached partition cached entry retained.val retained.property
  | none =>
      change ((Protocol.map (checkPoint partition cached entry) (Protocol.query entry)).run
        (originalReply source partition)).value = _
      rw [Protocol.map_run_value]
      have same : (originalReply source partition entry).point = entry.val.start := rfl
      change checkPoint partition cached entry (originalReply source partition entry) = _
      rw [checkPoint, dite_eq_left same]
      apply congrArg Except.ok
      apply Subtype.ext
      exact acquired_eq_cached partition cached entry (originalReply source partition entry) same

/-- Build the original interval's source-derived range from the same returned exact point. -/
@[expose] def returnedCell {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (range : SourcePoint source → Purelib.Data.Rat.Interval) (entry : Entry partition) (point : SourcePoint source) :
    IntegrationCell (SourcePoint source) :=
  let bound := range point
  { item := point
    weight := entry.val.signedLength
    weight_nonnegative := (Partition.Interval.signedLength_pos (partition.valid entry.val entry.property)).le
    lower := bound.lower
    upper := bound.upper
    range_valid := bound.valid }

/-- Ordered returned cells certified against the original cache-selected range cells. -/
abbrev Cells {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (range : SourcePoint source → Purelib.Data.Rat.Interval) (cached : List (SourcePoint source))
    (entries : List (Entry partition)) :=
  {cells : List (IntegrationCell (SourcePoint source)) //
    cells = entries.map (rangeCellCached source cached partition range)}

/-- Prepend one returned point cell to the already returned certified cells. -/
@[expose] def prepend {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (range : SourcePoint source → Purelib.Data.Rat.Interval) (cached : List (SourcePoint source))
    (entry : Entry partition) (remaining : List (Entry partition)) (point : CachedPoint partition cached entry)
    (tail : Cells partition range cached remaining) : Cells partition range cached (entry :: remaining) := by
  have same : returnedCell partition range entry point.val = rangeCellCached source cached partition range entry := by
    rw [point.property]
    rfl
  exact ⟨returnedCell partition range entry point.val :: tail.val, congrArg₂ List.cons same tail.property⟩

/-- Assemble the finite occurrence list through the supplied checked point operation.

The input list fixes the traversal for both direct and recorded execution.
Each branch consumes the actual returned point and certified remaining cells,
with an invalid result stopping before any later request. -/
@[expose] def cellsWithPoint {M : Type → Type u} [Monad M] {Error : Type}
    {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (range : SourcePoint source → Purelib.Data.Rat.Interval) (cached : List (SourcePoint source))
    (point : (entry : Entry partition) → M (Except Error (CachedPoint partition cached entry))) :
    (entries : List (Entry partition)) → M (Except Error (Cells partition range cached entries))
  | [] => pure (.ok ⟨[], rfl⟩)
  | entry :: remaining => do
      let result ← point entry
      match result with
      | .error invalid => pure (.error invalid)
      | .ok selected =>
          (fun after => after.map (prepend partition range cached entry remaining selected)) <$>
            cellsWithPoint partition range cached point remaining

/-- Point agreement preserves the complete cell result and ordered inner exchanges. -/
theorem cellsWithPoint_agreement {OuterQuery OuterReply InnerQuery InnerReply Transport Error : Type}
    {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (range : SourcePoint source → Purelib.Data.Rat.Interval) (cached : List (SourcePoint source))
    (recorded : (entry : Entry partition) → CheckedRecording OuterQuery OuterReply InnerQuery InnerReply
      Transport (Except Error (CachedPoint partition cached entry)))
    (direct : (entry : Entry partition) → Protocol InnerQuery InnerReply
      (Except Error (CachedPoint partition cached entry)))
    (outer : OuterQuery → OuterReply) (inner : InnerQuery → InnerReply)
    (agrees : ∀ entry, ((recorded entry).run outer).value = .ok ((direct entry).run inner)) :
    ∀ entries, ((cellsWithPoint partition range cached recorded entries).run outer).value =
      .ok ((cellsWithPoint partition range cached direct entries).run inner)
  | [] => rfl
  | entry :: remaining => by
      change ((CheckedRecording.bind (recorded entry) (fun result => match result with
        | .error invalid => CheckedRecording.pure (.error invalid)
        | .ok selected => CheckedRecording.map
            (fun (after : Except Error (Cells partition range cached remaining)) =>
              after.map (prepend partition range cached entry remaining selected))
            (cellsWithPoint partition range cached recorded remaining))).run outer).value =
        .ok (((direct entry).bind fun result => match result with
          | .error invalid => .pure (.error invalid)
          | .ok selected => (cellsWithPoint partition range cached direct remaining).map fun after =>
              after.map (prepend partition range cached entry remaining selected)).run inner)
      apply CheckedRecording.bind_run_agreement _ _ _ _ outer inner (agrees entry)
      cases ((direct entry).run inner).value with
      | error invalid => rfl
      | ok selected =>
          exact CheckedRecording.map_run_agreement _ _ _ outer inner
            (cellsWithPoint_agreement partition range cached recorded direct outer inner agrees remaining)

/-- Observe the ordered original partition occurrences, stopping at the first wrong source tag. -/
@[expose] def cells {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (range : SourcePoint source → Purelib.Data.Rat.Interval) (cached : List (SourcePoint source))
    (entries : List (Entry partition)) : Protocol (Entry partition) (SourcePoint source)
      (Except (InvalidTag partition) (Cells partition range cached entries)) :=
  cellsWithPoint partition range cached (cachedPoint partition cached) entries

/-- Select a saved point or retain both traces of a supplied checked request. -/
@[expose] def cachedPointRecordedWith {source : Fraction.Rational → Fraction.Rational}
    {OuterQuery OuterReply Error : Type} (partition : Unit.Normalized) (cached : List (SourcePoint source))
    (forward : Entry partition → Protocol OuterQuery OuterReply (Except Error (SourcePoint source)))
    (entry : Entry partition) :
    CheckedRecording OuterQuery OuterReply (Entry partition) (SourcePoint source) Error
      (Except (InvalidTag partition) (CachedPoint partition cached entry)) :=
  pointWithQuery partition cached (CheckedRecording.query forward) entry

/-- Matching raw forwarding preserves the direct point execution, including an invalid tag. -/
theorem cachedPointRecordedWith_agreement {source : Fraction.Rational → Fraction.Rational}
    {OuterQuery OuterReply Error : Type} (partition : Unit.Normalized) (cached : List (SourcePoint source))
    (forward : Entry partition → Protocol OuterQuery OuterReply (Except Error (SourcePoint source)))
    (outer : OuterQuery → OuterReply) (inner : Entry partition → SourcePoint source)
    (agrees : ∀ entry, ((forward entry).run outer).value = .ok (inner entry)) (entry : Entry partition) :
    ((cachedPointRecordedWith partition cached forward entry).run outer).value =
      .ok ((cachedPoint partition cached entry).run inner) := by
  unfold cachedPointRecordedWith cachedPoint pointWithQuery
  cases found : SourcePoint.findCached cached entry.val.start with
  | some retained => rfl
  | none =>
      apply CheckedRecording.map_run_agreement
      rw [CheckedRecording.query_run_value, agrees]
      rfl

/-- Traverse the original finite occurrence list through checked forwarded requests.

Cache hits retain the saved points. Misses preserve actual forwarded replies
and inner exchanges; a source-tag error or transport failure stops the
remaining traversal. The outer protocol retains work that produced a failure. -/
@[expose] def cellsRecordedWith {source : Fraction.Rational → Fraction.Rational}
    {OuterQuery OuterReply Error : Type} (partition : Unit.Normalized)
    (range : SourcePoint source → Purelib.Data.Rat.Interval) (cached : List (SourcePoint source))
    (forward : Entry partition → Protocol OuterQuery OuterReply (Except Error (SourcePoint source)))
    (entries : List (Entry partition)) :
    CheckedRecording OuterQuery OuterReply (Entry partition) (SourcePoint source) Error
      (Except (InvalidTag partition) (Cells partition range cached entries)) :=
  cellsWithPoint partition range cached (cachedPointRecordedWith partition cached forward) entries

/-- Matching forwarding preserves the complete direct cell execution and its failure prefix. -/
theorem cellsRecordedWith_agreement {source : Fraction.Rational → Fraction.Rational}
    {OuterQuery OuterReply Error : Type} (partition : Unit.Normalized)
    (range : SourcePoint source → Purelib.Data.Rat.Interval) (cached : List (SourcePoint source))
    (forward : Entry partition → Protocol OuterQuery OuterReply (Except Error (SourcePoint source)))
    (outer : OuterQuery → OuterReply) (inner : Entry partition → SourcePoint source)
    (agrees : ∀ entry, ((forward entry).run outer).value = .ok (inner entry)) (entries : List (Entry partition)) :
    ((cellsRecordedWith partition range cached forward entries).run outer).value =
      .ok ((cells partition range cached entries).run inner) :=
  cellsWithPoint_agreement partition range cached (cachedPointRecordedWith partition cached forward)
    (cachedPoint partition cached) outer inner
    (cachedPointRecordedWith_agreement partition cached forward outer inner agrees) entries

/-- Original execution returns every original cache-selected range cell in order. -/
theorem cells_original {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (range : SourcePoint source → Purelib.Data.Rat.Interval) (cached : List (SourcePoint source)) :
    ∀ entries : List (Entry partition),
      ((cells partition range cached entries).run (originalReply source partition)).value =
        .ok ⟨entries.map (rangeCellCached source cached partition range), rfl⟩
  | [] => rfl
  | entry :: remaining => by
      simp only [cells, cellsWithPoint, Bind.bind, Pure.pure, Functor.map]
      rw [Protocol.bind_run_value, cachedPoint_original, Protocol.map_run_value]
      have tail := cells_original partition range cached remaining
      change ((cellsWithPoint partition range cached (cachedPoint partition cached) remaining).run
        (originalReply source partition)).value = _ at tail
      rw [tail]
      apply congrArg Except.ok
      apply Subtype.ext
      rfl

/-- Build a complete source frontier directly from its returned, certified original cells. -/
@[expose] def frontierFromCells {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (range : SourcePoint source → Purelib.Data.Rat.Interval) (valid : RangeValid source partition range)
    (cached : List (SourcePoint source)) (returned : Cells partition range cached partition.intervals.attach) :
    SourceFrontier source := by
  let original := ofRangesCached source cached partition range valid
  have cells_eq : returned.val = original.cells := returned.property
  exact
    { partition := partition
      cells := returned.val
      domains_eq := (congrArg (List.map (fun cell : IntegrationCell (SourcePoint source) => cell.item.interval))
        cells_eq).trans original.domains_eq
      weight_eq := by
        intro cell member
        exact original.weight_eq cell (cells_eq ▸ member)
      source_range := by
        intro cell member point lower upper
        exact original.source_range cell (cells_eq ▸ member) point lower upper }

/-- Returned cells assemble into the exact original cache-aware source frontier. -/
theorem frontierFromCells_eq {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (range : SourcePoint source → Purelib.Data.Rat.Interval) (valid : RangeValid source partition range)
    (cached : List (SourcePoint source)) (returned : Cells partition range cached partition.intervals.attach) :
    frontierFromCells partition range valid cached returned = ofRangesCached source cached partition range valid :=
  SourceFrontier.ext _ _ rfl returned.property

/-- A returned source frontier certified as the original cache-aware range construction. -/
abbrev CertifiedFrontier {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (range : SourcePoint source → Purelib.Data.Rat.Interval) (valid : RangeValid source partition range)
    (cached : List (SourcePoint source)) :=
  {frontier : SourceFrontier source // frontier = ofRangesCached source cached partition range valid}

/-- Observe the complete original cache-aware source-derived range frontier. -/
@[expose] def computation {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (range : SourcePoint source → Purelib.Data.Rat.Interval) (valid : RangeValid source partition range)
    (cached : List (SourcePoint source)) : Protocol (Entry partition) (SourcePoint source)
      (Except (InvalidTag partition) (CertifiedFrontier partition range valid cached)) :=
  (cells partition range cached partition.intervals.attach).map fun returned =>
    returned.map fun result => ⟨frontierFromCells partition range valid cached result,
      frontierFromCells_eq partition range valid cached result⟩

/-- Forward the original range-frontier construction while retaining its actual inner execution.

The same finite point and cell branch logic constructs the frontier. Checked
forwarding retains its own outer trace and distinguishes transport failure
from the original typed invalid-tag result. -/
@[expose] def computationRecordedWith {source : Fraction.Rational → Fraction.Rational}
    {OuterQuery OuterReply Error : Type} (partition : Unit.Normalized)
    (range : SourcePoint source → Purelib.Data.Rat.Interval) (valid : RangeValid source partition range)
    (cached : List (SourcePoint source))
    (forward : Entry partition → Protocol OuterQuery OuterReply (Except Error (SourcePoint source))) :
    CheckedRecording OuterQuery OuterReply (Entry partition) (SourcePoint source) Error
      (Except (InvalidTag partition) (CertifiedFrontier partition range valid cached)) :=
  CheckedRecording.map (fun returned => returned.map fun result =>
    ⟨frontierFromCells partition range valid cached result,
      frontierFromCells_eq partition range valid cached result⟩)
    (cellsRecordedWith partition range cached forward partition.intervals.attach)

/-- Matching forwarding preserves the complete direct frontier execution for every inner oracle. -/
theorem computationRecordedWith_agreement {source : Fraction.Rational → Fraction.Rational}
    {OuterQuery OuterReply Error : Type} (partition : Unit.Normalized)
    (range : SourcePoint source → Purelib.Data.Rat.Interval) (valid : RangeValid source partition range)
    (cached : List (SourcePoint source))
    (forward : Entry partition → Protocol OuterQuery OuterReply (Except Error (SourcePoint source)))
    (outer : OuterQuery → OuterReply) (inner : Entry partition → SourcePoint source)
    (agrees : ∀ entry, ((forward entry).run outer).value = .ok (inner entry)) :
    ((computationRecordedWith partition range valid cached forward).run outer).value =
      .ok ((computation partition range valid cached).run inner) := by
  unfold computationRecordedWith computation
  apply CheckedRecording.map_run_agreement
  exact cellsRecordedWith_agreement partition range cached forward outer inner agrees _

/-- Original-source execution returns the complete original cache-aware range frontier. -/
theorem computation_original {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (range : SourcePoint source → Purelib.Data.Rat.Interval) (valid : RangeValid source partition range)
    (cached : List (SourcePoint source)) :
    ((computation partition range valid cached).run (originalReply source partition)).value =
      .ok ⟨ofRangesCached source cached partition range valid, rfl⟩ := by
  unfold computation
  rw [Protocol.map_run_value, cells_original]
  apply congrArg Except.ok
  apply Subtype.ext
  exact frontierFromCells_eq partition range valid cached _

/-- Exact replay recovers the complete original range frontier without repeating source requests. -/
theorem computation_replay {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (range : SourcePoint source → Purelib.Data.Rat.Interval) (valid : RangeValid source partition range)
    (cached : List (SourcePoint source)) :
    (computation partition range valid cached).replayExact
      ((computation partition range valid cached).run (originalReply source partition)).trace =
        .ok (.ok ⟨ofRangesCached source cached partition range valid, rfl⟩) := by
  rw [(computation partition range valid cached).replayExact_run, computation_original]

/-- Replies outside the displayed range-frontier trace preserve its complete result and ordered trace. -/
theorem payload_erasure {source : Fraction.Rational → Fraction.Rational} (partition : Unit.Normalized)
    (range : SourcePoint source → Purelib.Data.Rat.Interval) (valid : RangeValid source partition range)
    (cached : List (SourcePoint source)) {Payload : Type} (payload : Payload)
    (outside : Payload → Entry partition → SourcePoint source) :
    (computation partition range valid cached).run (Boundary.Trace.overlay
      ((computation partition range valid cached).run (originalReply source partition)).trace
      (outside payload)) =
      (computation partition range valid cached).run (originalReply source partition) :=
  (computation partition range valid cached).annotation_erasure
    (originalReply source partition) payload outside

end Purelib.Integration.SourceFrontier.Observation

end
