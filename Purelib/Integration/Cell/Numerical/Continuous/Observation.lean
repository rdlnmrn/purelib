module
public import Purelib.Integration.Cell.Numerical.Continuous
public import Purelib.Computation.Query.Boundary
import Purelib.Data.List.Map
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Observing the original continuous numerical point requests

The exact prepared partition supplies the ordered query list. Each reply is
the original numerical point state and cached interval. Rebuilding cells
uses those replies directly; it does not rerun the point processes.
-/

public section

namespace Purelib.Integration.NumericalFrontier.Continuous.Observation

open Purelib.Approximation
open Purelib.Computation.Query
open Purelib.Data.Rat

universe u v w x y

/-- One original interval occurrence in the prepared partition. -/
abbrev Entry {source : Fraction.Rational → BoundProcess} {modulus : Rational.Uniform.Numerical source}
    (prepared : Preparation modulus) := {interval // interval ∈ prepared.partition.intervals}

/-- The original finite point-request construction over the prepared partition. -/
@[expose] def computation {source : Fraction.Rational → BoundProcess} {modulus : Rational.Uniform.Numerical source}
    (prepared : Preparation modulus) :
    Protocol (Entry prepared) (NumericalPoint source) (List (Entry prepared × NumericalPoint source)) :=
  Protocol.queryList prepared.partition.intervals.attach

/-- Run the original point process at an actual retained partition occurrence. -/
@[expose] def originalReply {source : Fraction.Rational → BoundProcess} {modulus : Rational.Uniform.Numerical source}
    (prepared : Preparation modulus) (entry : Entry prepared) : NumericalPoint source :=
  NumericalPoint.atStart source entry.val (prepared.partition.valid entry.val entry.property) prepared.pointRequest

/-- Rebuild one cell from its original interval occurrence and already-returned numerical point. -/
@[expose] def cachedCell {source : Fraction.Rational → BoundProcess} {modulus : Rational.Uniform.Numerical source}
    (prepared : Preparation modulus) (entry : Entry prepared × NumericalPoint source) :
    IntegrationCell (NumericalPoint source) :=
  let bound := readingRange prepared.variation prepared.variationPositive.le entry.2
  { item := entry.2
    weight := entry.1.val.signedLength
    weight_nonnegative :=
      (Partition.Interval.signedLength_pos (prepared.partition.valid entry.1.val entry.1.property)).le
    lower := bound.lower
    upper := bound.upper
    range_valid := bound.valid }

/-- A point certified as the actual observation selected for one original interval occurrence. -/
abbrev CachedPoint {source : Fraction.Rational → BoundProcess} {modulus : Rational.Uniform.Numerical source}
    (prepared : Preparation modulus) (cached : List (NumericalPoint source)) (entry : Entry prepared) :=
  {point : NumericalPoint source // point = (prepared.cachedStart cached entry).val}

set_option genInjectivity false in
/-- A numerical point reply retaining its original interval occurrence and actual selected process state. -/
structure CachedReply {source : Fraction.Rational → BoundProcess} {modulus : Rational.Uniform.Numerical source}
    (prepared : Preparation modulus) (cached : List (NumericalPoint source)) where
  /-- The original interval occurrence for which this point was requested. -/ entry : Entry prepared
  /-- The actual selected point and its exact relation to the retained bank. -/ point :
    CachedPoint prepared cached entry

constructive_injectivity CachedReply

set_option genInjectivity false in
/-- A numerical reply for an occurrence other than the one actually requested. -/
structure InvalidEntry {source : Fraction.Rational → BoundProcess} {modulus : Rational.Uniform.Numerical source}
    (prepared : Preparation modulus) where
  /-- The original requested interval occurrence. -/ requested : Entry prepared
  /-- The original interval occurrence reported by the reply. -/ reported : Entry prepared
  /-- The reported occurrence differs from the requested one. -/ different : reported ≠ requested

constructive_injectivity InvalidEntry

/-- Run the original point process for a displayed interval occurrence and retain its exact predecessor. -/
@[expose] def originalCachedReply {source : Fraction.Rational → BoundProcess}
    {modulus : Rational.Uniform.Numerical source} (prepared : Preparation modulus)
    (cached : List (NumericalPoint source))
    (entry : Entry prepared) : CachedReply prepared cached :=
  ⟨entry, ⟨(prepared.cachedStart cached entry).val, rfl⟩⟩

/-- Check that a returned cached point belongs to the actual requested occurrence.

Success retains the same returned point and its selected-state certificate.
Failure identifies the original requested and reported occurrences.
-/
@[expose] def checkCachedReply {source : Fraction.Rational → BoundProcess}
    {modulus : Rational.Uniform.Numerical source} (prepared : Preparation modulus)
    (cached : List (NumericalPoint source)) (entry : Entry prepared) (reply : CachedReply prepared cached) :
    Except (InvalidEntry prepared) (CachedPoint prepared cached entry) :=
  if same : reply.entry = entry then .ok (same ▸ reply.point)
  else .error ⟨entry, reply.entry, same⟩

/-- A requested numerical point carries its actual returned state and saved predecessor in the reply. -/
theorem cachedPoint_reply {source : Fraction.Rational → BoundProcess} {modulus : Rational.Uniform.Numerical source}
    (prepared : Preparation modulus) (cached : List (NumericalPoint source)) (entry : Entry prepared)
    (reply : CachedReply prepared cached) (same : reply.entry = entry) :
    (same ▸ reply.point).val = (prepared.cachedStart cached entry).val :=
  (same ▸ reply.point).property

/-- The exact ordered numerical cells selected for displayed original partition occurrences. -/
abbrev CachedCells {source : Fraction.Rational → BoundProcess} {modulus : Rational.Uniform.Numerical source}
    (prepared : Preparation modulus) (cached : List (NumericalPoint source)) (entries : List (Entry prepared)) :=
  {cells : List (IntegrationCell (NumericalPoint source)) // cells = entries.map
    (NumericalFrontier.selectedRangeCell source prepared.partition prepared.pointRequest
      (readingRange prepared.variation prepared.variationPositive.le) (prepared.cachedStart cached))}

/-- Add one returned numerical point to the already returned and certified remaining cells. -/
@[expose] def prependCell {source : Fraction.Rational → BoundProcess} {modulus : Rational.Uniform.Numerical source}
    (prepared : Preparation modulus) (cached : List (NumericalPoint source)) (entry : Entry prepared)
    (remaining : List (Entry prepared)) (point : CachedPoint prepared cached entry)
    (tail : CachedCells prepared cached remaining) : CachedCells prepared cached (entry :: remaining) := by
  let cell := cachedCell prepared (entry, point.val)
  have same : cell = NumericalFrontier.selectedRangeCell source prepared.partition prepared.pointRequest
      (readingRange prepared.variation prepared.variationPositive.le) (prepared.cachedStart cached) entry := by
    change cachedCell prepared (entry, point.val) = _
    rw [point.property]
    rfl
  exact ⟨cell :: tail.val, congrArg₂ List.cons same tail.property⟩

/-- Assemble the finite cell list through the supplied checked point operation.

The list fixes the complete traversal. Both direct and recorded execution use
this same branch logic and consume the actual returned points and tails. -/
@[expose] def cellsWithPoint {M : Type → Type u} [Monad M] {Error : Type}
    {source : Fraction.Rational → BoundProcess} {modulus : Rational.Uniform.Numerical source}
    (prepared : Preparation modulus) (cached : List (NumericalPoint source))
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
theorem cellsWithPoint_run {OuterQuestion : Type v} {OuterReply : Type w}
    {InnerQuestion : Type x} {InnerReply : Type y} {Transport : Type u} {Error : Type}
    {source : Fraction.Rational → BoundProcess} {modulus : Rational.Uniform.Numerical source}
    (prepared : Preparation modulus) (cached : List (NumericalPoint source))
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

/-- Original supplied point states return every selected cell in its original occurrence order. -/
theorem cellsWithPoint_original {InnerQuestion : Type*} {InnerReply : Type*} {Error : Type}
    {source : Fraction.Rational → BoundProcess} {modulus : Rational.Uniform.Numerical source}
    (prepared : Preparation modulus) (cached : List (NumericalPoint source))
    (point : (entry : Entry prepared) → Protocol InnerQuestion InnerReply
      (Except Error (CachedPoint prepared cached entry)))
    (oracle : InnerQuestion → InnerReply)
    (agrees : ∀ entry, ((point entry).run oracle).value =
      .ok ⟨(prepared.cachedStart cached entry).val, rfl⟩) :
    ∀ entries : List (Entry prepared),
      ((cellsWithPoint prepared cached point entries).run oracle).value =
        .ok ⟨entries.map (NumericalFrontier.selectedRangeCell source prepared.partition prepared.pointRequest
          (readingRange prepared.variation prepared.variationPositive.le) (prepared.cachedStart cached)), rfl⟩
  | [] => rfl
  | entry :: remaining => by
      change (((point entry).bind fun result => match result with
        | .error invalid => .pure (.error invalid)
        | .ok selected => (cellsWithPoint prepared cached point remaining).map fun after =>
            after.map (prependCell prepared cached entry remaining selected)).run oracle).value = _
      rw [Protocol.bind_run_value, agrees]
      rw [Protocol.map_run_value, cellsWithPoint_original prepared cached point oracle agrees remaining]
      apply congrArg Except.ok
      apply Subtype.ext
      rfl

/-- Assemble the complete cache-aware numerical result from the returned cells without another point request. -/
@[expose] def resultFromCells {source : Fraction.Rational → BoundProcess}
    {modulus : Rational.Uniform.Numerical source} (prepared : Preparation modulus)
    (cached : List (NumericalPoint source))
    (returned : CachedCells prepared cached prepared.partition.intervals.attach) : CachedResult modulus := by
  have cells_eq : returned.val = (prepared.frontierCached cached).cells := returned.property
  let frontier : NumericalFrontier source :=
    { partition := prepared.partition
      cells := returned.val
      domains_eq := (congrArg (List.map (fun cell : IntegrationCell (NumericalPoint source) => cell.item.interval))
        cells_eq).trans (prepared.frontierCached cached).domains_eq
      weight_eq := by
        intro cell member
        have original : cell ∈ (prepared.frontierCached cached).cells := cells_eq ▸ member
        exact (prepared.frontierCached cached).weight_eq cell original
      source_overlap := by
        intro cell member point lower upper state
        have original : cell ∈ (prepared.frontierCached cached).cells := cells_eq ▸ member
        exact (prepared.frontierCached cached).source_overlap cell original point lower upper state }
  have same : frontier = prepared.frontierCached cached := NumericalFrontier.ext frontier _ rfl cells_eq
  exact ⟨prepared, cached, frontier, same, same.symm ▸ prepared.frontierCached_width_lt cached⟩

/-- Returned cells assemble into the exact original cached numerical result. -/
theorem resultFromCells_eq {source : Fraction.Rational → BoundProcess}
    (modulus : Rational.Uniform.Numerical source) (cached : List (NumericalPoint source))
    (request : AccuracyRequest)
    (returned : CachedCells (Preparation.prepare modulus request) cached
      (Preparation.prepare modulus request).partition.intervals.attach) :
    resultFromCells (Preparation.prepare modulus request) cached returned =
      CachedResult.build modulus cached request := by
  refine CachedResult.ext _ _ rfl rfl ?_
  refine NumericalFrontier.ext _ _ rfl ?_
  exact returned.property

/-- A complete returned result certified as the original cached producer request. -/
abbrev CertifiedResult {source : Fraction.Rational → BoundProcess} (modulus : Rational.Uniform.Numerical source)
    (cached : List (NumericalPoint source)) (request : AccuracyRequest) :=
  {result : CachedResult modulus // result = CachedResult.build modulus cached request}

/-- Reuse a sufficient point or display the actual numerical request for one original occurrence. -/
@[expose] def cachedPointProtocol {source : Fraction.Rational → BoundProcess}
    {modulus : Rational.Uniform.Numerical source}
    (prepared : Preparation modulus) (cached : List (NumericalPoint source)) (entry : Entry prepared) :
    Protocol (Entry prepared) (CachedReply prepared cached)
      (Except (InvalidEntry prepared) (CachedPoint prepared cached entry)) :=
  match NumericalPoint.findSufficient cached entry.val.start prepared.pointRequest with
  | some _ => .pure (.ok ⟨(prepared.cachedStart cached entry).val, rfl⟩)
  | none => (Protocol.query entry).bind fun reply => .pure (checkCachedReply prepared cached entry reply)

/-- Original-source execution returns the exact point state used by the prepared numerical frontier. -/
theorem cachedPointProtocol_original {source : Fraction.Rational → BoundProcess}
    {modulus : Rational.Uniform.Numerical source}
    (prepared : Preparation modulus) (cached : List (NumericalPoint source)) (entry : Entry prepared) :
    ((cachedPointProtocol prepared cached entry).run (originalCachedReply prepared cached)).value =
      .ok ⟨(prepared.cachedStart cached entry).val, rfl⟩ := by
  unfold cachedPointProtocol
  cases found : NumericalPoint.findSufficient cached entry.val.start prepared.pointRequest with
  | some retained => rfl
  | none =>
      change checkCachedReply prepared cached entry (originalCachedReply prepared cached entry) = _
      unfold checkCachedReply
      have same : (originalCachedReply prepared cached entry).entry = entry := rfl
      rw [dite_eq_left same]
      rfl

/-- A sufficient point observation produces no displayed numerical request. -/
theorem cachedPointProtocol_hit_trace {source : Fraction.Rational → BoundProcess}
    {modulus : Rational.Uniform.Numerical source} (prepared : Preparation modulus)
    (cached : List (NumericalPoint source))
    (entry : Entry prepared) (retained : {point : NumericalPoint source // point.point = entry.val.start ∧
      point.reading.width < prepared.pointRequest.tolerance})
    (found : NumericalPoint.findSufficient cached entry.val.start prepared.pointRequest = some retained)
    (oracle : Entry prepared → CachedReply prepared cached) :
    ((cachedPointProtocol prepared cached entry).run oracle).trace = [] := by
  unfold cachedPointProtocol
  rewrite [found]
  rfl

/-- A numerical miss with the wrong returned occurrence reports that exact finite obstruction. -/
theorem cachedPointProtocol_invalid {source : Fraction.Rational → BoundProcess}
    {modulus : Rational.Uniform.Numerical source} (prepared : Preparation modulus)
    (cached : List (NumericalPoint source)) (entry : Entry prepared)
    (missing : NumericalPoint.findSufficient cached entry.val.start prepared.pointRequest = none)
    (oracle : Entry prepared → CachedReply prepared cached) (different : (oracle entry).entry ≠ entry) :
    ((cachedPointProtocol prepared cached entry).run oracle).value =
      .error ⟨entry, (oracle entry).entry, different⟩ := by
  unfold cachedPointProtocol
  rw [missing]
  change checkCachedReply prepared cached entry (oracle entry) = _
  unfold checkCachedReply
  rw [dite_eq_right different]

/-- A numerical cache miss makes exactly one displayed point request, even for an invalid reply. -/
theorem cachedPointProtocol_miss_trace {source : Fraction.Rational → BoundProcess}
    {modulus : Rational.Uniform.Numerical source} (prepared : Preparation modulus)
    (cached : List (NumericalPoint source)) (entry : Entry prepared)
    (missing : NumericalPoint.findSufficient cached entry.val.start prepared.pointRequest = none)
    (oracle : Entry prepared → CachedReply prepared cached) :
    ((cachedPointProtocol prepared cached entry).run oracle).trace = [⟨entry, oracle entry⟩] := by
  unfold cachedPointProtocol
  rw [missing]
  rfl

/-- Construct numerical cells from the actual selected states and ordered source replies. -/
@[expose] def certifiedCellsProtocol {source : Fraction.Rational → BoundProcess}
    {modulus : Rational.Uniform.Numerical source} (prepared : Preparation modulus)
    (cached : List (NumericalPoint source)) :
    (entries : List (Entry prepared)) → Protocol (Entry prepared) (CachedReply prepared cached)
      (Except (InvalidEntry prepared) (CachedCells prepared cached entries)) :=
  cellsWithPoint prepared cached (cachedPointProtocol prepared cached)

/-- Original numerical execution returns the selected point cells with their construction certificate. -/
theorem certifiedCellsProtocol_original {source : Fraction.Rational → BoundProcess}
    {modulus : Rational.Uniform.Numerical source} (prepared : Preparation modulus)
    (cached : List (NumericalPoint source)) (entries : List (Entry prepared)) :
      ((certifiedCellsProtocol prepared cached entries).run (originalCachedReply prepared cached)).value =
        .ok ⟨entries.map (NumericalFrontier.selectedRangeCell source prepared.partition prepared.pointRequest
          (readingRange prepared.variation prepared.variationPositive.le) (prepared.cachedStart cached)), rfl⟩ :=
  cellsWithPoint_original prepared cached (cachedPointProtocol prepared cached)
    (originalCachedReply prepared cached) (cachedPointProtocol_original prepared cached) entries

/-- A wrong first numerical reply stops before any later point request. -/
theorem certifiedCellsProtocol_invalid_first {source : Fraction.Rational → BoundProcess}
    {modulus : Rational.Uniform.Numerical source} (prepared : Preparation modulus)
    (cached : List (NumericalPoint source)) (entry : Entry prepared) (remaining : List (Entry prepared))
    (missing : NumericalPoint.findSufficient cached entry.val.start prepared.pointRequest = none)
    (oracle : Entry prepared → CachedReply prepared cached) (different : (oracle entry).entry ≠ entry) :
    ((certifiedCellsProtocol prepared cached (entry :: remaining)).run oracle).value =
        .error ⟨entry, (oracle entry).entry, different⟩ ∧
      ((certifiedCellsProtocol prepared cached (entry :: remaining)).run oracle).trace = [⟨entry, oracle entry⟩] := by
  constructor
  · unfold certifiedCellsProtocol
    simp only [cellsWithPoint]
    change ((Protocol.bind (cachedPointProtocol prepared cached entry) _).run oracle).value = _
    rw [Protocol.bind_run_value, cachedPointProtocol_invalid prepared cached entry missing oracle different]
    rfl
  · unfold certifiedCellsProtocol
    simp only [cellsWithPoint]
    change ((Protocol.bind (cachedPointProtocol prepared cached entry) _).run oracle).trace = _
    rw [Protocol.bind_run_trace, cachedPointProtocol_invalid prepared cached entry missing oracle different,
      cachedPointProtocol_miss_trace prepared cached entry missing oracle]
    rfl

/-- Construct the original certified numerical result from one retained preparation and its returned cells. -/
@[expose] def certifiedResultProtocolPrepared {source : Fraction.Rational → BoundProcess}
    (modulus : Rational.Uniform.Numerical source) (cached : List (NumericalPoint source)) (request : AccuracyRequest)
    (prepared : Preparation modulus) (same : prepared = Preparation.prepare modulus request) :
    Protocol (Entry prepared) (CachedReply prepared cached) (Except (InvalidEntry prepared)
      (CertifiedResult modulus cached request)) :=
  (certifiedCellsProtocol prepared cached prepared.partition.intervals.attach).map fun returned =>
    returned.map fun cells => ⟨resultFromCells prepared cached cells, by
      cases same
      exact resultFromCells_eq modulus cached request cells⟩

/-- Build the complete original numerical result from returned certified point cells. -/
@[expose] def certifiedResultProtocolComputation {source : Fraction.Rational → BoundProcess}
    (modulus : Rational.Uniform.Numerical source) (cached : List (NumericalPoint source)) (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    Protocol (Entry prepared) (CachedReply prepared cached) (Except (InvalidEntry prepared)
      (CertifiedResult modulus cached request)) :=
  certifiedResultProtocolPrepared modulus cached request (Preparation.prepare modulus request) rfl

/-- The certified numerical program returns the actual original cache-aware producer result. -/
theorem certifiedResultProtocol_original {source : Fraction.Rational → BoundProcess}
    (modulus : Rational.Uniform.Numerical source) (cached : List (NumericalPoint source)) (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    ((certifiedResultProtocolComputation modulus cached request).run (originalCachedReply prepared cached)).value =
      .ok ⟨CachedResult.build modulus cached request, rfl⟩ := by
  let prepared := Preparation.prepare modulus request
  change ((certifiedResultProtocolComputation modulus cached request).run
    (originalCachedReply prepared cached)).value = _
  unfold certifiedResultProtocolComputation certifiedResultProtocolPrepared
  rw [Protocol.map_run_value, certifiedCellsProtocol_original]
  apply congrArg Except.ok
  apply Subtype.ext
  exact resultFromCells_eq modulus cached request _

/-- Construct the original complete numerical result from its actual returned point observations. -/
@[expose] def cachedResultProtocol {source : Fraction.Rational → BoundProcess}
    {modulus : Rational.Uniform.Numerical source} (prepared : Preparation modulus)
    (cached : List (NumericalPoint source)) :
    Protocol (Entry prepared) (CachedReply prepared cached) (Except (InvalidEntry prepared) (CachedResult modulus)) :=
  (certifiedCellsProtocol prepared cached prepared.partition.intervals.attach).map
    (fun returned => returned.map (resultFromCells prepared cached))

/-- Original numerical execution returns the complete actual cache-aware producer result. -/
theorem cachedResultProtocol_original {source : Fraction.Rational → BoundProcess}
    (modulus : Rational.Uniform.Numerical source)
    (cached : List (NumericalPoint source)) (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    ((cachedResultProtocol prepared cached).run (originalCachedReply prepared cached)).value =
      .ok (CachedResult.build modulus cached request) := by
  let prepared := Preparation.prepare modulus request
  change ((cachedResultProtocol prepared cached).run (originalCachedReply prepared cached)).value = _
  unfold cachedResultProtocol
  rw [Protocol.map_run_value, certifiedCellsProtocol_original]
  apply congrArg Except.ok
  refine CachedResult.ext _ _ ?_ ?_ ?_
  · rfl
  · rfl
  · refine NumericalFrontier.ext _ _ ?_ ?_
    · rfl
    · rfl

/-- Exact replay returns the complete original cache-aware numerical result without point requests. -/
theorem cachedResultProtocol_replay {source : Fraction.Rational → BoundProcess}
    (modulus : Rational.Uniform.Numerical source)
    (cached : List (NumericalPoint source)) (request : AccuracyRequest) :
    let prepared := Preparation.prepare modulus request
    let program := cachedResultProtocol prepared cached
    program.replayExact (program.run (originalCachedReply prepared cached)).trace =
      .ok (.ok (CachedResult.build modulus cached request)) := by
  let prepared := Preparation.prepare modulus request
  let program := cachedResultProtocol prepared cached
  change program.replayExact (program.run (originalCachedReply prepared cached)).trace = _
  rw [program.replayExact_run, cachedResultProtocol_original]

/-- Replies outside the displayed numerical requests preserve the complete returned result and ordered trace. -/
theorem cachedResultProtocol_payload_erasure {source : Fraction.Rational → BoundProcess}
    {modulus : Rational.Uniform.Numerical source} (prepared : Preparation modulus)
    (cached : List (NumericalPoint source))
    {Payload : Type} (payload : Payload) (outside : Payload → Entry prepared → CachedReply prepared cached) :
    let program := cachedResultProtocol prepared cached
    program.run (Boundary.Trace.overlay (program.run (originalCachedReply prepared cached)).trace
      (outside payload)) = program.run (originalCachedReply prepared cached) :=
  (cachedResultProtocol prepared cached).annotation_erasure (originalCachedReply prepared cached)
    payload outside

/-- The complete original trace is exactly the ordered prepared intervals paired with their original point replies. -/
theorem original_trace {source : Fraction.Rational → BoundProcess} {modulus : Rational.Uniform.Numerical source}
    (prepared : Preparation modulus) :
    ((computation prepared).run (originalReply prepared)).trace =
      prepared.partition.intervals.attach.map (fun entry => ⟨entry, originalReply prepared entry⟩) :=
  Protocol.queryList_run_trace (originalReply prepared) prepared.partition.intervals.attach

/-- Original-source execution rebuilds exactly the cells used by the original numerical frontier.

The source oracle runs the same point request once per retained interval.
Each returned point is reused directly in the cell list, preserving its
original state, reading, range and order. -/
theorem original_cells {source : Fraction.Rational → BoundProcess} {modulus : Rational.Uniform.Numerical source}
    (prepared : Preparation modulus) :
    (((computation prepared).run (originalReply prepared)).value.map (cachedCell prepared)) =
      prepared.frontier.cells := by
  unfold computation
  rw [Protocol.queryList_run_value]
  rw [Purelib.Data.List.Map.map_map]
  rfl

/-- Exact replay of the recorded original point requests returns the same retained replies. -/
theorem recorded_replay {source : Fraction.Rational → BoundProcess} {modulus : Rational.Uniform.Numerical source}
    (prepared : Preparation modulus) :
    (computation prepared).replayExact
        ((computation prepared).run (originalReply prepared)).trace =
      .ok ((computation prepared).run (originalReply prepared)).value :=
  (computation prepared).replayExact_run (originalReply prepared)

/-- Rebuilding from the exact replay recovers the original complete cell list without source calls. -/
theorem replay_cells {source : Fraction.Rational → BoundProcess} {modulus : Rational.Uniform.Numerical source}
    (prepared : Preparation modulus) :
    ((computation prepared).replayExact
      ((computation prepared).run (originalReply prepared)).trace).map (List.map (cachedCell prepared)) =
        .ok prepared.frontier.cells := by
  rw [recorded_replay]
  change Except.ok (((computation prepared).run (originalReply prepared)).value.map
    (cachedCell prepared)) = Except.ok prepared.frontier.cells
  rw [original_cells]

/-- Replies outside the recorded point-request trace do not change the complete original execution. -/
theorem payload_erasure {source : Fraction.Rational → BoundProcess} {modulus : Rational.Uniform.Numerical source}
    (prepared : Preparation modulus) {Payload : Type} (payload : Payload)
    (outside : Payload → Entry prepared → NumericalPoint source) :
    (computation prepared).run (Boundary.Trace.overlay
      ((computation prepared).run (originalReply prepared)).trace (outside payload)) =
        (computation prepared).run (originalReply prepared) :=
  (computation prepared).annotation_erasure (originalReply prepared) payload outside

end Purelib.Integration.NumericalFrontier.Continuous.Observation

end
