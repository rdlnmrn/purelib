module
public import Purelib.Integration.Cell.Source.Initial
public import Purelib.Computation.Query.Boundary
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Observing initial-region source replacement

The original frontier, initial endpoint, source agreement and target point
bank are fixed. Unmarked cells reuse the original reading; marked cells reuse
a matching target point or request that exact rational tag. Returned target
points construct the same original replacement frontier and ordered cells.
-/

public section

namespace Purelib.Integration.SourceFrontier.Initial.Observation

open Purelib.Computation.Query
open Purelib.Data.Rat

set_option genInjectivity false in
/-- A target-source reply at a tag other than the requested rational point. -/
structure InvalidTag where
  /-- The rational target point actually requested. -/ requested : Fraction.Rational
  /-- The tag returned by the target source. -/ reported : Fraction.Rational
  /-- The returned point differs from the requested point. -/ different : reported ≠ requested

constructive_injectivity InvalidTag

/-- Read the original target source at a displayed rational point. -/
@[expose] def originalReply (target : Fraction.Rational → Fraction.Rational) (point : Fraction.Rational) :
    SourcePoint target :=
  SourcePoint.observe target ⟨point, point⟩ point le_rfl le_rfl

/-- A returned replacement cell certified as the original cache-aware cell. -/
abbrev CertifiedCell {original target : Fraction.Rational → Fraction.Rational} (cached : List (SourcePoint target))
    (endpoint : Fraction.Rational) (global : Purelib.Data.Rat.Interval)
    (agreement : ∀ point, endpoint < point → target point = original point)
    (retained : IntegrationCell (SourcePoint original)) :=
  {cell : IntegrationCell (SourcePoint target) // cell = cellCached cached endpoint global agreement retained}

/-- A returned target point supplies the exact original replacement cell. -/
theorem returnedCell_eq {original target : Fraction.Rational → Fraction.Rational} (cached : List (SourcePoint target))
    (endpoint : Fraction.Rational) (global : Purelib.Data.Rat.Interval)
    (agreement : ∀ point, endpoint < point → target point = original point)
    (retained : IntegrationCell (SourcePoint original)) (reply : SourcePoint target) :
    cellCached [reply] endpoint global agreement retained = cellCached cached endpoint global agreement retained :=
  (cellCached_eq [reply] endpoint global agreement retained).trans
    (cellCached_eq cached endpoint global agreement retained).symm

/-- Validate a returned target tag and retain its exact reading in the original replacement cell. -/
@[expose] def checkCell {original target : Fraction.Rational → Fraction.Rational}
    (cached : List (SourcePoint target)) (endpoint : Fraction.Rational) (global : Purelib.Data.Rat.Interval)
    (agreement : ∀ point, endpoint < point → target point = original point)
    (retained : IntegrationCell (SourcePoint original)) (reply : SourcePoint target) :
    Except InvalidTag (CertifiedCell cached endpoint global agreement retained) :=
  if same : reply.point = retained.item.point then
    .ok ⟨cellCached [reply] endpoint global agreement retained,
      returnedCell_eq cached endpoint global agreement retained reply⟩
  else .error ⟨retained.item.point, reply.point, same⟩

/-- Replace one original cell through the supplied finite target-point request.

Unmarked cells and matching saved points perform no request. A miss consumes
one returned point and validates its tag before retaining its reading. -/
@[expose] def cellWithQuery {M : Type → Type u} [Monad M]
    {original target : Fraction.Rational → Fraction.Rational} (cached : List (SourcePoint target))
    (endpoint : Fraction.Rational) (global : Purelib.Data.Rat.Interval)
    (agreement : ∀ point, endpoint < point → target point = original point)
    (query : Fraction.Rational → M (SourcePoint target))
    (retained : IntegrationCell (SourcePoint original)) :
    M (Except InvalidTag (CertifiedCell cached endpoint global agreement retained)) :=
  if _marked : retained.item.interval.start ≤ endpoint then
    match SourcePoint.findCached cached retained.item.point with
    | some _ => pure (.ok ⟨cellCached cached endpoint global agreement retained, rfl⟩)
    | none => checkCell cached endpoint global agreement retained <$> query retained.item.point
  else pure (.ok ⟨cellCached cached endpoint global agreement retained, rfl⟩)

/-- Replace one original cell using the exact saved reading or one returned target-source point. -/
@[expose] def cell {original target : Fraction.Rational → Fraction.Rational} (cached : List (SourcePoint target))
    (endpoint : Fraction.Rational) (global : Purelib.Data.Rat.Interval)
    (agreement : ∀ point, endpoint < point → target point = original point)
    (retained : IntegrationCell (SourcePoint original)) :
    Protocol Fraction.Rational (SourcePoint target)
      (Except InvalidTag (CertifiedCell cached endpoint global agreement retained)) :=
  cellWithQuery cached endpoint global agreement Protocol.query retained

/-- Original target execution returns the original cache-aware replacement cell. -/
theorem cell_original {original target : Fraction.Rational → Fraction.Rational} (cached : List (SourcePoint target))
    (endpoint : Fraction.Rational) (global : Purelib.Data.Rat.Interval)
    (agreement : ∀ point, endpoint < point → target point = original point)
    (retained : IntegrationCell (SourcePoint original)) :
    ((cell cached endpoint global agreement retained).run (originalReply target)).value =
      .ok ⟨cellCached cached endpoint global agreement retained, rfl⟩ := by
  unfold cell cellWithQuery
  by_cases marked : retained.item.interval.start ≤ endpoint
  · rw [dite_eq_left marked]
    cases found : SourcePoint.findCached cached retained.item.point with
    | some point => rfl
    | none =>
        change checkCell cached endpoint global agreement retained
          (originalReply target retained.item.point) = _
        unfold checkCell
        have same : (originalReply target retained.item.point).point = retained.item.point := rfl
        rw [dite_eq_left same]
        apply congrArg Except.ok
        apply Subtype.ext
        exact returnedCell_eq cached endpoint global agreement retained (originalReply target retained.item.point)
  · rw [dite_eq_right marked]
    rfl

/-- Returned ordered replacement cells certified against the exact original retained cells. -/
abbrev Cells {original target : Fraction.Rational → Fraction.Rational} (cached : List (SourcePoint target))
    (endpoint : Fraction.Rational) (global : Purelib.Data.Rat.Interval)
    (agreement : ∀ point, endpoint < point → target point = original point)
    (retained : List (IntegrationCell (SourcePoint original))) :=
  {cells : List (IntegrationCell (SourcePoint target)) //
    cells = retained.map (cellCached cached endpoint global agreement)}

/-- Prepend one returned replacement cell to the already returned ordered cells. -/
@[expose] def prepend {original target : Fraction.Rational → Fraction.Rational} (cached : List (SourcePoint target))
    (endpoint : Fraction.Rational) (global : Purelib.Data.Rat.Interval)
    (agreement : ∀ point, endpoint < point → target point = original point)
    (retained : IntegrationCell (SourcePoint original)) (remaining : List (IntegrationCell (SourcePoint original)))
    (cell : CertifiedCell cached endpoint global agreement retained)
    (tail : Cells cached endpoint global agreement remaining) :
    Cells cached endpoint global agreement (retained :: remaining) :=
  ⟨cell.val :: tail.val, congrArg₂ List.cons cell.property tail.property⟩

/-- Traverse the original finite cells through one supplied replacement operation.

Both direct execution and checked forwarding use these branches, consume the
same returned cells and stop before the next cell after an invalid target tag. -/
@[expose] def cellsWithCell {M : Type → Type u} [Monad M]
    {original target : Fraction.Rational → Fraction.Rational} (cached : List (SourcePoint target))
    (endpoint : Fraction.Rational) (global : Purelib.Data.Rat.Interval)
    (agreement : ∀ point, endpoint < point → target point = original point)
    (replace : (retained : IntegrationCell (SourcePoint original)) →
      M (Except InvalidTag (CertifiedCell cached endpoint global agreement retained))) :
    (retained : List (IntegrationCell (SourcePoint original))) →
      M (Except InvalidTag (Cells cached endpoint global agreement retained))
  | [] => pure (.ok ⟨[], rfl⟩)
  | retained :: remaining => do
      let result ← replace retained
      match result with
      | .error invalid => pure (.error invalid)
      | .ok replacement =>
          (fun after => after.map (prepend cached endpoint global agreement retained remaining replacement)) <$>
            cellsWithCell cached endpoint global agreement replace remaining

/-- Observe the ordered original cells, stopping on the first wrong target-source tag. -/
@[expose] def cells {original target : Fraction.Rational → Fraction.Rational} (cached : List (SourcePoint target))
    (endpoint : Fraction.Rational) (global : Purelib.Data.Rat.Interval)
    (agreement : ∀ point, endpoint < point → target point = original point) :
    (retained : List (IntegrationCell (SourcePoint original))) → Protocol Fraction.Rational (SourcePoint target)
      (Except InvalidTag (Cells cached endpoint global agreement retained)) :=
  cellsWithCell cached endpoint global agreement (cell cached endpoint global agreement)

/-- Original target execution returns all original replacement cells in order. -/
theorem cells_original {original target : Fraction.Rational → Fraction.Rational} (cached : List (SourcePoint target))
    (endpoint : Fraction.Rational) (global : Purelib.Data.Rat.Interval)
    (agreement : ∀ point, endpoint < point → target point = original point) :
    ∀ retained : List (IntegrationCell (SourcePoint original)),
      ((cells cached endpoint global agreement retained).run (originalReply target)).value =
        .ok ⟨retained.map (cellCached cached endpoint global agreement), rfl⟩
  | [] => rfl
  | retained :: remaining => by
      change (((cell cached endpoint global agreement retained).bind fun result =>
        match result with
        | .error invalid => .pure (.error invalid)
        | .ok replacement => (cells cached endpoint global agreement remaining).map fun after =>
            after.map (prepend cached endpoint global agreement retained remaining replacement)).run
              (originalReply target)).value = _
      rw [Protocol.bind_run_value, cell_original]
      rw [Protocol.map_run_value, cells_original cached endpoint global agreement remaining]
      rfl

/-- Agreement of replacement executions preserves the complete ordered cell execution and inner trace. -/
theorem cellsWithCell_run {OuterQuery OuterReply InnerQuery InnerReply Transport : Type}
    {original target : Fraction.Rational → Fraction.Rational} (cached : List (SourcePoint target))
    (endpoint : Fraction.Rational) (global : Purelib.Data.Rat.Interval)
    (agreement : ∀ point, endpoint < point → target point = original point)
    (recorded : (retained : IntegrationCell (SourcePoint original)) →
      CheckedRecording OuterQuery OuterReply InnerQuery InnerReply Transport
        (Except InvalidTag (CertifiedCell cached endpoint global agreement retained)))
    (direct : (retained : IntegrationCell (SourcePoint original)) →
      Protocol InnerQuery InnerReply (Except InvalidTag (CertifiedCell cached endpoint global agreement retained)))
    (outer : OuterQuery → OuterReply) (inner : InnerQuery → InnerReply)
    (agrees : ∀ retained, ((recorded retained).run outer).value = .ok ((direct retained).run inner)) :
    ∀ retained, ((cellsWithCell cached endpoint global agreement recorded retained).run outer).value =
      .ok ((cellsWithCell cached endpoint global agreement direct retained).run inner)
  | [] => rfl
  | retained :: remaining => by
      change ((CheckedRecording.bind (recorded retained) (fun result => match result with
        | .error invalid => CheckedRecording.pure (.error invalid)
        | .ok replacement => CheckedRecording.map
            (fun (after : Except InvalidTag (Cells cached endpoint global agreement remaining)) =>
              after.map (prepend cached endpoint global agreement retained remaining replacement))
            (cellsWithCell cached endpoint global agreement recorded remaining))).run outer).value =
        .ok (((direct retained).bind fun result => match result with
          | .error invalid => .pure (.error invalid)
          | .ok replacement => (cellsWithCell cached endpoint global agreement direct remaining).map fun after =>
              after.map (prepend cached endpoint global agreement retained remaining replacement)).run inner)
      apply CheckedRecording.bind_run_agreement _ _ _ _ outer inner (agrees retained)
      cases ((direct retained).run inner).value with
      | error invalid => rfl
      | ok replacement =>
          exact CheckedRecording.map_run_agreement _ _ _ outer inner
            (cellsWithCell_run cached endpoint global agreement recorded direct outer inner agrees remaining)

/-- Forward the target request of one replacement cell and retain its original inner exchange.

Unmarked cells and cache hits perform no forwarding. A transport failure or
invalid returned tag stops before later replacement cells are visited. -/
@[expose] def cellRecordedWith {OuterQuery OuterReply Error : Type}
    {original target : Fraction.Rational → Fraction.Rational} (cached : List (SourcePoint target))
    (endpoint : Fraction.Rational) (global : Purelib.Data.Rat.Interval)
    (agreement : ∀ point, endpoint < point → target point = original point)
    (forward : Fraction.Rational → Protocol OuterQuery OuterReply (Except Error (SourcePoint target)))
    (retained : IntegrationCell (SourcePoint original)) :
    CheckedRecording OuterQuery OuterReply Fraction.Rational (SourcePoint target) Error
      (Except InvalidTag (CertifiedCell cached endpoint global agreement retained)) :=
  cellWithQuery cached endpoint global agreement (CheckedRecording.query forward) retained

/-- Matching forwarded target replies preserve the complete direct replacement execution. -/
theorem cellRecordedWith_run {OuterQuery OuterReply Error : Type}
    {original target : Fraction.Rational → Fraction.Rational} (cached : List (SourcePoint target))
    (endpoint : Fraction.Rational) (global : Purelib.Data.Rat.Interval)
    (agreement : ∀ point, endpoint < point → target point = original point)
    (forward : Fraction.Rational → Protocol OuterQuery OuterReply (Except Error (SourcePoint target)))
    (outer : OuterQuery → OuterReply) (inner : Fraction.Rational → SourcePoint target)
    (agrees : ∀ point, ((forward point).run outer).value = .ok (inner point))
    (retained : IntegrationCell (SourcePoint original)) :
    ((cellRecordedWith cached endpoint global agreement forward retained).run outer).value =
      .ok ((cell cached endpoint global agreement retained).run inner) := by
  unfold cellRecordedWith cell cellWithQuery
  by_cases marked : retained.item.interval.start ≤ endpoint
  · rw [dite_eq_left marked, dite_eq_left marked]
    cases found : SourcePoint.findCached cached retained.item.point with
    | some point => rfl
    | none =>
        apply CheckedRecording.map_run_agreement
        rw [CheckedRecording.query_run_value, agrees]
        rfl
  · rw [dite_eq_right marked, dite_eq_right marked]
    rfl

/-- Forward the actual finite original cell list through the shared replacement traversal. -/
@[expose] def cellsRecordedWith {OuterQuery OuterReply Error : Type}
    {original target : Fraction.Rational → Fraction.Rational} (cached : List (SourcePoint target))
    (endpoint : Fraction.Rational) (global : Purelib.Data.Rat.Interval)
    (agreement : ∀ point, endpoint < point → target point = original point)
    (forward : Fraction.Rational → Protocol OuterQuery OuterReply (Except Error (SourcePoint target))) :
    (retained : List (IntegrationCell (SourcePoint original))) →
      CheckedRecording OuterQuery OuterReply Fraction.Rational (SourcePoint target) Error
        (Except InvalidTag (Cells cached endpoint global agreement retained)) :=
  cellsWithCell cached endpoint global agreement (cellRecordedWith cached endpoint global agreement forward)

/-- Matching target forwarding preserves the complete direct cell execution and its failure prefix. -/
theorem cellsRecordedWith_run {OuterQuery OuterReply Error : Type}
    {original target : Fraction.Rational → Fraction.Rational} (cached : List (SourcePoint target))
    (endpoint : Fraction.Rational) (global : Purelib.Data.Rat.Interval)
    (agreement : ∀ point, endpoint < point → target point = original point)
    (forward : Fraction.Rational → Protocol OuterQuery OuterReply (Except Error (SourcePoint target)))
    (outer : OuterQuery → OuterReply) (inner : Fraction.Rational → SourcePoint target)
    (agrees : ∀ point, ((forward point).run outer).value = .ok (inner point))
    (retained : List (IntegrationCell (SourcePoint original))) :
    ((cellsRecordedWith cached endpoint global agreement forward retained).run outer).value =
      .ok ((cells cached endpoint global agreement retained).run inner) :=
  cellsWithCell_run cached endpoint global agreement
    (cellRecordedWith cached endpoint global agreement forward) (cell cached endpoint global agreement)
    outer inner (cellRecordedWith_run cached endpoint global agreement forward outer inner agrees) retained

/-- Assemble the target-source frontier from the returned ordered replacement cells. -/
@[expose] def frontierFromCells {original target : Fraction.Rational → Fraction.Rational}
    (cached : List (SourcePoint target)) (retained : SourceFrontier original) (endpoint : Fraction.Rational)
    (global : Purelib.Data.Rat.Interval) (agreement : ∀ point, endpoint < point → target point = original point)
    (bounded : ∀ point, 0 ≤ point → point ≤ 1 → global.Contains (target point))
    (returned : Cells cached endpoint global agreement retained.cells) : SourceFrontier target := by
  let actual := replaceCached cached retained endpoint global agreement bounded
  have cells_eq : returned.val = actual.cells := returned.property
  exact
    { partition := retained.partition
      cells := returned.val
      domains_eq := (congrArg (List.map (fun cell : IntegrationCell (SourcePoint target) => cell.item.interval))
        cells_eq).trans actual.domains_eq
      weight_eq := by
        intro cell member
        exact actual.weight_eq cell (cells_eq ▸ member)
      source_range := by
        intro cell member point lower upper
        exact actual.source_range cell (cells_eq ▸ member) point lower upper }

/-- The returned replacement cells assemble into the exact original target-source frontier. -/
theorem frontierFromCells_eq {original target : Fraction.Rational → Fraction.Rational}
    (cached : List (SourcePoint target)) (retained : SourceFrontier original) (endpoint : Fraction.Rational)
    (global : Purelib.Data.Rat.Interval) (agreement : ∀ point, endpoint < point → target point = original point)
    (bounded : ∀ point, 0 ≤ point → point ≤ 1 → global.Contains (target point))
    (returned : Cells cached endpoint global agreement retained.cells) :
    frontierFromCells cached retained endpoint global agreement bounded returned =
      replaceCached cached retained endpoint global agreement bounded :=
  SourceFrontier.ext _ _ rfl returned.property

/-- A returned frontier certified as the original cache-aware source replacement. -/
abbrev CertifiedFrontier {original target : Fraction.Rational → Fraction.Rational} (cached : List (SourcePoint target))
    (retained : SourceFrontier original) (endpoint : Fraction.Rational) (global : Purelib.Data.Rat.Interval)
    (agreement : ∀ point, endpoint < point → target point = original point)
    (bounded : ∀ point, 0 ≤ point → point ≤ 1 → global.Contains (target point)) :=
  {frontier : SourceFrontier target // frontier = replaceCached cached retained endpoint global agreement bounded}

/-- Observe the original initial-region source replacement and its actual target-source reads. -/
@[expose] def computation {original target : Fraction.Rational → Fraction.Rational} (cached : List (SourcePoint target))
    (retained : SourceFrontier original) (endpoint : Fraction.Rational) (global : Purelib.Data.Rat.Interval)
    (agreement : ∀ point, endpoint < point → target point = original point)
    (bounded : ∀ point, 0 ≤ point → point ≤ 1 → global.Contains (target point)) :
    Protocol Fraction.Rational (SourcePoint target) (Except InvalidTag
      (CertifiedFrontier cached retained endpoint global agreement bounded)) :=
  (cells cached endpoint global agreement retained.cells).map fun returned =>
    returned.map fun result => ⟨frontierFromCells cached retained endpoint global agreement bounded result,
      frontierFromCells_eq cached retained endpoint global agreement bounded result⟩

/-- Original target execution returns the complete original cache-aware replacement frontier. -/
theorem computation_original {original target : Fraction.Rational → Fraction.Rational}
    (cached : List (SourcePoint target))
    (retained : SourceFrontier original) (endpoint : Fraction.Rational) (global : Purelib.Data.Rat.Interval)
    (agreement : ∀ point, endpoint < point → target point = original point)
    (bounded : ∀ point, 0 ≤ point → point ≤ 1 → global.Contains (target point)) :
    ((computation cached retained endpoint global agreement bounded).run (originalReply target)).value =
      .ok ⟨replaceCached cached retained endpoint global agreement bounded, rfl⟩ := by
  unfold computation
  rw [Protocol.map_run_value, cells_original]
  apply congrArg Except.ok
  apply Subtype.ext
  exact frontierFromCells_eq cached retained endpoint global agreement bounded _

/-- Forward the complete source replacement while retaining its original inner execution.

The actual finite traversal constructs the same certified frontier from the
returned cells. The outer protocol retains its own requests and first transport
failure; successful forwarding retains every original target exchange. -/
@[expose] def computationRecordedWith {OuterQuery OuterReply Error : Type}
    {original target : Fraction.Rational → Fraction.Rational} (cached : List (SourcePoint target))
    (retained : SourceFrontier original) (endpoint : Fraction.Rational) (global : Purelib.Data.Rat.Interval)
    (agreement : ∀ point, endpoint < point → target point = original point)
    (bounded : ∀ point, 0 ≤ point → point ≤ 1 → global.Contains (target point))
    (forward : Fraction.Rational → Protocol OuterQuery OuterReply (Except Error (SourcePoint target))) :
    CheckedRecording OuterQuery OuterReply Fraction.Rational (SourcePoint target) Error
      (Except InvalidTag (CertifiedFrontier cached retained endpoint global agreement bounded)) :=
  CheckedRecording.map (fun returned => returned.map fun result =>
    ⟨frontierFromCells cached retained endpoint global agreement bounded result,
      frontierFromCells_eq cached retained endpoint global agreement bounded result⟩)
    (cellsRecordedWith cached endpoint global agreement forward retained.cells)

/-- Matching target forwarding preserves the complete direct frontier execution, including tag failures. -/
theorem computationRecordedWith_run {OuterQuery OuterReply Error : Type}
    {original target : Fraction.Rational → Fraction.Rational} (cached : List (SourcePoint target))
    (retained : SourceFrontier original) (endpoint : Fraction.Rational) (global : Purelib.Data.Rat.Interval)
    (agreement : ∀ point, endpoint < point → target point = original point)
    (bounded : ∀ point, 0 ≤ point → point ≤ 1 → global.Contains (target point))
    (forward : Fraction.Rational → Protocol OuterQuery OuterReply (Except Error (SourcePoint target)))
    (outer : OuterQuery → OuterReply) (inner : Fraction.Rational → SourcePoint target)
    (agrees : ∀ point, ((forward point).run outer).value = .ok (inner point)) :
    ((computationRecordedWith cached retained endpoint global agreement bounded forward).run outer).value =
      .ok ((computation cached retained endpoint global agreement bounded).run inner) := by
  unfold computationRecordedWith computation
  apply CheckedRecording.map_run_agreement
  exact cellsRecordedWith_run cached endpoint global agreement forward outer inner agrees _

/-- Exact replay recovers the complete original target frontier without repeating its displayed requests. -/
theorem computation_replay {original target : Fraction.Rational → Fraction.Rational}
    (cached : List (SourcePoint target))
    (retained : SourceFrontier original) (endpoint : Fraction.Rational) (global : Purelib.Data.Rat.Interval)
    (agreement : ∀ point, endpoint < point → target point = original point)
    (bounded : ∀ point, 0 ≤ point → point ≤ 1 → global.Contains (target point)) :
    (computation cached retained endpoint global agreement bounded).replayExact
      ((computation cached retained endpoint global agreement bounded).run (originalReply target)).trace =
        .ok (.ok ⟨replaceCached cached retained endpoint global agreement bounded, rfl⟩) := by
  rw [(computation cached retained endpoint global agreement bounded).replayExact_run, computation_original]

/-- Replies outside the actual replacement trace preserve the complete frontier and ordered trace. -/
theorem payload_erasure {original target : Fraction.Rational → Fraction.Rational} (cached : List (SourcePoint target))
    (retained : SourceFrontier original) (endpoint : Fraction.Rational) (global : Purelib.Data.Rat.Interval)
    (agreement : ∀ point, endpoint < point → target point = original point)
    (bounded : ∀ point, 0 ≤ point → point ≤ 1 → global.Contains (target point))
    {Payload : Type} (payload : Payload) (outside : Payload → Fraction.Rational → SourcePoint target) :
    (computation cached retained endpoint global agreement bounded).run (Boundary.Trace.overlay
      ((computation cached retained endpoint global agreement bounded).run (originalReply target)).trace
      (outside payload)) =
      (computation cached retained endpoint global agreement bounded).run (originalReply target) :=
  (computation cached retained endpoint global agreement bounded).annotation_erasure
    (originalReply target) payload outside

end Purelib.Integration.SourceFrontier.Initial.Observation

end
