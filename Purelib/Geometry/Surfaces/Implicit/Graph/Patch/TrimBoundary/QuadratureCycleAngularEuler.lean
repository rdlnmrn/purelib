module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimEndpoint.PolygonWindingFramePeriod
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureAngularPathWindingPhase
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Tactic.Ring

/-! # Relating the original sampled angular sum to the attached frame word -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_add sumFin_congr sumFin_mul_left sumFin_neg sumFin_sub sumFin_succ)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Fin.Bijection (Orbit)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational.Polygon.Vertical (Region)
open Purelib.Geometry.Rational.Plane.Turn.Differential (phasedChordReading phasedWordReading phasedWordReading_cons
  phasedWordReading_nil)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Boundary (AngularPhase ReadingRequest)
open Boundary.Reading (angularScanPhase angularScanPhase_eq)

variable {equation trim : Sparse Rational 3} {count : Nat} {bank : Fin count → ChartArc equation trim}
variable {attempts : FaceAttempts bank} {closed : ClosedBank attempts} {start : Fin count}
variable {orbit : Orbit closed.permutation start}
variable {requests : ∀ position : Fin orbit.length, ReadingRequest (bank (orbit.node position)).patch trim}
variable {observed : BoundaryObservation orbit requests} {grid : Quadrature}
variable {angles : AngularAttempts observed grid} {depth : Nat} {walls : closed.WallReadings orbit depth}
variable {frameGrid : Quadrature} (frames : closed.WallFrameReadings orbit walls frameGrid)
variable (frameForward : ∀ position, closed.FrameForward orbit position
  (frames.get (orbit.previousIndex position)).val (frames.get position).val)

namespace FrameWord

/-- Reading a retained projection of the same rows reads the same signed tagged terms. -/
private theorem phase_map {Row Next : Type} (project : Row → Next)
    (ends : Next → Pair Rational 1 × Pair Rational 1) (ascending : Next → Bool) (clock : Quadrature) :
    ∀ rows : List Row,
    phasedWordReading (rows.map project) ends ascending clock =
      phasedWordReading rows (fun row => ends (project row)) (fun row => ascending (project row)) clock
  | [] => (phasedWordReading_nil ends ascending clock).trans
      (phasedWordReading_nil (fun row : Row => ends (project row))
        (fun row => ascending (project row)) clock).symm
  | head :: tail => by
    rw [List.map_cons, phasedWordReading_cons, phasedWordReading_cons, phase_map project ends ascending clock tail]

/-- Appending two retained words adds the signed observations on their exact unchanged rows. -/
private theorem phase_append {Row : Type} (ends : Row → Pair Rational 1 × Pair Rational 1) (ascending : Row → Bool)
    (clock : Quadrature) :
    ∀ left right : List Row,
    phasedWordReading (left ++ right) ends ascending clock =
      phasedWordReading left ends ascending clock + phasedWordReading right ends ascending clock
  | [], right => by
    rw [List.nil_append, phasedWordReading_nil]
    exact (Fraction.Field.zero_add _).symm
  | head :: tail, right => by
    change phasedWordReading (head :: (tail ++ right)) ends ascending clock = _
    rw [phasedWordReading_cons, phasedWordReading_cons, phase_append ends ascending clock tail right]
    ring1

/-- Each original orbit position keeps its actual consecutively attached phase word in the total. -/
private theorem phase_ofFn_flatMap {Row : Type} (ends : Row → Pair Rational 1 × Pair Rational 1)
    (ascending : Row → Bool)
    (clock : Quadrature) :
    ∀ {count : Nat} (rows : Fin count → List Row),
    phasedWordReading ((List.ofFn id : List (Fin count)).flatMap rows) ends ascending clock =
      sumFin (fun position => phasedWordReading (rows position) ends ascending clock)
  | 0, rows => by
    change phasedWordReading [] ends ascending clock = 0
    exact phasedWordReading_nil _ _ _
  | count + 1, rows => by
    rw [OfFn.Basic.ofFn_succ, Flatten.flatMap_cons, phase_append, sumFin_succ]
    have tail : List.ofFn (fun position : Fin count => id position.succ) =
        (List.ofFn id : List (Fin count)).map Fin.succ :=
      (OfFn.Basic.map_ofFn (function := (id : Fin count → Fin count)) (transform := Fin.succ)).symm
    rw [tail, Flatten.flatMap_map]
    exact congrArg (phasedWordReading (rows 0) ends ascending clock + ·)
      (phase_ofFn_flatMap ends ascending clock fun position : Fin count => rows position.succ)

/-- The original normal orientation commutes with the finite angular sum. -/
private theorem directed_sum (positive : Bool) {count : Nat} (terms : Fin count → Rational) :
    sumFin (fun position => Differential.directed positive (terms position)) =
      Differential.directed positive (sumFin terms) := by
  cases positive with
  | true => rfl
  | false => exact sumFin_neg terms

/-- Applying the original normal polarity leaves absolute error unchanged. -/
private theorem directed_sub_abs (positive : Bool) (first last : Rational) :
    Fraction.abs (Differential.directed positive first - Differential.directed positive last) =
      Fraction.abs (first - last) := by
  cases positive with
  | true => rfl
  | false =>
    change Fraction.abs (-first - -last) = _
    rw [show -first - -last = -(first - last) by ring1, Bounds.Abs.abs_neg_direct]

variable (word : FrameWord angles)

/-- The borrowed local frame word uses the actual original central phases and its two shared wall connectors. -/
private theorem local_phases (position : Fin orbit.length) :
    (word.rowsAt frames frameForward position).map (fun row => (row.ends, row.ascending)) =
      (word.readAt position).word.attachedPhases
        (closed.frameEntryPort orbit walls frames frameForward position)
        (closed.frameExitPort orbit walls frames frameForward position) := by
  let read := word.readAt position
  let entry := closed.frameEntryPort orbit walls frames frameForward position
  let exit := closed.frameExitPort orbit walls frames frameForward position
  let arc := bank (orbit.node position)
  let phase := fun row : FrameScan orbit => (row.ends, row.ascending)
  let forward := frameClockAscending arc
  let localEntry := PortSegment.between entry read.word.source
  let localExit := PortSegment.between read.word.target exit
  rw [word.rowsAt_read frames frameForward position, read.word.attachedPhases_eq, List.map_cons,
    Map.map_append, Map.map_map]
  have phase_eq (role : FrameScanRole) (scan : PortSegment arc.entry.planarClock arc.entry.clockAscending) :
      phase ⟨position, role, scan⟩ =
        angularScanPhase scan (match role with | .central => forward | .entry | .exit => true) := by
    unfold phase
    rw [FrameScan.ends_read, FrameScan.ascending_read, angularScanPhase_eq]
    rfl
  exact congrArg₂ List.cons (phase_eq .entry localEntry) (congrArg₂ List.append
    (Map.map_congr_left fun scan _ => phase_eq .central scan)
    (congrArg List.singleton (phase_eq .exit localExit)))

/-- Sum the fees of the exact two wall attachments in each original retained arc. -/
public def wallAngularFee (period : Quadrature) : Rational :=
  let scale := period.read 1 / period.fullTurnDenominator
  sumFin fun position => scale * (word.readAt position).word.attachmentFee
    (closed.frameEntryPort orbit walls frames frameForward position)
    (closed.frameExitPort orbit walls frames frameForward position)

/-- The original sampled angular term is within the exact chord and wall fees of its attached word.

The same angular attempts supply every chord fee and cached phase row.
Every original request uses the supplied common period, and the original
chord clock remains the one in the attached attempts.
-/
public theorem periodValue_gap_le (angular : AngularTotal angles) (boundary : BoundaryTotal observed)
    (period : Quadrature) (samePeriod : ∀ position, (requests position).period = period) :
    Fraction.abs (word.periodValue frames frameForward period grid - boundary.terms.angular) ≤
      angular.allowance + word.wallAngularFee frames frameForward period := by
  let sign := (bank start).projectionFrame.2
  let scale := period.read 1 / period.fullTurnDenominator
  let rows := word.rowsAt frames frameForward
  let rowAngle := fun position => ((observed.get position).terms.get (boundary.complete position)).angular
  let measured := fun position => phasedWordReading (rows position) FrameScan.ends FrameScan.ascending grid
  let fees := fun position => ((angles.get position).val.values.get (angular.complete position)).2
  let attachments := fun position => scale * (word.readAt position).word.attachmentFee
    (closed.frameEntryPort orbit walls frames frameForward position)
    (closed.frameExitPort orbit walls frames frameForward position)
  have atPosition (position : Fin orbit.length) :
      Fraction.abs (scale * measured position - Differential.directed sign (rowAngle position)) ≤
        fees position + attachments position := by
    let read := word.readAt position
    let original := observed.get position
    let terms := original.terms.get (boundary.complete position)
    let chords := (angles.get position).val.values.get (angular.complete position)
    let entry := closed.frameEntryPort orbit walls frames frameForward position
    let exit := closed.frameExitPort orbit walls frames frameForward position
    have readTerms : original.reading.totals = some terms :=
      original.terms_eq.symm.trans (Option.some_get (boundary.complete position)).symm
    have readChords : read.sampled.path.chordValues = some (chords.1, chords.2) :=
      ((congrArg Observation.AngularOutcome.values read.sampled_eq).trans
        (Observation.AngularOutcome.observed_values read.sampled)).symm.trans
          (Option.some_get (angular.complete position)).symm
    have paid := read.word.attachedPhases_gap_le entry exit readTerms readChords
    have phase := (phase_map (fun row : FrameScan orbit => (row.ends, row.ascending))
      Prod.fst Prod.snd grid (rows position)).symm
    rw [word.local_phases frames frameForward position] at phase
    change measured position = phasedWordReading (read.word.attachedPhases entry exit) Prod.fst Prod.snd grid at phase
    have orientation : Orientation.positive (bank (orbit.node position)).patch.orientation = sign :=
      congrArg Prod.snd (closed.projectionFrame_eq orbit position)
    change Fraction.abs (scale * measured position - Differential.directed sign terms.angular) ≤
      chords.2 + scale * read.word.attachmentFee entry exit
    unfold scale
    rw [phase, ← orientation, ← samePeriod position]
    exact paid
  have flat := phase_ofFn_flatMap FrameScan.ends FrameScan.ascending grid rows
  rw [word.periodValue_read, word.rows_read, flat, boundary.angular_eq]
  change Fraction.abs (Differential.directed sign (scale * sumFin measured) -
    sumFin rowAngle) ≤ angular.allowance + word.wallAngularFee frames frameForward period
  have directedFalseOrTrue (value : Rational) :
      Differential.directed sign (Differential.directed sign value) = value := by
    unfold sign
    cases (bank start).projectionFrame.2
    · change - -value = value
      ring1
    · rfl
  have readGap : Fraction.abs (scale * sumFin measured - Differential.directed sign (sumFin rowAngle)) ≤
      angular.allowance + word.wallAngularFee frames frameForward period := by
    rw [← directed_sum sign, ← sumFin_mul_left, ← sumFin_sub, angular.allowance_eq, wallAngularFee, ← sumFin_add]
    exact (abs_sumFin_le _).trans (sumFin_le atPosition)
  calc
    _ = Fraction.abs (Differential.directed sign (scale * sumFin measured) -
        Differential.directed sign (Differential.directed sign (sumFin rowAngle))) := by
      rw [directedFalseOrTrue]
    _ = _ := directed_sub_abs sign _ _
    _ ≤ _ := readGap

variable {frames frameForward}

set_option genInjectivity false in
/-- Both original grids pay the retained depth checks and the original angular-to-Euler comparison. -/
public structure EulerAngularPayment
    (boundary : BoundaryTotal observed) (region : Region [closed.keptPolygon orbit])
    (period clock : Quadrature) (required : Nat × Nat) (radius retag : Rational) where
  /-- The original rational quarter-period grid pays the first cutoff. -/
  periodReady : required.1 ≤ period.depth
  /-- The original chord-clock grid pays the second cutoff. -/
  clockReady : required.2 ≤ clock.depth
  /-- The charge for the original angular paths and their actual shared wall attachments. -/
  retagValue : Rational
  /-- The retained charge has the same value as the exact fold on the original word. -/
  retag_eq : retagValue = retag
  /-- The original positive-chart angular reading approximates independent Euler. -/
  paid : Fraction.abs (boundary.terms.angular -
    (region.triangles.mesh.triangulation.eulerCharacteristic : Rational)) ≤ retagValue + radius

set_option genInjectivity false in
/-- The actual angular request records which of its two original grids pays the selected cutoff. -/
public inductive EulerAngularOutcome
    (boundary : BoundaryTotal observed) (region : Region [closed.keptPolygon orbit])
    (period clock : Quadrature) (required : Nat × Nat) (radius retag : Rational) where
  /-- The selected period cutoff is later than the original period grid. -/
  | periodUnpaid (later : period.depth < required.1)
  /-- The original period grid pays, and the selected affine chord cutoff is later. -/
  | clockUnpaid (periodReady : required.1 ≤ period.depth) (later : clock.depth < required.2)
  /-- Both original grids pay, and the fees bound the original angular term against the checked Euler count. -/
  | ready (payment : EulerAngularPayment boundary region period clock required radius retag)

variable (frames frameForward)

/-- Check the cutoff against the two original grids, then pay the signed angular difference.

The checked polygon supplies its independent Euler count. The original
angular paths and same common period supply the two retained retagging
fees. Failed depth comparisons retain the budget and selected cutoff.
-/
public def checkEulerAngular (angular : AngularTotal angles) (boundary : BoundaryTotal observed)
    (chords : closed.ChordReadings orbit)
    (forward : ∀ position, closed.ChordForward orbit position (chords.get position).val)
    (region : Region [closed.keptPolygon orbit]) (winding : region.WindingCheck) (accepted : winding.fans.Accepted)
    (period : Quadrature) (samePeriod : ∀ position, (requests position).period = period)
    (radius : Rational) (positive : 0 < radius) :
    let cutoff := word.eulerPeriodCutoff frames frameForward chords forward region winding accepted radius positive
    (depths : {value : Nat × Nat // value = cutoff.val}) ×
      EulerAngularOutcome boundary region period grid depths.val radius
        (angular.allowance + word.wallAngularFee frames frameForward period) := by
  let cutoff := word.eulerPeriodCutoff frames frameForward chords forward region winding accepted radius positive
  refine ⟨⟨cutoff.val, rfl⟩, ?_⟩
  if periodReady : cutoff.val.1 ≤ period.depth then
    if clockReady : cutoff.val.2 ≤ grid.depth then
      let retag := angular.allowance + word.wallAngularFee frames frameForward period
      let phaseValue := word.periodValue frames frameForward period grid
      let euler : Rational := region.triangles.mesh.triangulation.eulerCharacteristic
      refine .ready ⟨periodReady, clockReady, retag, rfl, ?_⟩
      have mounted := word.periodValue_gap_le frames frameForward angular boundary period samePeriod
      have straight := cutoff.property period grid periodReady clockReady
      change Fraction.abs (boundary.terms.angular - euler) ≤ retag + radius
      rw [show boundary.terms.angular - euler =
        (boundary.terms.angular - phaseValue) + (phaseValue - euler) by ring1]
      exact (Bounds.Abs.abs_add_le_direct _ _).trans
        (Arithmetic.add_le_add_direct ((Bounds.Abs.abs_sub_comm_direct _ _).le.trans mounted) straight)
    else exact .clockUnpaid periodReady (Nat.lt_of_not_ge clockReady)
  else exact .periodUnpaid (Nat.lt_of_not_ge periodReady)

end FrameWord
end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank
