module
import Purelib.Integration.Cell.Source.Exceptional
import Purelib.Integration.Cell.Source.Exceptional.Producer
import Purelib.Integration.Cell.Source.Exceptional.Observation
import Purelib.Integration.Cell.Source.Comparison.Weights
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring
import Init.System.IO
import Init.System.IOError

/-! Finite exceptional-source requests with actual rational point readings. -/

namespace TestPurelib.Integration.Cell.Source.Exceptional

open Purelib.Approximation
open Purelib.Computation.Query
open Purelib.Data.Rat
open Purelib.Integration
open Purelib.Integration.SourceFrontier

/-- A constant source value obeys every positive variation request. -/
private theorem constantVariation (value variation : Fraction.Rational) (positive : 0 < variation) :
    value - variation ≤ value ∧ value ≤ value + variation := by
  have negative := Fraction.Order.Arithmetic.neg_le_neg_direct positive.le
  rw [neg_zero] at negative
  have lower := Fraction.Order.Arithmetic.add_le_add_right_direct negative value
  have upper := Fraction.Order.Arithmetic.add_le_add_right_direct positive.le value
  have lowerEq : -variation + value = value - variation := by ring1
  have upperEq : variation + value = value + variation := by ring1
  rw [lowerEq, Fraction.Field.zero_add] at lower
  rw [Fraction.Field.zero_add, upperEq] at upper
  exact ⟨lower, upper⟩

/-- The exact zero source. -/
private def zeroSource (_ : Fraction.Rational) : Fraction.Rational := 0

/-- Zero magnitude remains valid with repeated and endpoint exceptions. -/
private def zeroModulus : Rational.Exceptional.Modulus zeroSource where
  points := [0, 1 / 2, 1 / 2, 1]
  magnitude := 0
  magnitude_nonnegative := by decide
  bounded := fun _ _ _ => by
    change -(0 : Fraction.Rational) ≤ 0 ∧ (0 : Fraction.Rational) ≤ 0
    decide
  radius := fun _ => 1
  radius_pos := fun _ _ => by decide
  variation := fun variation positive _ _ _ _ _ _ _ => constantVariation 0 variation positive

/-- A fixed positive request for the zero-source examples. -/
private def request80 : AccuracyRequest :=
  ⟨80, Fraction.Cast.Order.natCast_pos_direct (by decide : 0 < 80)⟩

/-- The actual zero-source result with a nonempty exceptional list. -/
private def zeroResult : SourceFrontier.Exceptional.Result zeroModulus :=
  SourceFrontier.Exceptional.build zeroModulus request80

/-- Uniform variation of the exact zero source. -/
private def zeroUniform : Rational.Uniform.Modulus zeroSource where
  radius := fun _ => 1
  radius_pos := fun _ _ => by decide
  variation := fun variation positive _ _ _ _ _ _ => constantVariation 0 variation positive

/-- The empty-exception constructor reuses the original uniform source modulus. -/
private def emptyModulus : Rational.Exceptional.Modulus zeroSource :=
  Rational.Exceptional.ofUniform zeroUniform 0 (by decide) (fun _ _ _ => by
    change -(0 : Fraction.Rational) ≤ 0 ∧ (0 : Fraction.Rational) ≤ 0
    decide)

/-- The exact empty-exception result from the same zero source. -/
private def emptyResult : SourceFrontier.Exceptional.Result emptyModulus :=
  SourceFrontier.Exceptional.build emptyModulus request80

/-- A rational step whose value at the jump differs from both neighboring constant values. -/
private def stepSource (point : Fraction.Rational) : Fraction.Rational :=
  if point = 1 / 2 then 1 / 2 else if point < 1 / 2 then 0 else 1

/-- The step is globally bounded and constant on every rational interval avoiding its retained jump. -/
private def stepModulus : Rational.Exceptional.Modulus stepSource where
  points := [1 / 2]
  magnitude := 1
  magnitude_nonnegative := by decide
  bounded := by
    intro point _ _
    unfold stepSource
    split
    · decide
    · split <;> decide
  radius := fun _ => 1
  radius_pos := fun _ _ => by decide
  variation := by
    intro variation positive first second _ ordered _ noExceptions _
    have noHalf := noExceptions (1 / 2) List.mem_cons_self
    have firstNe : first ≠ 1 / 2 := by
      intro equal
      apply noHalf
      rw [← equal]
      exact ⟨le_rfl, ordered⟩
    have secondNe : second ≠ 1 / 2 := by
      intro equal
      apply noHalf
      rw [← equal]
      exact ⟨ordered, le_rfl⟩
    have same : stepSource first = stepSource second := by
      by_cases firstBefore : first < 1 / 2
      · by_cases secondBefore : second < 1 / 2
        · unfold stepSource
          rw [ite_eq_right firstNe, ite_eq_left firstBefore, ite_eq_right secondNe, ite_eq_left secondBefore]
        · have after := Fraction.Order.Arithmetic.le_of_not_gt_direct secondBefore
          exact (noHalf ⟨firstBefore.le, after⟩).elim
      · by_cases secondBefore : second < 1 / 2
        · have after := Fraction.Order.Arithmetic.le_of_not_gt_direct firstBefore
          exact (secondBefore.2 (Fraction.Order.Basic.le_trans _ _ _ after ordered)).elim
        · unfold stepSource
          rw [ite_eq_right firstNe, ite_eq_right firstBefore, ite_eq_right secondNe, ite_eq_right secondBefore]
    rw [same]
    exact constantVariation (stepSource second) variation positive

/-- The first fixed positive request for the step. -/
private def request32 : AccuracyRequest :=
  ⟨32, Fraction.Cast.Order.natCast_pos_direct (by decide : 0 < 32)⟩

/-- The computed three-cell source frontier for the step. -/
private def stepResult : SourceFrontier.Exceptional.Result stepModulus :=
  SourceFrontier.Exceptional.build stepModulus request32

/-- The second fixed positive request for the step. -/
private def request64 : AccuracyRequest :=
  ⟨64, Fraction.Cast.Order.natCast_pos_direct (by decide : 0 < 64)⟩

/-- An independently requested second frontier of the same finite step rule. -/
private def secondStepResult : SourceFrontier.Exceptional.Result stepModulus :=
  SourceFrontier.Exceptional.build stepModulus request64

/-- The same finite step constructor supplies the original persistent integration process. -/
private def stepProcess : IntegrationProcess (SourcePoint stepSource) :=
  (SourceFrontier.Exceptional.producer stepModulus).integrationProcess

/-- A saved nonempty request history for the actual step source. -/
private def savedStep : stepProcess.State :=
  stepProcess.request stepProcess.initial request32.tolerance request32.positive

/-- The exceptional observer retains the actual saved step-source points. -/
private def stepBank := stepResult.frontier.cells.map (fun cell => cell.item)
private def stepPrepared := SourceFrontier.Exceptional.Preparation.prepare stepModulus request32
private def observedStep := Exceptional.Observation.computation stepModulus stepBank request32
private def stepOracle := SourceFrontier.Observation.originalReply stepSource stepPrepared.partition

example := Exceptional.Observation.computation_original stepModulus stepBank request32

example := Exceptional.Observation.computation_replay stepModulus stepBank request32

/-- All original step-mesh starts are already saved and require no source request. -/
example : (observedStep.run stepOracle).trace.length = 0 := by decide +kernel

/-- Without a saved bank, the original marked and regular three-cell mesh requests all three starts. -/
example : let program := Exceptional.Observation.computation stepModulus [] request32
    (program.run stepOracle).trace.length = 3 := by decide +kernel

/-- The actual nonempty step history has a complete public-request observer and replay. -/
example := Exceptional.Observation.historyComputation_original stepModulus savedStep request64

example := Exceptional.Observation.historyComputation_replay stepModulus savedStep request64

/-- The step reads the original rational jump and both neighboring rational pieces. -/
example : stepSource (1 / 4) = 0 ∧ stepSource (1 / 2) = 1 / 2 ∧ stepSource (3 / 4) = 1 := by decide +kernel

/-- The zero-magnitude constructor produces a zero-width enclosure despite repeated endpoint exceptions. -/
example : (integralBound zeroResult.frontier.cells).width = 0 ∧ zeroResult.answer = 0 := by decide +kernel

/-- The empty-exception construction computes an actual finite source frontier and its midpoint. -/
example : emptyResult.frontier.cells.length = 2 ∧ emptyResult.answer = 0 := by decide +kernel

/-- Only the retained cell containing the rational jump is marked on the computed three-cell grid. -/
example : stepResult.frontier.cells.map (fun cell => cell.item.interval.marked stepModulus.points) =
    [false, true, false] := by decide +kernel

/-- The actual finite step-source enclosure meets its original request. -/
example : (integralBound stepResult.frontier.cells).width < 32 := stepResult.accurate

/-- Continuing the saved step-source history uses actual certified frontier splits. -/
example : IntegrationFrontierRefines
    (stepProcess.frontier (stepProcess.request savedStep request64.tolerance request64.positive))
    (stepProcess.frontier savedStep) := stepProcess.request_refines savedStep request64.tolerance request64.positive

/-- Distinct requests for the same step source agree up to their two original enclosure widths. -/
example : Fraction.abs (stepResult.answer - secondStepResult.answer) ≤
    (integralBound stepResult.frontier.cells).width + (integralBound secondStepResult.frontier.cells).width :=
  (SourceFrontier.commonReadings stepResult.frontier secondStepResult.frontier).answers_difference_le_of_same
    _ _ stepResult.answer_contains secondStepResult.answer_contains (fun _ _ _ => rfl)

/-- The original occurrence type of the fixed three-cell step preparation. -/
private abbrev StepEntry := SourceFrontier.Observation.Entry stepPrepared.partition

/-- Every data field of a displayed exact source point. -/
private def pointData (point : SourcePoint stepSource) :=
  (point.interval.start, point.interval.finish, point.point, point.reading)

/-- The original requested interval and complete returned point data. -/
private def exchangeData (exchange : Basic.Exchange StepEntry (SourcePoint stepSource)) :=
  (exchange.query.val.start, exchange.query.val.finish, pointData exchange.reply)

/-- Every data field of a returned source-derived range cell. -/
private def cellData (cell : IntegrationCell (SourcePoint stepSource)) :=
  (pointData cell.item, cell.weight, cell.lower, cell.upper)

/-- The independently fixed data of the original three-cell source frontier. -/
private def expectedCells : List ((Fraction.Rational × Fraction.Rational × Fraction.Rational × Fraction.Rational) ×
    Fraction.Rational × Fraction.Rational × Fraction.Rational) :=
  [((0, 1 / 3, 0, 0), 1 / 3, -8, 8),
    ((1 / 3, 2 / 3, 1 / 3, 0), 1 / 3, -1, 1),
    ((2 / 3, 1, 2 / 3, 1), 1 / 3, -7, 9)]

/-- The independently fixed ordered original requests and their complete replies. -/
private def expectedExchanges : List (Fraction.Rational × Fraction.Rational ×
    (Fraction.Rational × Fraction.Rational × Fraction.Rational × Fraction.Rational)) :=
  [(0, 1 / 3, (0, 1 / 3, 0, 0)),
    (1 / 3, 2 / 3, (1 / 3, 2 / 3, 1 / 3, 0)),
    (2 / 3, 1, (2 / 3, 1, 2 / 3, 1))]

/-- An exact source reading at the original jump, used as a deliberately wrong reply tag. -/
private def wrongPoint : SourcePoint stepSource :=
  SourcePoint.observe stepSource ⟨1 / 2, 1 / 2⟩ (1 / 2) le_rfl le_rfl

/-- Replace the requested first or later reply by the actual source's different jump tag. -/
private def rejectedOracle (first : Bool) (entry : StepEntry) : SourcePoint stepSource :=
  if entry.val.start == (if first then 0 else 1 / 3) then wrongPoint else stepOracle entry

/-- Check the typed original interval and actual wrong reported tag. -/
private def rejected {A : Type} (first : Bool)
    (result : Except (SourceFrontier.Observation.InvalidTag stepPrepared.partition) A) : Bool :=
  match result with
  | .error invalid =>
      invalid.entry.val.start == (if first then 0 else 1 / 3) &&
        invalid.entry.val.finish == (if first then 1 / 3 else 2 / 3) && invalid.reported == 1 / 2
  | .ok _ => false

/-- Forward one original source request and optionally stop at the second occurrence. -/
private def forward (stop : Bool) (entry : StepEntry) :
    Protocol StepEntry (SourcePoint stepSource) (Except Bool (SourcePoint stepSource)) :=
  (Protocol.query entry).map fun reply =>
    if stop && entry.val.start == 1 / 3 then .error true else .ok reply

/-- Execute the exceptional source's fixed finite frontier, saved-point and rejection contracts.

The checks retain complete ordered point payloads, original cell weights and
ranges, typed first and later failures, checked transport and replay. A
coarser continuation reuses the actual completed frontier without evaluating
an initial fine-request history or issuing any fresh source request. -/
public def run : IO Unit := do
  let fresh := Exceptional.Observation.computation stepModulus [] request32
  let complete := fresh.run stepOracle
  unless complete.trace.map exchangeData == expectedExchanges do
    throw (IO.userError "exceptional source changed its complete ordered requests or reply data")
  match complete.value with
  | .ok result =>
      unless result.val.frontier.cells.map cellData == expectedCells do
        throw (IO.userError "exceptional source changed its original intervals, readings, weights or ranges")
  | .error _ => throw (IO.userError "exceptional source rejected its original exact replies")
  match fresh.replayExact complete.trace with
  | .ok (.ok result) =>
      unless result.val.frontier.cells.map cellData == expectedCells do
        throw (IO.userError "exceptional source replay changed its complete original frontier")
  | _ => throw (IO.userError "exceptional source failed replay of its successful original trace")
  let hits := observedStep.run (fun _ => wrongPoint)
  unless hits.trace.isEmpty do
    throw (IO.userError "exceptional source requested a reply already present in its full saved bank")
  match hits.value with
  | .ok result =>
      unless result.val.frontier.cells.map cellData == expectedCells do
        throw (IO.userError "exceptional source cache hits changed the original saved point data")
  | .error _ => throw (IO.userError "exceptional source inspected an unrequested wrong reply on a cache hit")
  let mixed :=  (Exceptional.Observation.computation stepModulus (stepBank.take 1) request32).run stepOracle
  unless mixed.trace.map exchangeData == expectedExchanges.drop 1 do
    throw (IO.userError "exceptional source changed the ordered misses after its retained first point")
  match mixed.value with
  | .ok result =>
      unless result.val.frontier.cells.map cellData == expectedCells do
        throw (IO.userError "exceptional source lost its retained first point or changed later returned cells")
  | .error _ => throw (IO.userError "exceptional source rejected its mixed saved and returned source points")
  for first in [true, false] do
    let failed := fresh.run (rejectedOracle first)
    let expectedPrefix : List (Fraction.Rational × Fraction.Rational ×
        (Fraction.Rational × Fraction.Rational × Fraction.Rational × Fraction.Rational)) := if first then
        [(0, 1 / 3, (1 / 2, 1 / 2, 1 / 2, 1 / 2))]
      else [(0, 1 / 3, (0, 1 / 3, 0, 0)), (1 / 3, 2 / 3, (1 / 2, 1 / 2, 1 / 2, 1 / 2))]
    unless failed.trace.map exchangeData == expectedPrefix && rejected first failed.value do
      throw (IO.userError "exceptional source changed a typed invalid tag, attempted payload or stopping prefix")
    match fresh.replayExact failed.trace with
    | .ok result =>
        unless rejected first result do
          throw (IO.userError "exceptional source replay changed its actual typed source-tag failure")
    | .error _ => throw (IO.userError "exceptional source could not replay its source-tag failure prefix")
    let recorded := Exceptional.Observation.computationRecordedWith stepModulus [] request32 (forward false)
    let checked := recorded.run (rejectedOracle first)
    unless checked.trace.map exchangeData == expectedPrefix do
      throw (IO.userError "exceptional checked forwarding changed its rejected outer prefix")
    match checked.value with
    | .ok execution =>
        unless execution.trace.map exchangeData == expectedPrefix && rejected first execution.value do
          throw (IO.userError "exceptional checked forwarding lost the original completed rejection execution")
    | .error _ => throw (IO.userError "exceptional checked forwarding confused a source tag with transport failure")
  let recording := Exceptional.Observation.computationRecordedWith stepModulus [] request32 (forward false)
  let recorded := recording.run stepOracle
  unless recorded.trace.map exchangeData == expectedExchanges do
    throw (IO.userError "exceptional checked forwarding changed its successful outer exchanges")
  match recorded.value with
  | .ok execution =>
      unless execution.trace.map exchangeData == expectedExchanges do
        throw (IO.userError "exceptional checked forwarding lost its complete original inner exchanges")
      match execution.value with
      | .ok result =>
          unless result.val.frontier.cells.map cellData == expectedCells do
            throw (IO.userError "exceptional checked forwarding changed its completed original frontier")
      | .error _ => throw (IO.userError "exceptional checked forwarding rejected an original source tag")
  | .error _ => throw (IO.userError "exceptional checked forwarding reported a false transport failure")
  let stopped := (Exceptional.Observation.computationRecordedWith stepModulus [] request32 (forward true)).run
    stepOracle
  unless stopped.trace.map exchangeData == expectedExchanges.take 2 do
    throw (IO.userError "exceptional checked transport lost its attempted failure or continued afterward")
  match stopped.value with
  | .error true => pure ()
  | _ => throw (IO.userError "exceptional checked transport changed its distinct failure layer")
  let laterPrepared := Exceptional.Preparation.prepare stepModulus request64
  let bank := Producer.effectiveBank stepResult.frontier []
  let freshLater := Exceptional.Observation.historyFreshPrepared stepModulus bank request64 laterPrepared rfl
  let reused := SourceFrontier.Observation.Continuation.computation laterPrepared.partition
    (Exceptional.producer stepModulus) stepResult.frontier [] request64 freshLater
  let reuse := reused.run (fun _ => wrongPoint)
  unless reuse.trace.isEmpty do
    throw (IO.userError "exceptional coarse continuation requested a fresh source reply despite its saved frontier")
  match reuse.value with
  | .ok (.reused demand _) =>
      unless demand.tolerance == request64.tolerance do
        throw (IO.userError "exceptional coarse continuation changed its retained request")
  | _ => throw (IO.userError "exceptional coarse continuation failed to retain its already accurate frontier")
  match reused.replayExact reuse.trace with
  | .ok (.ok step) =>
      unless step.frontier.cells.map cellData == expectedCells do
        throw (IO.userError "exceptional coarse continuation replay changed its actual saved frontier")
  | _ => throw (IO.userError "exceptional coarse continuation could not replay its empty reuse trace")

end TestPurelib.Integration.Cell.Source.Exceptional
