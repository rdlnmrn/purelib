module

import Purelib.RootIsolation.SquareRoot.Newton.Search.Expansion
import Purelib.RootIsolation.SquareRoot.Newton.Observation
import Purelib.Computation.Query.Basic
import Purelib.Computation.Query.Boundary
import Purelib.Computation.Query.Computation
import Purelib.Computation.Query.Replay
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic

/-! # Complete root search with nested residual and occurrence checks -/

namespace TestPurelib.RootIsolation.SquareRoot.Newton.Search.Expansion

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Computation.Query
open Purelib.RootIsolation.SquareRoot.Newton.Search

/-- Consume the actual polynomial-root and positive-imaginary occurrence checks at one original proposal. -/
private def handler (point : Canonical) : Protocol (Canonical × Bool) Bool Bool :=
  (Protocol.query (point, false)).bind fun root =>
    (Protocol.query (point, true)).map fun occurrence => root && occurrence

/-- Read every query and reply in occurrence order, including repeated exchanges. -/
private def entries {Question Reply : Type} (trace : Basic.Trace Question Reply) : List (Question × Reply) :=
  trace.map fun entry => (entry.query, entry.reply)

/-- Compare the selected rational point and every original acceptance exchange. -/
private def sameExecution (left right : Basic.Execution Canonical Bool (Option Canonical)) : Bool :=
  decide (left.value = right.value) && decide (entries left.trace = entries right.trace)

/-- Fail the finite consumer regression when its supplied condition does not hold. -/
private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

/-- Check one bounded search against its exact expected result and ordered acceptance log.

Both original and nested traces are compared completely. Exact replay must
retain the original execution, reject malformed logs, and preserve the execution
when replies outside its consumed boundary change.
-/
private def checkCase (label : String) (parameter : Canonical) (fuel : Nat)
    (grid : Fraction.Rational) (proposal : Canonical) (oracle : Canonical × Bool → Bool)
    (expectedValue : Option Canonical) (expectedOuter : List (Canonical × Bool)) : IO Unit := do
  let computation := Observation.Expansion.computation handler parameter fuel grid proposal
  let recorded := computation.run oracle
  let direct := Observation.search parameter fuel grid proposal
  let original := direct.run (fun point => ((handler point).run oracle).value)
  let expectedInner := expectedOuter.flatMap fun entry =>
    [((entry.1, false), oracle (entry.1, false)), ((entry.1, true), oracle (entry.1, true))]
  check (decide (recorded.value.value = expectedValue) &&
      decide (entries recorded.value.trace = expectedOuter) &&
      decide (entries recorded.trace = expectedInner) && sameExecution recorded.value original)
    s!"{label}: expanded search changed a complete result or an ordered original/internal log"
  match direct.replayExact original.trace with
  | .error _ => throw (IO.userError s!"{label}: original search rejected its complete acceptance log")
  | .ok replayed =>
      check (decide (replayed = original.value)) s!"{label}: original replay changed its selected point"
  match computation.replayExact recorded.trace with
  | .error _ => throw (IO.userError s!"{label}: expanded search rejected its exact nested transcript")
  | .ok replayed =>
      check (sameExecution replayed original) s!"{label}: expanded replay changed the original execution"
  let outside : Canonical × Bool := (⟨9, 9⟩, false)
  let falseOverlay := Boundary.Trace.overlay recorded.trace (fun _ => false)
  let trueOverlay := Boundary.Trace.overlay recorded.trace (fun _ => true)
  check (!falseOverlay outside && trueOverlay outside)
    s!"{label}: outside control did not change an unconsumed reply"
  let changedFalse := computation.run falseOverlay
  let changedTrue := computation.run trueOverlay
  check (sameExecution changedFalse.value recorded.value && sameExecution changedTrue.value recorded.value &&
      decide (entries changedFalse.trace = entries recorded.trace) &&
      decide (entries changedTrue.trace = entries recorded.trace))
    s!"{label}: outside replies changed the complete execution or either ordered log"
  match recorded.trace with
  | [] =>
      match computation.replayExact [⟨(proposal, false), true⟩] with
      | .error (.trailing actual) =>
          check (decide (actual = (proposal, false)))
            s!"{label}: empty search changed the unused query in its replay failure"
      | _ => throw (IO.userError s!"{label}: zero-fuel replay consumed an unused callback")
  | first :: second :: rest =>
      let badQuery := (first.query.1, !first.query.2)
      let badTrace := ⟨badQuery, first.reply⟩ :: second :: rest
      match computation.replayExact [], computation.replayExact badTrace,
          computation.replayExact (second :: first :: rest),
          computation.replayExact recorded.trace.dropLast,
          computation.replayExact (recorded.trace ++ [first]) with
      | .error (.missing missing), .error (.mismatch expected actual _),
          .error (.mismatch reorderedExpected reorderedActual _),
          .error (.missing truncated), .error (.trailing trailing) =>
          check (decide (missing = first.query) && decide (expected = first.query) &&
              decide (actual = badQuery) && decide (reorderedExpected = first.query) &&
              decide (reorderedActual = second.query) && truncated.2 && decide (trailing = first.query))
            s!"{label}: malformed replay changed its concrete missing, mismatched or trailing query"
      | _, _, _, _, _ =>
          throw (IO.userError s!"{label}: exact replay accepted a missing, mismatched, reordered, \
            truncated or trailing log")
  | [_] => throw (IO.userError s!"{label}: a two-question handler lost one of its exchanges")

/-- Execute the original residual/occurrence checks and the finite axis, fuel and Newton continuations.

Fixed small searches check each axis short circuit, repeated points and replies,
zero callbacks at zero fuel, exhausted fuel, the quarter-grid Newton successor,
and changes to each consumed check.
-/
public def run : IO Unit := do
  let oracle : Canonical × Bool → Bool := fun question =>
    if question.2 then decide (0 < question.1.im) else decide (question.1 * question.1 = (⟨0, 2⟩ : Canonical))
  checkCase "actual root" ⟨0, 2⟩ 1 (1 / 4) ⟨1, 1⟩ oracle
    (some ⟨1, 1⟩) [(⟨1, 1⟩, true)]
  checkCase "changed residual" ⟨0, 2⟩ 1 (1 / 4) ⟨1, 1⟩
    (fun question => if question.2 then oracle question else false)
    none [(⟨1, 1⟩, false)]
  checkCase "changed occurrence" ⟨0, 2⟩ 1 (1 / 4) ⟨1, 1⟩
    (fun question => if question.2 then false else oracle question)
    none [(⟨1, 1⟩, false)]
  let accepts (target : Canonical) : Canonical × Bool → Bool := fun question =>
    if question.2 then true else decide (question.1 = target)
  checkCase "real axis" ⟨4, 0⟩ 1 (1 / 4) ⟨1, 1⟩ (accepts ⟨1, 0⟩)
    (some ⟨1, 0⟩) [(⟨1, 0⟩, true)]
  checkCase "imaginary axis" ⟨4, 0⟩ 1 (1 / 4) ⟨1, 1⟩ (accepts ⟨0, 1⟩)
    (some ⟨0, 1⟩) [(⟨1, 0⟩, false), (⟨0, 1⟩, true)]
  checkCase "unprojected point" ⟨4, 0⟩ 1 (1 / 4) ⟨1, 1⟩ (accepts ⟨1, 1⟩)
    (some ⟨1, 1⟩) [(⟨1, 0⟩, false), (⟨0, 1⟩, false), (⟨1, 1⟩, true)]
  let rejects : Canonical × Bool → Bool := fun question => question.2
  checkCase "repeated rejected points" ⟨4, 0⟩ 2 (1 / 4) ⟨0, 0⟩ rejects none
    [(⟨0, 0⟩, false), (⟨0, 0⟩, false), (⟨0, 0⟩, false),
      (⟨0, 0⟩, false), (⟨0, 0⟩, false), (⟨0, 0⟩, false)]
  checkCase "zero fuel" ⟨0, 2⟩ 0 (1 / 4) ⟨1, 1⟩ oracle none []
  checkCase "quarter-grid Newton successor" ⟨0, 2⟩ 2 (1 / 4) ⟨2, 1⟩ (accepts ⟨19 / 16, 7 / 8⟩)
    (some ⟨19 / 16, 7 / 8⟩) [(⟨2, 1⟩, false), (⟨19 / 16, 7 / 8⟩, true)]
  checkCase "finite Newton exhaustion" ⟨0, 2⟩ 2 (1 / 4) ⟨2, 1⟩ rejects
    none [(⟨2, 1⟩, false), (⟨19 / 16, 7 / 8⟩, false)]
  IO.print "composed root search: axis order, fuel, Newton/grid, both logs and exact replay/erasure passed\n"

end TestPurelib.RootIsolation.SquareRoot.Newton.Search.Expansion
