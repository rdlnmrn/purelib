module

import Purelib.Computation.Query.Computation
import Purelib.Computation.Query.CertifiedBatch

/-! # Checked request expansion preserves order and stops at the actual failed handler -/

namespace TestPurelib.Computation.Query.CheckedExpansion

open Purelib.Computation.Query

/-- Expand one actual query through a checked reply, retaining the failed request's identity. -/
private def handler (question : Nat) : Protocol Nat Nat (Except Nat Nat) :=
  (Protocol.query question).map fun reply => if reply = 0 then .error question else .ok reply

/-- Return a point only when its observed reply is nonzero. -/
private def batchPoint (index : Nat) : Protocol Nat Nat (Except Nat Unit) :=
  (Protocol.query index).map fun reply => if reply = 0 then .error index else .ok ()

/-- Make two finite adaptive requests, passing the actual first reply to the second request. -/
private def pairUsing {m : Type → Type} [Monad m] (read : Nat → m Nat) : m Nat := do
  let first ← read 1
  let second ← read (first + 1)
  pure (first + second)

/-- Check expansion and batch ordering, successful replay and retained early failures. -/
public def run : IO Unit := do
  let computation := pairUsing (CheckedRecording.query handler)
  let success := computation.run (fun question => question + 1)
  match success.value with
  | .ok outer =>
      unless outer.value == 6 && outer.trace.map (fun entry => entry.query) == [1, 3] &&
          success.trace.map (fun entry => entry.query) == [1, 3] do
        throw (IO.userError "checked expansion lost reply-dependent ordering or either complete request log")
      match computation.replayExact success.trace with
      | .ok (.ok replayed) =>
          unless replayed.value == outer.value && replayed.trace.length == outer.trace.length do
            throw (IO.userError "checked expansion replay changed its complete outer result")
      | _ => throw (IO.userError "checked expansion rejected its successful inner transcript")
  | .error _ => throw (IO.userError "checked expansion rejected actual successful handlers")
  let failure := computation.run (fun _ => 0)
  match failure.value with
  | .error question =>
      unless question == 1 && failure.trace.map (fun entry => entry.query) == [1] do
        throw (IO.userError "checked expansion executed a later handler after the first concrete failure")
  | .ok _ => throw (IO.userError "checked expansion suppressed its actual handler failure")
  let recording := computation.record
  let recorded := recording.run (fun question => question + 1)
  let expected := [(1, 2), (3, 4)]
  unless recorded.value.trace.map (fun entry => (entry.query, entry.reply)) == expected &&
      recorded.trace.map (fun entry => (entry.query, entry.reply)) == expected do
    throw (IO.userError "protocol recording changed an ordered question or reply")
  let suffix : Basic.Trace Nat Nat := [⟨99, 7⟩]
  match recording.replay (recorded.trace ++ suffix) with
  | .ok (replayed, rest) =>
      unless replayed.trace.map (fun entry => (entry.query, entry.reply)) == expected &&
          rest.map (fun entry => (entry.query, entry.reply)) == [(99, 7)] do
        throw (IO.userError "protocol recording changed the consumed prefix or its retained suffix")
  | .error _ => throw (IO.userError "protocol recording rejected its successful trace and suffix")
  match recording.replay [⟨9, 7⟩] with
  | .error (.mismatch expected actual _) =>
      unless expected == 1 && actual == 9 do
        throw (IO.userError "protocol recording changed its first replay mismatch")
  | _ => throw (IO.userError "protocol recording accepted a mismatched first question")
  let recordedFailure := recording.run (fun _ => 0)
  match recordedFailure.value.value with
  | .error question =>
      unless question == 1 && recordedFailure.value.trace.map (fun entry => (entry.query, entry.reply)) == [(1, 0)] &&
          recordedFailure.trace.map (fun entry => (entry.query, entry.reply)) == [(1, 0)] do
        throw (IO.userError "protocol recording lost a failed execution or its actual reply")
  | .ok _ => throw (IO.userError "protocol recording suppressed a checked-handler failure")
  let batch := Protocol.certifiedBatchProgress (fun index : Nat => index) (fun _ => Unit)
    (fun index _ => index) (fun _ _ => rfl) (fun index _ invalid => index + invalid) batchPoint [1, 2, 1]
  let batchSuccess := batch.run (fun _ => 1)
  match batchSuccess.value with
  | .ok completed =>
      unless completed.val == [1, 2, 1] && batchSuccess.trace.map (fun entry => entry.query) == [1, 2, 1] do
        throw (IO.userError "certified protocol batch changed successful occurrences or their trace")
  | .error _ => throw (IO.userError "certified protocol batch rejected successful points")
  let batchFailure := batch.run (fun index => if index = 2 then 0 else 1)
  match batchFailure.value with
  | .error stopped =>
      unless stopped.before == [1] && stopped.failed == 2 && stopped.after == [1] &&
          stopped.completed.val == [1] && stopped.reason == 3 &&
          batchFailure.trace.map (fun entry => entry.query) == [1, 2] do
        throw (IO.userError "certified protocol batch changed the stopped prefix, failure or trace")
  | .ok _ => throw (IO.userError "certified protocol batch suppressed a point failure")
  IO.print "checked composition: adaptive success, exact replay and first-handler early failure passed\n"

end TestPurelib.Computation.Query.CheckedExpansion
