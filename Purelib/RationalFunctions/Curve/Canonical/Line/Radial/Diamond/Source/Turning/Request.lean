module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning
public import Purelib.Approximation.Gaussian.Observation.Transcript
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction

/-!
# Requested enclosures of a retained signed-turn reading

Two original request results retain the exact completed reading, its initial
recording and the actual successor history. Each transition consumes the
preceding cached state; source, quotient and period constructors are absent.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.TurnObservation

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Approximation.Gaussian.Observation.Source (Recording)

variable {parameter : Rational} {source : Source parameter} {turn : Lifted parameter}
  {originalWord : List RefinementProgram}
  {comparison : RefinementProgram.OutputSumComparison originalWord source.word}
  {outputs : VectorData CoherentNamed 4} {period : CoherentNamed × GeometricApproximation}
  {denominator : Division.Prepared comparison.first}

/-- Two actual request results retain their original signed-turn reading and initial empty recording.

Both positive requests and their chronological successor relation remain
indices. The original first and second results retain their snapshots,
replies, refinement histories and strict accuracy certificates.
-/
abbrev Requests (actual : TurnObservation source turn comparison outputs period denominator)
    (first second : Request) :=
  (initial : {recording : Recording actual.reading.name.process actual.reading.name.state //
    recording = Recording.initial actual.reading.name.process actual.reading.name.state}) ×
  (before : Recording.RequestResult initial.val first) ×
  Recording.RequestResult before.next second

/-- Execute two supplied positive requests on the same completed reading, retaining each actual transition once. -/
def requests (actual : TurnObservation source turn comparison outputs period denominator)
    (first second : Request) : actual.Requests first second :=
  let reading := actual.reading
  let initial := Recording.initial reading.name.process reading.name.state
  let before := initial.prepareRequest first
  let after := before.next.prepareRequest second
  ⟨⟨initial, rfl⟩, before, after⟩

namespace Requests

variable {actual : TurnObservation source turn comparison outputs period denominator} {first second : Request}

/-- Both retained replies pay their own original positive squared-error requests. -/
theorem accurate (completed : actual.Requests first second) :
    completed.2.1.occurrence.reply.radiusSq < first.targetSq ∧
      completed.2.2.occurrence.reply.radiusSq < second.targetSq := by
  constructor
  · have paid := completed.2.1.occurrence.accurate
    rewrite [completed.2.1.questionEq] at paid
    exact paid
  · have paid := completed.2.2.occurrence.accurate
    rewrite [completed.2.2.questionEq] at paid
    exact paid

/-- The exact final occurrence list contains the same two retained results in execution order. -/
theorem occurrences (completed : actual.Requests first second) :
    completed.2.2.next.occurrences =
      [completed.2.1.occurrence, completed.2.2.occurrence] := by
  have empty : completed.1.val.occurrences = [] :=
    congrArg Recording.occurrences completed.1.property
  exact completed.2.2.occurrencesEq.trans
    ((congrArg (fun entries => entries ++ [completed.2.2.occurrence])
      completed.2.1.occurrencesEq).trans
      (congrArg (fun entries => (entries ++ [completed.2.1.occurrence]) ++
        [completed.2.2.occurrence]) empty))

/-- The retained successor path records the two original requests, including repeated or differently ordered targets. -/
theorem path (completed : actual.Requests first second) :
    completed.2.2.next.current.path = [first, second] := by
  have empty : completed.1.val.current.path = [] :=
    congrArg (fun recording => recording.current.path) completed.1.property
  exact completed.2.2.pathEq.trans
    ((congrArg (fun entries => entries ++ [second]) completed.2.1.pathEq).trans
      (congrArg (fun entries => (entries ++ [first]) ++ [second]) empty))

/-- The first transition refines the same completed reading's original state. -/
theorem first_state (completed : actual.Requests first second) :
    completed.2.1.snapshot.state = actual.reading.name.process.refine actual.reading.name.state
      first.targetSq first.positive := by
  have same := (congrArg (fun snapshot => snapshot.state) completed.2.1.snapshotEq).trans
    (completed.1.val.current.request_state first)
  have initial : completed.1.val.current.state = actual.reading.name.state :=
    congrArg (fun recording => recording.current.state) completed.1.property
  exact same.trans (congrArg (fun state => actual.reading.name.process.refine state
    first.targetSq first.positive) initial)

/-- The second transition consumes the exact first cached snapshot rather than replaying its request. -/
theorem second_state (completed : actual.Requests first second) :
    completed.2.2.snapshot.state = actual.reading.name.process.refine completed.2.1.snapshot.state
      second.targetSq second.positive := by
  exact ((congrArg (fun snapshot => snapshot.state) completed.2.2.snapshotEq).trans
    (completed.2.1.next.current.request_state second)).trans
      (congrArg (fun state => actual.reading.name.process.refine state second.targetSq second.positive)
        (congrArg (fun snapshot => snapshot.state) completed.2.1.currentEq))

end Requests

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.TurnObservation

end
