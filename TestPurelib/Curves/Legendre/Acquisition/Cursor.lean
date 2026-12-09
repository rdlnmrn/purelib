module

import Purelib.Curves.Legendre.Acquisition.Words.Cursor
import Purelib.Examples.Approximation.Gaussian.Provenance.Rational.Cancellation
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
meta import Purelib.Curves.Legendre.Acquisition.Words.Cursor
meta import Purelib.Examples.Approximation.Gaussian.Provenance.Rational.Cancellation
meta import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic

/-! Cached signed word acquisition and fallback at an unpaid interval endpoint. -/

namespace TestPurelib.Curves.Legendre.Acquisition.Cursor

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Curves.Legendre.Acquisition
open Purelib.Data.CCL.Progressive
open Purelib.Data.CCL.Transducer
open Purelib.Examples.Approximation.Gaussian.Provenance.Rational.Cancellation
open Purelib.Data.Rat.Fraction (Rational)

/-- A returning source index detects an extra refinement even when the source already has zero radius. -/
private meta def check (height : Rational) (expected : Words.State.Route) (index : Nat) : IO Unit := do
  let channel := CoherentNamed.add (CoherentNamed.Coherence.exact ⟨0, height⟩) switchingInput
  let start := Words.State.start (Acquisition.Annotated.opaque channel)
  let input : Words.State.Input channel := { start with state := start.state.advance }
  let machine := Machine.initial channel.name.process input.state.retained.source
  let exactCursor := Machine.Semantics.Basic.ExactCursor.initial channel.name.process input.state.retained.source
  let snapshot := Machine.Snapshot.ofFrame (Cursor.Image.Machine.Frame.ofMachine machine)
    (Machine.Grammar.initial_invariant _ _)
  let history := (Machine.History.start snapshot).advance 6
  let recording := Observation.Cursor.Source.Recording.start (Observation.Cursor.Source.State.ofHistory history)
  let report := Words.acquireWithCursor input [] 1 (by decide) recording exactCursor
  let retainedIndex : Nat := report.1.next.state.retained.source.2
  unless decide (report.1.route = expected) && retainedIndex == index do
    throw (IO.userError "cursor word acquisition selected the wrong route or refined the wrong number of times")

#eval do
  check 2 .positive 1
  check (-2) .negative 1
  check 0 .near 1
  check 1 .positive 2

end TestPurelib.Curves.Legendre.Acquisition.Cursor
