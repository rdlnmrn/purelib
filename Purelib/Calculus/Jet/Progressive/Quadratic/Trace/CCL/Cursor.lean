module
public import Purelib.Approximation.Gaussian.Projective.Chart
public import Purelib.Approximation.Gaussian.Sequence.Reciprocal
import Purelib.Data.Gaussian.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent.CCL.Table.Reading
import Purelib.Calculus.Jet.Progressive.Quadratic.Trace.Basic
public import Purelib.Calculus.Jet.Progressive.Quadratic.Trace.Projection

open Purelib.Calculus.Jet.Progressive.Quadratic (Trace)

section
public section

/-!
# Synchronized quadratic laws for nonterminating CCL channels

A quadratic trace is one natural-number program which returns an exact
displayed quadratic certificate at every finite stage.  All five displayed
fields share one explicit geometric refinement modulus and one rational
centre bound.  Projecting a field therefore gives an ordinary coherent CCL
name, while retaining the common index at which the quadratic identity was
proved.  This is the semantic certificate missing from a bare value/slope
pair.

The trace never packages a completed value.  A request selects one natural
index, reads five Gaussian rationals, checks the exact identity there, and
starts five persistent ordinary CCL cursors at precisely that index.
-/

namespace Purelib.Calculus.Jet.Progressive.Quadratic.Trace
section Trace

open Purelib.Approximation.Gaussian.Name.Coherent.CCL
open Purelib.Data
/-- Initialize the five projected CCL cursors at one common trace index.

The table orders increment, base, output, slope and remainder channels. Each channel uses its own process-state
representation of the same supplied natural index. -/
@[expose] def cursorTableAt {increment : Nat →
  Gaussian.Basic.Canonical} (trace : Trace increment)
    (index : Nat) : Table.TableCursor :=
  Table.TableCursor.atApproximationIndex [trace.incrementApproximation, trace.baseApproximation,
    trace.outputApproximation, trace.slopeApproximation, trace.remainderApproximation] index

/-- The original quadratic certificate gives all five cursor readings at the same index. -/
theorem cursorTableAt_readings {increment : Nat → Gaussian.Basic.Canonical} (trace : Trace increment) (index : Nat) :
    (trace.cursorTableAt index).originReadings = [increment index, (trace.certificate index).base,
      (trace.certificate index).output, (trace.certificate index).slope, (trace.certificate index).remainder] := rfl

/-- The cursor table at any index retains the trace's five channels in their displayed order.

Each original channel is paired with its indexed cursor state; reading the table channels preserves the complete
original channel list. -/
@[simp] theorem cursorTableAt_channels {increment :
  Nat → Gaussian.Basic.Canonical}
    (trace : Trace increment) (index : Nat) :
    (trace.cursorTableAt index).channels = trace.channels := rfl

open Purelib.Approximation.Gaussian
open Purelib.Geometry.Projective

/-- Read the reciprocal of the base channel as a homogeneous expression with its original denominator cursor. -/
@[expose] def reciprocalBase {increment : Nat → Gaussian.Basic.Canonical} (trace : Trace increment) :
    Projective.Basic.Pair :=
  (Projective.Basic.Pair.ofAffine (Expression.leaf trace.baseChannel)).reciprocal

/-- Read the reciprocal of the output channel as a homogeneous expression with its original denominator cursor. -/
@[expose] def reciprocalOutput {increment : Nat → Gaussian.Basic.Canonical} (trace : Trace increment) :
    Projective.Basic.Pair :=
  (Projective.Basic.Pair.ofAffine (Expression.leaf trace.outputChannel)).reciprocal

/-- Both reciprocal readings retain the indexed certificate, even when either value is zero. -/
theorem reciprocal_readAt {increment : Nat → Gaussian.Basic.Canonical} (trace : Trace increment) (index : Nat) :
    trace.reciprocalBase.readAt trace.reciprocalBase.numerator.output.name.state (trace.baseState index) =
      (⟨1, (trace.certificate index).base⟩ : Line.GaussianLine) ∧
    trace.reciprocalOutput.readAt trace.reciprocalOutput.numerator.output.name.state (trace.outputState index) =
      (⟨1, (trace.certificate index).output⟩ : Line.GaussianLine) :=
  ⟨rfl, rfl⟩

/-- Inspect the homogeneous base reciprocal at a common trace index for affine readout on the original schedule. -/
@[expose] def checkReciprocalBase {increment : Nat → Gaussian.Basic.Canonical} (trace : Trace increment)
    (index : Nat) :=
  trace.baseApproximation.checkReciprocal index
    (trace.reciprocalBase.readAt trace.reciprocalBase.numerator.output.name.state (trace.baseState index))
    (trace.reciprocal_readAt index).1

/-- Inspect the homogeneous output reciprocal at the same trace index, retaining any original pole witness. -/
@[expose] def checkReciprocalOutput {increment : Nat → Gaussian.Basic.Canonical} (trace : Trace increment)
    (index : Nat) :=
  trace.outputApproximation.checkReciprocal index
    (trace.reciprocalOutput.readAt trace.reciprocalOutput.numerator.output.name.state (trace.outputState index))
    (trace.reciprocal_readAt index).2

end Trace

end Purelib.Calculus.Jet.Progressive.Quadratic.Trace

end
