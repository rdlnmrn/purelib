module

public import Purelib.Calculus.Jet.Progressive.Quadratic.Trace.Automatic.Arithmetic
public import Purelib.Calculus.Jet.Quadratic.Composition.Bound

/-!
# Automatic trace composition on retained bounded increments

A fixed quadrance bound on the original increment sequence controls the
composed remainder factors. The same five original channel operations
provide transport without changing the displayed parameter box or samples.
-/

public section

namespace Purelib.Calculus.Jet.Progressive.Quadratic.Trace.Automatic.Arithmetic

open Purelib.Data
open Purelib.Approximation.Gaussian.Sequence.Geometric
open Purelib.Calculus.Jet.Progressive.Quadratic
open Purelib.Calculus.Jet.Progressive.Quadratic.Trace.Transport

/-- Compose the two original quadratic traces using a fixed bound on their actual increment quadrance.

The exact original inner displacement is the outer increment. Their
retained channel products and sum provide all five transports, and each
certificate uses the same displayed bound for its quadratic sensitivity.
-/
@[expose] def composeAutomaticOnBound {increment : Nat → Gaussian.Basic.Canonical} (inner : Trace increment)
    (outer : Trace (fun index => (inner.certificate index).output - (inner.certificate index).base))
    (bound : Rat.Fraction.Rational) (within : ∀ index, Gaussian.Basic.Canonical.normSq (increment index) ≤ bound) :
    Trace increment := by
  let certificates := fun index =>
    (inner.certificate index).composeOnBound (outer.certificate index) bound (within index)
  let incrementChannel := (Channel.incrementField inner)
  let baseChannel := (Channel.baseField outer)
  let outputChannel := (Channel.outputField outer)
  let slopeChannel := (Channel.slopeField inner).mul (Channel.slopeField outer)
  let remainderChannel :=
    ((Channel.remainderField inner).mul (Channel.slopeField outer)).add (Channel.remainderField outer)
  have baseChannel' : Approximation.Gaussian.Sequence.Geometric.Channel (fun index => (certificates index).base) :=
    baseChannel.map (by intro index; rfl)
  have outputChannel' : Approximation.Gaussian.Sequence.Geometric.Channel (fun index => (certificates index).output) :=
    outputChannel.map (by intro index; rfl)
  have slopeChannel' : Approximation.Gaussian.Sequence.Geometric.Channel (fun index => (certificates index).slope) :=
    slopeChannel.map (by intro index; rfl)
  have remainderChannel' :
      Approximation.Gaussian.Sequence.Geometric.Channel (fun index => (certificates index).remainder) :=
    remainderChannel.map (by intro index; rfl)
  exact Trace.ofTransport
    (Transport.Channel.transportOfChannels incrementChannel baseChannel' outputChannel'
      slopeChannel' remainderChannel')

/-- Every bounded automatic-composition certificate is the same original pointwise bounded composition. -/
theorem composeAutomaticOnBound_certificate {increment : Nat → Gaussian.Basic.Canonical} (inner : Trace increment)
    (outer : Trace (fun index => (inner.certificate index).output - (inner.certificate index).base))
    (bound : Rat.Fraction.Rational) (within : ∀ index, Gaussian.Basic.Canonical.normSq (increment index) ≤ bound)
    (index : Nat) :
    (composeAutomaticOnBound inner outer bound within).certificate index =
      (inner.certificate index).composeOnBound (outer.certificate index) bound (within index) := rfl

end Purelib.Calculus.Jet.Progressive.Quadratic.Trace.Automatic.Arithmetic
