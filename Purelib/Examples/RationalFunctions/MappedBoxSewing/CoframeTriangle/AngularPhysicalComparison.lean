module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularPhysical
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularPhysicalTrace

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularDiagonalSources

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawRadialCanonical

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base

import Purelib.Examples.RationalFunctions.MappedBoxSewing
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Vector.Basic
public import Purelib.Approximation.Gaussian.Arithmetic.Add
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
public import Purelib.Approximation.Gaussian.Equivalence

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.Triangle.Angular.Physical

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

namespace Trace

/-- The actual signed six-entry Trace word contracts only its four exact-zero slots to the same two retained heads. -/
private def compact : NamedEquivalent traceOutput.name
    (CoherentNamed.add firstObservation.output DiagonalSources.phaseObservation.output).name := by
  let zero := CoherentNamed.Coherence.exact 0
  let first := firstObservation.output
  let last := DiagonalSources.phaseObservation.output
  let tail := CoherentNamed.add zero (CoherentNamed.add last (CoherentNamed.add zero zero))
  have lastCompared : NamedEquivalent (CoherentNamed.add last (CoherentNamed.add zero zero)).name last.name :=
    (Congruence.coherentAdd_respects last last (CoherentNamed.add zero zero) zero
      (NamedEquivalent.refl last.name) (Add.coherentAdd_zero_left zero)).trans
        (Add.coherentAdd_zero_right last)
  have tailCompared : NamedEquivalent tail.name last.name :=
    (Add.coherentAdd_zero_left (CoherentNamed.add last (CoherentNamed.add zero zero))).trans lastCompared
  change NamedEquivalent (CoherentNamed.add zero (CoherentNamed.add zero (CoherentNamed.add first tail))).name
    (CoherentNamed.add first last).name
  exact (Add.coherentAdd_zero_left (CoherentNamed.add zero (CoherentNamed.add first tail))).trans
    ((Add.coherentAdd_zero_left (CoherentNamed.add first tail)).trans
      (Congruence.coherentAdd_respects first first tail last (NamedEquivalent.refl first.name) tailCompared))

/-- The actual whole Trace source word has zero payment from genuine original signed reversal and exact-zero slots. -/
public def zero : NamedEquivalent traceOutput.name (CoherentNamed.Coherence.exact 0).name := compact.trans cancellation

/-- Whole-Trace cancellation keeps its true two-source signed-substitution factor after scalar slot removal. -/
private theorem zero_original : zero = compact.trans cancellation := by rfl

/-- The original full four-Trace source fold remains its same retained productive object. -/
private abbrev originalOutput := angularOutput

/-- The actual triangle Trace word compares to the original four-Trace word by two genuine source-zero payments.

The original whole-box frame/form source comparison and Green factors
already pay the second word. The new true two-Trace reverse substitution
pays the triangle word. Both nominal source folds and every retained
controller remain separate operands of this operational comparison.
-/
private def originalCompared : NamedEquivalent traceOutput.name originalOutput.name :=
  zero.trans local_source_closed.symm

/-- The Trace-word transport keeps the independently computed old whole-box source controller unchanged. -/
private theorem original_compared_original : originalCompared = zero.trans local_source_closed.symm := by rfl

/-- The same old complete four-Trace fold and its original whole-box source payment remain direct retained values. -/
private def retainedOriginal := (originalOutput, local_source_closed)

/-- Complete original Trace-fold adoption retains its own source/form/Green payment rather than recreating it. -/
private theorem retainedOriginal_original : retainedOriginal = (angularOutput, local_source_closed) := by rfl

end Trace

/-- The actual six-source physical word retains the old four-Trace correction plus the same canonical period. -/
private def originalTraceCompared : NamedEquivalent output.name
    (CoherentNamed.add Trace.originalOutput Raw.Radial.Canonical.period.1).name :=
  periodCompared.trans
    (Congruence.coherentAdd_respects traceOutput Trace.originalOutput
      Raw.Radial.Canonical.period.1 Raw.Radial.Canonical.period.1 Trace.originalCompared
      (NamedEquivalent.refl Raw.Radial.Canonical.period.1.name))

/-- The retained original Trace correction uses only the actual physical split and paid original-word transport. -/
private theorem original_trace_compared_original : originalTraceCompared =
    periodCompared.trans
      (Congruence.coherentAdd_respects traceOutput Trace.originalOutput
        Raw.Radial.Canonical.period.1 Raw.Radial.Canonical.period.1 Trace.originalCompared
        (NamedEquivalent.refl Raw.Radial.Canonical.period.1.name)) := by rfl

/-- The original physical six-source tangent word has the same retained canonical period by actual paid Trace sewing.

The physical/Trace/coframe coefficient split remains separately retained.
Only the independently proved whole-Trace signed source cancellation
removes its correction; no geometric winding, exponential identity or
Euler value supplies a source premise.
-/
@[expose] public def period : NamedEquivalent output.name Raw.Radial.Canonical.period.1.name :=
  periodCompared.trans
    ((Congruence.coherentAdd_respects traceOutput (CoherentNamed.Coherence.exact 0)
      Raw.Radial.Canonical.period.1 Raw.Radial.Canonical.period.1 Trace.zero
      (NamedEquivalent.refl Raw.Radial.Canonical.period.1.name)).trans
        (Add.coherentAdd_zero_left Raw.Radial.Canonical.period.1))

/-- The final physical-period payment preserves the actual Trace source word and its independent cancellation factor. -/
private theorem period_original : period =
    periodCompared.trans
      ((Congruence.coherentAdd_respects traceOutput (CoherentNamed.Coherence.exact 0)
        Raw.Radial.Canonical.period.1 Raw.Radial.Canonical.period.1 Trace.zero
        (NamedEquivalent.refl Raw.Radial.Canonical.period.1.name)).trans
          (Add.coherentAdd_zero_left Raw.Radial.Canonical.period.1)) := by rfl


end Coframe.Triangle.Angular.Physical

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
