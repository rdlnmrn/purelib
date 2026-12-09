module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Transport
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Transport
public import Purelib.RootIsolation.Power.Frame.SegmentLift

/-! A sampled endpoint transport retains its original trace's rational
lift and the target label selected from the original comparison bank.
The terminal program comparison consumes that stored label and fibre;
it does not follow the trace or classify a root again.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Segment.Budget.Transport

open Purelib.RootIsolation.Power.Frame
open Purelib
open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Riemann.Branches
open Purelib.Approximation.Gaussian.Equivalence

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {start stop : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
  {segment : Geometry.ClearPath.ClearSegment polynomial baseAmbient start stop}
  {budget : Budget segment degree} {left right : ClearSheetContinuation.Subdivision.Endpoint}
  {first : Frame.Realization (polynomial.eval (segment.pointAt left.parameter)) degree}
  {last : Frame.Realization (polynomial.eval (segment.pointAt right.parameter)) degree}

/-- The original sampled trace and its cached classification in the same supplied target frame.

The trace lift retains the actual terminal fibre and intermediate label.
The final label is read once from the original stored comparison row at
that same intermediate label, preserving both original frame owners.
-/
@[expose] def Lift (transport : Transport budget left right first last) (sheet : Fin degree.value) : Type 1 :=
  (samples : Trace.Lift transport.source transport.trace sheet) ×
    {target : Fin degree.value // target = transport.comparison.target samples.finish}

namespace Lift

/-- Sample the original retained trace once and cache its same original-target classification label. -/
def ofTransport (transport : Transport budget left right first last) (sheet : Fin degree.value) :
    Lift transport sheet :=
  let samples := Trace.Lift.ofTrace transport.source transport.trace sheet
  let target := transport.comparison.target samples.finish
  ⟨samples, target, rfl⟩

variable {transport : Transport budget left right first last} {sheet : Fin degree.value}

/-- Read the same stored rational root polygon and synchronized original parameter word. -/
@[expose] def samples (lifted : Lift transport sheet) : Trace.Lift transport.source transport.trace sheet := lifted.1

/-- Read the cached final label in the original supplied target frame. -/
@[expose] def target (lifted : Lift transport sheet) : Fin degree.value := lifted.2.val

/-- The cached final label reads the original comparison at the same retained intermediate label. -/
theorem target_readback (lifted : Lift transport sheet) :
    lifted.target = transport.comparison.target lifted.samples.finish := lifted.2.property

/-- The cached original-target label is the actual original endpoint matching on the source sheet. -/
theorem target_eq (lifted : Lift transport sheet) : lifted.target = transport.matching.forward sheet := by
  exact lifted.target_readback.trans
    ((congrArg transport.comparison.target lifted.samples.finish_eq).trans (transport.matching_forward sheet).symm)

/-- Read the cached terminal fibre at the original transport's requested target parameter.

Only the endpoint equality transports the already stored fibre. Reading
this value does not traverse the original trace to find its terminal.
-/
@[expose] def terminal (lifted : Lift transport sheet) : Fibre budget right :=
  transport.endpoint ▸ lifted.samples.terminal

/-- Transporting the parameter index preserves the same retained centre and label. -/
private theorem center_cast {source target : ClearSheetContinuation.Subdivision.Endpoint}
    (same : source = target) (fibre : Fibre budget source) (index : Fin degree.value) :
    Preparation.Budget.FibreAt.center (same ▸ fibre) index = Preparation.Budget.FibreAt.center fibre index := by
  cases same
  rfl

/-- The cached root polygon ends at the same retained terminal fibre at the requested target parameter. -/
theorem endpoint (lifted : Lift transport sheet) :
    Polygon.Chain.terminal lifted.samples.base lifted.samples.vertices =
      Preparation.Budget.FibreAt.center lifted.terminal lifted.samples.finish :=
  lifted.samples.endpoint.trans (center_cast transport.endpoint lifted.samples.terminal lifted.samples.finish).symm

/-- The cached terminal fibre is the original transport's same terminal preparation. -/
theorem terminal_eq (lifted : Lift transport sheet) : lifted.terminal = transport.terminal :=
  congrArg (fun fibre => transport.endpoint ▸ fibre) lifted.samples.terminal_eq

/-- The sampled finish uses the original supplied target frame as its same retained nominal parent. -/
theorem terminal_original (lifted : Lift transport sheet) : lifted.terminal.original = last :=
  (congrArg Preparation.Budget.Fibre.original lifted.terminal_eq).trans transport.terminal_original

/-- Compare the same cached terminal root program to its cached occurrence in the original target frame.

The comparison reads the original stored classification row at the cached
trace label. Both equality transports preserve that complete program
comparison without evaluating the trace matching or another preparation.
-/
def terminal_equivalent (transport : Transport budget left right first last) (lifted : Lift transport sheet) :
    NamedEquivalent
      (((lifted.terminal.frame.owners lifted.samples.finish).value last.1).name)
      (((last.2.val.owners lifted.target).value last.1).name) :=
  transport.comparison.equivalent_of_eq lifted.terminal.frame
    (congrArg (fun fibre : Fibre budget right => (show Frame last.1 degree from fibre.frame))
      lifted.terminal_eq.symm)
    lifted.samples.finish lifted.target lifted.target_readback.symm

end Lift

end Purelib.RootIsolation.Power.Frame.Preparation.Segment.Budget.Transport
