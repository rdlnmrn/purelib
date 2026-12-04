module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading.Graph
public import Purelib.Approximation.Gaussian.Observation.Transcript
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Signed transport between the graph references of two original native readings -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading.GraphComparison

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_sq_direct abs_sub_comm_direct)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {first : Prepared firstInput equation} {last : Prepared lastInput equation}
  {firstDepth lastDepth firstClock lastClock : Nat} {firstGrid lastGrid : QuarterPeriod.Quadrature}
  {firstNative : CurvatureReading first firstDepth firstClock firstGrid}
  {lastNative : CurvatureReading last lastDepth lastClock lastGrid}
  {firstAttempts : firstNative.GraphAttempts} {lastAttempts : lastNative.GraphAttempts}
  (before : GraphComparison firstNative firstAttempts) (after : GraphComparison lastNative lastAttempts)

/-- Transport a signed native comparison to two independently retained signed graph readings.

The two original chart calibration charges flank the native spatial
transport. Each charge uses its own aggregate and already normalized
full-turn units, so the period grids need not agree.
-/
public def gapOfNative (native : {fee : Rational // Fraction.abs (lastNative.value - firstNative.value) ≤ fee}) :
    {fee : Rational // Fraction.abs (after.value - before.value) ≤ fee} := by
  refine ⟨after.allowance + native.val + before.allowance, ?_⟩
  have lastGap : Fraction.abs (after.value - lastNative.value) ≤ after.allowance :=
    (abs_sub_comm_direct _ _).le.trans after.paid
  rw [show after.value - before.value =
    ((after.value - lastNative.value) + (lastNative.value - firstNative.value)) +
      (firstNative.value - before.value) by ring1]
  exact (abs_add_le_direct _ _).trans
    (Arithmetic.add_le_add_direct ((abs_add_le_direct _ _).trans
      (Arithmetic.add_le_add_direct lastGap native.property)) before.paid)

/-- The computed transport pays the two separate chart calibrations and the original native bound. -/
public theorem gapOfNative_val
    (native : {fee : Rational // Fraction.abs (lastNative.value - firstNative.value) ≤ fee}) :
    (before.gapOfNative after native).val = after.allowance + native.val + before.allowance := (rfl)

set_option genInjectivity false in
/-- The requested signed comparison keeps its actual enclosure even when it is too wide. -/
public inductive GapPayment (native : {fee : Rational // Fraction.abs (lastNative.value - firstNative.value) ≤ fee})
    (request : Request) where
  /-- The retained full-turn allowance pays the squared request on these two graph values. -/
  | paid (bound : {fee : Rational // Fraction.abs (after.value - before.value) ≤ fee})
      (original : bound = before.gapOfNative after native)
      (within : (after.value - before.value) ^ 2 < request.targetSq)
  /-- The actual computed enclosing fee leaves the requested accuracy unresolved. -/
  | accuracy (bound : {fee : Rational // Fraction.abs (after.value - before.value) ≤ fee})
      (original : bound = before.gapOfNative after native)
      (outside : ¬ bound.val ^ 2 < request.targetSq)

/-- Check the caller's exact squared error against the retained geometric transport. -/
public def payGapOfNative (native : {fee : Rational // Fraction.abs (lastNative.value - firstNative.value) ≤ fee})
    (request : Request) : GapPayment before after native request :=
  let bound := before.gapOfNative after native
  if paid : bound.val ^ 2 < request.targetSq then
    .paid bound rfl (by
      have squared := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) bound.property 2
      rw [abs_sq_direct] at squared
      exact squared.trans_lt paid)
  else .accuracy bound rfl paid

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading.GraphComparison

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading.GraphCheck

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {first : Prepared firstInput equation} {last : Prepared lastInput equation}
  {firstDepth lastDepth firstClock lastClock : Nat} {firstGrid lastGrid : QuarterPeriod.Quadrature}
  {firstNative : CurvatureReading first firstDepth firstClock firstGrid}
  {lastNative : CurvatureReading last lastDepth lastClock lastGrid}

/-- A graph inspection retained an exact original unresolved tag. -/
@[expose] public def Unresolved (check : firstNative.GraphCheck) : Prop :=
  match check with
  | .unresolved .. => True
  | .certified .. => False

set_option genInjectivity false in
/-- The paired outcome retains the original failed obligation or the paid signed transport.

The two graph checks retain all tested tags, including the first rejected
face, row and column of an unresolved chart bank. The native certificate
is separate from the two graph calibration charges.
-/
public inductive PairPayment (before : firstNative.GraphCheck) (after : lastNative.GraphCheck)
    (native : Option {fee : Rational // Fraction.abs (lastNative.value - firstNative.value) ≤ fee})
    (request : Request) where
  /-- An original tag of the first graph bank has unresolved chart evidence. -/
  | firstUnresolved (failed : before.Unresolved)
  /-- An original tag of the last graph bank has unresolved chart evidence. -/
  | lastUnresolved (failed : after.Unresolved)
  /-- The original spatial comparison did not supply a native bound. -/
  | nativeUnresolved (missing : native = none)
  /-- Both original graph banks and the original signed native bridge were used for the result. -/
  | compared {firstAttempts : firstNative.GraphAttempts} {lastAttempts : lastNative.GraphAttempts}
      (first : GraphComparison firstNative firstAttempts) (last : GraphComparison lastNative lastAttempts)
      (firstRead : before = .certified firstAttempts first) (lastRead : after = .certified lastAttempts last)
      (bound : {fee : Rational // Fraction.abs (lastNative.value - firstNative.value) ≤ fee})
      (nativeRead : native = some bound) (result : GraphComparison.GapPayment first last bound request)

/-- Compare two exact retained graph checks using the supplied original native enclosure. -/
public def payPair (before : firstNative.GraphCheck) (after : lastNative.GraphCheck)
    (native : Option {fee : Rational // Fraction.abs (lastNative.value - firstNative.value) ≤ fee})
    (request : Request) : PairPayment before after native request :=
  match before, after, native with
  | .unresolved .., _, _ => .firstUnresolved True.intro
  | .certified .., .unresolved .., _ => .lastUnresolved True.intro
  | .certified .., .certified .., none => .nativeUnresolved rfl
  | .certified _ first, .certified _ last, some bound =>
    .compared first last rfl rfl bound rfl (first.payGapOfNative last bound request)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading.GraphCheck
