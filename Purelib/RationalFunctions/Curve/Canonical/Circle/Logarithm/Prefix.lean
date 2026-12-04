module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Loop
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning.Prefix
public import Purelib.Integration.Path.Primitive.Reversal
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Arithmetic.Add

/-!
# Operational periods of actual signed circle prefixes

The supplied original forward and genuinely reversed primitive paths retain
their own source programs. An ordered orientation word reads those exact
banks, including repeated occurrences. Finite source FTC and reversal derive
its operational multiple; the integer is independently read from the same
original four-quarter comparison caches.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Path.Primitive (PrimitivePath)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve.RationalCurve

variable {firstPrepared : Turning.Prepared (circle 1) 0 1}
  {secondPrepared : Turning.Prepared (circle Data.Gaussian.Constants.imaginaryUnit) 0 1}
  {thirdPrepared : Turning.Prepared (circle (-1)) 0 1}
  {fourthPrepared : Turning.Prepared (circle (-Data.Gaussian.Constants.imaginaryUnit)) 0 1}

/-- Retain the actual forward or genuinely reversed source bank at each signed original prefix occurrence. -/
@[expose] def prefixPrograms {start finish : CoherentNamed} (forward : PrimitivePath start finish)
    (backward : PrimitivePath finish start) (word : List Bool) : List RefinementProgram :=
  let forwardPrograms := forward.programs
  let backwardPrograms := backward.programs
  word.flatMap (fun clockwise => if clockwise then backwardPrograms else forwardPrograms)

/-- The ordered original prefix banks have the operational signed multiple derived from finite source FTC.

The backward path is the supplied genuine parameter reversal. No source
program is replaced by a coefficient-scaled program, and no period value
or exponential identity is an input.
-/
def prefix_output {start finish : CoherentNamed} (forward : PrimitivePath start finish)
    (backward : PrimitivePath finish start) (_backward_eq : backward = forward.reverseParameter) (word : List Bool) :
    Equivalence.NamedEquivalent (RefinementProgram.outputSum (prefixPrograms forward backward word)).name
      (intMultiple (prefixCount word) forward.integralSum).name := by
  induction word with
  | nil => exact Equivalence.NamedEquivalent.refl _
  | cons clockwise tail retained =>
      have append := RefinementProgram.outputSum_append
        (if clockwise then backward.programs else forward.programs) (prefixPrograms forward backward tail)
      have head : Equivalence.NamedEquivalent
          (RefinementProgram.outputSum (if clockwise then backward.programs else forward.programs)).name
          (intMultiple (if clockwise then -1 else 1) forward.integralSum).name := by
        cases clockwise
        · change Equivalence.NamedEquivalent (RefinementProgram.outputSum forward.programs).name
            (CoherentNamed.add forward.integralSum (CoherentNamed.Coherence.exact 0)).name
          rewrite [← forward.integralSum_eq_outputSum]
          exact (Arithmetic.Add.coherentAdd_zero_right _).symm
        · change Equivalence.NamedEquivalent (RefinementProgram.outputSum backward.programs).name
            (intMultiple (-1) forward.integralSum).name
          rewrite [← backward.integralSum_eq_outputSum]
          exact (forward.integralSum_reverse_endpoints backward).trans (intMultiple_neg_one _).symm
      exact append.trans ((Congruence.coherentAdd_respects _ _ _ _ head retained).trans
        (intMultiple_add forward.integralSum _ _).symm)

/-- An actual retained signed prefix source path has the period coefficient computed from its original geometric scans.

The exact ordered program readback binds the supplied physical prefix
source path to its forward and genuinely reversed original occurrences.
Both original source endpoints and all program/cache banks are retained.
The supplied endpoint caches are consumed directly; chart-output provenance
is checked only in erased proof arguments.
-/
def prefix_period {prefixStart prefixFinish : CoherentNamed}
    (seed terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (start finish : CoherentNamed) (_start_eq : start = seed.output) (_finish_eq : finish = terminal.output)
    (forward : PrimitivePath start finish)
    (_canonical : forward.programs = (unitLoop seed).2.programs)
    (backward : PrimitivePath finish start)
    (backward_eq : backward = forward.reverseParameter) (word : List Bool)
    (prefixPath : PrimitivePath prefixStart prefixFinish)
    (programs_eq : prefixPath.programs = prefixPrograms forward backward word)
    (first : Turning.Reduction firstPrepared kernel 1) (second : Turning.Reduction secondPrepared kernel 1)
    (third : Turning.Reduction thirdPrepared kernel 1) (fourth : Turning.Reduction fourthPrepared kernel 1)
    (turn : Lifted (1 : Rational)) (turn_eq : turn = prefixTurn first second third fourth word)
    (correction : Lifted.Correction (Lifted.zero first.1.traversal.positive) turn) :
    Equivalence.NamedEquivalent prefixPath.integralSum.name
      (intMultiple correction.value forward.integralSum).name := by
  rewrite [prefixPath.integralSum_eq_outputSum, programs_eq,
    prefixCorrection_value first second third fourth word turn turn_eq correction]
  exact prefix_output forward backward backward_eq word

end Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm
