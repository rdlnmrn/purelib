module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Segment.Source
import Purelib.Integration.Path.Primitive
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence

/-!
# Parallel original signed-circle source continuations

Two actual anchored continuations of the same signed circle parameter
retain separate chart, path, source-head and whole-fold owners. Their genuine
comparisons to one independently admitted whole coefficient derive equal
increments. Original primitive FTC then identifies the actual terminal
minus initial branch difference with the supplied joining path increment.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Segment.Source

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Path.Primitive
  (PrimitivePath primitiveDifference primitiveDifference_respects primitiveDifference_translate)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

variable (base : Canonical) (baseNonzero : base ≠ 0)
    (curve : RationalCurve) (curve_original : curve = circle base) (endpoint : Rational)
    (initialPoint : Canonical) (initialPoint_original : initialPoint = curve.point 0)
    (leftAnchor rightAnchor : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact initialPoint))
    (leftStart rightStart : CoherentNamed)
    (leftStart_original : leftStart = leftAnchor.output) (rightStart_original : rightStart = rightAnchor.output)
    (left : Realization leftStart (curve.point endpoint))
    (left_original : left = ofCurve base baseNonzero curve curve_original endpoint initialPoint
      initialPoint_original leftAnchor leftStart leftStart_original)
    (right : Realization rightStart (curve.point endpoint))
    (right_original : right = ofCurve base baseNonzero curve curve_original endpoint initialPoint
      initialPoint_original rightAnchor rightStart rightStart_original)
    (leftWord rightWord : List RefinementProgram)
    (leftWord_original : leftWord = left.programs) (rightWord_original : rightWord = right.programs)
    (differential : curve.Differential)
    (whole : RefinementProgram) (wholeAdmitted : whole.Admits (coefficient endpoint))
    (leftHeads : Fin leftWord.length → CoherentNamed) (rightHeads : Fin rightWord.length → CoherentNamed)
    (leftHeads_original : ∀ index, leftHeads index = (program leftWord index).output)
    (rightHeads_original : ∀ index, rightHeads index = (program rightWord index).output)
    (wholeOutput leftOutput rightOutput : CoherentNamed)
    (wholeOutput_original : wholeOutput = whole.output)
    (leftOutput_original : leftOutput = RefinementProgram.outputSum leftWord)
    (rightOutput_original : rightOutput = RefinementProgram.outputSum rightWord)
    (wholeGeometric leftGeometric rightGeometric : Geometric.GeometricApproximation)
    (wholeGeometric_original : wholeGeometric = whole.geometric)
    (leftGeometric_original : leftGeometric = RefinementProgram.geometricSum leftWord)
    (rightGeometric_original : rightGeometric = RefinementProgram.geometricSum rightWord)

/-- Adopt both original completed source comparisons and derive the actual terminal branch difference.

The two comparisons must be the genuine original signed-window procedures
on these exact independently retained banks and shared admitted source.
Their composition supplies equal path increments, rather than accepting
that equality or a branch discrepancy as a premise. The actual joining
path and both original continued outputs remain the owners of the result.
-/
def differenceOfComparisons
    (leftComparison : Equivalence.NamedEquivalent wholeOutput.name leftOutput.name)
    (_leftComparison_original : leftComparison = ofCurve_output_equivalent base baseNonzero curve curve_original
      endpoint initialPoint initialPoint_original leftAnchor leftStart leftStart_original left left_original
      leftWord leftWord_original differential whole wholeAdmitted leftHeads leftHeads_original
      wholeOutput leftOutput wholeOutput_original leftOutput_original wholeGeometric leftGeometric
      wholeGeometric_original leftGeometric_original)
    (rightComparison : Equivalence.NamedEquivalent wholeOutput.name rightOutput.name)
    (_rightComparison_original : rightComparison = ofCurve_output_equivalent base baseNonzero curve curve_original
      endpoint initialPoint initialPoint_original rightAnchor rightStart rightStart_original right right_original
      rightWord rightWord_original differential whole wholeAdmitted rightHeads rightHeads_original
      wholeOutput rightOutput wholeOutput_original rightOutput_original wholeGeometric rightGeometric
      wholeGeometric_original rightGeometric_original)
    (joiningPath : PrimitivePath leftStart rightStart)
    (leftFTC : Equivalence.NamedEquivalent left.path.integralSum.name
      (primitiveDifference leftStart left.output).name)
    (leftFTC_original : leftFTC = left.path.integralSum_eq_difference)
    (rightFTC : Equivalence.NamedEquivalent right.path.integralSum.name
      (primitiveDifference rightStart right.output).name)
    (rightFTC_original : rightFTC = right.path.integralSum_eq_difference)
    (joiningFTC : Equivalence.NamedEquivalent joiningPath.integralSum.name
      (primitiveDifference leftStart rightStart).name)
    (joiningFTC_original : joiningFTC = joiningPath.integralSum_eq_difference) :
    Equivalence.NamedEquivalent (primitiveDifference left.output right.output).name joiningPath.integralSum.name := by
  have leftIntegral : left.path.integralSum = leftOutput :=
    left.path.integralSum_eq_outputSum.trans ((congrArg RefinementProgram.outputSum leftWord_original.symm).trans
      leftOutput_original.symm)
  have rightIntegral : right.path.integralSum = rightOutput :=
    right.path.integralSum_eq_outputSum.trans ((congrArg RefinementProgram.outputSum rightWord_original.symm).trans
      rightOutput_original.symm)
  let increments := leftComparison.symm.trans rightComparison
  exact left.path.finishDifferenceOfComparisons right.path joiningPath leftOutput rightOutput
    leftIntegral.symm rightIntegral.symm increments
    leftFTC leftFTC_original rightFTC rightFTC_original joiningFTC joiningFTC_original

/-- Adopt complete original continuation caches and derive the actual initial joining increment.

Both completed source comparisons retain their genuine original constructor
provenance. The supplied Integral objects retain the original paths, FTCs,
whole outputs and ordered head banks. Equal increments follow from those
comparisons, while the actual initial joining Integral keeps distinct anchor
corrections explicit. No source output, head fold or FTC is executed again.
-/
def differenceOfObservations
    (leftComparison : Equivalence.NamedEquivalent wholeOutput.name leftOutput.name)
    (_leftComparison_original : leftComparison = ofCurve_output_equivalent base baseNonzero curve curve_original
      endpoint initialPoint initialPoint_original leftAnchor leftStart leftStart_original left left_original
      leftWord leftWord_original differential whole wholeAdmitted leftHeads leftHeads_original
      wholeOutput leftOutput wholeOutput_original leftOutput_original wholeGeometric leftGeometric
      wholeGeometric_original leftGeometric_original)
    (rightComparison : Equivalence.NamedEquivalent wholeOutput.name rightOutput.name)
    (_rightComparison_original : rightComparison = ofCurve_output_equivalent base baseNonzero curve curve_original
      endpoint initialPoint initialPoint_original rightAnchor rightStart rightStart_original right right_original
      rightWord rightWord_original differential whole wholeAdmitted rightHeads rightHeads_original
      wholeOutput rightOutput wholeOutput_original rightOutput_original wholeGeometric rightGeometric
      wholeGeometric_original rightGeometric_original)
    (leftIntegral : left.path.Integral) (rightIntegral : right.path.Integral)
    (_leftHeads_original : leftIntegral.heads = List.ofFn leftHeads)
    (_rightHeads_original : rightIntegral.heads = List.ofFn rightHeads)
    (joiningPath : PrimitivePath leftStart rightStart) (joiningIntegral : joiningPath.Integral) :
    Equivalence.NamedEquivalent (primitiveDifference left.output right.output).name joiningIntegral.output.name := by
  have leftOutputOriginal : leftIntegral.output = leftOutput :=
    leftIntegral.output_original.trans (left.path.integralSum_eq_outputSum.trans
      ((congrArg RefinementProgram.outputSum leftWord_original.symm).trans leftOutput_original.symm))
  have rightOutputOriginal : rightIntegral.output = rightOutput :=
    rightIntegral.output_original.trans (right.path.integralSum_eq_outputSum.trans
      ((congrArg RefinementProgram.outputSum rightWord_original.symm).trans rightOutput_original.symm))
  have leftCompared : Equivalence.NamedEquivalent wholeOutput.name leftIntegral.output.name :=
    Eq.ndrec (motive := fun value : CoherentNamed => Equivalence.NamedEquivalent wholeOutput.name value.name)
      leftComparison leftOutputOriginal.symm
  have rightCompared : Equivalence.NamedEquivalent wholeOutput.name rightIntegral.output.name :=
    Eq.ndrec (motive := fun value : CoherentNamed => Equivalence.NamedEquivalent wholeOutput.name value.name)
      rightComparison rightOutputOriginal.symm
  let increments := leftCompared.symm.trans rightCompared
  have rightReading : Equivalence.NamedEquivalent
      (CoherentNamed.add rightStart leftIntegral.output).name right.output.name :=
    (Congruence.coherentAdd_respects rightStart rightStart leftIntegral.output rightIntegral.output
      (Equivalence.NamedEquivalent.refl _) increments).trans rightIntegral.finishComparison
  exact (primitiveDifference_respects left.output (CoherentNamed.add leftStart leftIntegral.output)
    right.output (CoherentNamed.add rightStart leftIntegral.output)
    leftIntegral.finishComparison.symm rightReading.symm).trans
      ((primitiveDifference_translate leftStart rightStart leftIntegral.output).trans joiningIntegral.comparison.symm)

/-- Compute each genuine original source comparison once and derive the parallel terminal branch difference.

Only the missing comparison stages are computed. The original two
continuations, admitted whole program, source heads, output/geometric folds
and joining path are supplied caches; no path or source bank is rebuilt.
The arbitrary signed endpoint includes zero.
-/
def difference :
    (joiningPath : PrimitivePath leftStart rightStart) →
      Equivalence.NamedEquivalent (primitiveDifference left.output right.output).name joiningPath.integralSum.name :=
  fun joiningPath =>
  let leftComparison := ofCurve_output_equivalent base baseNonzero curve curve_original
    endpoint initialPoint initialPoint_original leftAnchor leftStart leftStart_original left left_original
    leftWord leftWord_original differential whole wholeAdmitted leftHeads leftHeads_original
    wholeOutput leftOutput wholeOutput_original leftOutput_original wholeGeometric leftGeometric
    wholeGeometric_original leftGeometric_original
  let rightComparison := ofCurve_output_equivalent base baseNonzero curve curve_original
    endpoint initialPoint initialPoint_original rightAnchor rightStart rightStart_original right right_original
    rightWord rightWord_original differential whole wholeAdmitted rightHeads rightHeads_original
    wholeOutput rightOutput wholeOutput_original rightOutput_original wholeGeometric rightGeometric
    wholeGeometric_original rightGeometric_original
  differenceOfComparisons base baseNonzero curve curve_original endpoint initialPoint initialPoint_original
    leftAnchor rightAnchor leftStart rightStart leftStart_original rightStart_original left left_original
    right right_original leftWord rightWord leftWord_original rightWord_original differential whole wholeAdmitted
    leftHeads rightHeads leftHeads_original rightHeads_original wholeOutput leftOutput rightOutput
    wholeOutput_original leftOutput_original rightOutput_original wholeGeometric leftGeometric rightGeometric
    wholeGeometric_original leftGeometric_original rightGeometric_original leftComparison rfl rightComparison rfl
    joiningPath
    left.path.integralSum_eq_difference rfl right.path.integralSum_eq_difference rfl
    joiningPath.integralSum_eq_difference rfl

end Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Segment.Source

end
