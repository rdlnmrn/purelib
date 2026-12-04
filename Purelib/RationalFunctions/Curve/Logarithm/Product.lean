module

import Purelib.Tactic.QuotientFreeOmega

import Purelib.Geometry.Rational.Plane.Turn.Lifted.Correction
import Purelib.Geometry.Rational.Plane.Turn.Path.Branch

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Product.Output

import Purelib.Tactic.Ring

import Purelib.Algebra.Ring.IntCast

import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence

import Purelib.Approximation.Gaussian.Arithmetic.Mul

import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Period
import Purelib.Approximation.Gaussian.Name.Coherent.Difference

import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation

public import Purelib.RationalFunctions.Curve.Logarithm.Source
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple

public import Purelib.RationalFunctions.Curve.Product
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Transition
public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Gaussian.Admission.Sum
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Riemann.Periods.PeriodMatrix
public import Purelib.Integration.Path.Primitive
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
public import Purelib.Data.Vector.Dependent

/-!
# Physical product sources and original logarithm outputs

Three synchronized source programs keep their actual curve and derivative
owners. Whole-cell admissions and the genuine physical product rule derive
operational addition, first for one unit cell and then for a retained finite
word. Original primitive FTC transports that source comparison to the actual
anchored outputs. These laws construct no period classification or filling.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Product

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Path.Primitive (PrimitivePath)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- Genuine synchronized product coefficient admissions add the actual three original source outputs.

The supplied product derivative is indexed by the actual numerator and
denominator products. Both original domains and point zero exclusions hold
on the complete unit cell; finite polynomial FTC derives output addition.
-/
def program_output {left right : RationalCurve} (leftDifferential : Differential left)
    (rightDifferential : Differential right) (product : Differential (left.mul right))
    (leftProgram rightProgram productProgram : RefinementProgram)
    (leftAdmitted : leftProgram.Admits (fun time => leftDifferential.tangent time / left.point time))
    (rightAdmitted : rightProgram.Admits (fun time => rightDifferential.tangent time / right.point time))
    (productAdmitted : productProgram.Admits (fun time => product.tangent time / (left.mul right).point time))
    (leftDomain : ∀ time, 0 ≤ time → time ≤ 1 → left.denominatorAt time ≠ 0)
    (rightDomain : ∀ time, 0 ≤ time → time ≤ 1 → right.denominatorAt time ≠ 0)
    (leftNonzero : ∀ time, 0 ≤ time → time ≤ 1 → left.point time ≠ 0)
    (rightNonzero : ∀ time, 0 ≤ time → time ≤ 1 → right.point time ≠ 0) :
    Equivalence.NamedEquivalent productProgram.output.name
      (CoherentNamed.add leftProgram.output rightProgram.output).name :=
  productAdmitted.add_output_equivalent leftAdmitted rightAdmitted (fun time lower upper =>
    leftDifferential.logarithmic_mul rightDifferential product time
      (leftDomain time lower upper) (rightDomain time lower upper)
      (leftNonzero time lower upper) (rightNonzero time lower upper))

/-- Actual synchronized physical product words add their retained source increments.

Each occurrence keeps all three original programs and differential caches.
The supplied path-to-word equations preserve the actual finite order and
repeated occurrences. Every local comparison is derived from genuine
whole-cell differential admissions rather than a desired output balance.
-/
def path_integrals {count : Nat} (leftCurves rightCurves : Fin count → RationalCurve)
    (leftDifferentials : DependentVector (fun index => Differential (leftCurves index)))
    (rightDifferentials : DependentVector (fun index => Differential (rightCurves index)))
    (productDifferentials : DependentVector (fun index => Differential ((leftCurves index).mul (rightCurves index))))
    (leftPrograms rightPrograms productPrograms : Fin count → RefinementProgram)
    (leftAdmitted : ∀ index, (leftPrograms index).Admits
      (fun time => (leftDifferentials.get index).tangent time / (leftCurves index).point time))
    (rightAdmitted : ∀ index, (rightPrograms index).Admits
      (fun time => (rightDifferentials.get index).tangent time / (rightCurves index).point time))
    (productAdmitted : ∀ index, (productPrograms index).Admits
      (fun time => (productDifferentials.get index).tangent time /
        ((leftCurves index).mul (rightCurves index)).point time))
    (leftDomain : ∀ index time, 0 ≤ time → time ≤ 1 → (leftCurves index).denominatorAt time ≠ 0)
    (rightDomain : ∀ index time, 0 ≤ time → time ≤ 1 → (rightCurves index).denominatorAt time ≠ 0)
    (leftNonzero : ∀ index time, 0 ≤ time → time ≤ 1 → (leftCurves index).point time ≠ 0)
    (rightNonzero : ∀ index time, 0 ≤ time → time ≤ 1 → (rightCurves index).point time ≠ 0)
    (word : List (Fin count)) {leftStart leftFinish rightStart rightFinish productStart productFinish : CoherentNamed}
    (left : PrimitivePath leftStart leftFinish) (right : PrimitivePath rightStart rightFinish)
    (product : PrimitivePath productStart productFinish)
    (leftWord : left.programs = word.map leftPrograms) (rightWord : right.programs = word.map rightPrograms)
    (productWord : product.programs = word.map productPrograms) :
    Equivalence.NamedEquivalent product.integralSum.name
      (CoherentNamed.add left.integralSum right.integralSum).name := by
  rewrite [product.integralSum_eq_outputSum, left.integralSum_eq_outputSum, right.integralSum_eq_outputSum,
    leftWord, rightWord, productWord]
  exact RefinementProgram.outputSum_add productPrograms leftPrograms rightPrograms word (fun index _ =>
    program_output (leftDifferentials.get index) (rightDifferentials.get index) (productDifferentials.get index)
      (leftPrograms index) (rightPrograms index) (productPrograms index)
      (leftAdmitted index) (rightAdmitted index) (productAdmitted index)
      (leftDomain index) (rightDomain index) (leftNonzero index) (rightNonzero index))

section ObservedProducts

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Riemann.Periods
open Purelib.Data.Gaussian
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Integration.Path

/-- Genuine physical product admissions compare three supplied completed Integral source outputs.

The original synchronized differential and nonzero-domain certificates
derive each product coefficient identity. All three saved head/whole
owners enter through their original Integral geometric comparisons, with
literal constructor provenance. The supplied geometric streams and one
materialized heterogeneous payment derive operational source addition;
no whole fold, head output, source stage or FTC is constructed again.
-/
def path_outputs_ofObservations {count : Nat} (leftCurves rightCurves : Fin count → RationalCurve)
    (leftDifferentials : DependentVector (fun index => Differential (leftCurves index)))
    (rightDifferentials : DependentVector (fun index => Differential (rightCurves index)))
    (productDifferentials : DependentVector (fun index => Differential ((leftCurves index).mul (rightCurves index))))
    (leftPrograms rightPrograms productPrograms : Fin count → RefinementProgram)
    (leftAdmitted : ∀ index, (leftPrograms index).Admits
      (fun time => (leftDifferentials.get index).tangent time / (leftCurves index).point time))
    (rightAdmitted : ∀ index, (rightPrograms index).Admits
      (fun time => (rightDifferentials.get index).tangent time / (rightCurves index).point time))
    (productAdmitted : ∀ index, (productPrograms index).Admits
      (fun time => (productDifferentials.get index).tangent time /
        ((leftCurves index).mul (rightCurves index)).point time))
    (leftDomain : ∀ index time, 0 ≤ time → time ≤ 1 → (leftCurves index).denominatorAt time ≠ 0)
    (rightDomain : ∀ index time, 0 ≤ time → time ≤ 1 → (rightCurves index).denominatorAt time ≠ 0)
    (leftNonzero : ∀ index time, 0 ≤ time → time ≤ 1 → (leftCurves index).point time ≠ 0)
    (rightNonzero : ∀ index time, 0 ≤ time → time ≤ 1 → (rightCurves index).point time ≠ 0)
    (word : List (Fin count)) {leftStart leftFinish rightStart rightFinish productStart productFinish : CoherentNamed}
    (left : PrimitivePath leftStart leftFinish) (right : PrimitivePath rightStart rightFinish)
    (product : PrimitivePath productStart productFinish)
    (leftWord : left.programs = word.map leftPrograms) (rightWord : right.programs = word.map rightPrograms)
    (productWord : product.programs = word.map productPrograms)
    (leftIntegral : left.Integral) (rightIntegral : right.Integral) (productIntegral : product.Integral)
    (leftGeometric rightGeometric productGeometric : GeometricApproximation)
    (leftGeometricOriginal : leftGeometric = RefinementProgram.geometricSum left.programs)
    (rightGeometricOriginal : rightGeometric = RefinementProgram.geometricSum right.programs)
    (productGeometricOriginal : productGeometric = RefinementProgram.geometricSum product.programs)
    (leftComparison : Equivalence.NamedEquivalent leftIntegral.output.name
      (PeriodMatrix.geometricNamed leftGeometric).name)
    (rightComparison : Equivalence.NamedEquivalent rightIntegral.output.name
      (PeriodMatrix.geometricNamed rightGeometric).name)
    (productComparison : Equivalence.NamedEquivalent productIntegral.output.name
      (PeriodMatrix.geometricNamed productGeometric).name)
    (leftComparisonOriginal : leftComparison = leftIntegral.geometricComparison leftGeometric leftGeometricOriginal)
    (rightComparisonOriginal : rightComparison =
      rightIntegral.geometricComparison rightGeometric rightGeometricOriginal)
    (productComparisonOriginal : productComparison =
      productIntegral.geometricComparison productGeometric productGeometricOriginal)
    (payment : Rational)
    (paymentOriginal : payment =
      RefinementProgram.Admits.additionScale word productPrograms leftPrograms rightPrograms) :
    Equivalence.NamedEquivalent productIntegral.output.name
      (CoherentNamed.add leftIntegral.output rightIntegral.output).name := by
  let actualSource := productIntegral.output
  let actualLeft := leftIntegral.output
  let actualRight := rightIntegral.output
  let retainedLeft := Eq.ndrec (motive := fun _ => Equivalence.NamedEquivalent actualLeft.name
    (PeriodMatrix.geometricNamed leftGeometric).name) leftComparison leftComparisonOriginal
  let retainedRight := Eq.ndrec (motive := fun _ => Equivalence.NamedEquivalent actualRight.name
    (PeriodMatrix.geometricNamed rightGeometric).name) rightComparison rightComparisonOriginal
  let retainedProduct := Eq.ndrec (motive := fun _ => Equivalence.NamedEquivalent actualSource.name
    (PeriodMatrix.geometricNamed productGeometric).name) productComparison productComparisonOriginal
  exact RefinementProgram.Admits.outputSum_add_ofObservations word productPrograms leftPrograms rightPrograms
    (fun index time => (productDifferentials.get index).tangent time /
      ((leftCurves index).mul (rightCurves index)).point time)
    (fun index time => (leftDifferentials.get index).tangent time / (leftCurves index).point time)
    (fun index time => (rightDifferentials.get index).tangent time / (rightCurves index).point time)
    (fun index _ => productAdmitted index) (fun index _ => leftAdmitted index) (fun index _ => rightAdmitted index)
    (fun index _ time lower upper => (leftDifferentials.get index).logarithmic_mul
      (rightDifferentials.get index) (productDifferentials.get index) time
      (leftDomain index time lower upper) (rightDomain index time lower upper)
      (leftNonzero index time lower upper) (rightNonzero index time lower upper))
    productGeometric leftGeometric rightGeometric
    (productGeometricOriginal.trans (congrArg RefinementProgram.geometricSum productWord))
    (leftGeometricOriginal.trans (congrArg RefinementProgram.geometricSum leftWord))
    (rightGeometricOriginal.trans (congrArg RefinementProgram.geometricSum rightWord))
    actualSource actualLeft actualRight retainedProduct retainedLeft retainedRight payment paymentOriginal

/-- Sharing the admitted three-output branch retains the complete previous all-input factory value. -/
theorem path_outputs_ofObservations_original {count : Nat} (leftCurves rightCurves : Fin count → RationalCurve)
    (leftDifferentials : DependentVector (fun index => Differential (leftCurves index)))
    (rightDifferentials : DependentVector (fun index => Differential (rightCurves index)))
    (productDifferentials : DependentVector (fun index => Differential ((leftCurves index).mul (rightCurves index))))
    (leftPrograms rightPrograms productPrograms : Fin count → RefinementProgram)
    (leftAdmitted : ∀ index, (leftPrograms index).Admits
      (fun time => (leftDifferentials.get index).tangent time / (leftCurves index).point time))
    (rightAdmitted : ∀ index, (rightPrograms index).Admits
      (fun time => (rightDifferentials.get index).tangent time / (rightCurves index).point time))
    (productAdmitted : ∀ index, (productPrograms index).Admits
      (fun time => (productDifferentials.get index).tangent time /
        ((leftCurves index).mul (rightCurves index)).point time))
    (leftDomain : ∀ index time, 0 ≤ time → time ≤ 1 → (leftCurves index).denominatorAt time ≠ 0)
    (rightDomain : ∀ index time, 0 ≤ time → time ≤ 1 → (rightCurves index).denominatorAt time ≠ 0)
    (leftNonzero : ∀ index time, 0 ≤ time → time ≤ 1 → (leftCurves index).point time ≠ 0)
    (rightNonzero : ∀ index time, 0 ≤ time → time ≤ 1 → (rightCurves index).point time ≠ 0)
    (word : List (Fin count)) {leftStart leftFinish rightStart rightFinish productStart productFinish : CoherentNamed}
    (left : PrimitivePath leftStart leftFinish) (right : PrimitivePath rightStart rightFinish)
    (product : PrimitivePath productStart productFinish)
    (leftWord : left.programs = word.map leftPrograms) (rightWord : right.programs = word.map rightPrograms)
    (productWord : product.programs = word.map productPrograms)
    (leftIntegral : left.Integral) (rightIntegral : right.Integral) (productIntegral : product.Integral)
    (leftGeometric rightGeometric productGeometric : GeometricApproximation)
    (leftGeometricOriginal : leftGeometric = RefinementProgram.geometricSum left.programs)
    (rightGeometricOriginal : rightGeometric = RefinementProgram.geometricSum right.programs)
    (productGeometricOriginal : productGeometric = RefinementProgram.geometricSum product.programs)
    (leftComparison : Equivalence.NamedEquivalent leftIntegral.output.name
      (PeriodMatrix.geometricNamed leftGeometric).name)
    (rightComparison : Equivalence.NamedEquivalent rightIntegral.output.name
      (PeriodMatrix.geometricNamed rightGeometric).name)
    (productComparison : Equivalence.NamedEquivalent productIntegral.output.name
      (PeriodMatrix.geometricNamed productGeometric).name)
    (leftComparisonOriginal : leftComparison = leftIntegral.geometricComparison leftGeometric leftGeometricOriginal)
    (rightComparisonOriginal : rightComparison =
      rightIntegral.geometricComparison rightGeometric rightGeometricOriginal)
    (productComparisonOriginal : productComparison =
      productIntegral.geometricComparison productGeometric productGeometricOriginal)
    (payment : Rational)
    (paymentOriginal : payment =
      RefinementProgram.Admits.additionScale word productPrograms leftPrograms rightPrograms) :
    path_outputs_ofObservations leftCurves rightCurves leftDifferentials rightDifferentials productDifferentials
      leftPrograms rightPrograms productPrograms leftAdmitted rightAdmitted productAdmitted
      leftDomain rightDomain leftNonzero rightNonzero word left right product leftWord rightWord productWord
      leftIntegral rightIntegral productIntegral leftGeometric rightGeometric productGeometric
      leftGeometricOriginal rightGeometricOriginal productGeometricOriginal
      leftComparison rightComparison productComparison leftComparisonOriginal rightComparisonOriginal
      productComparisonOriginal payment paymentOriginal = (by
  let actualSource := productIntegral.output
  let actualLeft := leftIntegral.output
  let actualRight := rightIntegral.output
  let retainedLeft := Eq.ndrec (motive := fun _ => Equivalence.NamedEquivalent actualLeft.name
    (PeriodMatrix.geometricNamed leftGeometric).name) leftComparison leftComparisonOriginal
  let retainedRight := Eq.ndrec (motive := fun _ => Equivalence.NamedEquivalent actualRight.name
    (PeriodMatrix.geometricNamed rightGeometric).name) rightComparison rightComparisonOriginal
  let retainedProduct := Eq.ndrec (motive := fun _ => Equivalence.NamedEquivalent actualSource.name
    (PeriodMatrix.geometricNamed productGeometric).name) productComparison productComparisonOriginal
  have paid (stage : Nat) : Norm.Basic.normSq (productGeometric.sample stage -
      (leftGeometric.sample stage + rightGeometric.sample stage)) ≤ quarterRadius payment stage := by
    rewrite [paymentOriginal]
    exact RefinementProgram.Admits.geometric_add_sample_le word productPrograms leftPrograms rightPrograms
      (fun index time => (productDifferentials.get index).tangent time /
        ((leftCurves index).mul (rightCurves index)).point time)
      (fun index time => (leftDifferentials.get index).tangent time / (leftCurves index).point time)
      (fun index time => (rightDifferentials.get index).tangent time / (rightCurves index).point time)
      (fun index _ => productAdmitted index) (fun index _ => leftAdmitted index) (fun index _ => rightAdmitted index)
      (fun index _ time lower upper => (leftDifferentials.get index).logarithmic_mul
        (rightDifferentials.get index) (productDifferentials.get index) time
        (leftDomain index time lower upper) (rightDomain index time lower upper)
        (leftNonzero index time lower upper) (rightNonzero index time lower upper))
      productGeometric leftGeometric rightGeometric
      (productGeometricOriginal.trans (congrArg RefinementProgram.geometricSum productWord))
      (leftGeometricOriginal.trans (congrArg RefinementProgram.geometricSum leftWord))
      (rightGeometricOriginal.trans (congrArg RefinementProgram.geometricSum rightWord)) stage
  have nonnegative : 0 ≤ payment := by
    rewrite [paymentOriginal]
    exact RefinementProgram.Admits.additionScale_nonnegative word productPrograms leftPrograms rightPrograms
  let combined := leftGeometric.add rightGeometric
  let geometric := Purelib.Integration.Program.Comparison.geometricNamed_equivalent_of_samples_close
    productGeometric combined payment nonnegative paid
  let addition := Geometric.Coherent.Comparison.coherentAdd_equivalent_geometricAdd
    actualLeft actualRight leftGeometric rightGeometric retainedLeft retainedRight
  exact (Equivalence.NamedEquivalent.refl actualSource.name).trans
    (retainedProduct.trans (geometric.trans addition.symm))
) := by
  exact RefinementProgram.Admits.outputSum_add_ofObservations_original word
    productPrograms leftPrograms rightPrograms
    (fun index time => (productDifferentials.get index).tangent time /
      ((leftCurves index).mul (rightCurves index)).point time)
    (fun index time => (leftDifferentials.get index).tangent time / (leftCurves index).point time)
    (fun index time => (rightDifferentials.get index).tangent time / (rightCurves index).point time)
    (fun index _ => productAdmitted index) (fun index _ => leftAdmitted index) (fun index _ => rightAdmitted index)
    (fun index _ time lower upper => (leftDifferentials.get index).logarithmic_mul
      (rightDifferentials.get index) (productDifferentials.get index) time
      (leftDomain index time lower upper) (rightDomain index time lower upper)
      (leftNonzero index time lower upper) (rightNonzero index time lower upper))
    productGeometric leftGeometric rightGeometric
    (productGeometricOriginal.trans (congrArg RefinementProgram.geometricSum productWord))
    (leftGeometricOriginal.trans (congrArg RefinementProgram.geometricSum leftWord))
    (rightGeometricOriginal.trans (congrArg RefinementProgram.geometricSum rightWord))
    productIntegral.output leftIntegral.output rightIntegral.output
    (Eq.ndrec (motive := fun _ => Equivalence.NamedEquivalent productIntegral.output.name
      (PeriodMatrix.geometricNamed productGeometric).name) productComparison productComparisonOriginal)
    (Eq.ndrec (motive := fun _ => Equivalence.NamedEquivalent leftIntegral.output.name
      (PeriodMatrix.geometricNamed leftGeometric).name) leftComparison leftComparisonOriginal)
    (Eq.ndrec (motive := fun _ => Equivalence.NamedEquivalent rightIntegral.output.name
      (PeriodMatrix.geometricNamed rightGeometric).name) rightComparison rightComparisonOriginal)
    payment paymentOriginal

/-- Genuine saved product sources retain the actual initial discrepancy in the four-branch logarithm law.

The same original differential admissions derive the completed three-source
increment. Its exact factory equation adopts that retained controller,
while the three supplied Integral FTCs preserve their actual initial
product-minus-input-sum discrepancy. The selected target adds only the
original product-source transition. No initial zero, period integer,
finishing source balance or exponential-kernel claim is supplied.
-/
def path_discrepancy_ofObservations {count : Nat} (leftCurves rightCurves : Fin count → RationalCurve)
    (leftDifferentials : DependentVector (fun index => Differential (leftCurves index)))
    (rightDifferentials : DependentVector (fun index => Differential (rightCurves index)))
    (productDifferentials : DependentVector (fun index => Differential ((leftCurves index).mul (rightCurves index))))
    (leftPrograms rightPrograms productPrograms : Fin count → RefinementProgram)
    (leftAdmitted : ∀ index, (leftPrograms index).Admits
      (fun time => (leftDifferentials.get index).tangent time / (leftCurves index).point time))
    (rightAdmitted : ∀ index, (rightPrograms index).Admits
      (fun time => (rightDifferentials.get index).tangent time / (rightCurves index).point time))
    (productAdmitted : ∀ index, (productPrograms index).Admits
      (fun time => (productDifferentials.get index).tangent time /
        ((leftCurves index).mul (rightCurves index)).point time))
    (leftDomain : ∀ index time, 0 ≤ time → time ≤ 1 → (leftCurves index).denominatorAt time ≠ 0)
    (rightDomain : ∀ index time, 0 ≤ time → time ≤ 1 → (rightCurves index).denominatorAt time ≠ 0)
    (leftNonzero : ∀ index time, 0 ≤ time → time ≤ 1 → (leftCurves index).point time ≠ 0)
    (rightNonzero : ∀ index time, 0 ≤ time → time ≤ 1 → (rightCurves index).point time ≠ 0)
    (word : List (Fin count)) {leftStart leftFinish rightStart rightFinish productStart productFinish : CoherentNamed}
    (left : PrimitivePath leftStart leftFinish) (right : PrimitivePath rightStart rightFinish)
    (product : PrimitivePath productStart productFinish)
    (leftWord : left.programs = word.map leftPrograms) (rightWord : right.programs = word.map rightPrograms)
    (productWord : product.programs = word.map productPrograms)
    (leftIntegral : left.Integral) (rightIntegral : right.Integral) (productIntegral : product.Integral)
    (leftGeometric rightGeometric productGeometric : GeometricApproximation)
    (leftGeometricOriginal : leftGeometric = RefinementProgram.geometricSum left.programs)
    (rightGeometricOriginal : rightGeometric = RefinementProgram.geometricSum right.programs)
    (productGeometricOriginal : productGeometric = RefinementProgram.geometricSum product.programs)
    (leftComparison : Equivalence.NamedEquivalent leftIntegral.output.name
      (PeriodMatrix.geometricNamed leftGeometric).name)
    (rightComparison : Equivalence.NamedEquivalent rightIntegral.output.name
      (PeriodMatrix.geometricNamed rightGeometric).name)
    (productComparison : Equivalence.NamedEquivalent productIntegral.output.name
      (PeriodMatrix.geometricNamed productGeometric).name)
    (leftComparisonOriginal : leftComparison = leftIntegral.geometricComparison leftGeometric leftGeometricOriginal)
    (rightComparisonOriginal : rightComparison =
      rightIntegral.geometricComparison rightGeometric rightGeometricOriginal)
    (productComparisonOriginal : productComparison =
      productIntegral.geometricComparison productGeometric productGeometricOriginal)
    (payment : Rational)
    (paymentOriginal : payment =
      RefinementProgram.Admits.additionScale word productPrograms leftPrograms rightPrograms)
    {leftInput rightInput productInput : CoherentNamed}
    (leftBranch : Chart.Anchored.AnchoredChart leftInput)
    (rightBranch : Chart.Anchored.AnchoredChart rightInput)
    (sourceBranch targetBranch : Chart.Anchored.AnchoredChart productInput)
    (_productInputOriginal : Equivalence.NamedEquivalent productInput.name
      (Named.mul leftInput.name rightInput.name))
    (leftFinishOriginal : leftFinish = leftBranch.output)
    (rightFinishOriginal : rightFinish = rightBranch.output)
    (sourceFinishOriginal : productFinish = sourceBranch.output)
    (targetOutput : CoherentNamed) (targetOriginal : targetOutput = targetBranch.output)
    (increment : Equivalence.NamedEquivalent productIntegral.output.name
      (CoherentNamed.add leftIntegral.output rightIntegral.output).name)
    (incrementOriginal : increment = path_outputs_ofObservations
      leftCurves rightCurves leftDifferentials rightDifferentials productDifferentials
      leftPrograms rightPrograms productPrograms leftAdmitted rightAdmitted productAdmitted
      leftDomain rightDomain leftNonzero rightNonzero word left right product leftWord rightWord productWord
      leftIntegral rightIntegral productIntegral leftGeometric rightGeometric productGeometric
      leftGeometricOriginal rightGeometricOriginal productGeometricOriginal
      leftComparison rightComparison productComparison leftComparisonOriginal rightComparisonOriginal
      productComparisonOriginal payment paymentOriginal) :
    Equivalence.NamedEquivalent
      (Chart.Transition.productBranchDiscrepancy leftInput rightInput productInput
        leftBranch rightBranch targetBranch).name
      (CoherentNamed.add
        (Primitive.primitiveDifference (CoherentNamed.add leftStart rightStart) productStart)
        (Chart.Transition.transition sourceBranch targetBranch)).name := by
  let actual := Chart.Transition.productBranchDiscrepancy leftInput rightInput productInput
    leftBranch rightBranch targetBranch
  let retained := Eq.ndrec (motive := fun _ => Equivalence.NamedEquivalent productIntegral.output.name
    (CoherentNamed.add leftIntegral.output rightIntegral.output).name) increment incrementOriginal
  let initial := Primitive.primitiveDifference
    (CoherentNamed.add leftStart rightStart) productStart
  have preserved := productIntegral.addDifferenceComparison leftIntegral rightIntegral retained
  have split := Primitive.primitiveDifference_compose
    (CoherentNamed.add leftFinish rightFinish) productFinish targetOutput
  have source : Equivalence.NamedEquivalent actual.name
      (Primitive.primitiveDifference
        (CoherentNamed.add leftFinish rightFinish) targetOutput).name := by
    rewrite [leftFinishOriginal, rightFinishOriginal, targetOriginal]
    exact Arithmetic.Add.coherentAdd_comm targetBranch.output
      (CoherentNamed.neg (CoherentNamed.add leftBranch.output rightBranch.output))
  have terminal : Equivalence.NamedEquivalent
      (Primitive.primitiveDifference productFinish targetOutput).name
      (Chart.Transition.transition sourceBranch targetBranch).name := by
    rewrite [sourceFinishOriginal, targetOriginal]
    exact Arithmetic.Add.coherentAdd_comm (CoherentNamed.neg sourceBranch.output) targetBranch.output
  have finish := Congruence.coherentAdd_respects _ initial _ _ preserved terminal
  exact (Equivalence.NamedEquivalent.refl actual.name).trans (source.trans (split.symm.trans finish))

end ObservedProducts

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Product

namespace Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Product

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Coherent.Additive (coherentNeg_respects coherentNeg_add subtractName)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence (coherentMul_respects)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source

/-- Subtract the retained left norm name from an actual positive product comparison.

The original three norm observations remain the operands. Only the finite
additive cancellation controller is constructed; no source programme,
positive-log observation or normalization count is replaced.
-/
private def normProductDifference (left right product : CoherentNamed)
    (compared : NamedEquivalent product.name (CoherentNamed.add left right).name) :
    NamedEquivalent (CoherentNamed.add product (CoherentNamed.neg left)).name right.name := by
  let zero := CoherentNamed.Coherence.exact 0
  let negative := CoherentNamed.neg left
  have substitute := coherentAdd_respects product (CoherentNamed.add left right) negative negative
    compared (NamedEquivalent.refl negative.name)
  have commute := coherentAdd_respects (CoherentNamed.add left right) (CoherentNamed.add right left)
    negative negative (Add.coherentAdd_comm left right) (NamedEquivalent.refl negative.name)
  have cancel := coherentAdd_respects right right (CoherentNamed.add left negative) zero
    (NamedEquivalent.refl right.name) (Neg.coherentAdd_neg_right left)
  exact substitute.trans (commute.trans ((Add.coherentAdd_assoc right left negative).trans
    (cancel.trans (Add.coherentAdd_zero_right right))))

/-- Combine the actual norm product and angular prefix comparisons in the same retained complex potentials.

This private algebra branch is supplied only by the original source and
product-image constructors. It retains their completed controllers and
uses the existing half-radius grouping. The angular coefficient keeps
its original sign and complete period; no initial branch is classified.
-/
private def potentialProductReading
    (leftLog rightLog productLog leftPrefix rightPrefix productPrefix angularPeriod complexPeriod
      leftPotential rightPotential productPotential : CoherentNamed) (count : Int)
    (normCompared : NamedEquivalent productLog.name (CoherentNamed.add leftLog rightLog).name)
    (angularCompared : Endpoint.Reading rightPrefix leftPrefix productPrefix angularPeriod count)
    (periodOriginal : complexPeriod = CoherentNamed.mul
      (CoherentNamed.Coherence.exact Data.Gaussian.Constants.imaginaryUnit) angularPeriod)
    (leftOriginal : leftPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Data.Gaussian.Constants.half) leftLog)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Data.Gaussian.Constants.imaginaryUnit) leftPrefix))
    (rightOriginal : rightPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Data.Gaussian.Constants.half) rightLog)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Data.Gaussian.Constants.imaginaryUnit) rightPrefix))
    (productOriginal : productPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Data.Gaussian.Constants.half) productLog)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Data.Gaussian.Constants.imaginaryUnit) productPrefix)) :
    Endpoint.Reading rightPotential leftPotential productPotential complexPeriod count := by
  let half := CoherentNamed.Coherence.exact Data.Gaussian.Constants.half
  let imaginary := CoherentNamed.Coherence.exact Data.Gaussian.Constants.imaginaryUnit
  let difference := CoherentNamed.add productLog (CoherentNamed.neg leftLog)
  let angularReading := CoherentNamed.add (subtractName productPrefix leftPrefix)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) angularPeriod)
  let reading := CoherentNamed.add (CoherentNamed.mul half difference) (CoherentNamed.mul imaginary angularReading)
  have radius := normProductDifference leftLog rightLog productLog normCompared
  have parts := coherentAdd_respects (CoherentNamed.mul half rightLog) (CoherentNamed.mul half difference)
    (CoherentNamed.mul imaginary rightPrefix) (CoherentNamed.mul imaginary angularReading)
    (coherentMul_respects half half rightLog difference (NamedEquivalent.refl half.name) radius.symm)
    (coherentMul_respects imaginary imaginary rightPrefix angularReading
      (NamedEquivalent.refl imaginary.name) angularCompared)
  have retained : NamedEquivalent rightPotential.name reading.name :=
    Eq.ndrec (motive := fun value : CoherentNamed => NamedEquivalent value.name reading.name) parts rightOriginal.symm
  exact retained.trans (Word.Oriented.canonicalGrouping leftLog productLog difference leftPrefix productPrefix
    angularReading angularPeriod complexPeriod leftPotential productPotential reading count rfl rfl periodOriginal
    leftOriginal productOriginal rfl)

/-- The product-minus-sum discrepancy is the negative retained angular product carry.

The supplied right reading retains the actual three complex potential
names. Original finite negation and endpoint-period cancellation derive
the target-minus-product sign. The integer remains arbitrary in this
private scalar branch; genuine image geometry supplies it to the public
constructor.
-/
private def potentialProductResidual (left right product period : CoherentNamed) (count : Int)
    (rightReading : Endpoint.Reading right left product period count) :
    NamedEquivalent (subtractName product (CoherentNamed.add left right)).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((-count : Int) : Canonical)) period).name := by
  let difference := subtractName product left
  let increment := CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) period
  let reading := CoherentNamed.add difference increment
  let zero := CoherentNamed.Coherence.exact 0
  let zeroPeriod := CoherentNamed.mul (CoherentNamed.Coherence.exact (0 : Canonical)) period
  have expand := coherentAdd_respects product product (CoherentNamed.neg (CoherentNamed.add left right))
    (CoherentNamed.add (CoherentNamed.neg left) (CoherentNamed.neg right))
    (NamedEquivalent.refl product.name) (coherentNeg_add left right).symm
  have regroup := (Add.coherentAdd_assoc product (CoherentNamed.neg left) (CoherentNamed.neg right)).symm
  have leftZero : NamedEquivalent difference.name (CoherentNamed.add difference zeroPeriod).name :=
    ((coherentAdd_respects difference difference zeroPeriod zero (NamedEquivalent.refl difference.name)
      (Mul.coherentMul_zero_left period)).trans (Add.coherentAdd_zero_right difference)).symm
  have replace := coherentAdd_respects difference (CoherentNamed.add difference zeroPeriod)
    (CoherentNamed.neg right) (CoherentNamed.neg reading) leftZero
    (coherentNeg_respects right reading rightReading)
  have cancel := Endpoint.differenceAnchored left product period (0 : Canonical) (count : Canonical)
  have coefficient : (0 : Canonical) + -(count : Canonical) = ((-count : Int) : Canonical) :=
    (by ring1 : (0 : Canonical) + -(count : Canonical) = -(count : Canonical)).trans
      (Algebra.Ring.IntCast.neg count).symm
  exact Eq.ndrec (motive := fun value : Canonical =>
    NamedEquivalent (subtractName product (CoherentNamed.add left right)).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact value) period).name)
    (expand.trans (regroup.trans (replace.trans cancel))) coefficient

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Product

namespace Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Product

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence (coherentMul_respects)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source

/-- Add exact signed multiples of the same retained period by finite distributivity and the owned cast law. -/
private def periodAdd (period : CoherentNamed) (first second : Int) :
    NamedEquivalent
      (CoherentNamed.add (CoherentNamed.mul (CoherentNamed.Coherence.exact (first : Canonical)) period)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (second : Canonical)) period)).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((first + second : Int) : Canonical)) period).name := by
  have firstOriginal := Multiple.intMultiple_mul period first
  have secondOriginal := Multiple.intMultiple_mul period second
  have sum := coherentAdd_respects _ _ _ _ firstOriginal.symm secondOriginal.symm
  exact sum.trans ((Multiple.intMultiple_add period first second).symm.trans
    (Multiple.intMultiple_mul period (first + second)))

/-- Negate an exact signed multiple while retaining the original period process. -/
private def periodNeg (period : CoherentNamed) (count : Int) :
    NamedEquivalent
      (CoherentNamed.neg (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) period)).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((-count : Int) : Canonical)) period).name := by
  have scalar := Eq.ndrec (motive := fun value : Canonical => NamedEquivalent
    (CoherentNamed.neg (CoherentNamed.Coherence.exact (count : Canonical))).name
    (CoherentNamed.Coherence.exact value).name) (Neg.exactNeg (count : Canonical))
      (Algebra.Ring.IntCast.neg (R := Canonical) count).symm
  exact (Mul.coherentNeg_mul (CoherentNamed.Coherence.exact (count : Canonical)) period).symm.trans
    (coherentMul_respects _ _ period period scalar (NamedEquivalent.refl period.name))

/-- Remove only the same exact-zero initial potential from a retained anchored reading. -/
private def zeroPotentialReading (output potential period : CoherentNamed) (count : Int)
    (reading : Endpoint.Reading output (CoherentNamed.Coherence.exact 0) potential period count) :
    NamedEquivalent output.name
      (CoherentNamed.add potential
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) period)).name := by
  have initial := (coherentAdd_respects potential potential
    (CoherentNamed.neg (CoherentNamed.Coherence.exact 0)) (CoherentNamed.Coherence.exact 0)
      (NamedEquivalent.refl potential.name) zero_equivalent_neg_zero.symm).trans
        (Add.coherentAdd_zero_right potential)
  exact reading.trans (coherentAdd_respects _ _ _ _ initial (NamedEquivalent.refl _))

/-- Three genuine finished readings retain the principal product discrepancy and all signed branch counts.

This finite arithmetic branch consumes the three completed source/FTC
controllers and the original norm/Prefix product comparison. Its public
caller must derive those values from the original factories; it creates
no programmes, observations, initial calibration or proposed integer.
-/
private def finishedProductReading
    (left right target leftPotential rightPotential targetPotential period : CoherentNamed)
    (baseCount leftCount rightCount targetCount : Int)
    (base : NamedEquivalent (subtractName targetPotential (CoherentNamed.add leftPotential rightPotential)).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (baseCount : Canonical)) period).name)
    (leftReading : Endpoint.Reading left (CoherentNamed.Coherence.exact 0) leftPotential period leftCount)
    (rightReading : Endpoint.Reading right (CoherentNamed.Coherence.exact 0) rightPotential period rightCount)
    (targetReading : Endpoint.Reading target (CoherentNamed.Coherence.exact 0) targetPotential period targetCount) :
    NamedEquivalent (subtractName target (CoherentNamed.add left right)).name
      (CoherentNamed.mul
        (CoherentNamed.Coherence.exact ((baseCount + targetCount - leftCount - rightCount : Int) : Canonical))
        period).name := by
  let leftTerm := CoherentNamed.mul (CoherentNamed.Coherence.exact (leftCount : Canonical)) period
  let rightTerm := CoherentNamed.mul (CoherentNamed.Coherence.exact (rightCount : Canonical)) period
  let targetTerm := CoherentNamed.mul (CoherentNamed.Coherence.exact (targetCount : Canonical)) period
  let sumPotential := CoherentNamed.add leftPotential rightPotential
  let sumTerm := CoherentNamed.mul (CoherentNamed.Coherence.exact ((leftCount + rightCount : Int) : Canonical)) period
  let residual := CoherentNamed.mul
    (CoherentNamed.Coherence.exact ((targetCount + -(leftCount + rightCount) : Int) : Canonical)) period
  let baseTerm := CoherentNamed.mul (CoherentNamed.Coherence.exact (baseCount : Canonical)) period
  have factors := coherentAdd_respects left (CoherentNamed.add leftPotential leftTerm)
    right (CoherentNamed.add rightPotential rightTerm)
      (zeroPotentialReading left leftPotential period leftCount leftReading)
      (zeroPotentialReading right rightPotential period rightCount rightReading)
  have sum := factors.trans ((coherentAdd_interchange leftPotential leftTerm rightPotential rightTerm).trans
    (coherentAdd_respects sumPotential sumPotential (CoherentNamed.add leftTerm rightTerm) sumTerm
      (NamedEquivalent.refl sumPotential.name) (periodAdd period leftCount rightCount)))
  have operands := coherentAdd_respects target (CoherentNamed.add targetPotential targetTerm)
    (CoherentNamed.neg (CoherentNamed.add left right)) (CoherentNamed.neg (CoherentNamed.add sumPotential sumTerm))
      (zeroPotentialReading target targetPotential period targetCount targetReading)
      (coherentNeg_respects _ _ sum)
  have distribute := coherentAdd_respects (CoherentNamed.add targetPotential targetTerm)
    (CoherentNamed.add targetPotential targetTerm) (CoherentNamed.neg (CoherentNamed.add sumPotential sumTerm))
    (CoherentNamed.add (CoherentNamed.neg sumPotential) (CoherentNamed.neg sumTerm))
      (NamedEquivalent.refl _) (coherentNeg_add sumPotential sumTerm).symm
  have negative := coherentAdd_respects targetTerm targetTerm (CoherentNamed.neg sumTerm)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact ((-(leftCount + rightCount) : Int) : Canonical)) period)
      (NamedEquivalent.refl targetTerm.name) (periodNeg period (leftCount + rightCount))
  have residualReading :
      NamedEquivalent (CoherentNamed.add targetTerm (CoherentNamed.neg sumTerm)).name residual.name :=
    negative.trans (periodAdd period targetCount (-(leftCount + rightCount)))
  have terms := coherentAdd_respects (subtractName targetPotential sumPotential) baseTerm
    (CoherentNamed.add targetTerm (CoherentNamed.neg sumTerm)) residual base residualReading
  have coefficient : baseCount + (targetCount + -(leftCount + rightCount)) =
      baseCount + targetCount - leftCount - rightCount := by omega0
  have total := (operands.trans (distribute.trans
    ((coherentAdd_interchange targetPotential targetTerm (CoherentNamed.neg sumPotential)
      (CoherentNamed.neg sumTerm)).trans terms))).trans
        (periodAdd period baseCount (targetCount + -(leftCount + rightCount)))
  exact Eq.ndrec (motive := fun count : Int =>
    NamedEquivalent (subtractName target (CoherentNamed.add left right)).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) period).name) total coefficient

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Product

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Product

open Purelib
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order.Arithmetic (mul_pos_direct)
open Purelib.Geometry.Rational.Plane
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive (subtractName)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.Integration.Program.Gaussian.Basic.RefinementProgram.RationalSource (PrimitiveStage)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Logarithm.Real
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.RationalFunctions.Curve.Canonical.Line.Logarithm
open Purelib.RationalFunctions.Curve.Canonical.Line.Logarithm.IntervalSource
open Purelib.RationalFunctions.Curve.Canonical.Line.Logarithm.IntervalSource.Observed
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Gaussian.RationalEmbedding
open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)
open Purelib.Riemann.Periods
open Purelib.Integration.Program
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Data.Vector (DependentVector)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source

section PotentialProducts

variable {unit : DyadicSource 1} {unitHead : CoherentNamed} {unitView : GeometricApproximation}
  {unitOriginal : unitHead = unit.program.output} {unitViewOriginal : unitView = unit.program.geometric}
  {unitCompared : NamedEquivalent unitHead.name unitView.toApproximation.toNamed}
  {unitComparedOriginal : unitCompared = Comparison.output_equivalent_geometric_ofObservations
  unit.program unitHead unitView unitOriginal unitViewOriginal} {count : Nat}

open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive
open Purelib.Approximation.Gaussian.Logarithm.Local
open Purelib.Approximation.Rat.Logarithm
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Data.Gaussian.Norm.Basic (normSq)

variable {reference : RefinementProgram}
  {localProgram : RefinementProgram}
  {first : Rational → Canonical}
  {second : Rational → Canonical}
  {third : Rational → Canonical}
  {referenceAdmitted : reference.Admits first}
  {unitAdmitted : unit.program.Admits second}
  {reduced : Canonical}
  {reducedOriginal : reduced = coordinate (Reduction.reducedArgument 2)}
  {bound : Purelib.Data.Gaussian.Norm.Basic.normSq reduced ≤ 1 / 9}
  {sourceCoordinate : Cell.Spatial.Coordinate 0 reduced}
  {localStages : ∀ depth, Local.Primitive.Stage sourceCoordinate depth}
  {localProgramOriginal : localProgram = Local.Primitive.program localStages (of_decide_eq_true rfl) bound}
  {thirdOriginal : ∀ time, 0 ≤ time → time ≤ 1 →
    (reduced - 0) * (2 / (1 - (Purelib.Geometry.Rational.Affine.line 0 (reduced - 0) time) ^ 2)) =
      third time}
  {referenceStages : ∀ depth, RefinementProgram.PrimitiveStage reference depth}
  {map : Rational → Rational}
  {tangent : Rational → Rational}
  {initial : Rational}
  {terminal : Rational}
  {initial_eq : map 0 = initial}
  {terminal_eq : map 1 = terminal}
  {inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ map time ∧ map time ≤ 1}
  {tangentBound : Rational}
  {displacementBound : Rational}
  {remainderBound : Rational}
  {tangentNonnegative : 0 ≤ tangentBound}
  {remainderNonnegative : 0 ≤ remainderBound}
  {tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound}
  {displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (map x - map y) ^ 2 ≤ displacementBound * (x - y) ^ 2}
  {remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (map x - map y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4}
  {intervalChain : ∀ time, 0 ≤ time → time ≤ 1 →
    second time = first (initial + (terminal - initial) * time) * (⟨terminal - initial, 0⟩ : Canonical)}
  {mappedChain : ∀ time, 0 ≤ time → time ≤ 1 →
    third time = first (map time) * (⟨tangent time, 0⟩ : Canonical)}
  {payment : Rational}
  {paymentOriginal : payment = 8 * ((tangentBound + (terminal - initial) ^ 2) *
    reference.errorScale + unit.program.errorScale + localProgram.errorScale)}
  {localHead : CoherentNamed}
  {localGeometric : GeometricApproximation}
  {localHeadOriginal : localHead = localProgram.output}
  {localGeometricOriginal : localGeometric = localProgram.geometric}
  {localCompared : NamedEquivalent localHead.name localGeometric.toApproximation.toNamed}
  {localComparedOriginal : localCompared = Comparison.output_equivalent_geometric_ofObservations
    localProgram localHead localGeometric localHeadOriginal localGeometricOriginal}
  {localSource : GeometricApproximation}
  {localSourceOriginal : localSource = Local.Primitive.source reduced bound}
  {primitiveMeaning : NamedEquivalent localHead.name (PeriodMatrix.geometricNamed localSource).name}
  {primitiveMeaningOriginal : primitiveMeaning = Local.Primitive.output_equivalent_source_ofObservations
    localStages bound localProgram localProgramOriginal localSource localSourceOriginal localHead localGeometric
    localHeadOriginal localGeometricOriginal localCompared localComparedOriginal}
  {sourceMeaning : NamedEquivalent (PeriodMatrix.geometricNamed localSource).name Dyadic.Name.logTwo}
  {sourceMeaningOriginal : sourceMeaning = Local.Name.source_equivalent_ofExact
    (Named.exact (coordinate 2)) (Local.Domain.Chart.exact 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl)) 2
    (fun _candidate possible => possible) reduced reducedOriginal bound localSource localSourceOriginal}
  {unitMeaning : NamedEquivalent unitHead.name localHead.name}
  {unitMeaningOriginal : Dyadic.Name.Calibration.UnitOriginal
    (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
    (second := second) (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
    (reduced := reduced) (bound := bound) (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
    (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
    (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
    (tangentBound := tangentBound) (displacementBound := displacementBound) (remainderBound := remainderBound)
    (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
    (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
    (intervalChain := intervalChain) (mappedChain := mappedChain) (payment := payment)
    (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
    (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal)
    unitMeaning}
  {localMeaning : NamedEquivalent localHead.name Dyadic.Name.logTwo}
  {localMeaningOriginal : Dyadic.Name.Calibration.LocalOriginal
    (localProgram := localProgram) (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
    (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (localHead := localHead) (localGeometric := localGeometric)
    (localHeadOriginal := localHeadOriginal) (localGeometricOriginal := localGeometricOriginal)
    (localCompared := localCompared) (localComparedOriginal := localComparedOriginal)
    (localSource := localSource) (localSourceOriginal := localSourceOriginal)
    (primitiveMeaning := primitiveMeaning) (primitiveMeaningOriginal := primitiveMeaningOriginal)
    (sourceMeaning := sourceMeaning) (sourceMeaningOriginal := sourceMeaningOriginal)
    localMeaning}

open Purelib.Approximation.Gaussian.Coherent.Additive (equivalent_neg_of_add_zero coherentNeg_respects)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product

variable (calibration : Dyadic.Name.Calibration
    (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
    (second := second) (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
    (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
    (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
    (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
    (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
    (tangentBound := tangentBound) (displacementBound := displacementBound) (remainderBound := remainderBound)
    (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
    (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
    (intervalChain := intervalChain) (mappedChain := mappedChain) (payment := payment)
    (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
    (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal) (localSource := localSource)
    (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
    (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
    (sourceMeaningOriginal := sourceMeaningOriginal)
    unitMeaning unitMeaningOriginal localMeaning localMeaningOriginal)
    (periodName : CoherentNamed) (periodOriginal : periodName.name = Dyadic.Name.logTwo)
    (row : NamedEquivalent unitHead.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((1 : Int) : Canonical)) periodName).name)
    (rowOriginal : row = Dyadic.Name.Calibration.unitReading
      (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
      (second := second) (third := third) (referenceAdmitted := referenceAdmitted)
      (unitAdmitted := unitAdmitted) (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
      (sourceCoordinate := sourceCoordinate) (localStages := localStages)
      (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
      (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
      (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
      (tangentBound := tangentBound) (displacementBound := displacementBound)
      (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
      (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
      (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
      (payment := payment) (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
      (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
      (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
      (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
      (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
      (localComparedOriginal := localComparedOriginal) (localSource := localSource)
      (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
      (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
      (sourceMeaningOriginal := sourceMeaningOriginal)
      (unitMeaning := unitMeaning) (unitOriginal := unitMeaningOriginal)
      (localMeaning := localMeaning) (localOriginal := localMeaningOriginal) calibration periodName periodOriginal)

/-- Retained norm and Prefix comparisons preserve their original geometric product correction. -/
private def potentialProductGeometry (canonical : Source 1) (phase factor productPhase : Direction 1)
    (periodFold : CoherentNamed × GeometricApproximation)
    (observed : Endpoint.Observation canonical periodFold phase)
    (firstObservation : Endpoint.Observation canonical periodFold factor)
    (lastObservation : Endpoint.Observation canonical periodFold productPhase)
    (leftName rightName productName : CoherentNamed)
    (normCompared : NamedEquivalent productName.name (CoherentNamed.add leftName rightName).name)
    (angularCompared : Endpoint.Reading observed.fold.1 firstObservation.fold.1 lastObservation.fold.1
      periodFold.1 (Direction.branchCarry factor productPhase))
    (productPhaseOriginal : productPhase = Direction.multiply canonical.positive factor phase)
    (complexPeriod leftPotential rightPotential productPotential : CoherentNamed)
    (complexPeriodOriginal : complexPeriod = CoherentNamed.mul
      (CoherentNamed.Coherence.exact Constants.imaginaryUnit) periodFold.1)
    (leftPotentialOriginal : leftPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) leftName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit) firstObservation.fold.1))
    (rightPotentialOriginal : rightPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) rightName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit) observed.fold.1))
    (productPotentialOriginal : productPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) productName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit) lastObservation.fold.1))
    (productTurn : Lifted 1)
    (base : Lifted.ProductCorrection (Lifted.positiveTurn canonical.positive factor)
      (Lifted.positiveTurn canonical.positive phase) productTurn
      (Lifted.positiveTurn canonical.positive productPhase)) :
    NamedEquivalent (subtractName productPotential (CoherentNamed.add leftPotential rightPotential)).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (base.value : Canonical)) complexPeriod).name := by
  have geometric : base.value = -Direction.branchCarry factor productPhase := by
    have value := base.correction.value_eq
    have winding := congrArg Lifted.winding base.product_eq
    rewrite [Lifted.compose_winding] at winding
    change base.value = 0 - productTurn.winding at value
    change productTurn.winding = 0 + 0 + Direction.carry canonical.positive factor phase at winding
    have carry := Direction.carry_of_product canonical.positive factor phase productPhase productPhaseOriginal
    omega0
  have countOriginal : Direction.branchCarry factor productPhase = -base.value := by omega0
  let geometricAngle := Eq.ndrec (motive := fun count : Int =>
    Endpoint.Reading observed.fold.1 firstObservation.fold.1 lastObservation.fold.1 periodFold.1 count)
    angularCompared countOriginal
  let reading := potentialProductReading leftName rightName productName firstObservation.fold.1 observed.fold.1
    lastObservation.fold.1 periodFold.1 complexPeriod leftPotential rightPotential productPotential
    (-base.value) normCompared geometricAngle complexPeriodOriginal
    leftPotentialOriginal rightPotentialOriginal productPotentialOriginal
  have residual := potentialProductResidual leftPotential rightPotential productPotential complexPeriod
    (-base.value) reading
  have coefficientOriginal : -(-base.value) = base.value := by omega0
  exact Eq.ndrec (motive := fun coefficient : Int =>
    NamedEquivalent (subtractName productPotential (CoherentNamed.add leftPotential rightPotential)).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (coefficient : Canonical)) complexPeriod).name)
    residual coefficientOriginal

/-- Genuine norm-source and product-prefix geometry identify the same canonical complex product correction.

All positive sources, their shared calibration and completed naming
controllers stay retained. The three complete endpoint observations use
one canonical source, period and saved quarter scans. Exact original
factory equations retain both completed geometric controllers. The
original lifted product supplies its computed target-minus-product
integer, including the actual branch carry; no discrepancy, proposed
integer or exponential-kernel relation is a premise.
-/
def potential_product_ofObservations (leftValue rightValue : Rational)
    (leftPositive : 0 < leftValue) (rightPositive : 0 < rightValue)
    (left : Observed 1 leftValue (of_decide_eq_true rfl) leftPositive)
    (right : Observed 1 rightValue (of_decide_eq_true rfl) rightPositive)
    (whole : Observed 1 (leftValue * rightValue) (of_decide_eq_true rfl)
      (mul_pos_direct leftPositive rightPositive))
    (scaled : Observed leftValue (leftValue * rightValue) leftPositive
      (mul_pos_direct leftPositive rightPositive))
    (outerFirst outerLast : Rational) (outerPositive : 0 < outerFirst) (outerOrdered : outerFirst < outerLast)
    (outer : IntervalSource outerFirst outerLast outerPositive (outerPositive.trans outerOrdered))
    (oneInside : outerFirst ≤ 1 ∧ 1 ≤ outerLast)
    (leftInside : outerFirst ≤ leftValue ∧ leftValue ≤ outerLast)
    (productInside : outerFirst ≤ leftValue * rightValue ∧ leftValue * rightValue ≤ outerLast)
    (stages : ∀ depth, PrimitiveStage outer depth)
    (sourceCompared : NamedEquivalent (output whole).name (CoherentNamed.add (output left) (output right)).name)
    (sourceComparedOriginal : sourceCompared = mul_output_equivalent_ofObservations
      leftValue rightValue leftPositive rightPositive left right whole scaled
      outerFirst outerLast outerPositive outerOrdered outer oneInside leftInside productInside stages)
    (leftName rightName productName : CoherentNamed)
    (leftNameOriginal : leftName = Positive.Coherent.positiveLog (Named.exact (coordinate leftValue))
      (PositiveReal.exact leftValue leftPositive))
    (rightNameOriginal : rightName = Positive.Coherent.positiveLog (Named.exact (coordinate rightValue))
      (PositiveReal.exact rightValue rightPositive))
    (productNameOriginal : productName = Positive.Coherent.positiveLog
      (Named.exact (coordinate (leftValue * rightValue)))
      (PositiveReal.exact (leftValue * rightValue)
        (mul_pos_direct leftPositive rightPositive)))
    (leftNamed : NamedEquivalent (output left).name leftName.name)
    (rightNamed : NamedEquivalent (output right).name rightName.name)
    (productNamed : NamedEquivalent (output whole).name productName.name)
    (_leftNamedOriginal : leftNamed = Eq.ndrec
      (motive := fun name => NamedEquivalent (output left).name name)
      (positive_output_equivalent calibration periodName periodOriginal row rowOriginal leftValue leftPositive left)
      (congrArg CoherentNamed.name leftNameOriginal.symm))
    (_rightNamedOriginal : rightNamed = Eq.ndrec
      (motive := fun name => NamedEquivalent (output right).name name)
      (positive_output_equivalent calibration periodName periodOriginal row rowOriginal rightValue rightPositive right)
      (congrArg CoherentNamed.name rightNameOriginal.symm))
    (_productNamedOriginal : productNamed = Eq.ndrec
      (motive := fun name => NamedEquivalent (output whole).name name)
      (positive_output_equivalent calibration periodName periodOriginal row rowOriginal
        (leftValue * rightValue) (mul_pos_direct leftPositive rightPositive) whole)
      (congrArg CoherentNamed.name productNameOriginal.symm))
    (normCompared : NamedEquivalent productName.name (CoherentNamed.add leftName rightName).name)
    (normComparedOriginal : normCompared = IntervalSource.Observed.positive_mul_output_equivalent_ofObservations
      calibration periodName periodOriginal row rowOriginal leftValue rightValue leftPositive rightPositive
      left right whole scaled outerFirst outerLast outerPositive outerOrdered outer oneInside leftInside
      productInside stages sourceCompared sourceComparedOriginal leftName rightName productName
      leftNameOriginal rightNameOriginal productNameOriginal leftNamed rightNamed productNamed
      _leftNamedOriginal _rightNamedOriginal _productNamedOriginal)
    (canonical : Source 1) (phase factor productPhase : Direction 1)
    (periodFold : CoherentNamed × GeometricApproximation)
    (observed : Endpoint.Observation canonical periodFold phase)
    (firstObservation : Endpoint.Observation canonical periodFold factor)
    (lastObservation : Endpoint.Observation canonical periodFold productPhase)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, (1 : Rational)⟩)
    (productPhaseOriginal : productPhase = Direction.multiply canonical.positive factor phase)
    (quarterComparisons : DependentVector fun entry : Quadrant =>
      Turn.Path.Winding.Comparison
        (canonical.preparations.get entry).edge 1)
    (quarterOutputs : Purelib.Data.Vector CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterOutputs entry = (canonical.programs entry).output)
    (period : Purelib.Integration.CertifiedProgram.Program periodOperations)
    (periodOriginalProgram : period = canonical.periodProgram)
    (periodOutput : periodFold.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (angularCompared : Endpoint.Reading observed.fold.1 firstObservation.fold.1 lastObservation.fold.1
      periodFold.1 (Direction.branchCarry factor productPhase))
    (angularComparedOriginal : angularCompared = Endpoint.Product.prepareCompositionFromQuarters
      canonical phase factor productPhase periodFold observed firstObservation lastObservation form diagonal
      productPhaseOriginal quarterComparisons quarterOutputs quartersOriginal period periodOriginalProgram
      periodOutput periodGeometric)
    (complexPeriod leftPotential rightPotential productPotential : CoherentNamed)
    (complexPeriodOriginal : complexPeriod = CoherentNamed.mul
      (CoherentNamed.Coherence.exact Constants.imaginaryUnit) periodFold.1)
    (leftPotentialOriginal : leftPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) leftName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit)
        firstObservation.fold.1))
    (rightPotentialOriginal : rightPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) rightName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit) observed.fold.1))
    (productPotentialOriginal : productPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) productName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit)
        lastObservation.fold.1))
    (productTurn : Lifted 1)
    (base : Lifted.ProductCorrection (Lifted.positiveTurn canonical.positive factor)
      (Lifted.positiveTurn canonical.positive phase) productTurn
      (Lifted.positiveTurn canonical.positive productPhase)) :
    NamedEquivalent (subtractName productPotential (CoherentNamed.add leftPotential rightPotential)).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (base.value : Canonical)) complexPeriod).name := by
  let retainedNorm := Eq.ndrec (motive := fun _ =>
    NamedEquivalent productName.name (CoherentNamed.add leftName rightName).name) normCompared normComparedOriginal
  let retainedAngle := Eq.ndrec (motive := fun _ => Endpoint.Reading observed.fold.1 firstObservation.fold.1
    lastObservation.fold.1 periodFold.1 (Direction.branchCarry factor productPhase))
    angularCompared angularComparedOriginal
  exact potentialProductGeometry canonical phase factor productPhase periodFold observed firstObservation
    lastObservation leftName rightName productName retainedNorm retainedAngle productPhaseOriginal
    complexPeriod leftPotential rightPotential productPotential complexPeriodOriginal
    leftPotentialOriginal rightPotentialOriginal productPotentialOriginal productTurn base

/-- Sharing the geometric product branch preserves the complete original factory value. -/
private theorem potential_product_ofObservations_original (leftValue rightValue : Rational)
    (leftPositive : 0 < leftValue) (rightPositive : 0 < rightValue)
    (left : Observed 1 leftValue (of_decide_eq_true rfl) leftPositive)
    (right : Observed 1 rightValue (of_decide_eq_true rfl) rightPositive)
    (whole : Observed 1 (leftValue * rightValue) (of_decide_eq_true rfl)
      (mul_pos_direct leftPositive rightPositive))
    (scaled : Observed leftValue (leftValue * rightValue) leftPositive
      (mul_pos_direct leftPositive rightPositive))
    (outerFirst outerLast : Rational) (outerPositive : 0 < outerFirst) (outerOrdered : outerFirst < outerLast)
    (outer : IntervalSource outerFirst outerLast outerPositive (outerPositive.trans outerOrdered))
    (oneInside : outerFirst ≤ 1 ∧ 1 ≤ outerLast)
    (leftInside : outerFirst ≤ leftValue ∧ leftValue ≤ outerLast)
    (productInside : outerFirst ≤ leftValue * rightValue ∧ leftValue * rightValue ≤ outerLast)
    (stages : ∀ depth, PrimitiveStage outer depth)
    (sourceCompared : NamedEquivalent (output whole).name (CoherentNamed.add (output left) (output right)).name)
    (sourceComparedOriginal : sourceCompared = mul_output_equivalent_ofObservations
      leftValue rightValue leftPositive rightPositive left right whole scaled
      outerFirst outerLast outerPositive outerOrdered outer oneInside leftInside productInside stages)
    (leftName rightName productName : CoherentNamed)
    (leftNameOriginal : leftName = Positive.Coherent.positiveLog (Named.exact (coordinate leftValue))
      (PositiveReal.exact leftValue leftPositive))
    (rightNameOriginal : rightName = Positive.Coherent.positiveLog (Named.exact (coordinate rightValue))
      (PositiveReal.exact rightValue rightPositive))
    (productNameOriginal : productName = Positive.Coherent.positiveLog
      (Named.exact (coordinate (leftValue * rightValue)))
      (PositiveReal.exact (leftValue * rightValue)
        (mul_pos_direct leftPositive rightPositive)))
    (leftNamed : NamedEquivalent (output left).name leftName.name)
    (rightNamed : NamedEquivalent (output right).name rightName.name)
    (productNamed : NamedEquivalent (output whole).name productName.name)
    (_leftNamedOriginal : leftNamed = Eq.ndrec
      (motive := fun name => NamedEquivalent (output left).name name)
      (positive_output_equivalent calibration periodName periodOriginal row rowOriginal leftValue leftPositive left)
      (congrArg CoherentNamed.name leftNameOriginal.symm))
    (_rightNamedOriginal : rightNamed = Eq.ndrec
      (motive := fun name => NamedEquivalent (output right).name name)
      (positive_output_equivalent calibration periodName periodOriginal row rowOriginal rightValue rightPositive right)
      (congrArg CoherentNamed.name rightNameOriginal.symm))
    (_productNamedOriginal : productNamed = Eq.ndrec
      (motive := fun name => NamedEquivalent (output whole).name name)
      (positive_output_equivalent calibration periodName periodOriginal row rowOriginal
        (leftValue * rightValue) (mul_pos_direct leftPositive rightPositive) whole)
      (congrArg CoherentNamed.name productNameOriginal.symm))
    (normCompared : NamedEquivalent productName.name (CoherentNamed.add leftName rightName).name)
    (normComparedOriginal : normCompared = IntervalSource.Observed.positive_mul_output_equivalent_ofObservations
      calibration periodName periodOriginal row rowOriginal leftValue rightValue leftPositive rightPositive
      left right whole scaled outerFirst outerLast outerPositive outerOrdered outer oneInside leftInside
      productInside stages sourceCompared sourceComparedOriginal leftName rightName productName
      leftNameOriginal rightNameOriginal productNameOriginal leftNamed rightNamed productNamed
      _leftNamedOriginal _rightNamedOriginal _productNamedOriginal)
    (canonical : Source 1) (phase factor productPhase : Direction 1)
    (periodFold : CoherentNamed × GeometricApproximation)
    (observed : Endpoint.Observation canonical periodFold phase)
    (firstObservation : Endpoint.Observation canonical periodFold factor)
    (lastObservation : Endpoint.Observation canonical periodFold productPhase)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, (1 : Rational)⟩)
    (productPhaseOriginal : productPhase = Direction.multiply canonical.positive factor phase)
    (quarterComparisons : DependentVector fun entry : Quadrant =>
      Turn.Path.Winding.Comparison
        (canonical.preparations.get entry).edge 1)
    (quarterOutputs : Purelib.Data.Vector CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterOutputs entry = (canonical.programs entry).output)
    (period : Purelib.Integration.CertifiedProgram.Program periodOperations)
    (periodOriginalProgram : period = canonical.periodProgram)
    (periodOutput : periodFold.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (angularCompared : Endpoint.Reading observed.fold.1 firstObservation.fold.1 lastObservation.fold.1
      periodFold.1 (Direction.branchCarry factor productPhase))
    (angularComparedOriginal : angularCompared = Endpoint.Product.prepareCompositionFromQuarters
      canonical phase factor productPhase periodFold observed firstObservation lastObservation form diagonal
      productPhaseOriginal quarterComparisons quarterOutputs quartersOriginal period periodOriginalProgram
      periodOutput periodGeometric)
    (complexPeriod leftPotential rightPotential productPotential : CoherentNamed)
    (complexPeriodOriginal : complexPeriod = CoherentNamed.mul
      (CoherentNamed.Coherence.exact Constants.imaginaryUnit) periodFold.1)
    (leftPotentialOriginal : leftPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) leftName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit)
        firstObservation.fold.1))
    (rightPotentialOriginal : rightPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) rightName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit) observed.fold.1))
    (productPotentialOriginal : productPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) productName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit)
        lastObservation.fold.1))
    (productTurn : Lifted 1)
    (base : Lifted.ProductCorrection (Lifted.positiveTurn canonical.positive factor)
      (Lifted.positiveTurn canonical.positive phase) productTurn
      (Lifted.positiveTurn canonical.positive productPhase)) :
        potential_product_ofObservations calibration periodName periodOriginal row rowOriginal leftValue rightValue
      leftPositive rightPositive
      left right whole scaled outerFirst outerLast outerPositive outerOrdered outer oneInside leftInside
      productInside stages sourceCompared sourceComparedOriginal leftName rightName productName
      leftNameOriginal rightNameOriginal productNameOriginal leftNamed rightNamed productNamed
      _leftNamedOriginal _rightNamedOriginal _productNamedOriginal normCompared normComparedOriginal
      canonical phase factor productPhase periodFold observed firstObservation lastObservation form diagonal
      productPhaseOriginal quarterComparisons quarterOutputs quartersOriginal period periodOriginalProgram
      periodOutput periodGeometric angularCompared angularComparedOriginal
      complexPeriod leftPotential rightPotential productPotential complexPeriodOriginal
      leftPotentialOriginal rightPotentialOriginal productPotentialOriginal productTurn base = (by
      let retainedNorm := Eq.ndrec (motive := fun _ =>
        NamedEquivalent productName.name (CoherentNamed.add leftName rightName).name) normCompared normComparedOriginal
      let retainedAngle := Eq.ndrec (motive := fun _ => Endpoint.Reading observed.fold.1 firstObservation.fold.1
        lastObservation.fold.1 periodFold.1 (Direction.branchCarry factor productPhase))
        angularCompared angularComparedOriginal
      have geometric : base.value = -Direction.branchCarry factor productPhase := by
        have value := base.correction.value_eq
        have winding := congrArg Lifted.winding base.product_eq
        rewrite [Lifted.compose_winding] at winding
        change base.value = 0 - productTurn.winding at value
        change productTurn.winding = 0 + 0 + Direction.carry canonical.positive factor phase at winding
        have carry := Direction.carry_of_product canonical.positive factor phase productPhase productPhaseOriginal
        omega0
      have countOriginal : Direction.branchCarry factor productPhase = -base.value := by omega0
      let geometricAngle := Eq.ndrec (motive := fun count : Int =>
        Endpoint.Reading observed.fold.1 firstObservation.fold.1 lastObservation.fold.1 periodFold.1 count)
        retainedAngle countOriginal
      let reading := potentialProductReading leftName rightName productName firstObservation.fold.1 observed.fold.1
        lastObservation.fold.1 periodFold.1 complexPeriod leftPotential rightPotential productPotential
        (-base.value) retainedNorm geometricAngle complexPeriodOriginal
        leftPotentialOriginal rightPotentialOriginal productPotentialOriginal
      have residual := potentialProductResidual leftPotential rightPotential productPotential complexPeriod
        (-base.value) reading
      have coefficientOriginal : -(-base.value) = base.value := by omega0
      exact Eq.ndrec (motive := fun coefficient : Int =>
        NamedEquivalent (subtractName productPotential (CoherentNamed.add leftPotential rightPotential)).name
          (CoherentNamed.mul (CoherentNamed.Coherence.exact (coefficient : Canonical)) complexPeriod).name)
        residual coefficientOriginal
) := by
  rfl

/-- The same geometric product uses the retained positive-interval naming controllers.

The original norm programmes and completed interval comparisons retain
their actual shared log-one calibration. The same geometric product
branch consumes those paid names and the supplied Prefix controller.
-/
def potential_product_ofIntervalObservations (leftValue rightValue : Rational)
    (leftPositive : 0 < leftValue) (rightPositive : 0 < rightValue)
    (left : Observed 1 leftValue (of_decide_eq_true rfl) leftPositive)
    (right : Observed 1 rightValue (of_decide_eq_true rfl) rightPositive)
    (whole : Observed 1 (leftValue * rightValue) (of_decide_eq_true rfl)
      (mul_pos_direct leftPositive rightPositive))
    (scaled : Observed leftValue (leftValue * rightValue) leftPositive
      (mul_pos_direct leftPositive rightPositive))
    (outerFirst outerLast : Rational) (outerPositive : 0 < outerFirst) (outerOrdered : outerFirst < outerLast)
    (outer : IntervalSource outerFirst outerLast outerPositive (outerPositive.trans outerOrdered))
    (oneInside : outerFirst ≤ 1 ∧ 1 ≤ outerLast)
    (leftInside : outerFirst ≤ leftValue ∧ leftValue ≤ outerLast)
    (productInside : outerFirst ≤ leftValue * rightValue ∧ leftValue * rightValue ≤ outerLast)
    (stages : ∀ depth, PrimitiveStage outer depth)
    (sourceCompared : NamedEquivalent (output whole).name (CoherentNamed.add (output left) (output right)).name)
    (sourceComparedOriginal : sourceCompared = mul_output_equivalent_ofObservations
      leftValue rightValue leftPositive rightPositive left right whole scaled
      outerFirst outerLast outerPositive outerOrdered outer oneInside leftInside productInside stages)
    (leftName rightName productName : CoherentNamed)
    (leftNameOriginal : leftName = Positive.Coherent.positiveLog (Named.exact (coordinate leftValue))
      (PositiveReal.exact leftValue leftPositive))
    (rightNameOriginal : rightName = Positive.Coherent.positiveLog (Named.exact (coordinate rightValue))
      (PositiveReal.exact rightValue rightPositive))
    (productNameOriginal : productName = Positive.Coherent.positiveLog
      (Named.exact (coordinate (leftValue * rightValue)))
      (PositiveReal.exact (leftValue * rightValue)
        (mul_pos_direct leftPositive rightPositive)))
    (oneName : CoherentNamed)
    (oneOriginal : oneName = Positive.Coherent.positiveLog (Named.exact (coordinate 1))
      (PositiveReal.exact 1 (of_decide_eq_true rfl)))
    (oneZero : NamedEquivalent oneName.name (CoherentNamed.Coherence.exact 0).name)
    (oneZeroOriginal : oneZero = Positive.Coherent.one_ofOutput (of_decide_eq_true rfl) oneName oneOriginal)
    (leftInterval : NamedEquivalent (output left).name
      (CoherentNamed.add leftName (CoherentNamed.neg oneName)).name)
    (rightInterval : NamedEquivalent (output right).name
      (CoherentNamed.add rightName (CoherentNamed.neg oneName)).name)
    (productInterval : NamedEquivalent (output whole).name
      (CoherentNamed.add productName (CoherentNamed.neg oneName)).name)
    (leftIntervalOriginal : IntervalOriginal calibration periodName periodOriginal row rowOriginal
      leftValue leftPositive left leftName oneName
      leftNameOriginal oneOriginal leftInterval)
    (rightIntervalOriginal : IntervalOriginal calibration periodName periodOriginal row rowOriginal
      rightValue rightPositive right rightName oneName
      rightNameOriginal oneOriginal rightInterval)
    (productIntervalOriginal : IntervalOriginal calibration periodName periodOriginal row rowOriginal
            (leftValue * rightValue) (mul_pos_direct leftPositive rightPositive) whole
        productName oneName
      productNameOriginal oneOriginal productInterval)
    (normCompared : NamedEquivalent productName.name (CoherentNamed.add leftName rightName).name)
    (normComparedOriginal : normCompared =
      IntervalSource.Observed.positive_mul_interval_output_equivalent_ofObservations
      calibration periodName periodOriginal row rowOriginal leftValue rightValue leftPositive rightPositive
      left right whole scaled outerFirst outerLast outerPositive outerOrdered outer oneInside leftInside
      productInside stages sourceCompared sourceComparedOriginal leftName rightName productName
      leftNameOriginal rightNameOriginal productNameOriginal oneName oneOriginal oneZero oneZeroOriginal
      leftInterval rightInterval productInterval leftIntervalOriginal rightIntervalOriginal productIntervalOriginal)
    (canonical : Source 1) (phase factor productPhase : Direction 1)
    (periodFold : CoherentNamed × GeometricApproximation)
    (observed : Endpoint.Observation canonical periodFold phase)
    (firstObservation : Endpoint.Observation canonical periodFold factor)
    (lastObservation : Endpoint.Observation canonical periodFold productPhase)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, (1 : Rational)⟩)
    (productPhaseOriginal : productPhase = Direction.multiply canonical.positive factor phase)
    (quarterComparisons : DependentVector fun entry : Quadrant =>
      Turn.Path.Winding.Comparison
        (canonical.preparations.get entry).edge 1)
    (quarterOutputs : Purelib.Data.Vector CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterOutputs entry = (canonical.programs entry).output)
    (period : Purelib.Integration.CertifiedProgram.Program periodOperations)
    (periodOriginalProgram : period = canonical.periodProgram)
    (periodOutput : periodFold.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (angularCompared : Endpoint.Reading observed.fold.1 firstObservation.fold.1 lastObservation.fold.1
      periodFold.1 (Direction.branchCarry factor productPhase))
    (angularComparedOriginal : angularCompared = Endpoint.Product.prepareCompositionFromQuarters
      canonical phase factor productPhase periodFold observed firstObservation lastObservation form diagonal
      productPhaseOriginal quarterComparisons quarterOutputs quartersOriginal period periodOriginalProgram
      periodOutput periodGeometric)
    (complexPeriod leftPotential rightPotential productPotential : CoherentNamed)
    (complexPeriodOriginal : complexPeriod = CoherentNamed.mul
      (CoherentNamed.Coherence.exact Constants.imaginaryUnit) periodFold.1)
    (leftPotentialOriginal : leftPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) leftName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit)
        firstObservation.fold.1))
    (rightPotentialOriginal : rightPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) rightName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit) observed.fold.1))
    (productPotentialOriginal : productPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) productName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit)
        lastObservation.fold.1))
    (productTurn : Lifted 1)
    (base : Lifted.ProductCorrection (Lifted.positiveTurn canonical.positive factor)
      (Lifted.positiveTurn canonical.positive phase) productTurn
      (Lifted.positiveTurn canonical.positive productPhase)) :
    NamedEquivalent (subtractName productPotential (CoherentNamed.add leftPotential rightPotential)).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (base.value : Canonical)) complexPeriod).name := by
  let retainedNorm := Eq.ndrec (motive := fun _ =>
    NamedEquivalent productName.name (CoherentNamed.add leftName rightName).name) normCompared normComparedOriginal
  let retainedAngle := Eq.ndrec (motive := fun _ => Endpoint.Reading observed.fold.1 firstObservation.fold.1
    lastObservation.fold.1 periodFold.1 (Direction.branchCarry factor productPhase))
    angularCompared angularComparedOriginal
  exact potentialProductGeometry canonical phase factor productPhase periodFold observed firstObservation
    lastObservation leftName rightName productName retainedNorm retainedAngle productPhaseOriginal
    complexPeriod leftPotential rightPotential productPotential complexPeriodOriginal
    leftPotentialOriginal rightPotentialOriginal productPotentialOriginal productTurn base

open Purelib.Integration.Path.Primitive (PrimitivePath)

/-- The exact retained lifted-product certificate and original anchored discrepancy comparison.

The tuple keeps all three original chart owners and the actual supplied
lifted product. Its erased predicates identify the signed four-term
coefficient and exact integer-zero criterion; no runtime fields are copied.
-/
@[expose] def BranchProductReading {leftInput rightInput productInput : CoherentNamed}
    (leftBranch : Chart.Anchored.AnchoredChart leftInput)
    (rightBranch : Chart.Anchored.AnchoredChart rightInput)
    (targetBranch : Chart.Anchored.AnchoredChart productInput)
    (leftTurn rightTurn productTurn targetTurn : Lifted 1) (period : CoherentNamed)
    (baseCount leftCount rightCount targetCount : Int) :=
  (certificate : Lifted.ProductCorrection leftTurn rightTurn productTurn targetTurn) ×
    {_actual : NamedEquivalent (Chart.Transition.productBranchDiscrepancy leftInput rightInput productInput
        leftBranch rightBranch targetBranch).name
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (certificate.value : Canonical)) period).name //
      (certificate.value = baseCount + targetCount - leftCount - rightCount) ∧
      (certificate.value = 0 ↔ baseCount + targetCount - leftCount - rightCount = 0)}

universe uLeft vLeft uRight vRight uTarget vTarget

/-- Genuine retained norm, Prefix and three path finishes classify the original anchored product discrepancy.

Each independently owned unit-to-endpoint path retains its actual initial
joining chunks, source programmes, Integrals, whole FTC and calibrated
finish. The completed norm-product and included-cut Prefix controller is
adopted through its exact original factory equation. The supplied lifted
product is retained; its three branch lifts read the independently scanned
path coefficients. The original ProductCorrection operation derives the
four-term integer and its exact zero criterion, retaining target minus
product and both chronological request starts.
-/
def branch_product_ofObservations (leftValue rightValue : Rational)
    (leftPositive : 0 < leftValue) (rightPositive : 0 < rightValue)
    (left : Observed 1 leftValue (of_decide_eq_true rfl) leftPositive)
    (right : Observed 1 rightValue (of_decide_eq_true rfl) rightPositive)
    (whole : Observed 1 (leftValue * rightValue) (of_decide_eq_true rfl)
      (mul_pos_direct leftPositive rightPositive))
    (scaled : Observed leftValue (leftValue * rightValue) leftPositive
      (mul_pos_direct leftPositive rightPositive))
    (outerFirst outerLast : Rational) (outerPositive : 0 < outerFirst) (outerOrdered : outerFirst < outerLast)
    (outer : IntervalSource outerFirst outerLast outerPositive (outerPositive.trans outerOrdered))
    (oneInside : outerFirst ≤ 1 ∧ 1 ≤ outerLast)
    (leftInside : outerFirst ≤ leftValue ∧ leftValue ≤ outerLast)
    (productInside : outerFirst ≤ leftValue * rightValue ∧ leftValue * rightValue ≤ outerLast)
    (stages : ∀ depth, PrimitiveStage outer depth)
    (sourceCompared : NamedEquivalent (output whole).name (CoherentNamed.add (output left) (output right)).name)
    (sourceComparedOriginal : sourceCompared = mul_output_equivalent_ofObservations
      leftValue rightValue leftPositive rightPositive left right whole scaled
      outerFirst outerLast outerPositive outerOrdered outer oneInside leftInside productInside stages)
    (leftName rightName productName : CoherentNamed)
    (leftNameOriginal : leftName = Positive.Coherent.positiveLog (Named.exact (coordinate leftValue))
      (PositiveReal.exact leftValue leftPositive))
    (rightNameOriginal : rightName = Positive.Coherent.positiveLog (Named.exact (coordinate rightValue))
      (PositiveReal.exact rightValue rightPositive))
    (productNameOriginal : productName = Positive.Coherent.positiveLog
      (Named.exact (coordinate (leftValue * rightValue)))
      (PositiveReal.exact (leftValue * rightValue)
        (mul_pos_direct leftPositive rightPositive)))
    (oneName : CoherentNamed)
    (oneOriginal : oneName = Positive.Coherent.positiveLog (Named.exact (coordinate 1))
      (PositiveReal.exact 1 (of_decide_eq_true rfl)))
    (oneZero : NamedEquivalent oneName.name (CoherentNamed.Coherence.exact 0).name)
    (oneZeroOriginal : oneZero = Positive.Coherent.one_ofOutput (of_decide_eq_true rfl) oneName oneOriginal)
    (leftInterval : NamedEquivalent (output left).name
      (CoherentNamed.add leftName (CoherentNamed.neg oneName)).name)
    (rightInterval : NamedEquivalent (output right).name
      (CoherentNamed.add rightName (CoherentNamed.neg oneName)).name)
    (productInterval : NamedEquivalent (output whole).name
      (CoherentNamed.add productName (CoherentNamed.neg oneName)).name)
    (leftIntervalOriginal : IntervalOriginal calibration periodName periodOriginal row rowOriginal
      leftValue leftPositive left leftName oneName
      leftNameOriginal oneOriginal leftInterval)
    (rightIntervalOriginal : IntervalOriginal calibration periodName periodOriginal row rowOriginal
      rightValue rightPositive right rightName oneName
      rightNameOriginal oneOriginal rightInterval)
    (productIntervalOriginal : IntervalOriginal calibration periodName periodOriginal row rowOriginal
            (leftValue * rightValue) (mul_pos_direct leftPositive rightPositive) whole
        productName oneName
      productNameOriginal oneOriginal productInterval)
    (normCompared : NamedEquivalent productName.name (CoherentNamed.add leftName rightName).name)
    (normComparedOriginal : normCompared =
      IntervalSource.Observed.positive_mul_interval_output_equivalent_ofObservations
      calibration periodName periodOriginal row rowOriginal leftValue rightValue leftPositive rightPositive
      left right whole scaled outerFirst outerLast outerPositive outerOrdered outer oneInside leftInside
      productInside stages sourceCompared sourceComparedOriginal leftName rightName productName
      leftNameOriginal rightNameOriginal productNameOriginal oneName oneOriginal oneZero oneZeroOriginal
      leftInterval rightInterval productInterval leftIntervalOriginal rightIntervalOriginal productIntervalOriginal)
    (canonical : Source 1) (phase factor productPhase : Direction 1)
    (periodFold : CoherentNamed × GeometricApproximation)
    (observed : Endpoint.Observation canonical periodFold phase)
    (firstObservation : Endpoint.Observation canonical periodFold factor)
    (lastObservation : Endpoint.Observation canonical periodFold productPhase)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, (1 : Rational)⟩)
    (productPhaseOriginal : productPhase = Direction.multiply canonical.positive factor phase)
    (quarterComparisons : DependentVector fun entry : Quadrant =>
      Turn.Path.Winding.Comparison
        (canonical.preparations.get entry).edge 1)
    (quarterOutputs : Purelib.Data.Vector CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterOutputs entry = (canonical.programs entry).output)
    (period : Purelib.Integration.CertifiedProgram.Program periodOperations)
    (periodOriginalProgram : period = canonical.periodProgram)
    (periodOutput : periodFold.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (angularCompared : Endpoint.Reading observed.fold.1 firstObservation.fold.1 lastObservation.fold.1
      periodFold.1 (Direction.branchCarry factor productPhase))
    (angularComparedOriginal : angularCompared = Endpoint.Product.prepareCompositionFromQuarters
      canonical phase factor productPhase periodFold observed firstObservation lastObservation form diagonal
      productPhaseOriginal quarterComparisons quarterOutputs quartersOriginal period periodOriginalProgram
      periodOutput periodGeometric)
    (complexPeriod leftPotential rightPotential productPotential : CoherentNamed)
    (complexPeriodOriginal : complexPeriod = CoherentNamed.mul
      (CoherentNamed.Coherence.exact Constants.imaginaryUnit) periodFold.1)
    (leftPotentialOriginal : leftPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) leftName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit)
        firstObservation.fold.1))
    (rightPotentialOriginal : rightPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) rightName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit) observed.fold.1))
    (productPotentialOriginal : productPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) productName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit)
        lastObservation.fold.1))
    (productTurn : Lifted 1)
    (base : Lifted.ProductCorrection (Lifted.positiveTurn canonical.positive factor)
      (Lifted.positiveTurn canonical.positive phase) productTurn
      (Lifted.positiveTurn canonical.positive productPhase))
    (potentialCompared : NamedEquivalent
      (subtractName productPotential (CoherentNamed.add leftPotential rightPotential)).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (base.value : Canonical)) complexPeriod).name)
    (potentialComparedOriginal : potentialCompared =
      potential_product_ofIntervalObservations calibration periodName periodOriginal row rowOriginal leftValue
      rightValue leftPositive rightPositive left right whole scaled outerFirst outerLast outerPositive
      outerOrdered outer oneInside leftInside productInside stages sourceCompared sourceComparedOriginal
            leftName rightName productName leftNameOriginal rightNameOriginal productNameOriginal oneName
        oneOriginal oneZero oneZeroOriginal
            leftInterval rightInterval productInterval leftIntervalOriginal rightIntervalOriginal
        productIntervalOriginal normCompared
      normComparedOriginal canonical phase factor productPhase periodFold observed firstObservation
      lastObservation form diagonal productPhaseOriginal quarterComparisons quarterOutputs quartersOriginal
      period periodOriginalProgram periodOutput periodGeometric angularCompared angularComparedOriginal
      complexPeriod leftPotential rightPotential productPotential complexPeriodOriginal leftPotentialOriginal
      rightPotentialOriginal productPotentialOriginal productTurn base)
    {LeftVertex : Type uLeft} {LeftStep : LeftVertex → LeftVertex → Type vLeft}
    {LeftIncluded : LeftVertex → Prop}
    (leftEndpoint : LeftVertex → CoherentNamed)
    (leftSource : ∀ {first last}, LeftStep first last →
      PrimitivePath (leftEndpoint first) (leftEndpoint last))
    (leftObserved : ∀ {first last} (step : LeftStep first last), PrimitivePath.Integral (leftSource step))
    {leftFirst : LeftVertex} {leftVertices : List LeftVertex}
    (leftPath : Data.List.Path LeftStep LeftIncluded leftFirst leftVertices)
    (leftCount : Int)
    (leftFinished : SourceReading.Finished leftEndpoint leftSource leftObserved leftPath
      leftPotential complexPeriod leftCount)
    {RightVertex : Type uRight} {RightStep : RightVertex → RightVertex → Type vRight}
    {RightIncluded : RightVertex → Prop}
    (rightEndpoint : RightVertex → CoherentNamed)
    (rightSource : ∀ {first last}, RightStep first last →
      PrimitivePath (rightEndpoint first) (rightEndpoint last))
    (rightObserved : ∀ {first last} (step : RightStep first last), PrimitivePath.Integral (rightSource step))
    {rightFirst : RightVertex} {rightVertices : List RightVertex}
    (rightPath : Data.List.Path RightStep RightIncluded rightFirst rightVertices)
    (rightCount : Int)
    (rightFinished : SourceReading.Finished rightEndpoint rightSource rightObserved rightPath
      rightPotential complexPeriod rightCount)
    {TargetVertex : Type uTarget} {TargetStep : TargetVertex → TargetVertex → Type vTarget}
    {TargetIncluded : TargetVertex → Prop}
    (targetEndpoint : TargetVertex → CoherentNamed)
    (targetSource : ∀ {first last}, TargetStep first last →
      PrimitivePath (targetEndpoint first) (targetEndpoint last))
    (targetObserved : ∀ {first last} (step : TargetStep first last), PrimitivePath.Integral (targetSource step))
    {targetFirst : TargetVertex} {targetVertices : List TargetVertex}
    (targetPath : Data.List.Path TargetStep TargetIncluded targetFirst targetVertices)
    (targetCount : Int)
    (targetFinished : SourceReading.Finished targetEndpoint targetSource targetObserved targetPath
      productPotential complexPeriod targetCount)
    (leftInput rightInput productInput : CoherentNamed)
    (leftBranch : Chart.Anchored.AnchoredChart leftInput)
    (rightBranch : Chart.Anchored.AnchoredChart rightInput)
    (targetBranch : Chart.Anchored.AnchoredChart productInput)
    (_productInputCompared : NamedEquivalent productInput.name
      (CoherentNamed.mul leftInput rightInput).name)
    (leftTerminalOriginal : leftEndpoint leftPath.terminal = leftBranch.output)
    (rightTerminalOriginal : rightEndpoint rightPath.terminal = rightBranch.output)
    (targetTerminalOriginal : targetEndpoint targetPath.terminal = targetBranch.output)
    (leftTurn rightTurn targetTurn nextProduct : Lifted 1)
    (leftTurnOriginal : leftTurn = ⟨canonical.positive, factor, leftCount⟩)
    (rightTurnOriginal : rightTurn = ⟨canonical.positive, phase, rightCount⟩)
    (targetTurnOriginal : targetTurn = ⟨canonical.positive, productPhase, targetCount⟩)
    (nextProductOriginal : nextProduct = Lifted.compose leftTurn rightTurn) :
    BranchProductReading leftBranch rightBranch targetBranch leftTurn rightTurn nextProduct targetTurn
      complexPeriod base.value leftCount rightCount targetCount := by
  let _ := _productInputCompared
  let retained := Eq.ndrec (motive := fun _ => NamedEquivalent
    (subtractName productPotential (CoherentNamed.add leftPotential rightPotential)).name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (base.value : Canonical)) complexPeriod).name)
    potentialCompared potentialComparedOriginal
  let leftCorrection := Lifted.Correction.ofDirections
    (Lifted.positiveTurn canonical.positive factor) leftTurn (congrArg Lifted.direction leftTurnOriginal).symm
  let rightCorrection := Lifted.Correction.ofDirections
    (Lifted.positiveTurn canonical.positive phase) rightTurn (congrArg Lifted.direction rightTurnOriginal).symm
  let targetCorrection := Lifted.Correction.ofDirections
    (Lifted.positiveTurn canonical.positive productPhase) targetTurn (congrArg Lifted.direction targetTurnOriginal).symm
  have leftValue : leftCorrection.value = leftCount := by
    change leftTurn.winding - 0 = leftCount
    rewrite [leftTurnOriginal]
    change leftCount - 0 = leftCount
    omega0
  have rightValue : rightCorrection.value = rightCount := by
    change rightTurn.winding - 0 = rightCount
    rewrite [rightTurnOriginal]
    change rightCount - 0 = rightCount
    omega0
  have targetValue : targetCorrection.value = targetCount := by
    change targetTurn.winding - 0 = targetCount
    rewrite [targetTurnOriginal]
    change targetCount - 0 = targetCount
    omega0
  let certificate := Lifted.ProductCorrection.ofCorrections base leftCorrection rightCorrection targetCorrection
    nextProduct nextProductOriginal
  have value : certificate.value = base.value + targetCount - leftCount - rightCount := by
    have original := Lifted.ProductCorrection.ofCorrections_value base leftCorrection rightCorrection targetCorrection
      nextProduct nextProductOriginal
    rewrite [leftValue, rightValue, targetValue] at original
    exact original
  have reading := finishedProductReading (leftEndpoint leftPath.terminal) (rightEndpoint rightPath.terminal)
    (targetEndpoint targetPath.terminal) leftPotential rightPotential productPotential complexPeriod
    base.value leftCount rightCount targetCount retained
    leftFinished.comparison rightFinished.comparison targetFinished.comparison
  rewrite [leftTerminalOriginal, rightTerminalOriginal, targetTerminalOriginal] at reading
  have actual : NamedEquivalent (Chart.Transition.productBranchDiscrepancy leftInput rightInput productInput
      leftBranch rightBranch targetBranch).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (certificate.value : Canonical)) complexPeriod).name :=
    Eq.ndrec (motive := fun count : Int => NamedEquivalent
      (Chart.Transition.productBranchDiscrepancy leftInput rightInput productInput
        leftBranch rightBranch targetBranch).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) complexPeriod).name) reading value.symm
  refine ⟨certificate, actual, value, ?_⟩
  constructor
  · intro zero
    exact value.symm.trans zero
  · intro zero
    exact value.trans zero

/-- Compute only the missing original branch lifts and their actual product from three genuine path finishes.

The source and norm/Prefix controllers are the same supplied values. Each
branch lift is the original positive phase composed with the independently
scanned complete-turn count, including its unit-to-initial joining path.
Their actual lifted product is computed once through the original compose
operation. The shared adopter then derives the original programme
comparison, signed four-term coefficient and exact integer-zero criterion;
no lifted-product equality or proposed branch integer is an input.
-/
def prepareBranchProduct_ofObservations (leftValue rightValue : Rational)
    (leftPositive : 0 < leftValue) (rightPositive : 0 < rightValue)
    (left : Observed 1 leftValue (of_decide_eq_true rfl) leftPositive)
    (right : Observed 1 rightValue (of_decide_eq_true rfl) rightPositive)
    (whole : Observed 1 (leftValue * rightValue) (of_decide_eq_true rfl)
      (mul_pos_direct leftPositive rightPositive))
    (scaled : Observed leftValue (leftValue * rightValue) leftPositive
      (mul_pos_direct leftPositive rightPositive))
    (outerFirst outerLast : Rational) (outerPositive : 0 < outerFirst) (outerOrdered : outerFirst < outerLast)
    (outer : IntervalSource outerFirst outerLast outerPositive (outerPositive.trans outerOrdered))
    (oneInside : outerFirst ≤ 1 ∧ 1 ≤ outerLast)
    (leftInside : outerFirst ≤ leftValue ∧ leftValue ≤ outerLast)
    (productInside : outerFirst ≤ leftValue * rightValue ∧ leftValue * rightValue ≤ outerLast)
    (stages : ∀ depth, PrimitiveStage outer depth)
    (sourceCompared : NamedEquivalent (output whole).name (CoherentNamed.add (output left) (output right)).name)
    (sourceComparedOriginal : sourceCompared = mul_output_equivalent_ofObservations
      leftValue rightValue leftPositive rightPositive left right whole scaled
      outerFirst outerLast outerPositive outerOrdered outer oneInside leftInside productInside stages)
    (leftName rightName productName : CoherentNamed)
    (leftNameOriginal : leftName = Positive.Coherent.positiveLog (Named.exact (coordinate leftValue))
      (PositiveReal.exact leftValue leftPositive))
    (rightNameOriginal : rightName = Positive.Coherent.positiveLog (Named.exact (coordinate rightValue))
      (PositiveReal.exact rightValue rightPositive))
    (productNameOriginal : productName = Positive.Coherent.positiveLog
      (Named.exact (coordinate (leftValue * rightValue)))
      (PositiveReal.exact (leftValue * rightValue)
        (mul_pos_direct leftPositive rightPositive)))
    (oneName : CoherentNamed)
    (oneOriginal : oneName = Positive.Coherent.positiveLog (Named.exact (coordinate 1))
      (PositiveReal.exact 1 (of_decide_eq_true rfl)))
    (oneZero : NamedEquivalent oneName.name (CoherentNamed.Coherence.exact 0).name)
    (oneZeroOriginal : oneZero = Positive.Coherent.one_ofOutput (of_decide_eq_true rfl) oneName oneOriginal)
    (leftInterval : NamedEquivalent (output left).name
      (CoherentNamed.add leftName (CoherentNamed.neg oneName)).name)
    (rightInterval : NamedEquivalent (output right).name
      (CoherentNamed.add rightName (CoherentNamed.neg oneName)).name)
    (productInterval : NamedEquivalent (output whole).name
      (CoherentNamed.add productName (CoherentNamed.neg oneName)).name)
    (leftIntervalOriginal : IntervalOriginal calibration periodName periodOriginal row rowOriginal
      leftValue leftPositive left leftName oneName
      leftNameOriginal oneOriginal leftInterval)
    (rightIntervalOriginal : IntervalOriginal calibration periodName periodOriginal row rowOriginal
      rightValue rightPositive right rightName oneName
      rightNameOriginal oneOriginal rightInterval)
    (productIntervalOriginal : IntervalOriginal calibration periodName periodOriginal row rowOriginal
            (leftValue * rightValue) (mul_pos_direct leftPositive rightPositive) whole
        productName oneName
      productNameOriginal oneOriginal productInterval)
    (normCompared : NamedEquivalent productName.name (CoherentNamed.add leftName rightName).name)
    (normComparedOriginal : normCompared =
      IntervalSource.Observed.positive_mul_interval_output_equivalent_ofObservations
      calibration periodName periodOriginal row rowOriginal leftValue rightValue leftPositive rightPositive
      left right whole scaled outerFirst outerLast outerPositive outerOrdered outer oneInside leftInside
      productInside stages sourceCompared sourceComparedOriginal leftName rightName productName
      leftNameOriginal rightNameOriginal productNameOriginal oneName oneOriginal oneZero oneZeroOriginal
      leftInterval rightInterval productInterval leftIntervalOriginal rightIntervalOriginal productIntervalOriginal)
    (canonical : Source 1) (phase factor productPhase : Direction 1)
    (periodFold : CoherentNamed × GeometricApproximation)
    (observed : Endpoint.Observation canonical periodFold phase)
    (firstObservation : Endpoint.Observation canonical periodFold factor)
    (lastObservation : Endpoint.Observation canonical periodFold productPhase)
    (form : Gram Rational) (diagonal : form.matrix = ⟨1, 0, 0, (1 : Rational)⟩)
    (productPhaseOriginal : productPhase = Direction.multiply canonical.positive factor phase)
    (quarterComparisons : DependentVector fun entry : Quadrant =>
      Turn.Path.Winding.Comparison
        (canonical.preparations.get entry).edge 1)
    (quarterOutputs : Purelib.Data.Vector CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterOutputs entry = (canonical.programs entry).output)
    (period : Purelib.Integration.CertifiedProgram.Program periodOperations)
    (periodOriginalProgram : period = canonical.periodProgram)
    (periodOutput : periodFold.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (angularCompared : Endpoint.Reading observed.fold.1 firstObservation.fold.1 lastObservation.fold.1
      periodFold.1 (Direction.branchCarry factor productPhase))
    (angularComparedOriginal : angularCompared = Endpoint.Product.prepareCompositionFromQuarters
      canonical phase factor productPhase periodFold observed firstObservation lastObservation form diagonal
      productPhaseOriginal quarterComparisons quarterOutputs quartersOriginal period periodOriginalProgram
      periodOutput periodGeometric)
    (complexPeriod leftPotential rightPotential productPotential : CoherentNamed)
    (complexPeriodOriginal : complexPeriod = CoherentNamed.mul
      (CoherentNamed.Coherence.exact Constants.imaginaryUnit) periodFold.1)
    (leftPotentialOriginal : leftPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) leftName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit)
        firstObservation.fold.1))
    (rightPotentialOriginal : rightPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) rightName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit) observed.fold.1))
    (productPotentialOriginal : productPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) productName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit)
        lastObservation.fold.1))
    (productTurn : Lifted 1)
    (base : Lifted.ProductCorrection (Lifted.positiveTurn canonical.positive factor)
      (Lifted.positiveTurn canonical.positive phase) productTurn
      (Lifted.positiveTurn canonical.positive productPhase))
    (potentialCompared : NamedEquivalent
      (subtractName productPotential (CoherentNamed.add leftPotential rightPotential)).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (base.value : Canonical)) complexPeriod).name)
    (potentialComparedOriginal : potentialCompared =
      potential_product_ofIntervalObservations calibration periodName periodOriginal row rowOriginal leftValue
      rightValue leftPositive rightPositive left right whole scaled outerFirst outerLast outerPositive
      outerOrdered outer oneInside leftInside productInside stages sourceCompared sourceComparedOriginal
            leftName rightName productName leftNameOriginal rightNameOriginal productNameOriginal oneName
        oneOriginal oneZero oneZeroOriginal
            leftInterval rightInterval productInterval leftIntervalOriginal rightIntervalOriginal
        productIntervalOriginal normCompared
      normComparedOriginal canonical phase factor productPhase periodFold observed firstObservation
      lastObservation form diagonal productPhaseOriginal quarterComparisons quarterOutputs quartersOriginal
      period periodOriginalProgram periodOutput periodGeometric angularCompared angularComparedOriginal
      complexPeriod leftPotential rightPotential productPotential complexPeriodOriginal leftPotentialOriginal
      rightPotentialOriginal productPotentialOriginal productTurn base)
    {LeftVertex : Type uLeft} {LeftStep : LeftVertex → LeftVertex → Type vLeft}
    {LeftIncluded : LeftVertex → Prop}
    (leftEndpoint : LeftVertex → CoherentNamed)
    (leftSource : ∀ {first last}, LeftStep first last →
      PrimitivePath (leftEndpoint first) (leftEndpoint last))
    (leftObserved : ∀ {first last} (step : LeftStep first last), PrimitivePath.Integral (leftSource step))
    {leftFirst : LeftVertex} {leftVertices : List LeftVertex}
    (leftPath : Data.List.Path LeftStep LeftIncluded leftFirst leftVertices)
    (leftCount : Int)
    (leftFinished : SourceReading.Finished leftEndpoint leftSource leftObserved leftPath
      leftPotential complexPeriod leftCount)
    {RightVertex : Type uRight} {RightStep : RightVertex → RightVertex → Type vRight}
    {RightIncluded : RightVertex → Prop}
    (rightEndpoint : RightVertex → CoherentNamed)
    (rightSource : ∀ {first last}, RightStep first last →
      PrimitivePath (rightEndpoint first) (rightEndpoint last))
    (rightObserved : ∀ {first last} (step : RightStep first last), PrimitivePath.Integral (rightSource step))
    {rightFirst : RightVertex} {rightVertices : List RightVertex}
    (rightPath : Data.List.Path RightStep RightIncluded rightFirst rightVertices)
    (rightCount : Int)
    (rightFinished : SourceReading.Finished rightEndpoint rightSource rightObserved rightPath
      rightPotential complexPeriod rightCount)
    {TargetVertex : Type uTarget} {TargetStep : TargetVertex → TargetVertex → Type vTarget}
    {TargetIncluded : TargetVertex → Prop}
    (targetEndpoint : TargetVertex → CoherentNamed)
    (targetSource : ∀ {first last}, TargetStep first last →
      PrimitivePath (targetEndpoint first) (targetEndpoint last))
    (targetObserved : ∀ {first last} (step : TargetStep first last), PrimitivePath.Integral (targetSource step))
    {targetFirst : TargetVertex} {targetVertices : List TargetVertex}
    (targetPath : Data.List.Path TargetStep TargetIncluded targetFirst targetVertices)
    (targetCount : Int)
    (targetFinished : SourceReading.Finished targetEndpoint targetSource targetObserved targetPath
      productPotential complexPeriod targetCount)
    (leftInput rightInput productInput : CoherentNamed)
    (leftBranch : Chart.Anchored.AnchoredChart leftInput)
    (rightBranch : Chart.Anchored.AnchoredChart rightInput)
    (targetBranch : Chart.Anchored.AnchoredChart productInput)
    (_productInputCompared : NamedEquivalent productInput.name
      (CoherentNamed.mul leftInput rightInput).name)
    (leftTerminalOriginal : leftEndpoint leftPath.terminal = leftBranch.output)
    (rightTerminalOriginal : rightEndpoint rightPath.terminal = rightBranch.output)
    (targetTerminalOriginal : targetEndpoint targetPath.terminal = targetBranch.output)
 :
    let leftTurn := Lifted.compose (Lifted.positiveTurn canonical.positive factor)
      (Lifted.integerTurns canonical.positive leftCount)
    let rightTurn := Lifted.compose (Lifted.positiveTurn canonical.positive phase)
      (Lifted.integerTurns canonical.positive rightCount)
    let targetTurn := Lifted.compose (Lifted.positiveTurn canonical.positive productPhase)
      (Lifted.integerTurns canonical.positive targetCount)
    let nextProduct := Lifted.compose leftTurn rightTurn
  BranchProductReading leftBranch rightBranch targetBranch leftTurn rightTurn nextProduct targetTurn
    complexPeriod base.value leftCount rightCount targetCount := by
  let leftTurn := Lifted.compose (Lifted.positiveTurn canonical.positive factor)
    (Lifted.integerTurns canonical.positive leftCount)
  let rightTurn := Lifted.compose (Lifted.positiveTurn canonical.positive phase)
    (Lifted.integerTurns canonical.positive rightCount)
  let targetTurn := Lifted.compose (Lifted.positiveTurn canonical.positive productPhase)
    (Lifted.integerTurns canonical.positive targetCount)
  let nextProduct := Lifted.compose leftTurn rightTurn
  have turnOriginal (direction : Direction 1) (count : Int) :
      Lifted.compose (Lifted.positiveTurn canonical.positive direction)
        (Lifted.integerTurns canonical.positive count) = ⟨canonical.positive, direction, count⟩ := by
    refine (Lifted.compose_integerTurns (Lifted.positiveTurn canonical.positive direction) count).trans ?_
    apply Lifted.ext
    · rfl
    · change 0 + count = count
      omega0
  exact
  branch_product_ofObservations calibration periodName periodOriginal row rowOriginal leftValue rightValue
    leftPositive rightPositive left right whole scaled outerFirst outerLast outerPositive outerOrdered outer
    oneInside leftInside productInside stages sourceCompared sourceComparedOriginal leftName rightName
    productName leftNameOriginal rightNameOriginal productNameOriginal oneName oneOriginal oneZero oneZeroOriginal
            leftInterval rightInterval productInterval leftIntervalOriginal rightIntervalOriginal
        productIntervalOriginal normCompared normComparedOriginal canonical
    phase factor productPhase periodFold observed firstObservation lastObservation form diagonal
    productPhaseOriginal quarterComparisons quarterOutputs quartersOriginal period periodOriginalProgram
    periodOutput periodGeometric angularCompared angularComparedOriginal complexPeriod leftPotential
    rightPotential productPotential complexPeriodOriginal leftPotentialOriginal rightPotentialOriginal
    productPotentialOriginal productTurn base potentialCompared potentialComparedOriginal leftEndpoint
    leftSource leftObserved leftPath leftCount leftFinished rightEndpoint rightSource rightObserved rightPath
    rightCount rightFinished targetEndpoint targetSource targetObserved targetPath targetCount targetFinished
    leftInput rightInput productInput leftBranch rightBranch targetBranch _productInputCompared
    leftTerminalOriginal rightTerminalOriginal targetTerminalOriginal
    leftTurn rightTurn targetTurn nextProduct
    (turnOriginal factor leftCount)
    (turnOriginal phase rightCount)
    (turnOriginal productPhase targetCount) rfl

end PotentialProducts

namespace BranchProductReading

open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Equivalence

variable {leftInput rightInput productInput : CoherentNamed}
  {leftBranch : Chart.Anchored.AnchoredChart leftInput}
  {rightBranch : Chart.Anchored.AnchoredChart rightInput}
  {targetBranch : Chart.Anchored.AnchoredChart productInput}
  {leftTurn rightTurn productTurn targetTurn : Lifted 1} {period : CoherentNamed}
  {baseCount leftCount rightCount targetCount : Int}

/-- Construct the original product output law at zero of the retained geometric correction.

The same completed product reading supplies its discrepancy comparison.
The supplied sum and target are the original cached chart outputs; their
exact readbacks transport only types. The construction retains those
runtime operands and never extracts a comparison from Nonempty.
-/
def output_of_zero
    (reading : BranchProductReading leftBranch rightBranch targetBranch leftTurn rightTurn productTurn targetTurn
      period baseCount leftCount rightCount targetCount)
    (sum output : CoherentNamed)
    (sumOriginal : sum = CoherentNamed.add leftBranch.output rightBranch.output)
    (outputOriginal : output = targetBranch.output) (zero : reading.1.value = 0) :
    NamedEquivalent targetBranch.output.name (CoherentNamed.add leftBranch.output rightBranch.output).name := by
  let retained := Eq.ndrec (motive := fun count : Int => NamedEquivalent
    (Chart.Transition.productBranchDiscrepancy leftInput rightInput productInput
      leftBranch rightBranch targetBranch).name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) period).name) reading.2.val zero
  let zeroReading := retained.trans (Mul.coherentMul_zero_left period)
  have discrepancyOriginal : Chart.Transition.productBranchDiscrepancy leftInput rightInput productInput
      leftBranch rightBranch targetBranch = Difference.difference sum output :=
    congrArg₂ Difference.difference sumOriginal.symm outputOriginal.symm
  let source := Eq.ndrec (motive := fun value : CoherentNamed =>
    NamedEquivalent value.name (CoherentNamed.Coherence.exact 0).name) zeroReading discrepancyOriginal
  let compared := Difference.equivalent_of_difference_zero sum output source
  let sameSum := Eq.ndrec (motive := fun value : CoherentNamed => NamedEquivalent output.name value.name)
    compared sumOriginal
  exact Eq.ndrec (motive := fun value : CoherentNamed => NamedEquivalent value.name
    (CoherentNamed.add leftBranch.output rightBranch.output).name) sameSum outputOriginal

/-- The zero-correction constructor is exactly the original saved-controller difference cancellation. -/
private theorem output_of_zero_original_proof
    (reading : BranchProductReading leftBranch rightBranch targetBranch leftTurn rightTurn productTurn targetTurn
      period baseCount leftCount rightCount targetCount)
    (sum output : CoherentNamed)
    (sumOriginal : sum = CoherentNamed.add leftBranch.output rightBranch.output)
    (outputOriginal : output = targetBranch.output) (zero : reading.1.value = 0) :
    output_of_zero reading sum output sumOriginal outputOriginal zero =
      let retained := Eq.ndrec (motive := fun count : Int => NamedEquivalent
        (Chart.Transition.productBranchDiscrepancy leftInput rightInput productInput
          leftBranch rightBranch targetBranch).name
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) period).name) reading.2.val zero
      let zeroReading := retained.trans (Mul.coherentMul_zero_left period)
      let discrepancyOriginal : Chart.Transition.productBranchDiscrepancy leftInput rightInput productInput
          leftBranch rightBranch targetBranch = Difference.difference sum output :=
        congrArg₂ Difference.difference sumOriginal.symm outputOriginal.symm
      let source := Eq.ndrec (motive := fun value : CoherentNamed =>
        NamedEquivalent value.name (CoherentNamed.Coherence.exact 0).name) zeroReading discrepancyOriginal
      let compared := Difference.equivalent_of_difference_zero sum output source
      let sameSum := Eq.ndrec (motive := fun value : CoherentNamed => NamedEquivalent output.name value.name)
        compared sumOriginal
      Eq.ndrec (motive := fun value : CoherentNamed => NamedEquivalent value.name
        (CoherentNamed.add leftBranch.output rightBranch.output).name) sameSum outputOriginal := rfl

/-- The zero-correction constructor is exactly the original saved-controller difference cancellation. -/
theorem output_of_zero_original
    (reading : BranchProductReading leftBranch rightBranch targetBranch leftTurn rightTurn productTurn targetTurn
      period baseCount leftCount rightCount targetCount)
    (sum output : CoherentNamed)
    (sumOriginal : sum = CoherentNamed.add leftBranch.output rightBranch.output)
    (outputOriginal : output = targetBranch.output) (zero : reading.1.value = 0) :
    output_of_zero reading sum output sumOriginal outputOriginal zero =
      let retained := Eq.ndrec (motive := fun count : Int => NamedEquivalent
        (Chart.Transition.productBranchDiscrepancy leftInput rightInput productInput
          leftBranch rightBranch targetBranch).name
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) period).name) reading.2.val zero
      let zeroReading := retained.trans (Mul.coherentMul_zero_left period)
      let discrepancyOriginal : Chart.Transition.productBranchDiscrepancy leftInput rightInput productInput
          leftBranch rightBranch targetBranch = Difference.difference sum output :=
        congrArg₂ Difference.difference sumOriginal.symm outputOriginal.symm
      let source := Eq.ndrec (motive := fun value : CoherentNamed =>
        NamedEquivalent value.name (CoherentNamed.Coherence.exact 0).name) zeroReading discrepancyOriginal
      let compared := Difference.equivalent_of_difference_zero sum output source
      let sameSum := Eq.ndrec (motive := fun value : CoherentNamed => NamedEquivalent output.name value.name)
        compared sumOriginal
      Eq.ndrec (motive := fun value : CoherentNamed => NamedEquivalent value.name
        (CoherentNamed.add leftBranch.output rightBranch.output).name) sameSum outputOriginal :=
  output_of_zero_original_proof reading sum output sumOriginal outputOriginal zero

/-- An original product output comparison forces the same geometry-selected correction to vanish.

The retained canonical source supplies its genuine positive period floor.
The same output and imaginary-period equations identify the cached period;
no nonzero-period or independently supplied coefficient premise is needed.
-/
theorem value_eq_zero_of_output {parameter : Rational} (canonical : Source parameter)
    (periodOutput : CoherentNamed)
    (periodOutputOriginal : periodOutput = RefinementProgram.outputSum canonical.word)
    (periodOriginal : period = CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit) periodOutput)
    (reading : BranchProductReading leftBranch rightBranch targetBranch leftTurn rightTurn productTurn targetTurn
      period baseCount leftCount rightCount targetCount)
    (compared : NamedEquivalent targetBranch.output.name
      (CoherentNamed.add leftBranch.output rightBranch.output).name) : reading.1.value = 0 := by
  have zero : Zero.IsZero
      (Chart.Transition.productBranchDiscrepancy leftInput rightInput productInput
        leftBranch rightBranch targetBranch) :=
    ⟨Difference.difference_zero_of_equivalent
      (CoherentNamed.add leftBranch.output rightBranch.output) targetBranch.output compared⟩
  have retained := reading.2.val.trans (Multiple.intMultiple_mul period reading.1.value).symm
  exact (canonical.imaginaryPeriod_zero_iff periodOutput period periodOutputOriginal periodOriginal reading.1.value).mp
    ((Zero.isZero_respects retained).mp zero)

/-- The original product output law holds exactly at zero of its retained geometric correction.

Both directions use the same original three anchored charts and retained
product certificate. The positive direction constructs its comparison from
the saved controller and supplied output caches; the converse separates
signed multiples of the same genuine canonical source period.
-/
theorem output_equivalent_iff {parameter : Rational} (canonical : Source parameter)
    (periodOutput : CoherentNamed)
    (periodOutputOriginal : periodOutput = RefinementProgram.outputSum canonical.word)
    (periodOriginal : period = CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit) periodOutput)
    (reading : BranchProductReading leftBranch rightBranch targetBranch leftTurn rightTurn productTurn targetTurn
      period baseCount leftCount rightCount targetCount)
    (sum output : CoherentNamed)
    (sumOriginal : sum = CoherentNamed.add leftBranch.output rightBranch.output)
    (outputOriginal : output = targetBranch.output) :
    Nonempty (NamedEquivalent targetBranch.output.name
      (CoherentNamed.add leftBranch.output rightBranch.output).name) ↔ reading.1.value = 0 := by
  constructor
  · intro ⟨compared⟩
    exact value_eq_zero_of_output canonical periodOutput periodOutputOriginal periodOriginal reading compared
  · intro zero
    exact ⟨output_of_zero reading sum output sumOriginal outputOriginal zero⟩

open Purelib.Geometry.Rational.Plane.Turn.Path (Branch)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

/-- Read the complete actual terminal lift from the retained branch and both scalar readbacks. -/
private theorem branch_final_original {edge : PolynomialEdge}
    (scan : Turn.Path.Winding.Comparison edge 1) {initial : Lifted 1}
    (branch : Branch scan.traversal initial) (turn : Lifted 1)
    (direction : turn.direction = scan.traversal.terminal.direction)
    (winding : turn.winding = initial.winding + scan.traversal.crossings) :
    turn = branch.final := by
  have actual := branch.final_eq.trans (scan.traversal.branch_readback initial branch.initial_eq)
  have canonical : turn = Lifted.compose
      (Lifted.positiveTurn scan.traversal.positive turn.direction)
      (Lifted.integerTurns scan.traversal.positive turn.winding) := by
    rewrite [Lifted.compose_integerTurns]
    apply Lifted.ext
    · rfl
    · change turn.winding = 0 + turn.winding
      omega0
  calc
    turn = _ := canonical
    _ = Lifted.compose (Lifted.positiveTurn scan.traversal.positive scan.traversal.terminal.direction)
        (Lifted.integerTurns scan.traversal.positive (initial.winding + scan.traversal.crossings)) := by
      rewrite [direction, winding]
      rfl
    _ = branch.final := actual.symm

/-- Transport only the erased lifted indices of the same complete product reading. -/
private def withTurns
    (reading : BranchProductReading leftBranch rightBranch targetBranch leftTurn rightTurn productTurn targetTurn
      period baseCount leftCount rightCount targetCount)
    (turns : Lifted 1 × Lifted 1 × Lifted 1)
    (original : (leftTurn, rightTurn, targetTurn) = turns) :
    BranchProductReading leftBranch rightBranch targetBranch turns.1 turns.2.1 productTurn turns.2.2
      period baseCount leftCount rightCount targetCount :=
  Eq.ndrec (motive := fun actual : Lifted 1 × Lifted 1 × Lifted 1 =>
    BranchProductReading leftBranch rightBranch targetBranch actual.1 actual.2.1 productTurn actual.2.2
      period baseCount leftCount rightCount targetCount) reading original

/-- The lifted-index transport retains the complete original tuple. -/
private theorem withTurns_original
    (reading : BranchProductReading leftBranch rightBranch targetBranch leftTurn rightTurn productTurn targetTurn
      period baseCount leftCount rightCount targetCount)
    (turns : Lifted 1 × Lifted 1 × Lifted 1)
    (original : (leftTurn, rightTurn, targetTurn) = turns) :
    HEq (withTurns reading turns original) reading := by
  cases original
  rfl

/-- Lifted-index transport preserves the same stored signed integer. -/
private theorem withTurns_value
    (reading : BranchProductReading leftBranch rightBranch targetBranch leftTurn rightTurn productTurn targetTurn
      period baseCount leftCount rightCount targetCount)
    (turns : Lifted 1 × Lifted 1 × Lifted 1)
    (original : (leftTurn, rightTurn, targetTurn) = turns) :
    (withTurns reading turns original).1.value = reading.1.value := by
  cases original
  rfl

/-- Adopt three completed geometric branches in the same original logarithm product reading.

The original scans, initial lifts, actual final lifts and retained lifted
product remain owners. Their full branch readbacks derive the index
equalities; the existing discrepancy comparison, period and zero-law tuple
are transported without reconstructing any lift, product or controller.
The winding equations include each original initial winding and the same
independently computed crossing sum.
-/
def ofBranches
    (reading : BranchProductReading leftBranch rightBranch targetBranch leftTurn rightTurn productTurn targetTurn
      period baseCount leftCount rightCount targetCount)
    {leftEdge rightEdge targetEdge : PolynomialEdge}
    (leftScan : Turn.Path.Winding.Comparison leftEdge 1)
    (rightScan : Turn.Path.Winding.Comparison rightEdge 1)
    (targetScan : Turn.Path.Winding.Comparison targetEdge 1)
    {leftInitial rightInitial targetInitial : Lifted 1}
    (left : Branch leftScan.traversal leftInitial)
    (right : Branch rightScan.traversal rightInitial)
    (target : Branch targetScan.traversal targetInitial)
    (leftDirection : leftTurn.direction = leftScan.traversal.terminal.direction)
    (rightDirection : rightTurn.direction = rightScan.traversal.terminal.direction)
    (targetDirection : targetTurn.direction = targetScan.traversal.terminal.direction)
    (leftWinding : leftTurn.winding = leftInitial.winding + leftScan.traversal.crossings)
    (rightWinding : rightTurn.winding = rightInitial.winding + rightScan.traversal.crossings)
    (targetWinding : targetTurn.winding = targetInitial.winding + targetScan.traversal.crossings) :
    BranchProductReading leftBranch rightBranch targetBranch left.final right.final productTurn target.final
      period baseCount leftCount rightCount targetCount :=
  withTurns reading (left.final, right.final, target.final)
    (congrArg₂ Prod.mk (branch_final_original leftScan left leftTurn leftDirection leftWinding)
      (congrArg₂ Prod.mk (branch_final_original rightScan right rightTurn rightDirection rightWinding)
        (branch_final_original targetScan target targetTurn targetDirection targetWinding)))

/-- Branch adoption preserves the complete original product certificate and comparison tuple. -/
theorem ofBranches_original
    (reading : BranchProductReading leftBranch rightBranch targetBranch leftTurn rightTurn productTurn targetTurn
      period baseCount leftCount rightCount targetCount)
    {leftEdge rightEdge targetEdge : PolynomialEdge}
    (leftScan : Turn.Path.Winding.Comparison leftEdge 1)
    (rightScan : Turn.Path.Winding.Comparison rightEdge 1)
    (targetScan : Turn.Path.Winding.Comparison targetEdge 1)
    {leftInitial rightInitial targetInitial : Lifted 1}
    (left : Branch leftScan.traversal leftInitial)
    (right : Branch rightScan.traversal rightInitial)
    (target : Branch targetScan.traversal targetInitial)
    (leftDirection : leftTurn.direction = leftScan.traversal.terminal.direction)
    (rightDirection : rightTurn.direction = rightScan.traversal.terminal.direction)
    (targetDirection : targetTurn.direction = targetScan.traversal.terminal.direction)
    (leftWinding : leftTurn.winding = leftInitial.winding + leftScan.traversal.crossings)
    (rightWinding : rightTurn.winding = rightInitial.winding + rightScan.traversal.crossings)
    (targetWinding : targetTurn.winding = targetInitial.winding + targetScan.traversal.crossings) :
    HEq (ofBranches reading leftScan rightScan targetScan left right target
      leftDirection rightDirection targetDirection leftWinding rightWinding targetWinding) reading :=
  withTurns_original reading (left.final, right.final, target.final)
    (congrArg₂ Prod.mk (branch_final_original leftScan left leftTurn leftDirection leftWinding)
      (congrArg₂ Prod.mk (branch_final_original rightScan right rightTurn rightDirection rightWinding)
        (branch_final_original targetScan target targetTurn targetDirection targetWinding)))

/-- The three actual branches retain the same computed product correction and its sign. -/
theorem ofBranches_value
    (reading : BranchProductReading leftBranch rightBranch targetBranch leftTurn rightTurn productTurn targetTurn
      period baseCount leftCount rightCount targetCount)
    {leftEdge rightEdge targetEdge : PolynomialEdge}
    (leftScan : Turn.Path.Winding.Comparison leftEdge 1)
    (rightScan : Turn.Path.Winding.Comparison rightEdge 1)
    (targetScan : Turn.Path.Winding.Comparison targetEdge 1)
    {leftInitial rightInitial targetInitial : Lifted 1}
    (left : Branch leftScan.traversal leftInitial)
    (right : Branch rightScan.traversal rightInitial)
    (target : Branch targetScan.traversal targetInitial)
    (leftDirection : leftTurn.direction = leftScan.traversal.terminal.direction)
    (rightDirection : rightTurn.direction = rightScan.traversal.terminal.direction)
    (targetDirection : targetTurn.direction = targetScan.traversal.terminal.direction)
    (leftWinding : leftTurn.winding = leftInitial.winding + leftScan.traversal.crossings)
    (rightWinding : rightTurn.winding = rightInitial.winding + rightScan.traversal.crossings)
    (targetWinding : targetTurn.winding = targetInitial.winding + targetScan.traversal.crossings) :
    (ofBranches reading leftScan rightScan targetScan left right target
      leftDirection rightDirection targetDirection leftWinding rightWinding targetWinding).1.value = reading.1.value :=
  withTurns_value reading (left.final, right.final, target.final)
    (congrArg₂ Prod.mk (branch_final_original leftScan left leftTurn leftDirection leftWinding)
      (congrArg₂ Prod.mk (branch_final_original rightScan right rightTurn rightDirection rightWinding)
        (branch_final_original targetScan target targetTurn targetDirection targetWinding)))

end BranchProductReading

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Product

end
