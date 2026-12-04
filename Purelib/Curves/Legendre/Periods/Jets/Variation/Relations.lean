module

public import Purelib.Curves.Legendre.Periods.Jets.Connection
public import Purelib.Curves.Legendre.Periods.Jets.PicardFuchs
import Purelib.Curves.Legendre.Periods.Jets.Basic
import Purelib.Curves.Legendre.Paths
import Purelib.Curves.Legendre.PicardFuchs.Clearance
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Integration.Program.Gaussian.Approximation
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

/-! # Finite quotient errors in the original connection and scalar relation

The source and target are given complete jets on their own Frames. Their
model indices remain independent. The displayed right sides retain the
actual first and second quotient errors; the remaining geometric term is
derived from the source's original admitted relation cells.
-/

public section

namespace Purelib.Curves.Legendre.Periods.Jets

open Purelib
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Curves.Legendre.PicardFuchs.Clearance (ParameterClearance)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Basic (SynchronizedPeriodJet)

namespace Connection

/-- The actual value quotient error controls its fraction-free connection defect.

The original source relation contributes its certified quarter-radius
at the source index. The target value is read at its independent model
index and original shifted Frame. Both numerator coordinates retain
their original value and first-derivative programmes.
-/
theorem quotient_residual_le {parameter : Canonical} {frame : Paths.Frame parameter}
    (source : SynchronizedPeriodJet frame) (increment : Canonical)
    {targetFrame : Paths.Frame (parameter + increment)} (target : SynchronizedPeriodJet targetFrame)
    (coordinate : Fin 2) (sourceIndex targetIndex : Nat) :
    let quotient :=
      (((target.value coordinate).integral.model targetIndex).integralSample -
        ((source.value coordinate).integral.model sourceIndex).integralSample) / increment
    Norm.Basic.normSq
      (ParameterClearance.connectionDenominator parameter * quotient -
        (connectionActionGeometric source coordinate).sample sourceIndex) ≤
      2 * (Norm.Basic.normSq (ParameterClearance.connectionDenominator parameter) *
        Norm.Basic.normSq
          (quotient - ((source.first coordinate).integral.model sourceIndex).integralSample) +
        quarterRadius 1 sourceIndex) := by
  let quotient :=
    (((target.value coordinate).integral.model targetIndex).integralSample -
      ((source.value coordinate).integral.model sourceIndex).integralSample) / increment
  let slope := ((source.first coordinate).integral.model sourceIndex).integralSample
  let denominator := ParameterClearance.connectionDenominator parameter
  let remainder := (connectionResidualGeometric source coordinate).sample sourceIndex
  have remainderEq : remainder = denominator * slope -
      (connectionActionGeometric source coordinate).sample sourceIndex := by
    dsimp only [remainder, denominator, slope, connectionResidualGeometric, connectionScaledFirstGeometric]
    rewrite [GeometricApproximation.sub_sample, GeometricApproximation.mul_sample,
      GeometricApproximation.exact_sample, RefinementProgram.geometric_sample]
    rfl
  have remainderPaid : Norm.Basic.normSq remainder ≤ quarterRadius 1 sourceIndex :=
    connectionResidual_error_le source coordinate sourceIndex
  have split : denominator * quotient - (connectionActionGeometric source coordinate).sample sourceIndex =
      denominator * (quotient - slope) + remainder := by
    rewrite [remainderEq]
    ring1
  have product : Norm.Basic.normSq (denominator * (quotient - slope)) =
      Norm.Basic.normSq denominator * Norm.Basic.normSq (quotient - slope) :=
    Norm.Basic.normSq_mul denominator (quotient - slope)
  have sumPaid : Norm.Basic.normSq (denominator * (quotient - slope)) + Norm.Basic.normSq remainder ≤
      Norm.Basic.normSq denominator * Norm.Basic.normSq (quotient - slope) + quarterRadius 1 sourceIndex :=
    (Order.Arithmetic.add_le_add_direct
      (Order.Basic.le_refl (Norm.Basic.normSq (denominator * (quotient - slope)))) remainderPaid).trans_eq
        (congrArg (fun value : Rational => value + quarterRadius 1 sourceIndex) product)
  have total := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct sumPaid
    (show (0 : Rational) ≤ 2 by decide +kernel)
  exact (congrArg Norm.Basic.normSq split).trans_le
    ((Norm.Bounds.normSq_add_le_two (denominator * (quotient - slope)) remainder).trans total)

end Connection

namespace PicardFuchs

/-- The two actual quotient errors control the fraction-free scalar Picard--Fuchs defect.

The target first channel stays its original supplied programme; it is not
replaced by a derivative of a canonical period. The source's original
scalar-relation certificate pays the remaining quarter-radius at the
source index, independently of the target's stage.
-/
theorem quotient_residual_le {parameter : Canonical} {frame : Paths.Frame parameter}
    (source : SynchronizedPeriodJet frame) (increment : Canonical)
    {targetFrame : Paths.Frame (parameter + increment)} (target : SynchronizedPeriodJet targetFrame)
    (sourceIndex targetIndex : Nat) :
    let firstQuotient :=
      (((target.value 0).integral.model targetIndex).integralSample -
        ((source.value 0).integral.model sourceIndex).integralSample) / increment
    let secondQuotient :=
      (((target.first 0).integral.model targetIndex).integralSample -
        ((source.first 0).integral.model sourceIndex).integralSample) / increment
    Norm.Basic.normSq
      ((4 * parameter * (1 - parameter)) * secondQuotient +
        (4 * (1 - 2 * parameter)) * firstQuotient -
        ((source.value 0).integral.model sourceIndex).integralSample) ≤
      2 * (2 *
        (Norm.Basic.normSq (4 * parameter * (1 - parameter)) *
          Norm.Basic.normSq
            (secondQuotient - ((source.second 0).integral.model sourceIndex).integralSample) +
        Norm.Basic.normSq (4 * (1 - 2 * parameter)) *
          Norm.Basic.normSq
            (firstQuotient - ((source.first 0).integral.model sourceIndex).integralSample)) +
        quarterRadius 1 sourceIndex) := by
  let firstQuotient :=
    (((target.value 0).integral.model targetIndex).integralSample -
      ((source.value 0).integral.model sourceIndex).integralSample) / increment
  let secondQuotient :=
    (((target.first 0).integral.model targetIndex).integralSample -
      ((source.first 0).integral.model sourceIndex).integralSample) / increment
  let value := ((source.value 0).integral.model sourceIndex).integralSample
  let first := ((source.first 0).integral.model sourceIndex).integralSample
  let second := ((source.second 0).integral.model sourceIndex).integralSample
  let secondCoefficient := 4 * parameter * (1 - parameter)
  let firstCoefficient := 4 * (1 - 2 * parameter)
  let secondError := secondQuotient - second
  let firstError := firstQuotient - first
  let difference := secondCoefficient * secondError + firstCoefficient * firstError
  let remainder := (picardFuchsResidualGeometric source).sample sourceIndex
  have remainderEq : remainder = secondCoefficient * second + firstCoefficient * first - value := by
    dsimp only [remainder, secondCoefficient, firstCoefficient, second, first, value,
      picardFuchsResidualGeometric, picardFuchsSecondGeometric, picardFuchsFirstGeometric]
    rewrite [GeometricApproximation.sub_sample, GeometricApproximation.add_sample,
      GeometricApproximation.mul_sample, GeometricApproximation.exact_sample,
      RefinementProgram.geometric_sample, GeometricApproximation.mul_sample,
      GeometricApproximation.exact_sample, RefinementProgram.geometric_sample,
      RefinementProgram.geometric_sample]
    rfl
  have remainderPaid : Norm.Basic.normSq remainder ≤ quarterRadius 1 sourceIndex :=
    picardFuchsResidual_error_le source sourceIndex
  have split : secondCoefficient * secondQuotient + firstCoefficient * firstQuotient - value =
      difference + remainder := by
    rewrite [remainderEq]
    dsimp only [difference, secondError, firstError]
    ring1
  have differencePaid : Norm.Basic.normSq difference ≤
      2 * (Norm.Basic.normSq secondCoefficient * Norm.Basic.normSq secondError +
        Norm.Basic.normSq firstCoefficient * Norm.Basic.normSq firstError) :=
    (Norm.Bounds.normSq_add_le_two (secondCoefficient * secondError) (firstCoefficient * firstError)).trans_eq
      (congrArg₂ (fun left right : Rational => 2 * (left + right))
        (Norm.Basic.normSq_mul secondCoefficient secondError)
        (Norm.Basic.normSq_mul firstCoefficient firstError))
  have total := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Order.Arithmetic.add_le_add_direct differencePaid remainderPaid)
    (show (0 : Rational) ≤ 2 by decide +kernel)
  exact (congrArg Norm.Basic.normSq split).trans_le
    ((Norm.Bounds.normSq_add_le_two difference remainder).trans total)

end PicardFuchs

end Purelib.Curves.Legendre.Periods.Jets

end
