module

public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope.Pullback
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope.Pullback.Observation
import Purelib.Curves.Superelliptic.Differentials.BranchCharts.Pullback.Chord
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Primitive
import Purelib.Integration.Polynomial.Gaussian.Pullback.Signed.Subinterval
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Tactic.Ring

/-! # The measured subinterval of a fixed branch primitive and its original ordinary model -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap.FixedSlopeSupport

open Purelib.Data
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_symm)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Integration.Polynomial.Gaussian.Cell.Primitive (signed_pullback_increment_le_of_step_bounds)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseEvalNormBound denseLipschitzBound)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor (denseTaylorRemainderBound)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Polynomial.Power.Gaussian (rootPolynomial)
open Purelib.Riemann.Normalization
open Curve.RowPolynomials.BoundaryPrimitive (ReciprocalObservation)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {original : Neighborhoods curve}
  {index : Fin curve.polynomial.natDegree} {source : Cap original index}
  {higher : 1 < curve.polynomial.natDegree} {coefficients : GaussianVector curve.differentialDimension}

set_option cleanup.letToHave false in
/-- Pay one signed subinterval from the same held branch and ordinary primitive observations.

The starting reciprocal observation supplies the coefficient comparison
at the native ordinary stop. The two independent base payments supply the
reversed chord. The actual source and native target widths control the
quadratic and quartic terms, and the endpoint observations pay the absolute
term. Both numerical models are the original supplied finite primitives.
-/
public theorem signed_paid_increment_le_of_step (support : FixedSlopeSupport source higher)
    (rows : curve.RowPolynomials coefficients) {input ordinaryStream : GeometricApproximation}
    {inputStage : Nat} {last : Canonical}
    (firstInside : support.cap.box.Contains (input.sample inputStage))
    (lastInside : support.cap.box.Contains last)
    {firstCoordinateInside : (support.cap.neighborhoods.box index).Contains (input.sample inputStage)}
    {lastCoordinateInside : (support.cap.neighborhoods.box index).Contains last}
    (firstCoordinate : Coordinate support.cap.neighborhoods index (input.sample inputStage) firstCoordinateInside)
    (lastCoordinate : Coordinate support.cap.neighborhoods index last lastCoordinateInside)
    (firstNonzero : input.sample inputStage ≠ 0)
    (inverseDepth reciprocalDepth firstStage lastStage : Nat)
    (firstStagePaid : quarterRadius 1 firstStage ≤ support.anchor.targetBudget)
    (capPrimitive : DensePrimitive
      (rows.polynomialDensity support.anchor source.neighborhoods.sheetsPositive inverseDepth reciprocalDepth)
      support.cap.box)
    {ordinaryBox : Box} {ordinaryModel : InverseRootPolynomial.Model curve.polynomial ordinaryBox degree}
    {originalInverse : Canonical} {inverseRead : originalInverse = InverseRootPolynomial.Power.inverse degree}
    {ordinaryDepth : Nat} (ordinary : rows.MixedPrimitive ordinaryModel originalInverse inverseRead ordinaryDepth)
    {hostStart hostStop : Canonical}
    (hostStartInside : ordinaryBox.Contains hostStart) (hostStopInside : ordinaryBox.Contains hostStop)
    (ambient : Box) (baseInside : ambient.Contains (firstCoordinate.paidReading firstStage))
    (hostInside : ambient.Contains hostStop)
    {ordinaryLower tolerance reciprocalTarget : Rational} {capSeed ordinarySeed : Nat}
    (observation : ReciprocalObservation input ordinaryStream (ordinary.model.value.eval hostStop)
      ordinaryLower tolerance capSeed ordinarySeed reciprocalTarget)
    (afterReciprocal : observation.1.leftIndex ≤ inputStage)
    {firstError lastError widthScale targetScale step : Rational}
    (firstPaid : normSq (firstCoordinate.paidReading firstStage - hostStop) ≤ firstError)
    (lastPaid : normSq (lastCoordinate.paidReading lastStage - hostStart) ≤ lastError)
    (capSpan : normSq (last - input.sample inputStage) ≤ (widthScale * step) ^ 2)
    (hostSpan : normSq (hostStart - hostStop) ≤ targetScale * step ^ 2) :
    let chart := support.cap.neighborhoods
    let margin := (chart.separation higher).margin
    let inverseFactor := 16 * (chart.inverseNeighborhood higher index).remainder / margin ^ 3
    let power := rootPolynomial 0 ⟨degree.value, chart.sheetsPositive⟩
    let lipschitz := denseLipschitzBound power (chart.box index)
    let taylor := denseTaylorRemainderBound power (chart.box index)
    let sourceScale := widthScale ^ 2
    let chordQuartic := 2 * (128 * inverseFactor * lipschitz ^ 2 + 2 * taylor / margin) * sourceScale ^ 2
    let residual := quarterRadius 1 lastStage + quarterRadius 1 firstStage
    let chordResidual := 2 * (128 * inverseFactor * residual ^ 2 + 8 * residual / margin) +
      4 * (firstError + lastError)
    let widthError := rows.polynomialDensityError support.anchor support.cap.box inverseDepth reciprocalDepth firstStage
    let coefficientBound := ordinaryTangentCoefficientError rows ambient observation.2.2.val firstError
      (2 * (tolerance + reciprocalTarget)) (firstCoordinate.paidSlope.sample firstStage)
    let targetBound := denseEvalNormBound ordinary.polynomial ordinaryBox
    normSq ((capPrimitive.value.eval last - capPrimitive.value.eval (input.sample inputStage)) +
      (ordinary.primitive.value.eval hostStop - ordinary.primitive.value.eval hostStart)) ≤
      (4 * (widthError + coefficientBound) * sourceScale) * step ^ 2 +
        (4 * capPrimitive.remainderBound * sourceScale ^ 2 + 8 * ordinary.primitive.remainderBound * targetScale ^ 2 +
          8 * targetBound * chordQuartic) * (step ^ 2) ^ 2 + 8 * targetBound * chordResidual := by
  intro chart margin inverseFactor power lipschitz taylor sourceScale chordQuartic residual chordResidual
    widthError coefficientBound targetBound
  let point := input.sample inputStage
  let slope := firstCoordinate.paidSlope.sample firstStage
  let base := firstCoordinate.paidReading firstStage
  let reading := sumFin (fun row => (rows.val row).eval base * point⁻¹ ^ (row.val + 1)) * slope
  have density := support.density_error_le_reciprocal_mul_slope rows firstInside firstCoordinate firstNonzero
    inverseDepth reciprocalDepth firstStage firstStagePaid
  have densityPaid : normSq (reading -
      (rows.polynomialDensity support.anchor source.neighborhoods.sheetsPositive inverseDepth reciprocalDepth).eval
        point) ≤ widthError := (normSq_sub_symm _ _).trans_le density
  have coefficient : normSq (reading - ordinary.polynomial.eval hostStop * slope) ≤ coefficientBound :=
    ordinary_tangentCoefficient_gap_le_of_observation rows firstCoordinate firstStage
      ordinary.model.value ordinary.polynomial ordinary.polynomial_eq ambient hostStop hostInside baseInside
      observation afterReciprocal firstError firstPaid
  have reversed := firstCoordinate.paid_reverse_chord_le_of_span higher lastCoordinate firstStage lastStage
    capSpan firstPaid lastPaid
  have chord : normSq (hostStart - hostStop - slope * (last - point)) ≤
      chordQuartic * (step ^ 2) ^ 2 + chordResidual :=
    reversed.trans_eq (by dsimp only [chordQuartic, chordResidual, sourceScale]; ring1)
  have movement : normSq (last - point) ≤ sourceScale * step ^ 2 :=
    capSpan.trans_eq (by dsimp only [sourceScale]; ring1)
  exact signed_pullback_increment_le_of_step_bounds capPrimitive ordinary.primitive firstInside lastInside
    hostStartInside hostStopInside densityPaid coefficient chord movement hostSpan

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap.FixedSlopeSupport
