module

public import Purelib.RootIsolation.Track.Inverse.Target
public import Purelib.Polynomial.Power.Gaussian.Jet
public import Purelib.Calculus.Jet.Progressive.Quadratic.Trace.Exact
public import Purelib.Calculus.Jet.Progressive.Quadratic.Trace.Automatic.Arithmetic
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
public import Purelib.Approximation.Gaussian.Sequence.Name.Exact
public import Purelib.Calculus.Jet.Progressive.Quadratic.Trace.Factor
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction
open Purelib.Polynomial.Dense.Gaussian

/-!
# Progressive positive-power coordinates of original inverse branches

The original small source occurrence and its retained inverse programs supply
the outer target-increment jet. The original positive power supplies the
inner exact polynomial jet. Literal composition therefore retains the actual
coordinate increment and the same original inverse base, output and slope.
-/

public section

namespace Purelib.RootIsolation.Track.Inverse.Neighborhood

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Calculus.Jet.Progressive.Quadratic
open Purelib.RootIsolation.Owner.Local.Fibre.Neighborhood
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}
  {track : Basic.WindingOneTrack polynomial ambient}
  {separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate polynomial ambient}

/-- Two displayed coordinates in the same original positive-power box have increment quadrance at most one. -/
theorem power_increment_unit (neighborhood : Neighborhood track separation)
    {first second : Basic.Canonical} (firstInside : neighborhood.fibre.powerBox.Contains first)
    (secondInside : neighborhood.fibre.powerBox.Contains second) :
    Basic.Canonical.normSq (first - second) ≤ 1 := by
  have radiusPositive := Fraction.Order.Field.div_pos_direct neighborhood.fibre.radius_positive
    (show (0 : Fraction.Rational) < 2 by decide)
  have radiusSmall : neighborhood.fibre.radius / 2 ≤ 1 / 8 :=
    (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct neighborhood.fibre.radius_quarter
      (Fraction.Order.Field.inv_pos_direct (show (0 : Fraction.Rational) < 2 by decide)).le).trans_eq (by decide)
  have squared := Order.Arithmetic.pow_le_pow_direct radiusPositive.le radiusSmall 2
  have diagonal : neighborhood.fibre.powerBox.diagonalSq ≤ 1 := by
    rw [Owner.Local.Fibre.Neighborhood.powerBox, Box.Square.Centered.BoxTransport.centeredBox_diagonalSq]
    exact (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct squared
      (show (0 : Fraction.Rational) ≤ 8 by decide)).trans (by decide)
  rw [← Gaussian.Norm.Basic.normSq_eq_canonical (first - second)]
  exact (neighborhood.fibre.powerBox.normSq_sub_le_diagonalSq firstInside secondInside).trans diagonal

variable {neighborhood : Neighborhood track separation} {degree : Nat.Positive.RootDegree}
  {firstPoint secondPoint : Basic.Canonical}
  {firstInside : neighborhood.fibre.powerBox.Contains firstPoint}
  {secondInside : neighborhood.fibre.powerBox.Contains secondPoint}

/-- A point-independent quadratic factor for the positive-power inverse on its original coordinate box.

The original power Taylor coefficient and derivative Horner bound control
the inner jet. The original source derivative margin and target-inverse
factor control the outer jet; their compositional bound is uniform in both
displayed coordinate points and every retained sample index.
-/
@[expose] def powerFactor (neighborhood : Neighborhood track separation) (degree : Nat.Positive.RootDegree) :
    Fraction.Rational :=
  let coefficient := Bounds.Box.Taylor.denseTaylorRemainderBound
    (Power.Gaussian.rootPolynomial 0 degree) neighborhood.fibre.powerBox
  let slopeBound := Bounds.Box.denseEvalNormMajorant
    (Dense.Gaussian.GCD.derivative (Power.Gaussian.rootPolynomial 0 degree)) neighborhood.fibre.powerBox
  2 * (separation.margin⁻¹ * coefficient + neighborhood.targetFactor * (2 * (slopeBound + coefficient)) ^ 2)

/-- A point-independent derivative-quadrance bound for the positive-power inverse on its original coordinate box. -/
@[expose] def powerSlopeBound (neighborhood : Neighborhood track separation) (degree : Nat.Positive.RootDegree) :
    Fraction.Rational :=
  Bounds.Box.denseEvalNormMajorant
    (Dense.Gaussian.GCD.derivative (Power.Gaussian.rootPolynomial 0 degree)) neighborhood.fibre.powerBox *
      separation.margin⁻¹

set_option genInjectivity false in
/-- A retained positive-power jet belonging to two original inverse coordinates.

The coefficient is the Taylor bound on the original displayed power box.
The outer target jet retains the two original coordinate programs as indices,
so certificate construction and name comparisons consume their same caches.
-/
structure PowerJet
    (first : Coordinate neighborhood.fibre (firstPoint ^ degree.value)
      (neighborhood.fibre.power_inside degree firstPoint firstInside))
    (second : Coordinate neighborhood.fibre (secondPoint ^ degree.value)
      (neighborhood.fibre.power_inside degree secondPoint secondInside)) where
  /-- The cached Taylor coefficient of the original positive power. -/
  coefficient : Fraction.Rational
  /-- The retained coefficient is the original power-box Taylor bound. -/
  coefficient_eq : coefficient = Bounds.Box.Taylor.denseTaylorRemainderBound
    (Power.Gaussian.rootPolynomial 0 degree) neighborhood.fibre.powerBox
  /-- The target-increment jet consumes the same original inverse coordinates. -/
  outer : TargetJet first second

constructive_injectivity PowerJet

namespace PowerJet

/-- Prepare a retained power jet from the two original inverse coordinate caches. -/
@[expose] def ofCoordinates
    (first : Coordinate neighborhood.fibre (firstPoint ^ degree.value)
      (neighborhood.fibre.power_inside degree firstPoint firstInside))
    (second : Coordinate neighborhood.fibre (secondPoint ^ degree.value)
      (neighborhood.fibre.power_inside degree secondPoint secondInside)) :
    PowerJet (firstInside := firstInside) (secondInside := secondInside) first second where
  coefficient := Bounds.Box.Taylor.denseTaylorRemainderBound
    (Power.Gaussian.rootPolynomial 0 degree) neighborhood.fibre.powerBox
  coefficient_eq := rfl
  outer := TargetJet.ofCoordinates first second

variable {first : Coordinate neighborhood.fibre (firstPoint ^ degree.value)
    (neighborhood.fibre.power_inside degree firstPoint firstInside)}
  {second : Coordinate neighborhood.fibre (secondPoint ^ degree.value)
    (neighborhood.fibre.power_inside degree secondPoint secondInside)}

/-- Compose an exact positive-power jet with the same retained target-increment inverse jet.

The two inverse coordinates are indexed by the original source neighborhood,
the displayed powers and their original target-inclusion evidence. The stored
outer jet retains those same programs. The power coefficient is computed once,
and every progressive certificate uses the exact displayed coordinate increment.
-/
@[expose] def trace (jet : PowerJet (firstInside := firstInside) (secondInside := secondInside) first second) :
    Trace (fun _ => firstPoint - secondPoint) :=
  let innerCertificate := Power.Gaussian.quadraticJet degree neighborhood.fibre.powerBox
    jet.coefficient jet.coefficient_eq firstPoint secondPoint firstInside secondInside
  let inner := Trace.exact innerCertificate
  Trace.Automatic.Arithmetic.composeAutomatic inner jet.outer.trace
    (fun _ => neighborhood.power_increment_unit firstInside secondInside)

/-- A power-jet output agrees with the same original first inverse coordinate. -/
@[expose] def trace_output_equivalent
    (jet : PowerJet (firstInside := firstInside) (secondInside := secondInside) first second) :
    NamedEquivalent jet.trace.outputApproximation.toNamed first.value.name :=
  (Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq jet.trace.outputApproximation
      jet.outer.trace.outputApproximation (by intro index; rfl))).trans jet.outer.trace_output_equivalent

/-- A power-jet base agrees with the same original second inverse coordinate. -/
@[expose] def trace_base_equivalent
    (jet : PowerJet (firstInside := firstInside) (secondInside := secondInside) first second) :
    NamedEquivalent jet.trace.baseApproximation.toNamed second.value.name :=
  (Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq jet.trace.baseApproximation
      jet.outer.trace.baseApproximation (by intro index; rfl))).trans jet.outer.trace_base_equivalent

/-- A power-jet slope agrees with the actual monomial derivative times the same original inverse derivative.

The finite slope samples are the pointwise product of the exact monomial
derivative and the original target-jet slope samples. The retained reciprocal
comparison identifies the latter with the same prepared source derivative.
-/
@[expose] def trace_slope_equivalent
    (jet : PowerJet (firstInside := firstInside) (secondInside := secondInside) first second) :
    NamedEquivalent jet.trace.slopeApproximation.toNamed
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        ((degree.value : Basic.Canonical) * secondPoint ^ (degree.value - 1)))
        second.inverseDerivative).name := by
  let scalar := (degree.value : Basic.Canonical) * secondPoint ^ (degree.value - 1)
  let constant := Sequence.Constant.constantApproximation scalar
  let originalSlope := jet.outer.trace.slopeApproximation
  let sampledScalar := CoherentNamed.ofApproximation constant
  let exactScalar := CoherentNamed.Coherence.exact scalar
  let sampledSlope := CoherentNamed.ofApproximation originalSlope
  have pointwise : NamedEquivalent (CoherentNamed.mul sampledScalar sampledSlope).name
      jet.trace.slopeApproximation.toNamed :=
    Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise constant originalSlope
      jet.trace.slopeApproximation (by
        intro stage
        change (Dense.Gaussian.GCD.derivative (Power.Gaussian.rootPolynomial 0 degree)).eval secondPoint *
          (jet.outer.trace.certificate stage).slope = scalar * (jet.outer.trace.certificate stage).slope
        rw [Power.Gaussian.derivative_eval])
  exact pointwise.symm.trans
    (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects sampledScalar exactScalar
      sampledSlope second.inverseDerivative (Sequence.Name.Exact.exact_toConstantNamed scalar).symm
        jet.outer.trace_slope_equivalent)

/-- Every positive-power inverse slope is bounded by the same original coordinate-box derivative bound. -/
theorem slope_bound (jet : PowerJet (firstInside := firstInside) (secondInside := secondInside) first second)
    (stage : Nat) :
    Basic.Canonical.normSq (jet.trace.certificate stage).slope ≤ neighborhood.powerSlopeBound degree := by
  let derivative := Dense.Gaussian.GCD.derivative (Power.Gaussian.rootPolynomial 0 degree)
  let bound := Bounds.Box.denseEvalNormMajorant derivative neighborhood.fibre.powerBox
  have inner : Basic.Canonical.normSq (derivative.eval secondPoint) ≤ bound :=
    (Gaussian.Norm.Basic.normSq_eq_canonical (derivative.eval secondPoint)).symm.trans_le
      (Bounds.Box.normSq_eval_le_denseEvalNormMajorant derivative secondInside)
  change Basic.Canonical.normSq
    (derivative.eval secondPoint * (jet.outer.trace.certificate stage).slope) ≤ bound * separation.margin⁻¹
  rw [Basic.Canonical.normSq_mul]
  exact (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct inner
    (Basic.Canonical.normSq_nonneg (jet.outer.trace.certificate stage).slope)).trans
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (jet.outer.slope_bound stage)
      (Bounds.Box.denseEvalNormMajorant_pos derivative neighborhood.fibre.powerBox).le)

/-- The retained coefficients compute one quadratic factor for all original power-jet samples. -/
@[expose] def uniformFactor
    (jet : PowerJet (firstInside := firstInside) (secondInside := secondInside) first second) : Fraction.Rational :=
  let slopeBound := Bounds.Box.denseEvalNormMajorant
    (Dense.Gaussian.GCD.derivative (Power.Gaussian.rootPolynomial 0 degree)) neighborhood.fibre.powerBox
  2 * (separation.margin⁻¹ * jet.coefficient + jet.outer.factor * (2 * (slopeBound + jet.coefficient)) ^ 2)

/-- The cached power-jet factor is the same point-independent original-box factor. -/
theorem uniformFactor_eq
    (jet : PowerJet (firstInside := firstInside) (secondInside := secondInside) first second) :
    jet.uniformFactor = neighborhood.powerFactor degree := by
  unfold uniformFactor powerFactor
  rw [jet.coefficient_eq, jet.outer.factor_eq]

/-- Every composed sample factor is bounded by the same retained power-jet uniform factor. -/
theorem trace_factor_le_uniformFactor
    (jet : PowerJet (firstInside := firstInside) (secondInside := secondInside) first second) (stage : Nat) :
    (jet.trace.certificate stage).factor ≤ jet.uniformFactor := by
  let inner := Power.Gaussian.quadraticJet degree neighborhood.fibre.powerBox jet.coefficient jet.coefficient_eq
    firstPoint secondPoint firstInside secondInside
  let slopeBound := Bounds.Box.denseEvalNormMajorant
    (Dense.Gaussian.GCD.derivative (Power.Gaussian.rootPolynomial 0 degree)) neighborhood.fibre.powerBox
  have outerSlope := jet.outer.slope_bound stage
  have innerSlope : Basic.Canonical.normSq inner.slope ≤ slopeBound := by
    exact (Gaussian.Norm.Basic.normSq_eq_canonical inner.slope).symm.trans_le
      (Bounds.Box.normSq_eval_le_denseEvalNormMajorant
        (Dense.Gaussian.GCD.derivative (Power.Gaussian.rootPolynomial 0 degree)) secondInside)
  have sensitivity : inner.sensitivity ≤ 2 * (slopeBound + jet.coefficient) :=
    Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.add_le_add_direct innerSlope (Fraction.Order.Basic.le_refl jet.coefficient))
      (show (0 : Fraction.Rational) ≤ 2 by decide)
  have squared := Order.Arithmetic.pow_le_pow_direct inner.sensitivity_nonneg sensitivity 2
  have firstBound := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct outerSlope inner.factor_nonneg
  have secondBound := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct squared jet.outer.factor_nonnegative
  change 2 * (Basic.Canonical.normSq (jet.outer.certificate stage).slope * jet.coefficient +
    (jet.outer.certificate stage).factor * inner.sensitivity ^ 2) ≤
    2 * (separation.margin⁻¹ * jet.coefficient + jet.outer.factor * (2 * (slopeBound + jet.coefficient)) ^ 2)
  rw [jet.outer.factor_used stage]
  exact Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Order.Arithmetic.add_le_add_direct firstBound secondBound) (by decide)

/-- Use one cached uniform factor while retaining all original power-jet samples and channels. -/
@[expose] def uniformTrace
    (jet : PowerJet (firstInside := firstInside) (secondInside := secondInside) first second) :
    Trace (fun _ => firstPoint - secondPoint) :=
  let factor := jet.uniformFactor
  jet.trace.withFactor factor jet.trace_factor_le_uniformFactor

/-- Every uniform power-trace certificate consumes the same cached point-independent factor. -/
theorem uniformTrace_factor
    (jet : PowerJet (firstInside := firstInside) (secondInside := secondInside) first second) (stage : Nat) :
    (jet.uniformTrace.certificate stage).factor = jet.uniformFactor := rfl

end PowerJet

end Purelib.RootIsolation.Track.Inverse.Neighborhood
