module

public import Purelib.RootIsolation.Track.Inverse.Samples
public import Purelib.RootIsolation.Track.Derivative.Samples
public import Purelib.Approximation.Gaussian.Geometric.Tail
public import Purelib.Approximation.Gaussian.Sequence.Geometric.Channel.Approximation
public import Purelib.Approximation.Gaussian.Sequence.Geometric.Channel.Arithmetic
public import Purelib.Approximation.Gaussian.Sequence.Geometric.Channel.Reciprocal
public import Purelib.Calculus.Jet.Progressive.Quadratic.Trace.Transport.Channel
public import Purelib.Calculus.Jet.Progressive.Quadratic.Trace.Projection
public import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Data.Gaussian.Field
import Purelib.Approximation.Gaussian.Sequence.Name.Exact
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Rational

/-!
# Progressive inverse jets from original retained coordinate samples

The original small branch occurrence supplies the Taylor coefficient and
derivative margin. Its two retained inverse coordinates supply every sample.
The base stream pays its computed derivative floor, and the five synchronized
quadratic channels have automatic geometric transport and finite requests.
-/

public section

namespace Purelib.RootIsolation.Track.Inverse.Neighborhood

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.RootIsolation.Owner.Local.Fibre.Neighborhood
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Sequence.Geometric
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Riemann.RootContinuation
open Purelib.Calculus.Jet.Progressive.Quadratic

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}
  {track : Basic.WindingOneTrack polynomial ambient}
  {separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate polynomial ambient}
  {neighborhood : Neighborhood track separation}
  {firstTarget secondTarget : Gaussian.Basic.Canonical}
  {firstInside : neighborhood.fibre.box.Contains firstTarget}
  {secondInside : neighborhood.fibre.box.Contains secondTarget}

/-- The actual polynomial-value increment of the two retained inverse samples at their synchronized index. -/
@[expose] def increment
    (first : Coordinate neighborhood.fibre firstTarget firstInside)
    (second : Coordinate neighborhood.fibre secondTarget secondInside) (index : Nat) : Gaussian.Basic.Canonical :=
  polynomial.eval (first.input.sample index) - polynomial.eval (second.input.sample (second.derivativeIndex index))

/-- Construct five synchronized inverse-jet channels from the same original retained coordinate caches.

The output uses the first coordinate's original sample. The base is the second
coordinate's original sample beyond its computed derivative floor; its actual
derivative supplies the reciprocal slope. The original neighborhood's cached
Taylor coefficient supplies every certificate's uniform quadratic factor.
-/
@[expose] def trace
    (first : Coordinate neighborhood.fibre firstTarget firstInside)
    (second : Coordinate neighborhood.fibre secondTarget secondInside) : Trace (increment first second) :=
  let base := second.input.tail second.floor
  let output := first.input
  let outputValues := Geometric.polynomialEval polynomial output
  let baseValues := Geometric.polynomialEval polynomial base
  let incrementField := (Channel.ofGeometric outputValues).sub (Channel.ofGeometric baseValues)
  let derivativeValues := Geometric.polynomialEval (Dense.Gaussian.GCD.derivative polynomial) base
  let slopeField := (Channel.ofGeometric derivativeValues).reciprocal separation.margin separation.margin_pos (by
    intro index
    rw [Geometric.polynomialEval_sample]
    exact Coordinate.input_derivative_lower second index)
  let outputField := Channel.ofGeometric output
  let baseField := Channel.ofGeometric base
  let remainderField := (outputField.sub baseField).sub (incrementField.mul slopeField)
  let certificates := fun index => sampleJet first second index index
  Trace.ofTransport (Trace.Transport.Channel.transportOfChannels
    (incrementField.map (by
      intro index
      rw [Geometric.polynomialEval_sample, Geometric.polynomialEval_sample]
      rfl))
    (baseField.map (by intro index; rfl))
    (outputField.map (by intro index; rfl))
    (slopeField.map (by
      intro index
      rw [Geometric.polynomialEval_sample, ← Gaussian.Field.inv_eq]
      rfl))
    (remainderField.map (by
      intro index
      rw [Geometric.polynomialEval_sample, Geometric.polynomialEval_sample, Geometric.polynomialEval_sample,
        ← Gaussian.Field.inv_eq]
      rfl)) : Trace.Transport (increment first second) certificates)

/-- Every progressive inverse-jet certificate retains the original point-independent quadratic factor. -/
theorem trace_factor
    (first : Coordinate neighborhood.fibre firstTarget firstInside)
    (second : Coordinate neighborhood.fibre secondTarget secondInside) (index : Nat) :
    ((trace first second).certificate index).factor =
      16 * neighborhood.remainder / separation.margin ^ 3 := rfl

/-- The progressive output channel is the original first inverse coordinate, with its same retained samples. -/
@[expose] def trace_output_equivalent
    (first : Coordinate neighborhood.fibre firstTarget firstInside)
    (second : Coordinate neighborhood.fibre secondTarget secondInside) :
    NamedEquivalent (trace first second).outputApproximation.toNamed first.value.name :=
  (Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq (trace first second).outputApproximation
      first.input.toApproximation (by intro index; rfl))).trans first.value_equivalent_input.symm

/-- The progressive base channel is the original second inverse coordinate after its retained finite sampling floor. -/
@[expose] def trace_base_equivalent
    (first : Coordinate neighborhood.fibre firstTarget firstInside)
    (second : Coordinate neighborhood.fibre secondTarget secondInside) :
    NamedEquivalent (trace first second).baseApproximation.toNamed second.value.name :=
  let floor := second.floor
  (Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq (trace first second).baseApproximation
      (second.input.tail floor).toApproximation (by intro index; rfl))).trans
    ((Sequence.Name.Equivalence.approximationEquivalent_toNamed (second.input.tail_equivalent floor)).symm.trans
      second.value_equivalent_input.symm)

/-- The progressive slope channel is the original prepared reciprocal of the actual source derivative. -/
@[expose] def trace_slope_equivalent
    (first : Coordinate neighborhood.fibre firstTarget firstInside)
    (second : Coordinate neighborhood.fibre secondTarget secondInside) :
    NamedEquivalent (trace first second).slopeApproximation.toNamed second.inverseDerivative.name := by
  have degreePositive : 0 < (Dense.Gaussian.Fibre.polynomial polynomial secondTarget).natDegree := by
    rw [Dense.Gaussian.Fibre.degree neighborhood.fibre.nonzero
      ((show (0 : Nat) < 2 by decide).trans_le neighborhood.fibre.degreeAtLeastTwo)]
    exact (show (0 : Nat) < 2 by decide).trans_le neighborhood.fibre.degreeAtLeastTwo
  exact (Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq (trace first second).slopeApproximation
      (second.inverseDerivativeSamples degreePositive).toApproximation (by
        intro index
        change ((Dense.Gaussian.GCD.derivative polynomial).eval
          (second.input.sample (second.derivativeIndex index)))⁻¹ =
            Gaussian.Field.inv (second.derivativeSamples.sample index)
        rw [Derivative.Coordinate.derivativeSamples_sample, Dense.Gaussian.Fibre.derivative_eval,
          ← Gaussian.Field.inv_eq]))).trans (second.inverseDerivativeSamples_equivalent degreePositive)

/-- The progressive increment channel agrees with the actual difference of the two original inverse targets.

Both retained fibre residuals shrink geometrically. Their same original scales
and computed sampling indices supply finite comparisons with the displayed
target increment, while every certificate retains its exact sampled polynomial
increment and its own first-order identity.
-/
@[expose] def trace_increment_equivalent
    (first : Coordinate neighborhood.fibre firstTarget firstInside)
    (second : Coordinate neighborhood.fibre secondTarget secondInside) :
    NamedEquivalent (trace first second).incrementApproximation.toNamed
      (Name.Basic.Named.exact (firstTarget - secondTarget)) := by
  let firstScale := CoherentRoot.residualScale (Dense.Gaussian.Fibre.polynomial polynomial firstTarget)
    neighborhood.state.box first.source
  let secondScale := CoherentRoot.residualScale (Dense.Gaussian.Fibre.polynomial polynomial secondTarget)
    neighborhood.state.box second.source
  have firstNonnegative : 0 ≤ firstScale := CoherentRoot.residualScale_nonneg _ _ first.source
  have secondNonnegative : 0 ≤ secondScale := CoherentRoot.residualScale_nonneg _ _ second.source
  have sumNonnegative : 0 ≤ firstScale + secondScale :=
    (Rat.Fraction.Field.zero_add 0).symm.trans_le
      (Rat.Fraction.Order.Arithmetic.add_le_add_direct firstNonnegative secondNonnegative)
  have nonnegative := Rat.Fraction.Order.Arithmetic.mul_nonneg_direct (show (0 : Rat.Fraction.Rational) ≤ 2 by decide)
    sumNonnegative
  have comparison := Equivalent.of_geometric_residual (trace first second).incrementApproximation
    (firstTarget - secondTarget) (2 * (firstScale + secondScale)) nonnegative (by
      intro index
      change Gaussian.Norm.Basic.normSq (increment first second index - (firstTarget - secondTarget)) ≤ _
      have identity : increment first second index - (firstTarget - secondTarget) =
          (polynomial.eval (first.input.sample index) - firstTarget) -
            (polynomial.eval (second.input.sample (second.derivativeIndex index)) - secondTarget) := by
        unfold increment
        ring1
      rw [identity]
      have firstBound := Coordinate.input_residual first index
      have secondBound := (Coordinate.input_residual second (second.derivativeIndex index)).trans
        (quarterRadius_antitone secondNonnegative
          (second.derivativeIndex_ge index))
      calc
        _ ≤ 2 * (Gaussian.Norm.Basic.normSq (polynomial.eval (first.input.sample index) - firstTarget) +
            Gaussian.Norm.Basic.normSq
              (polynomial.eval (second.input.sample (second.derivativeIndex index)) - secondTarget)) :=
          Gaussian.Norm.Bounds.normSq_sub_le_two _ _
        _ ≤ 2 * (quarterRadius firstScale index +
            quarterRadius secondScale index) :=
          Rat.Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
            (Rat.Fraction.Order.Arithmetic.add_le_add_direct firstBound secondBound) (by decide)
        _ = quarterRadius (2 * (firstScale + secondScale)) index := by
          rw [quarterRadius_eq_mul_pow,
            quarterRadius_eq_mul_pow,
            quarterRadius_eq_mul_pow]
          ring1)
  exact (Sequence.Name.Equivalence.approximationEquivalent_toNamed comparison).trans
    (Sequence.Name.Exact.exact_toConstantNamed (firstTarget - secondTarget)).symm

end Purelib.RootIsolation.Track.Inverse.Neighborhood
