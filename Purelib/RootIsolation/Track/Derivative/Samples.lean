module

public import Purelib.RootIsolation.Track.Derivative
public import Purelib.Approximation.Gaussian.Geometric.Tail
public import Purelib.Approximation.Gaussian.Sequence.Geometric.Channel.Approximation
public import Purelib.Approximation.Gaussian.Sequence.Geometric.Channel.Reciprocal
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Multiplication.Bridge
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Exact
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Division.Cancellation
import Purelib.Data.Gaussian.Field

/-!
# Reciprocal derivative samples from the original coordinate cache

The retained sampling floor gives a positive derivative-quadrance margin
at every displayed sample. Automatic reciprocal transport produces a
geometric slope stream. Exact finite cancellation identifies that stream
with the actual prepared derivative reciprocal, using its original apartness.
-/

public section

namespace Purelib.RootIsolation.Track.Derivative.Coordinate

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Sequence.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}
  {track : Basic.WindingOneTrack polynomial ambient}
  {separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate polynomial ambient}

/-- Evaluate the actual defining-polynomial derivative on the original retained samples beyond their stored floor. -/
@[expose] def derivativeSamples (coordinate : Coordinate track separation) : GeometricApproximation :=
  (Geometric.polynomialEval (Dense.Gaussian.GCD.derivative polynomial) coordinate.input).tail coordinate.floor

/-- The retained derivative samples use the same original input at the computed maximum index. -/
theorem derivativeSamples_sample (coordinate : Coordinate track separation) (index : Nat) :
    coordinate.derivativeSamples.sample index =
      (Dense.Gaussian.GCD.derivative polynomial).eval (coordinate.input.sample (coordinate.derivativeIndex index)) :=
  Geometric.polynomialEval_sample _ coordinate.input _

/-- Every retained derivative sample has the same original positive separation margin. -/
theorem derivativeSamples_lower (coordinate : Coordinate track separation)
    (degreePositive : 0 < polynomial.natDegree) (index : Nat) :
    separation.margin ≤ Gaussian.Norm.Basic.normSq (coordinate.derivativeSamples.sample index) := by
  rw [derivativeSamples_sample]
  exact coordinate.input_derivative_lower degreePositive index

/-- Reciprocal derivative samples reuse the original coordinate cache and its stored positive-margin sampling floor. -/
@[expose] def inverseDerivativeSamples (coordinate : Coordinate track separation)
    (degreePositive : 0 < polynomial.natDegree) : GeometricApproximation :=
  let retained := coordinate.derivativeSamples
  ((Channel.ofGeometric retained).reciprocal separation.margin separation.margin_pos
    (coordinate.derivativeSamples_lower degreePositive)).toGeometric

/-- The actual retained derivative samples agree operationally with the same prepared derivative name. -/
@[expose] def derivativeSamples_equivalent (coordinate : Coordinate track separation) :
    NamedEquivalent coordinate.derivativeSamples.toApproximation.toNamed coordinate.derivative.name :=
  (Sequence.Name.Equivalence.approximationEquivalent_toNamed
    ((Geometric.polynomialEval (Dense.Gaussian.GCD.derivative polynomial) coordinate.input).tail_equivalent
      coordinate.floor)).symm.trans
    ((Geometric.polynomialEval_equivalent (Dense.Gaussian.GCD.derivative polynomial) coordinate.value coordinate.input
      coordinate.value_equivalent_input).symm.trans coordinate.equation)

/-- The sampled reciprocal cancels the original prepared derivative by exact finite sample multiplication. -/
@[expose] def inverseDerivativeSamples_mul (coordinate : Coordinate track separation)
    (degreePositive : 0 < polynomial.natDegree) :
    NamedEquivalent
      (CoherentNamed.mul
        (CoherentNamed.ofApproximation (coordinate.inverseDerivativeSamples degreePositive).toApproximation)
        coordinate.derivative).name (Name.Basic.Named.exact 1) := by
  let sampledInverse :=
    CoherentNamed.ofApproximation (coordinate.inverseDerivativeSamples degreePositive).toApproximation
  let sampledDerivative := CoherentNamed.ofApproximation coordinate.derivativeSamples.toApproximation
  let constant := Sequence.Constant.constantApproximation 1
  have cancellation : NamedEquivalent (CoherentNamed.mul sampledInverse sampledDerivative).name constant.toNamed :=
    Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
      (coordinate.inverseDerivativeSamples degreePositive).toApproximation
      coordinate.derivativeSamples.toApproximation constant (by
        intro index
        change 1 = Gaussian.Field.inv (coordinate.derivativeSamples.sample index) *
          coordinate.derivativeSamples.sample index
        rw [← Gaussian.Field.inv_eq]
        apply (Gaussian.Basic.Canonical.inv_mul_cancel _ ?_).symm
        intro zero
        have lower := coordinate.derivativeSamples_lower degreePositive index
        rw [zero, Gaussian.Norm.Basic.normSq_zero] at lower
        exact (not_le_of_gt separation.margin_pos) lower)
  exact (Congruence.coherentMul_respects sampledInverse sampledInverse coordinate.derivative sampledDerivative
    (NamedEquivalent.refl sampledInverse.name) coordinate.derivativeSamples_equivalent.symm).trans
      (cancellation.trans (Sequence.Name.Exact.exact_toConstantNamed 1).symm)

/-- The same retained reciprocal-sample stream agrees operationally with the original prepared reciprocal.

Both candidates cancel the actual stored derivative. Its original whole-ball
apartness makes multiplication cancellable, yielding a comparison between
the two reciprocal programs with their own retained sampling procedures.
-/
@[expose] def inverseDerivativeSamples_equivalent (coordinate : Coordinate track separation)
    (degreePositive : 0 < polynomial.natDegree) :
    NamedEquivalent (coordinate.inverseDerivativeSamples degreePositive).toApproximation.toNamed
      coordinate.inverseDerivative.name :=
  let sampled := CoherentNamed.ofApproximation (coordinate.inverseDerivativeSamples degreePositive).toApproximation
  Division.Cancellation.coherentMul_cancel_left coordinate.derivative sampled coordinate.inverseDerivative
    coordinate.apart
    ((Laws.coherentMul_comm coordinate.derivative sampled).trans
      ((coordinate.inverseDerivativeSamples_mul degreePositive).trans
        (coordinate.inverseDerivative_mul.symm.trans
          (Laws.coherentMul_comm coordinate.inverseDerivative coordinate.derivative))))

end Purelib.RootIsolation.Track.Derivative.Coordinate
