module

public import Purelib.RootIsolation.Owner.Local.Fibre.Neighborhood
public import Purelib.RootIsolation.Track.Derivative
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Prepared derivatives of original local polynomial inverse coordinates

The translated fibre track retains the original source occurrence and its
derivative margin. Preparing its root and derivative shares one original
sample cache. Constant translation preserves derivative evaluation, so the
prepared denominator is the derivative of the original source polynomial.
-/

public section

namespace Purelib.RootIsolation.Owner.Local.Fibre

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Riemann.RootContinuation

namespace Neighborhood

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
  {source : Basic.LocalOwner polynomial}
  {separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate polynomial source.box}

/-- The original fibre track and retained derivative margin index its division-safe coordinate data. -/
abbrev Coordinate (neighborhood : Neighborhood source separation) (point : Gaussian.Basic.Canonical)
    (inside : neighborhood.box.Contains point) :=
  Track.Derivative.Coordinate
    (Fibre.track source neighborhood.nonzero neighborhood.degreeAtLeastTwo separation point
      (neighborhood.target_small inside) (neighborhood.target_derivative_small inside))
    (Dense.Gaussian.Fibre.separation separation point (neighborhood.target_derivative_small inside))

namespace Coordinate

variable {neighborhood : Neighborhood source separation} {point : Gaussian.Basic.Canonical}
  {inside : neighborhood.box.Contains point}

/-- The prepared coordinate retains the exact original local inverse name. -/
theorem value_eq (coordinate : Coordinate neighborhood point inside) :
    coordinate.value = neighborhood.value point inside := Track.Derivative.Coordinate.value_eq coordinate

/-- The retained translated-fibre track begins on its exact original inverse source box. -/
theorem source_initial_box_eq (coordinate : Coordinate neighborhood point inside) :
    coordinate.source.initial.box = source.box :=
  (congrArg (fun retained : Track.Basic.WindingOneTrack _ _ => retained.initial.box) coordinate.source_eq).trans
    (Fibre.track_initial_box source neighborhood.nonzero neighborhood.degreeAtLeastTwo separation point
      (neighborhood.target_small inside) (neighborhood.target_derivative_small inside))

/-- Actual source-polynomial evaluation at the same cached inverse coordinate is its original target.

The original retained fibre track supplies the residual scale. Horner
comparison consumes the coordinate's stored root name and geometric samples,
so a request reuses their completed refinement work and target elimination.
-/
@[expose] def value_equation (coordinate : Coordinate neighborhood point inside) :
    NamedEquivalent (Horner.polynomialEval polynomial coordinate.value).name (Name.Basic.Named.exact point) :=
  Geometric.polynomialEval_equivalent_exact polynomial coordinate.value coordinate.input
    coordinate.value_equivalent_input point
    (CoherentRoot.residualScale _ source.box coordinate.source)
    (CoherentRoot.residualScale_nonneg _ source.box coordinate.source) (by
      intro index
      have originalSample := congrArg (fun input => input.sample index) coordinate.input_eq
      change coordinate.input.sample index =
        (CoherentRoot.approximation (Fibre.track source neighborhood.nonzero neighborhood.degreeAtLeastTwo
          separation point (neighborhood.target_small inside) (neighborhood.target_derivative_small inside))).sample
          index at originalSample
      have sourceSample := congrArg (fun retained => (CoherentRoot.approximation retained).sample index)
        coordinate.source_eq
      rw [originalSample.trans sourceSample.symm, ← Dense.Gaussian.Fibre.eval]
      exact CoherentRoot.sample_residual_le coordinate.source (by
        rw [Dense.Gaussian.Fibre.degree neighborhood.nonzero
          ((show (0 : Nat) < 2 by decide).trans_le neighborhood.degreeAtLeastTwo)]
        exact (show (0 : Nat) < 2 by decide).trans_le neighborhood.degreeAtLeastTwo) index)

/-- A retained inverse sample has the original translated-fibre residual allowance. -/
theorem input_residual (coordinate : Coordinate neighborhood point inside) (index : Nat) :
    Gaussian.Norm.Basic.normSq (polynomial.eval (coordinate.input.sample index) - point) ≤
      quarterRadius
        (CoherentRoot.residualScale (Dense.Gaussian.Fibre.polynomial polynomial point) source.box coordinate.source)
        index := by
  rw [← Dense.Gaussian.Fibre.eval]
  exact Track.Derivative.Coordinate.input_residual coordinate (by
    rw [Dense.Gaussian.Fibre.degree neighborhood.nonzero
      ((show (0 : Nat) < 2 by decide).trans_le neighborhood.degreeAtLeastTwo)]
    exact (show (0 : Nat) < 2 by decide).trans_le neighborhood.degreeAtLeastTwo) index

/-- The retained inverse samples have the original source derivative margin beyond their computed residual floor. -/
theorem input_derivative_lower (coordinate : Coordinate neighborhood point inside) (index : Nat) :
    separation.margin ≤ Gaussian.Norm.Basic.normSq ((Dense.Gaussian.GCD.derivative polynomial).eval
      (coordinate.input.sample (coordinate.derivativeIndex index))) := by
  rw [← Dense.Gaussian.Fibre.derivative_eval polynomial point]
  exact Track.Derivative.Coordinate.input_derivative_lower coordinate (by
    rw [Dense.Gaussian.Fibre.degree neighborhood.nonzero
      ((show (0 : Nat) < 2 by decide).trans_le neighborhood.degreeAtLeastTwo)]
    exact (show (0 : Nat) < 2 by decide).trans_le neighborhood.degreeAtLeastTwo) index

/-- The prepared derivative agrees with actual evaluation of the original source derivative at that same coordinate.
-/
@[expose] def derivative_equation (coordinate : Coordinate neighborhood point inside) :
    NamedEquivalent (Horner.polynomialEval (Dense.Gaussian.GCD.derivative polynomial) coordinate.value).name
      coordinate.derivative.name :=
  (Geometric.polynomialEval_equivalent_of_eval_eq (Dense.Gaussian.GCD.derivative polynomial)
    (Dense.Gaussian.GCD.derivative (Dense.Gaussian.Fibre.polynomial polynomial point))
    coordinate.value coordinate.input coordinate.value_equivalent_input
    (fun reading => (Dense.Gaussian.Fibre.derivative_eval polynomial point reading).symm)).trans coordinate.equation

/-- Whole-ball derivative preparation retains one eighth of the original source derivative margin. -/
theorem lowerSq_eq (coordinate : Coordinate neighborhood point inside) :
    coordinate.apart.certificate.lowerSq = separation.margin / 8 := Track.Derivative.Coordinate.lowerSq_eq coordinate

/-- The reciprocal also cancels actual source-derivative evaluation at the original retained coordinate. -/
@[expose] def inverseDerivative_mul_source (coordinate : Coordinate neighborhood point inside) :
    NamedEquivalent
      (CoherentNamed.mul coordinate.inverseDerivative
        (Horner.polynomialEval (Dense.Gaussian.GCD.derivative polynomial) coordinate.value)).name
      (Name.Basic.Named.exact 1) :=
  (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects coordinate.inverseDerivative
    coordinate.inverseDerivative (Horner.polynomialEval (Dense.Gaussian.GCD.derivative polynomial) coordinate.value)
    coordinate.derivative (NamedEquivalent.refl coordinate.inverseDerivative.name)
    (derivative_equation coordinate)).trans coordinate.inverseDerivative_mul

end Coordinate

/-- Construct a local inverse coordinate and its actual division-safe derivative with one shared retained cache. -/
@[expose] def coordinate (neighborhood : Neighborhood source separation) (point : Gaussian.Basic.Canonical)
    (inside : neighborhood.box.Contains point) : Coordinate neighborhood point inside :=
  Track.Derivative.Coordinate.ofTrack
    (Fibre.track source neighborhood.nonzero neighborhood.degreeAtLeastTwo separation point
      (neighborhood.target_small inside) (neighborhood.target_derivative_small inside))
    (by
      rw [Dense.Gaussian.Fibre.degree neighborhood.nonzero
        ((show (0 : Nat) < 2 by decide).trans_le neighborhood.degreeAtLeastTwo)]
      exact (show (0 : Nat) < 2 by decide).trans_le neighborhood.degreeAtLeastTwo)
    (Dense.Gaussian.Fibre.separation separation point (neighborhood.target_derivative_small inside))

/-- Prepare the same original inverse and derivative at a positive-power branch coordinate. -/
@[expose] def powerCoordinate (neighborhood : Neighborhood source separation) (degree : Nat.Positive.RootDegree)
    (point : Gaussian.Basic.Canonical) (inside : neighborhood.powerBox.Contains point) :
    Coordinate neighborhood (point ^ degree.value) (neighborhood.power_inside degree point inside) :=
  neighborhood.coordinate (point ^ degree.value) (neighborhood.power_inside degree point inside)

/-- The prepared positive-power coordinate retains the exact original branch inverse name. -/
theorem powerCoordinate_value_eq (neighborhood : Neighborhood source separation) (degree : Nat.Positive.RootDegree)
    (point : Gaussian.Basic.Canonical) (inside : neighborhood.powerBox.Contains point) :
    (neighborhood.powerCoordinate degree point inside).value = neighborhood.powerValue degree point inside :=
  (neighborhood.powerCoordinate degree point inside).value_eq

end Neighborhood

end Purelib.RootIsolation.Owner.Local.Fibre
