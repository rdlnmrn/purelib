module

public import Purelib.Curves.Superelliptic.Charts.Branch
public import Purelib.RootIsolation.Track.Inverse.CoordinateSamples
import Purelib.Approximation.Gaussian.Geometric.Reciprocal
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-!
# Synchronized inverse and derivative streams of the original branch chart

The same paid reading feeds the inverse, its original derivative and its
division-safe reciprocal. Their operational comparisons recover the
original coordinate, derivative and reciprocal names.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.Coordinate

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Rat.Fraction
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Track.Inverse.Neighborhood
open Purelib.Approximation.Gaussian
open Approximation.Gaussian.Geometric (GeometricApproximation)
open Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {index : Fin curve.polynomial.natDegree} {point : Canonical}
  {inside : (neighborhoods.box index).Contains point}

/-- Read the original branch inverse at its paid residual stage and the same stored derivative floor. -/
@[expose] public def paidReading
    (coordinate : Coordinate neighborhoods index point inside) (stage : Nat) : Canonical := by
  cases neighborhoods with
  | mk positive roots preparation realization =>
    cases roots with
    | terminal terminal _ => exact realization.down.inverseAt terminal.point (point ^ sheets)
    | higher _ _ =>
      let inverse := realization.get index
      let targetInside := inverse.fibre.power_inside ⟨sheets, positive⟩ point inside
      let sample := Sample.ofCoordinate (neighborhood := inverse) (inside := targetInside) coordinate.original stage
      exact sample.reading

/-- Materialize the paid readings of the same original coordinate as a synchronized geometric stream. -/
public def paidStream (coordinate : Coordinate neighborhoods index point inside) : GeometricApproximation := by
  cases neighborhoods with
  | mk positive roots preparation realization =>
    cases roots with
    | terminal terminal _ =>
      exact GeometricApproximation.exact (realization.down.inverseAt terminal.point (point ^ sheets))
    | higher _ _ =>
      let inverse := realization.get index
      let targetInside := inverse.fibre.power_inside ⟨sheets, positive⟩ point inside
      exact (CoordinateSamples.ofCoordinate (neighborhood := inverse)
        (targetInside := targetInside) coordinate.original).geometric

/-- The paid stream reads the original point at the same paid sample stage. -/
public theorem paidStream_sample (coordinate : Coordinate neighborhoods index point inside) (stage : Nat) :
    coordinate.paidStream.sample stage = coordinate.paidReading stage := by
  cases neighborhoods with
  | mk positive roots preparation realization =>
    cases roots with
    | terminal _ _ => exact (rfl)
    | higher _ _ => exact (rfl)

/-- The paid stream realizes the original branch coordinate's persistent name. -/
public def paidStream_equivalent (coordinate : Coordinate neighborhoods index point inside) :
    NamedEquivalent coordinate.paidStream.toApproximation.toNamed coordinate.value.name := by
  cases neighborhoods with
  | mk positive roots preparation realization =>
    cases roots with
    | terminal terminal _ => exact (Geometric.exact_equivalent
        (realization.down.inverseAt terminal.point (point ^ sheets))).symm
    | higher _ _ =>
      let inverse := realization.get index
      let targetInside := inverse.fibre.power_inside ⟨sheets, positive⟩ point inside
      exact CoordinateSamples.ofCoordinate_equivalent (neighborhood := inverse)
        (targetInside := targetInside) coordinate.original

/-- Evaluate the actual original curve derivative on the same paid inverse stream. -/
public def paidDerivative (coordinate : Coordinate neighborhoods index point inside) : GeometricApproximation :=
  Geometric.polynomialEval (Dense.Gaussian.GCD.derivative curve.polynomial) coordinate.paidStream

/-- Each paid derivative evaluates at the original inverse reading of the same stage. -/
public theorem paidDerivative_sample (coordinate : Coordinate neighborhoods index point inside) (stage : Nat) :
    coordinate.paidDerivative.sample stage =
      (Dense.Gaussian.GCD.derivative curve.polynomial).eval (coordinate.paidReading stage) :=
  (Geometric.polynomialEval_sample _ _ stage).trans
    (congrArg (Dense.Gaussian.GCD.derivative curve.polynomial).eval (coordinate.paidStream_sample stage))

/-- The paid derivative stream realizes the original prepared derivative name. -/
public def paidDerivative_equivalent (coordinate : Coordinate neighborhoods index point inside) :
    NamedEquivalent coordinate.paidDerivative.toApproximation.toNamed coordinate.derivative.name :=
  (Geometric.polynomialEval_equivalent (Dense.Gaussian.GCD.derivative curve.polynomial)
    coordinate.value coordinate.paidStream coordinate.paidStream_equivalent.symm).symm.trans
      coordinate.derivative_equation

/-- The exact same original denominator floor bounds every paid derivative sample. -/
public theorem paidDerivative_lower (coordinate : Coordinate neighborhoods index point inside) (stage : Nat) :
    coordinate.apart.certificate.lowerSq ≤ normSq (coordinate.paidDerivative.sample stage) := by
  rw [coordinate.paidDerivative_sample stage]
  cases neighborhoods with
  | mk positive roots preparation realization =>
    cases roots with
    | terminal terminal _ =>
      rw [realization.down.derivative_eval]
      exact Order.Basic.le_refl (normSq realization.down.leading)
    | higher _ _ =>
      let inverse := realization.get index
      let targetInside := inverse.fibre.power_inside ⟨sheets, positive⟩ point inside
      let sample := Sample.ofCoordinate (neighborhood := inverse) (inside := targetInside) coordinate.original stage
      let margin := preparation.2.val.margin
      have originalFloor : coordinate.apart.certificate.lowerSq = margin / 8 :=
        Purelib.RootIsolation.Owner.Local.Fibre.Neighborhood.Coordinate.lowerSq_eq
          (inside := targetInside) coordinate.original
      have smaller : margin / 8 ≤ margin := (Order.Field.div_le_iff_pos (by decide : (0 : Rational) < 8)).mpr
        ((Field.mul_one_direct margin).symm.trans_le
          (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide) preparation.2.val.margin_pos.le))
      exact originalFloor.trans_le (smaller.trans sample.reading_derivative_lower)

/-- Candidate apartness on the synchronized derivative, using the original coordinate's positive floor. -/
private def paidDerivative_apart (coordinate : Coordinate neighborhoods index point inside) :
    Process.Apart.Possible.PossibleApart (Name.Coherent.CoherentNamed.ofApproximation
      coordinate.paidDerivative.toApproximation).name.process :=
  coordinate.paidDerivative.possibleApart coordinate.apart.certificate.lowerSq coordinate.apart.certificate.positive
    coordinate.paidDerivative_lower

/-- Compute the inverse of every same-stage derivative reading with the original derivative floor. -/
public def paidInverseDerivative (coordinate : Coordinate neighborhoods index point inside) : GeometricApproximation :=
  coordinate.paidDerivative.reciprocal coordinate.paidDerivative_apart

/-- The reciprocal sample is the inverse of the actual derivative at the same original paid root sample. -/
public theorem paidInverseDerivative_sample (coordinate : Coordinate neighborhoods index point inside) (stage : Nat) :
    coordinate.paidInverseDerivative.sample stage =
      ((Dense.Gaussian.GCD.derivative curve.polynomial).eval (coordinate.paidReading stage))⁻¹ :=
  (GeometricApproximation.reciprocal_sample_inv _ _ stage).trans
    (congrArg (·⁻¹) (coordinate.paidDerivative_sample stage))

/-- The synchronized reciprocal realizes the original coordinate's actual apartness-certified inverse derivative. -/
public def paidInverseDerivative_equivalent (coordinate : Coordinate neighborhoods index point inside) :
    NamedEquivalent coordinate.paidInverseDerivative.toApproximation.toNamed coordinate.inverseDerivative.name :=
  coordinate.paidDerivative.reciprocal_equivalent_of_value coordinate.paidDerivative_apart
    coordinate.derivative coordinate.apart coordinate.paidDerivative_equivalent coordinate.paidInverseDerivative
      (GeometricApproximation.reciprocal_sample _ _)

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.Coordinate
