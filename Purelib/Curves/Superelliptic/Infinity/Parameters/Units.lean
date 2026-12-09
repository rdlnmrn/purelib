module

public import Purelib.Curves.Superelliptic.Infinity.Parameters
import Purelib.Curves.Superelliptic.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Curves.Superelliptic.Charts.Infinity
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Substitution
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
import Purelib.Polynomial.Dense.Gaussian.Reciprocal
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.Approximation.Gaussian.Name.Coherent.Power

/-!
# Unit values above one retained reciprocal parameter fibre

Each original paid parameter root has the same displayed base power. The
balanced polynomial therefore has the same operational value on all those
retained streams. Within one original component inverse bank, its supplied
input caches consequently have equivalent unit outputs.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial
open Purelib.RootIsolation.Power.Track.Neighborhood (Coordinates)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

namespace ReciprocalPreparation.OuterRadius.ParameterRoots

/-- The balanced polynomial has the same value on two original roots of one retained reciprocal parameter.

Each actual parameter keeps its own root output, resampling and independent
power comparison. Finite power-substitution readbacks carry both Horner
programs to the same reversed polynomial at the same exact reciprocal;
no relation between their individual samples or root indices is asserted.
-/
def polynomial_equivalent
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start} {extra : Option (List Fraction.Rational)}
    {payment : OuterRadius retained extra} {point : Canonical}
    {outside : payment.radius.val ^ 2 ≤ normSq point} {requested : Nat}
    (roots : payment.ParameterRoots point outside requested) (first last : Fin roots.degree.val.value) :
    NamedEquivalent
      (Horner.polynomialEval (curve.infinityPolynomial curve.infinityBasePower)
        (CoherentNamed.ofApproximation (roots.parameter first).toApproximation)).name
      (Horner.polynomialEval (curve.infinityPolynomial curve.infinityBasePower)
        (CoherentNamed.ofApproximation (roots.parameter last).toApproximation)).name := by
  let firstInput := roots.parameter first
  let lastInput := roots.parameter last
  let firstName := CoherentNamed.ofApproximation firstInput.toApproximation
  let lastName := CoherentNamed.ofApproximation lastInput.toApproximation
  let inverse := CoherentNamed.Coherence.exact point⁻¹
  let polynomial := Dense.Gaussian.Reciprocal.reversed curve.polynomial
  have firstPower : NamedEquivalent
      (Name.Coherent.Power.namedPower firstName curve.infinityBasePower).name inverse.name :=
    Eq.mp (congrArg (fun exponent : Nat => NamedEquivalent
      (Name.Coherent.Power.namedPower firstName exponent).name inverse.name) roots.degree.property)
        (roots.equation first)
  have lastPower : NamedEquivalent
      (Name.Coherent.Power.namedPower lastName curve.infinityBasePower).name inverse.name :=
    Eq.mp (congrArg (fun exponent : Nat => NamedEquivalent
      (Name.Coherent.Power.namedPower lastName exponent).name inverse.name) roots.degree.property)
        (roots.equation last)
  have evaluated := Horner.horner_respects
    (Name.Coherent.Power.namedPower firstName curve.infinityBasePower)
    (Name.Coherent.Power.namedPower lastName curve.infinityBasePower)
    (CoherentNamed.Coherence.exact 0) (CoherentNamed.Coherence.exact 0)
    (firstPower.trans lastPower.symm) (NamedEquivalent.refl _) polynomial.coeffs
  exact (Substitution.power polynomial curve.infinityBasePower firstInput).trans
    (evaluated.trans (Substitution.power polynomial curve.infinityBasePower lastInput).symm)

namespace Inputs

/-- Two actual input entries over one reciprocal fibre have equivalent unit values in the same original component bank.

Both outputs are read from the supplied materialized input bank. Their
original parameter-root equations identify the balanced polynomial values;
the same retained inverse source then compares its two supplied output
families with their actual independent observation clocks. No new root,
input preparation, inverse cache or scalar phase certificate is supplied.
-/
def unit_equivalent
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start} {extra : Option (List Fraction.Rational)}
    {payment : OuterRadius retained extra} {point : Canonical}
    {outside : payment.radius.val ^ 2 ≤ normSq point} {requested : Nat}
    (roots : payment.ParameterRoots point outside requested) (inputs : roots.Inputs)
    (component : Fin prepared.components.components.length)
    (first last : Fin (prepared.components.component component).2.labels.length) :
    NamedEquivalent (inputs.get component first).value.name (inputs.get component last).value.name :=
  Coordinates.Progressive.equivalent_of_parameter_values
    (polynomial := curve.infinityPolynomial curve.infinityBasePower) (degree := curve.rootDegree)
    (coordinates := charts.coordinates component)
    (input := roots.parameter (roots.nativeIndex component first))
    (inside := roots.input_inside (roots.nativeIndex component first) component)
    (otherInput := roots.parameter (roots.nativeIndex component last))
    (otherInside := roots.input_inside (roots.nativeIndex component last) component)
    (inputs.get component first) (inputs.get component last)
    (polynomial_equivalent roots (roots.nativeIndex component first) (roots.nativeIndex component last))

end Inputs

end ReciprocalPreparation.OuterRadius.ParameterRoots

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates
