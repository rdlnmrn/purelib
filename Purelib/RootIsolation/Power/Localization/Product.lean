module

public import Purelib.RootIsolation.Power.Localization
public import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.Approximation.Gaussian.Name.Coherent.Power.Product
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Multiplication.Bridge
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Provenance.Power

/-!
# Original owner selection of products with retained unit-root readings

A certified original power-root cache and an actual unit-period reading
supply one synchronized geometric product. Its operational power identity
retains both programs and their comparisons. The same original complete
isolation classifies that product once, preserving the actual equation and
selected original owner for subsequent continuation comparisons.
-/

public section

namespace Purelib.RootIsolation.Power.Localization

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Arithmetic

variable {parameter : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree} {ambient : Box}
  {track : RootIsolation.Track.Basic.WindingOneTrack
    (Polynomial.Power.Gaussian.rootPolynomial parameter degree) ambient}

/-- A certified power root times a retained unit-period reading has the same power value.

The original certificate supplies the equation of its saved root channel.
The supplied geometric output and product are retained by their complete
readbacks. The original multiplication bridge and finite named-power law
use those same sample programs; no second root or output is constructed.
-/
def productEquation (certificate : CoherentRoot.CertifiedName track)
    (output : {value : GeometricApproximation // value = certificate.geometric})
    (factor : GeometricApproximation)
    (unit : Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation factor.toApproximation) degree.value 1)
    (product : {value : GeometricApproximation // value = output.val.mul factor}) :
    Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation product.val.toApproximation) degree.value parameter := by
  let original := CoherentNamed.ofApproximation output.val.toApproximation
  let multiplier := CoherentNamed.ofApproximation factor.toApproximation
  let actualProduct := CoherentNamed.ofApproximation product.val.toApproximation
  have sameOriginal : NamedEquivalent original.name certificate.value.name :=
    (certificate.geometric_agreesWith output.val (fun index =>
      congrArg (fun value : GeometricApproximation => value.sample index) output.property)).symm
  have originalPower : Provenance.Power.PowerIdentity original degree.value parameter :=
    certificate.power_identity.transport sameOriginal
  have pointwise : NamedEquivalent (CoherentNamed.mul original multiplier).name actualProduct.name :=
    Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
      output.val.toApproximation factor.toApproximation product.val.toApproximation (by
        intro index
        exact (congrArg (fun value : GeometricApproximation => value.sample index) product.property).trans
          (GeometricApproximation.mul_sample output.val factor index))
  exact (Name.Coherent.Power.namedPower_respects actualProduct (CoherentNamed.mul original multiplier)
    pointwise.symm degree.value).trans
    ((Name.Coherent.Power.namedPower_mul original multiplier degree.value).trans
      ((Congruence.coherentMul_respects (Name.Coherent.Power.namedPower original degree.value)
        (CoherentNamed.Coherence.exact parameter) (Name.Coherent.Power.namedPower multiplier degree.value)
        (CoherentNamed.Coherence.exact 1) originalPower unit).trans
          (Mul.coherentMul_one_right (CoherentNamed.Coherence.exact parameter))))

/-- Retain one root-by-unit product, its equation, and its selection in the same complete isolation.

The retained original root output and multiplier are the only product
inputs. One original geometric multiplication is saved before the
operational equation and one original selectRoot call. Its original
RootSelection and exact equation are retained together; no replacement
frame, matching, containment certificate, or owner action is supplied.
-/
def selectProduct (nonzero : parameter ≠ 0) (atLeastTwo : 2 ≤ degree.value)
    (prepared : Residual.Global.Assignment.Preparation (Power.Isolation.isolationInput nonzero degree atLeastTwo))
    (certificate : CoherentRoot.CertifiedName track)
    (output : {value : GeometricApproximation // value = certificate.geometric})
    (factor : GeometricApproximation)
    (unit : Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation factor.toApproximation) degree.value 1) :
    (product : {value : GeometricApproximation // value = output.val.mul factor}) ×
      Provenance.Power.PowerIdentity
        (CoherentNamed.ofApproximation product.val.toApproximation) degree.value parameter ×
      prepared.RootSelection product.val := by
  let product := output.val.mul factor
  let retained : {value : GeometricApproximation // value = output.val.mul factor} := ⟨product, rfl⟩
  let equation := productEquation certificate output factor unit retained
  let selected := selectRoot nonzero degree atLeastTwo prepared product equation
  exact ⟨retained, equation, selected⟩

end Purelib.RootIsolation.Power.Localization
