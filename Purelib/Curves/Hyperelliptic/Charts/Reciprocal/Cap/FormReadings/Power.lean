module

public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.FormReadings
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives.Laurent.OddPower.Pullback
import Purelib.Approximation.Gaussian.Name.Coherent.Power.Expansion
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Power.Square
import Purelib.Algebra.Field.Inverse

open Purelib.Integration.InverseModel

/-! # Powered transport of the original cap form on its retained signed root -/

public section

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.FormReadings.Coefficient

open Purelib.Algebra.Field
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives.OddPower
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic (OddPowerDifferential)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence (coherentMul_respects)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Basic.DensePolynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Curves.Hyperelliptic.Normalization

variable {genus : Nat} {curve : HyperellipticCurve genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap : ReciprocalInnerInverse.Data curve collar}
  {parameter : Canonical} {inside : collar.box.Contains (Primitives.point curve parameter)}
  {input : OddPowerDifferential curve.polynomial}

/-- Move the inverse of one exact scalar through the same prepared scaled denominator. -/
private def inverseScaled (source : CoherentNamed) (apart : Named.Apart source.name)
    (factor : Canonical) (nonzero : factor ≠ 0)
    (scaled : Division.Prepared (ReciprocalRootNames.scaled factor source)) :
    NamedEquivalent (div (Coherence.exact 1) scaled.denominator scaled.apart).name
      ((Coherence.exact factor⁻¹).mul (div (Coherence.exact 1) source apart)).name := by
  have same := ReciprocalRootNames.quotient_scaled source apart factor 1 factor⁻¹ scaled
    (ExplicitField.mul_inv_cancel factor nonzero)
  have product := ReciprocalRootNames.constant_mul_quotient factor⁻¹ 1 source apart
  rewrite [mul_one] at product
  exact same.trans product.symm

/-- Collect two exact scalar factors without replaying the supplied named factor. -/
def combineExact (first second : Canonical) (named : CoherentNamed) :
    NamedEquivalent ((Coherence.exact first).mul ((Coherence.exact second).mul named)).name
      ((Coherence.exact (first * second)).mul named).name :=
  (coherentMul_assoc (Coherence.exact first) (Coherence.exact second) named).symm.trans
    (coherentMul_respects ((Coherence.exact first).mul (Coherence.exact second))
      (Coherence.exact (first * second)) named named
      (Exact.Arithmetic.exact_mul first second) (NamedEquivalent.refl _))

/-- The cleared padded numerator in the actual cap parameter. -/
@[expose] def poweredNumerator (input : OddPowerDifferential curve.polynomial)
    (order : Nat) (parameter : Canonical) : Canonical :=
  (Primitives.degree curve : Canonical) *
    (-(Reciprocal.padded (input.numerator.scale input.scale) (clearingDegree input order)).eval
      (Primitives.point curve parameter))

/-- The original regular inverse-root power with its cleared cap scalar. -/
@[expose] def poweredChannel (prepared : Preparation cap parameter inside)
    (input : OddPowerDifferential curve.polynomial) (order : Nat) : CoherentNamed :=
  let power := parameter ^ parameterPole input order
  let inverse := div (Coherence.exact 1) prepared.regular.certificate.value prepared.regular.certificate.apart
  (Coherence.exact (poweredNumerator input order parameter * power⁻¹)).mul
    (Power.namedPower inverse input.denominatorExponent)

set_option cleanup.letToHave false in
/-- Transport the whole original pulled form to one finite power of the same retained regular reciprocal root.

Both prepared scale factors and all original division guards stay attached.
The remaining scalar is the already certified padded numerator and cap
coordinate power at the actual pole order.
-/
def power_pullback (prepared : Preparation cap parameter inside)
    (cached : Coefficient input prepared) (order : Nat) (nonzero : parameter ≠ 0)
    (bound : (input.numerator.scale input.scale).natDegree ≤ clearingDegree input order) :
    NamedEquivalent cached.channel.name (poweredChannel prepared input order).name := by
  let w := Primitives.point curve parameter
  let affineScale := w⁻¹ ^ (genus + 1)
  let regularScale := parameter ^ HyperellipticReciprocal.originOrder curve
  let inverseFactor := affineScale⁻¹ * regularScale⁻¹
  let actual := div (Coherence.exact 1) prepared.certificate.value prepared.certificate.apart
  let middle := div (Coherence.exact 1) prepared.reciprocal.certificate.value prepared.reciprocal.certificate.apart
  let regular := div (Coherence.exact 1) prepared.regular.certificate.value prepared.regular.certificate.apart
  let e := input.denominatorExponent
  let rootPower := Power.namedPower regular e
  let tangent := Primitives.tangent curve parameter
  let jacobian := -(w⁻¹ ^ 2)
  let raw := cached.reading.val
  let total := tangent * (jacobian * (raw * inverseFactor ^ e))
  have wNonzero : w ≠ 0 := ExplicitField.pow_ne_zero_of_ne_zero nonzero _
  have affineNonzero : affineScale ≠ 0 := ExplicitField.pow_ne_zero_of_ne_zero (ExplicitField.inv_ne_zero wNonzero) _
  have regularNonzero : regularScale ≠ 0 := ExplicitField.pow_ne_zero_of_ne_zero nonzero _
  have first := inverseScaled prepared.reciprocal.certificate.value prepared.reciprocal.certificate.apart
    affineScale affineNonzero prepared.affine.prepared
  have second := inverseScaled prepared.regular.certificate.value prepared.regular.certificate.apart
    regularScale regularNonzero prepared.reciprocal.prepared
  have original : NamedEquivalent actual.name ((Coherence.exact inverseFactor).mul regular).name :=
    first.trans ((coherentMul_respects (Coherence.exact affineScale⁻¹) (Coherence.exact affineScale⁻¹)
      middle ((Coherence.exact regularScale⁻¹).mul regular) (NamedEquivalent.refl _) second).trans
        (combineExact affineScale⁻¹ regularScale⁻¹ regular))
  have power := (Power.namedPower_respects actual ((Coherence.exact inverseFactor).mul regular) original e).trans
    (Power.namedPower_exact_mul inverseFactor regular e)
  have originalChannel : cached.channel = (Coherence.exact tangent).mul ((Coherence.exact jacobian).mul
      ((Coherence.exact raw).mul (Power.namedPower actual e))) := by
    exact cached.pulled_eq.trans (congrArg (fun value : CoherentNamed =>
      (Coherence.exact tangent).mul ((Coherence.exact jacobian).mul value)) cached.value_eq)
  have rawPower := (coherentMul_respects (Coherence.exact raw) (Coherence.exact raw)
    (Power.namedPower actual e) ((Coherence.exact (inverseFactor ^ e)).mul rootPower)
    (NamedEquivalent.refl _) power).trans (combineExact raw (inverseFactor ^ e) rootPower)
  have inner := (coherentMul_respects (Coherence.exact jacobian) (Coherence.exact jacobian)
    ((Coherence.exact raw).mul (Power.namedPower actual e))
    ((Coherence.exact (raw * inverseFactor ^ e)).mul rootPower) (NamedEquivalent.refl _) rawPower).trans
      (combineExact jacobian (raw * inverseFactor ^ e) rootPower)
  have factored := (coherentMul_respects (Coherence.exact tangent) (Coherence.exact tangent)
    ((Coherence.exact jacobian).mul ((Coherence.exact raw).mul (Power.namedPower actual e)))
    ((Coherence.exact (jacobian * (raw * inverseFactor ^ e))).mul rootPower)
    (NamedEquivalent.refl _) inner).trans (combineExact tangent (jacobian * (raw * inverseFactor ^ e)) rootPower)
  let pole := parameter ^ parameterPole input order
  let numerator := poweredNumerator input order parameter
  have poleNonzero : pole ≠ 0 := ExplicitField.pow_ne_zero_of_ne_zero nonzero _
  have oneNonzero : (1 : Canonical) ≠ 0 := by decide +kernel
  have inverseOne := ExplicitField.mul_inv_cancel (1 : Canonical) oneNonzero
  rewrite [one_mul] at inverseOne
  have scalar := pullback_mul_parameterPole input order bound parameter 1 nonzero oneNonzero
  change pullback input parameter 1 * pole = numerator * (1 : Canonical)⁻¹ ^ e at scalar
  rewrite [inverseOne, one_pow, mul_one] at scalar
  have totalEq : total = pullback input parameter 1 := by
    change tangent * (jacobian * (raw * inverseFactor ^ e)) =
      tangent * (jacobian * (input.scale * input.numerator.eval w⁻¹ / affineOrdinate curve parameter 1 ^ e))
    have ordinate : affineOrdinate curve parameter 1 = affineScale * regularScale := by
      change affineScale * (regularScale * 1) = _
      rewrite [mul_one]
      rfl
    rewrite [show raw = input.scale * input.numerator.eval w⁻¹ from cached.reading.property,
      ordinate, ExplicitField.div_eq_mul_inv,
      ExplicitField.inverse_pow_nonzero (ExplicitField.mul_ne_zero affineNonzero regularNonzero) e,
      Inverse.inverse_product affineNonzero regularNonzero]
    rfl
  have coefficient : total = numerator * pole⁻¹ := by
    apply ExplicitField.eq_of_mul_eq_mul_right poleNonzero
    rewrite [totalEq, scalar, mul_assoc, mul_comm pole⁻¹ pole, ExplicitField.mul_inv_cancel pole poleNonzero, mul_one]
    rfl
  exact NamedEquivalent.transport (congrArg CoherentNamed.name originalChannel.symm)
    (congrArg (fun value : Canonical => ((Coherence.exact value).mul rootPower).name) coefficient) factored

/-- The exact scalar numerator after moving the repeated regular root pairs into the original cap polynomial.

The cleared coefficient and cap denominator are the same ones used by
the powered pullback. Each removed denominator pair contributes the
inverse of the displayed polynomial value, with the original regular
root retained as the remaining denominator.
-/
@[expose] def quotientNumerator (cap : ReciprocalInnerInverse.Data curve collar)
    (input : OddPowerDifferential curve.polynomial) (order : Nat) (parameter : Canonical) : Canonical :=
  (poweredNumerator input order parameter * (parameter ^ parameterPole input order)⁻¹) *
    (cap.polynomial.eval (Primitives.point curve parameter))⁻¹ ^ input.denominatorPairs

/-- The actual cap coefficient with arbitrary denominator pairs agrees with one quotient on its original regular root.

The stored affine and reciprocal preparations supply the powered pullback.
The original model root's square and guarded polynomial evaluation then
move all paired factors into the exact scalar numerator. Both numerical
channels keep the same signed regular root.
-/
def powered_quotient_equivalent (prepared : Preparation cap parameter inside)
    (cached : Coefficient input prepared) (order : Nat) (nonzero : parameter ≠ 0)
    (bound : (input.numerator.scale input.scale).natDegree ≤ clearingDegree input order) :
    NamedEquivalent cached.channel.name
      (div (Coherence.exact (quotientNumerator cap input order parameter))
        prepared.regular.certificate.value prepared.regular.certificate.apart).name := by
  let root := prepared.regular.certificate.value
  let apart := prepared.regular.certificate.apart
  let reciprocal := div (Coherence.exact 1) root apart
  let regular := cap.polynomial.eval (Primitives.point curve parameter)
  let scalar := poweredNumerator input order parameter * (parameter ^ parameterPole input order)⁻¹
  let factor := regular⁻¹ ^ input.denominatorPairs
  have polynomialNonzero := InverseModelRootChannels.parameter_nonzero cap.model
    (Primitives.point curve parameter) inside
  have odd := Power.reciprocalOdd_inverse root reciprocal apart rfl regular prepared.regular.certificate.square
    polynomialNonzero input.denominatorPairs
  have expanded := coherentMul_respects (Coherence.exact scalar) (Coherence.exact scalar)
    (Power.namedPower reciprocal input.denominatorExponent) ((Coherence.exact factor).mul reciprocal)
    (NamedEquivalent.refl _) odd
  have grouped := combineExact scalar factor reciprocal
  have quotient := ReciprocalRootNames.constant_mul_quotient (scalar * factor) 1 root apart
  rw [mul_one] at quotient
  exact (power_pullback prepared cached order nonzero bound).trans
    (expanded.trans (grouped.trans quotient))

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.FormReadings.Coefficient

end
