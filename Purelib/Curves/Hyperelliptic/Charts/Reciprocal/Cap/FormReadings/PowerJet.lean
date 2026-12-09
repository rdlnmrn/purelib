module

public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.FormReadings.Power
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.RootCoordinates
import Purelib.Approximation.Gaussian.Arithmetic.Distributive
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Algebra.Field.ExplicitField
import Purelib.Data.Gaussian.Norm.Power
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Reciprocal
import Purelib.Tactic.Ring
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Bounds
import Purelib.Approximation.Gaussian.Name.Coherent.Power.Expansion

/-! # Arbitrary-order coherent jet expansions on the same retained cap roots -/

public section

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.FormReadings.Coefficient

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives.OddPower
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic (OddPowerDifferential)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence (coherentMul_respects)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Polynomial.Dense.Basic.DensePolynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Geometry.Rational (Box)

variable {genus : Nat} {curve : HyperellipticCurve genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap : ReciprocalInnerInverse.Data curve collar}
  {parameter : Canonical} {inside : collar.box.Contains (Primitives.point curve parameter)}
  {input : OddPowerDifferential curve.polynomial}

/-- The exact finite Laurent table over the same signed origin root. -/
@[expose] def poweredPrincipal (input : OddPowerDifferential curve.polynomial) (order : Nat)
    (jet : CoefficientPolynomial) (origin : Owners.Point cap 0) (parameter : Canonical) : CoherentNamed :=
  let scalar := Evaluation.eval (parameterTable input order jet) parameter *
    (parameter ^ parameterPole input order)⁻¹
  let originInverse := div (Coherence.exact 1) origin.certificate.value origin.certificate.apart
  (Coherence.exact scalar).mul (Power.namedPower originInverse input.denominatorExponent)

/-- The original pulled form equals its literal Laurent principal channel and one retained regular correction. -/
abbrev PoweredJetExpansion {prepared : Preparation cap parameter inside} (cached : Coefficient input prepared)
    (order : Nat) (jet : CoefficientPolynomial) (origin : Owners.Point cap 0) :=
  (correction : CoherentNamed) ×
    NamedEquivalent cached.channel.name ((poweredPrincipal input order jet origin parameter).add correction).name

set_option genInjectivity false in
/-- One uniform square and the retained coefficient bounds of an original powered cap expansion.

The existing inverse-jet holder pays the unscaled remainder. The two
Horner folds retain the same finite inverse jet and the literal padded,
scaled affine numerator on the original collar.
-/
structure PoweredJetBounds (input : OddPowerDifferential curve.polynomial) (order : Nat)
    (origin : Owners.Point cap 0) (jet : Owners.Point.JetAtOrder curve (jetOrder input order))
    (remainder : InverseSquareRoot.ResidualFactor (InfinityCoefficients.radicand curve)
      (jetOrder input order) jet.val) where
  /-- The positive radius of the admissible square for the inverse-jet remainder bound. -/
  radius : Rational
  /-- The admissible square radius is strictly positive. -/
  radius_positive : 0 < radius
  /-- The uniform positive upper ceiling on the unscaled inverse-jet error. -/
  errorUpper : Rational
  /-- The unscaled inverse-jet error ceiling is strictly positive. -/
  errorUpper_positive : 0 < errorUpper
  /-- The uniform finite tail bound on the guarded inverse-jet error over the admissible square. -/
  errorBound : RootCoordinates.JetErrorBound origin jet remainder radius radius_positive.le errorUpper
  /-- The retained Horner bounds of the finite inverse jet on the original collar box. -/
  jetBounds : InfinityCoefficients.JetAtOrder.Bounds jet collar.box
  /-- The retained Horner norm bounds of the padded scaled affine numerator on the original collar box. -/
  paddedBounds : Bounds.Horner
  /-- The retained padded-numerator bounds equal the literal dense Horner norm-bound factory. -/
  paddedBounds_eq : paddedBounds = Dense.Gaussian.Bounds.Box.denseHornerNormBounds
    (Reciprocal.padded (input.numerator.scale input.scale) (clearingDegree input order)) collar.box

/-- Compute the same suitable square and original Horner folds once for every local powered observation. -/
def preparePoweredJetBounds (input : OddPowerDifferential curve.polynomial) (order : Nat)
    (origin : Owners.Point cap 0) (jet : Owners.Point.JetAtOrder curve (jetOrder input order))
    (remainder : InverseSquareRoot.ResidualFactor (InfinityCoefficients.radicand curve)
      (jetOrder input order) jet.val) :
    PoweredJetBounds input order origin jet remainder :=
  let error := RootCoordinates.prepareJetErrorBound origin jet remainder
  let padded := Reciprocal.padded (input.numerator.scale input.scale) (clearingDegree input order)
  ⟨error.1.val, error.1.property, error.2.1.val, error.2.1.property, error.2.2,
    InfinityCoefficients.JetAtOrder.bounds jet collar.box,
    Dense.Gaussian.Bounds.Box.denseHornerNormBounds padded collar.box, rfl⟩

namespace PoweredJetBounds

variable {order : Nat} {origin : Owners.Point cap 0} {jet : Owners.Point.JetAtOrder curve (jetOrder input order)}
  {remainder : InverseSquareRoot.ResidualFactor (InfinityCoefficients.radicand curve) (jetOrder input order) jet.val}

/-- A process ceiling for the actual jet divided by its original signed origin root. -/
private def principalCenter (setup : PoweredJetBounds input order origin jet remainder) : Rational :=
  setup.jetBounds.val.value / origin.certificate.apart.certificate.lowerSq

/-- A process ceiling for the exact cleared coefficient, including the original chart tangent degree. -/
private def numeratorCenter (setup : PoweredJetBounds input order origin jet remainder) : Rational :=
  Norm.Basic.normSq (Primitives.degree curve : Canonical) * setup.paddedBounds.value

/-- The principal quotient's original sample-tail budget on the admissible square. -/
private def principalUpper (setup : PoweredJetBounds input order origin jet remainder) : Rational :=
  TailBound.centerUpper setup.principalCenter

/-- The original inverse root is bounded through its exact principal plus error identity on the unit square. -/
private def sourceUpper (setup : PoweredJetBounds input order origin jet remainder) : Rational :=
  2 * (1 + TailBound.sumUpper setup.principalUpper
    (TailBound.productUpper (TailBound.centerUpper 1) (setup.errorUpper + 1)))

/-- The uniform squared correction budget for the original powered expansion and its exact cleared numerator. -/
def upper (setup : PoweredJetBounds input order origin jet remainder) : Rational :=
  TailBound.productUpper (TailBound.centerUpper setup.numeratorCenter)
    (Power.FactoredDifference.bounds setup.sourceUpper setup.principalUpper (setup.errorUpper + 1)
      input.denominatorExponent).2

/-- The computed uniform correction budget is positive before a circle radius is selected. -/
theorem upper_positive (setup : PoweredJetBounds input order origin jet remainder) : 0 < setup.upper := by
  have principalPositive : 0 < setup.principalUpper :=
    TailBound.centerUpper_positive (Fraction.Order.Field.div_nonneg_direct setup.jetBounds.value_nonnegative
      origin.certificate.apart.certificate.positive.le)
  have errorPositive : 0 < setup.errorUpper + 1 :=
    add_pos_of_pos_of_nonneg_direct setup.errorUpper_positive (by decide +kernel)
  have polePositive : 0 < TailBound.centerUpper 1 := TailBound.centerUpper_positive (by decide +kernel)
  have sourcePositive : 0 < setup.sourceUpper :=
    mul_pos_direct (by decide +kernel)
      (add_pos_of_pos_of_nonneg_direct (by decide +kernel)
        (TailBound.sumUpper_positive principalPositive.le
          (TailBound.productUpper_positive polePositive.le errorPositive.le).le).le)
  have paddedNonnegative : 0 ≤ setup.paddedBounds.value := by
    rewrite [setup.paddedBounds_eq]
    exact (Dense.Gaussian.Bounds.Box.denseHornerNormBounds_nonneg _ _).1
  exact TailBound.productUpper_positive
    (TailBound.centerUpper_positive (mul_nonneg_direct (Norm.Basic.normSq_nonneg _) paddedNonnegative)).le
    (Power.FactoredDifference.bounds_positive sourcePositive.le principalPositive.le errorPositive.le
      input.denominatorExponent).2.le

end PoweredJetBounds

section Expansion

variable (prepared : Preparation cap parameter inside) (cached : Coefficient input prepared)
    (order : Nat) (nonzero : parameter ≠ 0)
    (bound : (input.numerator.scale input.scale).natDegree ≤ clearingDegree input order)
    (regular : Owners.Point cap (Primitives.point curve parameter))
    (certificateEq : prepared.regular.certificate = regular.certificate)
    (origin : Owners.Point cap 0) (jet : Owners.Point.JetAtOrder curve (jetOrder input order))
    (remainder : InverseSquareRoot.ResidualFactor (InfinityCoefficients.radicand curve)
      (jetOrder input order) jet.val)
    (coefficientCache : { value : Canonical // value = Evaluation.eval jet.val (Primitives.point curve parameter) })
    (residualCache : { value : Canonical //
      value = Evaluation.eval remainder.val (Primitives.point curve parameter) })
    (factor : Division.Prepared (origin.certificate.value.add
      (prepared.regular.certificate.value.mul (Coherence.exact coefficientCache.val))))

set_option cleanup.letToHave false in
/-- Use a supplied factory for the original factored power in the same finite cap expansion. -/
private def powerJetWith
    (principal : { value : CoherentNamed // value = poweredPrincipal input order jet.val origin parameter } :=
      ⟨poweredPrincipal input order jet.val origin parameter, rfl⟩)
    (result : CoherentNamed → Type)
    (withPower : (multiplier : { value : Canonical // value = poweredNumerator input order parameter }) →
      (retained : Owners.Point.JetRemainder regular ⟨prepared.regular.certificate, certificateEq⟩
        origin jet remainder coefficientCache residualCache factor) →
      let source := div (Coherence.exact 1) prepared.regular.certificate.value prepared.regular.certificate.apart
      let base := div (Coherence.exact coefficientCache.val) origin.certificate.value origin.certificate.apart
      let pole := Coherence.exact (parameter ^ parameterPole input order)
      (identity : NamedEquivalent source.name (base.add (pole.mul retained.error)).name) →
      (power : { value : Power.FactoredDifference source base pole input.denominatorExponent //
        value = Power.FactoredDifference.build source base pole retained.error identity input.denominatorExponent }) ×
        result ((Coherence.exact multiplier.val).mul power.val.correction)) :
    (expanded : PoweredJetExpansion cached order jet.val origin) × result expanded.1 := by
  let w := Primitives.point curve parameter
  let pole := parameter ^ parameterPole input order
  let retained := regular.inverseJetRemainderAtOrder ⟨prepared.regular.certificate, certificateEq⟩ origin jet remainder
    coefficientCache residualCache factor
  let value := coefficientCache.val
  let originInv := div (Coherence.exact 1) origin.certificate.value origin.certificate.apart
  let base := div (Coherence.exact value) origin.certificate.value origin.certificate.apart
  let rootInv := div (Coherence.exact 1) prepared.regular.certificate.value prepared.regular.certificate.apart
  let e := input.denominatorExponent
  let rootPower := Power.namedPower rootInv e
  let originPower := Power.namedPower originInv e
  let multiplier := poweredNumerator input order parameter
  let scalar := multiplier * pole⁻¹
  have poleEq : w ^ (jetOrder input order + 1) = pole := by
    change (parameter ^ Primitives.degree curve) ^ (jetOrder input order + 1) = _
    rewrite [← pow_mul]
    rfl
  have same : NamedEquivalent rootInv.name (base.add ((Coherence.exact pole).mul retained.error)).name :=
    NamedEquivalent.transport rfl
      (congrArg (fun p : Canonical => (base.add ((Coherence.exact p).mul retained.error)).name) poleEq)
      retained.equivalent
  let expanded := withPower ⟨multiplier, rfl⟩ retained same
  let powered := expanded.1.val
  have compared : NamedEquivalent rootPower.name
      ((Power.namedPower base e).add ((Coherence.exact pole).mul powered.correction)).name :=
    NamedEquivalent.transport (congrArg CoherentNamed.name powered.left_eq)
      (congrArg (fun principal : CoherentNamed =>
        (principal.add ((Coherence.exact pole).mul powered.correction)).name) powered.right_eq) powered.equivalent
  have baseEq := ReciprocalRootNames.constant_mul_quotient value 1 origin.certificate.value origin.certificate.apart
  rewrite [mul_one] at baseEq
  have lead := (Power.namedPower_respects base ((Coherence.exact value).mul originInv) baseEq.symm e).trans
    (Power.namedPower_exact_mul value originInv e)
  have scaledLead := (coherentMul_respects (Coherence.exact scalar) (Coherence.exact scalar)
    (Power.namedPower base e) ((Coherence.exact (value ^ e)).mul originPower)
    (NamedEquivalent.refl _) lead).trans (combineExact scalar (value ^ e) originPower)
  have poleNonzero : pole ≠ 0 := ExplicitField.pow_ne_zero_of_ne_zero nonzero _
  have correctionScalar : scalar * pole = multiplier := by
    change (multiplier * pole⁻¹) * pole = multiplier
    rewrite [mul_assoc, mul_comm pole⁻¹ pole, ExplicitField.mul_inv_cancel pole poleNonzero, mul_one]
    rfl
  have principalScalar : scalar * value ^ e =
      Evaluation.eval (parameterTable input order jet.val) parameter * pole⁻¹ := by
    rewrite [parameterTable_eval, ← coefficientCache.property]
    change (multiplier * pole⁻¹) * value ^ e = (multiplier * value ^ e) * pole⁻¹
    ring1
  let correction := (Coherence.exact multiplier).mul powered.correction
  have scaledTail := combineExact scalar pole powered.correction
  have left := NamedEquivalent.transport rfl
    ((congrArg (fun value : Canonical => ((Coherence.exact value).mul originPower).name) principalScalar).trans
      (congrArg CoherentNamed.name principal.property.symm)) scaledLead
  have right := NamedEquivalent.transport rfl
    (congrArg (fun value : Canonical => ((Coherence.exact value).mul powered.correction).name) correctionScalar)
      scaledTail
  have start := power_pullback prepared cached order nonzero bound
  change NamedEquivalent cached.channel.name ((Coherence.exact scalar).mul rootPower).name at start
  have next := coherentMul_respects (Coherence.exact scalar) (Coherence.exact scalar) rootPower
    ((Power.namedPower base e).add ((Coherence.exact pole).mul powered.correction)) (NamedEquivalent.refl _) compared
  have distributed := Arithmetic.Distributive.coherentMul_add_left (Coherence.exact scalar)
    (Power.namedPower base e) ((Coherence.exact pole).mul powered.correction)
  have joined := coherentAdd_respects ((Coherence.exact scalar).mul (Power.namedPower base e))
    principal.val ((Coherence.exact scalar).mul ((Coherence.exact pole).mul powered.correction)) correction left right
  have restore := congrArg (fun value : CoherentNamed => (value.add correction).name) principal.property
  exact ⟨⟨correction, start.trans (next.trans (distributed.trans (NamedEquivalent.transport rfl restore joined)))⟩,
    expanded.2⟩

/-- Expand the original prepared odd-power cap form on the same regular and origin roots.

The given factor prepares the inverse-root error. Its omitted power
cancels the original finite pole before the cleared numerator scales the
correction. The optional principal cache retains the original finite table
reading shared with the observation.
-/
def powerJet
    (principal : { value : CoherentNamed // value = poweredPrincipal input order jet.val origin parameter } :=
      ⟨poweredPrincipal input order jet.val origin parameter, rfl⟩) :
    PoweredJetExpansion cached order jet.val origin :=
  (powerJetWith prepared cached order nonzero bound regular certificateEq origin jet remainder
    coefficientCache residualCache factor principal (fun _ => Unit) fun _ retained identity =>
      ⟨⟨Power.FactoredDifference.build _ _ _ retained.error identity input.denominatorExponent, rfl⟩, ()⟩).1

/-- Expand one original cap reading with a uniform tail bound on its same regular correction.

The original unscaled jet remainder pays the input error. A bound on the
exact omitted power and the principal quotient pays the original inverse
root by its retained comparison. The same finite powered difference is
then consumed by the expansion, with the actual cleared numerator used
for the final magnitude bound.
-/
def powerJetBounded
    (setup : PoweredJetBounds input order origin jet remainder)
    (unitBound : Norm.Basic.normSq parameter ≤ 1)
    (near : (Box.symmetric setup.radius setup.radius_positive.le).Contains (Primitives.point curve parameter))
    (principal : { value : CoherentNamed // value = poweredPrincipal input order jet.val origin parameter } :=
      ⟨poweredPrincipal input order jet.val origin parameter, rfl⟩) :
    (expanded : PoweredJetExpansion cached order jet.val origin) × TailBound expanded.1 setup.upper := by
  refine powerJetWith prepared cached order nonzero bound regular certificateEq origin jet remainder
    coefficientCache residualCache factor principal (fun value => TailBound value setup.upper) ?_
  intro multiplier retained
  dsimp only
  intro identity
  let point := Primitives.point curve parameter
  let lower := origin.certificate.apart.certificate.lowerSq
  let base := div (Coherence.exact coefficientCache.val) origin.certificate.value origin.certificate.apart
  let source := div (Coherence.exact 1) prepared.regular.certificate.value prepared.regular.certificate.apart
  let pole := Coherence.exact (parameter ^ parameterPole input order)
  let errorBound := setup.errorBound point regular ⟨prepared.regular.certificate, certificateEq⟩ coefficientCache
    residualCache factor retained near 0 0 1 (by decide +kernel)
  have jetRead : Norm.Basic.normSq coefficientCache.val ≤ setup.jetBounds.val.value :=
    (congrArg Norm.Basic.normSq coefficientCache.property).trans_le (setup.jetBounds.value_le inside)
  have baseCenter : base.name.process.centerBound ≤ setup.principalCenter := by
    change Norm.Basic.normSq coefficientCache.val / lower ≤ setup.jetBounds.val.value / lower
    exact Fraction.Order.Field.divide_mono jetRead origin.certificate.apart.certificate.positive
  let baseBound := TailBound.ofCenter base setup.principalCenter baseCenter
  have poleCenter : pole.name.process.centerBound ≤ 1 := by
    change Norm.Basic.normSq (parameter ^ parameterPole input order) ≤ 1
    rewrite [Norm.Power.normSq_pow]
    have bounded := pow_le_pow_direct (Norm.Basic.normSq_nonneg _) unitBound (parameterPole input order)
    rewrite [one_pow] at bounded
    exact bounded
  let poleBound := TailBound.ofCenter pole 1 poleCenter
  let sourceBound := TailBound.transport identity (baseBound.add (poleBound.mul errorBound))
  let powered := Power.FactoredDifference.buildBounded source base pole retained.error identity
    sourceBound baseBound errorBound input.denominatorExponent
  have multiplierCenter : (Coherence.exact multiplier.val).name.process.centerBound ≤ setup.numeratorCenter := by
    change Norm.Basic.normSq multiplier.val ≤ _
    rewrite [multiplier.property, poweredNumerator, Norm.Basic.normSq_mul, Norm.Basic.normSq_neg]
    apply mul_le_mul_of_nonneg_left_direct _ (Norm.Basic.normSq_nonneg _)
    rewrite [setup.paddedBounds_eq]
    exact Dense.Gaussian.Bounds.Box.normSq_eval_le_denseEvalNormBound _ inside
  let multiplierBound := TailBound.ofCenter (Coherence.exact multiplier.val) setup.numeratorCenter multiplierCenter
  exact ⟨powered.1, multiplierBound.mul powered.2.2⟩

end Expansion

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.FormReadings.Coefficient

end
