module

public import Purelib.Curves.Hyperelliptic.Differentials.OddPower.Evaluation
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic
public import Purelib.Approximation.Gaussian.Equivalence.Observation
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalRootNames
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalRootNames.Sampling
import Purelib.Approximation.Gaussian.Process.Sampling
public import Purelib.Riemann.Normalization.InverseModelRootChannels
import Purelib.Riemann.Normalization.InverseModelRootChannels.Sampling
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.Semiring.Normalization
import Purelib.Tactic.Ring

/-!
# Finite observations of the actual cap-form coefficient

The same model samples prepare the regular root before any winding
attachment. The original cap parameter, its exact root scale and the
reciprocal-to-affine scale construct the actual numerical sheet once.
The complete original odd-power differential and both coordinate
Jacobians then supply one original finite process observation.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.FormReadings

open Purelib
open Purelib.Algebra.Field
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic (OddPowerDifferential)
open Purelib.Riemann.Normalization.InverseModelRootChannels
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence (coherentMul_respects)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Equivalence.Observation
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Data.Rat.Fraction (Rational)

variable {genus : Nat} {curve : HyperellipticCurve genus}
  {collar : ReciprocalExteriorCollar.Data curve}
  {cap : ReciprocalInnerInverse.Data curve collar}
  {parameter : Canonical} {inside : collar.box.Contains (Primitives.point curve parameter)}

/-- The cap's actual power-coordinate factor has the exact original reciprocal radicand.

The finite reciprocal polynomial identity uses the actual curve's
retained origin order, which is zero or one;
no square-root comparison or sheet selection is assumed.
-/
theorem radicand_eq (cap : ReciprocalInnerInverse.Data curve collar) (parameter : Canonical) :
    parameter ^ HyperellipticReciprocal.originOrder curve *
      parameter ^ HyperellipticReciprocal.originOrder curve *
        cap.polynomial.eval (Primitives.point curve parameter) =
          (HyperellipticReciprocal.polynomial curve).eval (Primitives.point curve parameter) := by
  rewrite [cap.polynomial_eq, HyperellipticReciprocal.polynomial_eval]
  dsimp only [Primitives.point, Primitives.degree]
  rcases (HyperellipticReciprocal.origin_factor curve).2 with regular | branch
  · rewrite [regular, pow_zero, pow_one]
    ring1
  · rewrite [branch, pow_one, pow_two]
    ring1

set_option genInjectivity false in
/-- The actual original regular preparation, reciprocal scale and affine scale at one cap parameter.

All three supplied caches retain their original dependent parents. The
coordinate is the original cap power map, and the signed power factor is
fixed before a numerical query. A winding attachment is not part of this
numerical presentation.
-/
structure Preparation (cap : ReciprocalInnerInverse.Data curve collar) (parameter : Canonical)
    (inside : collar.box.Contains (Primitives.point curve parameter))
    (factor : Canonical := parameter ^ HyperellipticReciprocal.originOrder curve) where
  /-- The retained original regular-model root preparation at the cap coordinate. -/
  regular : RootChannel.Preparation cap.model cap.model_small (Primitives.point curve parameter) inside
  /-- The retained reciprocal scaled root built from the regular certificate and cap factor. -/
  reciprocal : ReciprocalRootNames.ScaledRoot regular.certificate factor
    (HyperellipticReciprocal.polynomial curve) (Primitives.point curve parameter)
  /-- The retained affine scaled root built from the reciprocal certificate at the inverted coordinate. -/
  affine : ReciprocalRootNames.ScaledRoot reciprocal.certificate
    (((Primitives.point curve parameter)⁻¹) ^ (genus + 1))
    curve.polynomial (Primitives.point curve parameter)⁻¹

namespace Preparation

/-- A supplied whole reciprocal scaling of the same retained regular numerical root.

The existing dependent pair records its exact factor and original scaled
root, including its prepared denominator, square law, algebraic cache and
inverse. The regular numerical preparation is the literal source index.
-/
abbrev Scaling (regular : RootChannel.Preparation cap.model cap.model_small
    (Primitives.point curve parameter) inside) :=
  (factor : Canonical) × ReciprocalRootNames.ScaledRoot regular.certificate factor
    (HyperellipticReciprocal.polynomial curve) (Primitives.point curve parameter)

/-- Select the supplied exact scale index, retaining the canonical cap power when none is supplied. -/
abbrev factor {regular : RootChannel.Preparation cap.model cap.model_small
    (Primitives.point curve parameter) inside} (supplied : Option (Scaling regular)) : Canonical :=
  match supplied with
  | none => parameter ^ HyperellipticReciprocal.originOrder curve
  | some actual => actual.1

end Preparation

/-- Prepare the same original model root and both exact coordinate scalings once at a nonzero cap parameter.

A supplied whole reciprocal scale is consumed under its exact regular-root
parent. With no supplied scale, the original canonical reciprocal builder
runs unchanged; both branches build the affine scale from that retained
reciprocal certificate exactly once.
-/
@[expose] def prepare (cap : ReciprocalInnerInverse.Data curve collar) (parameter : Canonical)
    (nonzero : parameter ≠ 0) (inside : collar.box.Contains (Primitives.point curve parameter))
    (regular : RootChannel.Preparation cap.model cap.model_small (Primitives.point curve parameter) inside :=
      RootChannel.prepare cap.model cap.model_small (Primitives.point curve parameter) inside)
    (supplied : Option (Preparation.Scaling regular) := none) :
    Preparation cap parameter inside (Preparation.factor supplied) :=
  let reciprocal : ReciprocalRootNames.ScaledRoot regular.certificate (Preparation.factor supplied)
      (HyperellipticReciprocal.polynomial curve) (Primitives.point curve parameter) :=
    match supplied with
    | none => ReciprocalRootNames.ScaledRoot.build regular.certificate
        (parameter ^ HyperellipticReciprocal.originOrder curve)
        (Algebra.Field.ExplicitField.pow_ne_zero_of_ne_zero nonzero _)
        (HyperellipticReciprocal.polynomial curve) (Primitives.point curve parameter) (radicand_eq cap parameter)
    | some actual => actual.2
  let affine := ReciprocalRootNames.ScaledRoot.affine reciprocal.certificate
    (Algebra.Field.ExplicitField.pow_ne_zero_of_ne_zero nonzero _)
  ⟨regular, reciprocal, affine⟩

/-- Preparing both coordinate scalings retains the whole supplied original regular numerical cache. -/
theorem prepare_regular (cap : ReciprocalInnerInverse.Data curve collar) (parameter : Canonical)
    (nonzero : parameter ≠ 0) (inside : collar.box.Contains (Primitives.point curve parameter))
    (regular : RootChannel.Preparation cap.model cap.model_small (Primitives.point curve parameter) inside) :
    (prepare cap parameter nonzero inside regular).regular = regular := by
  unfold prepare
  rfl

/-- Supplying a whole scale retains that same scale and regular cache in the complete two-scale preparation. -/
theorem prepare_supplied (cap : ReciprocalInnerInverse.Data curve collar) (parameter : Canonical)
    (nonzero : parameter ≠ 0) (inside : collar.box.Contains (Primitives.point curve parameter))
    (regular : RootChannel.Preparation cap.model cap.model_small (Primitives.point curve parameter) inside)
    (actual : Preparation.Scaling regular) :
    prepare cap parameter nonzero inside regular (some actual) =
      ⟨regular, actual.2, ReciprocalRootNames.ScaledRoot.affine actual.2.certificate
        (Algebra.Field.ExplicitField.pow_ne_zero_of_ne_zero nonzero _)⟩ := (rfl)

variable {factor : Canonical}

namespace Preparation

/-- Read the same actual affine root certificate from the supplied two-scale presentation. -/
@[expose] def certificate (prepared : Preparation cap parameter inside factor) :
    Riemann.RootContinuation.CertifiedSquareRoot.Certificate
      (curve.polynomial.eval (Primitives.point curve parameter)⁻¹) := prepared.affine.certificate

end Preparation

set_option genInjectivity false in
/-- The retained scalar numerator and complete original affine-form channel with its actual cap Jacobian.

The original differential, same prepared sheet and parameter remain exact
indices. Both complete channels carry their actual defining equalities;
the original scalar numerator is evaluated once and passed to its original
numerical evaluator.
-/
structure Coefficient (differential : OddPowerDifferential curve.polynomial)
    (prepared : Preparation cap parameter inside factor) where
  /-- The retained original scalar numerator evaluation and its defining equality. -/
  reading : { value : Canonical //
    value = differential.scale * differential.numerator.eval (Primitives.point curve parameter)⁻¹ }
  /-- The cached original affine-form channel evaluated at the retained numerator and affine root. -/
  value : CoherentNamed
  /-- The cached affine-form channel equals the original differential evaluator at the retained numerator. -/
  value_eq : value = differential.value (Primitives.point curve parameter)⁻¹
    prepared.certificate.value prepared.certificate.apart reading
  /-- The complete actual cap-form channel retained with the original numerator and affine sheet. -/
  channel : CoherentNamed
  /-- The retained cap-form channel equals the exact cap tangent and Jacobian multiplying the affine form. -/
  pulled_eq : channel = (Coherence.exact (Primitives.tangent curve parameter)).mul
    ((Coherence.exact (-(((Primitives.point curve parameter)⁻¹) ^ 2))).mul value)

/-- Compute the complete original form and exact Jacobian from the supplied numerical presentation and scalar cache.

The optional scalar cache retains the displayed original numerator value.
Its default evaluates that same numerator once; a supplied value is passed
literally to the original differential evaluator.
-/
@[expose] def coefficient (differential : OddPowerDifferential curve.polynomial)
    (prepared : Preparation cap parameter inside factor)
    (retained : { value : Canonical //
      value = differential.scale * differential.numerator.eval (Primitives.point curve parameter)⁻¹ } :=
        ⟨differential.scale * differential.numerator.eval (Primitives.point curve parameter)⁻¹, rfl⟩) :
    Coefficient differential prepared :=
  let point := Primitives.point curve parameter
  let value := differential.value point⁻¹ prepared.certificate.value prepared.certificate.apart retained
  let jacobian := -((point⁻¹) ^ 2)
  let pulled := (Coherence.exact (Primitives.tangent curve parameter)).mul
    ((Coherence.exact jacobian).mul value)
  ⟨retained, value, rfl, pulled, rfl⟩

namespace Coefficient

/-- The retained complete coefficient is the original affine form with the original exact cap Jacobian. -/
theorem channel_eq {differential : OddPowerDifferential curve.polynomial}
    {prepared : Preparation cap parameter inside factor} (cached : Coefficient differential prepared) :
    cached.channel =
      (Coherence.exact (Primitives.tangent curve parameter)).mul
        ((Coherence.exact (-(((Primitives.point curve parameter)⁻¹) ^ 2))).mul
          (differential.value (Primitives.point curve parameter)⁻¹
            prepared.certificate.value prepared.certificate.apart)) := by
  exact cached.pulled_eq.trans (congrArg
    (fun value : CoherentNamed =>
      (Coherence.exact (Primitives.tangent curve parameter)).mul
        ((Coherence.exact (-(((Primitives.point curve parameter)⁻¹) ^ 2))).mul value))
    (cached.value_eq.trans
      (differential.value_reading _ prepared.certificate.value prepared.certificate.apart cached.reading)))

/-- The same retained whole form agrees with one quotient on its original regular model root.

The zero-pair evaluator uses the actual numerator cache and the two actual
stored scale preparations. The displayed cleared scalar identity moves
both scale factors into the numerator; it never chooses a sheet or drops
either original denominator guard.
-/
def quotient_equivalent {differential : OddPowerDifferential curve.polynomial}
    {prepared : Preparation cap parameter inside factor} (cached : Coefficient differential prepared)
    (pairs : differential.denominatorPairs = 0) (numerator : Canonical)
    (cleared : ((Primitives.point curve parameter)⁻¹) ^ (genus + 1) *
      (factor * numerator) =
      Primitives.tangent curve parameter * (-(((Primitives.point curve parameter)⁻¹) ^ 2) * cached.reading.val)) :
    NamedEquivalent cached.channel.name
      (div (Coherence.exact numerator) prepared.regular.certificate.value prepared.regular.certificate.apart).name := by
  let tangent := Primitives.tangent curve parameter
  let jacobian := -(((Primitives.point curve parameter)⁻¹) ^ 2)
  let affine := prepared.affine
  let reciprocal := prepared.reciprocal
  have original := differential.value_zero_pairs pairs (Primitives.point curve parameter)⁻¹
    affine.certificate.value affine.certificate.apart cached.reading
  have valueEq := cached.value_eq.trans
    (differential.value_reading _ affine.certificate.value affine.certificate.apart cached.reading)
  have actual := NamedEquivalent.transport (congrArg CoherentNamed.name valueEq.symm) rfl original
  have inner := coherentMul_respects (Coherence.exact jacobian) (Coherence.exact jacobian)
    cached.value (div (Coherence.exact cached.reading.val) affine.certificate.value affine.certificate.apart)
    (NamedEquivalent.refl _) actual
  have first := coherentMul_respects (Coherence.exact tangent) (Coherence.exact tangent)
    ((Coherence.exact jacobian).mul cached.value)
    ((Coherence.exact jacobian).mul
      (div (Coherence.exact cached.reading.val) affine.certificate.value affine.certificate.apart))
    (NamedEquivalent.refl _) inner
  have innerScalar := ReciprocalRootNames.constant_mul_quotient jacobian cached.reading.val
    affine.certificate.value affine.certificate.apart
  have second := coherentMul_respects (Coherence.exact tangent) (Coherence.exact tangent)
    ((Coherence.exact jacobian).mul
      (div (Coherence.exact cached.reading.val) affine.certificate.value affine.certificate.apart))
    (div (Coherence.exact (jacobian * cached.reading.val)) affine.certificate.value affine.certificate.apart)
    (NamedEquivalent.refl _) innerScalar
  have third := ReciprocalRootNames.constant_mul_quotient tangent (jacobian * cached.reading.val)
    affine.certificate.value affine.certificate.apart
  have fourth := ReciprocalRootNames.quotient_scaled reciprocal.certificate.value reciprocal.certificate.apart
    (((Primitives.point curve parameter)⁻¹) ^ (genus + 1)) (tangent * (jacobian * cached.reading.val))
    (factor * numerator) affine.prepared cleared
  have fifth := ReciprocalRootNames.quotient_scaled prepared.regular.certificate.value
    prepared.regular.certificate.apart factor (factor * numerator) numerator reciprocal.prepared rfl
  have body := first.trans (second.trans (third.trans (fourth.trans fifth)))
  exact NamedEquivalent.transport (congrArg CoherentNamed.name cached.pulled_eq.symm) rfl body

end Coefficient

set_option genInjectivity false in
/-- A finite original process request retaining the actual numerical presentation and whole cap-form coefficient. -/
structure Reading (differential : OddPowerDifferential curve.polynomial)
    (cap : ReciprocalInnerInverse.Data curve collar) (parameter : Canonical)
    (inside : collar.box.Contains (Primitives.point curve parameter)) (target : Rational)
    (factor : Canonical := parameter ^ HyperellipticReciprocal.originOrder curve) where
  /-- The retained two-scale numerical root preparation at the cap parameter. -/
  prepared : Preparation cap parameter inside factor
  /-- The retained complete cap-form coefficient evaluated on that prepared sheet. -/
  cached : Coefficient differential prepared
  /-- The actual original observation request of the supplied whole-form coefficient cache. -/
  request : Request cached.channel target

namespace Reading

/-- Observe the complete supplied coefficient on its exact prepared sheet and retain both whole caches.

The actual request is built once from that coefficient's original channel.
The scale remains the original preparation's index; the operation performs
no root preparation, coordinate scaling or winding attachment.
-/
@[expose] def observe (differential : OddPowerDifferential curve.polynomial)
    (cap : ReciprocalInnerInverse.Data curve collar) (parameter : Canonical)
    (inside : collar.box.Contains (Primitives.point curve parameter))
    (target : Rational) (positive : 0 < target)
    (prepared : Preparation cap parameter inside factor) (cached : Coefficient differential prepared) :
    Reading differential cap parameter inside target factor :=
  let observed := Request.build cached.channel target positive
  ⟨prepared, cached, observed⟩

/-- The complete supplied-sheet observation retains the exact preparation, coefficient and original request factory. -/
theorem observe_eq (differential : OddPowerDifferential curve.polynomial)
    (cap : ReciprocalInnerInverse.Data curve collar) (parameter : Canonical)
    (inside : collar.box.Contains (Primitives.point curve parameter))
    (target : Rational) (positive : 0 < target)
    (prepared : Preparation cap parameter inside factor) (cached : Coefficient differential prepared) :
    observe differential cap parameter inside target positive prepared cached =
      ⟨prepared, cached, Request.build cached.channel target positive⟩ := (rfl)

end Reading

/-- Pay one actual finite whole-form observation on the original cap coordinate and retained numerical sheet.

The original request refines that complete channel and retains its actual
state, witness and visible radius. No Laurent coefficient functional or
assumed successful pullback comparison replaces the observed program.
-/
@[expose] def read (differential : OddPowerDifferential curve.polynomial)
    (cap : ReciprocalInnerInverse.Data curve collar) (parameter : Canonical) (nonzero : parameter ≠ 0)
    (inside : collar.box.Contains (Primitives.point curve parameter))
    (target : Rational) (positive : 0 < target)
    (prepared : Preparation cap parameter inside := prepare cap parameter nonzero inside)
    (cached : Coefficient differential prepared := coefficient differential prepared) :
    Reading differential cap parameter inside target :=
  Reading.observe differential cap parameter inside target positive prepared cached

/-- The complete reading constructor retains both supplied caches and requests their same actual whole channel. -/
theorem read_eq (differential : OddPowerDifferential curve.polynomial)
    (cap : ReciprocalInnerInverse.Data curve collar) (parameter : Canonical) (nonzero : parameter ≠ 0)
    (inside : collar.box.Contains (Primitives.point curve parameter))
    (target : Rational) (positive : 0 < target)
    (prepared : Preparation cap parameter inside) (cached : Coefficient differential prepared) :
    read differential cap parameter nonzero inside target positive prepared cached =
      ⟨prepared, cached, Request.build cached.channel target positive⟩ := by
  exact Reading.observe_eq differential cap parameter inside target positive prepared cached

/-- The original reciprocal scale reads its terminal witness from its own prepared denominator. -/
private theorem canonicalReciprocalWitness (cap : ReciprocalInnerInverse.Data curve collar) (parameter : Canonical)
    (nonzero : parameter ≠ 0) (inside : collar.box.Contains (Primitives.point curve parameter))
    (regular : RootChannel.Preparation cap.model cap.model_small (Primitives.point curve parameter) inside)
    (index : Nat) :
    let name := (prepare cap parameter nonzero inside regular).reciprocal.certificate.value.name
    Process.Sampling.witnessAt name.process name.state index =
      (name.process.witness (name.process.refine name.state (Process.Sampling.refinementTarget index)
        (Process.Sampling.refinementTarget_pos index))).val :=
  ReciprocalRootNames.ScaledRoot.build_witnessAt regular.certificate
    (parameter ^ HyperellipticReciprocal.originOrder curve)
    (ExplicitField.pow_ne_zero_of_ne_zero nonzero _)
    (HyperellipticReciprocal.polynomial curve) (Primitives.point curve parameter) (radicand_eq cap parameter) index

/-- Read the original affine preparation equation from the original two-scale construction. -/
private theorem canonicalAffineScale (cap : ReciprocalInnerInverse.Data curve collar) (parameter : Canonical)
    (nonzero : parameter ≠ 0) (inside : collar.box.Contains (Primitives.point curve parameter))
    (regular : RootChannel.Preparation cap.model cap.model_small (Primitives.point curve parameter) inside)
    (prepared : Preparation cap parameter inside) (owner : prepared = prepare cap parameter nonzero inside regular) :
    let point := Primitives.point curve parameter
    let factor := (point⁻¹) ^ (genus + 1)
    have pointNonzero : point ≠ 0 := ExplicitField.pow_ne_zero_of_ne_zero nonzero _
    have factorNonzero := ExplicitField.pow_ne_zero_of_ne_zero
      (ExplicitField.inv_ne_zero pointNonzero) (genus + 1)
    prepared.affine.prepared = ReciprocalRootNames.prepareScaled factor factorNonzero
      prepared.reciprocal.certificate.value prepared.reciprocal.certificate.apart := by
  subst prepared
  exact ReciprocalRootNames.ScaledRoot.affine_prepared _ _

/-- The original coherent expression for one inverse sheet factor and its three exact coefficients. -/
private def zeroPairChannel (tangent jacobian numerator : Canonical)
    (root : CoherentNamed) (apart : Named.Apart root.name) : CoherentNamed :=
  (Coherence.exact tangent).mul ((Coherence.exact jacobian).mul
    ((Coherence.exact numerator).mul ((Coherence.exact 1).mul (div (Coherence.exact 1) root apart))))

/-- At zero pairs the complete coefficient has exactly one original denominator occurrence. -/
private theorem zeroPairChannel_eq (differential : OddPowerDifferential curve.polynomial)
    (point tangent jacobian : Canonical) (root : CoherentNamed) (apart : Named.Apart root.name)
    (numerator : {value : Canonical // value = differential.scale * differential.numerator.eval point})
    (pairs : differential.denominatorPairs = 0) :
    (Coherence.exact tangent).mul ((Coherence.exact jacobian).mul (differential.value point root apart numerator)) =
      zeroPairChannel tangent jacobian numerator.val root apart := by
  unfold OddPowerDifferential.value OddPowerDifferential.denominatorExponent
  rw [pairs]
  rfl

/-- The original zero-pair state retains its one affine denominator state. -/
private def zeroPairRootState (tangent jacobian numerator : Canonical)
    (root : CoherentNamed) (apart : Named.Apart root.name)
    (state : (zeroPairChannel tangent jacobian numerator root apart).name.process.State) :
    root.name.process.State :=
  let coordinates : Unit × Unit × Unit × Unit × Unit × root.name.process.State := state
  coordinates.2.2.2.2.2

/-- Apply the original ordered scalar operations to the chosen denominator witness. -/
private def zeroPairValue (tangent jacobian numerator rootValue : Canonical) : Canonical :=
  tangent * (jacobian * (numerator * (1 * (1 / rootValue))))

/-- The original paired witness reads that same denominator and performs the original scalar operations. -/
private theorem zeroPairWitness_eq (tangent jacobian numerator : Canonical)
    (root : CoherentNamed) (apart : Named.Apart root.name)
    (state : (zeroPairChannel tangent jacobian numerator root apart).name.process.State) :
    ((zeroPairChannel tangent jacobian numerator root apart).name.process.witness state).val =
      zeroPairValue tangent jacobian numerator
        (root.name.process.witness (zeroPairRootState tangent jacobian numerator root apart state)).val := (rfl)

/-- Read the exact regular preparation retained under the two canonical scales. -/
private theorem canonicalRegular (cap : ReciprocalInnerInverse.Data curve collar) (parameter : Canonical)
    (nonzero : parameter ≠ 0) (inside : collar.box.Contains (Primitives.point curve parameter))
    (regular : RootChannel.Preparation cap.model cap.model_small (Primitives.point curve parameter) inside)
    (prepared : Preparation cap parameter inside) (owner : prepared = prepare cap parameter nonzero inside regular) :
    prepared.regular = regular :=
  (congrArg (fun value : Preparation cap parameter inside => value.regular) owner).trans
    (prepare_regular cap parameter nonzero inside regular)

/-- The original reciprocal scale retains its own prepared product on the actual regular root. -/
private theorem canonicalReciprocalScale (cap : ReciprocalInnerInverse.Data curve collar) (parameter : Canonical)
    (nonzero : parameter ≠ 0) (inside : collar.box.Contains (Primitives.point curve parameter))
    (regular : RootChannel.Preparation cap.model cap.model_small (Primitives.point curve parameter) inside)
    (prepared : Preparation cap parameter inside) (owner : prepared = prepare cap parameter nonzero inside regular) :
    prepared.reciprocal.prepared = ReciprocalRootNames.prepareScaled
      (parameter ^ HyperellipticReciprocal.originOrder curve)
      (ExplicitField.pow_ne_zero_of_ne_zero nonzero _)
      prepared.regular.certificate.value prepared.regular.certificate.apart := by
  cases owner
  rfl

/-- Read the same zero-pair coefficient witness using the retained reciprocal scale's terminal state.

The original paired state supplies the affine sample index. Both original
scaled preparations and the saved coefficient stay in the receiving
request, and the equality identifies the entire Gaussian reading. -/
private def canonicalCoefficientWitness (differential : OddPowerDifferential curve.polynomial)
    (cap : ReciprocalInnerInverse.Data curve collar) (parameter : Canonical) (nonzero : parameter ≠ 0)
    (inside : collar.box.Contains (Primitives.point curve parameter))
    (regular : RootChannel.Preparation cap.model cap.model_small (Primitives.point curve parameter) inside)
    (prepared : Preparation cap parameter inside) (owner : prepared = prepare cap parameter nonzero inside regular)
    (cached : Coefficient differential prepared) (pairs : differential.denominatorPairs = 0)
    (state : cached.channel.name.process.State)
    (regularOwner : Option (PLift (regular = RootChannel.prepare cap.model cap.model_small
      (Primitives.point curve parameter) inside))) :
    {value : Canonical // value = (cached.channel.name.process.witness state).val} := by
  let point := Primitives.point curve parameter
  let tangent := Primitives.tangent curve parameter
  let jacobian := -((point⁻¹) ^ 2)
  let numerator := cached.reading.val
  let affine := prepared.certificate
  let reciprocal := prepared.reciprocal.certificate
  let literal := zeroPairChannel tangent jacobian numerator affine.value affine.apart
  have assembled := cached.pulled_eq.trans (congrArg (fun value : CoherentNamed =>
    (Coherence.exact tangent).mul ((Coherence.exact jacobian).mul value)) cached.value_eq)
  have same : cached.channel = literal :=
    assembled.trans
      (zeroPairChannel_eq differential point⁻¹ tangent jacobian affine.value affine.apart cached.reading pairs)
  let processEq := congrArg (fun channel : CoherentNamed => channel.name.process) same
  let projected := Process.Sampling.castState processEq state
  let affineState := zeroPairRootState tangent jacobian numerator affine.value affine.apart projected
  have pointNonzero : point ≠ 0 := ExplicitField.pow_ne_zero_of_ne_zero nonzero _
  let scale := (point⁻¹) ^ (genus + 1)
  have scaleNonzero := ExplicitField.pow_ne_zero_of_ne_zero
    (ExplicitField.inv_ne_zero pointNonzero) (genus + 1)
  have terminal (index : Nat) :
      let name := reciprocal.value.name
      Process.Sampling.witnessAt name.process name.state index =
        (name.process.witness (name.process.refine name.state (Process.Sampling.refinementTarget index)
          (Process.Sampling.refinementTarget_pos index))).val := by
    have nameEq := congrArg (fun value : Preparation cap parameter inside => value.reciprocal.certificate.value.name)
      owner
    exact nameEq.symm ▸ canonicalReciprocalWitness cap parameter nonzero inside regular index
  let affineOwner := canonicalAffineScale cap parameter nonzero inside regular prepared owner
  let selected := match regularOwner with
    | none => ReciprocalRootNames.preparedScaleWitness scale scaleNonzero reciprocal.value reciprocal.apart
        prepared.affine.prepared affineOwner terminal affineState
    | some ⟨canonical⟩ =>
      let original := prepared.regular
      have originalEq := (canonicalRegular cap parameter nonzero inside regular prepared owner).trans canonical
      let factor := parameter ^ HyperellipticReciprocal.originOrder curve
      have factorNonzero := ExplicitField.pow_ne_zero_of_ne_zero nonzero (HyperellipticReciprocal.originOrder curve)
      let readReciprocal :=
        ReciprocalRootNames.readPreparedScaleWitness factor factorNonzero original.certificate.value
          original.certificate.apart prepared.reciprocal.prepared
          (canonicalReciprocalScale cap parameter nonzero inside regular prepared owner)
          (original.readWitness originalEq)
      ReciprocalRootNames.preparedScaleWitnessWith scale scaleNonzero reciprocal.value reciprocal.apart
        prepared.affine.prepared affineOwner readReciprocal affineState
  let coefficientValue := zeroPairValue tangent jacobian numerator
  refine ⟨coefficientValue selected.val, ?_⟩
  have expanded := zeroPairWitness_eq tangent jacobian numerator affine.value affine.apart projected
  have transport {first last : Process} (equal : first = last) (original : first.State) :
      (last.witness (Process.Sampling.castState equal original)).val = (first.witness original).val := by
    cases equal
    rfl
  exact (congrArg coefficientValue selected.property).trans (expanded.symm.trans (transport processEq state))

/-- Observe the original coefficient with the same native request and its retained canonical scales.

A zero-pair reading uses the terminal reciprocal witness. Other pair
counts use the original whole coefficient reader. Both branches retain the
supplied preparation and complete coefficient. -/
def readWithCanonicalWitness (differential : OddPowerDifferential curve.polynomial)
    (cap : ReciprocalInnerInverse.Data curve collar) (parameter : Canonical) (nonzero : parameter ≠ 0)
    (inside : collar.box.Contains (Primitives.point curve parameter))
    (regular : RootChannel.Preparation cap.model cap.model_small (Primitives.point curve parameter) inside)
    (prepared : Preparation cap parameter inside) (owner : prepared = prepare cap parameter nonzero inside regular)
    (cached : Coefficient differential prepared) (target : Rational) (positive : 0 < target)
    (regularOwner : Option (PLift (regular = RootChannel.prepare cap.model cap.model_small
      (Primitives.point curve parameter) inside)) := none) :
    Reading differential cap parameter inside target :=
  if pairs : differential.denominatorPairs = 0 then
    ⟨prepared, cached,
      Request.buildWithWitness cached.channel target positive
        (fun state =>
          canonicalCoefficientWitness differential cap parameter nonzero inside regular prepared owner cached pairs
            state regularOwner)⟩
  else read differential cap parameter nonzero inside target positive prepared cached

/-- The specialized witness preserves the whole original form reading and its request. -/
theorem readWithCanonicalWitness_eq (differential : OddPowerDifferential curve.polynomial)
    (cap : ReciprocalInnerInverse.Data curve collar) (parameter : Canonical) (nonzero : parameter ≠ 0)
    (inside : collar.box.Contains (Primitives.point curve parameter))
    (regular : RootChannel.Preparation cap.model cap.model_small (Primitives.point curve parameter) inside)
    (prepared : Preparation cap parameter inside) (owner : prepared = prepare cap parameter nonzero inside regular)
    (cached : Coefficient differential prepared) (target : Rational) (positive : 0 < target)
    (regularOwner : Option (PLift (regular = RootChannel.prepare cap.model cap.model_small
      (Primitives.point curve parameter) inside)) := none) :
    readWithCanonicalWitness differential cap parameter nonzero inside regular prepared owner cached target positive
      regularOwner =
      read differential cap parameter nonzero inside target positive prepared cached := by
  unfold readWithCanonicalWitness
  split
  · rw [read_eq, Request.buildWithWitness_eq]
  · rfl

namespace Reading

/-- The actual finite whole-form observation has the retained requested visible squared radius. -/
theorem radius_lt {differential : OddPowerDifferential curve.polynomial} {target : Rational}
    (reading : Reading differential cap parameter inside target factor) : reading.request.reading.radius < target :=
  reading.request.radius_lt

end Reading

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.FormReadings

end
