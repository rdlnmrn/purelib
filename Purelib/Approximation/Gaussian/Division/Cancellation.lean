module
import Purelib.Algebra.Field.ExplicitField
public import Purelib.Approximation.Gaussian.Name.Coherent.Division.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Division.Sample
import Purelib.Approximation.Gaussian.Name.Apart.Sampling
public import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
public import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Apart
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Multiplication.Bridge
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Gaussian.Name.Arithmetic
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Process.Coherence.Division
import Purelib.Approximation.Gaussian.Sequence
import Purelib.Approximation.Gaussian.Sequence.Coherence
import Purelib.Approximation.Gaussian.Sequence.Name
import Purelib.Data.Gaussian.Basic

open Purelib

open Purelib.Approximation

open Purelib.Approximation.Gaussian

open Purelib.Approximation.Gaussian.Arithmetic

open Purelib.Approximation.Gaussian.Equivalence

open Purelib.Approximation.Gaussian.Name

open Purelib.Approximation.Gaussian.Name.Basic

open Purelib.Approximation.Gaussian.Name.Coherent

open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product

open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed

open Purelib.Approximation.Gaussian.Name.Coherent.Division

open Purelib.Approximation.Gaussian.Sequence.Arithmetic.Multiplication

open Purelib.Approximation.Gaussian.Sequence.Name

section
@[expose] public section

/-!
# Riemann compatibility facade for operational quotient congruence

The general finite quotient construction and congruence theorem now live in
`Purelib.CCL.Progressive.DivisionCongruence`, below the Riemann layer. This module
retains the established Riemann names and the scalar-cancellation consequences
which use the broader operational field-law library.
-/

namespace Purelib.Approximation.Gaussian.Name.Apart.Sampling
end Purelib.Approximation.Gaussian.Name.Apart.Sampling

namespace Purelib.Approximation.Gaussian.Name.Coherent.Division.Sample
end Purelib.Approximation.Gaussian.Name.Coherent.Division.Sample

namespace Purelib.Approximation.Gaussian.Name.Coherent.Division.SampleEquivalence
end Purelib.Approximation.Gaussian.Name.Coherent.Division.SampleEquivalence

namespace Purelib.Approximation.Gaussian.Name.Coherent.Division.Equivalence
end Purelib.Approximation.Gaussian.Name.Coherent.Division.Equivalence

namespace Purelib.Approximation.Gaussian.Division.Cancellation

export Purelib.Approximation.Gaussian.Name.Apart.Sampling
  (sampled_lower sampled_nonzero)

export Purelib.Approximation.Gaussian.Name.Coherent.Division.Sample
  (sampledQuotientErrorScale sampledQuotientErrorScale_nonnegative sampledQuotientApproximation
    sampledQuotientApproximation_sample)

export Purelib.Approximation.Gaussian.Name.Coherent.Division.SampleEquivalence
  (commonLower commonLower_positive quotientComparisonCoefficient quotientComparisonCoefficient_nonnegative
    quotientComparisonTarget quotientComparisonTarget_positive quotientComparisonTarget_budget_lt
    sampledQuotientApproximation_respects)

export Purelib.Approximation.Gaussian.Name.Coherent.Division.Equivalence
  (coherentQuotientBridgeCoefficient coherentQuotientBridgeCoefficient_positive coherentQuotientBridgeTarget
    coherentQuotientBridgeTarget_positive coherentQuotientBridgeTarget_budget_lt coherentDiv_toSampled
    coherentDiv_respects)

/-- The actual apartness-certified reciprocal is a left operational inverse. The proof normalizes the quotient and
product to equal-index finite Gaussian samples and applies exact rational cancellation at each displayed index. -/
def reciprocal_mul_cancel (denominator :
  Coherent.CoherentNamed)
    (apart : Named.Apart denominator.name) :
    Gaussian.Equivalence.NamedEquivalent
      (CoherentNamed.mul
        (CoherentNamed.div
          (Coherence.exact 1)
          denominator apart)
        denominator).name
      (Coherence.exact 1).name := by
  let one := Coherence.exact 1
  let reciprocal := CoherentNamed.div
    one denominator apart
  let quotient := Sample.sampledQuotientApproximation one denominator apart
  let denominatorSource :=
    Sampling.approximation denominator.name
  let sampledReciprocal :=
    CoherentNamed.ofApproximation quotient
  let sampledDenominator :=
    CoherentNamed.ofApproximation denominatorSource
  have reciprocalEquivalent : Gaussian.Equivalence.NamedEquivalent reciprocal.name
      sampledReciprocal.name := by
    simpa only [reciprocal, one, sampledReciprocal,
      CoherentNamed.div,
      CoherentNamed.ofApproximation] using
      Equivalence.coherentDiv_toSampled one denominator apart
  have denominatorEquivalent : Gaussian.Equivalence.NamedEquivalent denominator.name
      sampledDenominator.name := by
    simpa only [sampledDenominator,
      CoherentNamed.ofApproximation] using
      Equivalence.named_toSamplingNamed denominator.name
  have replaceOperands : Gaussian.Equivalence.NamedEquivalent
      (CoherentNamed.mul
        reciprocal denominator).name
      (CoherentNamed.mul
        sampledReciprocal sampledDenominator).name :=
    Congruence.coherentMul_respects
      reciprocal sampledReciprocal denominator sampledDenominator
      reciprocalEquivalent denominatorEquivalent
  apply NamedEquivalent.trans replaceOperands
  have pointwise : Gaussian.Equivalence.NamedEquivalent
      (CoherentNamed.mul
        sampledReciprocal sampledDenominator).name
      (Sampling.approximation one.name).toNamed := by
    simpa only [sampledReciprocal, sampledDenominator,
      CoherentNamed.mul,
      CoherentNamed.ofApproximation] using
      Bridge.mulToNamed_equivalent_pointwise
        quotient denominatorSource
        (Sampling.approximation one.name) (by
          intro index
          rw [Sample.sampledQuotientApproximation_sample]
          exact (Algebra.Field.ExplicitField.div_mul_cancel _
            (Name.Apart.Sampling.sampled_nonzero denominator apart index)).symm)
  exact NamedEquivalent.trans pointwise
    (NamedEquivalent.symm
      (Equivalence.named_toSamplingNamed one.name))

end Purelib.Approximation.Gaussian.Division.Cancellation

end

public section

namespace Purelib.Approximation.Gaussian.Division.Cancellation

/-- Retain the actual quotient output and all three original equal-index comparison caches in finite cancellation.

The literal output and sampling equations tie every supplied cache to the
same original operands and apartness certificate. The finite product
comparison reads that output and reuses those sampled banks.
-/
def coherentDiv_mul_cancel_ofCaches (numerator denominator :
  Coherent.CoherentNamed)
    (apart : Named.Apart denominator.name) (output : CoherentNamed)
    (output_eq : output = CoherentNamed.div numerator denominator apart)
    (quotient numeratorSource denominatorSource : Gaussian.Sequence.ApproximationData)
    (quotient_eq : quotient = Sample.sampledQuotientApproximation numerator denominator apart)
    (numerator_eq : numeratorSource = Sampling.approximation numerator.name)
    (denominator_eq : denominatorSource = Sampling.approximation denominator.name) :
    Gaussian.Equivalence.NamedEquivalent
      (CoherentNamed.mul
        output
        denominator).name
      numerator.name := by
  let sampledQuotient :=
    CoherentNamed.ofApproximation quotient
  let sampledDenominator :=
    CoherentNamed.ofApproximation denominatorSource
  have quotientEquivalent : Gaussian.Equivalence.NamedEquivalent output.name
      sampledQuotient.name := by
    have retained : Gaussian.Equivalence.NamedEquivalent
        (Named.div numerator.name denominator.name apart) sampledQuotient.name := by
      simpa only [sampledQuotient, CoherentNamed.ofApproximation] using
        Equivalence.coherentDiv_toSampled_ofCache numerator denominator apart quotient quotient_eq
    exact Eq.ndrec (motive := fun name => Gaussian.Equivalence.NamedEquivalent name sampledQuotient.name)
      retained (congrArg (fun value : CoherentNamed => value.name) output_eq).symm
  have denominatorEquivalent : Gaussian.Equivalence.NamedEquivalent denominator.name
      sampledDenominator.name := by
    cases denominator_eq
    simpa only [sampledDenominator,
      CoherentNamed.ofApproximation] using
      Equivalence.named_toSamplingNamed denominator.name
  have replaceOperands : Gaussian.Equivalence.NamedEquivalent
      (CoherentNamed.mul
        output denominator).name
      (CoherentNamed.mul
        sampledQuotient sampledDenominator).name :=
    Congruence.coherentMul_respects
      output sampledQuotient denominator sampledDenominator
      quotientEquivalent denominatorEquivalent
  apply NamedEquivalent.trans replaceOperands
  have pointwise : Gaussian.Equivalence.NamedEquivalent
      (CoherentNamed.mul
        sampledQuotient sampledDenominator).name
      numeratorSource.toNamed := by
    simpa only [sampledQuotient, sampledDenominator,
      CoherentNamed.mul,
      CoherentNamed.ofApproximation] using
      Bridge.mulToNamed_equivalent_pointwise
        quotient denominatorSource numeratorSource (by
          intro index
          rewrite [quotient_eq, numerator_eq, denominator_eq]
          rw [Sample.sampledQuotientApproximation_sample]
          exact (Algebra.Field.ExplicitField.div_mul_cancel _
            (Name.Apart.Sampling.sampled_nonzero denominator apart index)).symm)
  have final : Gaussian.Equivalence.NamedEquivalent numeratorSource.toNamed numerator.name := by
    cases numerator_eq
    exact (Equivalence.named_toSamplingNamed numerator.name).symm
  exact NamedEquivalent.trans pointwise final

/-- Cancel an actual supplied quotient output against its same original already apart denominator.

The literal output equation retains the original quotient process and
state. All equal-index comparison caches are computed once and passed to
the shared finite branch; no quotient or denominator preparation is rebuilt.
-/
def coherentDiv_mul_cancel_ofOutput (numerator denominator : CoherentNamed)
    (apart : Named.Apart denominator.name) (output : CoherentNamed)
    (output_eq : output = CoherentNamed.div numerator denominator apart) :
    Gaussian.Equivalence.NamedEquivalent (CoherentNamed.mul output denominator).name numerator.name :=
  let quotient := Sample.sampledQuotientApproximation numerator denominator apart
  let numeratorSource := Sampling.approximation numerator.name
  let denominatorSource := Sampling.approximation denominator.name
  coherentDiv_mul_cancel_ofCaches numerator denominator apart output output_eq
    quotient numeratorSource denominatorSource rfl rfl rfl

/-- Construct the original quotient once and delegate to the same retained finite cancellation branch. -/
@[expose] def coherentDiv_mul_cancel (numerator denominator : CoherentNamed)
    (apart : Named.Apart denominator.name) :
    Gaussian.Equivalence.NamedEquivalent
      (CoherentNamed.mul (CoherentNamed.div numerator denominator apart) denominator).name numerator.name :=
  let quotient := Sample.sampledQuotientApproximation numerator denominator apart
  let numeratorSource := Sampling.approximation numerator.name
  let denominatorSource := Sampling.approximation denominator.name
  let output := CoherentNamed.div numerator denominator apart
  coherentDiv_mul_cancel_ofCaches numerator denominator apart output rfl
    quotient numeratorSource denominatorSource rfl rfl rfl

/-- Literal original output provenance preserves the complete retained cancellation comparison. -/
theorem coherentDiv_mul_cancel_ofOutput_eq (numerator denominator : CoherentNamed)
    (apart : Named.Apart denominator.name) (output : CoherentNamed)
    (output_eq : output = CoherentNamed.div numerator denominator apart) :
    HEq (coherentDiv_mul_cancel_ofOutput numerator denominator apart output output_eq)
      (coherentDiv_mul_cancel numerator denominator apart) := by
  cases output_eq
  rfl

/-- Multiplication by an apart coherent scalar is operationally cancellable. Only the displayed apartness witness is
used; no completed nonzero value or choice of an inverse is introduced. -/
@[expose] def coherentMul_cancel_left (scalar left right :
  Coherent.CoherentNamed)
    (apart : Named.Apart scalar.name)
    (scaledEquivalent : Gaussian.Equivalence.NamedEquivalent
      (CoherentNamed.mul scalar left).name
      (CoherentNamed.mul scalar right).name) :
    Gaussian.Equivalence.NamedEquivalent left.name right.name := by
  let one := Coherence.exact 1
  let reciprocal := CoherentNamed.div
    one scalar apart
  let inverseProduct := CoherentNamed.mul
    reciprocal scalar
  have inverseLaw : Gaussian.Equivalence.NamedEquivalent inverseProduct.name one.name := by
    simpa only [inverseProduct, reciprocal, one] using
      reciprocal_mul_cancel scalar apart
  have begin : Gaussian.Equivalence.NamedEquivalent left.name
      (CoherentNamed.mul one left).name :=
    NamedEquivalent.symm
      (Mul.coherentMul_one_left left)
  have insertInverse : Gaussian.Equivalence.NamedEquivalent
      (CoherentNamed.mul one left).name
      (CoherentNamed.mul inverseProduct left).name :=
    Congruence.coherentMul_respects
      one inverseProduct left left
      (NamedEquivalent.symm inverseLaw)
      (NamedEquivalent.refl left.name)
  have associateLeft : Gaussian.Equivalence.NamedEquivalent
      (CoherentNamed.mul inverseProduct left).name
      (CoherentNamed.mul reciprocal
        (CoherentNamed.mul scalar left)).name := by
    simpa only [inverseProduct,
      CoherentNamed.mul] using
      Laws.coherentMul_assoc reciprocal scalar left
  have replaceScaled : Gaussian.Equivalence.NamedEquivalent
      (CoherentNamed.mul reciprocal
        (CoherentNamed.mul scalar left)).name
      (CoherentNamed.mul reciprocal
        (CoherentNamed.mul scalar right)).name :=
    Congruence.coherentMul_respects
      reciprocal reciprocal
      (CoherentNamed.mul scalar left)
      (CoherentNamed.mul scalar right)
      (NamedEquivalent.refl reciprocal.name)
      scaledEquivalent
  have associateRight : Gaussian.Equivalence.NamedEquivalent
      (CoherentNamed.mul reciprocal
        (CoherentNamed.mul scalar right)).name
      (CoherentNamed.mul inverseProduct right).name := by
    exact NamedEquivalent.symm (by
      simpa only [inverseProduct,
        CoherentNamed.mul] using
        Laws.coherentMul_assoc reciprocal scalar right)
  have removeInverse : Gaussian.Equivalence.NamedEquivalent
      (CoherentNamed.mul inverseProduct right).name
      (CoherentNamed.mul one right).name :=
    Congruence.coherentMul_respects
      inverseProduct one right right inverseLaw
      (NamedEquivalent.refl right.name)
  exact NamedEquivalent.trans begin
    (NamedEquivalent.trans insertInverse
      (NamedEquivalent.trans associateLeft
        (NamedEquivalent.trans replaceScaled
          (NamedEquivalent.trans associateRight
            (NamedEquivalent.trans removeInverse
              (Mul.coherentMul_one_left right))))))

/-- A retained right product identity gives the original guarded quotient of its actual result.

Multiplication is commuted to the original left-cancellation interface. The
same supplied denominator guard justifies its quotient and cancellation;
no product guard or independently prepared denominator is constructed.
-/
def coherentDiv_of_mul (left scalar right : CoherentNamed) (apart : Named.Apart scalar.name)
    (product : NamedEquivalent (left.mul scalar).name right.name) :
    NamedEquivalent left.name (CoherentNamed.div right scalar apart).name := by
  let quotient := CoherentNamed.div right scalar apart
  exact coherentMul_cancel_left scalar left quotient apart
    ((Laws.coherentMul_comm scalar left).trans
      (product.trans ((coherentDiv_mul_cancel right scalar apart).symm.trans
        (Laws.coherentMul_comm quotient scalar))))

/-- A numerator's actual left factor passes outside division by the same original guarded scalar.

Both quotient programs use the identical supplied denominator and guard.
Original multiplication associativity and actual quotient cancellation
establish the operational identity without preparing a product channel.
-/
def coherentDiv_mul_left (factor numerator scalar : CoherentNamed) (apart : Named.Apart scalar.name) :
    NamedEquivalent (CoherentNamed.div (factor.mul numerator) scalar apart).name
      (factor.mul (CoherentNamed.div numerator scalar apart)).name := by
  let quotient := CoherentNamed.div numerator scalar apart
  have product : NamedEquivalent ((factor.mul quotient).mul scalar).name (factor.mul numerator).name :=
    (Laws.coherentMul_assoc factor quotient scalar).trans
      (Congruence.coherentMul_respects factor factor (quotient.mul scalar) numerator
        (NamedEquivalent.refl _) (coherentDiv_mul_cancel numerator scalar apart))
  exact (coherentDiv_of_mul (factor.mul quotient) scalar (factor.mul numerator) apart product).symm

/-- Dividing two actual coherent square channels gives the retained quotient's exact operational square.

The numerator and denominator square to the displayed Gaussian parameters,
whose exact product relation specifies the quotient square. Only the original
denominator's apartness is used: two scalar cancellations avoid preparing a
different squared denominator or assuming exact squares of finite samples.
-/
def coherentDiv_square_of_squares (numerator denominator : Coherent.CoherentNamed)
    (apart : Named.Apart denominator.name)
    (numeratorParameter denominatorParameter target : Data.Gaussian.Basic.Canonical)
    (numeratorSquare : NamedEquivalent (numerator.mul numerator).name (Named.exact numeratorParameter))
    (denominatorSquare : NamedEquivalent (denominator.mul denominator).name (Named.exact denominatorParameter))
    (product : numeratorParameter = denominatorParameter * target) :
    let quotient := numerator.div denominator apart
    NamedEquivalent (quotient.mul quotient).name (Named.exact target) := by
  let quotient := numerator.div denominator apart
  let quotientSquare := quotient.mul quotient
  let exactTarget := Coherence.exact target
  have cancelled : NamedEquivalent (denominator.mul quotient).name numerator.name :=
    (Laws.coherentMul_comm denominator quotient).trans (coherentDiv_mul_cancel numerator denominator apart)
  have leftSquare : NamedEquivalent (denominator.mul (denominator.mul quotientSquare)).name
      (Named.exact numeratorParameter) :=
    (Laws.coherentMul_assoc denominator denominator quotientSquare).symm.trans
      ((Laws.coherentMul_squares_interchange denominator quotient).trans
        ((Congruence.coherentMul_respects (denominator.mul quotient) numerator
          (denominator.mul quotient) numerator cancelled cancelled).trans numeratorSquare))
  have rightSquare : NamedEquivalent (denominator.mul (denominator.mul exactTarget)).name
      (Named.exact (denominatorParameter * target)) :=
    (Laws.coherentMul_assoc denominator denominator exactTarget).symm.trans
      ((Congruence.coherentMul_respects (denominator.mul denominator) (Coherence.exact denominatorParameter)
        exactTarget exactTarget denominatorSquare (NamedEquivalent.refl _)).trans
        (Name.Coherent.Exact.Arithmetic.exact_mul denominatorParameter target))
  have rightParameter : NamedEquivalent (denominator.mul (denominator.mul exactTarget)).name
      (Named.exact numeratorParameter) :=
    NamedEquivalent.transport rfl (congrArg Named.exact product.symm) rightSquare
  exact coherentMul_cancel_left denominator quotientSquare exactTarget apart
    (coherentMul_cancel_left denominator (denominator.mul quotientSquare) (denominator.mul exactTarget) apart
      (leftSquare.trans rightParameter.symm))

/-- A coherent scalar with a retained apart positive power is operationally cancellable.

Multiplying by the preceding original scalar power transports a proposed
product comparison to the supplied apart target. Its original cancellation
law then identifies the two factors without preparing another scalar name.
-/
def coherentMul_cancel_left_of_power (scalar left right target : CoherentNamed)
    (apart : Named.Apart target.name) (count : Nat) (positive : 0 < count)
    (equation : Gaussian.Equivalence.NamedEquivalent (Power.namedPower scalar count).name target.name)
    (products : Gaussian.Equivalence.NamedEquivalent
      (CoherentNamed.mul scalar left).name (CoherentNamed.mul scalar right).name) :
    Gaussian.Equivalence.NamedEquivalent left.name right.name := by
  cases count with
  | zero => exact (Nat.lt_irrefl 0 positive).elim
  | succ count =>
      let priorPower := Power.namedPower scalar count
      have carried := Congruence.coherentMul_respects priorPower priorPower
        (CoherentNamed.mul scalar left) (CoherentNamed.mul scalar right) (NamedEquivalent.refl _) products
      have powers := (Laws.coherentMul_assoc priorPower scalar left).trans
        (carried.trans (Laws.coherentMul_assoc priorPower scalar right).symm)
      have first := Congruence.coherentMul_respects target (Power.namedPower scalar (count + 1)) left left
        equation.symm (NamedEquivalent.refl _)
      have last := Congruence.coherentMul_respects (Power.namedPower scalar (count + 1)) target right right
        equation (NamedEquivalent.refl _)
      exact coherentMul_cancel_left target left right apart (first.trans (powers.trans last))

/-- Multiplication on the right by an original apart coherent scalar is operationally cancellable. -/
def coherentMul_cancel_right
    (scalar left right : CoherentNamed) (apart : Named.Apart scalar.name)
    (products : Gaussian.Equivalence.NamedEquivalent
      (CoherentNamed.mul left scalar).name (CoherentNamed.mul right scalar).name) :
    Gaussian.Equivalence.NamedEquivalent left.name right.name :=
  coherentMul_cancel_left scalar left right apart
    ((Laws.coherentMul_comm scalar left).trans (products.trans (Laws.coherentMul_comm right scalar)))

/-- Finite powers of an original apart name are cancellable using its same certificate at each step. -/
def coherentMul_cancel_namedPower_right
    (scalar left right : CoherentNamed) (apart : Named.Apart scalar.name) :
    (count : Nat) → Gaussian.Equivalence.NamedEquivalent
      (CoherentNamed.mul left (Power.namedPower scalar count)).name
      (CoherentNamed.mul right (Power.namedPower scalar count)).name →
        Gaussian.Equivalence.NamedEquivalent left.name right.name
  | 0, products => (Mul.coherentMul_one_right left).symm.trans
      (products.trans (Mul.coherentMul_one_right right))
  | count + 1, products =>
      let power := Power.namedPower scalar count
      coherentMul_cancel_namedPower_right
        scalar left right apart count
        (coherentMul_cancel_right scalar
          (CoherentNamed.mul left power) (CoherentNamed.mul right power) apart
          ((Laws.coherentMul_assoc left power scalar).trans
            (products.trans (Laws.coherentMul_assoc right power scalar).symm)))

end Purelib.Approximation.Gaussian.Division.Cancellation

end
