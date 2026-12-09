module

public import Purelib.Curves.Hyperelliptic.Differentials.OddPower.Reduction.Numerator
public import Purelib.Curves.Hyperelliptic.Differentials.OddPower.Evaluation
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Algebra.Quadratic.Pair.Polynomial.Gaussian

/-! Named evaluation of Bézout and numerator reduction. -/

public section

namespace Purelib.Curves.Hyperelliptic.Differentials.OddPower.Reduction

open Purelib
open Purelib.Algebra.Quadratic.Pair.Polynomial (Expression)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Approximation.Gaussian.Provenance.Power (PowerIdentity)
open Purelib.Curves.Hyperelliptic.Differentials.OddPower
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic (OddPowerDifferential)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic.DensePolynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Basic (SquarefreeCertificate)

namespace Step

variable {polynomial : CoefficientPolynomial} {input : OddPowerDifferential polynomial} {pairs : Nat}

/-- The actual original input evaluator agrees with the lower channel plus the retained exact derivative.

All three coefficient interpretations retain the same original square
provenance and apart sheet. The original finite coefficient check and
Denotation realization laws compare those same actual numerical channels.
-/
def agrees (step : Step polynomial input pairs) (point : Canonical)
    (sheet : CoherentNamed) (apart : Named.Apart sheet.name)
    (square : NamedEquivalent (sheet.mul sheet).name (Coherence.exact (polynomial.eval point)).name) :
    NamedEquivalent (input.value point sheet apart).name
      (CoherentNamed.add (step.remainder.value point sheet apart)
        (step.specification.differential.value point sheet apart)).name :=
  OddPowerDifferential.agrees_add input step.remainder step.specification.differential
    step.coefficient_equal point sheet apart square

end Step

namespace Chain

variable {polynomial : CoefficientPolynomial}

/-- The actual final differential evaluator with every retained exact derivative added in structural order. -/
@[expose] def value (point : Canonical) (sheet : CoherentNamed) (apart : Named.Apart sheet.name) :
    {input : OddPowerDifferential polynomial} → {pairs : Nat} → Chain polynomial input pairs → CoherentNamed
  | _, 0, chain => chain.val.value point sheet apart
  | _, _ + 1, chain => CoherentNamed.add (value point sheet apart chain.2)
      (chain.1.specification.differential.value point sheet apart)

/-- The original input evaluator agrees with the full retained denominator reduction on the identical original sheet. -/
def agrees (point : Canonical) (sheet : CoherentNamed) (apart : Named.Apart sheet.name)
    (square : NamedEquivalent (sheet.mul sheet).name (Coherence.exact (polynomial.eval point)).name) :
    {input : OddPowerDifferential polynomial} → {pairs : Nat} → (chain : Chain polynomial input pairs) →
      NamedEquivalent (input.value point sheet apart).name (chain.value point sheet apart).name
  | input, 0, chain => by
      change NamedEquivalent (input.value point sheet apart).name (chain.val.value point sheet apart).name
      rewrite [chain.property.1]
      exact NamedEquivalent.refl _
  | _, _ + 1, chain =>
      (chain.1.agrees point sheet apart square).trans
        (Sum.Congruence.coherentAdd_respects (chain.1.remainder.value point sheet apart)
          (chain.2.value point sheet apart) (chain.1.specification.differential.value point sheet apart)
          (chain.1.specification.differential.value point sheet apart)
          (agrees point sheet apart square chain.2) (NamedEquivalent.refl _))

end Chain

namespace Numerator.Reduced

variable {polynomial : CoefficientPolynomial} {certificate : SquarefreeCertificate polynomial}
  {preparation : Preparation polynomial certificate} {input : OddPowerDifferential polynomial}

/-- The actual retained `BF/Y` primitive agrees with `B*Y` at the same original coordinate and admitted sheet. -/
def primitive_agrees (reduced : Reduced preparation input) (point : Canonical) (sheet : CoherentNamed)
    (apart : Named.Apart sheet.name)
    (square : NamedEquivalent (sheet.mul sheet).name (Coherence.exact (polynomial.eval point)).name) :
    NamedEquivalent (reduced.primitive.value point sheet apart).name
      (CoherentNamed.mul (Coherence.exact (input.scale * reduced.polynomialPrimitive.eval point)) sheet).name := by
  let identity := PowerIdentity.ofSquare square
  let source := reduced.primitive.interpret point sheet identity apart
  let scalar : Expression polynomial := Expression.scalar (reduced.polynomialPrimitive.scale input.scale)
  let generator : Expression polynomial := Expression.generator
  have scalarDefined := Expression.defined_scalar (radicand := polynomial)
    (reduced.polynomialPrimitive.scale input.scale) point
  have generatorDefined := Expression.defined_generator (radicand := polynomial) point
  have targetDefined := Expression.defined_mul scalar generator point scalarDefined generatorDefined
  have equal := reduced.primitive_coefficient_equal.denote_equivalent point sheet source.defined targetDefined
  have multiplication := Expression.denote_mul scalar generator point sheet identity scalarDefined generatorDefined
  have scalarComparison := Expression.denote_scalar (radicand := polynomial)
    (reduced.polynomialPrimitive.scale input.scale) point sheet
  rewrite [eval_scale] at scalarComparison
  have generatorComparison := Expression.denote_generator (radicand := polynomial) point sheet
  have arithmetic := Product.Congruence.coherentMul_respects (scalar.denote point sheet)
    (Coherence.exact (input.scale * reduced.polynomialPrimitive.eval point)) (generator.denote point sheet) sheet
    scalarComparison generatorComparison
  have interpreted : NamedEquivalent source.channel.name
      (CoherentNamed.mul (scalar.denote point sheet) (generator.denote point sheet)).name := by
    rewrite [source.channel_readback]
    exact equal.trans multiplication.symm
  exact (reduced.primitive.reciprocal_power_equivalent point sheet identity apart).trans
    (interpreted.trans arithmetic)

/-- The original input agrees with the reduced channel plus the retained exact derivative on the same admitted sheet. -/
def agrees (reduced : Reduced preparation input) (point : Canonical) (sheet : CoherentNamed)
    (apart : Named.Apart sheet.name)
    (square : NamedEquivalent (sheet.mul sheet).name (Coherence.exact (polynomial.eval point)).name) :
    NamedEquivalent (input.value point sheet apart).name
      (CoherentNamed.add (reduced.remainder.value point sheet apart)
        (reduced.specification.differential.value point sheet apart)).name :=
  OddPowerDifferential.agrees_add input reduced.remainder reduced.specification.differential
    reduced.coefficient_equal point sheet apart square

end Numerator.Reduced

end Purelib.Curves.Hyperelliptic.Differentials.OddPower.Reduction

end
