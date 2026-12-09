module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Curves.Hyperelliptic.Differentials.OddPower.Derivative.Parameter
public import Purelib.Curves.Hyperelliptic.Differentials.OddPower.Evaluation
import Purelib.Approximation.Gaussian.Name.Coherent.Power.Square
public import Purelib.Polynomial.Dense.Gaussian.GCD
public import Purelib.Data.Gaussian.Field

/-! Operational evaluation of exact spatial derivatives. -/

public section

namespace Purelib.Curves.Hyperelliptic.Differentials.OddPower.Derivative

open Purelib
open Purelib.Algebra.Quadratic.Pair.Polynomial (Expression)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic (OddPowerDifferential)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Bivariate.Basic (GaussianBivariate)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

namespace Specification

variable {polynomial : CoefficientPolynomial} {primitive : OddPowerDifferential polynomial}

/-- The independently constructed spatial-derivative evaluator agrees with the retained two Leibniz terms.

The original point and complete sheet channel, apartness certificate and
square comparison are retained. The existing source reciprocal and finite
power comparisons derive this operational agreement from the internally
computed coefficient identity.
-/
def agrees (specification : Specification polynomial primitive) (point : Canonical)
    (sheet : CoherentNamed) (apart : Named.Apart sheet.name)
    (square : NamedEquivalent (sheet.mul sheet).name (Coherence.exact (polynomial.eval point)).name) :
    NamedEquivalent (specification.differential.value point sheet apart).name
      (CoherentNamed.add (specification.first.value point sheet apart)
        (CoherentNamed.neg (specification.last.value point sheet apart))).name := by
  let reciprocal := (Coherence.exact 1).div sheet apart
  have result := Power.reciprocalPower_coefficient_difference sheet reciprocal apart rfl (polynomial.eval point)
    (specification.first.scale * specification.first.numerator.eval point)
    (specification.last.scale * specification.last.numerator.eval point) square primitive.denominatorExponent
  unfold OddPowerDifferential.value
  rewrite [specification.differential_exponent, specification.first_exponent, specification.last_exponent,
    specification.coefficient_eq point]
  exact result

set_option genInjectivity false in
/-- Evaluator readback laws for materialized primitive, spatial derivative and Leibniz channels. -/
structure ValuesLaws (specification : Specification polynomial primitive) (point : Canonical)
    (sheet : CoherentNamed) (apart : Named.Apart sheet.name)
    (primitiveValue derivative first last difference : CoherentNamed) : Prop where
  /-- The primitive cache is its complete original numerator, scale, exponent and sheet evaluator. -/
  primitiveValue_eq : primitiveValue = primitive.value point sheet apart
  /-- The derivative cache is the exact evaluator of the independently computed derivative specification. -/
  derivative_eq : derivative = specification.differential.value point sheet apart
  /-- The first cache is its complete original evaluator construction. -/
  first_eq : first = specification.first.value point sheet apart
  /-- The second cache preserves its complete original evaluator construction. -/
  last_eq : last = specification.last.value point sheet apart
  /-- The difference uses both retained actual term caches. -/
  difference_eq : difference = CoherentNamed.add first (CoherentNamed.neg last)

set_option genInjectivity false in
/-- Materialized primitive, spatial derivative and Leibniz channels on the exact same original prepared sheet.

The specification, original point, complete sheet and apartness remain
indices. Every cache is the complete original evaluator construction;
the retained comparison relates the two actual differential process trees.
-/
structure Values (specification : Specification polynomial primitive) (point : Canonical)
    (sheet : CoherentNamed) (apart : Named.Apart sheet.name) where
  /-- The actual original primitive-function evaluator, retained once. -/
  primitiveValue : CoherentNamed
  /-- The actual independent spatial-derivative evaluator. -/
  derivative : CoherentNamed
  /-- The actual first original Leibniz evaluator on that identical sheet. -/
  first : CoherentNamed
  /-- The actual second original Leibniz evaluator, to be subtracted. -/
  last : CoherentNamed
  /-- The actual signed difference of those identical cached Leibniz terms. -/
  difference : CoherentNamed
  /-- The retained operational comparison of the actual independent derivative with the actual Leibniz difference. -/
  agreement : NamedEquivalent derivative.name difference.name
  /-- Evaluator readback laws for the materialized derivative channels. -/
  laws : ValuesLaws specification point sheet apart primitiveValue derivative first last difference

constructive_injectivity Values

namespace Values

/-- The primitive cache is its complete original numerator, scale, exponent and sheet evaluator. -/
theorem primitiveValue_eq {specification : Specification polynomial primitive} {point : Canonical}
    {sheet : CoherentNamed} {apart : Named.Apart sheet.name}
    (values : Values specification point sheet apart) :
    values.primitiveValue = primitive.value point sheet apart :=
  values.laws.primitiveValue_eq

/-- The derivative cache is the exact evaluator of the independently computed derivative specification. -/
theorem derivative_eq {specification : Specification polynomial primitive} {point : Canonical}
    {sheet : CoherentNamed} {apart : Named.Apart sheet.name}
    (values : Values specification point sheet apart) :
    values.derivative = specification.differential.value point sheet apart :=
  values.laws.derivative_eq

/-- The first cache is its complete original evaluator construction. -/
theorem first_eq {specification : Specification polynomial primitive} {point : Canonical}
    {sheet : CoherentNamed} {apart : Named.Apart sheet.name}
    (values : Values specification point sheet apart) :
    values.first = specification.first.value point sheet apart :=
  values.laws.first_eq

/-- The second cache preserves its complete original evaluator construction. -/
theorem last_eq {specification : Specification polynomial primitive} {point : Canonical}
    {sheet : CoherentNamed} {apart : Named.Apart sheet.name}
    (values : Values specification point sheet apart) :
    values.last = specification.last.value point sheet apart :=
  values.laws.last_eq

/-- The difference uses both retained actual term caches. -/
theorem difference_eq {specification : Specification polynomial primitive} {point : Canonical}
    {sheet : CoherentNamed} {apart : Named.Apart sheet.name}
    (values : Values specification point sheet apart) :
    values.difference = CoherentNamed.add values.first (CoherentNamed.neg values.last) :=
  values.laws.difference_eq

/-- Construct the original primitive, derivative and Leibniz channels from the same original square law.

A supplied primitive evaluator and its exact original factory equality are
retained literally. Without them the original primitive value is computed
once; the derivative, both Leibniz terms, signed difference and operational
agreement always use the same shared original construction.
-/
@[expose] def build (specification : Specification polynomial primitive) (point : Canonical)
    (sheet : CoherentNamed) (apart : Named.Apart sheet.name)
    (square : NamedEquivalent (sheet.mul sheet).name (Coherence.exact (polynomial.eval point)).name)
    (primitiveValue : CoherentNamed := primitive.value point sheet apart)
    (primitiveValue_eq : primitiveValue = primitive.value point sheet apart := by rfl) :
    Values specification point sheet apart :=
  let derivative := specification.differential.value point sheet apart
  let first := specification.first.value point sheet apart
  let last := specification.last.value point sheet apart
  let difference := CoherentNamed.add first (CoherentNamed.neg last)
  { primitiveValue := primitiveValue
    derivative := derivative
    first := first
    last := last
    difference := difference
    agreement := specification.agrees point sheet apart square
    laws :=
      { primitiveValue_eq := primitiveValue_eq
        derivative_eq := rfl
        first_eq := rfl
        last_eq := rfl
        difference_eq := rfl } }

/-- A supplied original evaluator cache preserves the complete default derivative-values record.

Equality elimination retains every evaluator, its factory certificate and
the actual derivative-to-Leibniz comparison, beyond their scalar readings.
-/
theorem build_eq_default (specification : Specification polynomial primitive) (point : Canonical)
    (sheet : CoherentNamed) (apart : Named.Apart sheet.name)
    (square : NamedEquivalent (sheet.mul sheet).name (Coherence.exact (polynomial.eval point)).name)
    (primitiveValue : CoherentNamed) (primitiveValue_eq : primitiveValue = primitive.value point sheet apart) :
    build specification point sheet apart square primitiveValue primitiveValue_eq =
      build specification point sheet apart square := by
  cases primitiveValue_eq
  rfl

/-- The complete supplied original primitive evaluator is the identical stored primitive cache. -/
theorem build_primitiveValue (specification : Specification polynomial primitive) (point : Canonical)
    (sheet : CoherentNamed) (apart : Named.Apart sheet.name)
    (square : NamedEquivalent (sheet.mul sheet).name (Coherence.exact (polynomial.eval point)).name)
    (primitiveValue : CoherentNamed) (primitiveValue_eq : primitiveValue = primitive.value point sheet apart) :
    (build specification point sheet apart square primitiveValue primitiveValue_eq).primitiveValue = primitiveValue :=
  rfl

end Values

end Specification

namespace Parameter

variable {genus : Nat} (family : GaussianBivariate) (parameter : Canonical)
variable (fibre : Fibre (genus := genus) family parameter)

/-- The exact parameter derivative computes the sectional derivative's value on the same apart sheet.

The original scalar, evaluated numerator and reciprocal exponent agree
exactly. Both sides evaluate on the supplied sheet with its original
apartness evidence.
-/
theorem value_section (numerator : GaussianBivariate) (pairs : Nat) (scale point : Canonical)
    (sheet : CoherentNamed) (apart : Named.Apart sheet.name) :
    (differential family parameter fibre numerator pairs scale).value point sheet apart =
      (sectionDerivative family numerator pairs scale point).differential.value parameter sheet apart := by
  let moved := differential family parameter fibre numerator pairs scale
  let fixed := sectionDerivative family numerator pairs scale point
  have sameScale : moved.scale = fixed.differential.scale := by
    rewrite [fixed.differential_eq]
    rfl
  have sameExponent : moved.denominatorExponent = fixed.differential.denominatorExponent := by
    rewrite [fixed.differential_eq]
    rfl
  have sameNumerator : moved.numerator.eval point = fixed.differential.numerator.eval parameter :=
    differential_section family parameter fibre numerator pairs scale point
  change moved.value point sheet apart = fixed.differential.value parameter sheet apart
  unfold OddPowerDifferential.value
  rewrite [sameScale, sameNumerator, sameExponent]
  rfl

end Parameter

end Purelib.Curves.Hyperelliptic.Differentials.OddPower.Derivative

end
