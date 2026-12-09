module

public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
public import Purelib.Curves.Superelliptic.Differentials.Polynomial
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.Power
import Purelib.Approximation.Gaussian.Name.Coherent.Power.Exact
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
import Purelib.Data.Fin.Family
import Purelib.Data.List.GetD
import Purelib.Data.List.OfFn.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Tactic.QuotientFreeOmega

public import Purelib.Curves.Superelliptic.Differentials.Value
import Purelib.Approximation.Gaussian.Coherent.FiniteSum
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
import Purelib.Curves.Superelliptic.Differentials.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws

open Purelib.Approximation.Gaussian.Coherent.Additive.Sum (
  sumNamed
  sumNamed_respects
)

/-!
# Common-denominator clearing of the original mixed differential sum

The finite sum keeps the original curve's consecutive differential indices
and every original coherent weight. The comparison distributes the same
sheet power through the actual sum and clears each original quotient,
retaining all mixed terms without a replacement basis or coefficient owner.
-/

public section

namespace Purelib.Curves.Superelliptic

open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Approximation.Gaussian.Name.Basic
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Coherent.FiniteSum
open Purelib.Riemann.Periods

/-- Form the original ordered mixed coefficient sum at the same point and sheet.

Each original consecutive differential index retains its supplied coherent
weight and the same whole-ball sheet apartness certificate. The empty
family uses the original synchronized zero of the named finite sum.
-/
def Curve.coefficientCombination {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (coefficients : Fin curve.differentialDimension → CoherentNamed)
    (point sheet : CoherentNamed) (apart : Named.Apart sheet.name) : CoherentNamed :=
  sumNamed fun index => CoherentNamed.mul (coefficients index)
    ((Differential.ofIndex curve index).coefficient point sheet apart)

/-- Read the actual affine combination as the original legal-index sum of its weighted names. -/
theorem Curve.coefficientCombination_eq_sum {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (coefficients : Fin curve.differentialDimension → CoherentNamed)
    (point sheet : CoherentNamed) (apart : Named.Apart sheet.name) :
    curve.coefficientCombination coefficients point sheet apart =
      sumNamed (fun index => CoherentNamed.mul (coefficients index)
        ((Differential.ofIndex curve index).coefficient point sheet apart)) := (rfl)

/-- Form the original ordered mixed sum with each indexed denominator replaced by its complementary sheet power.

Every original index, weight and point exponent is retained. The same sheet
supplies the nonnegative complementary powers; no denominator certificate
is used to construct this polynomial expression. The empty family uses
that same original synchronized named zero.
-/
def Curve.clearedCoefficientCombination {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (coefficients : Fin curve.differentialDimension → CoherentNamed)
    (point sheet : CoherentNamed) : CoherentNamed :=
  sumNamed fun index => CoherentNamed.mul (coefficients index)
    (CoherentNamed.mul (Power.namedPower point (Differential.ofIndex curve index).exponent)
      (Power.namedPower sheet (sheets - 1 - (Differential.ofIndex curve index).denominatorPower)))

/-- Read the cleared combination as the original legal-index sum of its weighted complementary powers. -/
theorem Curve.clearedCoefficientCombination_eq_sum {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (coefficients : Fin curve.differentialDimension → CoherentNamed)
    (point sheet : CoherentNamed) :
    curve.clearedCoefficientCombination coefficients point sheet =
      sumNamed (fun index => CoherentNamed.mul (coefficients index)
        (CoherentNamed.mul (Power.namedPower point (Differential.ofIndex curve index).exponent)
          (Power.namedPower sheet (sheets - 1 - (Differential.ofIndex curve index).denominatorPower)))) := (rfl)

/-- The original indexed mixed coefficient sum clears by one common power of its same original sheet.

Every original weight and Differential.ofIndex occurrence appears in the
same position on both sides. Stateful distributivity and individual indexed
clearing construct operational agreement; the whole-ball denominator
certificate remains the supplied certificate of that same sheet process.
-/
def Curve.coefficientCombination_mul_power {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (coefficients : Fin curve.differentialDimension → CoherentNamed)
    (point sheet : CoherentNamed) (apart : Named.Apart sheet.name) :
    NamedEquivalent
      (CoherentNamed.mul (curve.coefficientCombination coefficients point sheet apart)
        (Power.namedPower sheet (sheets - 1))).name
      (curve.clearedCoefficientCombination coefficients point sheet).name := by
  let terms := fun index => CoherentNamed.mul (coefficients index)
    ((Differential.ofIndex curve index).coefficient point sheet apart)
  let factor := Power.namedPower sheet (sheets - 1)
  let distributed := sumNamed_mul_right terms factor
  let cleared := sumNamed_respects
    (fun index => CoherentNamed.mul (terms index) factor)
    (fun index => CoherentNamed.mul (coefficients index)
      (CoherentNamed.mul (Power.namedPower point (Differential.ofIndex curve index).exponent)
        (Power.namedPower sheet (sheets - 1 - (Differential.ofIndex curve index).denominatorPower)))) (by
      intro index
      let differential := Differential.ofIndex curve index
      let quotient := differential.coefficient point sheet apart
      let numerator := CoherentNamed.mul (Power.namedPower point differential.exponent)
        (Power.namedPower sheet (sheets - 1 - differential.denominatorPower))
      let associated := Laws.coherentMul_assoc (coefficients index) quotient factor
      let replaced := Congruence.coherentMul_respects (coefficients index) (coefficients index)
        (CoherentNamed.mul quotient factor) numerator (NamedEquivalent.refl _)
        (differential.coefficient_mul_power point sheet apart)
      exact associated.trans replaced)
  exact distributed.trans cleared

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin
open Purelib.Data.List
open Purelib.Algebra.FiniteSum.Fin
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

/-- The same cached original row value agrees with its ordered exact-coefficient named monomial sum.

The supplied scalar is retained as a value, with its equality to the
original saved row evaluation. Exact arithmetic and the original scalar
row law compare the same coefficient occurrences without rebuilding a row.
-/
private def row_sum_exact {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (coefficients : GaussianVector curve.differentialDimension)
    (rows : curve.RowPolynomials coefficients) (denominator : Fin (sheets - 1)) (point : Canonical)
    (value : Canonical) (value_eq : value = (rows.val denominator).eval point) :
    NamedEquivalent
      (sumNamed fun index : Fin (curve.differentialCount (denominator.val + 1)) =>
        CoherentNamed.mul (Coherence.exact (coefficients (Differential.ofFamily curve denominator index).index))
          (Power.namedPower (Coherence.exact point) index.val)).name
      (Coherence.exact value).name := by
  let values := fun index : Fin (curve.differentialCount (denominator.val + 1)) =>
    coefficients (Differential.ofFamily curve denominator index).index * point ^ index.val
  have terms := sumNamed_respects
    (fun index : Fin (curve.differentialCount (denominator.val + 1)) =>
      CoherentNamed.mul (Coherence.exact (coefficients (Differential.ofFamily curve denominator index).index))
        (Power.namedPower (Coherence.exact point) index.val))
    (fun index => Coherence.exact (values index)) (by
      intro index
      let coefficient := coefficients (Differential.ofFamily curve denominator index).index
      have power := Congruence.coherentMul_respects (Coherence.exact coefficient) (Coherence.exact coefficient)
        (Power.namedPower (Coherence.exact point) index.val) (Coherence.exact (point ^ index.val))
        (NamedEquivalent.refl _) (Power.namedPower_exact_equivalent point index.val)
      exact power.trans (Name.Coherent.Exact.Arithmetic.exact_mul coefficient (point ^ index.val)))
  have rowValue : value = sumFin values := value_eq.trans
    ((congrArg (fun polynomial : CoefficientPolynomial => polynomial.eval point) (rows.row_eq denominator)).trans
      (curve.rowPolynomial_eval coefficients denominator point))
  exact (terms.trans (sumNamed_exact values)).transport rfl
    (congrArg (fun value => (Coherence.exact value).name) rowValue.symm)

/-- Named Horner evaluation of the same saved cleared polynomial agrees with the original cleared mixed coefficient sum.

The supplied polynomial, row vector, rational basepoint and sheet are retained
as actual values. Its saved coefficient readings supply the exact outer
channels; row readbacks and the original family encoder identify every
original coefficient occurrence. Operational regrouping,
exact-row evaluation and stateful distributivity preserve their order and
all complementary powers without comparing unrelated finite readings.
-/
def Curve.clearedPolynomial_equivalent_combination {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) (coefficients : GaussianVector curve.differentialDimension)
    (rows : curve.RowPolynomials coefficients) (point : Canonical) (sheet : CoherentNamed)
    (polynomial : CoefficientPolynomial)
    (polynomial_eq : polynomial = curve.clearedPolynomial coefficients rows point) :
    NamedEquivalent (Horner.polynomialEval polynomial sheet).name
      (curve.clearedCoefficientCombination (fun index => Coherence.exact (coefficients index))
        (Coherence.exact point) sheet).name := by
  let entries := polynomial.coeffs
  let values := fun denominator : Fin (sheets - 1) => getD entries denominator.val 0
  let rowValues := fun denominator : Fin (sheets - 1) => (rows.val denominator).eval point
  have originalTable : polynomial.coeffs = List.ofFn rowValues :=
    (congrArg (fun original : CoefficientPolynomial => original.coeffs) polynomial_eq).trans
      (curve.clearedPolynomial_saved_coeffs coefficients rows point)
  have valueEq (denominator : Fin (sheets - 1)) : values denominator = (rows.val denominator).eval point :=
    (congrArg (fun table => getD table denominator.val 0) originalTable).trans
      (OfFn.Basic.getD_ofFn rowValues denominator 0)
  let outerTerms := fun denominator : Fin (sheets - 1) =>
    CoherentNamed.mul (Coherence.exact (values denominator))
      (Power.namedPower sheet (sheets - 1 - 1 - denominator.val))
  have table : polynomial.coeffs = List.ofFn values :=
    originalTable.trans (OfFn.Basic.ofFn_congr fun denominator => (valueEq denominator).symm)
  have expanded := Horner.polynomialEval_ofFn polynomial sheet values table
  let terms := fun index : Fin curve.differentialDimension =>
    CoherentNamed.mul (Coherence.exact (coefficients index))
      (CoherentNamed.mul (Power.namedPower (Coherence.exact point) (Differential.ofIndex curve index).exponent)
        (Power.namedPower sheet (sheets - 1 - (Differential.ofIndex curve index).denominatorPower)))
  have regrouped := sumNamed_family (sheets - 1) (fun family => curve.differentialCount (family + 1)) terms
  have collapsed := sumNamed_respects
    (fun denominator : Fin (sheets - 1) =>
      sumNamed fun index : Fin (curve.differentialCount (denominator.val + 1)) =>
        terms (Family.encode (sheets - 1) (fun family => curve.differentialCount (family + 1))
          ⟨denominator, index⟩)) outerTerms (by
      intro denominator
      let factor := Power.namedPower sheet (sheets - 1 - 1 - denominator.val)
      let rowTerms := fun index : Fin (curve.differentialCount (denominator.val + 1)) =>
        CoherentNamed.mul (Coherence.exact (coefficients (Differential.ofFamily curve denominator index).index))
          (Power.namedPower (Coherence.exact point) index.val)
      have occurrences := sumNamed_respects
        (fun index : Fin (curve.differentialCount (denominator.val + 1)) =>
          terms (Family.encode (sheets - 1) (fun family => curve.differentialCount (family + 1))
            ⟨denominator, index⟩))
        (fun index => CoherentNamed.mul (rowTerms index) factor) (by
          intro index
          let differential := Differential.ofIndex curve
            (Family.encode (sheets - 1) (fun family => curve.differentialCount (family + 1))
              ⟨denominator, index⟩)
          let coefficient := Coherence.exact (coefficients (Differential.ofFamily curve denominator index).index)
          have same : differential = Differential.ofFamily curve denominator index :=
            Differential.ofIndex_eq (Differential.ofFamily curve denominator index)
          have exponent := (congrArg Differential.exponent same).trans
            (Differential.ofFamily_exponent curve denominator index)
          have denominatorPower := (congrArg Differential.denominatorPower same).trans
            (Differential.ofFamily_denominatorPower curve denominator index)
          have complementary : sheets - 1 - differential.denominatorPower = sheets - 1 - 1 - denominator.val := by
            have arithmetic : sheets - 1 - (denominator.val + 1) = sheets - 1 - 1 - denominator.val := by
              omega0
            exact (congrArg (fun power => sheets - 1 - power) denominatorPower).trans arithmetic
          have namedTerms := congrArg₂ (fun first last =>
            (CoherentNamed.mul coefficient
              (CoherentNamed.mul (Power.namedPower (Coherence.exact point) first)
                (Power.namedPower sheet last))).name) exponent complementary
          have sameOccurrence : NamedEquivalent
              (terms (Family.encode (sheets - 1) (fun family => curve.differentialCount (family + 1))
                ⟨denominator, index⟩)).name
              (CoherentNamed.mul coefficient
                (CoherentNamed.mul (Power.namedPower (Coherence.exact point) index.val) factor)).name :=
            (NamedEquivalent.refl _).transport rfl namedTerms
          exact sameOccurrence.trans
            (Laws.coherentMul_assoc coefficient (Power.namedPower (Coherence.exact point) index.val) factor).symm)
      have distribute := (sumNamed_mul_right rowTerms factor).symm
      have row := Congruence.coherentMul_respects (sumNamed rowTerms)
        (Coherence.exact (values denominator)) factor factor
        (row_sum_exact curve coefficients rows denominator point (values denominator) (valueEq denominator))
        (NamedEquivalent.refl _)
      exact occurrences.trans (distribute.trans row))
  exact expanded.trans (regrouped.trans collapsed).symm

/-- The same original mixed coefficient sum clears to named evaluation of its actual saved H polynomial.

The supplied whole-ball apartness remains attached to the same sheet.
This comparison composes original denominator clearing with the retained
polynomial comparison; it makes no claim of finite reading equality or
nonvanishing without a paid tail bound.
-/
def Curve.coefficientCombination_mul_power_equivalent_polynomial {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type} (curve : Curve sheets DegreeShape)
    (coefficients : GaussianVector curve.differentialDimension) (rows : curve.RowPolynomials coefficients)
    (point : Canonical) (sheet : CoherentNamed) (apart : Named.Apart sheet.name)
    (polynomial : CoefficientPolynomial)
    (polynomial_eq : polynomial = curve.clearedPolynomial coefficients rows point) :
    NamedEquivalent
      (CoherentNamed.mul
        (curve.coefficientCombination (fun index => Coherence.exact (coefficients index))
          (Coherence.exact point) sheet apart)
        (Power.namedPower sheet (sheets - 1))).name
      (Horner.polynomialEval polynomial sheet).name :=
  (curve.coefficientCombination_mul_power (fun index => Coherence.exact (coefficients index))
    (Coherence.exact point) sheet apart).trans
      (curve.clearedPolynomial_equivalent_combination coefficients rows point sheet polynomial polynomial_eq).symm

end Purelib.Curves.Superelliptic
