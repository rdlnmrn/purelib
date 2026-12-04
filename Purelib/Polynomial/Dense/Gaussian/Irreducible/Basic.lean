module

import Purelib.Tactic.Ring
import Purelib.Algebra.NatCast
import Purelib.Data.Nat.Induction
import Purelib.Polynomial.Dense.Gaussian.Derivative.Degree
import Purelib.Polynomial.Dense.Gaussian.Coprime.Decision
public import Purelib.Polynomial.Dense.Gaussian.Factorization.Identity
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Polynomial.Dense.Gaussian.Roots.Linear
public import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Basic
public import Purelib.Polynomial.Dense.Multiplication

open Purelib.Polynomial

section
@[expose] public section

/-!
# Finite irreducibility implies squarefreeness

Irreducibility is recorded in its constructive proper-divisor form: every
displayed nonzero divisor of degree strictly below the input degree is
constant.  Factorization is an exact zero test on a finite coefficient
difference.  The executable Euclidean gcd of a positive-degree polynomial and
its derivative is a proper divisor, so irreducibility turns it into the
constant gcd required by the numerical RFAP.
-/

namespace Purelib.Polynomial.Dense.Gaussian.Irreducible.Basic
open Purelib.Polynomial.Dense.Basic.DensePolynomial

/-- Finite proper-divisor formulation of irreducibility.  Every argument is a
displayed dense coefficient list, and `factorization` is a decidable zero test
on another finite coefficient list. -/
structure IrreducibleCertificate (p :
  Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial) where
  /-- The original polynomial is represented nonzero. -/ nonzero : p.isZero = false
  /-- The original polynomial has positive natural degree. -/ degreePositive : 0 < p.natDegree
  /-- Every displayed nonzero proper-degree divisor has degree zero.

Divisibility is witnessed by the exact zero test on the finite coefficient difference with a supplied cofactor. -/
  properDivisorConstant :
    ∀ (divisor cofactor : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial),
      (p - divisor * cofactor).isZero = true →
      divisor.isZero = false →
      divisor.natDegree < p.natDegree →
      divisor.natDegree = 0
end Purelib.Polynomial.Dense.Gaussian.Irreducible.Basic

end

public section

namespace Purelib.Polynomial.Dense.Gaussian.Irreducible.Basic.IrreducibleCertificate

open Purelib.Data.Gaussian.Basic (Canonical zero_mul sub_zero)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Roots
open Purelib.Polynomial.Dense.Gaussian

/-- A genuine root-free quadratic has the original finite proper-divisor irreducibility certificate.

Every nonconstant proper-degree divisor is linear. Its retained exact
linear-root constructor would produce a root of the original polynomial
through the supplied finite coefficient factorization, contradicting the
original root-free evidence. No root enumeration or factorization solver
is introduced.
-/
theorem ofQuadraticNoRoot (polynomial : CoefficientPolynomial) (degree : polynomial.natDegree = 2)
    (noRoot : ∀ point : Canonical, polynomial.eval point ≠ 0) : IrreducibleCertificate polynomial where
  nonzero := Degree.Linear.isZero_false_of_natDegree_pos
    ((by decide : 0 < 2).trans_eq degree.symm)
  degreePositive := (by decide : 0 < 2).trans_eq degree.symm
  properDivisorConstant := by
    intro divisor cofactor factorization _ proper
    have bounded : divisor.natDegree < 2 := proper.trans_eq degree
    have cases : divisor.natDegree = 0 ∨ divisor.natDegree = 1 := by omega0
    rcases cases with constant | linear
    · exact constant
    · let root : Linear.RootData divisor := Linear.rootData linear
      have original := DensePolynomial.eval_eq_zero_of_isZero factorization root.point
      rewrite [DensePolynomial.eval_sub, DensePolynomial.eval_mul, root.root,
        zero_mul, sub_zero] at original
      exact False.elim (noRoot root.point original)

end Purelib.Polynomial.Dense.Gaussian.Irreducible.Basic.IrreducibleCertificate

end

public section

namespace Purelib.Polynomial.Dense.Gaussian.Irreducible.Basic.IrreducibleCertificate

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Factorization
open Purelib.Algebra.Field (ExplicitField)

/-- A zero product with a retained nonzero right factor has zero left coefficients. -/
private theorem left_zero_of_product_zero (target remaining : CoefficientPolynomial)
    (remainingNonzero : remaining.isZero = false) (productZero : (target * remaining).isZero = true) :
    target.isZero = true := by
  cases observed : target.isZero with
  | true => rfl
  | false =>
    have nonzero := DensePolynomial.isZero_mul_eq_false observed remainingNonzero
    rewrite [nonzero] at productZero
    exact False.elim (Bool.noConfusion productZero)

/-- A nonzero smaller-degree product divisor must contain the original irreducible factor.

The supplied completed Euclidean result retains the common factor and both
cofactors. A constant common factor would cancel from the displayed product
and contradict its degree bound. Otherwise irreducibility identifies its
full degree, and the retained constant cofactor gives the explicit quotient.
-/
theorem divides_of_divides_product_of_degree_lt
    {polynomial : CoefficientPolynomial} (certificate : IrreducibleCertificate polynomial)
    (polynomialNormalized : polynomial.normalize = polynomial)
    (larger smaller factor : CoefficientPolynomial)
    (largerNonzero : larger.isZero = false)
    (smallerNonzero : smaller.isZero = false)
    (smallerNormalized : smaller.normalize = smaller)
    (less : smaller.natDegree < larger.natDegree)
    (result : Dense.GCD.BezoutResult larger polynomial)
    (resultOriginal : result = GCD.extendedGCD larger polynomial)
    (identity : Identity.ProductIdentity (polynomial * smaller) larger factor) :
    ∃ quotient : CoefficientPolynomial, Identity.ProductIdentity larger polynomial quotient := by
  have gcdNonzero := result.nonzero (Or.inl largerNonzero)
  have gcdBound := result.degreeLeRight certificate.nonzero
  have pIdentity : Identity.ProductIdentity polynomial result.gcd result.qFactor :=
    Identity.factorizationOfCandidateEvals _ _ _ (fun point _ => result.qIdentity point)
  by_cases smallerDegree : result.gcd.natDegree < polynomial.natDegree
  · have constant := certificate.properDivisorConstant _ _ pIdentity gcdNonzero smallerDegree
    let coprime := Coprime.Decision.certificateOfConstantGCD larger polynomial result resultOriginal
      gcdNonzero constant
    let quotient := coprime.left * smaller + coprime.right * factor
    have divided : Identity.ProductIdentity smaller larger quotient :=
      Identity.cancel_product larger polynomial smaller factor coprime.left coprime.right quotient rfl
        coprime.identity identity
    have quotientNonzero := Identity.right_isZero_false smallerNonzero smallerNormalized divided
    have degree := Identity.factor_natDegree_add smallerNonzero smallerNormalized largerNonzero
      quotientNonzero divided
    have impossible (first last extra : Nat) (less : last < first) (eq : first + extra = last) :
        False := by omega0
    exact False.elim (impossible _ _ _ less degree)
  · have sameDegree : result.gcd.natDegree = polynomial.natDegree := by omega0
    have factorNonzero := Identity.right_isZero_false certificate.nonzero polynomialNormalized pIdentity
    have degrees := Identity.factor_natDegree_add certificate.nonzero polynomialNormalized gcdNonzero
      factorNonzero pIdentity
    have factorDegree : result.qFactor.natDegree = 0 := by omega0
    let unit := result.qFactor.leadingCoeff
    have unitNonzero : unit ≠ 0 := DensePolynomial.leadingCoeff_ne_zero factorNonzero
    have factorConstant : result.qFactor = DensePolynomial.constant unit :=
      result.qFactorNormalized.symm.trans
        (DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero factorNonzero factorDegree)
    let quotient := DensePolynomial.scale unit⁻¹ result.pFactor
    refine ⟨quotient, Identity.factorizationOfCandidateEvals _ _ _ ?_⟩
    intro point _
    have original := result.qIdentity point
    rewrite [factorConstant, DensePolynomial.eval_constant] at original
    have inverse := ExplicitField.mul_inv_cancel unit unitNonzero
    have scalar (common unit value : Canonical) (inverse : unit * unit⁻¹ = 1) :
        common * value = (common * unit) * (unit⁻¹ * value) := by
      calc
        _ = common * (1 * value) :=
          congrArg (fun coefficient : Canonical => common * coefficient)
            (Data.Gaussian.Basic.one_mul value).symm
        _ = common * ((unit * unit⁻¹) * value) :=
          congrArg (fun coefficient : Canonical => common * (coefficient * value)) inverse.symm
        _ = _ := (congrArg (fun coefficient : Canonical => common * coefficient)
          (Data.Gaussian.Basic.mul_assoc unit unit⁻¹ value)).trans
            (Data.Gaussian.Basic.mul_assoc common unit (unit⁻¹ * value)).symm
    exact (result.pIdentity point).trans ((scalar _ _ _ inverse).trans
      (congrArg₂ (fun left right : Canonical => left * right) original.symm
        (DensePolynomial.eval_scale unit⁻¹ result.pFactor point).symm))

/-- A rational polynomial logarithmic derivative supported on a root-free irreducible factor has integral multiplicity.

Finite degree descent strips the same irreducible factor from the retained
nonzero polynomial. Each step uses the original Euclidean and derivative
operations and exact coefficient identities; the scalar derivative quotient
is its natural multiplicity times the original factor's logarithmic derivative.
-/
theorem logarithmic_derivative_multiple
    {polynomial : CoefficientPolynomial} (certificate : IrreducibleCertificate polynomial)
    (polynomialNormalized : polynomial.normalize = polynomial)
    (noRoot : ∀ point : Canonical, polynomial.eval point ≠ 0)
    (source factor : CoefficientPolynomial) (sourceNonzero : source.isZero = false)
    (sourceNormalized : source.normalize = source)
    (identity : Identity.ProductIdentity (polynomial * GCD.derivative source) source factor) :
    ∃ multiplicity : Nat, ∀ point : Canonical,
      polynomial.eval point * (GCD.derivative source).eval point =
        (multiplicity : Canonical) * (GCD.derivative polynomial).eval point * source.eval point := by
  have descent : ∀ degree : Nat, ∀ source : CoefficientPolynomial,
      source.natDegree = degree → source.isZero = false → source.normalize = source →
      ∀ factor : CoefficientPolynomial,
        Identity.ProductIdentity (polynomial * GCD.derivative source) source factor →
        ∃ multiplicity : Nat, ∀ point : Canonical,
          polynomial.eval point * (GCD.derivative source).eval point =
            (multiplicity : Canonical) * (GCD.derivative polynomial).eval point * source.eval point := by
    intro degree
    induction degree using Purelib.Data.Nat.Induction.strong with
    | step degree previous =>
      intro source sourceDegree sourceNonzero sourceNormalized factor identity
      by_cases constant : source.natDegree = 0
      · have sourceConstant := sourceNormalized.symm.trans
          (DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero sourceNonzero constant)
        refine ⟨0, ?_⟩
        intro point
        have derivativeConstant (value : Canonical) :
            (GCD.derivative (DensePolynomial.constant value)).eval point = 0 := by rfl
        have derivativeZero :=
          (congrArg (fun original : CoefficientPolynomial => (GCD.derivative original).eval point)
            sourceConstant).trans (derivativeConstant _)
        rewrite [derivativeZero, Nat.cast_zero]
        calc
          _ = 0 := Data.Gaussian.Basic.mul_zero _
          _ = 0 * source.eval point := (Data.Gaussian.Basic.zero_mul _).symm
          _ = _ := (congrArg (fun value : Canonical => value * source.eval point)
            (Data.Gaussian.Basic.zero_mul _)).symm
      · have positive : 0 < source.natDegree := Nat.pos_of_ne_zero constant
        let slope := (GCD.derivative source).normalize
        have slopeNonzero : slope.isZero = false :=
          (DensePolynomial.isZero_normalize _).trans
            (Derivative.Degree.derivative_isZero_false sourceNonzero positive)
        have slopeNormalized : slope.normalize = slope := DensePolynomial.normalize_normalize _
        have slopeLess : slope.natDegree < source.natDegree :=
          (DensePolynomial.natDegree_normalize _).trans_lt
            (Dense.Derivative.derivative_natDegree_lt sourceNonzero positive)
        have normalizedIdentity : Identity.ProductIdentity (polynomial * slope) source factor := by
          apply Identity.factorizationOfCandidateEvals
          intro point _
          exact (DensePolynomial.eval_mul polynomial slope point).trans
            ((congrArg (fun value : Canonical => polynomial.eval point * value)
              (DensePolynomial.eval_normalize _ point)).trans
                ((DensePolynomial.eval_mul _ _ point).symm.trans
                  (Identity.eval_factorization identity point)))
        obtain ⟨quotient, quotientIdentity⟩ := certificate.divides_of_divides_product_of_degree_lt
          polynomialNormalized source slope factor sourceNonzero slopeNonzero slopeNormalized slopeLess
            (GCD.extendedGCD source polynomial) rfl normalizedIdentity
        let next := quotient.normalize
        have divided : Identity.ProductIdentity source polynomial next := by
          apply Identity.factorizationOfCandidateEvals
          intro point _
          exact (Identity.eval_factorization quotientIdentity point).trans
            (congrArg (fun value : Canonical => polynomial.eval point * value)
              (DensePolynomial.eval_normalize quotient point).symm)
        have nextNonzero := Identity.right_isZero_false sourceNonzero sourceNormalized divided
        have nextNormalized : next.normalize = next := DensePolynomial.normalize_normalize _
        have degrees := Identity.factor_natDegree_add sourceNonzero sourceNormalized certificate.nonzero
          nextNonzero divided
        have nextLess : next.natDegree < degree := by
          have positive := certificate.degreePositive
          omega0
        let nextFactor := factor - GCD.derivative polynomial
        have nextIdentity : Identity.ProductIdentity (polynomial * GCD.derivative next) next nextFactor := by
          apply Identity.factorizationOfCandidateEvals
          intro point _
          have original := (DensePolynomial.eval_mul _ _ point).symm.trans
            (Identity.eval_factorization identity point)
          have sourceValue := Identity.eval_factorization divided point
          have sourceSlope := (Identity.eval_derivative_factorization divided point).trans
            (Dense.Derivative.eval_derivative_mul polynomial next point)
          have scalar (p dp q dq f ds s : Canonical)
              (nonzero : p ≠ 0) (original : p * ds = s * f)
              (sourceValue : s = p * q) (sourceSlope : ds = dp * q + p * dq) :
              p * dq = q * (f - dp) := by
            apply Data.Gaussian.Field.eq_of_mul_eq_mul_left nonzero
            calc
              p * (p * dq) = p * ds - p * dp * q := by rewrite [sourceSlope]; ring1
              _ = s * f - p * dp * q := congrArg (fun value : Canonical => value - p * dp * q) original
              _ = p * (q * (f - dp)) := by rewrite [sourceValue]; ring1
          exact (DensePolynomial.eval_mul _ _ point).trans
            ((scalar _ _ _ _ _ _ _ (noRoot point) original sourceValue sourceSlope).trans
              (congrArg (fun value : Canonical => next.eval point * value)
                (DensePolynomial.eval_sub factor (GCD.derivative polynomial) point).symm))
        obtain ⟨multiplicity, multiple⟩ := previous next.natDegree nextLess next rfl nextNonzero
          nextNormalized nextFactor nextIdentity
        refine ⟨multiplicity + 1, ?_⟩
        intro point
        have sourceValue := Identity.eval_factorization divided point
        have sourceSlope := (Identity.eval_derivative_factorization divided point).trans
          (Dense.Derivative.eval_derivative_mul polynomial next point)
        have scalar (p dp q dq ds s k : Canonical) (sourceValue : s = p * q)
            (sourceSlope : ds = dp * q + p * dq) (multiple : p * dq = k * dp * q) :
            p * ds = (k + 1) * dp * s := by
          calc
            _ = p * dp * q + p * (p * dq) := by rewrite [sourceSlope]; ring1
            _ = p * dp * q + p * (k * dp * q) :=
              congrArg (fun value : Canonical => p * dp * q + p * value) multiple
            _ = _ := by rewrite [sourceValue]; ring1
        have cast : ((multiplicity + 1 : Nat) : Canonical) = (multiplicity : Canonical) + 1 :=
          (Purelib.Algebra.NatCast.add multiplicity 1).trans
            (congrArg (fun value : Canonical => (multiplicity : Canonical) + value) Nat.cast_one)
        exact (scalar _ _ _ _ _ _ _ sourceValue sourceSlope (multiple point)).trans
          (congrArg (fun value : Canonical => value * (GCD.derivative polynomial).eval point * source.eval point)
            cast.symm)
  exact descent source.natDegree source rfl sourceNonzero sourceNormalized factor identity

/-- A reduced rational logarithmic derivative has an integral multiplicity difference.

The two supplied Bezout coefficients retain coprimality of the original
numerator and denominator. Their exact cleared equation supplies both
polynomial divisibilities. Finite degree descent and cancellation of the
nonzero coefficient product identify the constant numerator with the
integer multiplicity difference times the original factor's derivative.
-/
theorem quotient_logarithmic_difference
    {polynomial : CoefficientPolynomial} (certificate : IrreducibleCertificate polynomial)
    (polynomialNormalized : polynomial.normalize = polynomial)
    (noRoot : ∀ point : Canonical, polynomial.eval point ≠ 0)
    (numerator denominator left right : CoefficientPolynomial)
    (numeratorNonzero : numerator.isZero = false) (denominatorNonzero : denominator.isZero = false)
    (numeratorNormalized : numerator.normalize = numerator)
    (denominatorNormalized : denominator.normalize = denominator)
    (unit : ∀ point : Canonical,
      1 = left.eval point * numerator.eval point + right.eval point * denominator.eval point)
    (coefficient : Canonical)
    (equation : (polynomial * (GCD.derivative numerator * denominator -
        numerator * GCD.derivative denominator) - DensePolynomial.scale coefficient (numerator * denominator)).isZero =
      true) :
    ∃ first last : Nat,
      (DensePolynomial.constant coefficient -
        (DensePolynomial.scale (first : Canonical) (GCD.derivative polynomial) -
          DensePolynomial.scale (last : Canonical) (GCD.derivative polynomial))).isZero = true := by
  let numeratorFactor := polynomial * GCD.derivative denominator + DensePolynomial.scale coefficient denominator
  let denominatorFactor := polynomial * GCD.derivative numerator - DensePolynomial.scale coefficient numerator
  have equationValue (point : Canonical) :
      polynomial.eval point * ((GCD.derivative numerator).eval point * denominator.eval point -
        numerator.eval point * (GCD.derivative denominator).eval point) -
          coefficient * (numerator.eval point * denominator.eval point) = 0 := by
    have value := DensePolynomial.eval_eq_zero_of_isZero equation point
    rewrite [DensePolynomial.eval_sub, DensePolynomial.eval_mul, DensePolynomial.eval_sub,
      DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_scale,
      DensePolynomial.eval_mul] at value
    exact value
  have numeratorProduct : Identity.ProductIdentity
      (denominator * (polynomial * GCD.derivative numerator)) numerator numeratorFactor := by
    apply Identity.factorizationOfCandidateEvals
    intro point _
    have scalar (p dp q dq c base : Canonical)
        (equation : base * (dp * q - p * dq) - c * (p * q) = 0) :
        q * (base * dp) = p * (base * dq + c * q) := by
      calc
        _ = (base * (dp * q - p * dq) - c * (p * q)) + p * (base * dq + c * q) := by ring1
        _ = 0 + p * (base * dq + c * q) :=
          congrArg (fun value : Canonical => value + p * (base * dq + c * q)) equation
        _ = _ := Data.Gaussian.Basic.zero_add _
    exact (DensePolynomial.eval_mul _ _ point).trans
      ((congrArg (fun value : Canonical => denominator.eval point * value)
        (DensePolynomial.eval_mul _ _ point)).trans
          ((scalar _ _ _ _ _ _ (equationValue point)).trans
            (congrArg (fun value : Canonical => numerator.eval point * value)
              ((DensePolynomial.eval_add _ _ point).trans
                (congrArg₂ (fun first last : Canonical => first + last)
                  (DensePolynomial.eval_mul _ _ point) (DensePolynomial.eval_scale _ _ point))).symm)))
  have denominatorProduct : Identity.ProductIdentity
      (numerator * (polynomial * GCD.derivative denominator)) denominator denominatorFactor := by
    apply Identity.factorizationOfCandidateEvals
    intro point _
    have scalar (p dp q dq c base : Canonical)
        (equation : base * (dp * q - p * dq) - c * (p * q) = 0) :
        p * (base * dq) = q * (base * dp - c * p) := by
      calc
        _ = q * (base * dp - c * p) - (base * (dp * q - p * dq) - c * (p * q)) := by ring1
        _ = q * (base * dp - c * p) - 0 :=
          congrArg (fun value : Canonical => q * (base * dp - c * p) - value) equation
        _ = _ := Data.Gaussian.Basic.sub_zero _
    exact (DensePolynomial.eval_mul _ _ point).trans
      ((congrArg (fun value : Canonical => numerator.eval point * value)
        (DensePolynomial.eval_mul _ _ point)).trans
          ((scalar _ _ _ _ _ _ (equationValue point)).trans
            (congrArg (fun value : Canonical => denominator.eval point * value)
              ((DensePolynomial.eval_sub _ _ point).trans
                (congrArg₂ (fun first last : Canonical => first - last)
                  (DensePolynomial.eval_mul _ _ point) (DensePolynomial.eval_scale _ _ point))).symm)))
  let numeratorQuotient := left * (polynomial * GCD.derivative numerator) + right * numeratorFactor
  let denominatorQuotient := right * (polynomial * GCD.derivative denominator) + left * denominatorFactor
  have numeratorDivides := Identity.cancel_product numerator denominator (polynomial * GCD.derivative numerator)
    numeratorFactor left right numeratorQuotient rfl unit numeratorProduct
  have denominatorDivides := Identity.cancel_product denominator numerator (polynomial * GCD.derivative denominator)
    denominatorFactor right left denominatorQuotient rfl
      (fun point => (unit point).trans (Data.Gaussian.Basic.add_comm _ _)) denominatorProduct
  obtain ⟨first, firstMultiple⟩ := certificate.logarithmic_derivative_multiple polynomialNormalized noRoot
    numerator numeratorQuotient numeratorNonzero numeratorNormalized numeratorDivides
  obtain ⟨last, lastMultiple⟩ := certificate.logarithmic_derivative_multiple polynomialNormalized noRoot
    denominator denominatorQuotient denominatorNonzero denominatorNormalized denominatorDivides
  let mismatch := DensePolynomial.constant coefficient -
    (DensePolynomial.scale (first : Canonical) (GCD.derivative polynomial) -
      DensePolynomial.scale (last : Canonical) (GCD.derivative polynomial))
  have zeroProduct : Identity.ProductIdentity 0 mismatch (numerator * denominator) := by
    apply Identity.factorizationOfCandidateEvals
    intro point _
    have scalar (p dp q dq c base derivative first last : Canonical)
        (equation : base * (dp * q - p * dq) - c * (p * q) = 0)
        (firstMultiple : base * dp = first * derivative * p)
        (lastMultiple : base * dq = last * derivative * q) :
        0 = (c - (first * derivative - last * derivative)) * (p * q) := by
      calc
        _ = -(0 : Canonical) := by rfl
        _ = -(base * (dp * q - p * dq) - c * (p * q)) :=
          (congrArg (fun value : Canonical => -value) equation).symm
        _ = -((base * dp) * q - p * (base * dq) - c * (p * q)) := by ring1
        _ = -((first * derivative * p) * q - p * (last * derivative * q) - c * (p * q)) := by
          rewrite [firstMultiple, lastMultiple]
          rfl
        _ = _ := by ring1
    exact (DensePolynomial.eval_zero point).trans
      ((scalar _ _ _ _ _ _ _ _ _ (equationValue point) (firstMultiple point) (lastMultiple point)).trans
        (congrArg₂ (fun first last : Canonical => first * last)
          ((DensePolynomial.eval_sub _ _ point).trans
            (congrArg₂ (fun first last : Canonical => first - last) (DensePolynomial.eval_constant _ point)
              ((DensePolynomial.eval_sub _ _ point).trans
                (congrArg₂ (fun first last : Canonical => first - last)
                  (DensePolynomial.eval_scale _ _ point) (DensePolynomial.eval_scale _ _ point))))).symm
          (DensePolynomial.eval_mul _ _ point).symm))
  have productZero : (mismatch * (numerator * denominator)).isZero = true :=
    (congrArg (fun original : CoefficientPolynomial => original.isZero)
      (Identity.normalized_product zeroProduct)).symm.trans rfl
  have mismatchZero : mismatch.isZero = true := left_zero_of_product_zero mismatch (numerator * denominator)
    (DensePolynomial.isZero_mul_eq_false numeratorNonzero denominatorNonzero) productZero
  have mismatchOriginal : mismatch = DensePolynomial.constant coefficient -
      (DensePolynomial.scale (first : Canonical) (GCD.derivative polynomial) -
        DensePolynomial.scale (last : Canonical) (GCD.derivative polynomial)) := rfl
  exact ⟨first, last, Eq.mp (congrArg (fun original : CoefficientPolynomial => original.isZero = true)
    mismatchOriginal) mismatchZero⟩

/-- A retained Euclidean reduction gives the same integral logarithmic multiplicity difference.

The original numerator and denominator need not be reduced or normalized.
Their supplied common factor, cofactors and unit Bezout identity transport
the cleared equation to the same reduced pair without rebuilding either
original polynomial or replacing its derivative owner.
-/
theorem quotient_logarithmic_difference_of_gcd
    {polynomial : CoefficientPolynomial} (certificate : IrreducibleCertificate polynomial)
    (polynomialNormalized : polynomial.normalize = polynomial)
    (noRoot : ∀ point : Canonical, polynomial.eval point ≠ 0)
    (numerator denominator : CoefficientPolynomial)
    (numeratorNonzero : numerator.isZero = false) (denominatorNonzero : denominator.isZero = false)
    (result : Dense.GCD.BezoutResult numerator denominator) (coefficient : Canonical)
    (equation : (polynomial * (GCD.derivative numerator * denominator -
        numerator * GCD.derivative denominator) - DensePolynomial.scale coefficient (numerator * denominator)).isZero =
      true) :
    ∃ first last : Nat,
      (DensePolynomial.constant coefficient -
        (DensePolynomial.scale (first : Canonical) (GCD.derivative polynomial) -
          DensePolynomial.scale (last : Canonical) (GCD.derivative polynomial))).isZero = true := by
  have gcdNonzero := result.nonzero (Or.inl numeratorNonzero)
  have numeratorIdentity : Identity.ProductIdentity numerator result.gcd result.pFactor :=
    Identity.factorizationOfCandidateEvals _ _ _ (fun point _ => result.pIdentity point)
  have denominatorIdentity : Identity.ProductIdentity denominator result.gcd result.qFactor :=
    Identity.factorizationOfCandidateEvals _ _ _ (fun point _ => result.qIdentity point)
  have normalizedNumeratorIdentity : Identity.ProductIdentity numerator.normalize result.gcd result.pFactor :=
    Identity.factorizationOfCandidateEvals _ _ _
      (fun point _ => (DensePolynomial.eval_normalize numerator point).trans (result.pIdentity point))
  have normalizedDenominatorIdentity : Identity.ProductIdentity denominator.normalize result.gcd result.qFactor :=
    Identity.factorizationOfCandidateEvals _ _ _
      (fun point _ => (DensePolynomial.eval_normalize denominator point).trans (result.qIdentity point))
  have numeratorFactorNonzero := Identity.right_isZero_false
    ((DensePolynomial.isZero_normalize numerator).trans numeratorNonzero)
    (DensePolynomial.normalize_normalize numerator) normalizedNumeratorIdentity
  have denominatorFactorNonzero := Identity.right_isZero_false
    ((DensePolynomial.isZero_normalize denominator).trans denominatorNonzero)
    (DensePolynomial.normalize_normalize denominator) normalizedDenominatorIdentity
  let reduced := polynomial * (GCD.derivative result.pFactor * result.qFactor -
    result.pFactor * GCD.derivative result.qFactor) -
      DensePolynomial.scale coefficient (result.pFactor * result.qFactor)
  have zeroProduct : Identity.ProductIdentity 0 (result.gcd * result.gcd) reduced := by
    apply Identity.factorizationOfCandidateEvals
    intro point _
    have equationValue := DensePolynomial.eval_eq_zero_of_isZero equation point
    rewrite [DensePolynomial.eval_sub, DensePolynomial.eval_mul, DensePolynomial.eval_sub,
      DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_scale,
      DensePolynomial.eval_mul] at equationValue
    have numeratorSlope := (Identity.eval_derivative_factorization numeratorIdentity point).trans
      (Dense.Derivative.eval_derivative_mul result.gcd result.pFactor point)
    have denominatorSlope := (Identity.eval_derivative_factorization denominatorIdentity point).trans
      (Dense.Derivative.eval_derivative_mul result.gcd result.qFactor point)
    have scalar (base c p dp q dq g dg u du v dv : Canonical)
        (equation : base * (dp * q - p * dq) - c * (p * q) = 0)
        (pValue : p = g * u) (qValue : q = g * v)
        (pSlope : dp = dg * u + g * du) (qSlope : dq = dg * v + g * dv) :
        0 = (g * g) * (base * (du * v - u * dv) - c * (u * v)) := by
      calc
        _ = base * (dp * q - p * dq) - c * (p * q) := equation.symm
        _ = _ := by rewrite [pValue, qValue, pSlope, qSlope]; ring1
    have reducedValue : reduced.eval point = polynomial.eval point *
        ((GCD.derivative result.pFactor).eval point * result.qFactor.eval point -
          result.pFactor.eval point * (GCD.derivative result.qFactor).eval point) -
            coefficient * (result.pFactor.eval point * result.qFactor.eval point) := by
      exact (DensePolynomial.eval_sub _ _ point).trans
        (congrArg₂ (fun first last : Canonical => first - last)
          ((DensePolynomial.eval_mul _ _ point).trans
            (congrArg (fun value : Canonical => polynomial.eval point * value)
              ((DensePolynomial.eval_sub _ _ point).trans
                (congrArg₂ (fun first last : Canonical => first - last)
                  (DensePolynomial.eval_mul _ _ point) (DensePolynomial.eval_mul _ _ point)))))
          ((DensePolynomial.eval_scale _ _ point).trans
            (congrArg (fun value : Canonical => coefficient * value) (DensePolynomial.eval_mul _ _ point))))
    exact (DensePolynomial.eval_zero point).trans
      ((scalar _ _ _ _ _ _ _ _ _ _ _ _ equationValue (result.pIdentity point) (result.qIdentity point)
        numeratorSlope denominatorSlope).trans
          (congrArg₂ (fun first last : Canonical => first * last)
            (DensePolynomial.eval_mul _ _ point).symm reducedValue.symm))
  have productZero : (reduced * (result.gcd * result.gcd)).isZero = true :=
    (congrArg (fun original : CoefficientPolynomial => original.isZero)
      (Identity.normalized_product (Identity.factorization_swap zeroProduct))).symm.trans rfl
  have reducedZero : reduced.isZero = true := left_zero_of_product_zero reduced (result.gcd * result.gcd)
    (DensePolynomial.isZero_mul_eq_false gcdNonzero gcdNonzero) productZero
  exact certificate.quotient_logarithmic_difference polynomialNormalized noRoot result.pFactor result.qFactor
    result.factorLeft result.factorRight numeratorFactorNonzero denominatorFactorNonzero result.pFactorNormalized
      result.qFactorNormalized result.factorIdentity coefficient reducedZero

end Purelib.Polynomial.Dense.Gaussian.Irreducible.Basic.IrreducibleCertificate

end
