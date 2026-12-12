module

import TestPurelib.Curves.Superelliptic.Inputs
import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Primitive
import Purelib.Approximation.InverseRootPolynomial.Seed
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Data.Rat.Fraction.Power.Order
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Gaussian.Power
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Dense.Gaussian.GCD
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Vector.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

/-!
# Full mixed primitive caches on retained positive-power Models

The degree-one input tests its empty differential family. The quartic
three-sheet input keeps two denominator rows and a nonzero linear row
coefficient. Its actual cached polynomial output supplies an independent
3/7 comparison with a fixed positive tolerance.
-/

namespace TestPurelib.Curves.Superelliptic.Primitives

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian.Equivalence (Equivalent Comparison)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open TestPurelib.Curves.Superelliptic.Inputs

/-- The original three-sheet reciprocal degree. -/
private def cubic : Nat.Positive.RootDegree := ⟨3, by decide⟩

/-- The Model's original degree-dependent contraction ceiling. -/
private def ceiling : Fraction.Rational := InverseRootPolynomial.Power.threshold cubic

/-- The retained ceiling has its original threshold identity. -/
private theorem ceiling_eq : ceiling = InverseRootPolynomial.Power.threshold cubic := rfl

/-- A positive square radius paid by the original seed-radius operation. -/
private def radius : Fraction.Rational := InverseRootPolynomial.Power.seedRadius 1 ceiling 1

/-- The same paid seed radius is positive. -/
private theorem radius_positive : 0 < radius :=
  InverseRootPolynomial.Power.seedRadius_positive (by decide)
    (InverseRootPolynomial.Power.threshold_positive cubic) (by decide)

/-- Both fixed Models use the same proper positive centered square. -/
private def domain : Box := Box.Square.Centered.Affine.centeredSquare 0 radius radius_positive.le

/-- The retained square has positive side lengths. -/
private theorem domain_proper : domain.Proper := Box.Square.Centered.centeredSquare_proper 0 radius_positive

/-- The original paid square bounds every displayed displacement by the actual Model ceiling. -/
private theorem point_small {point : Canonical} (inside : domain.Contains point) : normSq point ≤ ceiling := by
  have spatial := Box.Square.Centered.centeredSquare_normSq_sub_center_le 0 radius_positive.le inside
  have paid : 2 * radius ^ 2 ≤ ceiling := by
    have original := InverseRootPolynomial.Power.seedRadius_payment
      (cap := 1) (target := ceiling) (slope := 1) (by decide)
      (InverseRootPolynomial.Power.threshold_positive cubic) (by decide)
    exact (Fraction.one_mul _).symm.trans_le original
  exact ((congrArg normSq (Gaussian.Basic.sub_zero point)).symm.trans_le spatial).trans paid

/-- The actual seed minus one satisfies the cubic inverse residual bound for each original positive power input.

Every point belongs to the same paid proper square. The exact residual is
the displayed positive power of that point; its quadrance is bounded by
the original Model threshold through the retained seed-radius payment.
-/
private theorem seed_small (exponent : Nat.Positive.RootDegree) (point : Canonical)
    (inside : domain.Contains point) :
    normSq (1 - (Power.Gaussian.rootPolynomial 1 exponent).eval point * (-1 : Canonical) ^ cubic.value) ≤
      ceiling := by
  have cube : (-1 : Canonical) ^ cubic.value = -1 := by decide
  have residual : 1 - (Power.Gaussian.rootPolynomial 1 exponent).eval point * (-1 : Canonical) ^ cubic.value =
      point ^ exponent.value := by
    rw [Power.Gaussian.rootPolynomial_eval, cube]
    ring1
  have small := point_small inside
  have unit : normSq point ≤ 1 := small.trans
    ((InverseRootPolynomial.Power.threshold_le_sixteenth cubic).trans (by decide))
  exact ((congrArg normSq residual).trans (Gaussian.Power.normSq_pow point exponent.value)).trans_le
    ((Fraction.Power.Order.pow_le_self_of_nonnegative_le_one
      (Gaussian.Norm.Basic.normSq_nonneg point) unit exponent.positive).trans small)

/-- Construct the actual original polynomial Model once from the paid seed and ceiling. -/
private def seedModel (exponent : Nat.Positive.RootDegree) :
    InverseRootPolynomial.Model (Power.Gaussian.rootPolynomial 1 exponent) domain cubic :=
  InverseRootPolynomial.Model.ofSeedPower cubic (Power.Gaussian.rootPolynomial 1 exponent) domain (-1)
    ceiling ceiling_eq (fun point inside =>
      (Gaussian.Norm.Basic.normSq_eq_canonical _).symm.trans_le (seed_small exponent point inside))

/-- Read the supplied seed through the constructor's original scalar law. -/
private theorem seed_value (exponent : Nat.Positive.RootDegree) :
    (seedModel exponent).value = DensePolynomial.constant (-1) :=
  InverseRootPolynomial.Model.ofSeedPower_value cubic (Power.Gaussian.rootPolynomial 1 exponent) domain (-1)
    ceiling ceiling_eq (fun point inside =>
      (Gaussian.Norm.Basic.normSq_eq_canonical _).symm.trans_le (seed_small exponent point inside))

/-- The degree-one curve retains its complete zero-dimensional coefficient vector. -/
private def linearCoefficients : GaussianVector linearCurve.toCurve.differentialDimension := vectorOfFn (fun _ => 0)

/-- Retain the original degree-one row bank once. -/
private def linearRows := linearCurve.toCurve.prepareRowPolynomials linearCoefficients

/-- Retain the original degree-one Model once. -/
private def linearModel := seedModel ⟨1, by decide⟩

/-- The empty differential family still constructs its original full finite primitive. -/
private def linearMixed := linearRows.prepareMixedPrimitive linearModel
  (InverseRootPolynomial.Power.inverse cubic) rfl 0

/-- Read the actual coefficient cache through the full saved-row evaluation law.

The retained seed Model supplies its constant reciprocal polynomial. Both
saved denominator rows vanish for the empty differential family, so their
complete mixed polynomial has zero value at the original center.
-/
private theorem linear_value : linearMixed.polynomial.eval 0 = 0 := by
  have original := congrArg (fun polynomial : CoefficientPolynomial => polynomial.eval 0)
    linearMixed.polynomial_eq
  have refined := congrArg
    (fun model : InverseRootPolynomial.Model linearCurve.polynomial domain cubic => model.value)
    linearMixed.1.property
  have inverseValue := refined.trans (seed_value ⟨1, by decide⟩)
  have expanded := original.trans
    ((congrArg (fun inverse : CoefficientPolynomial => (linearRows.reciprocalPolynomial inverse).eval 0)
      inverseValue).trans (linearRows.reciprocalPolynomial_eval (DensePolynomial.constant (-1)) 0))
  have first : (linearRows.val (0 : Fin 2)).eval 0 = 0 :=
    ((congrArg (fun polynomial : CoefficientPolynomial => polynomial.eval 0) (linearRows.row_eq 0)).trans
      (linearCurve.toCurve.rowPolynomial_eval linearCoefficients (0 : Fin 2) 0)).trans (by decide)
  have last : (linearRows.val (1 : Fin 2)).eval 0 = 0 :=
    ((congrArg (fun polynomial : CoefficientPolynomial => polynomial.eval 0) (linearRows.row_eq 1)).trans
      (linearCurve.toCurve.rowPolynomial_eval linearCoefficients (1 : Fin 2) 0)).trans (by decide)
  apply expanded.trans
  change (0 + (linearRows.val (0 : Fin 2)).eval 0 * (-1) ^ 1 +
    (linearRows.val (1 : Fin 2)).eval 0 * (-1) ^ 2 : Canonical) = 0
  rw [first, last]
  ring1

/-- The same actual primitive's derivative reads the empty original differential sum. -/
private theorem linear_derivative : (Dense.Gaussian.GCD.derivative linearMixed.primitive.value).eval 0 = 0 :=
  (linearMixed.primitive.derivative_eq 0).trans linear_value

/-- The quartic coefficient spine is ordered as two distinct denominator families, with a nonzero linear entry. -/
private def quarticCoefficients : GaussianVector quarticCurve.toCurve.differentialDimension :=
  vectorOfFn fun index => if index.val = 0 then 2 else if index.val = 1 then 3 else 5

/-- Retain both complete original quartic denominator rows once. -/
private def quarticRows := quarticCurve.toCurve.prepareRowPolynomials quarticCoefficients

/-- Retain the original quartic Model once on the same proper seed square. -/
private def quarticModel := seedModel ⟨4, by decide⟩

/-- Retain one full mixed polynomial and its original DensePrimitive from that same Model and row bank. -/
private def quarticMixed := quarticRows.prepareMixedPrimitive quarticModel
  (InverseRootPolynomial.Power.inverse cubic) rfl 0

/-- The same saved quartic rows read their original independent coefficients at every supplied point.

Both denominator rows and the nonzero linear coefficient belong to the
same retained full polynomial. This scalar polynomial identity is global;
it does not assert inverse approximation outside the saved Model square.
-/
private theorem quartic_value (point : Canonical) : quarticMixed.polynomial.eval point = 1 + 5 * point := by
  have original := congrArg (fun polynomial : CoefficientPolynomial => polynomial.eval point)
    quarticMixed.polynomial_eq
  have refined := congrArg
    (fun model : InverseRootPolynomial.Model quarticCurve.polynomial domain cubic => model.value)
    quarticMixed.1.property
  have inverseValue := refined.trans (seed_value ⟨4, by decide⟩)
  have expanded := original.trans
    ((congrArg (fun inverse : CoefficientPolynomial => (quarticRows.reciprocalPolynomial inverse).eval point)
      inverseValue).trans (quarticRows.reciprocalPolynomial_eval (DensePolynomial.constant (-1)) point))
  have firstRead := quarticRows.row_eq (0 : Fin 2)
  have lastRead := quarticRows.row_eq (1 : Fin 2)
  have first : (quarticRows.val (0 : Fin 2)).eval point = 2 := by
    have scalar := (congrArg (fun polynomial : CoefficientPolynomial => polynomial.eval point) firstRead).trans
      (quarticCurve.toCurve.rowPolynomial_eval quarticCoefficients (0 : Fin 2) point)
    exact scalar.trans (by change (0 + 2 * point ^ 0 : Canonical) = 2; ring1)
  have last : (quarticRows.val (1 : Fin 2)).eval point = 3 + 5 * point := by
    have scalar := (congrArg (fun polynomial : CoefficientPolynomial => polynomial.eval point) lastRead).trans
      (quarticCurve.toCurve.rowPolynomial_eval quarticCoefficients (1 : Fin 2) point)
    exact scalar.trans (by change (0 + 3 * point ^ 0 + 5 * point ^ 1 : Canonical) = 3 + 5 * point; ring1)
  apply expanded.trans
  refine (congrArg (fun inverse : Canonical => sumFin fun index : Fin 2 =>
    (quarticRows.val index).eval point * inverse ^ (index.val + 1))
      (DensePolynomial.eval_constant (-1 : Canonical) point)).trans ?_
  change (0 + (quarticRows.val (0 : Fin 2)).eval point * (-1) ^ 1 +
    (quarticRows.val (1 : Fin 2)).eval point * (-1) ^ 2 : Canonical) = 1 + 5 * point
  rw [first, last]
  ring1

/-- Both denominator rows survive: their actual sum has nonzero constant coefficient one. -/
private theorem quartic_constant : quarticMixed.polynomial.eval 0 = 1 :=
  (quartic_value 0).trans (by decide)

/-- The higher original row coefficient survives in the same finite polynomial's global algebraic reading. -/
private theorem quartic_nonconstant : quarticMixed.polynomial.eval 1 = 6 :=
  (quartic_value 1).trans (by decide)

/-- The actual cached DensePrimitive retains the full nonzero mixed coefficient at the model center. -/
private theorem quartic_derivative : (Dense.Gaussian.GCD.derivative quarticMixed.primitive.value).eval 0 = 1 :=
  (quarticMixed.primitive.derivative_eq 0).trans quartic_constant

/-- The original direct natural-cast law proves positivity of the fixed comparison target. -/
private theorem target_positive : (0 : Fraction.Rational) < 1 / 64 :=
  Fraction.Order.Field.div_pos_direct (by decide)
    (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide))

/-- Retain the actual cached full-polynomial observation and its independently indexed reference comparison.

The expected nonzero constant is derived from the full original row sum.
The same two actual streams and returned Comparison are data values,
with independent starts 3/7 and one unchanged target 1/64.
-/
private def observation :
    (actual : GeometricApproximation) × (reference : GeometricApproximation) ×
      Comparison actual.toApproximation reference.toApproximation 3 7 (1 / 64) :=
  let actual := Geometric.polynomialEval quarticMixed.polynomial
    (GeometricApproximation.exact 0)
  let reference := GeometricApproximation.exact 1
  let comparison := Equivalent.of_constant_samples actual.toApproximation reference.toApproximation 1
    (fun index => (GeometricApproximation.toApproximation_sample actual index).trans
      ((Geometric.polynomialEval_sample quarticMixed.polynomial
        (GeometricApproximation.exact 0) index).trans quartic_constant))
    (fun _ => rfl)
  ⟨actual, reference, comparison.compare 3 7 (1 / 64) target_positive⟩

/-- Both actual requested floors survive independently in the same returned comparison. -/
private theorem observation_floors : 3 ≤ observation.2.2.leftIndex ∧ 7 ≤ observation.2.2.rightIndex :=
  ⟨observation.2.2.left_ge, observation.2.2.right_ge⟩

/-- Unequal later observations consume the same cached full polynomial and original returned payment. -/
private theorem independently_later :
    normSq (observation.1.toApproximation.sample (observation.2.2.leftIndex + 2) -
      observation.2.1.toApproximation.sample (observation.2.2.rightIndex + 4)) < 1 / 64 :=
  observation.2.2.close (Nat.le_add_right _ _) (Nat.le_add_right _ _)

end TestPurelib.Curves.Superelliptic.Primitives
