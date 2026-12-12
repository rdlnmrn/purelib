module

public import Purelib.Curves.Superelliptic.Differentials.Polynomial.Face.InverseModel.Alignment
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Primitive
import Purelib.Integration.InverseModel.InverseModelDerivativeBounds
import Purelib.Polynomial.Clearance.Box.Region
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Power.Residual.Bounds

open Purelib.Integration.InverseModel

open Purelib.Approximation

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Finite mixed primitives on the same aligned physical-face square

The original model is refined once at a supplied finite index. The same
saved rows form its mixed reciprocal polynomial, and the original dense
primitive constructor consumes that actual polynomial value once. Original
clearance and same-query residual payments control reciprocal and mixed
reading errors on the retained square.
-/

public section

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation

open Purelib
open Purelib.Curves.Superelliptic.Curve
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial
open Dense.Gaussian
open Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rational
open Purelib.Approximation.Rational.Geometric
open Purelib.Roots.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)
open Purelib.Algebra.FiniteSum.Fin

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {rows : curve.RowPolynomials coefficients} {nonzero : NonzeroGaussianVector coefficients}
  {prepared : FaceEvaluation rows nonzero budget mesh coordinates} {sourcePolynomial : CoefficientPolynomial}
  {current : Nat} {sampled : Sampling prepared sourcePolynomial current}
  {value : Value prepared sourcePolynomial sampled} {cap : Fraction.Rational}
  {neighborhood : Neighborhood prepared sourcePolynomial sampled value cap} {start : Nat}

/-- The same whole-cell clearance restricts to the actual retained aligned square without recalculating its bound. -/
def domainClearance (retained : AlignedInversePreparation neighborhood start) :
    Clearance.Box.Region.RegionClearance curve.polynomial retained.domain.2.val :=
  ⟨clearance.bound, clearance.positive, fun point inside =>
    clearance.lower point (budget.leaf_contains
      (coordinates.leaf mesh (Coordinates.firstRow mesh coordinates)).1.property
      (neighborhood.inside_leaf (retained.seed.domain.2.property.2.2.1.contains
        (retained.domain.2.property.2.2.1.contains inside))))⟩

/-- The original energy budget specializes the same full-row radius and multiplier at its original cell floor. -/
@[expose] def PrimitivePayment (retained : AlignedInversePreparation neighborhood start) : Type :=
  RowPolynomials.PrimitivePayment rows retained.domain.2.val clearance.bound

/-- Retain the original energy payment using the same actual rows, domain and unchanged positive floor. -/
def preparePrimitivePayment (retained : AlignedInversePreparation neighborhood start) : PrimitivePayment retained :=
  RowPolynomials.preparePrimitivePayment rows retained.domain.2.val clearance.bound clearance.positive

/-- The original energy primitive is the same three-field retained full-row Model refinement. -/
@[expose] def MixedPrimitive (retained : AlignedInversePreparation neighborhood start) (index : Nat) : Type :=
  RowPolynomials.MixedPrimitive rows retained.model retained.scalars.inverse retained.scalars.inverseData.property index

/-- Refine the same original energy Model once through the shared full-row primitive producer. -/
def prepareMixedPrimitive (retained : AlignedInversePreparation neighborhood start) (index : Nat) :
    MixedPrimitive retained index :=
  RowPolynomials.prepareMixedPrimitive rows retained.model retained.scalars.inverse
    retained.scalars.inverseData.property index

namespace MixedPrimitive

variable {retained : AlignedInversePreparation neighborhood start} {index : Nat}

/-- Read the same original finite refinement value. -/
@[expose] def model (mixed : MixedPrimitive retained index) :
    InverseRootPolynomial.Model curve.polynomial retained.domain.2.val degree := mixed.1.val

/-- Read the actual saved complete mixed polynomial. -/
@[expose] def polynomial (mixed : MixedPrimitive retained index) : CoefficientPolynomial := mixed.2.1.val

/-- Read the original dense primitive built from that exact mixed polynomial. -/
@[expose] def primitive (mixed : MixedPrimitive retained index) :
    Primitive.Certificate.DensePrimitive mixed.polynomial retained.domain.2.val := mixed.2.2

/-- The retained mixed polynomial is the same full original-row sum at the actual retained finite model value. -/
theorem polynomial_eq (mixed : MixedPrimitive retained index) :
    mixed.polynomial = rows.reciprocalPolynomial mixed.model.value := mixed.2.1.property

end MixedPrimitive

variable {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}

/-- The same original paid query residual gives a common positive quadrance floor for its actual later Y reading. -/
theorem reading_lower (retained : AlignedInversePreparation neighborhood start)
    (payment : RefinementPayment retained) (bounds : PrimitivePayment retained)
    (query : Coordinates.QueryAt budget mesh coordinates
      ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩ outer inner outerUnit innerUnit)
    (stage : Nat) (later : payment.2.stage ≤ stage) :
    bounds.1.val ≤ normSq (query.geometric.sample stage) := by
  let point := query.input.sample stage
  have cellInside := budget.leaf_contains (coordinates.leaf mesh (Coordinates.firstRow mesh coordinates)).1.property
    (query.input_inside stage)
  have radicandLower := clearance.lower point cellInside
  have stagePaid : quarterRadius 1 stage ≤ clearance.bound / 4 :=
    (payment.2.later_accurate later).le.trans
      (payment.1.property.1.trans_le (Basic.min_le_left _ _))
  have residual := (query.power_residual stage).trans
    (stagePaid.trans (Field.divide_mono radicandLower (by decide)))
  have rootLower := Gaussian.Power.Residual.Bounds.normSq_lower_of_power_residual degree.positive residual
  have minimum : min 1 (clearance.bound / 4) ≤ min 1 (normSq (curve.polynomial.eval point) / 4) :=
    Basic.le_min (Basic.min_le_left _ _)
      ((Basic.min_le_right _ _).trans (Field.divide_mono radicandLower (by decide)))
  exact bounds.1.property.1.trans_le (minimum.trans rootLower)

/-- The retained mixed polynomial approaches the exact rational full sum at the SAME actual later Y reciprocal. -/
theorem mixed_reading_error (retained : AlignedInversePreparation neighborhood start)
    (payment : RefinementPayment retained) (bounds : PrimitivePayment retained)
    (index : Nat) (mixed : MixedPrimitive retained index)
    (query : Coordinates.QueryAt budget mesh coordinates
      ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩ outer inner outerUnit innerUnit)
    (inside : retained.domain.2.val.Contains (query.input.sample 0)) (stage : Nat) (later : payment.2.stage ≤ stage) :
    normSq (mixed.polynomial.eval (query.input.sample 0) -
      sumFin (fun row => (rows.val row).eval (query.input.sample 0) *
        ((query.geometric.sample stage)⁻¹) ^ (row.val + 1))) ≤
      bounds.2.2.val * ((quarterRadius (retained.scalars.allowance / 4) index +
        64 * normSq retained.scalars.inverse * (quarterRadius 1 stage / clearance.bound)) /
          normSq (query.geometric.sample stage)) := by
  let point := query.input.sample 0
  let root := query.geometric.sample stage
  have lower := retained.reading_lower payment bounds query stage later
  have positive : 0 < normSq root := bounds.1.property.2.trans_le lower
  have nonzero : root ≠ 0 := by
    intro zero
    exact (lt_irrefl 0 (positive.trans_eq ((congrArg normSq zero).trans Gaussian.Norm.Basic.normSq_zero))).elim
  have rootInverseBound : normSq (root⁻¹) ≤ bounds.2.1.val := by
    have inverseNorm : normSq (root⁻¹) = 1 / normSq root := by
      have original := Gaussian.Basic.Canonical.normSq_inv root nonzero
      have scalar : normSq (root⁻¹) = (normSq root)⁻¹ := by
        simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using original
      exact scalar.trans (by rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul])
    have divided := Field.div_le_div_of_nonneg_left_direct (by decide : (0 : Fraction.Rational) ≤ 1)
      bounds.1.property.2 lower
    exact inverseNorm.trans_le (divided.trans ((Basic.le_max_right _ _).trans_eq bounds.2.1.property.1.symm))
  have modelBound : normSq (mixed.model.value.eval point) ≤ bounds.2.1.val := by
    have original := InverseModelDerivativeBounds.Model.power_value_le retained.domainClearance mixed.model inside
    have originalScalar : normSq (mixed.model.value.eval point) ≤ 1 + 4 / clearance.bound := by
      have sameBound : retained.domainClearance.bound = clearance.bound := rfl
      exact (show normSq (mixed.model.value.eval point) ≤ 1 + 4 / retained.domainClearance.bound by
        simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using original).trans_eq
          (congrArg (fun bound : Fraction.Rational => 1 + 4 / bound) sameBound)
    exact originalScalar.trans ((Basic.le_max_left _ _).trans_eq bounds.2.1.property.1.symm)
  have inverseError := retained.refine_reading_error payment query inside stage later index
  have actualModel := congrArg (fun model : InverseRootPolynomial.Model curve.polynomial retained.domain.2.val degree =>
    normSq (model.value.eval point - root⁻¹)) mixed.1.property
  have actualError := actualModel.trans_le inverseError
  have combined := rows.reciprocalPolynomial_error mixed.model.value retained.domain.2.val bounds.2.1.val
    bounds.2.1.property.2 bounds.2.2.val bounds.2.2.property.1 point root⁻¹ inside modelBound rootInverseBound
  exact (congrArg (fun polynomial : CoefficientPolynomial => normSq (polynomial.eval point -
    sumFin (fun row => (rows.val row).eval point * (root⁻¹) ^ (row.val + 1)))) mixed.polynomial_eq).trans_le
      (combined.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct actualError bounds.2.2.property.2))

/-- The same original dense primitive has an automatic increment bound at the actual nearby mixed reading.

The start point is the retained query's original rational input. Both
endpoints stay in the saved aligned square. The complete original mixed
coefficient sum and its separate reciprocal powers remain the supplied
first-order coefficient; no termwise norm replaces that coefficient.
-/
theorem primitive_increment_error (retained : AlignedInversePreparation neighborhood start)
    (payment : RefinementPayment retained) (bounds : PrimitivePayment retained)
    (index : Nat) (mixed : MixedPrimitive retained index)
    (query : Coordinates.QueryAt budget mesh coordinates
      ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩ outer inner outerUnit innerUnit)
    (inside : retained.domain.2.val.Contains (query.input.sample 0)) (stage : Nat) (later : payment.2.stage ≤ stage)
    (finish : Canonical) (finishInside : retained.domain.2.val.Contains finish) :
    normSq (mixed.primitive.value.eval finish - mixed.primitive.value.eval (query.input.sample 0) -
      (sumFin (fun row => (rows.val row).eval (query.input.sample 0) *
        ((query.geometric.sample stage)⁻¹) ^ (row.val + 1))) * (finish - query.input.sample 0)) ≤
      2 * (mixed.primitive.remainderBound * normSq (finish - query.input.sample 0) ^ 2 +
        (bounds.2.2.val * ((quarterRadius (retained.scalars.allowance / 4) index +
          64 * normSq retained.scalars.inverse * (quarterRadius 1 stage / clearance.bound)) /
            normSq (query.geometric.sample stage))) * normSq (finish - query.input.sample 0)) :=
  mixed.primitive.increment_bound_of_coefficient_error inside finishInside
    (retained.mixed_reading_error payment bounds index mixed query inside stage later)

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation
