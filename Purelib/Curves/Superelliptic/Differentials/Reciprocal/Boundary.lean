module

public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Primitive
public import Purelib.Roots.Power.MeshCoords.InverseModel.Payment
import Purelib.Roots.Power.MeshCoords.InverseModel.Boundary
import Purelib.Integration.InverseModel.InverseModelDerivativeBounds
import Purelib.Data.Gaussian.Power.Residual.Bounds
import Purelib.Data.Gaussian.Field

open Purelib.Integration.InverseModel

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Complete saved-row primitive readings at actual ordinary boundary queries

The same retained boundary Model supplies one finite refinement and the
original complete reciprocal polynomial and DensePrimitive. The actual
saved query output is its Y reference even when H vanishes. Original
power-residual, open-domain clearance and branch payments control its
full mixed reading, retaining every saved row and power occurrence.
-/

public section

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Roots.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Purelib.Approximation.Rational.Geometric
open Purelib.Algebra.FiniteSum.Fin

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {position : Coordinates.FaceIndex coordinates} {outer inner : Fraction.Rational}
  {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
  {query : Coordinates.QueryAt budget mesh coordinates position outer inner outerUnit innerUnit}
  {current start : Nat}

/-- The same original mixed primitive specialized at an actual retained boundary preparation. -/
@[expose] def BoundaryPrimitive (rows : curve.RowPolynomials coefficients)
    (retained : Coordinates.QueryAt.BoundaryPreparation query current start) (index : Nat) : Type :=
  rows.MixedPrimitive retained.aligned.model retained.aligned.scalars.inverse
    retained.aligned.scalars.inverseData.property index

/-- Refine the actual boundary Model once and retain its original full-row polynomial and DensePrimitive. -/
@[expose] def prepareBoundaryPrimitive (rows : curve.RowPolynomials coefficients)
    (retained : Coordinates.QueryAt.BoundaryPreparation query current start) (index : Nat) :
    rows.BoundaryPrimitive retained index :=
  rows.prepareMixedPrimitive retained.aligned.model retained.aligned.scalars.inverse
    retained.aligned.scalars.inverseData.property index

/-- Cache the original full-row reciprocal error budget using the actual saved open-domain floor. -/
def prepareBoundaryPayment (rows : curve.RowPolynomials coefficients)
    (retained : Coordinates.QueryAt.BoundaryPreparation query current start) :
    rows.PrimitivePayment retained.aligned.domain.2.val retained.region.bound :=
  rows.preparePrimitivePayment retained.aligned.domain.2.val retained.region.bound retained.region.positive

namespace BoundaryPrimitive

variable {rows : curve.RowPolynomials coefficients}
  {retained : Coordinates.QueryAt.BoundaryPreparation query current start} {index : Nat}

/-- Read the actual saved original Model refinement. -/
@[expose] def model (mixed : rows.BoundaryPrimitive retained index) :
    InverseRootPolynomial.Model curve.polynomial retained.aligned.domain.2.val degree := mixed.1.val

/-- Read the actual retained full mixed polynomial. -/
@[expose] def polynomial (mixed : rows.BoundaryPrimitive retained index) : CoefficientPolynomial := mixed.2.1.val

/-- Read the same original DensePrimitive of that complete mixed polynomial. -/
@[expose] def primitive (mixed : rows.BoundaryPrimitive retained index) :
    Primitive.Certificate.DensePrimitive mixed.polynomial retained.aligned.domain.2.val := mixed.2.2

/-- Every original row remains in the actual polynomial at its same finite Model value. -/
theorem polynomial_eq (mixed : rows.BoundaryPrimitive retained index) :
    mixed.polynomial = rows.reciprocalPolynomial mixed.model.value := mixed.2.1.property

/-- The actual query in either half of the saved leaf has the same retained Y quadrance floor. -/
theorem reading_lower_at (retained : Coordinates.QueryAt.BoundaryPreparation query current start)
    (payment : Coordinates.QueryAt.AlignedInversePreparation.RefinementPayment retained.region.bound retained.aligned)
    (bounds : rows.PrimitivePayment retained.aligned.domain.2.val retained.region.bound)
    {lastHalf : Fin 2} {nearOuter nearInner : Fraction.Rational}
    {nearOuterUnit : 0 ≤ nearOuter ∧ nearOuter ≤ 1} {nearInnerUnit : 0 ≤ nearInner ∧ nearInner ≤ 1}
    (nearby : Coordinates.QueryAt budget mesh coordinates (position.1, position.2.1, lastHalf)
      nearOuter nearInner nearOuterUnit nearInnerUnit)
    (inside : retained.aligned.domain.2.val.Contains (nearby.input.sample 0))
    (stage : Nat) (later : payment.2.stage ≤ stage) :
    bounds.1.val ≤ normSq (nearby.geometric.sample stage) := by
  let point := nearby.input.sample stage
  have inputSame : point = nearby.input.sample 0 := (nearby.input_sample stage).trans (nearby.input_sample 0).symm
  have modelInside := (congrArg retained.aligned.domain.2.val.Contains inputSame).mpr inside
  have sourceInside := retained.aligned.seed.domain.2.property.2.2.1.contains
    (retained.aligned.domain.2.property.2.2.1.contains modelInside)
  have radicandLower := retained.region.lower point sourceInside
  have stagePaid : quarterRadius 1 stage ≤ retained.region.bound / 4 :=
    (payment.2.later_accurate later).le.trans (payment.1.property.1.trans_le (Basic.min_le_left _ _))
  have residual := (nearby.power_residual stage).trans
    (stagePaid.trans (Field.divide_mono radicandLower (by decide)))
  have rootLower := Gaussian.Power.Residual.Bounds.normSq_lower_of_power_residual degree.positive residual
  have minimum : min 1 (retained.region.bound / 4) ≤
      min 1 (normSq (curve.polynomial.eval point) / 4) :=
    Basic.le_min (Basic.min_le_left _ _)
      ((Basic.min_le_right _ _).trans (Field.divide_mono radicandLower (by decide)))
  exact bounds.1.property.1.trans_le (minimum.trans rootLower)

/-- The actual original boundary Y reading pays the saved open-domain quadrance floor at every later paid stage. -/
theorem reading_lower (retained : Coordinates.QueryAt.BoundaryPreparation query current start)
    (payment : Coordinates.QueryAt.AlignedInversePreparation.RefinementPayment retained.region.bound retained.aligned)
    (bounds : rows.PrimitivePayment retained.aligned.domain.2.val retained.region.bound)
    (stage : Nat) (later : payment.2.stage ≤ stage) :
    bounds.1.val ≤ normSq (query.geometric.sample stage) := by
  let point := query.input.sample stage
  have inputSame : point = query.input.sample 0 := (query.input_sample stage).trans (query.input_sample 0).symm
  have modelInside := (congrArg retained.aligned.domain.2.val.Contains inputSame).mpr retained.center_inside
  have sourceInside := retained.aligned.seed.domain.2.property.2.2.1.contains
    (retained.aligned.domain.2.property.2.2.1.contains modelInside)
  have radicandLower := retained.region.lower point sourceInside
  have stagePaid : quarterRadius 1 stage ≤ retained.region.bound / 4 :=
    (payment.2.later_accurate later).le.trans (payment.1.property.1.trans_le (Basic.min_le_left _ _))
  have residual := (query.power_residual stage).trans
    (stagePaid.trans (Field.divide_mono radicandLower (by decide)))
  have rootLower := Gaussian.Power.Residual.Bounds.normSq_lower_of_power_residual degree.positive residual
  have minimum : min 1 (retained.region.bound / 4) ≤
      min 1 (normSq (curve.polynomial.eval point) / 4) :=
    Basic.le_min (Basic.min_le_left _ _)
      ((Basic.min_le_right _ _).trans (Field.divide_mono radicandLower (by decide)))
  exact bounds.1.property.1.trans_le (minimum.trans rootLower)

/-- The complete saved-row polynomial has the original reciprocal error at an actual contained query in either half.

The supplied query and finite primitive are actual values. Every original
row and reciprocal power remains in the target; only the scalar point and
its own saved Y output change. The original Model and branch floor are
retained, and the same-row/sheet ownership supplies the comparison.
-/
theorem mixed_reading_error_at (retained : Coordinates.QueryAt.BoundaryPreparation query current start)
    (payment : Coordinates.QueryAt.AlignedInversePreparation.RefinementPayment retained.region.bound retained.aligned)
    (bounds : rows.PrimitivePayment retained.aligned.domain.2.val retained.region.bound)
    {lastHalf : Fin 2} {nearOuter nearInner : Fraction.Rational}
    {nearOuterUnit : 0 ≤ nearOuter ∧ nearOuter ≤ 1} {nearInnerUnit : 0 ≤ nearInner ∧ nearInner ≤ 1}
    (nearby : Coordinates.QueryAt budget mesh coordinates (position.1, position.2.1, lastHalf)
      nearOuter nearInner nearOuterUnit nearInnerUnit)
    (inside : retained.aligned.domain.2.val.Contains (nearby.input.sample 0))
    (index : Nat) (mixed : rows.BoundaryPrimitive retained index) (stage : Nat) (later : payment.2.stage ≤ stage) :
    normSq (mixed.polynomial.eval (nearby.input.sample 0) -
      sumFin (fun row => (rows.val row).eval (nearby.input.sample 0) *
        ((nearby.geometric.sample stage)⁻¹) ^ (row.val + 1))) ≤
      bounds.2.2.val * ((quarterRadius (retained.aligned.scalars.allowance / 4) index +
        64 * normSq retained.aligned.scalars.inverse * (quarterRadius 1 stage / retained.region.bound)) /
          normSq (nearby.geometric.sample stage)) := by
  let point := nearby.input.sample 0
  let root := nearby.geometric.sample stage
  have lower := reading_lower_at retained payment bounds nearby inside stage later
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
  let region : Clearance.Box.Region.RegionClearance curve.polynomial retained.aligned.domain.2.val :=
    ⟨retained.region.bound, retained.region.positive, fun point inside => retained.region.lower point
      ((retained.aligned.domain.2.property.2.2.1.trans
        retained.aligned.seed.domain.2.property.2.2.1).contains inside)⟩
  have modelBound : normSq (mixed.model.value.eval point) ≤ bounds.2.1.val := by
    have original := InverseModelDerivativeBounds.Model.power_value_le region mixed.model inside
    have originalScalar : normSq (mixed.model.value.eval point) ≤ 1 + 4 / retained.region.bound := by
      simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using original
    exact originalScalar.trans ((Basic.le_max_left _ _).trans_eq bounds.2.1.property.1.symm)
  have inverseError := retained.refine_reading_error_at payment nearby inside stage later index
  have actualModel := congrArg
    (fun model : InverseRootPolynomial.Model curve.polynomial retained.aligned.domain.2.val degree =>
      normSq (model.value.eval point - root⁻¹)) mixed.1.property
  have actualError := actualModel.trans_le inverseError
  have combined := rows.reciprocalPolynomial_error mixed.model.value retained.aligned.domain.2.val bounds.2.1.val
    bounds.2.1.property.2 bounds.2.2.val bounds.2.2.property.1 point root⁻¹ inside
    modelBound rootInverseBound
  exact (congrArg (fun polynomial : CoefficientPolynomial => normSq (polynomial.eval point -
    sumFin (fun row => (rows.val row).eval point * (root⁻¹) ^ (row.val + 1)))) mixed.polynomial_eq).trans_le
      (combined.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct actualError bounds.2.2.property.2))

/-- Every later fixed Model refinement pays the complete actual saved-row reciprocal reading uniformly.

Both searches and the finite mixed primitive are supplied retained values.
The original later-accurate quarter law pays any index beyond the saved
Model selection. No monotonicity of model values or common observation
stage is assumed; all original row/power occurrences remain in the sum.
-/
theorem mixed_reading_error_le (retained : Coordinates.QueryAt.BoundaryPreparation query current start)
    {tolerance : Fraction.Rational}
    (paid : Coordinates.QueryAt.BoundaryPreparation.RefinementBudget retained tolerance)
    (bounds : rows.PrimitivePayment retained.aligned.domain.2.val retained.region.bound)
    {lastHalf : Fin 2} {nearOuter nearInner : Fraction.Rational}
    {nearOuterUnit : 0 ≤ nearOuter ∧ nearOuter ≤ 1} {nearInnerUnit : 0 ≤ nearInner ∧ nearInner ≤ 1}
    (nearby : Coordinates.QueryAt budget mesh coordinates (position.1, position.2.1, lastHalf)
      nearOuter nearInner nearOuterUnit nearInnerUnit)
    (inside : retained.aligned.domain.2.val.Contains (nearby.input.sample 0))
    (index : Nat) (mixed : rows.BoundaryPrimitive retained index) (indexLater : paid.refinement.stage ≤ index)
    (stage : Nat) (later : paid.clock.stage ≤ stage) :
    normSq (mixed.polynomial.eval (nearby.input.sample 0) -
      sumFin (fun row => (rows.val row).eval (nearby.input.sample 0) *
        ((nearby.geometric.sample stage)⁻¹) ^ (row.val + 1))) ≤
      bounds.2.2.val * tolerance := by
  let point := nearby.input.sample 0
  let root := nearby.geometric.sample stage
  have lower := reading_lower_at retained paid.floor bounds nearby inside stage (paid.clock.lower.trans later)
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
  let region : Clearance.Box.Region.RegionClearance curve.polynomial retained.aligned.domain.2.val :=
    ⟨retained.region.bound, retained.region.positive, fun point inside => retained.region.lower point
      ((retained.aligned.domain.2.property.2.2.1.trans
        retained.aligned.seed.domain.2.property.2.2.1).contains inside)⟩
  have modelBound : normSq (mixed.model.value.eval point) ≤ bounds.2.1.val := by
    have original := InverseModelDerivativeBounds.Model.power_value_le region mixed.model inside
    have originalScalar : normSq (mixed.model.value.eval point) ≤ 1 + 4 / retained.region.bound := by
      simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using original
    exact originalScalar.trans ((Basic.le_max_left _ _).trans_eq bounds.2.1.property.1.symm)
  have inverseError := paid.inverse_error_le_of_ge nearby inside stage later index indexLater
  have actualModel := congrArg
    (fun model : InverseRootPolynomial.Model curve.polynomial retained.aligned.domain.2.val degree =>
      normSq (model.value.eval point - root⁻¹)) mixed.1.property
  have actualError := actualModel.trans_le inverseError
  have combined := rows.reciprocalPolynomial_error mixed.model.value retained.aligned.domain.2.val bounds.2.1.val
    bounds.2.1.property.2 bounds.2.2.val bounds.2.2.property.1 point root⁻¹ inside
    modelBound rootInverseBound
  exact (congrArg (fun polynomial : CoefficientPolynomial => normSq (polynomial.eval point -
    sumFin (fun row => (rows.val row).eval point * (root⁻¹) ^ (row.val + 1)))) mixed.polynomial_eq).trans_le
      (combined.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct actualError bounds.2.2.property.2))

/-- The actual retained full-row polynomial approaches the same saved boundary Y reciprocal reading.

The query, open-domain lower bound, finite Model and actual mixed primitive
are values. Both reciprocal bounds and original Model error are derived
from those retained owners. No H nonvanishing or caller analytic matching
witness is needed; the complete ordered saved-row sum is the actual target.
-/
theorem mixed_reading_error (retained : Coordinates.QueryAt.BoundaryPreparation query current start)
    (payment : Coordinates.QueryAt.AlignedInversePreparation.RefinementPayment retained.region.bound retained.aligned)
    (bounds : rows.PrimitivePayment retained.aligned.domain.2.val retained.region.bound)
    (index : Nat) (mixed : rows.BoundaryPrimitive retained index) (stage : Nat) (later : payment.2.stage ≤ stage) :
    normSq (mixed.polynomial.eval (query.input.sample 0) -
      sumFin (fun row => (rows.val row).eval (query.input.sample 0) *
        ((query.geometric.sample stage)⁻¹) ^ (row.val + 1))) ≤
      bounds.2.2.val * ((quarterRadius (retained.aligned.scalars.allowance / 4) index +
        64 * normSq retained.aligned.scalars.inverse * (quarterRadius 1 stage / retained.region.bound)) /
          normSq (query.geometric.sample stage)) :=
  mixed_reading_error_at retained payment bounds query retained.center_inside index mixed stage later

end BoundaryPrimitive

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
