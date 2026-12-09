module

import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Canonical.Error
public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives
public import Purelib.Curves.Superelliptic.Differentials.Polynomial.Face.NeighborhoodMixed.Reciprocal
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Finite model and root payments for canonical comparison

Two original quarter searches pay the mixed model and reciprocal root
errors. The selected indices control the error at the canonical
comparison’s independently returned right index.
-/

public section

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation

open Purelib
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
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Purelib.Riemann.Normalization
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

open Purelib.Approximation.Gaussian.Equivalence

variable {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1}
  {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
  {spatialStart : Nat} {spatialCap : Fraction.Rational}
  {spatial : SpatialNeighborhood prepared sourcePolynomial sampled value spatialStart spatialCap}
  {query : Coordinates.QueryAt budget mesh coordinates
    ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩ outer inner outerUnit innerUnit}
  {mixedPayment : SpatialNeighborhood.MixedPayment spatial}
  {coefficient : SpatialNeighborhood.MixedAt (rows := rows) query mixedPayment}

/-- Two original finite searches pay the retained mixed-model error before later canonical comparisons. -/
@[expose] def CanonicalPayment (retained : AlignedInversePreparation neighborhood start)
    (payment : RefinementPayment retained) (bounds : PrimitivePayment retained)
    (tolerance : Fraction.Rational) : Type :=
  (scale : {s : Fraction.Rational // s = bounds.2.2.val / bounds.1.val ∧ 0 ≤ s}) ×
  (_model : Search.Selection (scale.val * (retained.scalars.allowance / 4)) 0 (tolerance / 8)) ×
    Search.Selection (scale.val * (64 * normSq retained.scalars.inverse / clearance.bound))
      payment.2.stage (tolerance / 8)

/-- Cache both original quarter searches once without observing another Y or canonical reading. -/
def prepareCanonicalPayment (retained : AlignedInversePreparation neighborhood start)
    (payment : RefinementPayment retained) (bounds : PrimitivePayment retained)
    (tolerance : Fraction.Rational) (positive : 0 < tolerance) :
    CanonicalPayment retained payment bounds tolerance := by
  let scale := bounds.2.2.val / bounds.1.val
  have scaleNonnegative : 0 ≤ scale := Field.div_nonneg_direct bounds.2.2.property.2 bounds.1.property.2.le
  let modelScale := scale * (retained.scalars.allowance / 4)
  let rootScale := scale * (64 * normSq retained.scalars.inverse / clearance.bound)
  have modelNonnegative : 0 ≤ modelScale := Arithmetic.mul_nonneg_direct scaleNonnegative
    (Field.div_nonneg_direct retained.scalars.allowance_positive.le (by decide))
  have rootNonnegative : 0 ≤ rootScale := Arithmetic.mul_nonneg_direct scaleNonnegative
    (Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct
      (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)).le
      (Gaussian.Norm.Basic.normSq_nonneg _)) clearance.positive.le)
  have targetPositive : 0 < tolerance / 8 := Field.div_pos_direct positive (by decide)
  let model := Search.Selection.build modelScale modelNonnegative 0 (tolerance / 8) targetPositive
  let root := Search.Selection.build rootScale rootNonnegative payment.2.stage (tolerance / 8) targetPositive
  exact ⟨⟨scale, rfl, scaleNonnegative⟩, model, root⟩

/-- Pay the original finite model index and construct its SAME mixed polynomial and dense primitive once. -/
def prepareCanonicalMixedPrimitive (retained : AlignedInversePreparation neighborhood start)
    (payment : RefinementPayment retained) (bounds : PrimitivePayment retained)
    (tolerance : Fraction.Rational) (positive : 0 < tolerance) :
    (paid : CanonicalPayment retained payment bounds tolerance) × MixedPrimitive retained paid.2.1.stage :=
  let paid := retained.prepareCanonicalPayment payment bounds tolerance positive
  let mixed := retained.prepareMixedPrimitive paid.2.1.stage
  ⟨paid, mixed⟩

/-- The automatic searches pay the actual canonical coefficient error at its independently selected original index. -/
theorem canonical_paid_error
    {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
    {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
    {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
    {budget : Region.Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
    {rows : curve.RowPolynomials coefficients} {nonzero : NonzeroGaussianVector coefficients}
    {prepared : FaceEvaluation rows nonzero budget mesh coordinates} {sourcePolynomial : CoefficientPolynomial}
    {current : Nat} {sampled : Sampling prepared sourcePolynomial current}
    {value : Value prepared sourcePolynomial sampled} {cap : Fraction.Rational}
    {neighborhood : Neighborhood prepared sourcePolynomial sampled value cap} {start : Nat}
    {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1}
    {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    {spatialStart : Nat} {spatialCap : Fraction.Rational}
    {spatial : SpatialNeighborhood prepared sourcePolynomial sampled value spatialStart spatialCap}
    {query : Coordinates.QueryAt budget mesh coordinates
      ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩ outer inner outerUnit innerUnit}
    {mixedPayment : SpatialNeighborhood.MixedPayment spatial}
    {coefficient : SpatialNeighborhood.MixedAt (rows := rows) query mixedPayment}
    (retained : AlignedInversePreparation neighborhood start)
    (payment : RefinementPayment retained) (bounds : PrimitivePayment retained)
    (tolerance : Fraction.Rational) (positive : 0 < tolerance)
    (paid : CanonicalPayment retained payment bounds tolerance) (mixed : MixedPrimitive retained paid.2.1.stage)
    (program : SpatialNeighborhood.MixedAt.ReciprocalProgram coefficient)
    (inside : retained.domain.2.val.Contains (query.input.sample 0)) (canonicalStart : Nat) :
    let comparison := program.compare paid.2.2.stage canonicalStart (tolerance / 4)
      (Field.div_pos_direct positive (by decide))
    normSq (mixed.polynomial.eval (query.input.sample 0) -
      coefficient.preparation.streams.first.val.sample comparison.rightIndex) < tolerance := by
  dsimp only
  let comparison := program.compare paid.2.2.stage canonicalStart (tolerance / 4)
    (Field.div_pos_direct positive (by decide))
  have modelPaid := paid.2.1.later_accurate (Nat.le_refl paid.2.1.stage)
  have rootPaid := paid.2.2.later_accurate comparison.left_ge
  have uniform := retained.canonical_uniform_error payment bounds paid.2.1.stage mixed program inside
    paid.2.2.stage paid.2.2.lower canonicalStart (tolerance / 4)
    (Field.div_pos_direct positive (by decide))
  have modelSame := congrArg (fun scale : Fraction.Rational =>
    quarterRadius (scale * (retained.scalars.allowance / 4)) paid.2.1.stage) paid.1.property.1.symm
  have rootSame := congrArg (fun scale : Fraction.Rational => quarterRadius
    (scale * (64 * normSq retained.scalars.inverse / clearance.bound)) comparison.leftIndex)
    paid.1.property.1.symm
  have twoPaid := Arithmetic.add_lt_add_direct (modelSame.trans_lt modelPaid) (rootSame.trans_lt rootPaid)
  have sumPaid := Arithmetic.add_lt_add_right_direct twoPaid (tolerance / 4)
  have final := Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Fraction.Rational) < 2) sumPaid
  have scalar : 2 * (tolerance / 8 + tolerance / 8 + tolerance / 4) = tolerance := by
    apply Fraction.Field.mul_right_cancel_of_ne (c := (8 : Fraction.Rational)) (by decide)
    calc
      _ = ((tolerance / 8) * 8) * 4 + ((tolerance / 4) * 4) * 4 := by ring1
      _ = _ := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ (by decide),
        Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)]; ring1
  exact uniform.trans_lt (final.trans_eq scalar)

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation
