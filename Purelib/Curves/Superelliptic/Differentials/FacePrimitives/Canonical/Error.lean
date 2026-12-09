module

public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives
public import Purelib.Curves.Superelliptic.Differentials.Polynomial.Face.NeighborhoodMixed.Reciprocal
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Retained mixed primitives and original canonical coefficient readings

The original canonical comparison returns independent indices for its
actual saved streams. Its synchronized side reads the same original Y
at the maximum of its retained denominator floor and selected index.
The same finite primitive estimate then controls its actual canonical
reading without equating independent quotient programs.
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

/-- The same retained primitive polynomial approximates the original sampler at its actual paid comparison index.

The two returned indices remain distinct. The reciprocal side is read at
its original maximum denominator clock; that actual stage is later than
the original refinement payment because the same comparison retains its
supplied start bound. No canonical sample identity is assumed.
-/
theorem canonical_reading_error (retained : AlignedInversePreparation neighborhood start)
    (payment : RefinementPayment retained) (bounds : PrimitivePayment retained)
    (index : Nat) (mixed : MixedPrimitive retained index)
    (program : SpatialNeighborhood.MixedAt.ReciprocalProgram coefficient)
    (inside : retained.domain.2.val.Contains (query.input.sample 0))
    (canonicalStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :
    let comparison := program.compare payment.2.stage canonicalStart target positive
    let stage := max coefficient.denominator.1.val.1 comparison.leftIndex
    normSq (mixed.polynomial.eval (query.input.sample 0) -
      coefficient.preparation.streams.first.val.sample comparison.rightIndex) ≤
      2 * (bounds.2.2.val * ((quarterRadius (retained.scalars.allowance / 4) index +
        64 * normSq retained.scalars.inverse * (quarterRadius 1 stage / clearance.bound)) /
          normSq (query.geometric.sample stage)) + target) := by
  dsimp only
  let comparison := program.compare payment.2.stage canonicalStart target positive
  let stage := max coefficient.denominator.1.val.1 comparison.leftIndex
  have later : payment.2.stage ≤ stage := comparison.left_ge.trans
    (Data.Nat.Order.le_max_right _ _)
  have finite := retained.mixed_reading_error payment bounds index mixed query inside stage later
  have synchronized := program.sample comparison.leftIndex
  have same : normSq (mixed.polynomial.eval (query.input.sample 0) -
      program.programs.output.sample comparison.leftIndex) ≤
      bounds.2.2.val * ((quarterRadius (retained.scalars.allowance / 4) index +
        64 * normSq retained.scalars.inverse * (quarterRadius 1 stage / clearance.bound)) /
          normSq (query.geometric.sample stage)) :=
    (congrArg (fun reading : Canonical => normSq
      (mixed.polynomial.eval (query.input.sample 0) - reading)) synchronized).trans_le finite
  have close := comparison.close (Nat.le_refl comparison.leftIndex) (Nat.le_refl comparison.rightIndex)
  exact (Gaussian.Norm.Bounds.normSq_sub_le_via _ _ _).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct same close.le) (by decide))

/-- The original dense primitive uses the actual canonical coefficient selected by the same retained comparison. -/
theorem canonical_increment_error (retained : AlignedInversePreparation neighborhood start)
    (payment : RefinementPayment retained) (bounds : PrimitivePayment retained)
    (index : Nat) (mixed : MixedPrimitive retained index)
    (program : SpatialNeighborhood.MixedAt.ReciprocalProgram coefficient)
    (inside : retained.domain.2.val.Contains (query.input.sample 0))
    (canonicalStart : Nat) (target : Fraction.Rational) (positive : 0 < target)
    (finish : Canonical) (finishInside : retained.domain.2.val.Contains finish) :
    let comparison := program.compare payment.2.stage canonicalStart target positive
    let stage := max coefficient.denominator.1.val.1 comparison.leftIndex
    normSq (mixed.primitive.value.eval finish - mixed.primitive.value.eval (query.input.sample 0) -
      coefficient.preparation.streams.first.val.sample comparison.rightIndex * (finish - query.input.sample 0)) ≤
      2 * (mixed.primitive.remainderBound * normSq (finish - query.input.sample 0) ^ 2 +
        (2 * (bounds.2.2.val * ((quarterRadius (retained.scalars.allowance / 4) index +
          64 * normSq retained.scalars.inverse * (quarterRadius 1 stage / clearance.bound)) /
            normSq (query.geometric.sample stage)) + target)) * normSq (finish - query.input.sample 0)) :=
  mixed.primitive.increment_bound_of_coefficient_error inside finishInside
    (retained.canonical_reading_error payment bounds index mixed program inside canonicalStart target positive)

/-- The same actual comparison error is bounded by two original quarter-radii and its requested tolerance. -/
theorem canonical_uniform_error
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
    (index : Nat) (mixed : MixedPrimitive retained index)
    (program : SpatialNeighborhood.MixedAt.ReciprocalProgram coefficient)
    (inside : retained.domain.2.val.Contains (query.input.sample 0))
    (programFloor : Nat) (programLater : payment.2.stage ≤ programFloor)
    (canonicalStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :
    let comparison := program.compare programFloor canonicalStart target positive
    normSq (mixed.polynomial.eval (query.input.sample 0) -
      coefficient.preparation.streams.first.val.sample comparison.rightIndex) ≤
      2 * (quarterRadius
          ((bounds.2.2.val / bounds.1.val) * (retained.scalars.allowance / 4)) index +
        quarterRadius ((bounds.2.2.val / bounds.1.val) *
          (64 * normSq retained.scalars.inverse / clearance.bound)) comparison.leftIndex + target) := by
  dsimp only
  let comparison := program.compare programFloor canonicalStart target positive
  let stage := max coefficient.denominator.1.val.1 comparison.leftIndex
  have indexLater : comparison.leftIndex ≤ stage := Data.Nat.Order.le_max_right _ _
  have later : payment.2.stage ≤ stage := programLater.trans (comparison.left_ge.trans indexLater)
  have finite := retained.mixed_reading_error payment bounds index mixed query inside stage later
  have numeratorNonnegative : 0 ≤ quarterRadius (retained.scalars.allowance / 4) index +
      64 * normSq retained.scalars.inverse * (quarterRadius 1 stage / clearance.bound) :=
    (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct
      (quarterRadius_nonneg (Field.div_nonneg_direct retained.scalars.allowance_positive.le (by decide)) _)
      (Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct
          (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)).le
          (Gaussian.Norm.Basic.normSq_nonneg _))
        (Field.div_nonneg_direct (quarterRadius_nonneg (by decide) _) clearance.positive.le)))
  have divided := Field.div_le_div_of_nonneg_left_direct numeratorNonnegative bounds.1.property.2
    (retained.reading_lower payment bounds query stage later)
  have firstBound := Arithmetic.mul_le_mul_of_nonneg_left_direct divided bounds.2.2.property.2
  have scaleNonnegative : 0 ≤ (bounds.2.2.val / bounds.1.val) *
      (64 * normSq retained.scalars.inverse / clearance.bound) :=
    Arithmetic.mul_nonneg_direct
      (Field.div_nonneg_direct bounds.2.2.property.2 bounds.1.property.2.le)
      (Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct
        (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)).le
        (Gaussian.Norm.Basic.normSq_nonneg _)) clearance.positive.le)
  have quarterIdentity : bounds.2.2.val *
      ((quarterRadius (retained.scalars.allowance / 4) index +
        64 * normSq retained.scalars.inverse * (quarterRadius 1 stage / clearance.bound)) /
          bounds.1.val) =
      quarterRadius ((bounds.2.2.val / bounds.1.val) * (retained.scalars.allowance / 4)) index +
        quarterRadius ((bounds.2.2.val / bounds.1.val) *
          (64 * normSq retained.scalars.inverse / clearance.bound)) stage := by
    simp only [quarterRadius_eq_mul_pow, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have tailBound := Arithmetic.add_le_add_direct
    (Basic.le_refl (quarterRadius
      ((bounds.2.2.val / bounds.1.val) * (retained.scalars.allowance / 4)) index))
    (quarterRadius_antitone scaleNonnegative indexLater)
  have actual := (congrArg (fun reading : Canonical => normSq
    (mixed.polynomial.eval (query.input.sample 0) - reading))
      (program.sample comparison.leftIndex)).trans_le (finite.trans
        ((firstBound.trans_eq quarterIdentity).trans tailBound))
  have close := comparison.close (Nat.le_refl comparison.leftIndex) (Nat.le_refl comparison.rightIndex)
  exact (Gaussian.Norm.Bounds.normSq_sub_le_via _ _ _).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct actual close.le) (by decide))

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation
