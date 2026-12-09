module

public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Canonical
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
import Purelib.Data.Nat.Order

/-!
# Compare the paid canonical scalar with a retained primitive on its original leaf

The canonical right index and complete coefficient row stay fixed. Its
synchronized original sheet pays a common later left clock, and the
whole-leaf model pays the same actual sheet observation independently.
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

namespace CanonicalPrimitive

variable {retained : AlignedInversePreparation neighborhood start} {payment : RefinementPayment retained}
  {bounds : PrimitivePayment retained} {program : SpatialNeighborhood.MixedAt.ReciprocalProgram coefficient}
  {canonicalStart : Nat} {tolerance : Fraction.Rational} {positive : 0 < tolerance}

/-- Every later sample of the actual mixed reciprocal program pays the already stored canonical scalar.

The physical sheet clock is the original denominator maximum and the
canonical scalar stays at the comparison's unchanged right index.
-/
theorem same_sheet_error
    (saved : CanonicalPrimitive retained payment bounds coefficient program canonicalStart tolerance positive)
    (index : Nat) (later : saved.comparison.leftIndex ≤ index) :
    normSq ((sumFin (fun denominator : Fin (degree.value - 1) =>
      (rows.val denominator).eval (query.input.sample 0) *
        ((query.geometric.sample (max coefficient.denominator.1.val.1 index))⁻¹) ^ (denominator.val + 1))) -
      saved.reading) < tolerance / 4 := by
  let comparison := saved.comparison
  have close := comparison.close later (Nat.le_refl comparison.rightIndex)
  have synchronized := program.sample index
  have reading := saved.reading_eq
  exact (congrArg₂ (fun left right => normSq (left - right)) synchronized.symm reading).trans_lt close

open Coordinates.QueryAt (BoundaryPreparation)

variable {leafOuter leafInner : Fraction.Rational}
  {leafOuterUnit : 0 ≤ leafOuter ∧ leafOuter ≤ 1} {leafInnerUnit : 0 ≤ leafInner ∧ leafInner ≤ 1}
  {anchor : Coordinates.QueryAt budget mesh coordinates
    ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩
    leafOuter leafInner leafOuterUnit leafInnerUnit}
  {leafCurrent leafStart : Nat}

/-- A later paid whole-leaf primitive reads the same original canonical coefficient at the actual common query.

The comparison raises only the synchronized left index. Its stored
canonical right index and the two actual inverse models remain the
original ones. Both models compare the complete row sum, with no
termwise estimate or changed physical sheet.
-/
theorem leaf_coefficient_error
    (saved : CanonicalPrimitive retained payment bounds coefficient program canonicalStart tolerance positive)
    (leaf : BoundaryPreparation anchor leafCurrent leafStart)
    (leafBounds : rows.PrimitivePayment leaf.aligned.domain.2.val leaf.region.bound)
    {leafTolerance : Fraction.Rational} (leafPayment : leaf.RefinementBudget leafTolerance)
    (index : Nat) (mixed : rows.BoundaryPrimitive leaf index)
    (refined : leafPayment.refinement.stage ≤ index)
    (inside : leaf.aligned.domain.2.val.Contains (query.input.sample 0)) :
    normSq (mixed.polynomial.eval (query.input.sample 0) - saved.reading) ≤
      2 * (leafBounds.2.2.val * leafTolerance + tolerance / 4) := by
  let later := max leafPayment.clock.stage saved.comparison.leftIndex
  let stage := max coefficient.denominator.1.val.1 later
  have leafLater := (Data.Nat.Order.le_max_left leafPayment.clock.stage saved.comparison.leftIndex).trans
    (Data.Nat.Order.le_max_right coefficient.denominator.1.val.1 later)
  have referenceLater := Data.Nat.Order.le_max_right leafPayment.clock.stage saved.comparison.leftIndex
  have ordinary := @RowPolynomials.BoundaryPrimitive.mixed_reading_error_le degree DegreeShape curve coefficients
    baseAmbient cell clearance budget mesh coordinates
    ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩
    leafOuter leafInner leafOuterUnit leafInnerUnit anchor leafCurrent leafStart rows leaf leafTolerance leafPayment
    leafBounds 0 outer inner outerUnit innerUnit query inside index mixed refined stage leafLater
  have canonical := saved.same_sheet_error later referenceLater
  exact (Gaussian.Norm.Bounds.normSq_sub_le_via _ _ _).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct ordinary canonical.le) (by decide))

/-- Preserve one quarter of the retained canonical tolerance for the whole-leaf contribution. -/
@[expose] def leafTolerance (target slope : Fraction.Rational) : Fraction.Rational :=
  (target / 4) / (1 + slope)

/-- A positive original tolerance and nonnegative row bound pay the saved leaf searches. -/
theorem leafTolerance_positive {target slope : Fraction.Rational}
    (positive : 0 < target) (slopeNonnegative : 0 ≤ slope) :
    0 < leafTolerance target slope :=
  Field.div_pos_direct (Field.div_pos_direct positive (by decide))
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) slopeNonnegative)

/-- The weighted leaf tolerance and the original comparison share one coefficient budget. -/
private theorem leafTolerance_budget (target slope : Fraction.Rational) (positive : 0 < target)
    (slopeNonnegative : 0 ≤ slope) :
    2 * (slope * leafTolerance target slope + target / 4) ≤ target := by
  let budget := leafTolerance target slope
  have denominator : 0 < 1 + slope :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) slopeNonnegative
  have slope_le : slope ≤ 1 + slope :=
    (show slope = 0 + slope by ring1).trans_le
      (Arithmetic.add_le_add_right_direct (by decide) slope)
  have scalar : budget * (1 + slope) = target / 4 :=
    Fraction.Field.div_mul_cancel_of_ne (target / 4) (1 + slope) denominator.ne'
  have enlarged := Arithmetic.mul_le_mul_of_nonneg_left_direct slope_le
    (leafTolerance_positive positive slopeNonnegative).le
  have weighted : slope * budget ≤ target / 4 :=
    (Fraction.Field.mul_comm slope budget).trans_le (enlarged.trans_eq scalar)
  have recovered : 2 * (target / 4 + target / 4) = target :=
    (show 2 * (target / 4 + target / 4) = (target / 4) * 4 by ring1).trans
      (Fraction.Field.div_mul_cancel_of_ne target 4 (by decide))
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct weighted (Fraction.Order.Basic.le_refl _)) (by decide)).trans_eq recovered

/-- Both actual leaf searches pay the retained canonical coefficient tolerance. -/
def prepareLeafPayment
    (leaf : BoundaryPreparation anchor leafCurrent leafStart)
    (leafBounds : rows.PrimitivePayment leaf.aligned.domain.2.val leaf.region.bound)
    (target : Fraction.Rational) (positive : 0 < target) :
    leaf.RefinementBudget (leafTolerance target leafBounds.2.2.val) :=
  leaf.prepareRefinementBudget (leafTolerance target leafBounds.2.2.val)
    (leafTolerance_positive positive leafBounds.2.2.property.2)

/-- The ordinary whole-leaf polynomial meets the original canonical tolerance at every paid later refinement.

The same saved leaf request may use a tighter common surface budget.
The stored canonical comparison reads its original right index and
keeps the original coefficient, sheet and query.
-/
theorem leaf_coefficient_paid
    (saved : CanonicalPrimitive retained payment bounds coefficient program canonicalStart tolerance positive)
    (leaf : BoundaryPreparation anchor leafCurrent leafStart)
    (leafBounds : rows.PrimitivePayment leaf.aligned.domain.2.val leaf.region.bound)
    {requested : Fraction.Rational} (leafPayment : leaf.RefinementBudget requested)
    (afforded : requested ≤ leafTolerance tolerance leafBounds.2.2.val)
    (index : Nat) (mixed : rows.BoundaryPrimitive leaf index)
    (refined : leafPayment.refinement.stage ≤ index)
    (inside : leaf.aligned.domain.2.val.Contains (query.input.sample 0)) :
    normSq (mixed.polynomial.eval (query.input.sample 0) - saved.reading) ≤ tolerance := by
  have nonnegative := leafBounds.2.2.property.2
  have weighted := Arithmetic.mul_le_mul_of_nonneg_left_direct afforded nonnegative
  have summed := Arithmetic.add_le_add_direct weighted (Fraction.Order.Basic.le_refl (tolerance / 4))
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct summed (by decide : (0 : Fraction.Rational) ≤ 2)
  exact (saved.leaf_coefficient_error leaf leafBounds leafPayment index mixed refined inside).trans
    (scaled.trans (leafTolerance_budget tolerance leafBounds.2.2.val positive nonnegative))

end CanonicalPrimitive

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation
