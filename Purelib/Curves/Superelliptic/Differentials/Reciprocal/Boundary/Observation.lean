module

public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Geometric
import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Seam.Comparison
import Purelib.Data.Gaussian.Norm.Reciprocal
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

/-! # Paid reciprocal comparison of a boundary Model and its same-sheet observation -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.BoundaryPrimitive

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_le_via)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Purelib.Roots.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (Comparison Equivalent)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {baseAmbient : Box}
  {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {position : Coordinates.FaceIndex coordinates} {outer inner : Fraction.Rational}
  {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
  {query : Coordinates.QueryAt budget mesh coordinates position outer inner outerUnit innerUnit}
  {current start index : Nat} {retained : Coordinates.QueryAt.BoundaryPreparation query current start}
  {tolerance : Fraction.Rational}

/-- A quarter of the paid lower bound stays below both sufficiently close readings. -/
private theorem compared_lower {left right : Canonical} {lower : Fraction.Rational} (positive : 0 < lower)
    (rightLower : lower ≤ normSq right) (close : normSq (left - right) ≤ lower / 4) :
    lower / 4 ≤ normSq left ∧
      lower / 4 ≤ normSq right := by
  let quarter := lower / 4
  have joined := normSq_sub_le_via right left 0
  rw [Gaussian.Norm.Bounds.normSq_sub_symm right left, Gaussian.Basic.sub_zero right,
    Gaussian.Basic.sub_zero left] at joined
  have sum : lower ≤ 2 * (normSq left + quarter) :=
    rightLower.trans (joined.trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct close (Basic.le_refl _)) (by decide) |>.trans_eq (by ring1)))
  have quarters : 2 * (quarter + quarter) = lower :=
    (show 2 * (quarter + quarter) = quarter * 4 by ring1).trans
      (Fraction.Field.div_mul_cancel_of_ne lower 4 (by decide))
  have cancel := Arithmetic.le_of_mul_le_mul_right_direct
    (show (quarter + quarter) * 2 ≤ (normSq left + quarter) * 2 from
      (Fraction.Field.mul_comm _ _).trans_le (quarters.trans_le (sum.trans_eq (Fraction.Field.mul_comm _ _))))
    (by decide : (0 : Fraction.Rational) < 2)
  have quarter_le : quarter ≤ lower :=
    (Fraction.Order.Field.div_le_iff_pos (by decide : (0 : Fraction.Rational) < 4)).mpr
      ((show lower = lower * 1 by ring1).trans_le
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide) positive.le))
  exact ⟨Arithmetic.le_of_add_le_add_right_direct cancel, quarter_le.trans rightLower⟩

/-- Pay an inverse gap using the common positive floor of two original root readings. -/
private theorem compared_inverse_le {left right : Canonical} {floor target : Fraction.Rational}
    (positive : 0 < floor) (first : floor ≤ normSq left) (last : floor ≤ normSq right)
    (close : normSq (right - left) ≤ target * floor * floor) : normSq (right⁻¹ - left⁻¹) ≤ target := by
  have reciprocal := Gaussian.Norm.Reciprocal.difference_normSq_le positive last first
  have scalePositive := Fraction.Order.Field.inv_pos_direct positive
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct close
    (Arithmetic.mul_nonneg_direct scalePositive.le scalePositive.le)
  have cancel := Fraction.Field.mul_inv_cancel floor positive.ne'
  have rearrange : (floor⁻¹ * floor⁻¹) * (target * floor * floor) =
      target * (floor * floor⁻¹) * (floor * floor⁻¹) := by ring1
  exact reciprocal.trans (scaled.trans_eq (rearrange.trans (by rw [cancel]; ring1)))

/-- The finite comparison and common reciprocal bounds for the actual paid Model and same-sheet source.

The two original streams determine independent indices. The Model is read
at the stationary ordinary base; the cap reciprocal is read at the
actual retained source at any stage above the selected cap floor.
-/
@[expose] public def ReciprocalObservation (remote ordinary : GeometricApproximation)
    (modeled : Canonical) (ordinaryLower tolerance : Fraction.Rational)
    (remoteStart ordinaryStart : Nat) (target : Fraction.Rational) : Type :=
  let floor := ordinaryLower / 4
  let request := min floor (target * floor * floor)
  (compared : Comparison remote.toApproximation ordinary.toApproximation remoteStart ordinaryStart request) ×
  {sample : Canonical // sample = remote.sample compared.leftIndex} ×
    {radius : Fraction.Rational // 0 ≤ radius ∧ normSq modeled ≤ radius ∧
      ∀ capStage, compared.leftIndex ≤ capStage →
        floor ≤ normSq (remote.sample capStage) ∧ normSq (remote.sample capStage)⁻¹ ≤ radius ∧
        normSq (modeled - (remote.sample capStage)⁻¹) ≤ 2 * (tolerance + target)}

set_option cleanup.letToHave false in
/-- Select the two original observations and bound the remaining reciprocal discrepancy.

The original ordinary payment supplies the lower floor and the error
of its retained polynomial. The same-sheet comparison simultaneously
pays a positive cap denominator and the requested inverse displacement.
-/
public def prepareReciprocalObservation (mixed : rows.BoundaryPrimitive retained index)
    (paid : Coordinates.QueryAt.BoundaryPreparation.RefinementBudget retained tolerance)
    (remote : GeometricApproximation) {lastHalf : Fin 2}
    {nearOuter nearInner : Fraction.Rational} {nearOuterUnit : 0 ≤ nearOuter ∧ nearOuter ≤ 1}
    {nearInnerUnit : 0 ≤ nearInner ∧ nearInner ≤ 1}
    (nearby : Coordinates.QueryAt budget mesh coordinates (position.1, position.2.1, lastHalf)
      nearOuter nearInner nearOuterUnit nearInnerUnit)
    (equivalent : Equivalent remote.toApproximation nearby.geometric.toApproximation)
    (inside : retained.aligned.domain.2.val.Contains (nearby.input.sample 0))
    (indexLater : paid.refinement.stage ≤ index)
    (remoteStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :
    ReciprocalObservation remote nearby.geometric (mixed.model.value.eval (nearby.input.sample 0))
      paid.lower tolerance remoteStart paid.clock.stage target := by
  let floor := paid.lower / 4
  have floorPositive : 0 < floor := Fraction.Order.Field.div_pos_direct paid.lowerData.property.2 (by decide)
  let request := min floor (target * floor * floor)
  have requestPositive : 0 < request := Basic.lt_min floorPositive
    (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct positive floorPositive) floorPositive)
  let compared := equivalent.compare remoteStart paid.clock.stage request requestPositive
  let ordinary := nearby.geometric.sample compared.rightIndex
  let modeled := mixed.model.value.eval (nearby.input.sample 0)
  let radius := max (1 + 4 / retained.region.bound) floor⁻¹
  have ordinaryLower := paid.reading_lower nearby inside compared.rightIndex compared.right_ge
  have old := paid.inverse_error_le_of_ge nearby inside compared.rightIndex compared.right_ge index indexLater
  have modelRead := congrArg
    (fun model : InverseRootPolynomial.Model curve.polynomial retained.aligned.domain.2.val degree =>
      normSq (model.value.eval (nearby.input.sample 0) - ordinary⁻¹)) mixed.1.property
  have modelGap : normSq (modeled - ordinary⁻¹) ≤ tolerance := modelRead.trans_le old
  have modelUpper : normSq modeled ≤ radius := (mixed.model_normSq_le inside).trans (Basic.le_max_left _ _)
  have laterReading (capStage : Nat) (later : compared.leftIndex ≤ capStage) :
      floor ≤ normSq (remote.sample capStage) ∧ normSq (remote.sample capStage)⁻¹ ≤ radius ∧
      normSq (modeled - (remote.sample capStage)⁻¹) ≤ 2 * (tolerance + target) := by
    let reading := remote.sample capStage
    have readingClose : normSq (reading - ordinary) ≤ request :=
      (compared.close later (Nat.le_refl _)).le
    have floors := compared_lower paid.lowerData.property.2 ordinaryLower
      (readingClose.trans (Basic.min_le_left _ _))
    have opposite := (Gaussian.Norm.Bounds.normSq_sub_symm ordinary reading).trans_le readingClose
    have reciprocalGap := compared_inverse_le floorPositive floors.1 floors.2
      (opposite.trans (Basic.min_le_right _ _))
    have gap := (normSq_sub_le_via modeled ordinary⁻¹ reading⁻¹).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct modelGap reciprocalGap) (by decide))
    have readingUpper : normSq reading⁻¹ ≤ radius :=
      (Gaussian.Norm.Reciprocal.normSq_le floorPositive floors.1).trans (Basic.le_max_right _ _)
    exact ⟨floors.1, readingUpper, gap⟩
  exact ⟨compared, ⟨remote.sample compared.leftIndex, rfl⟩,
    ⟨radius, (normSq_nonneg modeled).trans modelUpper, modelUpper, laterReading⟩⟩

/-- The retained reciprocal radius is fixed by the original leaf and its paid denominator floor. -/
public theorem prepareReciprocalObservation_radius
    (mixed : rows.BoundaryPrimitive retained index)
    (paid : Coordinates.QueryAt.BoundaryPreparation.RefinementBudget retained tolerance)
    (remote : GeometricApproximation) {lastHalf : Fin 2}
    {nearOuter nearInner : Fraction.Rational} {nearOuterUnit : 0 ≤ nearOuter ∧ nearOuter ≤ 1}
    {nearInnerUnit : 0 ≤ nearInner ∧ nearInner ≤ 1}
    (nearby : Coordinates.QueryAt budget mesh coordinates (position.1, position.2.1, lastHalf)
      nearOuter nearInner nearOuterUnit nearInnerUnit)
    (equivalent : Equivalent remote.toApproximation nearby.geometric.toApproximation)
    (inside : retained.aligned.domain.2.val.Contains (nearby.input.sample 0))
    (indexLater : paid.refinement.stage ≤ index)
    (remoteStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :
    (mixed.prepareReciprocalObservation paid remote nearby equivalent inside indexLater remoteStart target
      positive).2.2.val = max (1 + 4 / retained.region.bound) (paid.lower / 4)⁻¹ := by
  unfold prepareReciprocalObservation
  rfl

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.BoundaryPrimitive
