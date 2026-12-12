module

public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Seam.Primitives
import Purelib.Polynomial.Dense.Gaussian.Primitive.Segment.Comparison
import Purelib.Integration.InverseModel.InverseModelDerivativeBounds
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Integration.InverseModel

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

/-!
# Comparison of retained full-row primitive increments on a reciprocal seam

Uniform finite requests precede the pointwise comparisons of the two saved
Y streams. The full mixed polynomials and common-segment geometry bound
the original paired primitive increments.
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
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Roots.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Region.Budget.Mesh.Coordinates
open Purelib.Approximation.Gaussian.Equivalence (Comparison)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {baseAmbient otherAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget}
  {otherCell : Geometry.Grid.ClearGrid.Cell curve.polynomial otherAmbient}
  {otherClearance : Clearance.Box.Region.RegionClearance curve.polynomial otherCell.box}
  {otherBudget : Region.Budget otherCell otherClearance degree} {otherMesh : Mesh otherBudget}
  {bank : EdgeBank mesh} {other : EdgeBank otherMesh} {edge : PreparedBoxBoundary.Edge}
  {seam : EdgeBank.Seam bank other edge} {firstCoordinates : Coordinates mesh}
  {lastCoordinates : Coordinates otherMesh}
  {firstLocation : EntryLocation firstCoordinates seam.first.1}
  {lastLocation : EntryLocation lastCoordinates seam.last.1}
  {sheet : Fin degree.value} {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
  {queries : EdgeBank.Seam.QueriesAt budget mesh bank otherBudget otherMesh other edge seam
    firstCoordinates lastCoordinates firstLocation lastLocation sheet time unit}
  {firstCurrent firstStart lastCurrent lastStart : Nat}
  {prepared : EdgeBank.Seam.QueriesAt.BoundaryPreparation queries firstCurrent firstStart lastCurrent lastStart}
  {segment : EdgeBank.Seam.QueriesAt.BoundaryPreparation.CommonSegment prepared}

namespace SeamPrimitives

variable {rows : curve.RowPolynomials coefficients} {tolerance : Fraction.Rational}
  {paid : rows.SeamPayment prepared segment tolerance}

/-- The actual independent seam comparison pays the complete saved-row coefficient gap uniformly on the common segment.

Its two selected stages may differ and depend on the point. Each follows
its saved uniform floor. The retained observations, SAME original full-row
polynomials and both actual Model values supply the bound; no analytic
matching, numeric sheet equality or numerator nonvanishing is assumed.
-/
theorem coefficient_gap_le (retained : rows.SeamPrimitives paid) (positive : 0 < tolerance)
    (parameter : Fraction.Rational) (parameterUnit : 0 ≤ parameter ∧ parameter ≤ 1)
    (actual : EdgeBank.Seam.QueriesAt budget mesh bank otherBudget otherMesh other edge seam
      firstCoordinates lastCoordinates firstLocation lastLocation sheet
      (segment.clock parameter) (segment.clock_inside parameterUnit))
    (observed : paid.Observation parameter parameterUnit actual) :
    normSq (retained.first.polynomial.eval (actual.firstQuery.input.sample 0) -
      retained.last.polynomial.eval (actual.firstQuery.input.sample 0)) ≤
      12 * paid.coefficientBound * tolerance := by
  let point := actual.firstQuery.input.sample 0
  let firstY := observed.2.1.val
  let lastY := observed.2.2.val
  have domains := segment.point_domains parameter parameterUnit actual
  have firstLower : paid.first.lower ≤ normSq firstY :=
    (paid.first.reading_lower actual.firstQuery domains.1 observed.1.leftIndex observed.1.left_ge).trans_eq
      (congrArg normSq observed.2.1.property).symm
  have lastLower : paid.last.lower ≤ normSq lastY :=
    (paid.last.reading_lower actual.lastQuery domains.2 observed.1.rightIndex observed.1.right_ge).trans_eq
      (congrArg normSq observed.2.2.property).symm
  have firstPositive : 0 < normSq firstY := paid.first.lowerData.property.2.trans_le firstLower
  have lastPositive : 0 < normSq lastY := paid.last.lowerData.property.2.trans_le lastLower
  have nonzero_of_positive {value : Canonical} (lower : 0 < normSq value) : value ≠ 0 := by
    intro zero
    exact lower.ne' ((congrArg normSq zero).trans Gaussian.Norm.Basic.normSq_zero)
  have firstNonzero := nonzero_of_positive firstPositive
  have lastNonzero := nonzero_of_positive lastPositive
  have rootGap : normSq (firstY - lastY) ≤ paid.eta :=
    (congrArg₂ (fun first last : Canonical => normSq (first - last))
      observed.2.1.property observed.2.2.property).trans_le
        (observed.1.close (Nat.le_refl _) (Nat.le_refl _)).le
  have inverseNorm (value : Canonical) (nonzero : value ≠ 0) :
      normSq (value⁻¹) = (normSq value)⁻¹ := by
    simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using
      Gaussian.Basic.Canonical.normSq_inv value nonzero
  have firstInvBound : normSq (firstY⁻¹) ≤ (paid.first.lower)⁻¹ :=
    (inverseNorm firstY firstNonzero).trans_le
      (Field.inv_le_inv_of_pos_direct paid.first.lowerData.property.2 firstLower)
  have lastInvBound : normSq (lastY⁻¹) ≤ (paid.last.lower)⁻¹ :=
    (inverseNorm lastY lastNonzero).trans_le
      (Field.inv_le_inv_of_pos_direct paid.last.lowerData.property.2 lastLower)
  have reverseGap : normSq (lastY - firstY) ≤ paid.eta := by
    have reverse : lastY - firstY = -(firstY - lastY) := by ring1
    exact ((congrArg normSq reverse).trans (Gaussian.Norm.Basic.normSq_neg _)).trans_le rootGap
  have inverseIdentity : firstY⁻¹ - lastY⁻¹ = firstY⁻¹ * (lastY - firstY) * lastY⁻¹ := by
    simpa only [-eq_self, -iff_self, Gaussian.Field.inv_eq] using
      Gaussian.Field.inverse_sub_inverse_direct firstNonzero lastNonzero
  have inverseProduct : normSq (firstY⁻¹ - lastY⁻¹) ≤
      (paid.first.lower)⁻¹ * paid.eta * (paid.last.lower)⁻¹ := by
    have firstProduct := Arithmetic.mul_le_mul_direct firstInvBound reverseGap
      (Gaussian.Norm.Basic.normSq_nonneg (lastY - firstY))
      (Field.inv_pos_direct paid.first.lowerData.property.2).le
    have fullProduct := Arithmetic.mul_le_mul_direct firstProduct lastInvBound
      (Gaussian.Norm.Basic.normSq_nonneg (lastY⁻¹))
      (Arithmetic.mul_nonneg_direct (Field.inv_pos_direct paid.first.lowerData.property.2).le paid.eta_positive.le)
    exact ((congrArg normSq inverseIdentity).trans
      ((Gaussian.Norm.Basic.normSq_mul _ _).trans
        (congrArg (fun value : Fraction.Rational => value * normSq (lastY⁻¹))
          (Gaussian.Norm.Basic.normSq_mul _ _)))).trans_le fullProduct
  have cancellation (request first last : Fraction.Rational) (firstNonzero : first ≠ 0)
      (lastNonzero : last ≠ 0) : first⁻¹ * (request * first * last) * last⁻¹ = request := by
    exact (show first⁻¹ * (request * first * last) * last⁻¹ =
      request * (first * first⁻¹) * (last * last⁻¹) by ring1).trans
        ((congrArg₂ (fun first last : Fraction.Rational => request * first * last)
          (Fraction.Field.mul_inv_cancel first firstNonzero)
          (Fraction.Field.mul_inv_cancel last lastNonzero)).trans (by ring1))
  have etaRead := congrArg (fun eta : Fraction.Rational =>
    (paid.first.lower)⁻¹ * eta * (paid.last.lower)⁻¹) paid.etaData.property.1
  have inverseGap : normSq (firstY⁻¹ - lastY⁻¹) ≤ tolerance :=
    inverseProduct.trans_eq (etaRead.trans
      (cancellation tolerance paid.first.lower paid.last.lower
        paid.first.lowerData.property.2.ne' paid.last.lowerData.property.2.ne'))
  have firstRaw := paid.first.inverse_error_le actual.firstQuery domains.1 observed.1.leftIndex observed.1.left_ge
  have firstModelRead := congrArg
    (fun model : InverseRootPolynomial.Model curve.polynomial prepared.1.aligned.domain.2.val degree =>
      normSq (model.value.eval point -
        (actual.firstQuery.geometric.sample observed.1.leftIndex)⁻¹)) retained.first.1.property
  have firstError : normSq (retained.first.model.value.eval point - firstY⁻¹) ≤ tolerance :=
    (congrArg (fun root : Canonical => normSq (retained.first.model.value.eval point - root⁻¹))
      observed.2.1.property).trans_le (firstModelRead.trans_le firstRaw)
  have lastRaw := paid.last.inverse_error_le actual.lastQuery domains.2 observed.1.rightIndex observed.1.right_ge
  have lastModelRead := congrArg
    (fun model : InverseRootPolynomial.Model curve.polynomial prepared.2.aligned.domain.2.val degree =>
      normSq (model.value.eval (actual.lastQuery.input.sample 0) -
        (actual.lastQuery.geometric.sample observed.1.rightIndex)⁻¹)) retained.last.1.property
  have lastPointRead := congrArg (fun position : Canonical =>
    normSq (retained.last.model.value.eval position -
      (actual.lastQuery.geometric.sample observed.1.rightIndex)⁻¹)) actual.input_point_eq
  have lastError : normSq (retained.last.model.value.eval point - lastY⁻¹) ≤ tolerance :=
    (congrArg (fun root : Canonical => normSq (retained.last.model.value.eval point - root⁻¹))
      observed.2.2.property).trans_le (lastPointRead.trans_le (lastModelRead.trans_le lastRaw))
  have lastReverse : normSq (lastY⁻¹ - retained.last.model.value.eval point) ≤ tolerance := by
    have reverse : lastY⁻¹ - retained.last.model.value.eval point =
        -(retained.last.model.value.eval point - lastY⁻¹) := by ring1
    exact ((congrArg normSq reverse).trans (Gaussian.Norm.Basic.normSq_neg _)).trans_le lastError
  have second := (Gaussian.Norm.Bounds.normSq_sub_le_via (firstY⁻¹) (lastY⁻¹)
    (retained.last.model.value.eval point)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct inverseGap lastReverse) (by decide))
  have inverseModelGap : normSq (retained.first.model.value.eval point -
      retained.last.model.value.eval point) ≤ 12 * tolerance := by
    have combined := (Gaussian.Norm.Bounds.normSq_sub_le_via (retained.first.model.value.eval point)
      (firstY⁻¹) (retained.last.model.value.eval point)).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct firstError second) (by decide))
    exact combined.trans ((show 2 * (tolerance + 2 * (tolerance + tolerance)) = 10 * tolerance by ring1).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide : (10 : Fraction.Rational) ≤ 12) positive.le))
  let firstRegion : Clearance.Box.Region.RegionClearance curve.polynomial prepared.1.aligned.domain.2.val :=
    ⟨prepared.1.region.bound, prepared.1.region.positive, fun point inside => prepared.1.region.lower point
      ((prepared.1.aligned.domain.2.property.2.2.1.trans
        prepared.1.aligned.seed.domain.2.property.2.2.1).contains inside)⟩
  let lastRegion : Clearance.Box.Region.RegionClearance curve.polynomial prepared.2.aligned.domain.2.val :=
    ⟨prepared.2.region.bound, prepared.2.region.positive, fun point inside => prepared.2.region.lower point
      ((prepared.2.aligned.domain.2.property.2.2.1.trans
        prepared.2.aligned.seed.domain.2.property.2.2.1).contains inside)⟩
  have firstBound : normSq (retained.first.model.value.eval point) ≤ paid.radius := by
    have original := InverseModelDerivativeBounds.Model.power_value_le firstRegion retained.first.model domains.1
    have scalar : normSq (retained.first.model.value.eval point) ≤ 1 + 4 / prepared.1.region.bound := by
      simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using original
    exact scalar.trans ((Basic.le_max_left _ _).trans_eq paid.radiusData.property.1.symm)
  have lastInside : prepared.2.aligned.domain.2.val.Contains point :=
    (congrArg prepared.2.aligned.domain.2.val.Contains actual.input_point_eq).mpr domains.2
  have lastBound : normSq (retained.last.model.value.eval point) ≤ paid.radius := by
    have original := InverseModelDerivativeBounds.Model.power_value_le lastRegion retained.last.model lastInside
    have scalar : normSq (retained.last.model.value.eval point) ≤ 1 + 4 / prepared.2.region.bound := by
      simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using original
    exact scalar.trans ((Basic.le_max_right _ _).trans_eq paid.radiusData.property.1.symm)
  have pointRead := (QueryAt.side_point budget mesh bank firstCoordinates firstLocation.1 firstLocation.2.val
    seam.first.1 firstLocation.2.property.symm seam.first.2.val sheet (segment.clock parameter)
    (segment.clock_inside parameterUnit) actual.firstQuery 0).trans (segment.signedPoint_eq parameter)
  have commonInside : segment.common.2.val.Contains point :=
    (congrArg segment.common.2.val.Contains pointRead).mpr
      (Box.contains_line segment.common.2.property.2.2.2.2 segment.finishData.property.2 parameterUnit)
  have polynomialGap := rows.reciprocalPolynomial_gap_le retained.first.model.value retained.last.model.value
    retained.first.polynomial retained.last.polynomial retained.first.polynomial_eq retained.last.polynomial_eq
    segment.common.2.val paid.radius paid.radiusData.property.2 paid.coefficientBound paid.boundData.property.1
    point commonInside firstBound lastBound
  exact polynomialGap.trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct (c := paid.coefficientBound)
      inverseModelGap paid.boundData.property.2).trans_eq (by ring1))

/-- The same original primitive increments obey the paid full-row bound on the derived common subsegment.

Each point constructs its actual paired queries and original comparison
once before selecting independent readings. The coefficient estimate is
uniform even though those selected stages depend on the point. Original
finite segment comparison removes its Taylor remainder without a sign
shortcut or an assumption of global primitive compatibility.
-/
theorem increment_gap_le (retained : rows.SeamPrimitives paid) (positive : 0 < tolerance)
    (firstInverse : EdgeBank.Entry.Coordinates mesh seam.first.1)
    (lastInverse : EdgeBank.Entry.Coordinates otherMesh seam.last.1)
    {first last : Fraction.Rational} (firstUnit : 0 ≤ first ∧ first ≤ 1) (lastUnit : 0 ≤ last ∧ last ≤ 1) :
    normSq ((retained.first.primitive.value.eval
          (Affine.line prepared.1.center (segment.finish - prepared.1.center) first) -
        retained.first.primitive.value.eval
          (Affine.line prepared.1.center (segment.finish - prepared.1.center) last)) -
      (retained.last.primitive.value.eval
          (Affine.line prepared.1.center (segment.finish - prepared.1.center) first) -
        retained.last.primitive.value.eval
          (Affine.line prepared.1.center (segment.finish - prepared.1.center) last))) ≤
      24 * paid.coefficientBound * tolerance * normSq (segment.finish - prepared.1.center) * (first - last) ^ 2 := by
  have coefficientBound (parameter : Fraction.Rational) (parameterUnit : 0 ≤ parameter ∧ parameter ≤ 1) :
      normSq (retained.first.polynomial.eval
          (Affine.line prepared.1.center (segment.finish - prepared.1.center) parameter) -
        retained.last.polynomial.eval
          (Affine.line prepared.1.center (segment.finish - prepared.1.center) parameter)) ≤
        12 * paid.coefficientBound * tolerance := by
    let actual := segment.prepareAt firstInverse lastInverse parameter parameterUnit
    let observed := paid.prepareObservation parameter parameterUnit actual
    have original := retained.coefficient_gap_le positive parameter parameterUnit actual observed
    have pointRead := (QueryAt.side_point budget mesh bank firstCoordinates firstLocation.1 firstLocation.2.val
      seam.first.1 firstLocation.2.property.symm seam.first.2.val sheet (segment.clock parameter)
      (segment.clock_inside parameterUnit) actual.firstQuery 0).trans (segment.signedPoint_eq parameter)
    exact (congrArg (fun point : Canonical => normSq (retained.first.polynomial.eval point -
      retained.last.polynomial.eval point)) pointRead).symm.trans_le original
  have original := Primitive.Segment.Comparison.DensePrimitive.difference_increment_le
    retained.first.primitive retained.last.primitive (1 : Canonical) prepared.1.center
    (segment.finish - prepared.1.center) Gaussian.Norm.Basic.normSq_one
    (⟨0, 1, by decide⟩ : Interval.Bounds)
    (fun _parameter parameterUnit => segment.first_inside parameterUnit)
    (fun _parameter parameterUnit => segment.last_inside parameterUnit)
    (12 * paid.coefficientBound * tolerance)
    (fun parameter parameterUnit => by
      simpa only [-eq_self, -iff_self, _root_.one_mul] using coefficientBound parameter parameterUnit)
    firstUnit lastUnit
  have normalized : normSq ((retained.first.primitive.value.eval
          (Affine.line prepared.1.center (segment.finish - prepared.1.center) first) -
        retained.first.primitive.value.eval
          (Affine.line prepared.1.center (segment.finish - prepared.1.center) last)) -
      (retained.last.primitive.value.eval
          (Affine.line prepared.1.center (segment.finish - prepared.1.center) first) -
        retained.last.primitive.value.eval
          (Affine.line prepared.1.center (segment.finish - prepared.1.center) last))) ≤
      2 * (12 * paid.coefficientBound * tolerance) * normSq (segment.finish - prepared.1.center) *
        (first - last) ^ 2 := by
    simpa only [-eq_self, -iff_self, _root_.one_mul, Gaussian.Norm.Basic.normSq_eq_canonical] using original
  exact normalized.trans_eq (by ring1)

end SeamPrimitives

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
