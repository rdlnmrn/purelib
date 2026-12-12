module

public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Dense.Gaussian.Primitive.Segment.Comparison
import Purelib.Integration.InverseModel.InverseModelDerivativeBounds
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Integration.InverseModel

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

/-! Full saved-row coefficient and primitive increment bounds along a paid seam. -/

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
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (Comparison Equivalent)
open Purelib.Roots.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}

/-- The full-row reciprocal radius, coefficient bound and comparison request of two saved Models.

The polynomial bound uses a common box and the radius from both saved
Model clearances. The observation request uses the two separate root floors.
-/
@[expose] def SeamCoefficientPayment (rows : curve.RowPolynomials coefficients) (box : Box)
    (firstBound lastBound firstFloor lastFloor tolerance : Fraction.Rational) : Type :=
  (radius : {value : Fraction.Rational // value = max (1 + 4 / firstBound) (1 + 4 / lastBound) ∧ 0 ≤ value}) ×
  (_bound : {value : Fraction.Rational // value = rows.reciprocalVariationBound box radius.val ∧ 0 ≤ value}) ×
    {eta : Fraction.Rational // eta = tolerance * firstFloor * lastFloor ∧ 0 < eta}

/-- Materialize the uniform full-row bound and comparison request from the original saved scalar payments. -/
def prepareSeamCoefficientPayment (rows : curve.RowPolynomials coefficients) (box : Box)
    (firstBound lastBound firstFloor lastFloor tolerance : Fraction.Rational)
    (bounded : 0 < firstBound) (firstPositive : 0 < firstFloor) (lastPositive : 0 < lastFloor)
    (positive : 0 < tolerance) : rows.SeamCoefficientPayment box firstBound lastBound firstFloor lastFloor tolerance :=
  let radius := max (1 + 4 / firstBound) (1 + 4 / lastBound)
  have firstRadius : 0 < 1 + 4 / firstBound :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) (Field.div_nonneg_direct (by decide) bounded.le)
  have nonnegative : 0 ≤ radius := firstRadius.le.trans (Basic.le_max_left _ _)
  let bound := rows.reciprocalVariationBound box radius
  let eta := tolerance * firstFloor * lastFloor
  have etaPositive : 0 < eta := Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct positive firstPositive)
    lastPositive
  ⟨⟨radius, rfl, nonnegative⟩,
    ⟨bound, rfl, rows.reciprocalVariationBound_nonnegative _ _ nonnegative⟩, ⟨eta, rfl, etaPositive⟩⟩

namespace SeamCoefficientPayment

variable {rows : curve.RowPolynomials coefficients} {box : Box}
  {firstBound lastBound firstFloor lastFloor tolerance : Fraction.Rational}

/-- The stored reciprocal radius of both Models. -/
@[expose] def radius (paid : rows.SeamCoefficientPayment box firstBound lastBound firstFloor lastFloor tolerance) :=
  paid.1.val

/-- The stored variation bound of the complete saved rows. -/
@[expose] def bound (paid : rows.SeamCoefficientPayment box firstBound lastBound firstFloor lastFloor tolerance) :=
  paid.2.1.val

/-- The stored positive request for the original two Y streams. -/
@[expose] def eta (paid : rows.SeamCoefficientPayment box firstBound lastBound firstFloor lastFloor tolerance) :=
  paid.2.2.val

/-- The first saved Model's reciprocal radius is within the common radius. -/
theorem first_le_radius (paid : rows.SeamCoefficientPayment box firstBound lastBound firstFloor lastFloor tolerance) :
    1 + 4 / firstBound ≤ paid.radius := (Basic.le_max_left _ _).trans_eq paid.1.property.1.symm

/-- The second saved Model's reciprocal radius is within the common radius. -/
theorem last_le_radius (paid : rows.SeamCoefficientPayment box firstBound lastBound firstFloor lastFloor tolerance) :
    1 + 4 / lastBound ≤ paid.radius := (Basic.le_max_right _ _).trans_eq paid.1.property.1.symm

/-- The finite comparison and selected Y readings of the two supplied streams. -/
@[expose] def Observation (paid : rows.SeamCoefficientPayment box firstBound lastBound firstFloor lastFloor tolerance)
    (first last : GeometricApproximation) (firstStart lastStart : Nat) : Type :=
  (comparison : Comparison first.toApproximation last.toApproximation firstStart lastStart paid.eta) ×
  (_first : {value : Canonical // value = first.sample comparison.leftIndex}) ×
    {value : Canonical // value = last.sample comparison.rightIndex}

/-- Compare the two original streams above their saved floors and retain the actual selected readings. -/
def prepareObservation (paid : rows.SeamCoefficientPayment box firstBound lastBound firstFloor lastFloor tolerance)
    {first last : GeometricApproximation} (equivalent : Equivalent first.toApproximation last.toApproximation)
    (firstStart lastStart : Nat) :
    paid.Observation first last firstStart lastStart :=
  let compared := equivalent.compare firstStart lastStart paid.eta paid.2.2.property.2
  let firstValue := first.sample compared.leftIndex
  let lastValue := last.sample compared.rightIndex
  ⟨compared, ⟨firstValue, rfl⟩, ⟨lastValue, rfl⟩⟩

end SeamCoefficientPayment

namespace MixedPrimitive

variable {rows : curve.RowPolynomials coefficients} {firstBox lastBox box : Box}
  {firstModel : InverseRootPolynomial.Model curve.polynomial firstBox degree}
  {lastModel : InverseRootPolynomial.Model curve.polynomial lastBox degree}
  {firstInverse lastInverse : Canonical}
  {firstInverse_eq : firstInverse = InverseRootPolynomial.Power.inverse degree}
  {lastInverse_eq : lastInverse = InverseRootPolynomial.Power.inverse degree} {firstStage lastStage : Nat}
  {firstBound lastBound firstFloor lastFloor tolerance : Fraction.Rational}

/-- The paid independent observations bound the gap between the two complete saved-row polynomials.

Each retained primitive has its own Model. Their approximation errors
at the same point and the original paid sample comparison control the
whole-row bound on the common box.
-/
theorem seam_coefficient_gap_le (first : rows.MixedPrimitive firstModel firstInverse firstInverse_eq firstStage)
    (last : rows.MixedPrimitive lastModel lastInverse lastInverse_eq lastStage)
    (coefficient : rows.SeamCoefficientPayment box firstBound lastBound firstFloor lastFloor tolerance)
    {firstStream lastStream : GeometricApproximation} {firstStart lastStart : Nat}
    (observed : coefficient.Observation firstStream lastStream firstStart lastStart)
    (positive : 0 < tolerance) (point : Canonical) (inside : box.Contains point)
    (firstFloorPositive : 0 < firstFloor) (lastFloorPositive : 0 < lastFloor)
    (firstLower : firstFloor ≤ normSq observed.2.1.val) (lastLower : lastFloor ≤ normSq observed.2.2.val)
    (firstMagnitude : normSq (first.model.value.eval point) ≤ coefficient.radius)
    (lastMagnitude : normSq (last.model.value.eval point) ≤ coefficient.radius)
    (firstError : normSq (first.model.value.eval point - observed.2.1.val⁻¹) ≤ tolerance)
    (lastError : normSq (last.model.value.eval point - observed.2.2.val⁻¹) ≤ tolerance) :
    normSq (first.polynomial.eval point - last.polynomial.eval point) ≤ 12 * coefficient.bound * tolerance := by
  let firstY := observed.2.1.val
  let lastY := observed.2.2.val
  have firstPositive : 0 < normSq firstY := firstFloorPositive.trans_le firstLower
  have lastPositive : 0 < normSq lastY := lastFloorPositive.trans_le lastLower
  have nonzero_of_positive {value : Canonical} (lower : 0 < normSq value) : value ≠ 0 := by
    intro zero
    exact lower.ne' ((congrArg normSq zero).trans Gaussian.Norm.Basic.normSq_zero)
  have firstNonzero := nonzero_of_positive firstPositive
  have lastNonzero := nonzero_of_positive lastPositive
  have rootGap : normSq (firstY - lastY) ≤ coefficient.eta :=
    (congrArg₂ (fun first last : Canonical => normSq (first - last))
      observed.2.1.property observed.2.2.property).trans_le
        (observed.1.close (Nat.le_refl _) (Nat.le_refl _)).le
  have inverseNorm (value : Canonical) (nonzero : value ≠ 0) :
      normSq (value⁻¹) = (normSq value)⁻¹ := by
    simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using
      Gaussian.Basic.Canonical.normSq_inv value nonzero
  have firstInvBound : normSq (firstY⁻¹) ≤ (firstFloor)⁻¹ :=
    (inverseNorm firstY firstNonzero).trans_le
      (Field.inv_le_inv_of_pos_direct firstFloorPositive firstLower)
  have lastInvBound : normSq (lastY⁻¹) ≤ (lastFloor)⁻¹ :=
    (inverseNorm lastY lastNonzero).trans_le
      (Field.inv_le_inv_of_pos_direct lastFloorPositive lastLower)
  have reverseGap : normSq (lastY - firstY) ≤ coefficient.eta := by
    have reverse : lastY - firstY = -(firstY - lastY) := by ring1
    exact ((congrArg normSq reverse).trans (Gaussian.Norm.Basic.normSq_neg _)).trans_le rootGap
  have inverseIdentity : firstY⁻¹ - lastY⁻¹ = firstY⁻¹ * (lastY - firstY) * lastY⁻¹ := by
    simpa only [-eq_self, -iff_self, Gaussian.Field.inv_eq] using
      Gaussian.Field.inverse_sub_inverse_direct firstNonzero lastNonzero
  have inverseProduct : normSq (firstY⁻¹ - lastY⁻¹) ≤
      (firstFloor)⁻¹ * coefficient.eta * (lastFloor)⁻¹ := by
    have firstProduct := Arithmetic.mul_le_mul_direct firstInvBound reverseGap
      (Gaussian.Norm.Basic.normSq_nonneg (lastY - firstY))
      (Field.inv_pos_direct firstFloorPositive).le
    have fullProduct := Arithmetic.mul_le_mul_direct firstProduct lastInvBound
      (Gaussian.Norm.Basic.normSq_nonneg (lastY⁻¹))
      (Arithmetic.mul_nonneg_direct (Field.inv_pos_direct firstFloorPositive).le coefficient.2.2.property.2.le)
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
    (firstFloor)⁻¹ * eta * (lastFloor)⁻¹) coefficient.2.2.property.1
  have inverseGap : normSq (firstY⁻¹ - lastY⁻¹) ≤ tolerance :=
    inverseProduct.trans_eq (etaRead.trans
      (cancellation tolerance firstFloor lastFloor
        firstFloorPositive.ne' lastFloorPositive.ne'))
  have lastReverse : normSq (lastY⁻¹ - last.model.value.eval point) ≤ tolerance := by
    have reverse : lastY⁻¹ - last.model.value.eval point =
        -(last.model.value.eval point - lastY⁻¹) := by ring1
    exact ((congrArg normSq reverse).trans (Gaussian.Norm.Basic.normSq_neg _)).trans_le lastError
  have second := (Gaussian.Norm.Bounds.normSq_sub_le_via (firstY⁻¹) (lastY⁻¹)
    (last.model.value.eval point)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct inverseGap lastReverse) (by decide))
  have inverseModelGap : normSq (first.model.value.eval point -
      last.model.value.eval point) ≤ 12 * tolerance := by
    have combined := (Gaussian.Norm.Bounds.normSq_sub_le_via (first.model.value.eval point)
      (firstY⁻¹) (last.model.value.eval point)).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct firstError second) (by decide))
    exact combined.trans ((show 2 * (tolerance + 2 * (tolerance + tolerance)) = 10 * tolerance by ring1).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide : (10 : Fraction.Rational) ≤ 12) positive.le))
  have polynomialGap := rows.reciprocalPolynomial_gap_le first.model.value last.model.value
    first.polynomial last.polynomial first.polynomial_eq last.polynomial_eq box coefficient.radius
    coefficient.1.property.2 coefficient.bound coefficient.2.1.property.1 point inside firstMagnitude lastMagnitude
  exact polynomialGap.trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct (c := coefficient.bound)
      inverseModelGap coefficient.2.1.property.2).trans_eq (by ring1))

/-- A uniform complete-row bound on a signed affine side controls the original primitive increments. -/
theorem seam_increment_gap_le (first : rows.MixedPrimitive firstModel firstInverse firstInverse_eq firstStage)
    (last : rows.MixedPrimitive lastModel lastInverse lastInverse_eq lastStage)
    (origin direction : Canonical) (bound tolerance : Fraction.Rational)
    (estimate : ∀ parameter : Fraction.Rational, 0 ≤ parameter ∧ parameter ≤ 1 →
      firstBox.Contains (Affine.line origin direction parameter) ∧
      lastBox.Contains (Affine.line origin direction parameter) ∧
      normSq (first.polynomial.eval (Affine.line origin direction parameter) -
        last.polynomial.eval (Affine.line origin direction parameter)) ≤ 12 * bound * tolerance)
    {firstTime lastTime : Fraction.Rational} (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1)
    (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    normSq ((first.primitive.value.eval (Affine.line origin direction firstTime) -
        first.primitive.value.eval (Affine.line origin direction lastTime)) -
      (last.primitive.value.eval (Affine.line origin direction firstTime) -
        last.primitive.value.eval (Affine.line origin direction lastTime))) ≤
      24 * bound * tolerance * normSq direction * (firstTime - lastTime) ^ 2 := by
  have original := Primitive.Segment.Comparison.DensePrimitive.difference_increment_le
    first.primitive last.primitive (1 : Canonical) origin direction
    Gaussian.Norm.Basic.normSq_one (⟨0, 1, by decide⟩ : Interval.Bounds)
    (fun parameter unit => (estimate parameter unit).1)
    (fun parameter unit => (estimate parameter unit).2.1)
    (12 * bound * tolerance)
    (fun parameter unit => by simpa only [-eq_self, -iff_self, _root_.one_mul] using (estimate parameter unit).2.2)
    firstUnit lastUnit
  have normalized : normSq ((first.primitive.value.eval (Affine.line origin direction firstTime) -
        first.primitive.value.eval (Affine.line origin direction lastTime)) -
      (last.primitive.value.eval (Affine.line origin direction firstTime) -
        last.primitive.value.eval (Affine.line origin direction lastTime))) ≤
      2 * (12 * bound * tolerance) * normSq direction * (firstTime - lastTime) ^ 2 := by
    simpa only [-eq_self, -iff_self, _root_.one_mul, Gaussian.Norm.Basic.normSq_eq_canonical] using original
  exact normalized.trans_eq (by ring1)

end MixedPrimitive

namespace BoundaryPrimitive

variable {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {position : Coordinates.FaceIndex coordinates} {outer inner : Fraction.Rational}
  {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
  {query : Coordinates.QueryAt budget mesh coordinates position outer inner outerUnit innerUnit}
  {current start : Nat} {retained : Coordinates.QueryAt.BoundaryPreparation query current start}
  {stage : Nat} {rows : curve.RowPolynomials coefficients}

/-- The actual finite primitive Model obeys the reciprocal radius of its saved boundary clearance. -/
theorem model_normSq_le (primitive : rows.BoundaryPrimitive retained stage) {point : Canonical}
    (inside : retained.aligned.domain.2.val.Contains point) :
    normSq (primitive.model.value.eval point) ≤ 1 + 4 / retained.region.bound := by
  let region : Clearance.Box.Region.RegionClearance curve.polynomial retained.aligned.domain.2.val :=
    ⟨retained.region.bound, retained.region.positive, fun point inside => retained.region.lower point
      ((retained.aligned.domain.2.property.2.2.1.trans
        retained.aligned.seed.domain.2.property.2.2.1).contains inside)⟩
  have original := InverseModelDerivativeBounds.Model.power_value_le region primitive.model inside
  simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using original

end BoundaryPrimitive

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
