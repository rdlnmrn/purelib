module

public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Derivative
public import Purelib.Integration.Energy.AffineTriangle
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Refinement
import Purelib.Data.Gaussian.Norm.Power
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy
import Purelib.Tactic.Ring

open Purelib.Integration.InverseModel

/-! # Uniform affine energy losses of the original mixed boundary primitives -/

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
open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Integration.Energy
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy (TriangleProductBudget)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {position : Coordinates.FaceIndex coordinates} {outer inner : Fraction.Rational}
  {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
  {query : Coordinates.QueryAt budget mesh coordinates position outer inner outerUnit innerUnit}
  {current start : Nat}

namespace BoundaryPrimitive

open Purelib.Polynomial.Dense.Gaussian.GCD (derivative)
open Clearance.Box.Region (RegionClearance)
open InverseModelDerivativeBounds (DerivativeBounds)

variable {rows : curve.RowPolynomials coefficients}
  {retained : Coordinates.QueryAt.BoundaryPreparation query current start} {index : Nat}

/-- A bound on the full mixed coefficient from the fixed original rows and inverse radius. -/
@[expose] public def valueCeiling (rows : curve.RowPolynomials coefficients) (box : Box)
    (inverseUpper : Fraction.Rational) : Fraction.Rational :=
  ((degree.value - 1 : Nat) : Fraction.Rational) * sumFin (fun index : Fin (degree.value - 1) =>
    Bounds.Box.denseEvalNormMajorant (rows.val index) box * inverseUpper ^ (index.val + 1))

/-- The complete mixed coefficient ceiling cannot increase on a smaller box with the same inverse bound. -/
public theorem valueCeiling_le_of_refines (rows : curve.RowPolynomials coefficients)
    {box ambient : Box} (refines : box.Refines ambient) {inverseUpper : Fraction.Rational}
    (nonnegative : 0 ≤ inverseUpper) :
    valueCeiling rows box inverseUpper ≤ valueCeiling rows ambient inverseUpper := by
  have pointwise (index : Fin (degree.value - 1)) :
      Bounds.Box.denseEvalNormMajorant (rows.val index) box * inverseUpper ^ (index.val + 1) ≤
        Bounds.Box.denseEvalNormMajorant (rows.val index) ambient * inverseUpper ^ (index.val + 1) :=
    Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Fraction.Order.Basic.max_le (Fraction.Order.Basic.le_max_left _ _)
        ((Bounds.Box.denseHornerNormBounds_mono (rows.val index) refines).1.trans
          (Fraction.Order.Basic.le_max_right _ _)))
      (Arithmetic.pow_nonneg_direct nonnegative (index.val + 1))
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Algebra.FiniteSum.Rational.Order.Positivity.sumFin_mono _ _ pointwise)
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le (degree.value - 1)))

set_option cleanup.letToHave false in
/-- The exact full mixed coefficient obeys the same ceiling at every retained model stage. -/
public theorem value_le (mixed : rows.BoundaryPrimitive retained index)
    (bounds : DerivativeBounds (alignedClearance retained) retained.aligned.model)
    (point : Canonical) (inside : retained.aligned.domain.2.val.Contains point) :
    normSq (mixed.polynomial.eval point) ≤ valueCeiling rows retained.aligned.domain.2.val bounds.inverseUpper := by
  let box := retained.aligned.domain.2.val
  let inverse := mixed.model.value.eval point
  have inverseBound : normSq inverse ≤ bounds.inverseUpper :=
    ((Gaussian.Norm.Basic.normSq_eq_canonical _).trans_le
      (InverseModelDerivativeBounds.Model.power_value_le (alignedClearance retained) mixed.model inside)).trans_eq
      bounds.inverseUpper_eq.symm
  let term (i : Fin (degree.value - 1)) := (rows.val i).eval point * inverse ^ (i.val + 1)
  let charge (i : Fin (degree.value - 1)) :=
    Bounds.Box.denseEvalNormMajorant (rows.val i) box * bounds.inverseUpper ^ (i.val + 1)
  have bounded (i : Fin (degree.value - 1)) : normSq (term i) ≤ charge i := by
    have powered := (Gaussian.Norm.Power.normSq_pow inverse (i.val + 1)).trans_le
      (Arithmetic.pow_le_pow_direct (Gaussian.Norm.Basic.normSq_nonneg inverse) inverseBound (i.val + 1))
    exact (Gaussian.Norm.Basic.normSq_mul _ _).trans_le
      (Arithmetic.mul_le_mul_direct (Bounds.Box.normSq_eval_le_denseEvalNormMajorant (rows.val i) inside)
        powered (Gaussian.Norm.Basic.normSq_nonneg _) (Bounds.Box.denseEvalNormMajorant_pos (rows.val i) box).le)
  have reading : mixed.polynomial.eval point = sumFin term :=
    (congrArg (fun polynomial : CoefficientPolynomial => polynomial.eval point) mixed.polynomial_eq).trans
      (rows.reciprocalPolynomial_eval mixed.model.value point)
  exact (congrArg normSq reading).trans_le
    (Gaussian.Norm.Sum.Indexed.normSq_sumFin_le_count_mul_sumFin term charge bounded)

set_option cleanup.letToHave false in
/-- The exact affine reference minus the uniform loss bounds the retained primitive triangle.

The first-corner coefficient is the complete mixed polynomial there.
The three signed primitive readings are the original supplied values.
-/
public theorem uniform_affine_energy_lower (mixed : rows.BoundaryPrimitive retained index)
    (bounds : DerivativeBounds (alignedClearance retained) retained.aligned.model)
    (first second third firstValue secondValue thirdValue : Canonical)
    (firstInside : retained.aligned.domain.2.val.Contains first)
    (secondInside : retained.aligned.domain.2.val.Contains second)
    (thirdInside : retained.aligned.domain.2.val.Contains third)
    (firstRead : firstValue = mixed.primitive.value.eval first)
    (secondRead : secondValue = mixed.primitive.value.eval second)
    (thirdRead : thirdValue = mixed.primitive.value.eval third)
    (epsilon distance : Fraction.Rational) (epsilonNonnegative : 0 ≤ epsilon) (epsilonLe : epsilon ≤ 1)
    (distanceNonnegative : 0 ≤ distance) (firstDistance : normSq (second - first) ≤ distance)
    (secondDistance : normSq (third - first) ≤ distance)
    (taylor : 4 * PowerSum.derivativeBound rows.val retained.aligned.domain.2.val bounds.inverseUpper bounds.bound *
      distance ≤ epsilon ^ 2 / 2) :
    coordinateTriangleArea first second third * normSq (mixed.polynomial.eval first) -
      (epsilon * distance * (2 * valueCeiling rows retained.aligned.domain.2.val bounds.inverseUpper + 3)) ≤
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint firstValue)
        (Polygon.energyPrimitivePoint secondValue) (Polygon.energyPrimitivePoint thirdValue) := by
  let coefficient := mixed.polynomial.eval first
  let primitive := mixed.withDerivativeBounds bounds
  have approximation : Gaussian.Basic.Canonical.normSq (coefficient - coefficient) ≤ 0 := by
    rw [Gaussian.Basic.sub_self, Gaussian.Basic.Canonical.normSq_zero]
  have boundHalf : 0 ≤ epsilon ^ 2 / 2 := Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct _) (by decide)
  have readAt (point value : Canonical) (read : value = mixed.primitive.value.eval point) :
      value = primitive.value.eval point :=
    read.trans ((congrArg (fun polynomial : CoefficientPolynomial => polynomial.eval point)
      (mixed.withDerivativeBounds_value bounds)).symm)
  have taylorPaid : primitive.remainderBound * distance ≤ epsilon ^ 2 / 2 :=
    (congrArg (fun remainder : Fraction.Rational => remainder * distance)
      (mixed.withDerivativeBounds_remainderBound bounds)).trans_le taylor
  have affine := TriangleProductBudget.uniform_primitive_energy_lower primitive coefficient first second third
    firstValue secondValue thirdValue firstInside secondInside thirdInside
    (readAt first firstValue firstRead) (readAt second secondValue secondRead) (readAt third thirdValue thirdRead)
    0 approximation epsilon distance epsilonNonnegative epsilonLe distanceNonnegative
    ((Gaussian.Norm.Basic.normSq_eq_canonical _).symm.trans_le firstDistance)
    ((Gaussian.Norm.Basic.normSq_eq_canonical _).symm.trans_le secondDistance) taylorPaid boundHalf
  have upper := Arithmetic.add_le_add_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (mixed.value_le bounds first firstInside)
      (by decide : (0 : Fraction.Rational) ≤ 2)) 3
  have lossBound := Arithmetic.mul_le_mul_of_nonneg_left_direct upper
    (Arithmetic.mul_nonneg_direct epsilonNonnegative distanceNonnegative)
  exact (Arithmetic.sub_le_sub_left_direct lossBound
    (coordinateTriangleArea first second third * normSq coefficient)).trans
    (by simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using affine)

set_option cleanup.letToHave false in
/-- The existing three affine product budgets give a uniform loss for the actual saved primitive triangle.

The signed term uses the supplied original ordered primitive values. The
first-corner coefficient is the complete mixed polynomial there, so no
coefficient-approximation tolerance is spent.
-/
public theorem uniform_energy_lower (mixed : rows.BoundaryPrimitive retained index)
    (bounds : DerivativeBounds (alignedClearance retained) retained.aligned.model)
    (first second third firstValue secondValue thirdValue : Canonical)
    (firstInside : retained.aligned.domain.2.val.Contains first)
    (secondInside : retained.aligned.domain.2.val.Contains second)
    (thirdInside : retained.aligned.domain.2.val.Contains third)
    (firstRead : firstValue = mixed.primitive.value.eval first)
    (secondRead : secondValue = mixed.primitive.value.eval second)
    (thirdRead : thirdValue = mixed.primitive.value.eval third)
    (epsilon distance : Fraction.Rational) (epsilonNonnegative : 0 ≤ epsilon) (epsilonLe : epsilon ≤ 1)
    (distanceNonnegative : 0 ≤ distance) (firstDistance : normSq (second - first) ≤ distance)
    (secondDistance : normSq (third - first) ≤ distance)
    (taylor : 4 * PowerSum.derivativeBound rows.val retained.aligned.domain.2.val bounds.inverseUpper bounds.bound *
      distance ≤ epsilon ^ 2 / 2)
    (oriented : 0 ≤ coordinateTriangleArea first second third) :
    -(epsilon * distance * (2 * valueCeiling rows retained.aligned.domain.2.val bounds.inverseUpper + 3)) ≤
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint firstValue)
        (Polygon.energyPrimitivePoint secondValue) (Polygon.energyPrimitivePoint thirdValue) := by
  let coefficient := mixed.polynomial.eval first
  let loss := epsilon * distance * (2 * valueCeiling rows retained.aligned.domain.2.val bounds.inverseUpper + 3)
  have referenceNonnegative : 0 ≤ coordinateTriangleArea first second third * normSq coefficient :=
    Arithmetic.mul_nonneg_direct oriented (Gaussian.Norm.Basic.normSq_nonneg coefficient)
  exact ((show -loss = 0 - loss by ring1).trans_le
    (Arithmetic.sub_le_sub_right_direct referenceNonnegative loss)).trans
    (mixed.uniform_affine_energy_lower bounds first second third firstValue secondValue thirdValue
      firstInside secondInside thirdInside firstRead secondRead thirdRead
      epsilon distance epsilonNonnegative epsilonLe distanceNonnegative firstDistance secondDistance taylor)

end BoundaryPrimitive

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
