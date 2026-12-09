module

public import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
public import Purelib.Geometry.Rational.Affine.Triangle.Right
public import Purelib.Integration.Energy.AffineTriangle
import Purelib.Riemann.Readings.PrimitiveTriangleEnergy
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Cached positive triangles of the same polynomial primitive

One retained centered square, the actual dense primitive and a paid
coefficient reading determine a clipped positive east/north triangle.
Its points and three primitive values are materialized once. The original
uniform triangle constructor certifies those same values and its original
energy theorem proves strict positivity.
-/

public section

namespace Purelib.Riemann.Readings.PrimitiveTriangleEnergy

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Affine
open Purelib.Polynomial.Dense.Gaussian
open Basic.CanonicalCoefficients (CoefficientPolynomial)
open Primitive.Certificate (DensePrimitive)
open Purelib.Integration.Energy
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

variable {polynomial : CoefficientPolynomial} {box : Box}

/-- The exact clipped step pays the retained square, unit cap and same primitive's Taylor error. -/
@[expose] def triangleStep (radius remainder tolerance : Fraction.Rational) : Fraction.Rational :=
  min 1 (min radius (tolerance / (1 + remainder)))

/-- The same clipped step is positive, lies in its original square and pays the primitive remainder. -/
theorem triangleStep_bounds {radius remainder tolerance : Fraction.Rational}
    (radiusPositive : 0 < radius) (remainderNonnegative : 0 ≤ remainder) (tolerancePositive : 0 < tolerance) :
    0 < triangleStep radius remainder tolerance ∧ triangleStep radius remainder tolerance ≤ radius ∧
      remainder * triangleStep radius remainder tolerance ^ 2 ≤ tolerance := by
  let step := triangleStep radius remainder tolerance
  have denominatorPositive : 0 < 1 + remainder :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) remainderNonnegative
  have positive : 0 < step := Basic.lt_min (by decide)
    (Basic.lt_min radiusPositive (Field.div_pos_direct tolerancePositive denominatorPositive))
  have cap : step ≤ radius := (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)
  have one : step ≤ 1 := Basic.min_le_left _ _
  have paid : step ≤ tolerance / (1 + remainder) := (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)
  have square : step ^ 2 ≤ step := by
    calc
      _ = step * step := by ring1
      _ ≤ step * 1 := Arithmetic.mul_le_mul_of_nonneg_left_direct one positive.le
      _ = _ := Fraction.Field.mul_one_direct _
  have larger : remainder ≤ 1 + remainder :=
    (show remainder = 0 + remainder by ring1).trans_le
      (Arithmetic.add_le_add_right_direct (by decide) remainder)
  have scaled := (Arithmetic.mul_le_mul_of_nonneg_left_direct square remainderNonnegative).trans
    ((Arithmetic.mul_le_mul_of_nonneg_right_direct larger positive.le).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct paid denominatorPositive.le))
  have identity : (1 + remainder) * (tolerance / (1 + remainder)) = tolerance := by
    rw [Fraction.Field.mul_comm]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne'
  exact ⟨positive, cap, scaled.trans_eq identity⟩

set_option genInjectivity false in
/-- Vertex and primitive-evaluation equalities for `TriangleValues`. -/
structure TriangleValuesLaws (primitive : DensePrimitive polynomial box)
    (center : Canonical) (step : Fraction.Rational)
    (east north first second third : Canonical) : Prop where
  /-- Exact identity of the east triangle vertex. -/
  east_eq : east = Triangle.Right.east center step
  /-- Exact identity of the north triangle vertex. -/
  north_eq : north = Triangle.Right.north center step
  /-- Exact evaluation identity at the center vertex. -/
  first_eq : first = primitive.value.eval center
  /-- Exact evaluation identity at the east vertex. -/
  second_eq : second = primitive.value.eval east
  /-- Exact evaluation identity at the north vertex. -/
  third_eq : third = primitive.value.eval north

set_option genInjectivity false in
/-- The same east/north points and the three once-evaluated values of the supplied dense primitive. -/
structure TriangleValues (primitive : DensePrimitive polynomial box)
    (center : Canonical) (step : Fraction.Rational) : Type where
  /-- Cached east triangle vertex. -/
  east : Canonical
  /-- Cached north triangle vertex. -/
  north : Canonical
  /-- Once-evaluated primitive value at the center vertex. -/
  first : Canonical
  /-- Once-evaluated primitive value at the east vertex. -/
  second : Canonical
  /-- Once-evaluated primitive value at the north vertex. -/
  third : Canonical
  /-- Vertex and evaluation equalities for the cached triangle points and primitive values. -/
  laws : TriangleValuesLaws primitive center step east north first second third

namespace TriangleValues

/-- Exact identity of the east triangle vertex. -/
theorem east_eq {primitive : DensePrimitive polynomial box} {center : Canonical} {step : Fraction.Rational}
    (values : TriangleValues primitive center step) :
    values.east = Triangle.Right.east center step :=
  values.laws.east_eq

/-- Exact identity of the north triangle vertex. -/
theorem north_eq {primitive : DensePrimitive polynomial box} {center : Canonical} {step : Fraction.Rational}
    (values : TriangleValues primitive center step) :
    values.north = Triangle.Right.north center step :=
  values.laws.north_eq

/-- Exact evaluation identity at the center vertex. -/
theorem first_eq {primitive : DensePrimitive polynomial box} {center : Canonical} {step : Fraction.Rational}
    (values : TriangleValues primitive center step) :
    values.first = primitive.value.eval center :=
  values.laws.first_eq

/-- Exact evaluation identity at the east vertex. -/
theorem second_eq {primitive : DensePrimitive polynomial box} {center : Canonical} {step : Fraction.Rational}
    (values : TriangleValues primitive center step) :
    values.second = primitive.value.eval values.east :=
  values.laws.second_eq

/-- Exact evaluation identity at the north vertex. -/
theorem third_eq {primitive : DensePrimitive polynomial box} {center : Canonical} {step : Fraction.Rational}
    (values : TriangleValues primitive center step) :
    values.third = primitive.value.eval values.north :=
  values.laws.third_eq

end TriangleValues

/-- Evaluate the three actual triangle vertices exactly once in the same supplied primitive polynomial. -/
def prepareTriangleValues (primitive : DensePrimitive polynomial box)
    (center : Canonical) (step : Fraction.Rational) : TriangleValues primitive center step :=
  let east := Triangle.Right.east center step
  let north := Triangle.Right.north center step
  let first := primitive.value.eval center
  let second := primitive.value.eval east
  let third := primitive.value.eval north
  ⟨east, north, first, second, third, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The exact positive step, cached triangle values and an original error certificate with positive actual energy. -/
@[expose] def PreparedTriangle (primitive : DensePrimitive polynomial box)
    (center : Canonical) (radius epsilon : Fraction.Rational) (coefficient : Canonical) : Type :=
  (step : {r : Fraction.Rational // r = triangleStep radius primitive.remainderBound (epsilon ^ 2 / 2)}) ×
  (values : TriangleValues primitive center step.val) ×
    {_certificate : AffineTriangle.AffineTriangleErrorCertificate coefficient center values.east values.north
      values.first values.second values.third //
      0 < AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint values.first)
        (Polygon.energyPrimitivePoint values.second) (Polygon.energyPrimitivePoint values.third)}

/-- Construct an actual positive primitive triangle from the same retained coefficient and two paid error halves.

The radius is clipped using the actual primitive remainder before the
points or values are evaluated. The original uniform error constructor
consumes those cached values. Both the resulting certificate and its
energy refer to those exact original values and geometric points.
-/
def preparePositiveTriangle (primitive : DensePrimitive polynomial box)
    (center : Canonical) (radius : Fraction.Rational) (radiusPositive : 0 < radius)
    (box_eq : box = Box.Square.Centered.Affine.centeredSquare center radius radiusPositive.le)
    (coefficient : Canonical) (lower epsilon : Fraction.Rational)
    (epsilonPositive : 0 < epsilon) (epsilonLe : epsilon ≤ 1)
    (approximation : normSq (polynomial.eval center - coefficient) ≤ epsilon ^ 2 / 2)
    (coefficientLower : lower ≤ normSq coefficient)
    (paid : epsilon * (2 * normSq coefficient + 3) < lower / 4) :
    PreparedTriangle primitive center radius epsilon coefficient := by
  let step := triangleStep radius primitive.remainderBound (epsilon ^ 2 / 2)
  have tolerancePositive : 0 < epsilon ^ 2 / 2 := Field.div_pos_direct
    (Arithmetic.pow_pos_direct epsilonPositive 2) (by decide)
  have bounds := triangleStep_bounds radiusPositive primitive.remainderBound_nonnegative tolerancePositive
  let values := prepareTriangleValues primitive center step
  have members := Triangle.Right.inside center radiusPositive.le bounds.1.le bounds.2.1
  have firstInside : box.Contains center := Eq.mpr (congrArg (fun current : Box => current.Contains center) box_eq)
    members.1
  have eastInside : box.Contains values.east := Eq.mpr
    (congrArg (fun point : Canonical => box.Contains point) values.east_eq)
    (Eq.mpr (congrArg (fun current : Box => current.Contains (Triangle.Right.east center step)) box_eq) members.2.1)
  have northInside : box.Contains values.north := Eq.mpr
    (congrArg (fun point : Canonical => box.Contains point) values.north_eq)
    (Eq.mpr (congrArg (fun current : Box => current.Contains (Triangle.Right.north center step)) box_eq) members.2.2)
  have eastDistance : normSq (values.east - center) ≤ step ^ 2 :=
    ((congrArg (fun point : Canonical => normSq (point - center)) values.east_eq).trans
      (Triangle.Right.east_normSq center step)).le
  have northDistance : normSq (values.north - center) ≤ step ^ 2 :=
    ((congrArg (fun point : Canonical => normSq (point - center)) values.north_eq).trans
      (Triangle.Right.north_normSq center step)).le
  have area : coordinateTriangleArea center values.east values.north = step ^ 2 / 2 := by
    have read := congrArg₂ (fun east north : Canonical => Triangle.determinant center east north)
      values.east_eq values.north_eq
    exact congrArg (fun determinant : Fraction.Rational => determinant / 2)
      (read.trans (Triangle.Right.determinant center step))
  have areaPositive : 0 < coordinateTriangleArea center values.east values.north :=
    (Field.div_pos_direct (Arithmetic.pow_pos_direct bounds.1 2) (by decide)).trans_eq area.symm
  have distanceLe : step ^ 2 ≤ 4 * coordinateTriangleArea center values.east values.north := by
    have twice : step ^ 2 ≤ 2 * step ^ 2 :=
      (show step ^ 2 = step ^ 2 + 0 by ring1).trans_le
        ((Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.sq_nonneg_direct step)).trans_eq (by ring1))
    exact twice.trans_eq (by
      rw [area]
      apply Fraction.Field.mul_right_cancel_of_ne (c := (2 : Fraction.Rational)) (by decide)
      calc
        _ = step ^ 2 * 4 := by ring1
        _ = ((step ^ 2 / 2) * 2) * 4 := congrArg (fun value : Fraction.Rational => value * 4)
          (Fraction.Field.div_mul_cancel_of_ne (step ^ 2) 2 (by decide)).symm
        _ = _ := by ring1)
  let certificate := TriangleProductBudget.ofPrimitiveUniform primitive coefficient center values.east
    values.north values.first values.second values.third firstInside eastInside northInside
    values.first_eq values.second_eq values.third_eq (epsilon ^ 2 / 2)
    (by simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using approximation)
    epsilon (step ^ 2) epsilonPositive.le epsilonLe (Arithmetic.sq_nonneg_direct step)
    (by simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using eastDistance)
    (by simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using northDistance)
    bounds.2.2 (Basic.le_refl _)
  have positive := TriangleProductBudget.uniform_primitive_energy_positive primitive coefficient center values.east
    values.north values.first values.second values.third firstInside eastInside northInside
    values.first_eq values.second_eq values.third_eq (epsilon ^ 2 / 2)
    (by simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using approximation)
    epsilon (step ^ 2) epsilonPositive.le epsilonLe (Arithmetic.sq_nonneg_direct step)
    (by simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using eastDistance)
    (by simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using northDistance)
    bounds.2.2 (Basic.le_refl _) areaPositive distanceLe
    (by simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using coefficientLower)
    (by simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using paid)
  exact ⟨⟨step, rfl⟩, values, ⟨certificate, positive⟩⟩

namespace PreparedTriangle

variable {primitive : DensePrimitive polynomial box} {center : Canonical}
  {radius epsilon : Fraction.Rational} {coefficient : Canonical}

/-- Read the actual clipped step without repeating its scalar payment. -/
@[expose] def step (prepared : PreparedTriangle primitive center radius epsilon coefficient) : Fraction.Rational :=
  prepared.1.val

/-- Read the same original vertex and primitive-value caches. -/
@[expose] def values (prepared : PreparedTriangle primitive center radius epsilon coefficient) :
    TriangleValues primitive center prepared.step := prepared.2.1

/-- Read the actual original uniform-error triangle certificate. -/
@[expose] def certificate (prepared : PreparedTriangle primitive center radius epsilon coefficient) :
    AffineTriangle.AffineTriangleErrorCertificate coefficient center prepared.values.east prepared.values.north
      prepared.values.first prepared.values.second prepared.values.third := prepared.2.2.val

/-- The three same cached primitive values have strictly positive original triangle energy. -/
theorem energy_positive (prepared : PreparedTriangle primitive center radius epsilon coefficient) :
    0 < AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint prepared.values.first)
      (Polygon.energyPrimitivePoint prepared.values.second)
      (Polygon.energyPrimitivePoint prepared.values.third) := prepared.2.2.property

end PreparedTriangle

end Purelib.Riemann.Readings.PrimitiveTriangleEnergy
