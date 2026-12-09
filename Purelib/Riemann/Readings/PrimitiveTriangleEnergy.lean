module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Riemann.Normalization.ContinuedInverseRoot
import Purelib.Riemann.Readings.PreparedObservationCoercivity
import Purelib.Algebra.Field.ExplicitField
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Integration.Energy.AffineTriangle
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Integration.Energy.Polygon
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Geometry.EvaluationLower

public import Purelib.Riemann.Integration.PrimitiveBasis
public import Purelib.Riemann.Topology.PreparedSurfaceCoercivity
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Approximation.Gaussian.Process.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Riemann.RootContinuation.CertifiedSquareRoot
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Riemann.Normalization.InverseRootPolynomial
import Purelib.Polynomial.Dense.Evaluation
import Mathlib.Order.Basic
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

open Purelib.Data.Rat.Fraction.Order

@[expose] public section

/-!
# Homogeneous energy budgets for actual shared primitive triangles

The geometry and primitive basis determine the error budgets before a
coefficient vector is supplied.  Every final budget is multiplied by its
squared coefficient norm.  There is no positive error floor at the zero
vector and no division by the coefficient norm.
-/

namespace Purelib.Riemann.Readings.PrimitiveTriangleEnergy

open Purelib.Data.Rat in
/-- The rational coordinate carrier of the retained primitive-energy estimates. -/
private abbrev Coordinate := Fraction.Rational
open Purelib.Data.Gaussian in
/-- The canonical Gaussian rational carrier of the retained primitive values. -/
private abbrev Gaussian := Basic.Canonical
open Purelib.Polynomial.Dense.Gaussian in
/-- The dense Gaussian polynomial carrier of the original inverse-root model. -/
private abbrev Polynomial := Basic.CanonicalCoefficients.CoefficientPolynomial
/-- The rational rectangle carrier of the original primitive neighborhood. -/
private abbrev Box := Geometry.Rational.Box
open Purelib.Riemann.Readings.PreparedObservationCoercivity (coefficientNormSq)
open _root_.Purelib.Riemann.Integration (PrimitiveBasis)
open _root_.Purelib.Riemann.Integration.PrimitiveBasis (PrimitiveBasisPreflight Coefficients)
open Purelib.Riemann.Normalization.ContinuedInverseRoot (ContinuedNeighborhood)

open Purelib.Riemann.Normalization.InverseRootPolynomial (Coordinate Gaussian Polynomial Box half correction
  residualStep correction_residual residualStep_contracts Model)

open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Riemann.Topology.PreparedSurfaceCoercivity

open Purelib.Data.Rat in
set_option genInjectivity false in
/-- Three nonnegative budgets for the two affine-error products and their mixed product.

Each squared budget bounds one quarter of its exact product of original affine or increment-error allowances, retaining
the two edge directions separately. -/
structure TriangleProductBudget (firstAffine secondAffine firstError secondError : Fraction.Rational) where
  /-- The retained budget for first-edge error times second-edge affine magnitude. -/ first : Fraction.Rational
  /-- The retained budget for first-edge affine magnitude times second-edge error. -/ second : Fraction.Rational
  /-- The retained budget for the product of the two original edge errors. -/ mixed : Fraction.Rational
  /-- The first retained product budget is nonnegative. -/ first_nonnegative : 0 ≤ first
  /-- The second retained product budget is nonnegative. -/ second_nonnegative : 0 ≤ second
  /-- The retained mixed-product budget is nonnegative. -/ mixed_nonnegative : 0 ≤ mixed
  /-- The first quarter-product is bounded by the exact first budget squared. -/ first_bound : firstError * secondAffine
    / 4 ≤ first ^ 2
  /-- The second quarter-product is bounded by the exact second budget squared. -/ second_bound : firstAffine *
    secondError / 4 ≤ second ^ 2
  /-- The mixed quarter-product is bounded by the exact mixed budget squared. -/ mixed_bound : firstError * secondError
    / 4 ≤ mixed ^ 2

constructive_injectivity TriangleProductBudget

namespace TriangleProductBudget

section
open Purelib.Data.Rat
/-- The uniform affine-error quarter-product is bounded by its squared cross budget.

A nonnegative coefficient bounds the product of the uniform increment-error
and affine allowances by `(epsilon * distance * (coefficient + 1))²`.
No sign condition is required on epsilon or distance. -/
theorem uniform_cross {coefficient epsilon distance : Fraction.Rational} (coefficientNonnegative : 0 ≤ coefficient) :
    (2 * epsilon ^ 2 * distance) * (coefficient * distance) / 4 ≤ (epsilon * distance * (coefficient + 1)) ^ 2 := by
  apply (Field.div_le_iff_pos (by decide)).mpr
  apply Arithmetic.le_of_sub_nonneg_direct
  have identity : (epsilon * distance * (coefficient + 1)) ^ 2 * 4 -
      (2 * epsilon ^ 2 * distance) * (coefficient * distance) =
        (epsilon ^ 2 * distance ^ 2) * (4 * coefficient ^ 2 + 6 * coefficient + 4) := by ring1
  rw [identity]
  exact Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _))
    (add_nonneg (add_nonneg
      (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct _))
      (Arithmetic.mul_nonneg_direct (by decide) coefficientNonnegative)) (by decide))

open Purelib.Data.Rat in
/-- Construct the two equal cross budgets and mixed budget from one original uniform tolerance and distance.

Nonnegative coefficient and distance bounds and a tolerance between zero and one certify the exact two affine and two
increment-error scales. -/
def uniform (coefficient epsilon distance : Fraction.Rational) (coefficientNonnegative : 0 ≤ coefficient)
    (epsilonNonnegative : 0 ≤ epsilon) (epsilonLe : epsilon ≤ 1) (distanceNonnegative : 0 ≤ distance) :
    TriangleProductBudget (coefficient * distance) (coefficient * distance)
      (2 * epsilon ^ 2 * distance) (2 * epsilon ^ 2 * distance) where
  first := epsilon * distance * (coefficient + 1)
  second := epsilon * distance * (coefficient + 1)
  mixed := epsilon * distance
  first_nonnegative := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct epsilonNonnegative distanceNonnegative) (add_nonneg
      coefficientNonnegative (by decide))
  second_nonnegative := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct epsilonNonnegative distanceNonnegative) (add_nonneg
      coefficientNonnegative (by decide))
  mixed_nonnegative := Arithmetic.mul_nonneg_direct epsilonNonnegative distanceNonnegative
  first_bound := TriangleProductBudget.uniform_cross coefficientNonnegative
  second_bound := by
    rw [Fraction.Field.mul_comm (coefficient * distance)]
    exact TriangleProductBudget.uniform_cross coefficientNonnegative
  mixed_bound := by
    have squareLe : epsilon ^ 2 ≤ 1 := by
      simpa only [one_pow] using Arithmetic.pow_le_pow_direct epsilonNonnegative epsilonLe 2
    have fourthLe : epsilon ^ 2 * epsilon ^ 2 ≤ epsilon ^ 2 := by
      simpa only [Fraction.Field.mul_one_direct] using
        Arithmetic.mul_le_mul_of_nonneg_left_direct squareLe (Arithmetic.sq_nonneg_direct
          epsilon)
    apply (Field.div_le_iff_pos (by decide)).mpr
    calc
      _ = (epsilon ^ 2 * epsilon ^ 2) * (4 * distance ^ 2) := by ring1
      _ ≤ epsilon ^ 2 * (4 * distance ^ 2) := Arithmetic.mul_le_mul_of_nonneg_right_direct fourthLe
        (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct distance))
      _ = _ := by ring1

/-- Construct the three original product budgets with an explicit positive rational radius.

Nonnegative affine and increment-error allowances feed the exact square-error budget operation; the returned record
retains its three nonnegativity and squared-product certificates. -/
def build {firstAffine secondAffine firstError secondError : Fraction.Rational}
    (firstAffineNonnegative : 0 ≤ firstAffine) (secondAffineNonnegative : 0 ≤ secondAffine)
    (firstErrorNonnegative : 0 ≤ firstError) (secondErrorNonnegative : 0 ≤ secondError)
    (radius : Fraction.Rational) (positive : 0 < radius) :
    TriangleProductBudget firstAffine secondAffine firstError secondError := by
  have firstNonnegative := Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct firstErrorNonnegative secondAffineNonnegative) (by
        decide : (0 : Fraction.Rational) ≤ 4)
  have secondNonnegative := Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct firstAffineNonnegative secondErrorNonnegative) (by
        decide : (0 : Fraction.Rational) ≤ 4)
  have mixedNonnegative := Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct firstErrorNonnegative secondErrorNonnegative) (by
        decide : (0 : Fraction.Rational) ≤ 4)
  exact
    { first := squareErrorBudget (firstError * secondAffine / 4) radius
      second := squareErrorBudget (firstAffine * secondError / 4) radius
      mixed := squareErrorBudget (firstError * secondError / 4) radius
      first_nonnegative := squareErrorBudget_nonnegative firstNonnegative positive
      second_nonnegative := squareErrorBudget_nonnegative secondNonnegative positive
      mixed_nonnegative := squareErrorBudget_nonnegative mixedNonnegative positive
      first_bound := squared_le_squareErrorBudget_sq firstNonnegative positive
      second_bound := squared_le_squareErrorBudget_sq secondNonnegative positive
      mixed_bound := squared_le_squareErrorBudget_sq mixedNonnegative positive }

end

open Purelib.Algebra in
open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
/-- Scale an original quarter-product bound by a common squared coefficient factor. -/
public theorem scaled_product {first second : Basic.Canonical} {scale firstBound secondBound budget :
  Fraction.Rational}
    (firstLe : normSq first ≤ scale * firstBound) (secondLe : normSq second ≤ scale * secondBound)
    (paid : firstBound * secondBound / 4 ≤ budget ^ 2) :
    normSq first * normSq second / 4 ≤ (scale * budget) ^ 2 := by
  have product := (Arithmetic.mul_le_mul_of_nonneg_right_direct firstLe (normSq_nonneg
    second)).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct secondLe ((normSq_nonneg first).trans
      firstLe))
  have divided := Arithmetic.mul_le_mul_of_nonneg_right_direct product
    (by decide : (0 : Fraction.Rational) ≤ (4 : Fraction.Rational)⁻¹)
  calc
    _ ≤ (scale * firstBound) * (scale * secondBound) / 4 := by
      simpa only [Field.ExplicitField.div_eq_mul_inv] using divided
    _ = scale ^ 2 * (firstBound * secondBound / 4) := by
      simp only [Field.ExplicitField.div_eq_mul_inv]; ring1
    _ ≤ scale ^ 2 * budget ^ 2 := Arithmetic.mul_le_mul_of_nonneg_left_direct paid
      (Arithmetic.sq_nonneg_direct scale)
    _ = _ := by ring1

open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Integration.Energy in
/-- Scale the retained product budgets into an exact affine triangle error certificate.

The supplied affine and increment-error bounds refer to the same coefficient, three points and three primitive values;
each original budget is multiplied by the nonnegative common scale. -/
def certificate {firstAffine secondAffine firstError secondError : Fraction.Rational}
    (budget : TriangleProductBudget firstAffine secondAffine firstError secondError)
    (scale : Fraction.Rational) (nonnegative : 0 ≤ scale)
    (coefficient firstPoint secondPoint thirdPoint firstValue secondValue thirdValue : Basic.Canonical)
    (firstAffineLe : normSq (AffineTriangle.affinePrimitiveIncrement coefficient firstPoint secondPoint) ≤ scale *
      firstAffine)
    (secondAffineLe : normSq (AffineTriangle.affinePrimitiveIncrement coefficient firstPoint thirdPoint) ≤ scale *
      secondAffine)
    (firstErrorLe : normSq (AffineTriangle.affinePrimitiveIncrementError coefficient firstPoint secondPoint firstValue
      secondValue) ≤ scale * firstError)
    (secondErrorLe : normSq (AffineTriangle.affinePrimitiveIncrementError coefficient firstPoint thirdPoint firstValue
      thirdValue) ≤ scale * secondError) :
    AffineTriangle.AffineTriangleErrorCertificate coefficient firstPoint secondPoint thirdPoint firstValue secondValue
      thirdValue where
  first :=
    { budget := scale * budget.first
      nonnegative := Arithmetic.mul_nonneg_direct nonnegative budget.first_nonnegative
      productBound := by
        simpa only [Norm.Basic.normSq_eq_canonical] using scaled_product firstErrorLe secondAffineLe
          budget.first_bound }
  second :=
    { budget := scale * budget.second
      nonnegative := Arithmetic.mul_nonneg_direct nonnegative budget.second_nonnegative
      productBound := by
        simpa only [Norm.Basic.normSq_eq_canonical] using scaled_product firstAffineLe secondErrorLe
          budget.second_bound }
  mixed :=
    { budget := scale * budget.mixed
      nonnegative := Arithmetic.mul_nonneg_direct nonnegative budget.mixed_nonnegative
      productBound := by
        simpa only [Norm.Basic.normSq_eq_canonical] using scaled_product firstErrorLe secondErrorLe
          budget.mixed_bound }

open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Integration.Energy in
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate in
/-- Pay all three affine-triangle errors from one retained polynomial primitive and one coefficient-reading error.

The primitive and its three supplied cached vertex values stay unchanged.
The exact vertex readbacks and the coefficient error determine both edge
allowances. The original product-budget constructor retains separate
first, second and mixed payments at the supplied positive radius.
-/
def ofPrimitive {polynomial : Polynomial} {box : Box}
    (primitive : DensePrimitive polynomial box)
    (coefficient firstPoint secondPoint thirdPoint firstValue secondValue thirdValue : Basic.Canonical)
    (firstInside : box.Contains firstPoint) (secondInside : box.Contains secondPoint)
    (thirdInside : box.Contains thirdPoint)
    (firstValue_eq : firstValue = primitive.value.eval firstPoint)
    (secondValue_eq : secondValue = primitive.value.eval secondPoint)
    (thirdValue_eq : thirdValue = primitive.value.eval thirdPoint)
    (error : Fraction.Rational) (approximation : normSq (polynomial.eval firstPoint - coefficient) ≤ error)
    (radius : Fraction.Rational) (positive : 0 < radius) :
    AffineTriangle.AffineTriangleErrorCertificate coefficient firstPoint secondPoint thirdPoint
      firstValue secondValue thirdValue := by
  let firstDistance := normSq (secondPoint - firstPoint)
  let secondDistance := normSq (thirdPoint - firstPoint)
  let firstAffine := normSq coefficient * firstDistance
  let secondAffine := normSq coefficient * secondDistance
  let firstError := 2 * (primitive.remainderBound * firstDistance ^ 2 + error * firstDistance)
  let secondError := 2 * (primitive.remainderBound * secondDistance ^ 2 + error * secondDistance)
  have errorNonnegative : 0 ≤ error := (Basic.Canonical.normSq_nonneg _).trans approximation
  have affineNonnegative (point : Basic.Canonical) : 0 ≤ normSq coefficient * normSq (point - firstPoint) :=
    Arithmetic.mul_nonneg_direct (Basic.Canonical.normSq_nonneg _) (Basic.Canonical.normSq_nonneg _)
  have remainderNonnegative (point : Basic.Canonical) :
      0 ≤ 2 * (primitive.remainderBound * normSq (point - firstPoint) ^ 2 +
        error * normSq (point - firstPoint)) :=
    Arithmetic.mul_nonneg_direct (by decide)
      ((Fraction.Field.zero_add 0).symm.trans_le
        (Arithmetic.add_le_add_direct
          (Arithmetic.mul_nonneg_direct primitive.remainderBound_nonnegative (Arithmetic.sq_nonneg_direct _))
          (Arithmetic.mul_nonneg_direct errorNonnegative (Basic.Canonical.normSq_nonneg _))))
  let products : TriangleProductBudget firstAffine secondAffine firstError secondError :=
    build (firstAffine := firstAffine) (secondAffine := secondAffine)
      (firstError := firstError) (secondError := secondError)
      (affineNonnegative secondPoint) (affineNonnegative thirdPoint)
      (remainderNonnegative secondPoint) (remainderNonnegative thirdPoint) radius positive
  have affineLe (point : Basic.Canonical) :
      normSq (AffineTriangle.affinePrimitiveIncrement coefficient firstPoint point) ≤
        1 * (normSq coefficient * normSq (point - firstPoint)) := by
    have same : AffineTriangle.affinePrimitiveIncrement coefficient firstPoint point =
        coefficient * (point - firstPoint) := by
      unfold AffineTriangle.affinePrimitiveIncrement
      ring1
    exact ((congrArg normSq same).trans (Basic.Canonical.normSq_mul _ _)).trans_le
      (Fraction.one_mul (normSq coefficient * normSq (point - firstPoint))).symm.le
  have errorLe (point value : Basic.Canonical) (inside : box.Contains point)
      (value_eq : value = primitive.value.eval point) :
      normSq (AffineTriangle.affinePrimitiveIncrementError coefficient firstPoint point firstValue value) ≤
        1 * (2 * (primitive.remainderBound * normSq (point - firstPoint) ^ 2 +
          error * normSq (point - firstPoint))) := by
    have same : AffineTriangle.affinePrimitiveIncrementError coefficient firstPoint point firstValue value =
        primitive.value.eval point - primitive.value.eval firstPoint - coefficient * (point - firstPoint) := by
      unfold AffineTriangle.affinePrimitiveIncrementError AffineTriangle.affinePrimitiveIncrement
      rw [firstValue_eq, value_eq]
      ring1
    have estimate := primitive.increment_bound_of_coefficient_error
      (coefficient := coefficient) (error := error) firstInside inside
      (by simpa only [Norm.Basic.normSq_eq_canonical] using approximation)
    have scalar : normSq
        (primitive.value.eval point - primitive.value.eval firstPoint - coefficient * (point - firstPoint)) ≤
        2 * (primitive.remainderBound * normSq (point - firstPoint) ^ 2 +
          error * normSq (point - firstPoint)) := by
      simpa only [Norm.Basic.normSq_eq_canonical] using estimate
    exact ((congrArg normSq same).trans_le scalar).trans_eq
      (Fraction.one_mul (2 * (primitive.remainderBound * normSq (point - firstPoint) ^ 2 +
        error * normSq (point - firstPoint)))).symm
  exact products.certificate 1 (by decide) coefficient firstPoint secondPoint thirdPoint
    firstValue secondValue thirdValue (affineLe secondPoint) (affineLe thirdPoint)
    (errorLe secondPoint secondValue secondInside secondValue_eq)
    (errorLe thirdPoint thirdValue thirdInside thirdValue_eq)

section
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Integration.Energy
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate

variable {polynomial : Polynomial} {box : Box}
  (primitive : DensePrimitive polynomial box)
  (coefficient firstPoint secondPoint thirdPoint firstValue secondValue thirdValue : Basic.Canonical)
  (firstInside : box.Contains firstPoint) (secondInside : box.Contains secondPoint)
  (thirdInside : box.Contains thirdPoint)
  (firstValue_eq : firstValue = primitive.value.eval firstPoint)
  (secondValue_eq : secondValue = primitive.value.eval secondPoint)
  (thirdValue_eq : thirdValue = primitive.value.eval thirdPoint)
  (error : Fraction.Rational) (approximation : normSq (polynomial.eval firstPoint - coefficient) ≤ error)
  (epsilon distance : Fraction.Rational) (epsilonNonnegative : 0 ≤ epsilon) (epsilonLe : epsilon ≤ 1)
  (distanceNonnegative : 0 ≤ distance)
  (firstDistance : normSq (secondPoint - firstPoint) ≤ distance)
  (secondDistance : normSq (thirdPoint - firstPoint) ≤ distance)
  (taylor : primitive.remainderBound * distance ≤ epsilon ^ 2 / 2)
  (errorLe : error ≤ epsilon ^ 2 / 2)

/-- Certify the same primitive triangle with budgets proportional to its retained squared diameter.

The coefficient-reading error and the primitive's own Taylor ceiling each
pay half the squared tolerance. Both original edge lengths are bounded by
the same diameter; the three cached vertex values are consumed unchanged.
-/
def ofPrimitiveUniform :
    AffineTriangle.AffineTriangleErrorCertificate coefficient firstPoint secondPoint thirdPoint
      firstValue secondValue thirdValue := by
  let coefficientSq := normSq coefficient
  let products := uniform coefficientSq epsilon distance (Basic.Canonical.normSq_nonneg coefficient)
    epsilonNonnegative epsilonLe distanceNonnegative
  have affineLe (point : Basic.Canonical) (bounded : normSq (point - firstPoint) ≤ distance) :
      normSq (AffineTriangle.affinePrimitiveIncrement coefficient firstPoint point) ≤
        1 * (coefficientSq * distance) := by
    have same : AffineTriangle.affinePrimitiveIncrement coefficient firstPoint point =
        coefficient * (point - firstPoint) := by
      unfold AffineTriangle.affinePrimitiveIncrement
      ring1
    exact ((congrArg normSq same).trans (Basic.Canonical.normSq_mul _ _)).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct bounded (Basic.Canonical.normSq_nonneg coefficient)).trans_eq
        (Fraction.one_mul (coefficientSq * distance)).symm)
  have errorBound (point value : Basic.Canonical) (inside : box.Contains point)
      (value_eq : value = primitive.value.eval point) (bounded : normSq (point - firstPoint) ≤ distance) :
      normSq (AffineTriangle.affinePrimitiveIncrementError coefficient firstPoint point firstValue value) ≤
        1 * (2 * epsilon ^ 2 * distance) := by
    have same : AffineTriangle.affinePrimitiveIncrementError coefficient firstPoint point firstValue value =
        primitive.value.eval point - primitive.value.eval firstPoint - coefficient * (point - firstPoint) := by
      unfold AffineTriangle.affinePrimitiveIncrementError AffineTriangle.affinePrimitiveIncrement
      rw [firstValue_eq, value_eq]
      ring1
    have halves : epsilon ^ 2 / 2 + epsilon ^ 2 / 2 = epsilon ^ 2 := by
      calc
        _ = epsilon ^ 2 * ((2 : Fraction.Rational)⁻¹ + 2⁻¹) := by
          simp only [Fraction.Field.div_eq_mul_inv_direct]
          ring1
        _ = epsilon ^ 2 * 1 := congrArg (fun factor => epsilon ^ 2 * factor) (by decide)
        _ = _ := Fraction.Field.mul_one_direct _
    have paid : primitive.remainderBound * normSq (point - firstPoint) + error ≤ epsilon ^ 2 :=
      (Arithmetic.add_le_add_direct
        ((Arithmetic.mul_le_mul_of_nonneg_left_direct bounded primitive.remainderBound_nonnegative).trans taylor)
        errorLe).trans_eq halves
    have localBound := Arithmetic.mul_le_mul_of_nonneg_right_direct paid
      (Basic.Canonical.normSq_nonneg (point - firstPoint))
    have estimate := primitive.increment_bound_of_coefficient_error
      (coefficient := coefficient) (error := error) firstInside inside
      (by simpa only [Norm.Basic.normSq_eq_canonical] using approximation)
    have original : normSq
        (primitive.value.eval point - primitive.value.eval firstPoint - coefficient * (point - firstPoint)) ≤
        2 * (primitive.remainderBound * normSq (point - firstPoint) ^ 2 +
          error * normSq (point - firstPoint)) := by
      simpa only [Norm.Basic.normSq_eq_canonical] using estimate
    calc
      _ = normSq
          (primitive.value.eval point - primitive.value.eval firstPoint - coefficient * (point - firstPoint)) :=
        congrArg normSq same
      _ ≤ 2 * (primitive.remainderBound * normSq (point - firstPoint) ^ 2 +
          error * normSq (point - firstPoint)) := original
      _ = 2 * ((primitive.remainderBound * normSq (point - firstPoint) + error) *
          normSq (point - firstPoint)) := by ring1
      _ ≤ 2 * (epsilon ^ 2 * normSq (point - firstPoint)) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct localBound (by decide)
      _ ≤ 2 * (epsilon ^ 2 * distance) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct bounded (Arithmetic.sq_nonneg_direct epsilon)) (by decide)
      _ = 1 * (2 * epsilon ^ 2 * distance) := by ring1
  exact products.certificate 1 (by decide) coefficient firstPoint secondPoint thirdPoint
    firstValue secondValue thirdValue (affineLe secondPoint firstDistance) (affineLe thirdPoint secondDistance)
    (errorBound secondPoint secondValue secondInside secondValue_eq firstDistance)
    (errorBound thirdPoint thirdValue thirdInside thirdValue_eq secondDistance)

/-- The uniform primitive certificate retains the exact diameter-proportional total error.

The first and second budgets retain their separate affine-error products;
the third retains their mixed product. Their sum has no positive floor
independent of the squared diameter.
-/
theorem ofPrimitiveUniform_totalBudget :
    (ofPrimitiveUniform primitive coefficient firstPoint secondPoint thirdPoint firstValue secondValue thirdValue
      firstInside secondInside thirdInside firstValue_eq secondValue_eq thirdValue_eq error approximation
      epsilon distance epsilonNonnegative epsilonLe distanceNonnegative firstDistance secondDistance taylor
      errorLe).totalBudget = epsilon * distance * (2 * normSq coefficient + 3) := by
  change 1 * (epsilon * distance * (normSq coefficient + 1)) +
      1 * (epsilon * distance * (normSq coefficient + 1)) + 1 * (epsilon * distance) = _
  ring1

include primitive firstInside secondInside thirdInside firstValue_eq secondValue_eq thirdValue_eq
  error approximation epsilonNonnegative epsilonLe distanceNonnegative firstDistance secondDistance taylor errorLe

/-- Uniform coefficient and Taylor payments bound the actual cached primitive triangle's energy.

The affine contribution uses the original triangle's signed area and the
same coefficient reading. The error is the exact sum of all three retained
product budgets, proportional to the supplied squared diameter.
-/
theorem uniform_primitive_energy_lower :
    coordinateTriangleArea firstPoint secondPoint thirdPoint * normSq coefficient -
        epsilon * distance * (2 * normSq coefficient + 3) ≤
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint firstValue)
        (Polygon.energyPrimitivePoint secondValue) (Polygon.energyPrimitivePoint thirdValue) := by
  have bound := (ofPrimitiveUniform primitive coefficient firstPoint secondPoint thirdPoint
    firstValue secondValue thirdValue firstInside secondInside thirdInside firstValue_eq secondValue_eq
    thirdValue_eq error approximation epsilon distance epsilonNonnegative epsilonLe distanceNonnegative
    firstDistance secondDistance taylor errorLe).affineEnergy_sub_totalBudget_le
  rewrite [ofPrimitiveUniform_totalBudget] at bound
  simpa only [Norm.Basic.normSq_eq_canonical] using bound

/-- A paid coefficient lower bound makes the same retained primitive triangle energy strictly positive.

The original triangle has positive area, and its squared-diameter allowance
is at most four times that area. A tolerance paying one quarter of the
coefficient lower bound controls both cross terms and the mixed error.
-/
theorem uniform_primitive_energy_positive {lower : Fraction.Rational}
    (areaPositive : 0 < coordinateTriangleArea firstPoint secondPoint thirdPoint)
    (distanceLe : distance ≤ 4 * coordinateTriangleArea firstPoint secondPoint thirdPoint)
    (coefficientLower : lower ≤ normSq coefficient)
    (paid : epsilon * (2 * normSq coefficient + 3) < lower / 4) :
    0 < AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint firstValue)
      (Polygon.energyPrimitivePoint secondValue) (Polygon.energyPrimitivePoint thirdValue) := by
  let area := coordinateTriangleArea firstPoint secondPoint thirdPoint
  have factorNonnegative : 0 ≤ 2 * normSq coefficient + 3 := add_nonneg
    (Arithmetic.mul_nonneg_direct (by decide) (Basic.Canonical.normSq_nonneg coefficient)) (by decide)
  have scaled : epsilon * (2 * normSq coefficient + 3) * 4 < lower :=
    (Field.lt_div_iff_pos (by decide)).mp paid
  have totalLess : epsilon * distance * (2 * normSq coefficient + 3) < area * normSq coefficient := by
    calc
      _ = (epsilon * (2 * normSq coefficient + 3)) * distance := by ring1
      _ ≤ (epsilon * (2 * normSq coefficient + 3)) * (4 * area) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct distanceLe
          (Arithmetic.mul_nonneg_direct epsilonNonnegative factorNonnegative)
      _ = area * (epsilon * (2 * normSq coefficient + 3) * 4) := by ring1
      _ < area * lower := Arithmetic.mul_lt_mul_of_pos_left_direct areaPositive scaled
      _ ≤ area * normSq coefficient :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct coefficientLower areaPositive.le
  exact (Arithmetic.sub_pos_direct totalLess).trans_le
    (uniform_primitive_energy_lower primitive coefficient firstPoint secondPoint thirdPoint
      firstValue secondValue thirdValue firstInside secondInside thirdInside firstValue_eq secondValue_eq
      thirdValue_eq error approximation epsilon distance epsilonNonnegative epsilonLe distanceNonnegative
      firstDistance secondDistance taylor errorLe)

end

end TriangleProductBudget

open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Polynomial.Dense.Gaussian in
set_option genInjectivity false in
/-- Cached affine and increment-error scales along one edge of a `PrimitiveTriangleBudget`. -/
structure PrimitiveEdgeBudget {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    {siteCount index count : Nat} {patch : ContinuedNeighborhood polynomial siteCount}
    (basis : PrimitiveBasis patch index count) (origin target : Basic.Canonical) where
  /-- The cached affine magnitude scale along the original edge. -/
  affine : Fraction.Rational
  /-- The affine scale equals the original coefficient scale times its exact edge norm squared. -/
  affine_eq : affine = basis.coefficientScale * normSq (target - origin)
  /-- The cached original increment-error scale along the edge. -/
  error : Fraction.Rational
  /-- The error scale equals the exact original basis increment bound. -/
  error_eq : error = basis.incrementScale origin target

open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Polynomial.Dense.Gaussian in
set_option genInjectivity false in
/-- Cached affine and increment-error budgets for one original primitive-basis triangle.

The record keeps exact equations to both original edge increments, their separate product allowances and the sum of the
three retained product budgets. -/
structure PrimitiveTriangleBudget {polynomial :
  Basic.CanonicalCoefficients.CoefficientPolynomial} {siteCount index count : Nat}
    {patch : ContinuedNeighborhood polynomial siteCount} (basis : PrimitiveBasis patch index count)
    (first second third : Basic.Canonical) where
  /-- The cached affine and increment-error scales along the original first-to-second edge. -/
  firstEdge : PrimitiveEdgeBudget basis first second
  /-- The cached affine and increment-error scales along the original first-to-third edge. -/
  secondEdge : PrimitiveEdgeBudget basis first third
  /-- The three certified product budgets indexed by these exact retained edge scales. -/
  products : TriangleProductBudget firstEdge.affine secondEdge.affine firstEdge.error secondEdge.error
  /-- The cached sum of the retained three product budgets. -/
  total : Fraction.Rational
  /-- The total is exactly the first, second and mixed budget sum. -/
  total_eq : total = products.first + products.second + products.mixed

constructive_injectivity PrimitiveTriangleBudget

namespace PrimitiveTriangleBudget

variable {polynomial : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {siteCount index
  count : Nat}
  {patch : ContinuedNeighborhood polynomial siteCount} {basis : PrimitiveBasis patch index count}
  {first second third : Data.Gaussian.Basic.Canonical}

section
open Purelib.Data.Rat

/-- The cached affine magnitude scale along the original first-to-second edge. -/
abbrev firstAffine (budget : PrimitiveTriangleBudget basis first second third) : Fraction.Rational :=
  budget.firstEdge.affine

/-- The first affine scale equals the original coefficient scale times its exact edge norm squared. -/
theorem firstAffine_eq (budget : PrimitiveTriangleBudget basis first second third) :
    budget.firstAffine = basis.coefficientScale * normSq (second - first) :=
  budget.firstEdge.affine_eq

/-- The cached affine magnitude scale along the original first-to-third edge. -/
abbrev secondAffine (budget : PrimitiveTriangleBudget basis first second third) : Fraction.Rational :=
  budget.secondEdge.affine

/-- The second affine scale equals the original coefficient scale times its exact edge norm squared. -/
theorem secondAffine_eq (budget : PrimitiveTriangleBudget basis first second third) :
    budget.secondAffine = basis.coefficientScale * normSq (third - first) :=
  budget.secondEdge.affine_eq

/-- The cached original first-to-second increment-error scale. -/
abbrev firstError (budget : PrimitiveTriangleBudget basis first second third) : Fraction.Rational :=
  budget.firstEdge.error

/-- The first error scale equals the exact original basis increment bound. -/
theorem firstError_eq (budget : PrimitiveTriangleBudget basis first second third) :
    budget.firstError = basis.incrementScale first second :=
  budget.firstEdge.error_eq

/-- The cached original first-to-third increment-error scale. -/
abbrev secondError (budget : PrimitiveTriangleBudget basis first second third) : Fraction.Rational :=
  budget.secondEdge.error

/-- The second error scale equals the exact original basis increment bound. -/
theorem secondError_eq (budget : PrimitiveTriangleBudget basis first second third) :
    budget.secondError = basis.incrementScale first third :=
  budget.secondEdge.error_eq

end

open Purelib.Data.Gaussian in
open Purelib.Integration.Energy in
/-- The affine primitive increment error is the value difference minus the coefficient times the point difference. -/
public theorem affine_error_eq (coefficient start finish startValue finishValue : Basic.Canonical) :
    AffineTriangle.affinePrimitiveIncrementError coefficient start finish startValue finishValue =
      finishValue - startValue - coefficient * (finish - start) := by
  unfold AffineTriangle.affinePrimitiveIncrementError AffineTriangle.affinePrimitiveIncrement
  ring1

open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
/-- Cache the original primitive basis's two edge bounds and their three product budgets.

The exact first-to-second and first-to-third increments determine separate affine and error scales. The positive
supplied radius is retained through their explicit budget construction. -/
def build (basis : PrimitiveBasis patch index count) (first second third : Basic.Canonical)
    (radius : Fraction.Rational) (positive : 0 < radius) : PrimitiveTriangleBudget basis first second third :=
  let firstAffine := basis.coefficientScale * normSq (second - first)
  let secondAffine := basis.coefficientScale * normSq (third - first)
  let firstError := basis.incrementScale first second
  let secondError := basis.incrementScale first third
  let products := TriangleProductBudget.build
    (Arithmetic.mul_nonneg_direct basis.coefficientScale_nonnegative (normSq_nonneg _))
    (Arithmetic.mul_nonneg_direct basis.coefficientScale_nonnegative (normSq_nonneg _))
    (basis.incrementScale_nonnegative first second) (basis.incrementScale_nonnegative first third) radius positive
  { firstEdge := ⟨firstAffine, rfl, firstError, rfl⟩
    secondEdge := ⟨secondAffine, rfl, secondError, rfl⟩
    products := products
    total := products.first + products.second + products.mixed
    total_eq := rfl }

open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Integration.Energy in
open Purelib.Polynomial in
/-- Certify the original primitive triangle against an explicitly possible retained root reading.

The three points remain inside the same continued patch, and operational coefficient and increment bounds scale the
cached product budgets by the same coefficient squared norm. -/
def certificate (budget : PrimitiveTriangleBudget basis first second third) (coefficients : Coefficients count)
    (firstInside : patch.box.Contains first) (secondInside : patch.box.Contains second) (thirdInside :
      patch.box.Contains third)
    (sample : ContinuedNeighborhood.Point patch first) {root : Basic.Canonical}
    (possible : sample.certificate.value.name.process.Possible (sample.readingState index) root) :
    AffineTriangle.AffineTriangleErrorCertificate ((Geometry.EvaluationLower.coefficientPolynomial coefficients).eval
      first / root)
      first second third (basis.value coefficients first) (basis.value coefficients second) (basis.value coefficients
        third) := by
  have coefficientLe := basis.operational_coefficient_bound coefficients firstInside sample (sample.readingState index)
    possible
  have affineLe (point : Basic.Canonical) :
      normSq (AffineTriangle.affinePrimitiveIncrement ((Geometry.EvaluationLower.coefficientPolynomial
        coefficients).eval first / root) first point) ≤
        coefficientNormSq coefficients * (basis.coefficientScale * normSq (point - first)) := by
    unfold AffineTriangle.affinePrimitiveIncrement
    rw [← mul_sub, normSq_mul]
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct coefficientLe (normSq_nonneg
      _)).trans_eq (by ring1)
  refine budget.products.certificate (coefficientNormSq coefficients) (PrimitiveBasis.coefficientNorm_nonnegative
    coefficients)
    _ first second third _ _ _ ?_ ?_ ?_ ?_
  · rw [budget.firstEdge.affine_eq]; exact affineLe second
  · rw [budget.secondEdge.affine_eq]; exact affineLe third
  · rw [budget.firstEdge.error_eq, affine_error_eq]
    exact basis.operational_increment_bound coefficients firstInside secondInside sample possible
  · rw [budget.secondEdge.error_eq, affine_error_eq]
    exact basis.operational_increment_bound coefficients firstInside thirdInside sample possible

open Purelib.Data.Gaussian in
/-- The retained triangle certificate's total is the coefficient squared norm times its original total budget. -/
theorem certificate_total (budget : PrimitiveTriangleBudget basis first second third) (coefficients : Coefficients
  count)
    (firstInside : patch.box.Contains first) (secondInside : patch.box.Contains second) (thirdInside :
      patch.box.Contains third)
    (sample : ContinuedNeighborhood.Point patch first) {root : Basic.Canonical}
    (possible : sample.certificate.value.name.process.Possible (sample.readingState index) root) :
    (budget.certificate coefficients firstInside secondInside thirdInside sample possible).totalBudget =
      coefficientNormSq coefficients * budget.total := by
  change coefficientNormSq coefficients * budget.products.first + coefficientNormSq coefficients *
    budget.products.second +
    coefficientNormSq coefficients * budget.products.mixed = _
  rw [budget.total_eq]
  ring1

open Purelib.Data.Gaussian in
open Purelib.Integration.Energy in
open Purelib.Polynomial in
/-- The original affine triangle energy minus its homogeneous error budget bounds the primitive triangle energy.

All three points lie in the same continued neighborhood, and the root witness is explicitly possible at the original
sample's retained reading state. -/
theorem energy_lower (budget : PrimitiveTriangleBudget basis first second third) (coefficients : Coefficients count)
    (firstInside : patch.box.Contains first) (secondInside : patch.box.Contains second) (thirdInside :
      patch.box.Contains third)
    (sample : ContinuedNeighborhood.Point patch first) {root : Basic.Canonical}
    (possible : sample.certificate.value.name.process.Possible (sample.readingState index) root) :
    coordinateTriangleArea first second third *
      normSq ((Geometry.EvaluationLower.coefficientPolynomial coefficients).eval first / root) -
        coefficientNormSq coefficients * budget.total ≤
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (basis.value coefficients first))
        (Polygon.energyPrimitivePoint (basis.value coefficients second)) (Polygon.energyPrimitivePoint (basis.value
          coefficients third)) := by
  have bound := (budget.certificate coefficients firstInside secondInside thirdInside sample
    possible).affineEnergy_sub_totalBudget_le
  rw [budget.certificate_total, Norm.Basic.normSq_eq_canonical] at bound
  exact bound

end PrimitiveTriangleBudget

end Purelib.Riemann.Readings.PrimitiveTriangleEnergy
