module

public import Purelib.Geometry.Plane.Point.Vector
public import Purelib.LinearAlgebra.Coordinates2.Invertible
public import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Algebra.Group.Negation
import Purelib.Tactic.Ring

/-!
# Original matrix actions on plane vectors

The supplied two-by-two matrix acts on the original coordinates. Displacements,
determinants and successive actions have exact readback laws. An original
invertible matrix supplies its retained computed inverse, so nonzero vectors
remain nonzero without selecting an inverse map.
-/

public section

namespace Purelib.Geometry.Plane.Point.Vector

open Purelib.Algebra.Field (ExplicitField)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Bounds

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

variable {K : Type*} [ExplicitField K]

/-- Apply the retained original matrix to the two actual vector coordinates. -/
@[expose] def transform (matrix : Matrix2 K) (vector : Point K) : Point K :=
  ⟨matrix.a * vector.x + matrix.b * vector.y, matrix.c * vector.x + matrix.d * vector.y⟩

/-- Every original matrix sends the origin to the origin. -/
theorem transform_zero (matrix : Matrix2 K) : transform matrix ⟨0, 0⟩ = ⟨0, 0⟩ := by
  apply Point.ext <;> unfold transform <;> ring1

/-- The original matrix identity fixes both coordinates. -/
theorem transform_identity (vector : Point K) : transform Matrix2.identity vector = vector := by
  apply Point.ext <;> unfold transform Matrix2.identity <;> ring1

/-- The matrix product gives the same actual vector as first applying the inner matrix and then the outer matrix. -/
theorem transform_mul (outer inner : Matrix2 K) (vector : Point K) :
    transform (Matrix2.mul outer inner) vector = transform outer (transform inner vector) := by
  apply Point.ext <;> unfold transform Matrix2.mul <;> ring1

/-- A matrix action commutes with the original half-turn map. -/
theorem transform_opposite (matrix : Matrix2 K) (vector : Point K) :
    transform matrix (opposite vector) = opposite (transform matrix vector) := by
  apply Point.ext <;> unfold transform opposite <;> ring1

/-- The same original matrix commutes with multiplication of a vector by a retained scalar. -/
theorem transform_scale (matrix : Matrix2 K) (factor : K) (vector : Point K) :
    transform matrix (scale factor vector) = scale factor (transform matrix vector) := by
  apply Point.ext <;> unfold transform scale <;> ring1

/-- The displacement of actual transformed endpoints is the matrix action on their original displacement. -/
theorem transform_displacement (matrix : Matrix2 K) (source target : Point K) :
    displacement (transform matrix source) (transform matrix target) =
      transform matrix (displacement source target) := by
  apply Point.ext <;> unfold transform displacement <;> ring1

/-- Matrix action multiplies the original two-vector determinant by that matrix's signed determinant. -/
theorem transform_determinant (matrix : Matrix2 K) (left right : Point K) :
    positionDeterminant (transform matrix left) (transform matrix right) =
      matrix.determinant * positionDeterminant left right := by
  unfold transform positionDeterminant Matrix2.determinant
  ring1

/-- The retained computed matrix inverse recovers every original vector after its forward action. -/
theorem transform_inverse_after (map : Matrix2.Invertible K) (vector : Point K) :
    transform map.inverse.matrix (transform map.matrix vector) = vector := by
  calc
    _ = transform (Matrix2.mul map.inverse.matrix map.matrix) vector := (transform_mul _ _ vector).symm
    _ = transform Matrix2.identity vector :=
      congrArg (fun matrix => transform matrix vector) map.inverse_mul_matrix
    _ = vector := transform_identity vector

/-- The original matrix recovers every target vector after its retained computed inverse action. -/
theorem transform_after_inverse (map : Matrix2.Invertible K) (vector : Point K) :
    transform map.matrix (transform map.inverse.matrix vector) = vector := by
  calc
    _ = transform (Matrix2.mul map.matrix map.inverse.matrix) vector := (transform_mul _ _ vector).symm
    _ = transform Matrix2.identity vector :=
      congrArg (fun matrix => transform matrix vector) map.mul_inverse_matrix
    _ = vector := transform_identity vector

/-- The action of the retained invertible matrix keeps every original nonzero vector nonzero. -/
theorem transform_nonzero (map : Matrix2.Invertible K) (vector : Point K) (nonzero : vector ≠ ⟨0, 0⟩) :
    transform map.matrix vector ≠ ⟨0, 0⟩ := by
  intro zero
  have recovered := congrArg (transform map.inverse.matrix) zero
  rewrite [transform_inverse_after, transform_zero] at recovered
  exact nonzero recovered

/-- The squared size of an actual transformed vector is bounded by the sum of the retained matrix-entry squares.

The two original row dot products are bounded separately and added. No
invertibility or selected norm representative is required.
-/
theorem transform_normSq_le (matrix : Matrix2 Rational) (vector : Point Rational) :
    (transform matrix vector).x ^ 2 + (transform matrix vector).y ^ 2 ≤
      (matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2) *
        (vector.x ^ 2 + vector.y ^ 2) := by
  have first := Square.dot_sq_le_product_sums matrix.a matrix.b vector.x vector.y
  have second := Square.dot_sq_le_product_sums matrix.c matrix.d vector.x vector.y
  exact (Arithmetic.add_le_add_direct first second).trans_eq (by ring1)

/-- Applying the retained adjugate after a matrix scales the original vector by its signed determinant. -/
theorem transform_adjugate_after (matrix : Matrix2 K) (vector : Point K) :
    transform matrix.adjugate (transform matrix vector) = scale matrix.determinant vector := by
  apply Point.ext <;> dsimp only [transform, Matrix2.adjugate, Matrix2.determinant, scale] <;> ring1

/-- The original determinant and coefficient squares give a lower constraint on the actual matrix image.

The upper bound for the retained adjugate is applied to the same actual
transformed vector. Its exact adjugate readback supplies the determinant
factor without constructing an inverse or selecting a square root.
-/
theorem determinant_normSq_le (matrix : Matrix2 Rational) (vector : Point Rational) :
    matrix.determinant ^ 2 * (vector.x ^ 2 + vector.y ^ 2) ≤
      (matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2) *
        ((transform matrix vector).x ^ 2 + (transform matrix vector).y ^ 2) := by
  have paid := transform_normSq_le matrix.adjugate (transform matrix vector)
  rewrite [transform_adjugate_after] at paid
  change (matrix.determinant * vector.x) ^ 2 + (matrix.determinant * vector.y) ^ 2 ≤
    (matrix.d ^ 2 + (-matrix.b) ^ 2 + (-matrix.c) ^ 2 + matrix.a ^ 2) *
      ((transform matrix vector).x ^ 2 + (transform matrix vector).y ^ 2) at paid
  exact (show matrix.determinant ^ 2 * (vector.x ^ 2 + vector.y ^ 2) =
      (matrix.determinant * vector.x) ^ 2 + (matrix.determinant * vector.y) ^ 2 by ring1).trans_le
    (paid.trans_eq (by ring1))

/-- Genuine coefficient and determinant bounds give a uniform squared floor for the same actual matrix image.

The nonnegative vector floor is paired with a squared determinant bound.
The positive upper bound controls the sum of the retained coefficient squares,
so division yields a paid lower bound without an inverse-bound assumption.
-/
theorem transform_normSq_lower (matrix : Matrix2 Rational) (vector : Point Rational)
    (vectorFloor determinantFloor upper : Rational)
    (vectorFloorNonnegative : 0 ≤ vectorFloor)
    (vectorLower : vectorFloor ≤ vector.x ^ 2 + vector.y ^ 2)
    (determinantLower : determinantFloor ≤ matrix.determinant ^ 2)
    (upperPositive : 0 < upper)
    (coefficientsUpper : matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2 ≤ upper) :
    determinantFloor * vectorFloor / upper ≤
      (transform matrix vector).x ^ 2 + (transform matrix vector).y ^ 2 := by
  have imageNonnegative : 0 ≤ (transform matrix vector).x ^ 2 + (transform matrix vector).y ^ 2 :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct (transform matrix vector).x)
        (Arithmetic.sq_nonneg_direct (transform matrix vector).y))
  have sourcePaid := Arithmetic.mul_le_mul_direct determinantLower vectorLower
    vectorFloorNonnegative (Arithmetic.sq_nonneg_direct matrix.determinant)
  have imagePaid := Arithmetic.mul_le_mul_of_nonneg_right_direct coefficientsUpper imageNonnegative
  exact (Field.div_le_iff_pos upperPositive).mpr
    ((sourcePaid.trans (determinant_normSq_le matrix vector)).trans
      (imagePaid.trans_eq (by ring1)))

/-- Actual noncollinear corner rays determine a strictly positive finite squared chord floor. -/
@[expose] def affineNormSqFloor (left right : Point Rational) : Rational :=
  (left.x * right.y - left.y * right.x) ^ 2 * (1 / 2) /
    (1 + (left.x ^ 2 + right.x ^ 2 + left.y ^ 2 + right.y ^ 2))

/-- The retained affine chord floor reads its original determinant and coordinate squares. -/
theorem affineNormSqFloor_value (left right : Point Rational) :
    affineNormSqFloor left right =
      (left.x * right.y - left.y * right.x) ^ 2 * (1 / 2) /
        (1 + (left.x ^ 2 + right.x ^ 2 + left.y ^ 2 + right.y ^ 2)) := (rfl)

/-- The coefficient-square denominator is positive for the actual original pair of corner rays. -/
private theorem affine_denominator_pos (left right : Point Rational) :
    0 < 1 + (left.x ^ 2 + right.x ^ 2 + left.y ^ 2 + right.y ^ 2) := by
  have nonnegative : 0 ≤ left.x ^ 2 + right.x ^ 2 + left.y ^ 2 + right.y ^ 2 :=
    (show (0 : Rational) = 0 + 0 + 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct
          (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _))
          (Arithmetic.sq_nonneg_direct _)) (Arithmetic.sq_nonneg_direct _))
  exact Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) nonnegative

/-- Noncollinear endpoint rays make the same finite rational chord floor positive. -/
theorem affineNormSqFloor_pos (left right : Point Rational)
    (noncollinear : left.x * right.y - left.y * right.x ≠ 0) : 0 < affineNormSqFloor left right := by
  exact Purelib.Data.Rat.Fraction.Order.Field.div_pos_direct
    (Arithmetic.mul_pos_direct (Arithmetic.exact_rational_sq_pos noncollinear) (by decide))
    (affine_denominator_pos left right)

/-- The original retained determinant and coefficient bounds prove the same actual whole-chord squared floor.

The original matrix has the two actual rays as columns. Its source
weights have squared norm at least one half at every rational time, so
the original finite adjugate bound supplies clearance without an inverse,
compactness or a conservative half-plane check.
-/
theorem affine_normSq_lower (left right : Point Rational) (time : Rational) :
    affineNormSqFloor left right ≤ ((1 - time) * left.x + time * right.x) ^ 2 +
      ((1 - time) * left.y + time * right.y) ^ 2 := by
  let columns : Matrix2 Rational := ⟨left.x, right.x, left.y, right.y⟩
  let weights : Point Rational := ⟨1 - time, time⟩
  have weightsFloor : (1 / 2 : Rational) ≤ weights.x ^ 2 + weights.y ^ 2 := by
    have nonnegative := Arithmetic.sq_nonneg_direct (2 * time - 1)
    have larger : (1 : Rational) ≤ 1 + (2 * time - 1) ^ 2 := le_add_of_nonneg_right nonnegative
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := 2) _ (by decide)
    exact (by decide : (1 / 2 : Rational) * 2 = 1).trans_le
      (larger.trans_eq (by dsimp only [weights]; ring1))
  have coefficients : columns.a ^ 2 + columns.b ^ 2 + columns.c ^ 2 + columns.d ^ 2 ≤
      1 + (left.x ^ 2 + right.x ^ 2 + left.y ^ 2 + right.y ^ 2) :=
    le_add_of_nonneg_left (by decide : (0 : Rational) ≤ 1)
  have determinant : columns.determinant = left.x * right.y - left.y * right.x := by
    dsimp only [columns, Matrix2.determinant]
    ring1
  have determinantLower : (left.x * right.y - left.y * right.x) ^ 2 ≤ columns.determinant ^ 2 :=
    (congrArg (fun value : Rational => value ^ 2) determinant).symm.le
  have paid := transform_normSq_lower columns weights (1 / 2)
    ((left.x * right.y - left.y * right.x) ^ 2)
    (1 + (left.x ^ 2 + right.x ^ 2 + left.y ^ 2 + right.y ^ 2))
    (by decide) weightsFloor determinantLower (affine_denominator_pos left right) coefficients
  exact paid.trans_eq (by dsimp only [Point.Vector.transform, columns, weights]; ring1)

/-- Construct a matrix from two actual image columns and the supplied original basis inverse.

The basis and exact inverse-constructor equation retain the original ray
coordinates. The executable operation reads the supplied inverse matrix;
no basis, inverse or downstream path is reconstructed.
-/
def mapOfImages (basis inverse : Matrix2.Invertible K) (_original : inverse = basis.inverse)
    (leftImage rightImage : Point K) : Matrix2 K :=
  Matrix2.mul ⟨leftImage.x, rightImage.x, leftImage.y, rightImage.y⟩ inverse.matrix

/-- The supplied inverse gives the prescribed image of the same original first basis column. -/
theorem mapOfImages_left (basis inverse : Matrix2.Invertible K) (original : inverse = basis.inverse)
    (leftImage rightImage : Point K) :
    transform (mapOfImages basis inverse original leftImage rightImage)
      ⟨basis.matrix.a, basis.matrix.c⟩ = leftImage := by
  have column : (⟨basis.matrix.a, basis.matrix.c⟩ : Point K) =
      transform basis.matrix (⟨1, 0⟩ : Point K) := by
    apply Point.ext <;> dsimp only [transform] <;> ring1
  have recovered : transform inverse.matrix (⟨basis.matrix.a, basis.matrix.c⟩ : Point K) =
      (⟨1, 0⟩ : Point K) := by
    rewrite [original, column]
    exact transform_inverse_after basis _
  exact (transform_mul _ _ _).trans ((congrArg
    (transform (⟨leftImage.x, rightImage.x, leftImage.y, rightImage.y⟩ : Matrix2 K)) recovered).trans (by
      apply Point.ext <;> dsimp only [transform] <;> ring1))

/-- The supplied inverse gives the prescribed image of the same original second basis column. -/
theorem mapOfImages_right (basis inverse : Matrix2.Invertible K) (original : inverse = basis.inverse)
    (leftImage rightImage : Point K) :
    transform (mapOfImages basis inverse original leftImage rightImage)
      ⟨basis.matrix.b, basis.matrix.d⟩ = rightImage := by
  have column : (⟨basis.matrix.b, basis.matrix.d⟩ : Point K) =
      transform basis.matrix (⟨0, 1⟩ : Point K) := by
    apply Point.ext <;> dsimp only [transform] <;> ring1
  have recovered : transform inverse.matrix (⟨basis.matrix.b, basis.matrix.d⟩ : Point K) =
      (⟨0, 1⟩ : Point K) := by
    rewrite [original, column]
    exact transform_inverse_after basis _
  exact (transform_mul _ _ _).trans ((congrArg
    (transform (⟨leftImage.x, rightImage.x, leftImage.y, rightImage.y⟩ : Matrix2 K)) recovered).trans (by
      apply Point.ext <;> dsimp only [transform] <;> ring1))

/-- Actual two-ray action equations recover the complete same original matrix.

Both columns belong to the supplied original invertible basis, and its
retained inverse remains the executable operand. Equality concerns all
four matrix entries rather than projected path or phase readings.
-/
theorem mapOfImages_original (basis inverse : Matrix2.Invertible K) (original : inverse = basis.inverse)
    (leftImage rightImage : Point K) (matrix : Matrix2 K)
    (left : transform matrix ⟨basis.matrix.a, basis.matrix.c⟩ = leftImage)
    (right : transform matrix ⟨basis.matrix.b, basis.matrix.d⟩ = rightImage) :
    mapOfImages basis inverse original leftImage rightImage = matrix := by
  have product : Matrix2.mul matrix basis.matrix =
      (⟨leftImage.x, rightImage.x, leftImage.y, rightImage.y⟩ : Matrix2 K) := by
    have first := congrArg Point.x left
    have second := congrArg Point.x right
    have third := congrArg Point.y left
    have fourth := congrArg Point.y right
    exact Matrix2.ext first second third fourth
  dsimp only [mapOfImages]
  rewrite [← product, original]
  exact (Matrix2.mul_assoc matrix basis.matrix basis.inverse.matrix).trans
    ((congrArg (Matrix2.mul matrix) basis.mul_inverse_matrix).trans (Matrix2.mul_identity matrix))

/-- The actual two-column matrix has the original signed determinant of its supplied rays. -/
theorem columns_determinant (left right : Point K) :
    (⟨left.x, right.x, left.y, right.y⟩ : Matrix2 K).determinant = positionDeterminant left right := by
  rfl

/-- The same noncollinear original rays certify their displayed column matrix as invertible. -/
theorem columns_nonzero (left right : Point K) (noncollinear : positionDeterminant left right ≠ 0) :
    (⟨left.x, right.x, left.y, right.y⟩ : Matrix2 K).determinant ≠ 0 :=
  fun zero => noncollinear ((columns_determinant left right).symm.trans zero)

/-- Construct the original invertible matrix of two supplied noncollinear ray columns.

The two original points remain the actual entries. This construction
certifies those columns without normalizing either ray or constructing
an inverse; any retained inverse is supplied separately downstream.
-/
def columns (left right : Point K) (noncollinear : positionDeterminant left right ≠ 0) :
    Matrix2.Invertible K :=
  ⟨⟨left.x, right.x, left.y, right.y⟩, columns_nonzero left right noncollinear⟩

/-- The whole invertible record is exactly the original displayed columns and their named determinant certificate. -/
theorem columns_original (left right : Point K) (noncollinear : positionDeterminant left right ≠ 0) :
    columns left right noncollinear =
      (⟨⟨left.x, right.x, left.y, right.y⟩, columns_nonzero left right noncollinear⟩ : Matrix2.Invertible K) := by
  dsimp only [columns]

/-- Reading the supplied original column matrix returns those same four coordinates. -/
theorem columns_matrix (left right : Point K) (noncollinear : positionDeterminant left right ≠ 0) :
    (columns left right noncollinear).matrix = ⟨left.x, right.x, left.y, right.y⟩ :=
  congrArg Matrix2.Invertible.matrix (columns_original left right noncollinear)

end Purelib.Geometry.Plane.Point.Vector

public section

namespace Purelib.Geometry.Plane.Point.Vector

open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

/-- Positive diagonal floors and a mixed-entry bound give a finite floor for the same triangular matrix image.

The original matrix and vector remain operands. Only the actual zero
lower-left entry, two positive diagonal floors and a squared mixed-entry
ceiling are needed; no upper bound on either diagonal or inverse matrix is
supplied. The original vector floor pays the displayed rational bound.
-/
theorem triangular_normSq_lower (matrix : Matrix2 Rational) (vector : Point Rational)
    (lowerA lowerD ceiling vectorFloor : Rational) (positiveA : 0 < lowerA) (positiveD : 0 < lowerD)
    (ceilingNonnegative : 0 ≤ ceiling) (triangular : matrix.c = 0)
    (firstLower : lowerA ≤ matrix.a) (lastLower : lowerD ≤ matrix.d) (mixedBound : matrix.b ^ 2 ≤ ceiling)
    (vectorLower : vectorFloor ≤ vector.x ^ 2 + vector.y ^ 2) :
    lowerA ^ 2 * lowerD ^ 2 * vectorFloor / (2 * lowerD ^ 2 + 2 * ceiling + lowerA ^ 2) ≤
      (transform matrix vector).x ^ 2 + (transform matrix vector).y ^ 2 := by
  let x := vector.x
  let y := vector.y
  let first := matrix.a * x + matrix.b * y
  let last := matrix.d * y
  have aSquareLower := Arithmetic.pow_le_pow_direct positiveA.le firstLower 2
  have dSquareLower := Arithmetic.pow_le_pow_direct positiveD.le lastLower 2
  have xSquare := Arithmetic.sq_nonneg_direct x
  have ySquare := Arithmetic.sq_nonneg_direct y
  have firstSquare := Arithmetic.sq_nonneg_direct first
  have lastSquare := Arithmetic.sq_nonneg_direct last
  have lowerASquare := Arithmetic.sq_nonneg_direct lowerA
  have lowerDSquare := Arithmetic.sq_nonneg_direct lowerD
  have twiceNonnegative : (0 : Rational) ≤ 2 := by decide
  have firstComponent : lowerA ^ 2 * x ^ 2 ≤ 2 * first ^ 2 + 2 * ceiling * y ^ 2 := by
    have diagonalPaid := Arithmetic.mul_le_mul_of_nonneg_right_direct aSquareLower xSquare
    have mixedPaid : 2 * matrix.b ^ 2 * y ^ 2 ≤ 2 * ceiling * y ^ 2 :=
      (show 2 * matrix.b ^ 2 * y ^ 2 = matrix.b ^ 2 * (2 * y ^ 2) by ring1).trans_le
        ((Arithmetic.mul_le_mul_of_nonneg_right_direct mixedBound
          (Arithmetic.mul_nonneg_direct twiceNonnegative ySquare)).trans_eq (by ring1))
    have cancellation : (matrix.a * x) ^ 2 ≤ 2 * first ^ 2 + 2 * matrix.b ^ 2 * y ^ 2 :=
      Arithmetic.le_of_sub_nonneg_direct
        ((Arithmetic.sq_nonneg_direct (matrix.a * x + 2 * matrix.b * y)).trans_eq
          (by dsimp only [first]; ring1))
    exact ((diagonalPaid.trans_eq (by ring1)).trans cancellation).trans
      (Arithmetic.add_le_add_direct (Basic.le_refl (2 * first ^ 2)) mixedPaid)
  have lastComponent : lowerD ^ 2 * y ^ 2 ≤ last ^ 2 :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct dSquareLower ySquare).trans_eq (by dsimp only [last]; ring1)
  have firstPaid : lowerA ^ 2 * lowerD ^ 2 * x ^ 2 ≤
      2 * lowerD ^ 2 * first ^ 2 + 2 * ceiling * last ^ 2 := by
    have sourcePaid := Arithmetic.mul_le_mul_of_nonneg_left_direct firstComponent lowerDSquare
    have targetPaid := Arithmetic.mul_le_mul_of_nonneg_left_direct lastComponent
      (Arithmetic.mul_nonneg_direct twiceNonnegative ceilingNonnegative)
    exact ((show lowerA ^ 2 * lowerD ^ 2 * x ^ 2 = lowerD ^ 2 * (lowerA ^ 2 * x ^ 2) by ring1).trans_le
      sourcePaid).trans
        ((show lowerD ^ 2 * (2 * first ^ 2 + 2 * ceiling * y ^ 2) =
            2 * lowerD ^ 2 * first ^ 2 + 2 * ceiling * (lowerD ^ 2 * y ^ 2) by ring1).trans_le
          (Arithmetic.add_le_add_direct (Basic.le_refl (2 * lowerD ^ 2 * first ^ 2)) targetPaid))
  have lastPaid := Arithmetic.mul_le_mul_of_nonneg_left_direct lastComponent lowerASquare
  have weighted : lowerA ^ 2 * lowerD ^ 2 * (x ^ 2 + y ^ 2) ≤
      2 * lowerD ^ 2 * first ^ 2 + (2 * ceiling + lowerA ^ 2) * last ^ 2 :=
    (show lowerA ^ 2 * lowerD ^ 2 * (x ^ 2 + y ^ 2) =
      lowerA ^ 2 * lowerD ^ 2 * x ^ 2 + lowerA ^ 2 * (lowerD ^ 2 * y ^ 2) by ring1).trans_le
        ((Arithmetic.add_le_add_direct firstPaid lastPaid).trans_eq (by ring1))
  have remaining : 0 ≤ (2 * ceiling + lowerA ^ 2) * first ^ 2 + 2 * lowerD ^ 2 * last ^ 2 :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.mul_nonneg_direct
          ((show (0 : Rational) = 0 + 0 by ring1).trans_le
            (Arithmetic.add_le_add_direct
              (Arithmetic.mul_nonneg_direct twiceNonnegative ceilingNonnegative) lowerASquare)) firstSquare)
        (Arithmetic.mul_nonneg_direct
          (Arithmetic.mul_nonneg_direct twiceNonnegative lowerDSquare) lastSquare))
  have enlarged : 2 * lowerD ^ 2 * first ^ 2 + (2 * ceiling + lowerA ^ 2) * last ^ 2 ≤
      (2 * lowerD ^ 2 + 2 * ceiling + lowerA ^ 2) * (first ^ 2 + last ^ 2) :=
    (show 2 * lowerD ^ 2 * first ^ 2 + (2 * ceiling + lowerA ^ 2) * last ^ 2 =
      (2 * lowerD ^ 2 * first ^ 2 + (2 * ceiling + lowerA ^ 2) * last ^ 2) + 0 by ring1).trans_le
        ((Arithmetic.add_le_add_direct
          (Basic.le_refl (2 * lowerD ^ 2 * first ^ 2 + (2 * ceiling + lowerA ^ 2) * last ^ 2)) remaining).trans_eq
            (by ring1))
  have denominatorPositive : 0 < 2 * lowerD ^ 2 + 2 * ceiling + lowerA ^ 2 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct
      ((show (0 : Rational) = 0 + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct twiceNonnegative lowerDSquare)
          (Arithmetic.mul_nonneg_direct twiceNonnegative ceilingNonnegative)))
      (Arithmetic.exact_rational_sq_pos positiveA.ne')
  apply (Field.div_le_iff_pos denominatorPositive).mpr
  have floorPaid := Arithmetic.mul_le_mul_of_nonneg_left_direct vectorLower
    (Arithmetic.mul_nonneg_direct lowerASquare lowerDSquare)
  have actual := (floorPaid.trans weighted).trans enlarged
  change lowerA ^ 2 * lowerD ^ 2 * vectorFloor ≤
    ((matrix.a * vector.x + matrix.b * vector.y) ^ 2 +
      (matrix.c * vector.x + matrix.d * vector.y) ^ 2) * (2 * lowerD ^ 2 + 2 * ceiling + lowerA ^ 2)
  rewrite [triangular]
  exact actual.trans_eq (by dsimp only [first, last, x, y, transform]; ring1)

end Purelib.Geometry.Plane.Point.Vector

end
