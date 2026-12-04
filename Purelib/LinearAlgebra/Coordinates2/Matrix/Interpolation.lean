module

public import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.Vector.Pivot
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction.Field

/-!
# Quantitative identity interpolation of retained plane matrices

The same four supplied matrix entries determine the affine interpolation.
Positive diagonal floors with a nonpositive off-diagonal product, an
actual nonzero fixed ray, or two independent rays with positive scaling
factors derive genuine determinant floors. A finite coefficient bound
then gives a uniform lower bound for each retained image vector.
-/

public section

namespace Purelib.LinearAlgebra.Coordinates2.Matrix

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point

/-- Interpolate from the original identity to the same supplied matrix with the original matrix operations. -/
@[expose] def identityInterpolation (matrix : Matrix Rational) (time : Rational) : Matrix Rational :=
  add (scalarScale (1 - time) identity) (scalarScale time matrix)

/-- The original interpolation starts at the identity. -/
theorem identityInterpolation_zero (matrix : Matrix Rational) : identityInterpolation matrix 0 = identity := by
  apply Matrix.ext <;> dsimp only [identityInterpolation, add, scalarScale, identity] <;> ring1

/-- The original interpolation ends at the same retained matrix. -/
theorem identityInterpolation_one (matrix : Matrix Rational) : identityInterpolation matrix 1 = matrix := by
  apply Matrix.ext <;> dsimp only [identityInterpolation, add, scalarScale, identity] <;> ring1

/-- The retained matrix's actual distance from identity bounds every interpolated vector displacement.

The squared-entry budget concerns the same supplied matrix. The actual
unit interpolation parameter has square at most one, so the original
row-dot-product estimate pays the complete vector displacement.
-/
theorem identityInterpolation_displacement_sq_le (matrix : Matrix Rational) (vector : Point Rational)
    (time budget : Rational) (inside : 0 ≤ time ∧ time ≤ 1)
    (bounded : (matrix.a - 1) ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + (matrix.d - 1) ^ 2 ≤ budget) :
    ((Vector.transform (identityInterpolation matrix time) vector).x - vector.x) ^ 2 +
      ((Vector.transform (identityInterpolation matrix time) vector).y - vector.y) ^ 2 ≤
        budget * (vector.x ^ 2 + vector.y ^ 2) := by
  let difference : Matrix Rational := ⟨matrix.a - 1, matrix.b, matrix.c, matrix.d - 1⟩
  have paid := Vector.transform_normSq_le difference vector
  have nonnegative : 0 ≤ vector.x ^ 2 + vector.y ^ 2 :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _))
  have coefficients := Arithmetic.mul_le_mul_of_nonneg_right_direct bounded nonnegative
  have scaleSquare : time ^ 2 ≤ (1 : Rational) :=
    ((show time ^ 2 = time * time by ring1).trans_le
      (Arithmetic.mul_le_mul_direct inside.2 inside.2 inside.1 (by decide))).trans_eq (by decide)
  have actualNonnegative : 0 ≤ (Vector.transform difference vector).x ^ 2 +
      (Vector.transform difference vector).y ^ 2 :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _))
  have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct scaleSquare actualNonnegative
  exact (show _ = time ^ 2 * ((Vector.transform difference vector).x ^ 2 +
      (Vector.transform difference vector).y ^ 2) by
    dsimp only [Vector.transform, identityInterpolation, add, scalarScale, identity, difference]
    ring1).trans_le ((scaled.trans_eq (one_mul _)).trans (paid.trans coefficients))

/-- A strict squared-entry budget gives a true quarter-size displacement for the same nonzero vector.

The original vector's positive squared size and the actual unit parameter
turn the uniform coefficient bound into a strict geometric displacement.
The matrix, vector and interpolation remain unchanged.
-/
theorem identityInterpolation_displacement_sq_lt (matrix : Matrix Rational) (vector : Point Rational)
    (time budget : Rational) (inside : 0 ≤ time ∧ time ≤ 1)
    (positive : 0 < vector.x ^ 2 + vector.y ^ 2)
    (bounded : (matrix.a - 1) ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + (matrix.d - 1) ^ 2 ≤ budget)
    (small : budget < 1 / 4) :
    ((Vector.transform (identityInterpolation matrix time) vector).x - vector.x) ^ 2 +
      ((Vector.transform (identityInterpolation matrix time) vector).y - vector.y) ^ 2 <
        (vector.x ^ 2 + vector.y ^ 2) / 4 := by
  have paid := identityInterpolation_displacement_sq_le matrix vector time budget inside bounded
  have strict := Arithmetic.mul_lt_mul_of_pos_right_direct small positive
  have fraction : (1 / 4 : Rational) * (vector.x ^ 2 + vector.y ^ 2) =
      (vector.x ^ 2 + vector.y ^ 2) / 4 := by
    change (1 / 4 : Rational) * (vector.x ^ 2 + vector.y ^ 2) =
      (vector.x ^ 2 + vector.y ^ 2) * (4 : Rational)⁻¹
    exact (mul_comm _ _).trans (congrArg (fun coefficient : Rational =>
      (vector.x ^ 2 + vector.y ^ 2) * coefficient) (by decide : (1 / 4 : Rational) = (4 : Rational)⁻¹))
  exact paid.trans_lt (strict.trans_eq fraction)

/-- A true quarter displacement budget preserves a quarter of the same original vector's squared size.

The original matrix and vector remain the inputs. The bound is uniform
throughout the unit interpolation; no selected norm representative,
pointwise-invertibility promotion or path-turn relation is required.
-/
theorem identityInterpolation_normSq_quarter (matrix : Matrix Rational) (vector : Point Rational)
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1)
    (bounded : (matrix.a - 1) ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + (matrix.d - 1) ^ 2 ≤ 1 / 4) :
    (vector.x ^ 2 + vector.y ^ 2) / 4 ≤
      (Vector.transform (identityInterpolation matrix time) vector).x ^ 2 +
        (Vector.transform (identityInterpolation matrix time) vector).y ^ 2 := by
  have near := identityInterpolation_displacement_sq_le matrix vector time (1 / 4) inside bounded
  have fraction : (1 / 4 : Rational) * (vector.x ^ 2 + vector.y ^ 2) =
      (vector.x ^ 2 + vector.y ^ 2) / 4 := by
    change (1 / 4 : Rational) * (vector.x ^ 2 + vector.y ^ 2) =
      (vector.x ^ 2 + vector.y ^ 2) * (4 : Rational)⁻¹
    exact (mul_comm _ _).trans (congrArg (fun coefficient : Rational =>
      (vector.x ^ 2 + vector.y ^ 2) * coefficient) (by decide : (1 / 4 : Rational) = (4 : Rational)⁻¹))
  exact Vector.Pivot.normSq_lower_of_displacement vector
    (Vector.transform (identityInterpolation matrix time) vector) (vector.x ^ 2 + vector.y ^ 2)
    (Basic.le_refl _) (near.trans_eq fraction)

/-- Genuine endpoint floors bound the same convex scalar diagonal throughout its unit interval. -/
private theorem diagonal_lower (value lower time : Rational) (belowOne : lower ≤ 1) (belowValue : lower ≤ value)
    (inside : 0 ≤ time ∧ time ≤ 1) : lower ≤ (1 - time) + time * value := by
  have complement := Arithmetic.sub_nonneg_direct inside.2
  have first := Arithmetic.mul_le_mul_of_nonneg_left_direct belowOne complement
  have second := Arithmetic.mul_le_mul_of_nonneg_left_direct belowValue inside.1
  exact (show lower = (1 - time) * lower + time * lower by ring1).trans_le
    ((Arithmetic.add_le_add_direct first second).trans_eq (by ring1))

/-- A triangular identity interpolation needs bounds only on the mixed entry and diagonal floors.

The same nonzero vector is transformed at every unit interpolation tag.
Both diagonal floors remain valid along the original segment, and the
mixed entry's square remains below its original ceiling.
-/
theorem identityInterpolation_triangular_normSq_lower (matrix : Matrix Rational) (vector : Point Rational)
    (time lowerA lowerD mixedSquared vectorFloor : Rational) (inside : 0 ≤ time ∧ time ≤ 1)
    (positiveA : 0 < lowerA) (positiveD : 0 < lowerD) (identityA : lowerA ≤ 1) (identityD : lowerD ≤ 1)
    (diagonalA : lowerA ≤ matrix.a) (diagonalD : lowerD ≤ matrix.d)
    (triangular : matrix.c = 0) (mixedBound : matrix.b ^ 2 ≤ mixedSquared)
    (native : vectorFloor ≤ vector.x ^ 2 + vector.y ^ 2) :
    let direction := Vector.transform (identityInterpolation matrix time) vector
    lowerA ^ 2 * lowerD ^ 2 * vectorFloor / (2 * lowerD ^ 2 + 2 * mixedSquared + lowerA ^ 2) ≤
      direction.x ^ 2 + direction.y ^ 2 := by
  let blended := identityInterpolation matrix time
  have a : lowerA ≤ blended.a := (diagonal_lower matrix.a lowerA time identityA diagonalA inside).trans_eq (by
    dsimp only [blended, identityInterpolation, add, scalarScale, identity]; ring1)
  have d : lowerD ≤ blended.d := (diagonal_lower matrix.d lowerD time identityD diagonalD inside).trans_eq (by
    dsimp only [blended, identityInterpolation, add, scalarScale, identity]; ring1)
  have c : blended.c = 0 := by
    dsimp only [blended, identityInterpolation, add, scalarScale, identity]
    rw [triangular]
    ring1
  have b : blended.b = time * matrix.b := by
    dsimp only [blended, identityInterpolation, add, scalarScale, identity]
    ring1
  have square := (Arithmetic.pow_le_pow_direct inside.1 inside.2 2).trans_eq (by decide : (1 : Rational) ^ 2 = 1)
  have blendedMixed : blended.b ^ 2 ≤ mixedSquared := by
    rw [b, show (time * matrix.b) ^ 2 = time ^ 2 * matrix.b ^ 2 by ring1]
    exact ((Arithmetic.mul_le_mul_of_nonneg_right_direct square (Arithmetic.sq_nonneg_direct _)).trans_eq
      (one_mul _)).trans mixedBound
  exact Vector.triangular_normSq_lower blended vector lowerA lowerD mixedSquared vectorFloor positiveA positiveD
    ((Arithmetic.sq_nonneg_direct _).trans mixedBound) c a d blendedMixed native

/-- Positive diagonal floors and the actual off-diagonal sign bound the full interpolated determinant.

The same supplied matrix is retained. The diagonal bounds hold against both
the identity and original diagonal; no pointwise invertibility is promoted
to a uniform bound without these quantitative hypotheses.
-/
theorem identityInterpolation_determinant_lower (matrix : Matrix Rational) (time lowerA lowerD : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) (nonnegativeA : 0 ≤ lowerA) (nonnegativeD : 0 ≤ lowerD)
    (identityA : lowerA ≤ 1) (identityD : lowerD ≤ 1)
    (diagonalA : lowerA ≤ matrix.a) (diagonalD : lowerD ≤ matrix.d)
    (offDiagonal : matrix.b * matrix.c ≤ 0) :
    lowerA * lowerD ≤ (identityInterpolation matrix time).determinant := by
  have first := diagonal_lower matrix.a lowerA time identityA diagonalA inside
  have last := diagonal_lower matrix.d lowerD time identityD diagonalD inside
  have diagonals := Arithmetic.mul_le_mul_direct first last nonnegativeD (nonnegativeA.trans first)
  have crossed := Arithmetic.mul_le_mul_of_nonneg_left_direct offDiagonal (Arithmetic.sq_nonneg_direct time)
  have nonpositive : time ^ 2 * (matrix.b * matrix.c) ≤ 0 := crossed.trans_eq (mul_zero _)
  have correction := Arithmetic.sub_nonneg_direct nonpositive
  exact diagonals.trans ((le_add_of_nonneg_right correction).trans_eq (by
    dsimp only [identityInterpolation, add, scalarScale, identity, determinant]
    ring1))

/-- A true squared-entry bound controls the same interpolation throughout its actual unit interval.

The scalar convex-square remainder is nonnegative. Both occurrences of
the original matrix use its retained entries; no matrix or vector norm
representative, inverse or square root is chosen.
-/
theorem identityInterpolation_coefficients_le (matrix : Matrix Rational) (time upper : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1)
    (bounded : matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2 ≤ upper) :
    let retained := identityInterpolation matrix time
    retained.a ^ 2 + retained.b ^ 2 + retained.c ^ 2 + retained.d ^ 2 ≤ 2 + upper := by
  let total := matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2
  have totalNonnegative : 0 ≤ total :=
    (show (0 : Rational) = 0 + 0 + 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct
          (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct matrix.a)
            (Arithmetic.sq_nonneg_direct matrix.b)) (Arithmetic.sq_nonneg_direct matrix.c))
        (Arithmetic.sq_nonneg_direct matrix.d))
  have upperNonnegative : 0 ≤ upper := totalNonnegative.trans bounded
  have complement := Arithmetic.sub_nonneg_direct inside.2
  have defect : 0 ≤ (matrix.a - 1) ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + (matrix.d - 1) ^ 2 :=
    (show (0 : Rational) = 0 + 0 + 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct
          (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct (matrix.a - 1))
            (Arithmetic.sq_nonneg_direct matrix.b)) (Arithmetic.sq_nonneg_direct matrix.c))
        (Arithmetic.sq_nonneg_direct (matrix.d - 1)))
  have paid := Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct inside.1 complement) defect
  have convex :
      let retained := identityInterpolation matrix time
      retained.a ^ 2 + retained.b ^ 2 + retained.c ^ 2 + retained.d ^ 2 ≤ (1 - time) * 2 + time * total :=
    (le_add_of_nonneg_right paid).trans_eq (by
      dsimp only [identityInterpolation, add, scalarScale, identity, total]
      ring1)
  have remaining : 1 - time ≤ (1 : Rational) :=
    (Arithmetic.sub_le_sub_left_direct inside.1 1).trans_eq (by ring1)
  have first := (Arithmetic.mul_le_mul_of_nonneg_right_direct remaining (by decide : (0 : Rational) ≤ 2)).trans_eq
    (one_mul _)
  have last := (Arithmetic.mul_le_mul_of_nonneg_left_direct bounded inside.1).trans
    ((Arithmetic.mul_le_mul_of_nonneg_right_direct inside.2 upperNonnegative).trans_eq (one_mul _))
  exact convex.trans (Arithmetic.add_le_add_direct first last)

/-- True retained diagonal, coefficient and vector floors give a uniform image floor for the identity interpolation.

The actual adjugate estimate applies to the same interpolated matrix and
supplied vector. The denominator is strictly positive from the true
squared-entry bound. No desired path, scan or filling equality is assumed.
-/
theorem identityInterpolation_normSq_lower (matrix : Matrix Rational) (vector : Point Rational)
    (time lowerA lowerD vectorFloor upper : Rational) (inside : 0 ≤ time ∧ time ≤ 1)
    (nonnegativeA : 0 ≤ lowerA) (nonnegativeD : 0 ≤ lowerD)
    (identityA : lowerA ≤ 1) (identityD : lowerD ≤ 1)
    (diagonalA : lowerA ≤ matrix.a) (diagonalD : lowerD ≤ matrix.d)
    (offDiagonal : matrix.b * matrix.c ≤ 0) (vectorNonnegative : 0 ≤ vectorFloor)
    (vectorLower : vectorFloor ≤ vector.x ^ 2 + vector.y ^ 2)
    (bounded : matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2 ≤ upper) :
    (lowerA * lowerD) ^ 2 * vectorFloor / (2 + upper) ≤
      (Vector.transform (identityInterpolation matrix time) vector).x ^ 2 +
        (Vector.transform (identityInterpolation matrix time) vector).y ^ 2 := by
  have determinantLower := identityInterpolation_determinant_lower matrix time lowerA lowerD inside
    nonnegativeA nonnegativeD identityA identityD diagonalA diagonalD offDiagonal
  have nonnegative := Arithmetic.mul_nonneg_direct nonnegativeA nonnegativeD
  have squared := Arithmetic.pow_le_pow_direct nonnegative determinantLower 2
  have coefficients := identityInterpolation_coefficients_le matrix time upper inside bounded
  have originalNonnegative : 0 ≤ matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2 :=
    (show (0 : Rational) = 0 + 0 + 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct
          (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct matrix.a)
            (Arithmetic.sq_nonneg_direct matrix.b)) (Arithmetic.sq_nonneg_direct matrix.c))
        (Arithmetic.sq_nonneg_direct matrix.d))
  have denominator := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 2)
    (originalNonnegative.trans bounded)
  exact Vector.transform_normSq_lower (identityInterpolation matrix time) vector vectorFloor
    ((lowerA * lowerD) ^ 2) (2 + upper) vectorNonnegative vectorLower squared denominator coefficients

/-- A retained nonzero fixed vector makes the same matrix's difference from identity singular.

The supplied vector remains the actual fixed ray. Positive squared size
excludes the zero vector without selecting a nonzero coordinate.
-/
theorem determinant_sub_identity_eq_zero_of_fixed (matrix : Matrix Rational) (vector : Point Rational)
    (positive : 0 < vector.x ^ 2 + vector.y ^ 2) (fixed : Vector.transform matrix vector = vector) :
    (add matrix (scalarScale (-1) identity)).determinant = 0 := by
  have horizontal := congrArg Point.x fixed
  have vertical := congrArg Point.y fixed
  change matrix.a * vector.x + matrix.b * vector.y = vector.x at horizontal
  change matrix.c * vector.x + matrix.d * vector.y = vector.y at vertical
  let difference := (matrix.a - 1) * (matrix.d - 1) - matrix.b * matrix.c
  have first : difference * vector.x = 0 := by
    calc
      difference * vector.x = (matrix.d - 1) * (matrix.a * vector.x + matrix.b * vector.y - vector.x) -
          matrix.b * (matrix.c * vector.x + matrix.d * vector.y - vector.y) := by dsimp only [difference]; ring1
      _ = 0 := by rewrite [horizontal, vertical]; ring1
  have last : difference * vector.y = 0 := by
    calc
      difference * vector.y = (matrix.a - 1) * (matrix.c * vector.x + matrix.d * vector.y - vector.y) -
          matrix.c * (matrix.a * vector.x + matrix.b * vector.y - vector.x) := by dsimp only [difference]; ring1
      _ = 0 := by rewrite [horizontal, vertical]; ring1
  have zero : difference = 0 := by
    apply Purelib.Data.Rat.Fraction.Field.mul_right_cancel_of_ne positive.ne'
    calc
      difference * (vector.x ^ 2 + vector.y ^ 2) =
          (difference * vector.x) * vector.x + (difference * vector.y) * vector.y := by ring1
      _ = 0 * (vector.x ^ 2 + vector.y ^ 2) := by rewrite [first, last]; ring1
  exact (show (add matrix (scalarScale (-1) identity)).determinant = difference by
    dsimp only [determinant, add, scalarScale, identity, difference]
    ring1).trans zero

/-- The same retained fixed vector remains fixed throughout the original identity interpolation. -/
theorem identityInterpolation_fixed (matrix : Matrix Rational) (vector : Point Rational) (time : Rational)
    (fixed : Vector.transform matrix vector = vector) :
    Vector.transform (identityInterpolation matrix time) vector = vector := by
  have horizontal := congrArg Point.x fixed
  have vertical := congrArg Point.y fixed
  change matrix.a * vector.x + matrix.b * vector.y = vector.x at horizontal
  change matrix.c * vector.x + matrix.d * vector.y = vector.y at vertical
  apply Point.ext
  · exact (show (Vector.transform (identityInterpolation matrix time) vector).x =
        (1 - time) * vector.x + time * (matrix.a * vector.x + matrix.b * vector.y) by
      dsimp only [Vector.transform, identityInterpolation, add, scalarScale, identity]
      ring1).trans (by rewrite [horizontal]; ring1)
  · exact (show (Vector.transform (identityInterpolation matrix time) vector).y =
        (1 - time) * vector.y + time * (matrix.c * vector.x + matrix.d * vector.y) by
      dsimp only [Vector.transform, identityInterpolation, add, scalarScale, identity]
      ring1).trans (by rewrite [vertical]; ring1)

/-- A genuine nonzero fixed ray reduces the full determinant interpolation to its two endpoint determinants. -/
theorem identityInterpolation_determinant_of_fixed (matrix : Matrix Rational) (vector : Point Rational)
    (time : Rational) (positive : 0 < vector.x ^ 2 + vector.y ^ 2)
    (fixed : Vector.transform matrix vector = vector) :
    (identityInterpolation matrix time).determinant = (1 - time) + time * matrix.determinant := by
  have singular := determinant_sub_identity_eq_zero_of_fixed matrix vector positive fixed
  have scalar : (matrix.a - 1) * (matrix.d - 1) - matrix.b * matrix.c = 0 :=
    (show _ = (add matrix (scalarScale (-1) identity)).determinant by
      dsimp only [determinant, add, scalarScale, identity]
      ring1).trans singular
  exact (show (identityInterpolation matrix time).determinant = (1 - time) + time * matrix.determinant +
      time * (time - 1) * ((matrix.a - 1) * (matrix.d - 1) - matrix.b * matrix.c) by
    dsimp only [identityInterpolation, add, scalarScale, identity, determinant]
    ring1).trans (by rewrite [scalar]; ring1)

/-- Endpoint determinant floors give a uniform convex floor when the retained matrix fixes a nonzero ray. -/
theorem identityInterpolation_determinant_lower_of_fixed (matrix : Matrix Rational) (vector : Point Rational)
    (time lower : Rational) (positive : 0 < vector.x ^ 2 + vector.y ^ 2)
    (fixed : Vector.transform matrix vector = vector) (inside : 0 ≤ time ∧ time ≤ 1)
    (identityLower : lower ≤ 1) (matrixLower : lower ≤ matrix.determinant) :
    lower ≤ (identityInterpolation matrix time).determinant :=
  (diagonal_lower matrix.determinant lower time identityLower matrixLower inside).trans_eq
    (identityInterpolation_determinant_of_fixed matrix vector time positive fixed).symm

/-- Fixed-ray determinant and coefficient bounds give a true uniform floor for every original image vector.

The nonzero fixed ray certifies the determinant interpolation independently
of the supplied image vector. Both vectors and the retained matrix remain
unchanged; no off-diagonal sign or small-displacement hypothesis is needed.
-/
theorem identityInterpolation_normSq_lower_of_fixed (matrix : Matrix Rational)
    (fixedVector vector : Point Rational) (time lower vectorFloor upper : Rational)
    (positive : 0 < fixedVector.x ^ 2 + fixedVector.y ^ 2)
    (fixed : Vector.transform matrix fixedVector = fixedVector) (inside : 0 ≤ time ∧ time ≤ 1)
    (lowerNonnegative : 0 ≤ lower) (identityLower : lower ≤ 1) (matrixLower : lower ≤ matrix.determinant)
    (vectorNonnegative : 0 ≤ vectorFloor) (vectorLower : vectorFloor ≤ vector.x ^ 2 + vector.y ^ 2)
    (bounded : matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2 ≤ upper) :
    lower ^ 2 * vectorFloor / (2 + upper) ≤
      (Vector.transform (identityInterpolation matrix time) vector).x ^ 2 +
        (Vector.transform (identityInterpolation matrix time) vector).y ^ 2 := by
  have determinantLower := identityInterpolation_determinant_lower_of_fixed matrix fixedVector time lower
    positive fixed inside identityLower matrixLower
  have squared := Arithmetic.pow_le_pow_direct lowerNonnegative determinantLower 2
  have coefficients := identityInterpolation_coefficients_le matrix time upper inside bounded
  have originalNonnegative : 0 ≤ matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2 :=
    (show (0 : Rational) = 0 + 0 + 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct
          (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct matrix.a)
            (Arithmetic.sq_nonneg_direct matrix.b)) (Arithmetic.sq_nonneg_direct matrix.c))
        (Arithmetic.sq_nonneg_direct matrix.d))
  have denominator := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 2)
    (originalNonnegative.trans bounded)
  exact Vector.transform_normSq_lower (identityInterpolation matrix time) vector vectorFloor
    (lower ^ 2) (2 + upper) vectorNonnegative vectorLower squared denominator coefficients

/-- The same two endpoint actions on one retained vector give the same whole identity-interpolation action. -/
theorem identityInterpolation_action (left right : Matrix Rational) (vector : Point Rational) (time : Rational)
    (actual : Vector.transform left vector = Vector.transform right vector) :
    Vector.transform (identityInterpolation left time) vector =
      Vector.transform (identityInterpolation right time) vector := by
  have horizontal := congrArg Point.x actual
  have vertical := congrArg Point.y actual
  change left.a * vector.x + left.b * vector.y = right.a * vector.x + right.b * vector.y at horizontal
  change left.c * vector.x + left.d * vector.y = right.c * vector.x + right.d * vector.y at vertical
  apply Point.ext
  · calc
      _ = (1 - time) * vector.x + time * (left.a * vector.x + left.b * vector.y) := by
        dsimp only [Vector.transform, identityInterpolation, add, scalarScale, identity]
        ring1
      _ = (1 - time) * vector.x + time * (right.a * vector.x + right.b * vector.y) :=
        congrArg (fun value : Rational => (1 - time) * vector.x + time * value) horizontal
      _ = _ := by
        dsimp only [Vector.transform, identityInterpolation, add, scalarScale, identity]
        ring1
  · calc
      _ = (1 - time) * vector.y + time * (left.c * vector.x + left.d * vector.y) := by
        dsimp only [Vector.transform, identityInterpolation, add, scalarScale, identity]
        ring1
      _ = (1 - time) * vector.y + time * (right.c * vector.x + right.d * vector.y) :=
        congrArg (fun value : Rational => (1 - time) * vector.y + time * value) vertical
      _ = _ := by
        dsimp only [Vector.transform, identityInterpolation, add, scalarScale, identity]
        ring1

/-- Two independent retained eigenrays determine the original matrix determinant exactly.

Both image equations concern the supplied original matrix and original
rays. Their nonzero determinant permits finite scalar cancellation; no
basis, inverse, diagonalization or eigenvector search is constructed.
-/
theorem determinant_of_eigenrays (matrix : Matrix Rational) (left right : Point Rational)
    (first last : Rational) (independent : left.x * right.y - left.y * right.x ≠ 0)
    (leftImage : Vector.transform matrix left = Vector.scale first left)
    (rightImage : Vector.transform matrix right = Vector.scale last right) :
    matrix.determinant = first * last := by
  apply Purelib.Data.Rat.Fraction.Field.mul_right_cancel_of_ne independent
  have actual := Vector.transform_determinant matrix left right
  rewrite [leftImage, rightImage] at actual
  have scalar : Point.Determinant.positionDeterminant (Vector.scale first left) (Vector.scale last right) =
      first * last * (left.x * right.y - left.y * right.x) := by
    dsimp only [Point.Determinant.positionDeterminant, Vector.scale]
    ring1
  have source : left.x * right.y - left.y * right.x = Point.Determinant.positionDeterminant left right := by
    dsimp only [Point.Determinant.positionDeterminant]
    ring1
  exact (congrArg (fun value => matrix.determinant * value) source).trans (actual.symm.trans scalar)

/-- A retained eigenray has its exact convexly interpolated positive scale throughout the matrix homotopy. -/
theorem identityInterpolation_eigenray (matrix : Matrix Rational) (vector : Point Rational)
    (scale time : Rational) (actual : Vector.transform matrix vector = Vector.scale scale vector) :
    Vector.transform (identityInterpolation matrix time) vector = Vector.scale ((1 - time) + time * scale) vector := by
  have horizontal := congrArg Point.x actual
  have vertical := congrArg Point.y actual
  change matrix.a * vector.x + matrix.b * vector.y = scale * vector.x at horizontal
  change matrix.c * vector.x + matrix.d * vector.y = scale * vector.y at vertical
  apply Point.ext
  · calc
      _ = (1 - time) * vector.x + time * (matrix.a * vector.x + matrix.b * vector.y) := by
        dsimp only [Vector.transform, identityInterpolation, add, scalarScale, identity]
        ring1
      _ = (1 - time) * vector.x + time * (scale * vector.x) :=
        congrArg (fun value : Rational => (1 - time) * vector.x + time * value) horizontal
      _ = _ := by dsimp only [Vector.scale]; ring1
  · calc
      _ = (1 - time) * vector.y + time * (matrix.c * vector.x + matrix.d * vector.y) := by
        dsimp only [Vector.transform, identityInterpolation, add, scalarScale, identity]
        ring1
      _ = (1 - time) * vector.y + time * (scale * vector.y) :=
        congrArg (fun value : Rational => (1 - time) * vector.y + time * value) vertical
      _ = _ := by dsimp only [Vector.scale]; ring1

/-- The same two actual eigenrays give the full factored determinant of the original identity interpolation. -/
theorem identityInterpolation_determinant_of_eigenrays (matrix : Matrix Rational) (left right : Point Rational)
    (first last time : Rational) (independent : left.x * right.y - left.y * right.x ≠ 0)
    (leftImage : Vector.transform matrix left = Vector.scale first left)
    (rightImage : Vector.transform matrix right = Vector.scale last right) :
    (identityInterpolation matrix time).determinant = ((1 - time) + time * first) * ((1 - time) + time * last) :=
  determinant_of_eigenrays (identityInterpolation matrix time) left right _ _ independent
    (identityInterpolation_eigenray matrix left first time leftImage)
    (identityInterpolation_eigenray matrix right last time rightImage)

/-- Actual positive endpoint scale floors bound the whole determinant without a fixed-ray or off-diagonal condition. -/
theorem identityInterpolation_determinant_lower_of_eigenrays (matrix : Matrix Rational) (left right : Point Rational)
    (first last time lowerFirst lowerLast : Rational) (independent : left.x * right.y - left.y * right.x ≠ 0)
    (leftImage : Vector.transform matrix left = Vector.scale first left)
    (rightImage : Vector.transform matrix right = Vector.scale last right)
    (inside : 0 ≤ time ∧ time ≤ 1) (firstNonnegative : 0 ≤ lowerFirst) (lastNonnegative : 0 ≤ lowerLast)
    (firstIdentity : lowerFirst ≤ 1) (lastIdentity : lowerLast ≤ 1)
    (firstLower : lowerFirst ≤ first) (lastLower : lowerLast ≤ last) :
    lowerFirst * lowerLast ≤ (identityInterpolation matrix time).determinant := by
  have before := diagonal_lower first lowerFirst time firstIdentity firstLower inside
  have after := diagonal_lower last lowerLast time lastIdentity lastLower inside
  exact (Arithmetic.mul_le_mul_direct before after lastNonnegative (firstNonnegative.trans before)).trans_eq
    (identityInterpolation_determinant_of_eigenrays matrix left right first last time independent
      leftImage rightImage).symm

/-- Two independent scaled rays and the same retained coefficient bound derive a uniform squared image floor.

The supplied image vector may differ from either original eigenray. The
actual two scale floors derive determinant exclusion before the retained
adjugate estimate is applied, without assuming the desired image floor.
-/
theorem identityInterpolation_normSq_lower_of_eigenrays (matrix : Matrix Rational)
    (left right vector : Point Rational) (first last time lowerFirst lowerLast vectorFloor upper : Rational)
    (independent : left.x * right.y - left.y * right.x ≠ 0)
    (leftImage : Vector.transform matrix left = Vector.scale first left)
    (rightImage : Vector.transform matrix right = Vector.scale last right)
    (inside : 0 ≤ time ∧ time ≤ 1) (firstNonnegative : 0 ≤ lowerFirst) (lastNonnegative : 0 ≤ lowerLast)
    (firstIdentity : lowerFirst ≤ 1) (lastIdentity : lowerLast ≤ 1)
    (firstLower : lowerFirst ≤ first) (lastLower : lowerLast ≤ last)
    (vectorNonnegative : 0 ≤ vectorFloor) (vectorLower : vectorFloor ≤ vector.x ^ 2 + vector.y ^ 2)
    (bounded : matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2 ≤ upper) :
    (lowerFirst * lowerLast) ^ 2 * vectorFloor / (2 + upper) ≤
      (Vector.transform (identityInterpolation matrix time) vector).x ^ 2 +
        (Vector.transform (identityInterpolation matrix time) vector).y ^ 2 := by
  have determinantLower := identityInterpolation_determinant_lower_of_eigenrays matrix left right
    first last time lowerFirst lowerLast independent leftImage rightImage inside firstNonnegative lastNonnegative
    firstIdentity lastIdentity firstLower lastLower
  have squared := Arithmetic.pow_le_pow_direct
    (Arithmetic.mul_nonneg_direct firstNonnegative lastNonnegative) determinantLower 2
  have coefficients := identityInterpolation_coefficients_le matrix time upper inside bounded
  have originalNonnegative : 0 ≤ matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2 :=
    (show (0 : Rational) = 0 + 0 + 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct
          (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct matrix.a)
            (Arithmetic.sq_nonneg_direct matrix.b)) (Arithmetic.sq_nonneg_direct matrix.c))
        (Arithmetic.sq_nonneg_direct matrix.d))
  have denominator := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 2)
    (originalNonnegative.trans bounded)
  exact Vector.transform_normSq_lower (identityInterpolation matrix time) vector vectorFloor
    ((lowerFirst * lowerLast) ^ 2) (2 + upper) vectorNonnegative vectorLower squared denominator coefficients

end Purelib.LinearAlgebra.Coordinates2.Matrix
