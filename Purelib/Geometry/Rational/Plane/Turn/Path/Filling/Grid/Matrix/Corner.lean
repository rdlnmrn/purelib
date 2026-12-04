module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix.Interpolation
import Purelib.LinearAlgebra.Coordinates2.Matrix.Interpolation
public import Purelib.Geometry.Plane.Point.Affine
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Plane.Point.Vector.Matrix

/-!
# Corner grids of polynomial matrix interpolations

The original corner rays and matrix determine the coordinate realization
and its image floor. Both fixed and independently scaled rays give
original prepared grids with exact canonical vertices.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Data renaming Vector → VectorData
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Slot Gluing Incidence)

namespace Corner

/-- The supplied coefficient caches read the actual matrix interpolation on both original corner rays.

The first parameter is the frame interpolation and the second is the
original affine ray chord. This exact geometric view retains the actual
matrix, rays and polynomial bank without another nominal path owner.
-/
abbrev Realization (matrix : Matrix2 Rational) (left right : Point Rational)
    (coordinates : VectorData (Sparse Rational 2) 2) : Prop :=
  ∀ point, image (coordinates 0) (coordinates 1) point =
    Point.Vector.transform (Matrix2.identityInterpolation matrix point.re)
      (Point.Affine.affineCombination (1 - point.im) left point.im right)

/-- The original corner's bottom side reads the same retained left-ray frame interpolation. -/
theorem bottom {matrix : Matrix2 Rational} {left right : Point Rational}
    {coordinates : VectorData (Sparse Rational 2) 2} (original : Realization matrix left right coordinates)
    (time : Rational) : image (coordinates 0) (coordinates 1) (⟨time, 0⟩ : Canonical) =
      Point.Vector.transform (Matrix2.identityInterpolation matrix time) left := by
  have endpoint : Point.Affine.affineCombination (1 - (0 : Rational)) left 0 right = left := by
    apply Point.ext <;> dsimp only [Point.Affine.affineCombination] <;> ring1
  exact (original ⟨time, 0⟩).trans
    (congrArg (Point.Vector.transform (Matrix2.identityInterpolation matrix time)) endpoint)

/-- The original corner's right side reads the supplied actual matrix acting on the same affine rays. -/
theorem right {matrix : Matrix2 Rational} {left right : Point Rational}
    {coordinates : VectorData (Sparse Rational 2) 2} (original : Realization matrix left right coordinates)
    (time : Rational) : image (coordinates 0) (coordinates 1) (⟨1, time⟩ : Canonical) =
      Point.Vector.transform matrix (Point.Affine.affineCombination (1 - time) left time right) :=
  (original ⟨1, time⟩).trans (congrArg
    (fun actual : Matrix2 Rational => Point.Vector.transform actual
      (Point.Affine.affineCombination (1 - time) left time right)) (Matrix2.identityInterpolation_one matrix))

/-- The original corner's top side retains its descending interpolation on the same right ray. -/
theorem top {matrix : Matrix2 Rational} {left right : Point Rational}
    {coordinates : VectorData (Sparse Rational 2) 2} (original : Realization matrix left right coordinates)
    (time : Rational) : image (coordinates 0) (coordinates 1) (⟨1 - time, 1⟩ : Canonical) =
      Point.Vector.transform (Matrix2.identityInterpolation matrix (1 - time)) right := by
  have endpoint : Point.Affine.affineCombination (1 - (1 : Rational)) left 1 right = right := by
    apply Point.ext <;> dsimp only [Point.Affine.affineCombination] <;> ring1
  exact (original ⟨1 - time, 1⟩).trans
    (congrArg (Point.Vector.transform (Matrix2.identityInterpolation matrix (1 - time))) endpoint)

/-- The original corner's descending left side retains the same untransformed original ray chord. -/
theorem left {matrix : Matrix2 Rational} {left right : Point Rational}
    {coordinates : VectorData (Sparse Rational 2) 2} (original : Realization matrix left right coordinates)
    (time : Rational) : image (coordinates 0) (coordinates 1) (⟨0, 1 - time⟩ : Canonical) =
      Point.Affine.affineCombination (1 - (1 - time)) left (1 - time) right := by
  have identity := congrArg
    (fun actual : Matrix2 Rational => Point.Vector.transform actual
      (Point.Affine.affineCombination (1 - (1 - time)) left (1 - time) right))
    (Matrix2.identityInterpolation_zero matrix)
  exact (original ⟨0, 1 - time⟩).trans
    (identity.trans (Point.Vector.transform_identity _))

/-- Actual matrix displacement and original ray geometry derive a genuine whole-box image floor.

The bound applies to the supplied coefficient caches through their actual
point readings. The affine chord floor holds for every rational chord
parameter; only the frame-interpolation coordinate must lie in the unit
interval. No winding or boundary balance is an input.
-/
theorem image_floor (box : Box) (matrix : Matrix2 Rational) (left right : Point Rational)
    (coordinates : VectorData (Sparse Rational 2) 2) (original : Realization matrix left right coordinates)
    (afterZero : 0 ≤ box.xLower) (beforeOne : box.xUpper ≤ 1)
    (bounded : (matrix.a - 1) ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + (matrix.d - 1) ^ 2 ≤ 1 / 4) :
    ImageFloor (coordinates 0) (coordinates 1) box (Point.Vector.affineNormSqFloor left right / 4) := by
  intro point inside
  let vector : Point Rational := Point.Affine.affineCombination (1 - point.im) left point.im right
  let transformed : Point Rational := Point.Vector.transform (Matrix2.identityInterpolation matrix point.re) vector
  have scaleInside : 0 ≤ point.re ∧ point.re ≤ 1 :=
    ⟨afterZero.trans inside.1, inside.2.1.trans beforeOne⟩
  have paid : (vector.x ^ 2 + vector.y ^ 2) / 4 ≤ transformed.x ^ 2 + transformed.y ^ 2 :=
    Matrix2.identityInterpolation_normSq_quarter matrix vector point.re scaleInside bounded
  have chord : Point.Vector.affineNormSqFloor left right ≤ vector.x ^ 2 + vector.y ^ 2 := by
    dsimp only [vector]
    rewrite [Point.Affine.affineCombination_x, Point.Affine.affineCombination_y]
    exact Point.Vector.affine_normSq_lower left right point.im
  have denominatorPositive : (0 : Rational) < 4 := by decide
  have source : Point.Vector.affineNormSqFloor left right / 4 ≤ (vector.x ^ 2 + vector.y ^ 2) / 4 :=
    Field.divide_mono (denominator := (4 : Rational)) chord denominatorPositive
  have geometry : image (coordinates 0) (coordinates 1) point = transformed := original point
  have retained := congrArg (fun value : Point Rational => value.x ^ 2 + value.y ^ 2) geometry
  exact (source.trans paid).trans_eq retained.symm

/-- Prepare the original corner grid from retained coordinates, coefficient bounds, floor and genuine frame data.

The noncollinear original rays make their actual chord floor positive.
The true matrix budget derives the whole-box clearance before the original
finite grid schedule runs. Supplied coordinate, Horner and floor caches
remain the exact runtime inputs; no desired turn or Euler reading is used.
-/
def prepare (box : Box) (matrix : Matrix2 Rational) (left right : Point Rational)
    (coordinates : VectorData (Sparse Rational 2) 2) (original : Realization matrix left right coordinates)
    (horizontalBounds verticalBounds : Horner)
    (horizontal_eq : horizontalBounds = Sparse.Bounds.bounds (coordinates 0) box.normSqBound)
    (vertical_eq : verticalBounds = Sparse.Bounds.bounds (coordinates 1) box.normSqBound)
    (floor : Rational) (floor_eq : floor = Point.Vector.affineNormSqFloor left right / 4)
    (noncollinear : left.x * right.y - left.y * right.x ≠ 0)
    (afterZero : 0 ≤ box.xLower) (beforeOne : box.xUpper ≤ 1)
    (bounded : (matrix.a - 1) ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + (matrix.d - 1) ^ 2 ≤ 1 / 4) :
    {retained : Prepared box (coordinates 0) (coordinates 1) horizontalBounds verticalBounds floor //
      CanonicalVertices retained} :=
  let positive : 0 < floor := (Field.div_pos_direct
    (Point.Vector.affineNormSqFloor_pos left right noncollinear)
    (by decide : (0 : Rational) < 4)).trans_eq floor_eq.symm
  let actual := image_floor box matrix left right coordinates original afterZero beforeOne bounded
  let uniform : ImageFloor (coordinates 0) (coordinates 1) box floor :=
    Eq.ndrec (motive := fun lower => ImageFloor (coordinates 0) (coordinates 1) box lower) actual floor_eq.symm
  let retained := ofBounds box (coordinates 0) (coordinates 1) horizontalBounds verticalBounds
    horizontal_eq vertical_eq floor positive uniform
  ⟨retained, ofBounds_vertices box (coordinates 0) (coordinates 1) horizontalBounds verticalBounds
    horizontal_eq vertical_eq floor positive uniform⟩

/-- Construct the original polynomial homotopy from the retained matrix and its two actual native rays.

The constant matrix tables and affine ray chord are materialized once as
inputs to the existing matrix-coefficient constructor. No path, leaf,
comparison or source bank is reconstructed.
-/
@[expose] def coefficients (matrix : Matrix2 Rational) (left right : Point Rational) :
    VectorData (Sparse Rational 2) 2 :=
  let time := Sparse.atom (1 : Fin 2)
  let complement := Sparse.sub (Sparse.constant 1) time
  let vector : Point (Sparse Rational 2) :=
    ⟨Sparse.add (Sparse.mul complement (Sparse.constant left.x)) (Sparse.mul time (Sparse.constant right.x)),
      Sparse.add (Sparse.mul complement (Sparse.constant left.y)) (Sparse.mul time (Sparse.constant right.y))⟩
  Grid.Matrix.coefficients (Matrix2.map Sparse.constant matrix) vector

/-- The same matrix and actual ray-coefficient construction realizes the entire original corner homotopy. -/
theorem coefficients_value (matrix : Matrix2 Rational) (left right : Point Rational) :
    Realization matrix left right (coefficients matrix left right) := by
  intro point
  have actual := Grid.Matrix.coefficients_value (Matrix2.map Sparse.constant matrix)
    (⟨Sparse.add (Sparse.mul (Sparse.sub (Sparse.constant 1) (Sparse.atom (1 : Fin 2)))
        (Sparse.constant left.x)) (Sparse.mul (Sparse.atom (1 : Fin 2)) (Sparse.constant right.x)),
      Sparse.add (Sparse.mul (Sparse.sub (Sparse.constant 1) (Sparse.atom (1 : Fin 2)))
        (Sparse.constant left.y)) (Sparse.mul (Sparse.atom (1 : Fin 2)) (Sparse.constant right.y))⟩ :
      Point (Sparse Rational 2)) point
  dsimp only [Matrix2.map] at actual
  repeat first
    | rewrite [Sparse.eval_constant] at actual
    | rewrite [Sparse.eval_add] at actual
    | rewrite [Sparse.eval_mul] at actual
    | rewrite [Sparse.eval_sub] at actual
    | rewrite [Sparse.eval_atom] at actual
  rewrite [Point.environment_one] at actual
  apply actual.trans
  apply congrArg (Point.Vector.transform (Matrix2.identityInterpolation matrix point.re))
  apply Point.ext <;> dsimp only [Point.Affine.affineCombination]

/-- A positive actual determinant gives a strictly positive scale below both endpoint determinants. -/
private theorem determinant_scale_bounds (value : Rational) (positive : 0 < value) :
    0 < value / (1 + value) ∧ value / (1 + value) ≤ 1 ∧ value / (1 + value) ≤ value := by
  have denominator := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1) positive.le
  have lower := Field.div_pos_direct positive denominator
  have first : value ≤ 1 + value :=
    (show value = 0 + value by ring1).trans_le
      (Arithmetic.add_le_add_direct (by decide : (0 : Rational) ≤ 1) (Basic.le_refl value))
  have last : value ≤ value * (1 + value) :=
    (le_add_of_nonneg_right (Arithmetic.sq_nonneg_direct value)).trans_eq (by ring1)
  exact ⟨lower, (Field.div_le_iff_pos denominator).mpr (first.trans_eq (one_mul _).symm),
    (Field.div_le_iff_pos denominator).mpr last⟩

/-- The same original matrix entries have a nonnegative sum of squares. -/
private theorem coefficients_nonnegative (matrix : Matrix2 Rational) :
    0 ≤ matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2 :=
  (show (0 : Rational) = 0 + 0 + 0 + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct matrix.a)
          (Arithmetic.sq_nonneg_direct matrix.b)) (Arithmetic.sq_nonneg_direct matrix.c))
      (Arithmetic.sq_nonneg_direct matrix.d))

/-- Compute the corner floor from the same actual determinant, coefficient squares and original ray chord. -/
def fixedFloor (matrix : Matrix2 Rational) (left right : Point Rational) : Rational :=
  (matrix.determinant / (1 + matrix.determinant)) ^ 2 * Point.Vector.affineNormSqFloor left right /
    (2 + (matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2))

/-- Positive actual determinant and noncollinear original rays make the computed fixed-ray corner floor positive. -/
theorem fixedFloor_pos (matrix : Matrix2 Rational) (left right : Point Rational)
    (determinantPositive : 0 < matrix.determinant)
    (noncollinear : left.x * right.y - left.y * right.x ≠ 0) : 0 < fixedFloor matrix left right :=
  Field.div_pos_direct
    (Arithmetic.mul_pos_direct
      (Arithmetic.exact_rational_sq_pos (determinant_scale_bounds matrix.determinant determinantPositive).1.ne')
      (Point.Vector.affineNormSqFloor_pos left right noncollinear))
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 2)
      (coefficients_nonnegative matrix))

/-- The fixed-ray floor is at most half the same original chord floor.

The positive determinant bounds its retained interpolation scale by one,
while the actual coefficient-square denominator is at least two.
-/
theorem fixedFloor_le_half_affineNormSqFloor (matrix : Matrix2 Rational) (left right : Point Rational)
    (determinantPositive : 0 < matrix.determinant)
    (noncollinear : left.x * right.y - left.y * right.x ≠ 0) :
    fixedFloor matrix left right ≤ Point.Vector.affineNormSqFloor left right / 2 := by
  let chord := Point.Vector.affineNormSqFloor left right
  let scale := matrix.determinant / (1 + matrix.determinant)
  let coefficients := matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2
  have chordPositive : 0 < chord := Point.Vector.affineNormSqFloor_pos left right noncollinear
  have scaleBounds : 0 < scale ∧ scale ≤ 1 :=
    ⟨(determinant_scale_bounds matrix.determinant determinantPositive).1,
      (determinant_scale_bounds matrix.determinant determinantPositive).2.1⟩
  have coefficientsNonnegative : 0 ≤ coefficients := coefficients_nonnegative matrix
  have denominatorPositive : 0 < 2 + coefficients :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) coefficientsNonnegative
  have squareBound : scale ^ 2 ≤ 1 := by
    exact (Arithmetic.pow_le_pow_direct scaleBounds.1.le scaleBounds.2 2).trans_eq (by decide)
  have numeratorBound : scale ^ 2 * chord ≤ chord :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct squareBound chordPositive.le).trans_eq (one_mul chord)
  have halfNonnegative : 0 ≤ chord / 2 := Field.div_nonneg_direct chordPositive.le (by decide)
  have extra : 0 ≤ (chord / 2) * coefficients :=
    Arithmetic.mul_nonneg_direct halfNonnegative coefficientsNonnegative
  have doubled : (chord / 2) * 2 = chord :=
    (show (chord / 2) * 2 = chord / 2 + chord / 2 by ring1).trans
      (Purelib.Data.Rat.Fraction.Field.two_halves chord)
  have denominatorBound : chord ≤ (chord / 2) * (2 + coefficients) :=
    (le_add_of_nonneg_right extra).trans_eq
      ((congrArg (fun value => value + (chord / 2) * coefficients) doubled.symm).trans (by ring1))
  exact (Field.div_le_iff_pos denominatorPositive).mpr (numeratorBound.trans denominatorBound)

/-- The fixed-ray floor is bounded by half the determinant square times the original chord floor.

The positive determinant also bounds its retained interpolation scale by
the determinant itself. The coefficient-square denominator is at least two.
-/
theorem fixedFloor_le_half_determinant_sq_mul_affineNormSqFloor
    (matrix : Matrix2 Rational) (left right : Point Rational)
    (determinantPositive : 0 < matrix.determinant)
    (noncollinear : left.x * right.y - left.y * right.x ≠ 0) :
    fixedFloor matrix left right ≤
      matrix.determinant ^ 2 * Point.Vector.affineNormSqFloor left right / 2 := by
  let chord := Point.Vector.affineNormSqFloor left right
  let scale := matrix.determinant / (1 + matrix.determinant)
  let coefficients := matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2
  let bound := matrix.determinant ^ 2 * chord
  have chordPositive : 0 < chord := Point.Vector.affineNormSqFloor_pos left right noncollinear
  have scaleBounds : 0 < scale ∧ scale ≤ matrix.determinant :=
    ⟨(determinant_scale_bounds matrix.determinant determinantPositive).1,
      (determinant_scale_bounds matrix.determinant determinantPositive).2.2⟩
  have coefficientsNonnegative : 0 ≤ coefficients := coefficients_nonnegative matrix
  have denominatorPositive : 0 < 2 + coefficients :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) coefficientsNonnegative
  have squareBound : scale ^ 2 ≤ matrix.determinant ^ 2 :=
    Arithmetic.pow_le_pow_direct scaleBounds.1.le scaleBounds.2 2
  have numeratorBound : scale ^ 2 * chord ≤ bound :=
    Arithmetic.mul_le_mul_of_nonneg_right_direct squareBound chordPositive.le
  have boundNonnegative : 0 ≤ bound :=
    Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct matrix.determinant) chordPositive.le
  have halfNonnegative : 0 ≤ bound / 2 := Field.div_nonneg_direct boundNonnegative (by decide)
  have extra : 0 ≤ (bound / 2) * coefficients :=
    Arithmetic.mul_nonneg_direct halfNonnegative coefficientsNonnegative
  have doubled : (bound / 2) * 2 = bound :=
    (show (bound / 2) * 2 = bound / 2 + bound / 2 by ring1).trans
      (Purelib.Data.Rat.Fraction.Field.two_halves bound)
  have denominatorBound : bound ≤ (bound / 2) * (2 + coefficients) :=
    (le_add_of_nonneg_right extra).trans_eq
      ((congrArg (fun value => value + (bound / 2) * coefficients) doubled.symm).trans (by ring1))
  exact (Field.div_le_iff_pos denominatorPositive).mpr (numeratorBound.trans denominatorBound)

/-- Actual fixed-ray and determinant geometry derive the whole-box floor of the retained corner coordinates.

The determinant scale and coefficient bound are computed from the same
original matrix. No off-diagonal sign or small displacement is required;
the original ray chord and coefficient realization remain unchanged.
-/
theorem image_floor_of_fixed (box : Box) (matrix : Matrix2 Rational) (left right fixedVector : Point Rational)
    (coordinates : VectorData (Sparse Rational 2) 2) (original : Realization matrix left right coordinates)
    (fixedPositive : 0 < fixedVector.x ^ 2 + fixedVector.y ^ 2)
    (fixed : Point.Vector.transform matrix fixedVector = fixedVector)
    (determinantPositive : 0 < matrix.determinant)
    (noncollinear : left.x * right.y - left.y * right.x ≠ 0)
    (afterZero : 0 ≤ box.xLower) (beforeOne : box.xUpper ≤ 1) :
    ImageFloor (coordinates 0) (coordinates 1) box (fixedFloor matrix left right) := by
  intro point inside
  let vector := Point.Affine.affineCombination (1 - point.im) left point.im right
  have scale := determinant_scale_bounds matrix.determinant determinantPositive
  have vectorPositive := Point.Vector.affineNormSqFloor_pos left right noncollinear
  have vectorLower := Point.Vector.affine_normSq_lower left right point.im
  have paid := Matrix2.identityInterpolation_normSq_lower_of_fixed matrix fixedVector vector point.re
    (matrix.determinant / (1 + matrix.determinant)) (Point.Vector.affineNormSqFloor left right)
    (matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2) fixedPositive fixed
    ⟨afterZero.trans inside.1, inside.2.1.trans beforeOne⟩ scale.1.le scale.2.1 scale.2.2 vectorPositive.le
    vectorLower (Basic.le_refl _)
  have actual := congrArg (fun value : Point Rational => value.x ^ 2 + value.y ^ 2) (original point)
  exact paid.trans_eq actual.symm

/-- Construct the original corner grid from its same coordinate and Horner caches and actual fixed-ray geometry.

The positive floor is computed from the supplied determinant, matrix
entries and original noncollinear rays. The original grid builder runs
once with the retained coefficient bounds outside its entry callbacks.
-/
def prepare_fixed (box : Box) (matrix : Matrix2 Rational) (left right fixedVector : Point Rational)
    (coordinates : VectorData (Sparse Rational 2) 2) (original : Realization matrix left right coordinates)
    (horizontalBounds verticalBounds : Horner)
    (horizontal_eq : horizontalBounds = Sparse.Bounds.bounds (coordinates 0) box.normSqBound)
    (vertical_eq : verticalBounds = Sparse.Bounds.bounds (coordinates 1) box.normSqBound)
    (fixedPositive : 0 < fixedVector.x ^ 2 + fixedVector.y ^ 2)
    (fixed : Point.Vector.transform matrix fixedVector = fixedVector)
    (determinantPositive : 0 < matrix.determinant)
    (noncollinear : left.x * right.y - left.y * right.x ≠ 0)
    (afterZero : 0 ≤ box.xLower) (beforeOne : box.xUpper ≤ 1) :
    {retained : Prepared box (coordinates 0) (coordinates 1) horizontalBounds verticalBounds
      (fixedFloor matrix left right) // CanonicalVertices retained} :=
  let floor := fixedFloor matrix left right
  let positive := fixedFloor_pos matrix left right determinantPositive noncollinear
  let uniform := image_floor_of_fixed box matrix left right fixedVector coordinates original fixedPositive fixed
    determinantPositive noncollinear afterZero beforeOne
  let retained := ofBounds box (coordinates 0) (coordinates 1) horizontalBounds verticalBounds
    horizontal_eq vertical_eq floor positive uniform
  ⟨retained, ofBounds_vertices box (coordinates 0) (coordinates 1) horizontalBounds verticalBounds
    horizontal_eq vertical_eq floor positive uniform⟩

/-- Read the exact canonical vertices of the same retained original fixed-ray corner preparation. -/
theorem prepare_fixed_vertices (box : Box) (matrix : Matrix2 Rational) (left right fixedVector : Point Rational)
    (coordinates : VectorData (Sparse Rational 2) 2) (original : Realization matrix left right coordinates)
    (horizontalBounds verticalBounds : Horner)
    (horizontal_eq : horizontalBounds = Sparse.Bounds.bounds (coordinates 0) box.normSqBound)
    (vertical_eq : verticalBounds = Sparse.Bounds.bounds (coordinates 1) box.normSqBound)
    (fixedPositive : 0 < fixedVector.x ^ 2 + fixedVector.y ^ 2)
    (fixed : Point.Vector.transform matrix fixedVector = fixedVector)
    (determinantPositive : 0 < matrix.determinant)
    (noncollinear : left.x * right.y - left.y * right.x ≠ 0)
    (afterZero : 0 ≤ box.xLower) (beforeOne : box.xUpper ≤ 1) :
    CanonicalVertices (prepare_fixed box matrix left right fixedVector coordinates original
      horizontalBounds verticalBounds horizontal_eq vertical_eq fixedPositive fixed determinantPositive noncollinear
      afterZero beforeOne).val :=
  (prepare_fixed box matrix left right fixedVector coordinates original horizontalBounds verticalBounds
    horizontal_eq vertical_eq fixedPositive fixed determinantPositive noncollinear afterZero beforeOne).property

/-- The complete preparation retains the original grid constructor and its supplied caches.

The complete tuple includes the canonical-vertex certificate. Each guard
is the original named public law on the actual inputs, so the equation
retains the supplied coefficient bounds and original factory operands.
-/
private theorem prepare_fixed_eq (box : Box) (matrix : Matrix2 Rational) (left right fixedVector : Point Rational)
    (coordinates : VectorData (Sparse Rational 2) 2) (original : Realization matrix left right coordinates)
    (horizontalBounds verticalBounds : Horner)
    (horizontal_eq : horizontalBounds = Sparse.Bounds.bounds (coordinates 0) box.normSqBound)
    (vertical_eq : verticalBounds = Sparse.Bounds.bounds (coordinates 1) box.normSqBound)
    (fixedPositive : 0 < fixedVector.x ^ 2 + fixedVector.y ^ 2)
    (fixed : Point.Vector.transform matrix fixedVector = fixedVector)
    (determinantPositive : 0 < matrix.determinant)
    (noncollinear : left.x * right.y - left.y * right.x ≠ 0)
    (afterZero : 0 ≤ box.xLower) (beforeOne : box.xUpper ≤ 1) :
    prepare_fixed box matrix left right fixedVector coordinates original horizontalBounds verticalBounds
    horizontal_eq vertical_eq fixedPositive fixed determinantPositive noncollinear afterZero beforeOne =
      let floor := fixedFloor matrix left right
      let positive := fixedFloor_pos matrix left right determinantPositive noncollinear
      let uniform := image_floor_of_fixed box matrix left right fixedVector coordinates original fixedPositive fixed
        determinantPositive noncollinear afterZero beforeOne
      ⟨ofBounds box (coordinates 0) (coordinates 1) horizontalBounds verticalBounds
          horizontal_eq vertical_eq floor positive uniform,
        ofBounds_vertices box (coordinates 0) (coordinates 1) horizontalBounds verticalBounds
          horizontal_eq vertical_eq floor positive uniform⟩ := rfl

/-- The original fixed-ray constructor retains its full tuple and exact public factory operands. -/
theorem prepare_fixed_original (box : Box) (matrix : Matrix2 Rational) (left right fixedVector : Point Rational)
    (coordinates : VectorData (Sparse Rational 2) 2) (original : Realization matrix left right coordinates)
    (horizontalBounds verticalBounds : Horner)
    (horizontal_eq : horizontalBounds = Sparse.Bounds.bounds (coordinates 0) box.normSqBound)
    (vertical_eq : verticalBounds = Sparse.Bounds.bounds (coordinates 1) box.normSqBound)
    (fixedPositive : 0 < fixedVector.x ^ 2 + fixedVector.y ^ 2)
    (fixed : Point.Vector.transform matrix fixedVector = fixedVector)
    (determinantPositive : 0 < matrix.determinant)
    (noncollinear : left.x * right.y - left.y * right.x ≠ 0)
    (afterZero : 0 ≤ box.xLower) (beforeOne : box.xUpper ≤ 1) :
    prepare_fixed box matrix left right fixedVector coordinates original horizontalBounds verticalBounds
    horizontal_eq vertical_eq fixedPositive fixed determinantPositive noncollinear afterZero beforeOne =
      let floor := fixedFloor matrix left right
      let positive := fixedFloor_pos matrix left right determinantPositive noncollinear
      let uniform := image_floor_of_fixed box matrix left right fixedVector coordinates original fixedPositive fixed
        determinantPositive noncollinear afterZero beforeOne
      ⟨ofBounds box (coordinates 0) (coordinates 1) horizontalBounds verticalBounds
          horizontal_eq vertical_eq floor positive uniform,
        ofBounds_vertices box (coordinates 0) (coordinates 1) horizontalBounds verticalBounds
          horizontal_eq vertical_eq floor positive uniform⟩ :=
  prepare_fixed_eq box matrix left right fixedVector coordinates original horizontalBounds verticalBounds
    horizontal_eq vertical_eq fixedPositive fixed determinantPositive noncollinear afterZero beforeOne

/-- Compute a positive corner floor from the original matrix, rays and their two actual endpoint scales. -/
def scaledFloor (matrix : Matrix2 Rational) (left right : Point Rational) (first last : Rational) : Rational :=
  ((first / (1 + first)) * (last / (1 + last))) ^ 2 * Point.Vector.affineNormSqFloor left right /
    (2 + (matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2))

/-- Two positive retained scales and independent original rays make the same computed corner floor positive. -/
theorem scaledFloor_pos (matrix : Matrix2 Rational) (left right : Point Rational) (first last : Rational)
    (firstPositive : 0 < first) (lastPositive : 0 < last)
    (independent : left.x * right.y - left.y * right.x ≠ 0) : 0 < scaledFloor matrix left right first last :=
  Field.div_pos_direct
    (Arithmetic.mul_pos_direct
      (Arithmetic.exact_rational_sq_pos (Arithmetic.mul_pos_direct
        (determinant_scale_bounds first firstPositive).1 (determinant_scale_bounds last lastPositive).1).ne')
      (Point.Vector.affineNormSqFloor_pos left right independent))
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 2)
      (coefficients_nonnegative matrix))

/-- Two genuine scaled-ray actions derive whole-box clearance for the same retained corner coefficient tables.

Each positive scale bounds its own convex interpolation with one. The
independent original rays derive the entire determinant polynomial; the
actual matrix coefficient budget and original ray-chord floor then give
clearance, without a determinant, winding or image-floor premise.
-/
theorem image_floor_of_scaled (box : Box) (matrix : Matrix2 Rational) (left right : Point Rational)
    (first last : Rational) (coordinates : VectorData (Sparse Rational 2) 2)
    (original : Realization matrix left right coordinates)
    (firstPositive : 0 < first) (lastPositive : 0 < last)
    (leftImage : Point.Vector.transform matrix left = Point.Vector.scale first left)
    (rightImage : Point.Vector.transform matrix right = Point.Vector.scale last right)
    (independent : left.x * right.y - left.y * right.x ≠ 0)
    (afterZero : 0 ≤ box.xLower) (beforeOne : box.xUpper ≤ 1) :
    ImageFloor (coordinates 0) (coordinates 1) box (scaledFloor matrix left right first last) := by
  intro point inside
  let vector := Point.Affine.affineCombination (1 - point.im) left point.im right
  have before := determinant_scale_bounds first firstPositive
  have after := determinant_scale_bounds last lastPositive
  have vectorPositive := Point.Vector.affineNormSqFloor_pos left right independent
  have vectorLower := Point.Vector.affine_normSq_lower left right point.im
  have paid := Matrix2.identityInterpolation_normSq_lower_of_eigenrays matrix left right vector
    first last point.re (first / (1 + first)) (last / (1 + last)) (Point.Vector.affineNormSqFloor left right)
    (matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2) independent leftImage rightImage
    ⟨afterZero.trans inside.1, inside.2.1.trans beforeOne⟩ before.1.le after.1.le
    before.2.1 after.2.1 before.2.2 after.2.2 vectorPositive.le vectorLower (Basic.le_refl _)
  have actual := congrArg (fun value : Point Rational => value.x ^ 2 + value.y ^ 2) (original point)
  exact paid.trans_eq actual.symm

/-- Construct the original corner preparation from independent rays scaled by two genuine positive factors.

The retained coordinate and Horner caches remain exact constructor inputs.
The actual matrix/ray actions derive a positive whole-box floor before the
original grid schedule runs once. Neither scale need be one; there is no
small-displacement or off-diagonal-sign restriction.
-/
def prepare_scaled (box : Box) (matrix : Matrix2 Rational) (left right : Point Rational) (first last : Rational)
    (coordinates : VectorData (Sparse Rational 2) 2) (original : Realization matrix left right coordinates)
    (horizontalBounds verticalBounds : Horner)
    (horizontal_eq : horizontalBounds = Sparse.Bounds.bounds (coordinates 0) box.normSqBound)
    (vertical_eq : verticalBounds = Sparse.Bounds.bounds (coordinates 1) box.normSqBound)
    (firstPositive : 0 < first) (lastPositive : 0 < last)
    (leftImage : Point.Vector.transform matrix left = Point.Vector.scale first left)
    (rightImage : Point.Vector.transform matrix right = Point.Vector.scale last right)
    (independent : left.x * right.y - left.y * right.x ≠ 0)
    (afterZero : 0 ≤ box.xLower) (beforeOne : box.xUpper ≤ 1) :
    {retained : Prepared box (coordinates 0) (coordinates 1) horizontalBounds verticalBounds
      (scaledFloor matrix left right first last) // CanonicalVertices retained} :=
  let floor := scaledFloor matrix left right first last
  let positive := scaledFloor_pos matrix left right first last firstPositive lastPositive independent
  let uniform := image_floor_of_scaled box matrix left right first last coordinates original
    firstPositive lastPositive leftImage rightImage independent afterZero beforeOne
  let retained := ofBounds box (coordinates 0) (coordinates 1) horizontalBounds verticalBounds
    horizontal_eq vertical_eq floor positive uniform
  ⟨retained, ofBounds_vertices box (coordinates 0) (coordinates 1) horizontalBounds verticalBounds
    horizontal_eq vertical_eq floor positive uniform⟩

/-- Read the original canonical vertex certificate from the same scaled-ray preparation. -/
theorem prepare_scaled_vertices (box : Box) (matrix : Matrix2 Rational) (left right : Point Rational)
    (first last : Rational) (coordinates : VectorData (Sparse Rational 2) 2)
    (original : Realization matrix left right coordinates) (horizontalBounds verticalBounds : Horner)
    (horizontal_eq : horizontalBounds = Sparse.Bounds.bounds (coordinates 0) box.normSqBound)
    (vertical_eq : verticalBounds = Sparse.Bounds.bounds (coordinates 1) box.normSqBound)
    (firstPositive : 0 < first) (lastPositive : 0 < last)
    (leftImage : Point.Vector.transform matrix left = Point.Vector.scale first left)
    (rightImage : Point.Vector.transform matrix right = Point.Vector.scale last right)
    (independent : left.x * right.y - left.y * right.x ≠ 0)
    (afterZero : 0 ≤ box.xLower) (beforeOne : box.xUpper ≤ 1) :
    CanonicalVertices
      (prepare_scaled box matrix left right first last coordinates original horizontalBounds verticalBounds
      horizontal_eq vertical_eq firstPositive lastPositive leftImage rightImage independent afterZero beforeOne).val :=
  (prepare_scaled box matrix left right first last coordinates original horizontalBounds verticalBounds
    horizontal_eq vertical_eq firstPositive lastPositive leftImage rightImage independent afterZero beforeOne).property

/-- Internal equality for the complete retained scaled-ray constructor branch. -/
private theorem prepare_scaled_eq (box : Box) (matrix : Matrix2 Rational) (left right : Point Rational)
    (first last : Rational) (coordinates : VectorData (Sparse Rational 2) 2)
    (original : Realization matrix left right coordinates) (horizontalBounds verticalBounds : Horner)
    (horizontal_eq : horizontalBounds = Sparse.Bounds.bounds (coordinates 0) box.normSqBound)
    (vertical_eq : verticalBounds = Sparse.Bounds.bounds (coordinates 1) box.normSqBound)
    (firstPositive : 0 < first) (lastPositive : 0 < last)
    (leftImage : Point.Vector.transform matrix left = Point.Vector.scale first left)
    (rightImage : Point.Vector.transform matrix right = Point.Vector.scale last right)
    (independent : left.x * right.y - left.y * right.x ≠ 0)
    (afterZero : 0 ≤ box.xLower) (beforeOne : box.xUpper ≤ 1) :
    prepare_scaled box matrix left right first last coordinates original horizontalBounds verticalBounds
      horizontal_eq vertical_eq firstPositive lastPositive leftImage rightImage independent afterZero beforeOne =
      let floor := scaledFloor matrix left right first last
      let positive := scaledFloor_pos matrix left right first last firstPositive lastPositive independent
      let uniform := image_floor_of_scaled box matrix left right first last coordinates original
        firstPositive lastPositive leftImage rightImage independent afterZero beforeOne
      let retained := ofBounds box (coordinates 0) (coordinates 1) horizontalBounds verticalBounds
        horizontal_eq vertical_eq floor positive uniform
      ⟨retained, ofBounds_vertices box (coordinates 0) (coordinates 1) horizontalBounds verticalBounds
        horizontal_eq vertical_eq floor positive uniform⟩ := rfl

/-- The complete scaled-ray preparation retains its supplied caches and original grid-constructor branch. -/
theorem prepare_scaled_original (box : Box) (matrix : Matrix2 Rational) (left right : Point Rational)
    (first last : Rational) (coordinates : VectorData (Sparse Rational 2) 2)
    (original : Realization matrix left right coordinates) (horizontalBounds verticalBounds : Horner)
    (horizontal_eq : horizontalBounds = Sparse.Bounds.bounds (coordinates 0) box.normSqBound)
    (vertical_eq : verticalBounds = Sparse.Bounds.bounds (coordinates 1) box.normSqBound)
    (firstPositive : 0 < first) (lastPositive : 0 < last)
    (leftImage : Point.Vector.transform matrix left = Point.Vector.scale first left)
    (rightImage : Point.Vector.transform matrix right = Point.Vector.scale last right)
    (independent : left.x * right.y - left.y * right.x ≠ 0)
    (afterZero : 0 ≤ box.xLower) (beforeOne : box.xUpper ≤ 1) :
    prepare_scaled box matrix left right first last coordinates original horizontalBounds verticalBounds
      horizontal_eq vertical_eq firstPositive lastPositive leftImage rightImage independent afterZero beforeOne =
      let floor := scaledFloor matrix left right first last
      let positive := scaledFloor_pos matrix left right first last firstPositive lastPositive independent
      let uniform := image_floor_of_scaled box matrix left right first last coordinates original
        firstPositive lastPositive leftImage rightImage independent afterZero beforeOne
      let retained := ofBounds box (coordinates 0) (coordinates 1) horizontalBounds verticalBounds
        horizontal_eq vertical_eq floor positive uniform
      ⟨retained, ofBounds_vertices box (coordinates 0) (coordinates 1) horizontalBounds verticalBounds
        horizontal_eq vertical_eq floor positive uniform⟩ :=
  prepare_scaled_eq box matrix left right first last coordinates original horizontalBounds verticalBounds
    horizontal_eq vertical_eq firstPositive lastPositive leftImage rightImage independent afterZero beforeOne

end Corner

end Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix

end
