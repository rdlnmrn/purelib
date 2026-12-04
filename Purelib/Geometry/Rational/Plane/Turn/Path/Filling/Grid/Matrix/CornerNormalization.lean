module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix.Corner
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.LinearAlgebra.Coordinates2.Matrix.Interpolation
import Purelib.Geometry.Plane.Point.Affine
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Geometry.Plane.Point.Vector.Matrix

/-!
# Normalized corner grids and their boundary readings

The original endpoint lengths and rays determine the matrix target,
prepared corner and side comparisons. The associated reading keeps
the original endpoint directions, turns and crossings.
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

section Normalization

open Purelib.Data.Rat
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Algebra.Quadratic (Pair)

variable {parameter : Rational} {edge : PolynomialEdge}

/-- Construct the endpoint-normalization matrix from the original scan lengths and supplied original ray inverse.

Both independent positive scale factors are read from the retained samples.
The two-ray basis and its inverse remain supplied caches; no sample, scan,
frame or inverse is reconstructed.
-/
def normalizationMatrix (source : Comparison edge parameter) (left right : Point Rational)
    (basis inverse : Matrix2.Invertible Rational) (inverseOriginal : inverse = basis.inverse) : Matrix2 Rational :=
  Point.Vector.mapOfImages basis inverse inverseOriginal
    (Point.Vector.scale source.traversal.initial.length⁻¹ left)
    (Point.Vector.scale source.traversal.terminal.length⁻¹ right)

/-- Internal complete equation for the opaque normalization matrix and its original inverse operand. -/
private theorem normalizationMatrix_eq (source : Comparison edge parameter) (left right : Point Rational)
    (basis inverse : Matrix2.Invertible Rational) (inverseOriginal : inverse = basis.inverse) :
    normalizationMatrix source left right basis inverse inverseOriginal =
      Point.Vector.mapOfImages basis inverse inverseOriginal
        (Point.Vector.scale source.traversal.initial.length⁻¹ left)
        (Point.Vector.scale source.traversal.terminal.length⁻¹ right) := rfl

/-- The complete normalization matrix retains both original samples, basis and supplied inverse operands. -/
theorem normalizationMatrix_original (source : Comparison edge parameter) (left right : Point Rational)
    (basis inverse : Matrix2.Invertible Rational) (inverseOriginal : inverse = basis.inverse) :
    normalizationMatrix source left right basis inverse inverseOriginal =
      Point.Vector.mapOfImages basis inverse inverseOriginal
        (Point.Vector.scale source.traversal.initial.length⁻¹ left)
        (Point.Vector.scale source.traversal.terminal.length⁻¹ right) :=
  normalizationMatrix_eq source left right basis inverse inverseOriginal

/-- The retained inverse gives the true two endpoint-normalization actions of the supplied matrix. -/
theorem normalization_actions (source : Comparison edge parameter) (left right : Point Rational)
    (basis inverse : Matrix2.Invertible Rational) (inverseOriginal : inverse = basis.inverse)
    (basisOriginal : basis.matrix = ⟨left.x, right.x, left.y, right.y⟩)
    (matrix : Matrix2 Rational)
    (matrixOriginal : matrix = normalizationMatrix source left right basis inverse inverseOriginal) :
    Point.Vector.transform matrix left = Point.Vector.scale source.traversal.initial.length⁻¹ left ∧
      Point.Vector.transform matrix right = Point.Vector.scale source.traversal.terminal.length⁻¹ right := by
  have first := Point.Vector.mapOfImages_left basis inverse inverseOriginal
    (Point.Vector.scale source.traversal.initial.length⁻¹ left)
    (Point.Vector.scale source.traversal.terminal.length⁻¹ right)
  have last := Point.Vector.mapOfImages_right basis inverse inverseOriginal
    (Point.Vector.scale source.traversal.initial.length⁻¹ left)
    (Point.Vector.scale source.traversal.terminal.length⁻¹ right)
  rewrite [basisOriginal] at first last
  exact ⟨(congrArg (fun value => Point.Vector.transform value left) matrixOriginal).trans first,
    (congrArg (fun value => Point.Vector.transform value right) matrixOriginal).trans last⟩

/-- The same original invertible two-ray basis certifies independence without a new choice of rays. -/
theorem normalization_independent (left right : Point Rational) (basis : Matrix2.Invertible Rational)
    (basisOriginal : basis.matrix = ⟨left.x, right.x, left.y, right.y⟩) :
    left.x * right.y - left.y * right.x ≠ 0 := by
  have determinant : basis.matrix.determinant = left.x * right.y - left.y * right.x := by
    rewrite [basisOriginal]
    dsimp only [Matrix2.determinant]
    ring1
  exact fun zero => basis.determinantNonzero (determinant.trans zero)

variable (source : Comparison edge parameter) (left right : Point Rational)
  (basis inverse : Matrix2.Invertible Rational) (inverseOriginal : inverse = basis.inverse)
  (basisOriginal : basis.matrix = ⟨left.x, right.x, left.y, right.y⟩)
  (matrix : Matrix2 Rational)
    (matrixOriginal : matrix = normalizationMatrix source left right basis inverse inverseOriginal)
  (coordinates : VectorData (Sparse Rational 2) 2) (original : Realization matrix left right coordinates)

/-- Prepare the actual normalization homotopy from the original whole scan and all retained polynomial caches.

The true sample lengths give positive eigenray factors, while the supplied
original basis derives independence. The existing scaled-ray constructor
computes the positive image floor and prepares its original leaf bank once.
-/
def prepare_normalized (_raw : ∀ time, Path.value edge parameter time =
      (⟨left.x + time * (right.x - left.x), left.y + time * (right.y - left.y)⟩ : Pair Rational parameter))
    (_unit : source.interval.lower = 0 ∧ source.interval.upper = 1)
    (box : Box) (horizontalBounds verticalBounds : Horner)
    (horizontal_eq : horizontalBounds = Sparse.Bounds.bounds (coordinates 0) box.normSqBound)
    (vertical_eq : verticalBounds = Sparse.Bounds.bounds (coordinates 1) box.normSqBound)
    (afterZero : 0 ≤ box.xLower) (beforeOne : box.xUpper ≤ 1) :
    {retained : Prepared box (coordinates 0) (coordinates 1) horizontalBounds verticalBounds
      (scaledFloor matrix left right source.traversal.initial.length⁻¹ source.traversal.terminal.length⁻¹) //
        CanonicalVertices retained} :=
  prepare_scaled box matrix left right source.traversal.initial.length⁻¹ source.traversal.terminal.length⁻¹
    coordinates original horizontalBounds verticalBounds horizontal_eq vertical_eq
    (Field.inv_pos_direct source.traversal.initial.positive)
    (Field.inv_pos_direct source.traversal.terminal.positive)
    (normalization_actions source left right basis inverse inverseOriginal basisOriginal matrix matrixOriginal).1
    (normalization_actions source left right basis inverse inverseOriginal basisOriginal matrix matrixOriginal).2
    (normalization_independent left right basis basisOriginal) afterZero beforeOne

/-- Internal equality for the opaque normalization constructor and all its original operands. -/
private theorem prepare_normalized_eq (raw : ∀ time, Path.value edge parameter time =
      (⟨left.x + time * (right.x - left.x), left.y + time * (right.y - left.y)⟩ : Pair Rational parameter))
    (unit : source.interval.lower = 0 ∧ source.interval.upper = 1)
    (box : Box) (horizontalBounds verticalBounds : Horner)
    (horizontal_eq : horizontalBounds = Sparse.Bounds.bounds (coordinates 0) box.normSqBound)
    (vertical_eq : verticalBounds = Sparse.Bounds.bounds (coordinates 1) box.normSqBound)
    (afterZero : 0 ≤ box.xLower) (beforeOne : box.xUpper ≤ 1) :
    prepare_normalized source left right basis inverse inverseOriginal basisOriginal matrix matrixOriginal
      coordinates original raw unit box horizontalBounds verticalBounds horizontal_eq vertical_eq afterZero beforeOne =
      prepare_scaled box matrix left right source.traversal.initial.length⁻¹ source.traversal.terminal.length⁻¹
        coordinates original horizontalBounds verticalBounds horizontal_eq vertical_eq
        (Field.inv_pos_direct source.traversal.initial.positive)
        (Field.inv_pos_direct source.traversal.terminal.positive)
        (normalization_actions source left right basis inverse inverseOriginal basisOriginal matrix matrixOriginal).1
        (normalization_actions source left right basis inverse inverseOriginal basisOriginal matrix matrixOriginal).2
        (normalization_independent left right basis basisOriginal) afterZero beforeOne := rfl

/-- The complete normalization preparation is the same original scaled-ray branch with its supplied caches. -/
theorem prepare_normalized_original (raw : ∀ time, Path.value edge parameter time =
      (⟨left.x + time * (right.x - left.x), left.y + time * (right.y - left.y)⟩ : Pair Rational parameter))
    (unit : source.interval.lower = 0 ∧ source.interval.upper = 1)
    (box : Box) (horizontalBounds verticalBounds : Horner)
    (horizontal_eq : horizontalBounds = Sparse.Bounds.bounds (coordinates 0) box.normSqBound)
    (vertical_eq : verticalBounds = Sparse.Bounds.bounds (coordinates 1) box.normSqBound)
    (afterZero : 0 ≤ box.xLower) (beforeOne : box.xUpper ≤ 1) :
    prepare_normalized source left right basis inverse inverseOriginal basisOriginal matrix matrixOriginal
      coordinates original raw unit box horizontalBounds verticalBounds horizontal_eq vertical_eq afterZero beforeOne =
      prepare_scaled box matrix left right source.traversal.initial.length⁻¹ source.traversal.terminal.length⁻¹
        coordinates original horizontalBounds verticalBounds horizontal_eq vertical_eq
        (Field.inv_pos_direct source.traversal.initial.positive)
        (Field.inv_pos_direct source.traversal.terminal.positive)
        (normalization_actions source left right basis inverse inverseOriginal basisOriginal matrix matrixOriginal).1
        (normalization_actions source left right basis inverse inverseOriginal basisOriginal matrix matrixOriginal).2
        (normalization_independent left right basis basisOriginal) afterZero beforeOne :=
  prepare_normalized_eq source left right basis inverse inverseOriginal basisOriginal matrix matrixOriginal
    coordinates original raw unit box horizontalBounds verticalBounds horizontal_eq vertical_eq afterZero beforeOne

/-- The same normalization preparation retains its original canonical parameter vertices. -/
theorem prepare_normalized_vertices (raw : ∀ time, Path.value edge parameter time =
      (⟨left.x + time * (right.x - left.x), left.y + time * (right.y - left.y)⟩ : Pair Rational parameter))
    (unit : source.interval.lower = 0 ∧ source.interval.upper = 1)
    (box : Box) (horizontalBounds verticalBounds : Horner)
    (horizontal_eq : horizontalBounds = Sparse.Bounds.bounds (coordinates 0) box.normSqBound)
    (vertical_eq : verticalBounds = Sparse.Bounds.bounds (coordinates 1) box.normSqBound)
    (afterZero : 0 ≤ box.xLower) (beforeOne : box.xUpper ≤ 1) :
    CanonicalVertices (prepare_normalized source left right basis inverse inverseOriginal basisOriginal matrix
      matrixOriginal coordinates original raw unit box horizontalBounds verticalBounds horizontal_eq vertical_eq
      afterZero beforeOne).val :=
  (prepare_normalized source left right basis inverse inverseOriginal basisOriginal matrix matrixOriginal
    coordinates original raw unit box horizontalBounds verticalBounds horizontal_eq vertical_eq afterZero
      beforeOne).property

include basis inverse inverseOriginal basisOriginal matrix matrixOriginal original

/-- The whole bottom side retains the first original positive endpoint normalization. -/
theorem normalization_bottom (time : Rational) : image (coordinates 0) (coordinates 1) ⟨time, 0⟩ =
    Point.Vector.scale ((1 - time) + time * source.traversal.initial.length⁻¹) left :=
  (bottom original time).trans (Matrix2.identityInterpolation_eigenray matrix left _ time
    (normalization_actions source left right basis inverse inverseOriginal basisOriginal matrix matrixOriginal).1)

/-- The whole descending top retains the independently saved terminal endpoint normalization. -/
theorem normalization_top (time : Rational) : image (coordinates 0) (coordinates 1) ⟨1 - time, 1⟩ =
    Point.Vector.scale (time + (1 - time) * source.traversal.terminal.length⁻¹) right :=
  (top original time).trans
    ((Matrix2.identityInterpolation_eigenray matrix right _ (1 - time)
      (normalization_actions source left right basis inverse inverseOriginal basisOriginal matrix
        matrixOriginal).2).trans
        (congrArg (fun factor => Point.Vector.scale factor right) (by ring1)))

omit basis inverse inverseOriginal basisOriginal matrixOriginal

/-- The whole descending left side is the SAME original raw affine edge with its actual parameter reversal. -/
theorem normalization_left
    (raw : ∀ time, Path.value edge parameter time =
      (⟨left.x + time * (right.x - left.x), left.y + time * (right.y - left.y)⟩ : Pair Rational parameter))
    (time : Rational) : image (coordinates 0) (coordinates 1) ⟨0, 1 - time⟩ =
      (⟨(Path.value edge parameter (1 - time)).re, (Path.value edge parameter (1 - time)).im⟩ : Point Rational) := by
  have linear : Point.Affine.affineCombination (1 - (1 - time)) left (1 - time) right =
      (⟨(Path.value edge parameter (1 - time)).re, (Path.value edge parameter (1 - time)).im⟩ : Point Rational) := by
    rewrite [raw (1 - time)]
    apply Point.ext <;> dsimp only [Point.Affine.affineCombination] <;> ring1
  exact (Corner.left original time).trans linear

include basis inverse inverseOriginal basisOriginal matrixOriginal
omit original

/-- The retained matrix sends both raw endpoints to their SAME original normalized scan directions. -/
theorem normalization_endpoints
    (raw : ∀ time, Path.value edge parameter time =
      (⟨left.x + time * (right.x - left.x), left.y + time * (right.y - left.y)⟩ : Pair Rational parameter))
    (unit : source.interval.lower = 0 ∧ source.interval.upper = 1) :
    Point.Vector.transform matrix left =
      (⟨source.traversal.initial.direction.value.re, source.traversal.initial.direction.value.im⟩ : Point Rational) ∧
    Point.Vector.transform matrix right =
      (⟨source.traversal.terminal.direction.value.re, source.traversal.terminal.direction.value.im⟩ : Point
        Rational) := by
  have before : Path.value edge parameter source.interval.lower = (⟨left.x, left.y⟩ : Pair Rational parameter) :=
    (congrArg (Path.value edge parameter) unit.1).trans ((raw 0).trans (by apply Pair.ext <;> ring1))
  have after : Path.value edge parameter source.interval.upper = (⟨right.x, right.y⟩ : Pair Rational parameter) :=
    (congrArg (Path.value edge parameter) unit.2).trans ((raw 1).trans (by apply Pair.ext <;> ring1))
  have cancel (length : Rational) (positive : 0 < length) (value direction : Pair Rational parameter)
      (same : value = Pair.scale length direction) : Pair.scale length⁻¹ value = direction :=
    (congrArg (Pair.scale length⁻¹) same).trans
      ((Pair.scale_scale length⁻¹ length direction).trans
        ((congrArg (fun scalar => Pair.scale scalar direction)
          (Fraction.Field.inv_mul_cancel length positive.ne')).trans (Pair.scale_one direction)))
  have first := cancel _ source.traversal.initial.positive _ _ (before.symm.trans source.traversal.initial.source_eq)
  have last := cancel _ source.traversal.terminal.positive _ _ (after.symm.trans source.traversal.terminal.source_eq)
  have actions := normalization_actions source left right basis inverse inverseOriginal basisOriginal matrix
    matrixOriginal
  exact ⟨actions.1.trans (Point.ext (congrArg Pair.re first) (congrArg Pair.im first)),
    actions.2.trans (Point.ext (congrArg Pair.re last) (congrArg Pair.im last))⟩

include original

/-- The whole right side joins the actual two retained normalized endpoint directions by their affine chord. -/
theorem normalization_right
    (raw : ∀ time, Path.value edge parameter time =
      (⟨left.x + time * (right.x - left.x), left.y + time * (right.y - left.y)⟩ : Pair Rational parameter))
    (unit : source.interval.lower = 0 ∧ source.interval.upper = 1) (time : Rational) :
    image (coordinates 0) (coordinates 1) ⟨1, time⟩ = Point.Affine.affineCombination (1 - time)
      (⟨source.traversal.initial.direction.value.re, source.traversal.initial.direction.value.im⟩ : Point
        Rational) time
      (⟨source.traversal.terminal.direction.value.re, source.traversal.terminal.direction.value.im⟩ : Point
        Rational) := by
  have linear : Point.Vector.transform matrix (Point.Affine.affineCombination (1 - time) left time right) =
      Point.Affine.affineCombination (1 - time) (Point.Vector.transform matrix left) time
        (Point.Vector.transform matrix right) := by
    apply Point.ext <;> dsimp only [Point.Vector.transform, Point.Affine.affineCombination] <;> ring1
  have endpoints := normalization_endpoints source left right basis inverse inverseOriginal basisOriginal
    matrix matrixOriginal raw unit
  exact (Corner.right original time).trans
    (linear.trans (congrArg₂ (fun first last : Point Rational =>
      Point.Affine.affineCombination (1 - time) first time last) endpoints.1 endpoints.2))

end Normalization

section NormalizationSides

open Purelib.Data.Rat
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.Algebra.Quadratic (Pair)

/-- Derive clearance for an exact retained side of the original endpoint-normalization homotopy.

The original positive sample lengths and independent cached rays derive the
same whole-image floor. The supplied side edge retains its exact coordinate
restriction; no grid, matrix, inverse or original scan is reconstructed.
-/
def normalization_side_clearance {parameter : Rational} {rawEdge : PolynomialEdge}
  (source : Comparison rawEdge parameter) (left right : Point Rational)
  (basis inverse : Matrix2.Invertible Rational) (inverseOriginal : inverse = basis.inverse)
  (basisOriginal : basis.matrix = ⟨left.x, right.x, left.y, right.y⟩)
  (matrix : Matrix2 Rational)
  (matrixOriginal : matrix = normalizationMatrix source left right basis inverse inverseOriginal)
  (coordinates : VectorData (Sparse Rational 2) 2) (realized : Realization matrix left right coordinates)
  (_raw : ∀ time, Path.value rawEdge parameter time =
    (⟨left.x + time * (right.x - left.x), left.y + time * (right.y - left.y)⟩ : Pair Rational parameter))
  (_unit : source.interval.lower = 0 ∧ source.interval.upper = 1)
  (box : Box) (afterZero : 0 ≤ box.xLower) (beforeOne : box.xUpper ≤ 1)
  (side : Fin 4) (edge : PolynomialEdge)
  (edgeOriginal : edge = Grid.segment (coordinates 0) (coordinates 1)
    (WholeSides.start box side) (WholeSides.finish box side))
  (proper : edge.start < edge.stop) : Certificate edge.realPart edge.imagPart ⟨edge.start, edge.stop, proper.le⟩ :=
  segment_clearance (coordinates 0) (coordinates 1) box (WholeSides.start box side)
    (WholeSides.finish box side) edge edgeOriginal proper (WholeSides.start_inside box side)
    (WholeSides.finish_inside box side)
    (scaledFloor matrix left right source.traversal.initial.length⁻¹ source.traversal.terminal.length⁻¹)
    (scaledFloor_pos matrix left right source.traversal.initial.length⁻¹ source.traversal.terminal.length⁻¹
      (Field.inv_pos_direct source.traversal.initial.positive)
      (Field.inv_pos_direct source.traversal.terminal.positive)
      (normalization_independent left right basis basisOriginal))
    (image_floor_of_scaled box matrix left right
      source.traversal.initial.length⁻¹ source.traversal.terminal.length⁻¹ coordinates realized
      (Field.inv_pos_direct source.traversal.initial.positive)
      (Field.inv_pos_direct source.traversal.terminal.positive)
      (normalization_actions source left right basis inverse inverseOriginal basisOriginal matrix matrixOriginal).1
      (normalization_actions source left right basis inverse inverseOriginal basisOriginal matrix matrixOriginal).2
      (normalization_independent left right basis basisOriginal) afterZero beforeOne)

/-- The complete normalization-side certificate is the original segment-clearance branch at the derived floor. -/
private theorem normalization_side_clearance_eq {parameter : Rational} {rawEdge : PolynomialEdge}
  (source : Comparison rawEdge parameter) (left right : Point Rational)
  (basis inverse : Matrix2.Invertible Rational) (inverseOriginal : inverse = basis.inverse)
  (basisOriginal : basis.matrix = ⟨left.x, right.x, left.y, right.y⟩)
  (matrix : Matrix2 Rational)
  (matrixOriginal : matrix = normalizationMatrix source left right basis inverse inverseOriginal)
  (coordinates : VectorData (Sparse Rational 2) 2) (realized : Realization matrix left right coordinates)
  (raw : ∀ time, Path.value rawEdge parameter time =
    (⟨left.x + time * (right.x - left.x), left.y + time * (right.y - left.y)⟩ : Pair Rational parameter))
  (unit : source.interval.lower = 0 ∧ source.interval.upper = 1)
  (box : Box) (afterZero : 0 ≤ box.xLower) (beforeOne : box.xUpper ≤ 1)
  (side : Fin 4) (edge : PolynomialEdge)
  (edgeOriginal : edge = Grid.segment (coordinates 0) (coordinates 1)
    (WholeSides.start box side) (WholeSides.finish box side))
  (proper : edge.start < edge.stop) :
    normalization_side_clearance source left right basis inverse inverseOriginal basisOriginal matrix matrixOriginal
    coordinates realized raw unit box afterZero beforeOne side edge edgeOriginal proper =
      segment_clearance (coordinates 0) (coordinates 1) box (WholeSides.start box side)
        (WholeSides.finish box side) edge edgeOriginal proper (WholeSides.start_inside box side)
        (WholeSides.finish_inside box side)
        (scaledFloor matrix left right source.traversal.initial.length⁻¹ source.traversal.terminal.length⁻¹)
        (scaledFloor_pos matrix left right source.traversal.initial.length⁻¹ source.traversal.terminal.length⁻¹
          (Field.inv_pos_direct source.traversal.initial.positive)
          (Field.inv_pos_direct source.traversal.terminal.positive)
          (normalization_independent left right basis basisOriginal))
        (image_floor_of_scaled box matrix left right
          source.traversal.initial.length⁻¹ source.traversal.terminal.length⁻¹ coordinates realized
          (Field.inv_pos_direct source.traversal.initial.positive)
          (Field.inv_pos_direct source.traversal.terminal.positive)
          (normalization_actions source left right basis inverse inverseOriginal basisOriginal matrix matrixOriginal).1
          (normalization_actions source left right basis inverse inverseOriginal basisOriginal matrix matrixOriginal).2
          (normalization_independent left right basis basisOriginal) afterZero beforeOne) := rfl

/-- The complete normalization-side certificate is the original segment-clearance branch at the derived floor. -/
theorem normalization_side_clearance_original {parameter : Rational} {rawEdge : PolynomialEdge}
  (source : Comparison rawEdge parameter) (left right : Point Rational)
  (basis inverse : Matrix2.Invertible Rational) (inverseOriginal : inverse = basis.inverse)
  (basisOriginal : basis.matrix = ⟨left.x, right.x, left.y, right.y⟩)
  (matrix : Matrix2 Rational)
  (matrixOriginal : matrix = normalizationMatrix source left right basis inverse inverseOriginal)
  (coordinates : VectorData (Sparse Rational 2) 2) (realized : Realization matrix left right coordinates)
  (raw : ∀ time, Path.value rawEdge parameter time =
    (⟨left.x + time * (right.x - left.x), left.y + time * (right.y - left.y)⟩ : Pair Rational parameter))
  (unit : source.interval.lower = 0 ∧ source.interval.upper = 1)
  (box : Box) (afterZero : 0 ≤ box.xLower) (beforeOne : box.xUpper ≤ 1)
  (side : Fin 4) (edge : PolynomialEdge)
  (edgeOriginal : edge = Grid.segment (coordinates 0) (coordinates 1)
    (WholeSides.start box side) (WholeSides.finish box side))
  (proper : edge.start < edge.stop) :
    normalization_side_clearance source left right basis inverse inverseOriginal basisOriginal matrix matrixOriginal
    coordinates realized raw unit box afterZero beforeOne side edge edgeOriginal proper =
      segment_clearance (coordinates 0) (coordinates 1) box (WholeSides.start box side)
        (WholeSides.finish box side) edge edgeOriginal proper (WholeSides.start_inside box side)
        (WholeSides.finish_inside box side)
        (scaledFloor matrix left right source.traversal.initial.length⁻¹ source.traversal.terminal.length⁻¹)
        (scaledFloor_pos matrix left right source.traversal.initial.length⁻¹ source.traversal.terminal.length⁻¹
          (Field.inv_pos_direct source.traversal.initial.positive)
          (Field.inv_pos_direct source.traversal.terminal.positive)
          (normalization_independent left right basis basisOriginal))
        (image_floor_of_scaled box matrix left right
          source.traversal.initial.length⁻¹ source.traversal.terminal.length⁻¹ coordinates realized
          (Field.inv_pos_direct source.traversal.initial.positive)
          (Field.inv_pos_direct source.traversal.terminal.positive)
          (normalization_actions source left right basis inverse inverseOriginal basisOriginal matrix matrixOriginal).1
          (normalization_actions source left right basis inverse inverseOriginal basisOriginal matrix matrixOriginal).2
          (normalization_independent left right basis basisOriginal) afterZero beforeOne) :=
              normalization_side_clearance_eq source left right basis inverse inverseOriginal basisOriginal matrix
              matrixOriginal
    coordinates realized raw unit box afterZero beforeOne side edge edgeOriginal proper

/-- Scan only a missing exact whole side of the same retained normalization homotopy at its original parameter.

All geometric caches remain supplied operands. The original side-clearance
constructor derives the quantitative certificate before the existing
comparison scanner runs once; no winding or output balance is an input.
-/
def compare_normalized_side {parameter : Rational} {rawEdge : PolynomialEdge}
  (source : Comparison rawEdge parameter) (left right : Point Rational)
  (basis inverse : Matrix2.Invertible Rational) (inverseOriginal : inverse = basis.inverse)
  (basisOriginal : basis.matrix = ⟨left.x, right.x, left.y, right.y⟩)
  (matrix : Matrix2 Rational)
  (matrixOriginal : matrix = normalizationMatrix source left right basis inverse inverseOriginal)
  (coordinates : VectorData (Sparse Rational 2) 2) (realized : Realization matrix left right coordinates)
  (raw : ∀ time, Path.value rawEdge parameter time =
    (⟨left.x + time * (right.x - left.x), left.y + time * (right.y - left.y)⟩ : Pair Rational parameter))
  (unit : source.interval.lower = 0 ∧ source.interval.upper = 1)
  (box : Box) (afterZero : 0 ≤ box.xLower) (beforeOne : box.xUpper ≤ 1)
  (side : Fin 4) (edge : PolynomialEdge)
  (edgeOriginal : edge = Grid.segment (coordinates 0) (coordinates 1)
    (WholeSides.start box side) (WholeSides.finish box side))
  (proper : edge.start < edge.stop) : Comparison edge parameter :=
  Comparison.ofClearance edge source.traversal.positive proper
    (normalization_side_clearance source left right basis inverse inverseOriginal basisOriginal matrix matrixOriginal
    coordinates realized raw unit box afterZero beforeOne side edge edgeOriginal proper)

/-- The complete new side comparison retains its actual edge, positive parameter and original clearance factory. -/
private theorem compare_normalized_side_eq {parameter : Rational} {rawEdge : PolynomialEdge}
  (source : Comparison rawEdge parameter) (left right : Point Rational)
  (basis inverse : Matrix2.Invertible Rational) (inverseOriginal : inverse = basis.inverse)
  (basisOriginal : basis.matrix = ⟨left.x, right.x, left.y, right.y⟩)
  (matrix : Matrix2 Rational)
  (matrixOriginal : matrix = normalizationMatrix source left right basis inverse inverseOriginal)
  (coordinates : VectorData (Sparse Rational 2) 2) (realized : Realization matrix left right coordinates)
  (raw : ∀ time, Path.value rawEdge parameter time =
    (⟨left.x + time * (right.x - left.x), left.y + time * (right.y - left.y)⟩ : Pair Rational parameter))
  (unit : source.interval.lower = 0 ∧ source.interval.upper = 1)
  (box : Box) (afterZero : 0 ≤ box.xLower) (beforeOne : box.xUpper ≤ 1)
  (side : Fin 4) (edge : PolynomialEdge)
  (edgeOriginal : edge = Grid.segment (coordinates 0) (coordinates 1)
    (WholeSides.start box side) (WholeSides.finish box side))
  (proper : edge.start < edge.stop) :
    compare_normalized_side source left right basis inverse inverseOriginal basisOriginal matrix matrixOriginal
    coordinates realized raw unit box afterZero beforeOne side edge edgeOriginal proper =
      Comparison.ofClearance edge source.traversal.positive proper
        (normalization_side_clearance source left right basis inverse inverseOriginal basisOriginal matrix
            matrixOriginal
    coordinates realized raw unit box afterZero beforeOne side edge edgeOriginal proper) := rfl

/-- The complete new side comparison retains its actual edge, positive parameter and original clearance factory. -/
theorem compare_normalized_side_original {parameter : Rational} {rawEdge : PolynomialEdge}
  (source : Comparison rawEdge parameter) (left right : Point Rational)
  (basis inverse : Matrix2.Invertible Rational) (inverseOriginal : inverse = basis.inverse)
  (basisOriginal : basis.matrix = ⟨left.x, right.x, left.y, right.y⟩)
  (matrix : Matrix2 Rational)
  (matrixOriginal : matrix = normalizationMatrix source left right basis inverse inverseOriginal)
  (coordinates : VectorData (Sparse Rational 2) 2) (realized : Realization matrix left right coordinates)
  (raw : ∀ time, Path.value rawEdge parameter time =
    (⟨left.x + time * (right.x - left.x), left.y + time * (right.y - left.y)⟩ : Pair Rational parameter))
  (unit : source.interval.lower = 0 ∧ source.interval.upper = 1)
  (box : Box) (afterZero : 0 ≤ box.xLower) (beforeOne : box.xUpper ≤ 1)
  (side : Fin 4) (edge : PolynomialEdge)
  (edgeOriginal : edge = Grid.segment (coordinates 0) (coordinates 1)
    (WholeSides.start box side) (WholeSides.finish box side))
  (proper : edge.start < edge.stop) :
    compare_normalized_side source left right basis inverse inverseOriginal basisOriginal matrix matrixOriginal
    coordinates realized raw unit box afterZero beforeOne side edge edgeOriginal proper =
      Comparison.ofClearance edge source.traversal.positive proper
        (normalization_side_clearance source left right basis inverse inverseOriginal basisOriginal matrix
            matrixOriginal
    coordinates realized raw unit box afterZero beforeOne side edge edgeOriginal proper) :=
        compare_normalized_side_eq source left right basis inverse inverseOriginal basisOriginal matrix matrixOriginal
    coordinates realized raw unit box afterZero beforeOne side edge edgeOriginal proper

end NormalizationSides

section NormalizationReadings

open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path

/-- Both original scans retain the same endpoint directions, cut phases, full lift and raw normalization.

The two polynomial paths and their actual covers remain distinct parents.
This proposition records their geometric reading correspondence without
identifying either complete comparison or replacing a scanner cache.
-/
@[expose] def NormalizationReadings {parameter : Rational} {edge normalizedEdge : PolynomialEdge}
    (source : Comparison edge parameter) (normalized : Comparison normalizedEdge parameter) : Prop :=
  normalized.traversal.initial.direction = source.traversal.initial.direction ∧
  normalized.traversal.terminal.direction = source.traversal.terminal.direction ∧
  Winding.quarterPhase normalizedEdge normalizedEdge.start = Winding.quarterPhase edge edge.start ∧
  Winding.quarterPhase normalizedEdge normalizedEdge.stop = Winding.quarterPhase edge edge.stop ∧
  normalized.traversal.turn = source.traversal.turn ∧
  normalized.traversal.crossings = source.traversal.crossings ∧
  normalizedEdge.doubledWinding = edge.doubledWinding

/-- Positive endpoint scalings of the same original samples determine both endpoint cut phases and signed counts. -/
private theorem endpoint_readings {parameter : Rational} {edge normalizedEdge : PolynomialEdge}
    (source : Comparison edge parameter) (normalized : Comparison normalizedEdge parameter)
    (initial : normalized.traversal.initial.direction = source.traversal.initial.direction)
    (terminal : normalized.traversal.terminal.direction = source.traversal.terminal.direction)
    (turn : normalized.traversal.turn = source.traversal.turn)
    (raw : normalizedEdge.doubledWinding = edge.doubledWinding) : NormalizationReadings source normalized := by
  have first := normalized.traversal.initial.quarterPhase_eq_of_direction_eq source.traversal.initial initial
  have last := normalized.traversal.terminal.quarterPhase_eq_of_direction_eq source.traversal.terminal terminal
  rewrite [normalized.start_eq, source.start_eq] at first
  rewrite [normalized.stop_eq, source.stop_eq] at last
  have counted := congrArg (fun value : Lifted parameter => value.winding)
    (congrArg₂ (fun direction value => Lifted.compose
      (Lifted.positiveTurn source.traversal.positive direction) value) initial turn)
  have crossings := normalized.traversal.final_winding.symm.trans (counted.trans source.traversal.final_winding)
  exact ⟨initial, terminal, first, last, turn, crossings, raw⟩

/-- The independent normalized side reads the same original affine corner, including its endpoint cuts and raw index.

The retained normalization matrix acts by the two actual positive inverse
sample lengths. Its complete polynomial realization identifies the whole
right side, so the original affine endpoint-scaling theorem applies to
both supplied scans for every positive quadratic parameter and sector sign.
-/
theorem normalization_readings {parameter : Rational} {edge normalizedEdge : PolynomialEdge}
    (source : Comparison edge parameter) (left right : Point Rational)
    (basis inverse : Matrix2.Invertible Rational) (inverseOriginal : inverse = basis.inverse)
    (basisOriginal : basis.matrix = ⟨left.x, right.x, left.y, right.y⟩)
    (matrix : Matrix2 Rational)
    (matrixOriginal : matrix = normalizationMatrix source left right basis inverse inverseOriginal)
    (coordinates : VectorData (Sparse Rational 2) 2) (original : Realization matrix left right coordinates)
    (raw : ∀ time, Path.value edge parameter time =
      (⟨left.x + time * (right.x - left.x), left.y + time * (right.y - left.y)⟩ : Pair Rational parameter))
    (unit : source.interval.lower = 0 ∧ source.interval.upper = 1)
    (normalizedOriginal : normalizedEdge = Grid.segment (coordinates 0) (coordinates 1) ⟨1, 0⟩ ⟨1, 1⟩)
    (normalized : Comparison normalizedEdge parameter) : NormalizationReadings source normalized := by
  let first := Point.Vector.transform matrix left
  let last := Point.Vector.transform matrix right
  have actions := normalization_actions source left right basis inverse inverseOriginal basisOriginal
    matrix matrixOriginal
  have firstPositive := Field.inv_pos_direct source.traversal.initial.positive
  have lastPositive := Field.inv_pos_direct source.traversal.terminal.positive
  have rawFirst : Path.value edge parameter source.interval.lower =
      (⟨left.x, left.y⟩ : Pair Rational parameter) := by
    rewrite [unit.1]
    exact (raw 0).trans (Pair.ext (by ring1) (by ring1))
  have rawLast : Path.value edge parameter source.interval.upper =
      (⟨right.x, right.y⟩ : Pair Rational parameter) := by
    rewrite [unit.2]
    exact (raw 1).trans (Pair.ext (by ring1) (by ring1))
  have values (time : Rational) : Path.value normalizedEdge parameter time =
      (⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩ : Pair Rational parameter) := by
    have segment := Grid.segment_value (coordinates 0) (coordinates 1) ⟨1, 0⟩ ⟨1, 1⟩ time
    have point : Affine.line (⟨1, 0⟩ : Canonical) (⟨1, 1⟩ - ⟨1, 0⟩) time = ⟨1, time⟩ := by
      apply Canonical.ext
      · change 1 + (time * (1 - 1) - 0 * (1 - 0)) = 1
        ring1
      · change 0 + (time * (1 - 0) + 0 * (1 - 1)) = time
        ring1
    rewrite [point] at segment
    have rightValue := (Corner.right original time)
    have linear : Point.Vector.transform matrix (Point.Affine.affineCombination (1 - time) left time right) =
        (⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩ : Point Rational) := by
      apply Point.ext <;> dsimp only [first, last, Point.Vector.transform, Point.Affine.affineCombination] <;> ring1
    exact (congrArg (fun edge => Path.value edge parameter time) normalizedOriginal).trans
      ((congrArg (fun value : Pair Rational 1 => (⟨value.re, value.im⟩ : Pair Rational parameter)) segment).trans
        (congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Pair Rational parameter))
          (rightValue.trans linear)))
  have normalizedUnit : normalizedEdge.start = 0 ∧ normalizedEdge.stop = 1 := by
    have retained := Grid.segment_unit (coordinates 0) (coordinates 1) ⟨1, 0⟩ ⟨1, 1⟩
    exact ⟨(congrArg PolynomialEdge.start normalizedOriginal).trans retained.1,
      (congrArg PolynomialEdge.stop normalizedOriginal).trans retained.2⟩
  have normalizedFirst : Path.value normalizedEdge parameter normalized.interval.lower =
      (⟨first.x, first.y⟩ : Pair Rational parameter) := by
    rewrite [normalized.start_eq, normalizedUnit.1]
    exact (values 0).trans (Pair.ext (by ring1) (by ring1))
  have normalizedLast : Path.value normalizedEdge parameter normalized.interval.upper =
      (⟨last.x, last.y⟩ : Pair Rational parameter) := by
    rewrite [normalized.stop_eq, normalizedUnit.2]
    exact (values 1).trans (Pair.ext (by ring1) (by ring1))
  have firstScale : (⟨first.x, first.y⟩ : Pair Rational parameter) =
      Pair.scale source.traversal.initial.length⁻¹ ⟨left.x, left.y⟩ :=
    congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Pair Rational parameter)) actions.1
  have lastScale : (⟨last.x, last.y⟩ : Pair Rational parameter) =
      Pair.scale source.traversal.terminal.length⁻¹ ⟨right.x, right.y⟩ :=
    congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Pair Rational parameter)) actions.2
  have firstDirection := Sample.direction_eq_of_positive_scale source.traversal.initial normalized.traversal.initial
    source.traversal.initial.length⁻¹ firstPositive
    (normalizedFirst.trans (firstScale.trans (congrArg (Pair.scale source.traversal.initial.length⁻¹) rawFirst).symm))
  have lastDirection := Sample.direction_eq_of_positive_scale source.traversal.terminal normalized.traversal.terminal
    source.traversal.terminal.length⁻¹ lastPositive
    (normalizedLast.trans (lastScale.trans (congrArg (Pair.scale source.traversal.terminal.length⁻¹) rawLast).symm))
  have reading := Comparison.readings_eq_of_affine_endpoint_scale source normalized
    ⟨left.x, left.y⟩ ⟨right.x, right.y⟩ ⟨first.x, first.y⟩ ⟨last.x, last.y⟩
    (fun time => congrArg Pair.re (raw time)) (fun time => congrArg Pair.im (raw time))
    (fun time => congrArg Pair.re (values time)) (fun time => congrArg Pair.im (values time))
    (source.start_eq.symm.trans unit.1) (source.stop_eq.symm.trans unit.2)
    normalizedUnit.1 normalizedUnit.2 source.traversal.initial.length⁻¹ source.traversal.terminal.length⁻¹
    firstPositive lastPositive firstScale lastScale (normalization_independent left right basis basisOriginal)
  exact endpoint_readings source normalized firstDirection lastDirection reading.1 reading.2

end NormalizationReadings

end Corner

end Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix

end
