module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid
public import Purelib.LinearAlgebra.Coordinates2.Matrix.Interpolation
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Plane.Point.Vector.Matrix
public import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions

/-!
# Polynomial matrix interpolation grids

The coordinate, value and initial-partial laws retain the original matrix
and tangent tables. The actual whole-box coefficient bounds derive the
positive image floor for their prepared grid.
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

/-- Materialize the two actual interpolation coordinates from the same supplied matrix and tangent tables.

The first box coordinate is the interpolation parameter. Each actual
matrix table and tangent table is adopted before these two coordinate
polynomials are produced; no metric, frame, leaf or scan is reconstructed.
-/
def coefficients (matrix : Matrix2 (Sparse Rational 2)) (vector : Point (Sparse Rational 2)) :
    VectorData (Sparse Rational 2) 2 :=
  let time := Sparse.atom (0 : Fin 2)
  let complement := Sparse.sub (Sparse.constant 1) time
  let horizontal := Sparse.add (Sparse.mul matrix.a vector.x) (Sparse.mul matrix.b vector.y)
  let vertical := Sparse.add (Sparse.mul matrix.c vector.x) (Sparse.mul matrix.d vector.y)
  .cons (Sparse.add (Sparse.mul complement vector.x) (Sparse.mul time horizontal))
    (.cons (Sparse.add (Sparse.mul complement vector.y) (Sparse.mul time vertical)) .nil)

/-- Both retained coordinate tables read the same actual matrix interpolation on its original tangent field. -/
theorem coefficients_value (matrix : Matrix2 (Sparse Rational 2)) (vector : Point (Sparse Rational 2))
    (point : Canonical) :
    image (coefficients matrix vector 0) (coefficients matrix vector 1) point =
      let input := environment (⟨point.re, point.im⟩ : Point Rational)
      let actualMatrix := Matrix2.map (fun table : Sparse Rational 2 => table.eval input) matrix
      let actualVector : Point Rational := ⟨vector.x.eval input, vector.y.eval input⟩
      Point.Vector.transform (Matrix2.identityInterpolation actualMatrix point.re) actualVector := by
  apply Point.ext
  all_goals
    dsimp only [image, coefficients, Purelib.Data.Vector.get]
    repeat first
      | rewrite [Sparse.eval_add]
      | rewrite [Sparse.eval_mul]
      | rewrite [Sparse.eval_sub]
      | rewrite [Sparse.eval_constant]
      | rewrite [Sparse.eval_atom]
    rewrite [Point.environment_zero]
    dsimp only [Point.Vector.transform, Matrix2.identityInterpolation, Matrix2.add,
      Matrix2.scalarScale, Matrix2.identity, Matrix2.map]
    ring1

/-- Geometric coordinate readbacks retain the same original matrix and tangent polynomial parents.

The coordinate tables may be independently retained. Their actual values
must be the same matrix interpolation at every supplied parameter point;
no scan, source integral or winding equality is part of this relation.
-/
abbrev Realization (matrix : Matrix2 (Sparse Rational 2)) (vector : Point (Sparse Rational 2))
    (coordinates : VectorData (Sparse Rational 2) 2) : Prop :=
  ∀ point, image (coordinates 0) (coordinates 1) point =
    let input := environment (⟨point.re, point.im⟩ : Point Rational)
    let actualMatrix := Matrix2.map (fun table : Sparse Rational 2 => table.eval input) matrix
    let actualVector : Point Rational := ⟨vector.x.eval input, vector.y.eval input⟩
    Point.Vector.transform (Matrix2.identityInterpolation actualMatrix point.re) actualVector

/-- Actual whole-box scalar bounds for the same matrix entries and tangent coordinates.

The positive numerical floors and identity bounds are supplied separately.
These pointwise inequalities concern retained polynomial evaluations, not
an assumed homotopy clearance, scan count or integral balance.
-/
abbrev Bounds (box : Box) (matrix : Matrix2 (Sparse Rational 2)) (vector : Point (Sparse Rational 2))
    (lowerA lowerD vectorFloor upper : Rational) : Prop :=
  ∀ point, box.Contains point →
    let input := environment (⟨point.re, point.im⟩ : Point Rational)
    let actualMatrix := Matrix2.map (fun table : Sparse Rational 2 => table.eval input) matrix
    let actualVector : Point Rational := ⟨vector.x.eval input, vector.y.eval input⟩
    lowerA ≤ actualMatrix.a ∧ lowerD ≤ actualMatrix.d ∧ actualMatrix.b * actualMatrix.c ≤ 0 ∧
      vectorFloor ≤ actualVector.x ^ 2 + actualVector.y ^ 2 ∧
      actualMatrix.a ^ 2 + actualMatrix.b ^ 2 + actualMatrix.c ^ 2 + actualMatrix.d ^ 2 ≤ upper

/-- True matrix and tangent bounds derive the original image-floor predicate for the supplied coordinate caches. -/
theorem image_floor (box : Box) (matrix : Matrix2 (Sparse Rational 2)) (vector : Point (Sparse Rational 2))
    (coordinates : VectorData (Sparse Rational 2) 2) (original : Realization matrix vector coordinates)
    (lowerA lowerD vectorFloor upper : Rational) (nonnegativeA : 0 ≤ lowerA) (nonnegativeD : 0 ≤ lowerD)
    (identityA : lowerA ≤ 1) (identityD : lowerD ≤ 1) (vectorNonnegative : 0 ≤ vectorFloor)
    (afterZero : 0 ≤ box.xLower) (beforeOne : box.xUpper ≤ 1)
    (bounds : Bounds box matrix vector lowerA lowerD vectorFloor upper) :
    ImageFloor (coordinates 0) (coordinates 1) box ((lowerA * lowerD) ^ 2 * vectorFloor / (2 + upper)) := by
  intro point inside
  let input := environment (⟨point.re, point.im⟩ : Point Rational)
  let actualMatrix := Matrix2.map (fun table : Sparse Rational 2 => table.eval input) matrix
  let actualVector : Point Rational := ⟨vector.x.eval input, vector.y.eval input⟩
  have supplied := bounds point inside
  have scaleInside : 0 ≤ point.re ∧ point.re ≤ 1 :=
    ⟨afterZero.trans inside.1, inside.2.1.trans beforeOne⟩
  have paid := Matrix2.identityInterpolation_normSq_lower actualMatrix actualVector point.re
    lowerA lowerD vectorFloor upper scaleInside nonnegativeA nonnegativeD identityA identityD
    supplied.1 supplied.2.1 supplied.2.2.1 vectorNonnegative supplied.2.2.2.1 supplied.2.2.2.2
  have actual := original point
  have kept := congrArg (fun retained : Point Rational => retained.x ^ 2 + retained.y ^ 2) actual
  exact paid.trans_eq kept.symm

/-- Positive input floors and a nonnegative squared-entry bound make the interpolation floor strictly positive. -/
theorem floor_positive (lowerA lowerD vectorFloor upper : Rational) (positiveA : 0 < lowerA)
    (positiveD : 0 < lowerD) (vectorPositive : 0 < vectorFloor) (upperNonnegative : 0 ≤ upper) :
    0 < (lowerA * lowerD) ^ 2 * vectorFloor / (2 + upper) :=
  Field.div_pos_direct
    (Arithmetic.mul_pos_direct
      (Arithmetic.exact_rational_sq_pos (Arithmetic.mul_pos_direct positiveA positiveD).ne') vectorPositive)
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) upperNonnegative)

/-- Construct the original leaf and scan bank from supplied actual interpolation-coordinate and coefficient caches.

The original matrix and tangent tables determine the genuine image floor.
Both cached coordinate tables and their two Horner bounds remain supplied
objects, and the original grid constructor captures them outside its leaf
producer. No desired boundary, turn, reference or Euler relation is assumed.
-/
def prepare (box : Box) (matrix : Matrix2 (Sparse Rational 2)) (vector : Point (Sparse Rational 2))
    (coordinates : VectorData (Sparse Rational 2) 2) (original : Realization matrix vector coordinates)
    (horizontalBounds verticalBounds : Horner)
    (horizontal_eq : horizontalBounds = Sparse.Bounds.bounds (coordinates 0) box.normSqBound)
    (vertical_eq : verticalBounds = Sparse.Bounds.bounds (coordinates 1) box.normSqBound)
    (lowerA lowerD vectorFloor upper : Rational) (positiveA : 0 < lowerA) (positiveD : 0 < lowerD)
    (vectorPositive : 0 < vectorFloor) (upperNonnegative : 0 ≤ upper)
    (identityA : lowerA ≤ 1) (identityD : lowerD ≤ 1)
    (afterZero : 0 ≤ box.xLower) (beforeOne : box.xUpper ≤ 1)
    (bounds : Bounds box matrix vector lowerA lowerD vectorFloor upper) :
    {retained : Prepared box (coordinates 0) (coordinates 1) horizontalBounds verticalBounds
      ((lowerA * lowerD) ^ 2 * vectorFloor / (2 + upper)) // CanonicalVertices retained} :=
  let positive := floor_positive lowerA lowerD vectorFloor upper positiveA positiveD vectorPositive upperNonnegative
  let uniform := image_floor box matrix vector coordinates original lowerA lowerD vectorFloor upper
    positiveA.le positiveD.le identityA identityD vectorPositive.le afterZero beforeOne bounds
  let retained := ofBounds box (coordinates 0) (coordinates 1) horizontalBounds verticalBounds
    horizontal_eq vertical_eq ((lowerA * lowerD) ^ 2 * vectorFloor / (2 + upper)) positive uniform
  ⟨retained, ofBounds_vertices box (coordinates 0) (coordinates 1) horizontalBounds verticalBounds
    horizontal_eq vertical_eq ((lowerA * lowerD) ^ 2 * vectorFloor / (2 + upper)) positive uniform⟩

end Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source)
open Purelib.Data renaming Vector → VectorData

/-- The same retained square-cleared matrix composition reads its actual interpolation on the original ray field.

Both original matrix-row Sources, the shared clearing, the retained point
Source and the supplied coordinate realization remain operands. Their
actual factory and pointwise value equations give the positive clearing
and whole interpolation action without constructing a map, grid or scan.
-/
theorem composed_value (matrix : Matrix2 (RationalFunction 2))
    (first : Source (Matrix2.RationalFunctions.row matrix false))
    (last : Source (Matrix2.RationalFunctions.row matrix true))
    (retained : Sparse Rational 2 × Matrix2 (Sparse Rational 2))
    (retainedOriginal : retained = Matrix2.RationalFunctions.squareCoefficients matrix first last)
    {pointCoordinates : Fin 2 → RationalFunction 2} (pointSource : Source pointCoordinates)
    (composed : Matrix2 (Sparse Rational 2))
    (composedOriginal : composed = Matrix2.map
      (fun table => table.compose (VectorData.cons pointSource.first (.cons pointSource.second .nil)).get)
      retained.2)
    (rays : Point (Sparse Rational 2)) (coordinates : VectorData (Sparse Rational 2) 2)
    (original : Realization composed rays coordinates)
    (parameters : Canonical) (point vector : Point Rational)
    (unitDenominator : pointSource.denominator.eval
      (environment (⟨parameters.re, parameters.im⟩ : Point Rational)) = 1)
    (pointOriginal : ∀ axis, (pointCoordinates axis).eval
      (environment (⟨parameters.re, parameters.im⟩ : Point Rational)) = environment point axis)
    (vectorOriginal :
      (⟨rays.x.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational)),
        rays.y.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational))⟩ : Point Rational) = vector)
    (defined : Matrix2.RationalFunctions.Defined matrix (environment point)) :
    0 < retained.1.eval (environment point) ^ 2 ∧
      image (coordinates 0) (coordinates 1) parameters =
        Point.Vector.transform
          (Matrix2.identityInterpolation
            (Matrix2.map (fun table => table.eval (environment point)) retained.2) parameters.re) vector := by
  have actual := Matrix2.RationalFunctions.squareCoefficients_compose_value matrix first last
    retained retainedOriginal pointSource composed composedOriginal
    (environment (⟨parameters.re, parameters.im⟩ : Point Rational)) (environment point)
    unitDenominator pointOriginal defined
  have shared : Matrix2.map (fun table => table.eval (environment point)) retained.2 =
      Matrix2.scalarScale (retained.1.eval (environment point) ^ 2)
        (Matrix2.RationalFunctions.eval (environment point) matrix) := by
    cases retainedOriginal
    exact Matrix2.RationalFunctions.squareCoefficients_value matrix first last (environment point) defined
  have reading := original parameters
  change image (coordinates 0) (coordinates 1) parameters =
    Point.Vector.transform
      (Matrix2.identityInterpolation
        (Matrix2.map (fun table => table.eval
          (environment (⟨parameters.re, parameters.im⟩ : Point Rational))) composed) parameters.re)
      (⟨rays.x.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational)),
        rays.y.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational))⟩ : Point Rational) at reading
  rewrite [actual.2.trans shared.symm, vectorOriginal] at reading
  exact ⟨actual.1, reading⟩

/-- The original interpolation coordinate has zero derivative in the other original parameter direction. -/
private theorem interpolation_partial (input : Fin 2 → Rational) :
    (Sparse.derivative 1 (Sparse.atom (0 : Fin 2))).eval input = 0 := by
  have actual := RationalFunction.derivative_eval_coordinate input 0 1
  change ((RationalFunction.ofPolynomial (Sparse.atom 0)).derivative 1).eval
    input = 0 at actual
  rewrite [RationalFunction.derivative_eval_ofPolynomial] at actual
  exact actual

/-- The initial boundary of the same matrix interpolation has zero transverse first partial for its constant ray.

The original polynomial matrix and original ray remain the only input
owners. Both coordinate tables are the existing coefficient construction;
the derivative follows their actual sparse product formulas at the initial
interpolation value. No determinant, scanner, source or boundary-turn
hypothesis supplies this first-jet identity.
-/
theorem coefficients_initial_partial (matrix : Matrix2 (Sparse Rational 2)) (ray : Point Rational)
    (time : Rational) (axis : Fin 2) :
    (Sparse.derivative 1 ((coefficients matrix
      (⟨Sparse.constant ray.x, Sparse.constant ray.y⟩ : Point (Sparse Rational 2))) axis)).eval
      (environment (⟨0, time⟩ : Point Rational)) = 0 := by
  have positions : ∀ axis : Fin 2, axis = 0 ∨ axis = 1 := by decide
  rcases positions axis with rfl | rfl
  all_goals
    dsimp only [coefficients, Purelib.Data.Vector.get]
    repeat first
      | rewrite [Sparse.eval_partial_add]
      | rewrite [Sparse.eval_partial_mul]
      | rewrite [Sparse.eval_partial_sub]
      | rewrite [Sparse.eval_partial_constant]
      | rewrite [interpolation_partial]
      | rewrite [Sparse.eval_add]
      | rewrite [Sparse.eval_mul]
      | rewrite [Sparse.eval_sub]
      | rewrite [Sparse.eval_constant]
      | rewrite [Sparse.eval_atom]
    rewrite [Point.environment_zero]
    ring1

end Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Data renaming Vector → VectorData

/-- The zero interpolation side reads the same original tangent polynomial field.

The matrix, tangent tables and coordinate realization retain their actual
parents. Specializing the identity interpolation at a point with zero
first coordinate removes only the matrix action; the varying tangent
field remains evaluated at that same point.
-/
theorem reference_image {matrix : Matrix2 (Sparse Rational 2)} {vector : Point (Sparse Rational 2)}
    {coordinates : VectorData (Sparse Rational 2) 2} (original : Realization matrix vector coordinates)
    (point : Canonical) (zero : point.re = 0) :
    image (coordinates 0) (coordinates 1) point =
      (⟨vector.x.eval (environment (⟨point.re, point.im⟩ : Point Rational)),
        vector.y.eval (environment (⟨point.re, point.im⟩ : Point Rational))⟩ : Point Rational) := by
  let input := environment (⟨point.re, point.im⟩ : Point Rational)
  let action := Matrix2.map (fun table : Sparse Rational 2 => table.eval input) matrix
  let tangent : Point Rational := ⟨vector.x.eval input, vector.y.eval input⟩
  have actual := original point
  change image (coordinates 0) (coordinates 1) point =
    Point.Vector.transform (Matrix2.identityInterpolation action point.re) tangent at actual
  exact actual.trans ((congrArg
    (fun amount => Point.Vector.transform (Matrix2.identityInterpolation action amount) tangent) zero).trans
      ((congrArg (fun retained => Point.Vector.transform retained tangent)
        (Matrix2.identityInterpolation_zero action)).trans (Point.Vector.transform_identity tangent)))

end Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix

end
