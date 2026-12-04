module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix.Strip
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix.Corner
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.LinearAlgebra.Coordinates2.Matrix.Interpolation
import Purelib.Geometry.Plane.Point.Affine
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.HalfPlane
import Purelib.Topology.Surface.Triangulation.Quadrilateral

/-!
# Positive scalar matrix strips

A positive scalar coefficient transforms an original ray along its
strip. The original floor, prepared leaf and connector readings
retain the supplied polynomial coordinates.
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

namespace Strip

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Rational.Box.Gaussian

section Scaling

/-- The actual positive scalar interpolation reads the same original ray throughout its whole strip. -/
theorem scale_value (factor : Rational) (vector : Point Rational) (time : Rational) :
    Point.Vector.transform (Matrix2.identityInterpolation (Matrix2.scalarScale factor Matrix2.identity) time)
      vector = Point.Vector.scale ((1 - time) + time * factor) vector := by
  apply Matrix2.identityInterpolation_eigenray
  apply Point.ext <;> dsimp only [Point.Vector.transform, Matrix2.scalarScale, Matrix2.identity,
    Point.Vector.scale] <;> ring1

/-- A nonzero actual vector has a nonzero coordinate at its original retained pivot. -/
private theorem pivot_nonzero (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    Point.Vector.Pivot.coordinate (Point.Vector.Pivot.axis vector) vector ≠ 0 := by
  intro zero
  have selected := Point.Vector.Pivot.normSq_le_twice_selected vector
  rewrite [zero] at selected
  have upper : vector.x ^ 2 + vector.y ^ 2 ≤ 0 := selected.trans_eq (by ring1)
  have first : vector.x ^ 2 ≤ vector.x ^ 2 + vector.y ^ 2 :=
    (show vector.x ^ 2 = vector.x ^ 2 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.sq_nonneg_direct _))
  have last : vector.y ^ 2 ≤ vector.x ^ 2 + vector.y ^ 2 :=
    (show vector.y ^ 2 = 0 + vector.y ^ 2 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) (Basic.le_refl _))
  have xZero := (Arithmetic.sq_eq_zero_direct vector.x).mp
    (Basic.le_antisymm _ _ (first.trans upper) (Arithmetic.sq_nonneg_direct _))
  have yZero := (Arithmetic.sq_eq_zero_direct vector.y).mp
    (Basic.le_antisymm _ _ (last.trans upper) (Arithmetic.sq_nonneg_direct _))
  exact nonzero (Point.ext xZero yZero)

/-- The same actual ray and positive endpoint factor determine the strip's quantitative scan floor. -/
def scaleFloor (factor : Rational) (vector : Point Rational) : Rational :=
  (min 1 factor * Point.Vector.Pivot.coordinate (Point.Vector.Pivot.axis vector) vector) ^ 2

/-- The positive endpoint factors bound every convex scalar interpolation on the original unit interval. -/
private theorem scale_lower (factor time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    min 1 factor ≤ (1 - time) + time * factor := by
  have complement : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct inside.2
  have first := Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_left 1 factor) complement
  have last := Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_right 1 factor) inside.1
  exact (show min 1 factor = (1 - time) * min 1 factor + time * min 1 factor by ring1).trans_le
    ((Arithmetic.add_le_add_direct first last).trans_eq (by ring1))

/-- Construct the original strip from its same nonzero ray and genuine positive scalar endpoint action.

The retained coordinate bank realizes the full scalar matrix interpolation.
Its original pivot and the actual minimum endpoint factor derive a strict
signed coordinate floor, so the existing positive or negative constructor
builds only the missing six paths and comparisons, without changing any
coordinate signs or supplying a turn or image-floor conclusion.
-/
def prepare_scale (box : Box) (factor : Rational) (positive : 0 < factor) (vector : Point Rational)
    (nonzero : vector ≠ ⟨0, 0⟩) (coordinates : VectorData (Sparse Rational 2) 2)
    (original : Realization (fun _ => Matrix2.scalarScale factor Matrix2.identity) vector coordinates)
    (initial : box.xLower = 0) (terminal : box.xUpper ≤ 1) :
    {retained : LeafData (coordinates 0) (coordinates 1) box (scaleFloor factor vector) //
      retained.vertices = vertices box} := by
  let imaginary := Point.Vector.Pivot.axis vector
  let coordinate := Point.Vector.Pivot.coordinate imaginary vector
  let lower := min 1 factor * coordinate
  have minimumPositive : 0 < min 1 factor := Basic.lt_min (by decide) positive
  have atStart : image (coordinates 0) (coordinates 1) (vertices box 0) = vector :=
    reference_image original (vertices box 0) ((congrArg Canonical.re (vertices_get box 0)).trans initial)
  have selected : Point.Vector.Pivot.axis (image (coordinates 0) (coordinates 1) (vertices box 0)) = imaginary :=
    congrArg Point.Vector.Pivot.axis atStart
  have reading (point : Canonical) :
      Point.Vector.Pivot.coordinate imaginary (image (coordinates 0) (coordinates 1) point) =
        ((1 - point.re) + point.re * factor) * coordinate := by
    have actual := (original point).trans (scale_value factor vector point.re)
    have scalar := congrArg (Point.Vector.Pivot.coordinate imaginary) actual
    have scaled (axis : Bool) (scalar : Rational) :
        Point.Vector.Pivot.coordinate axis (Point.Vector.scale scalar vector) =
          scalar * Point.Vector.Pivot.coordinate axis vector := by
      cases axis <;> rfl
    exact scalar.trans (scaled imaginary _)
  have interpolationBound (point : Canonical) (inside : box.Contains point) :
      min 1 factor ≤ (1 - point.re) + point.re * factor :=
    scale_lower factor point.re ⟨initial.symm.trans_le inside.1, inside.2.1.trans terminal⟩
  by_cases coordinatePositive : 0 < coordinate
  · have lowerPositive : 0 < lower := Arithmetic.mul_pos_direct minimumPositive coordinatePositive
    have bounded : ∀ point, box.Contains point → lower ≤
        Point.Vector.Pivot.coordinate imaginary (image (coordinates 0) (coordinates 1) point) := by
      intro point inside
      exact (Arithmetic.mul_le_mul_of_nonneg_right_direct (interpolationBound point inside)
        coordinatePositive.le).trans_eq (reading point).symm
    exact ⟨ofCoordinateLower (coordinates 0) (coordinates 1) box imaginary lower lowerPositive selected bounded,
      ofCoordinateLower_vertices (coordinates 0) (coordinates 1) box imaginary lower lowerPositive selected bounded⟩
  · have nonpositive : coordinate ≤ 0 := Arithmetic.le_of_not_gt_direct coordinatePositive
    have coordinateNegative : coordinate < 0 := ⟨nonpositive, fun nonnegative =>
      pivot_nonzero vector nonzero (Basic.le_antisymm _ _ nonpositive nonnegative)⟩
    have negativePositive : 0 < -coordinate :=
      (show (0 : Rational) = -0 by ring1).trans_lt (Arithmetic.neg_lt_neg_direct coordinateNegative)
    have upperPositive : 0 < -lower :=
      (Arithmetic.mul_pos_direct minimumPositive negativePositive).trans_eq (by dsimp only [lower]; ring1)
    have bounded : ∀ point, box.Contains point →
        Point.Vector.Pivot.coordinate imaginary (image (coordinates 0) (coordinates 1) point) ≤ -(-lower) := by
      intro point inside
      have paid := Arithmetic.mul_le_mul_of_nonneg_right_direct (interpolationBound point inside)
        negativePositive.le
      have negated := Arithmetic.neg_le_neg_direct paid
      have before : ((1 - point.re) + point.re * factor) * coordinate =
          -(((1 - point.re) + point.re * factor) * -coordinate) := by ring1
      have after : -(min 1 factor * -coordinate) = -(-lower) := by
        dsimp only [lower]
        ring1
      exact (reading point).trans_le (before.trans_le (negated.trans_eq after))
    let retained := ofCoordinateUpper (coordinates 0) (coordinates 1) box imaginary (-lower)
      upperPositive selected bounded
    have floorOriginal : (-lower) ^ 2 = scaleFloor factor vector := by
      dsimp only [scaleFloor, lower, coordinate, imaginary]
      ring1
    exact Eq.ndrec (motive := fun floor =>
      {retained : LeafData (coordinates 0) (coordinates 1) box floor // retained.vertices = vertices box})
      ⟨retained, ofCoordinateUpper_vertices (coordinates 0) (coordinates 1) box imaginary (-lower)
        upperPositive selected bounded⟩ floorOriginal

/-- Read the same canonical parameter vertices from the retained positive-scaling strip, without exposing its branch. -/
theorem prepare_scale_vertices (box : Box) (factor : Rational) (positive : 0 < factor) (vector : Point Rational)
    (nonzero : vector ≠ ⟨0, 0⟩) (coordinates : VectorData (Sparse Rational 2) 2)
    (original : Realization (fun _ => Matrix2.scalarScale factor Matrix2.identity) vector coordinates)
    (initial : box.xLower = 0) (terminal : box.xUpper ≤ 1) :
    (prepare_scale box factor positive vector nonzero coordinates original initial terminal).val.vertices =
      vertices box :=
  (prepare_scale box factor positive vector nonzero coordinates original initial terminal).property

end Scaling

open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Topology.Surface.Triangulation.Quadrilateral (disk)

/-- A retained scalar strip derives its whole connector geometry and original sample, lift, cut and raw readings.

Both connector orientations use the same supplied coordinate realization,
leaf and canonical vertices. Its original source sample supplies the ray
and positive length; the genuine scalar interpolation and stored whole-leaf
products determine the original scan, without a whole-value, winding or
turn premise and without preparing another path or normalization cache.
-/
theorem scale_connector_readings {box : Box} {coordinates : VectorData (Sparse Rational 2) 2}
    {floor : Rational} (factor : Rational) (positive : 0 < factor) (vector : Point Rational)
    (original : Realization (fun _ => Matrix2.scalarScale factor Matrix2.identity) vector coordinates)
    (retained : LeafData (coordinates 0) (coordinates 1) box floor)
    (canonical : retained.vertices = vertices box) (initial : box.xLower = 0) (terminal : box.xUpper = 1)
    {rawEdge : PolynomialEdge} {rawTime : Rational}
    (sample : Path.Sample rawEdge (1 : Rational) rawTime)
    (sourceOriginal : (⟨vector.x, vector.y⟩ : Pair Rational 1) = Path.value rawEdge 1 rawTime)
    (reversed : Bool) :
    let edge := path retained.originalPaths (.boundary (if reversed then ⟨0, by decide⟩ else ⟨2, by decide⟩))
    let actual :=
      comparison retained.originalComparisons (.boundary (if reversed then ⟨0, by decide⟩ else ⟨2, by decide⟩))
    (∀ time, Path.value edge 1 time =
      Pair.scale (((1 - (if reversed then 1 - time else time)) +
        (if reversed then 1 - time else time) * factor) * sample.length) sample.direction.value) ∧
      actual.traversal.initial.direction = sample.direction ∧
      actual.traversal.terminal.direction = sample.direction ∧
      actual.traversal.crossings = 0 ∧
      actual.traversal.turn = Lifted.zero actual.traversal.positive ∧
      edge.doubledWinding = Path.Winding.quarterPhase edge edge.stop -
        Path.Winding.quarterPhase edge edge.start + 4 * actual.traversal.crossings ∧
      Path.Winding.quarterPhase edge edge.stop = Path.Winding.quarterPhase edge edge.start ∧
      edge.doubledWinding = 0 := by
  let slot : Slot disk := .boundary (if reversed then ⟨0, by decide⟩ else ⟨2, by decide⟩)
  let edge := path retained.originalPaths slot
  let actual := comparison retained.originalComparisons slot
  have source := sourceOriginal.trans sample.source_eq
  have whole (time : Rational) : Path.value edge 1 time =
      Pair.scale (((1 - (if reversed then 1 - time else time)) +
        (if reversed then 1 - time else time) * factor) * sample.length) sample.direction.value := by
    have geometry := (connector_value original retained canonical initial terminal reversed time).trans
      (congrArg (fun ray : Point Rational => (⟨ray.x, ray.y⟩ : Pair Rational 1))
        (scale_value factor vector (if reversed then 1 - time else time)))
    change Path.value edge 1 time = Pair.scale
      ((1 - (if reversed then 1 - time else time)) + (if reversed then 1 - time else time) * factor)
      (⟨vector.x, vector.y⟩ : Pair Rational 1) at geometry
    exact geometry.trans ((congrArg (Pair.scale
      ((1 - (if reversed then 1 - time else time)) + (if reversed then 1 - time else time) * factor)) source).trans
        (Pair.scale_scale _ _ _))
  have unit := retained.law.2.1 slot
  have factorPositive (time : Rational) (inside : actual.interval.Contains time) :
      0 < ((1 - (if reversed then 1 - time else time)) +
        (if reversed then 1 - time else time) * factor) * sample.length := by
    have bounds : 0 ≤ time ∧ time ≤ 1 :=
      ⟨(actual.start_eq.trans unit.1).symm.trans_le inside.1,
        inside.2.trans_eq (actual.stop_eq.trans unit.2)⟩
    have parameter : 0 ≤ (if reversed then 1 - time else time) ∧
        (if reversed then 1 - time else time) ≤ 1 := by
      cases reversed with
      | false => exact bounds
      | true => exact ⟨Arithmetic.sub_nonneg_direct bounds.2,
          (Arithmetic.sub_le_sub_left_direct bounds.1 1).trans_eq (by ring1)⟩
    exact Arithmetic.mul_pos_direct
      ((Basic.lt_min (by decide) positive).trans_le (scale_lower factor _ parameter)) sample.positive
  have readings := Path.Winding.Comparison.positive_ray_readings actual sample.direction
    (fun time => ((1 - (if reversed then 1 - time else time)) +
      (if reversed then 1 - time else time) * factor) * sample.length) factorPositive
    (fun time _inside => whole time) _ (Grid.leaf_coordinate_products retained slot)
  exact ⟨whole, readings⟩

/-- A supplied positive-parameter bank reads the same retained scalar-strip connectors.

The original leaf, coordinate realization and source sample derive the
whole ray equation. Only its two scalar coordinates pass to the supplied
quadratic parameter; original coordinate products then determine its own
endpoint phases, crossings, full lift and raw winding. No multiplicative
parameter transport or replacement scan is used.
-/
theorem scale_connector_readings_of_comparisons {box : Box}
    {coordinates : VectorData (Sparse Rational 2) 2} {floor parameter : Rational}
    (factor : Rational) (positive : 0 < factor) (vector : Point Rational)
    (original : Realization (fun _ => Matrix2.scalarScale factor Matrix2.identity) vector coordinates)
    (retained : LeafData (coordinates 0) (coordinates 1) box floor)
    (canonical : retained.vertices = vertices box) (initial : box.xLower = 0) (terminal : box.xUpper = 1)
    {rawEdge : PolynomialEdge} {rawTime : Rational}
    (sample : Path.Sample rawEdge (1 : Rational) rawTime)
    (sourceOriginal : (⟨vector.x, vector.y⟩ : Pair Rational 1) = Path.value rawEdge 1 rawTime)
    (supplied : Comparisons retained.originalPaths parameter) (reversed : Bool) :
    let edge := path retained.originalPaths (.boundary (if reversed then ⟨0, by decide⟩ else ⟨2, by decide⟩))
    let actual := comparison supplied (.boundary (if reversed then ⟨0, by decide⟩ else ⟨2, by decide⟩))
    (∀ time, Path.value edge parameter time =
      Pair.scale (((1 - (if reversed then 1 - time else time)) +
        (if reversed then 1 - time else time) * factor) * sample.length)
        (sample.direction.withParameter parameter).value) ∧
      actual.traversal.initial.direction = sample.direction.withParameter parameter ∧
      actual.traversal.terminal.direction = sample.direction.withParameter parameter ∧
      actual.traversal.crossings = 0 ∧
      actual.traversal.turn = Lifted.zero actual.traversal.positive ∧
      edge.doubledWinding = Path.Winding.quarterPhase edge edge.stop -
        Path.Winding.quarterPhase edge edge.start + 4 * actual.traversal.crossings ∧
      Path.Winding.quarterPhase edge edge.stop = Path.Winding.quarterPhase edge edge.start ∧
      edge.doubledWinding = 0 := by
  let slot : Slot disk := .boundary (if reversed then ⟨0, by decide⟩ else ⟨2, by decide⟩)
  let edge := path retained.originalPaths slot
  let actual := comparison supplied slot
  have oldWhole := (scale_connector_readings factor positive vector original retained canonical
    initial terminal sample sourceOriginal reversed).1
  let coordinates := fun point : Pair Rational 1 => (⟨point.re, point.im⟩ : Pair Rational parameter)
  have whole (time : Rational) : Path.value edge parameter time =
      Pair.scale (((1 - (if reversed then 1 - time else time)) +
        (if reversed then 1 - time else time) * factor) * sample.length)
        (sample.direction.withParameter parameter).value := by
    rewrite [Direction.withParameter_value]
    exact congrArg coordinates (oldWhole time)
  have unit := retained.law.2.1 slot
  have factorPositive (time : Rational) (inside : actual.interval.Contains time) :
      0 < ((1 - (if reversed then 1 - time else time)) +
        (if reversed then 1 - time else time) * factor) * sample.length := by
    have bounds : 0 ≤ time ∧ time ≤ 1 :=
      ⟨(actual.start_eq.trans unit.1).symm.trans_le inside.1,
        inside.2.trans_eq (actual.stop_eq.trans unit.2)⟩
    have argument : 0 ≤ (if reversed then 1 - time else time) ∧
        (if reversed then 1 - time else time) ≤ 1 := by
      cases reversed with
      | false => exact bounds
      | true => exact ⟨Arithmetic.sub_nonneg_direct bounds.2,
          (Arithmetic.sub_le_sub_left_direct bounds.1 1).trans_eq (by ring1)⟩
    exact Arithmetic.mul_pos_direct
      ((Basic.lt_min (by decide) positive).trans_le (scale_lower factor _ argument)) sample.positive
  have products := Winding.Comparison.coordinateProducts_of_comparison
    (comparison retained.originalComparisons slot) actual _ (Grid.leaf_coordinate_products retained slot)
  exact ⟨whole, Winding.Comparison.positive_ray_readings actual (sample.direction.withParameter parameter)
    (fun time => ((1 - (if reversed then 1 - time else time)) +
      (if reversed then 1 - time else time) * factor) * sample.length) factorPositive
    (fun time _inside => whole time) _ products⟩

open Purelib.Geometry.Plane.Point

/-- Equal-ray corner coordinates realize the original whole scalar-strip interpolation.

The first coordinate remains the matrix interpolation parameter; the
second is the original ray chord parameter, whose equal endpoints reduce
to the same retained ray. Both supplied cache equations are consumed
without rebuilding a matrix or polynomial coordinate bank.
-/
theorem scale_realization (factor : Rational) (vector : Point Rational) (matrix : Matrix2 Rational)
    (matrixOriginal : matrix = Matrix2.scalarScale factor Matrix2.identity)
    (coordinates : VectorData (Sparse Rational 2) 2)
    (coordinatesOriginal : coordinates = Corner.coefficients matrix vector vector) :
    Realization (fun _ => Matrix2.scalarScale factor Matrix2.identity) vector coordinates := by
  intro point
  have retained := congrArg (fun actual : VectorData (Sparse Rational 2) 2 =>
    image (actual 0) (actual 1) point) coordinatesOriginal
  have coefficient := Corner.coefficients_value matrix vector vector point
  have ray : Point.Affine.affineCombination (1 - point.im) vector point.im vector = vector := by
    apply Point.ext <;> dsimp only [Point.Affine.affineCombination] <;> ring1
  exact retained.trans (coefficient.trans (congrArg₂
    (fun actual ray => Vector.transform (Matrix2.identityInterpolation actual point.re) ray) matrixOriginal ray))

/-- Name the exact existing signed-coordinate strip-leaf cache and its canonical vertices. -/
abbrev ScalePreparation (box : Box) (factor : Rational) (vector : Point Rational)
    (coordinates : VectorData (Sparse Rational 2) 2) :=
  {retained : LeafData (coordinates 0) (coordinates 1) box (scaleFloor factor vector) //
    retained.vertices = vertices box}

end Strip

end Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix

end
