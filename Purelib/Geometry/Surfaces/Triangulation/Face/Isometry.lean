module

public import Purelib.Geometry.Surfaces.Triangulation.Face
public import Purelib.Geometry.Triangles.Metric.Isometry
public import Purelib.Geometry.Triangles.Metric.Similarity
public import Purelib.Polynomial.Dense.Gaussian.Path.Segment.Coordinate
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.Affine
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Algebra.Field.ExplicitField
import Purelib.Tactic.Ring
import Purelib.Data.Gaussian.Basic
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Algebra.Quadratic.Pair.L1
import Purelib.Data.Vector.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Isometric transport of original retained metric faces

The source face, actual target input, target topology face, retained matrix
and original Gram isometry remain indices. Pointwise coordinate equations
include the supplied translation. Construction maps the original triangle
caches, materializes target directions once and adopts source quadrances.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation

open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (transform displacement transform_opposite)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Geometry.Plane.Point.Affine (translationPoint)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Topology.Polygon
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Algebra.Field (ExplicitField)

namespace FaceData

/-- Pointwise agreement of two original coordinate banks through a retained matrix and supplied translation. -/
@[expose] def IsometricPoints (source target : FaceData) (map : Matrix2.Invertible Rational)
    (shift : Point Rational) : Prop :=
  ∀ position : Fin 3, target.points position =
    translationPoint shift.x shift.y (transform map.matrix (source.points position))

end FaceData

namespace Face

variable {vertexCount faceCount targetFaceCount : Nat}
variable {owner : Stokes.Triangulation vertexCount faceCount} {index : Fin faceCount} {source : FaceData}

set_option genInjectivity false in
/-- An isometric realization comparison indexed by its actual original source face and supplied original target inputs.

The topology equation preserves the same ordered face occurrences. The
coordinate equation uses the supplied matrix and translation; the cached
directions and quadrances remain linked to those same original observations.
-/
structure Isometry (original : Face owner index source)
    (targetOwner : Stokes.Triangulation vertexCount targetFaceCount) (targetIndex : Fin targetFaceCount)
    (target : FaceData) (map : Matrix2.Invertible Rational)
    (change : Gram.Isometry source.form target.form map) (shift : Point Rational) where
  /-- The supplied target topology face has the same original ordered vertex occurrences. -/
  parent_eq : targetOwner.faces targetIndex = owner.faces index
  /-- The actual target coordinate bank is the same original bank mapped by the retained matrix and translation. -/
  points_eq : source.IsometricPoints target map shift
  /-- The retained actual target face uses that same supplied original input. -/
  face : Face targetOwner targetIndex target
  /-- Each materialized target direction is transported from the same original cached source direction. -/
  direction_eq : ∀ position, face.directions position =
    Direction.transport change.parameterMap (original.directions position)
  /-- The target quadrance bank is the exact same original source cache. -/
  quadrances_eq : face.quadrances = original.quadrances

constructive_injectivity Isometry

namespace Isometry

/-- Construct an actual isometric target face from the same original triangle and supplied target-owner equations. -/
@[expose] def ofFace (original : Face owner index source)
    (targetOwner : Stokes.Triangulation vertexCount targetFaceCount) (targetIndex : Fin targetFaceCount)
    (target : FaceData) (map : Matrix2.Invertible Rational) (change : Gram.Isometry source.form target.form map)
    (shift : Point Rational) (positive : target.form.Positive)
    (parent_eq : targetOwner.faces targetIndex = owner.faces index)
    (points_eq : source.IsometricPoints target map shift) :
    Isometry original targetOwner targetIndex target map change shift :=
  let mapped := original.triangle.transport change positive
  let translated := mapped.translate shift
  let triangle : target.Triangle := translated.reindex (target.points 0) (target.points 1) (target.points 2)
    (points_eq 0) (points_eq 1) (points_eq 2)
  let parameterMap := change.parameterMap
  let directions := vectorOfFn (fun position => Direction.transport parameterMap (original.directions position))
  let face : Face targetOwner targetIndex target :=
    { positive
      oriented := by
        have orientation := triangle.first.oriented
        rewrite [triangle.first.turn_readback] at orientation
        exact orientation
      triangle, directions
      direction_eq := by
        intro position
        rewrite [vectorOfFn_apply]
        have originalDirection := original.direction_eq position
        have transported := original.triangle.transport_directionAt change positive position
        have translatedDirection := mapped.translate_directionAt shift position
        have triangleDirection := translated.reindex_directionAt (target.points 0) (target.points 1) (target.points 2)
          (points_eq 0) (points_eq 1) (points_eq 2) position
        exact (congrArg (Direction.transport parameterMap) originalDirection).trans
          (transported.symm.trans (translatedDirection.symm.trans triangleDirection.symm))
      quadrances := original.quadrances
      quadrance_eq := by
        intro position
        have old := original.quadrance_eq position
        have transported := original.triangle.transport_edgeVectorAt change positive position
        have translatedEdge := mapped.translate_edgeVectorAt shift position
        have triangleEdge := translated.reindex_edgeVectorAt (target.points 0) (target.points 1) (target.points 2)
          (points_eq 0) (points_eq 1) (points_eq 2) position
        exact old.trans ((change.quadrance (original.triangle.edgeVectorAt position)).symm.trans
          (congrArg target.form.quadrance (triangleEdge.trans (translatedEdge.trans transported)).symm)) }
  ⟨parent_eq, points_eq, face, fun position => by
    change directions position = Direction.transport parameterMap (original.directions position)
    exact vectorOfFn_apply _ position, rfl⟩

/-- Every actual target corner lift follows the retained positive parameter transport of its original lift. -/
theorem cornerTurn {original : Face owner index source}
    {targetOwner : Stokes.Triangulation vertexCount targetFaceCount} {targetIndex : Fin targetFaceCount}
    {target : FaceData} {map : Matrix2.Invertible Rational} {change : Gram.Isometry source.form target.form map}
    {shift : Point Rational} (value : Isometry original targetOwner targetIndex target map change shift)
    (position : Fin 3) : value.face.cornerTurn position =
      Lifted.transport change.parameterMap change.positive value.face.positive.2 (original.cornerTurn position) := by
  apply Lifted.ext
  · exact value.direction_eq position
  · rfl

/-- The target cached outgoing vector is the actual retained matrix image of the same original source vector. -/
theorem edgeVector {original : Face owner index source}
    {targetOwner : Stokes.Triangulation vertexCount targetFaceCount} {targetIndex : Fin targetFaceCount}
    {target : FaceData} {map : Matrix2.Invertible Rational} {change : Gram.Isometry source.form target.form map}
    {shift : Point Rational} (value : Isometry original targetOwner targetIndex target map change shift)
    (position : Fin 3) : value.face.triangle.edgeVectorAt position =
      transform map.matrix (original.triangle.edgeVectorAt position) := by
  rewrite [value.face.edgeVector_readback, original.edgeVector_readback,
    value.points_eq position, value.points_eq _]
  apply Point.ext <;> dsimp only [displacement, translationPoint, transform] <;> ring1

/-- The actual target cached incoming vector is the same retained matrix image of the original incoming vector. -/
theorem rightVector {original : Face owner index source}
    {targetOwner : Stokes.Triangulation vertexCount targetFaceCount} {targetIndex : Fin targetFaceCount}
    {target : FaceData} {map : Matrix2.Invertible Rational} {change : Gram.Isometry source.form target.form map}
    {shift : Point Rational} (value : Isometry original targetOwner targetIndex target map change shift)
    (position : Fin 3) : value.face.triangle.rightVectorAt position =
      transform map.matrix (original.triangle.rightVectorAt position) := by
  have first := value.face.next_rightVector (Corner.previousPosition position)
  have last := original.next_rightVector (Corner.previousPosition position)
  rewrite [Corner.next_previous_position] at first last
  rewrite [first, last, value.edgeVector]
  exact (transform_opposite _ _).symm

end Isometry

/-- Exact retained endpoint, edge and independent comparison data for one original mapped face corner.

The original face, corner position, invertible matrix and target parameter
remain indices. The ordinary dependent tuple keeps both computed endpoint
values, one actual affine edge and its same independent scan, with genuine
coordinate and edge provenance; it contains no proposed turn or count.
-/
abbrev MappedSegment (original : Face owner index source) (map : Matrix2.Invertible Rational)
    (parameter : Rational) (position : Fin 3) : Type :=
  (first : Canonical) × (last : Canonical) × (edge : PolynomialEdge) ×
    { _comparison : Comparison edge parameter //
      edge = Gaussian.Path.Segment.segment coordinatePolynomial first last ∧
      (⟨first.re, first.im⟩ : Point Rational) = transform map.matrix (original.triangle.edgeVectorAt position) ∧
      (⟨last.re, last.im⟩ : Point Rational) = transform map.matrix (original.triangle.rightVectorAt position) }

namespace MappedSegment

variable {original : Face owner index source} {map : Matrix2.Invertible Rational}
  {parameter : Rational} {position : Fin 3}

/-- Read the same retained first mapped ray. -/
@[expose] def first (value : MappedSegment original map parameter position) : Canonical := value.1

/-- Read the same retained terminal mapped ray. -/
@[expose] def last (value : MappedSegment original map parameter position) : Canonical := value.2.1

/-- Read the same retained polynomial edge without constructing another segment. -/
@[expose] def edge (value : MappedSegment original map parameter position) : PolynomialEdge := value.2.2.1

/-- Read the same independent comparison of the retained edge. -/
@[expose] def comparison (value : MappedSegment original map parameter position) : Comparison value.edge parameter :=
  value.2.2.2.val

/-- The retained polynomial edge is constructed from those same retained endpoint values. -/
theorem edge_original (value : MappedSegment original map parameter position) :
    value.edge = Gaussian.Path.Segment.segment coordinatePolynomial value.first value.last := value.2.2.2.property.1

/-- The retained first endpoint is the original matrix image of that same original outgoing vector. -/
theorem first_original (value : MappedSegment original map parameter position) :
    (⟨value.first.re, value.first.im⟩ : Point Rational) =
      transform map.matrix (original.triangle.edgeVectorAt position) := value.2.2.2.property.2.1

/-- The retained terminal endpoint is the original matrix image of that same original incoming ray. -/
theorem last_original (value : MappedSegment original map parameter position) :
    (⟨value.last.re, value.last.im⟩ : Point Rational) =
      transform map.matrix (original.triangle.rightVectorAt position) := value.2.2.2.property.2.2

section Samples

open Purelib.Geometry.Rational.Plane.Turn

/-- The original affine edge fixes both actual comparison endpoints to the same unit interval. -/
theorem interval_unit (value : MappedSegment original map parameter position) :
    value.comparison.interval.lower = 0 ∧ value.comparison.interval.upper = 1 := by
  have parameters := Gaussian.Path.Segment.coordinate_parameters value.first value.last
  exact ⟨value.comparison.start_eq.trans
    ((congrArg PolynomialEdge.start value.edge_original).trans parameters.1),
    value.comparison.stop_eq.trans ((congrArg PolynomialEdge.stop value.edge_original).trans parameters.2)⟩

/-- The same retained edge reads the affine chord of its two original cached endpoints. -/
theorem value_eq (value : MappedSegment original map parameter position) (time : Rational) :
    Path.value value.edge parameter time =
      (⟨value.first.re + time * (value.last.re - value.first.re),
        value.first.im + time * (value.last.im - value.first.im)⟩ : Pair Rational parameter) := by
  rewrite [value.edge_original]
  exact Comparison.segment_value value.first value.last time

/-- The original initial sample length is the L1 norm of the same retained first endpoint. -/
theorem initial_length (value : MappedSegment original map parameter position) :
    value.comparison.traversal.initial.length =
      (⟨value.first.re, value.first.im⟩ : Pair Rational parameter).l1Norm := by
  have reading : Path.value value.edge parameter value.comparison.interval.lower =
      (⟨value.first.re, value.first.im⟩ : Pair Rational parameter) :=
    (congrArg (Path.value value.edge parameter) value.interval_unit.1).trans
      ((value.value_eq 0).trans (by apply Pair.ext <;> ring1))
  exact value.comparison.traversal.initial.length_eq.trans (congrArg Pair.l1Norm reading)

/-- The original terminal sample length is the L1 norm of the same retained last endpoint. -/
theorem terminal_length (value : MappedSegment original map parameter position) :
    value.comparison.traversal.terminal.length =
      (⟨value.last.re, value.last.im⟩ : Pair Rational parameter).l1Norm := by
  have reading : Path.value value.edge parameter value.comparison.interval.upper =
      (⟨value.last.re, value.last.im⟩ : Pair Rational parameter) :=
    (congrArg (Path.value value.edge parameter) value.interval_unit.2).trans
      ((value.value_eq 1).trans (by apply Pair.ext <;> ring1))
  exact value.comparison.traversal.terminal.length_eq.trans (congrArg Pair.l1Norm reading)

/-- Two retained neighboring segments read the actual opposite incoming and outgoing rays in their same frame.

Both tuples keep the original face and matrix as indices. The original
cyclic face geometry and linear map derive the relation, independently of
the two scans and their chosen subdivisions.
-/
theorem last_previous (value : MappedSegment original map parameter position)
    (previous : MappedSegment original map parameter (Corner.previousPosition position)) :
    (⟨value.last.re, value.last.im⟩ : Point Rational) =
      Point.Vector.opposite (⟨previous.first.re, previous.first.im⟩ : Point Rational) := by
  have ray := original.next_rightVector (Corner.previousPosition position)
  rewrite [Corner.next_previous_position] at ray
  exact value.last_original.trans ((congrArg (transform map.matrix) ray).trans
    ((transform_opposite map.matrix _).trans (congrArg Point.Vector.opposite previous.first_original.symm)))

/-- Actual opposite-ray incidence identifies both original cached sample lengths without replacing either scan. -/
theorem terminal_length_previous (value : MappedSegment original map parameter position)
    (previous : MappedSegment original map parameter (Corner.previousPosition position)) :
    value.comparison.traversal.terminal.length = previous.comparison.traversal.initial.length := by
  have ray := value.last_previous previous
  have coordinates : (⟨value.last.re, value.last.im⟩ : Pair Rational parameter) =
      -(⟨previous.first.re, previous.first.im⟩ : Pair Rational parameter) := by
    apply Pair.ext
    · exact congrArg Point.x ray
    · exact congrArg Point.y ray
  exact value.terminal_length.trans ((congrArg Pair.l1Norm coordinates).trans
    ((Pair.l1Norm_neg _).trans previous.initial_length.symm))

end Samples

end MappedSegment

/-- Construct one actual mapped corner segment and independently scan that same retained edge once.

The original face supplies its two cached vectors. Their strict orientation
and the retained matrix's actual nonzero determinant derive noncollinearity,
so the original constant-cofactor clearance and scanner apply. The endpoint
images and edge are computed once and retained in the original tuple view.
-/
def mappedSegment (original : Face owner index source) (position : Fin 3) (map : Matrix2.Invertible Rational)
    (parameter : Rational) (positive : 0 < parameter) : MappedSegment original map parameter position :=
  let left := original.triangle.edgeVectorAt position
  let right := original.triangle.rightVectorAt position
  let firstPoint := transform map.matrix left
  let lastPoint := transform map.matrix right
  let first : Canonical := ⟨firstPoint.x, firstPoint.y⟩
  let last : Canonical := ⟨lastPoint.x, lastPoint.y⟩
  let edge := Gaussian.Path.Segment.segment coordinatePolynomial first last
  have noncollinear : first.re * last.im - first.im * last.re ≠ 0 := by
    have coordinates : first.re * last.im - first.im * last.re =
        Point.Determinant.positionDeterminant firstPoint lastPoint := by
      change firstPoint.x * lastPoint.y - firstPoint.y * lastPoint.x = _
      dsimp only [Point.Determinant.positionDeterminant]
      ring1
    have actual := coordinates.trans (Point.Vector.transform_determinant map.matrix left right)
    intro zero
    exact ExplicitField.mul_ne_zero map.determinantNonzero
      (original.triangle.edge_orientation position).ne' (actual.symm.trans zero)
  let comparison := Comparison.ofSegmentEdge positive edge first last rfl noncollinear
  ⟨first, last, edge, ⟨comparison, rfl, rfl, rfl⟩⟩

/-- An actual face corner's mapped affine scan retains its signed transported complete turn.

The original face supplies the same dissection vectors, corner direction
cache and positivity. Its genuine metric pullback and signed determinant
relate the actual endpoint coordinates to that retained corner. The original
independent whole-edge scan derives the full lift, including cut correction.
-/
theorem pullback_comparison_turn (original : Face owner index source) (position : Fin 3)
    (target : Gram Rational) (targetPositive : target.Positive)
    (canonical : target.matrix = ⟨1, 0, 0, target.determinant⟩) (map : Matrix2.Invertible Rational)
    (matrixOriginal : source.form.matrix = (target.pullback map.matrix).matrix)
    (change : Pair.ParameterMap Rational source.form.determinant target.determinant)
    (changePositive : 0 < change.factor) (reversed : Bool)
    (factorOriginal : change.factor = if reversed then -map.matrix.determinant else map.matrix.determinant)
    (first last : Canonical)
    (firstOriginal : (⟨first.re, first.im⟩ : Point Rational) =
      transform map.matrix (original.triangle.edgeVectorAt position))
    (lastOriginal : (⟨last.re, last.im⟩ : Point Rational) =
      transform map.matrix (original.triangle.rightVectorAt position))
    (edge : PolynomialEdge) (comparison : Comparison edge target.determinant)
    (real : ∀ time, edge.realPart.eval time = first.re + time * (last.re - first.re))
    (imaginary : ∀ time, edge.imagPart.eval time = first.im + time * (last.im - first.im))
    (start : edge.start = 0) (stop : edge.stop = 1) :
    comparison.traversal.turn = if reversed then
      (Lifted.transport change changePositive targetPositive.2 (original.cornerTurn position)).inverse
    else Lifted.transport change changePositive targetPositive.2 (original.cornerTurn position) := by
  have positions : position = 0 ∨ position = 1 ∨ position = 2 :=
    (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position
  rcases positions with firstPosition | secondPosition | thirdPosition
  · cases firstPosition
    rewrite [original.cornerTurn_first]
    exact original.triangle.first.pullback_comparison_turn original.positive targetPositive canonical matrixOriginal
      change changePositive reversed factorOriginal first last firstOriginal lastOriginal
      edge comparison real imaginary start stop
  · cases secondPosition
    rewrite [original.cornerTurn_second]
    exact original.triangle.second.pullback_comparison_turn original.positive targetPositive canonical matrixOriginal
      change changePositive reversed factorOriginal first last firstOriginal lastOriginal
      edge comparison real imaginary start stop
  · cases thirdPosition
    rewrite [original.cornerTurn_third]
    exact original.triangle.third.pullback_comparison_turn original.positive targetPositive canonical matrixOriginal
      change changePositive reversed factorOriginal first last firstOriginal lastOriginal
      edge comparison real imaginary start stop

namespace MappedSegment

open Purelib.Geometry.Plane.Point
open Purelib.Data.Rat.Fraction.Order

/-- The actual retained mapped endpoints have positive determinant when their original matrix preserves orientation.

The original first/last ray equations transport the triangle's strict
orientation through the supplied matrix. No endpoint, edge or comparison
is reconstructed, and the original quadratic parameter is unchanged.
-/
theorem orientation {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
    {face : Fin faceCount} {data : FaceData} {original : Face owner face data}
    {map : Matrix2.Invertible Rational} {parameter : Rational} {position : Fin 3}
    (mapped : MappedSegment original map parameter position) (oriented : 0 < map.matrix.determinant) :
    0 < mapped.first.re * mapped.last.im - mapped.first.im * mapped.last.re := by
  have transformReading := Point.Vector.transform_determinant map.matrix
    (original.triangle.edgeVectorAt position) (original.triangle.rightVectorAt position)
  have paid := Arithmetic.mul_pos_direct oriented (original.triangle.edge_orientation position)
  have rayReading := paid.trans_eq transformReading.symm
  have same := congrArg₂ Determinant.positionDeterminant mapped.first_original.symm mapped.last_original.symm
  apply rayReading.trans_eq
  apply same.trans
  dsimp only [Determinant.positionDeterminant]
  ring1

end MappedSegment

end Face

end Purelib.Geometry.Surfaces.Triangulation
