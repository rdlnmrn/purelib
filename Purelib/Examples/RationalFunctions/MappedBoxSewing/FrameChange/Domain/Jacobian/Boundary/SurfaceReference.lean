module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Cycle
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary

public import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Plane.Metric.Lifted
import Purelib.Polynomial.Dense.Gaussian.Path.Segment.Coordinate
public import Purelib.Topology.Surface.Triangulation.Boundary
import Purelib.Geometry.Surfaces.Triangulation.Turning.Vertex
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
public import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
public import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.Geometry.Plane.Metric.Pullback
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Data.List.Permutation
import Purelib.Data.Rat.Interval.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
public import Purelib.Geometry.Plane.Metric.Euclidean
public import Purelib.Geometry.Plane.Metric.Gram
public import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
public import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Parameter
import Purelib.Geometry.Triangles.Metric
public import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
public import Purelib.Data.Gaussian.Basic
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Evaluation
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Path

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor Differential)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
namespace Jacobian.Boundary
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Traces.Sources.Chords.Anchors
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Reversal)
namespace SurfaceReference

open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Geometry.Surfaces.Triangulation.Turning.Expression (PlanarReference)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Refinement)
open Purelib.Geometry.Plane.Point.Vector (transform displacement)
open Purelib.Polynomial.Dense

/-- The original rectangle vertices retain the same four source-side starting points in triangulation order. -/
@[expose] public def positions : VectorData (Point Rational) 4 := vectorOfFn fun vertex =>
  let side : Fin 4 := if vertex.val = 0 then 0 else if vertex.val = 1 then 2
    else if vertex.val = 2 then 3 else 1
  let actual := starts.get side
  ⟨actual.re, actual.im⟩

/-- These genuine source points form the two original positive oriented triangles. -/
public theorem oriented (face : Fin 2) : 0 < (FaceData.ofPlanar Quadrilateral.disk positions face
    (Gram.euclidean.pullback baseMatrix)).area := by
  rewrite [FaceData.ofPlanar_area]
  have cases : face = 0 ∨ face = 1 := by
    by_cases zero : face.val = 0
    · exact .inl (Fin.ext zero)
    · exact .inr (Fin.ext (by have bound := face.isLt; omega0))
  rcases cases with same | same <;> cases same
  all_goals change (0 : Rational) < 1; decide

/-- The constant source metric is pulled back by the same retained nonidentity base Jacobian. -/
@[expose] public def form : Gram Rational := Gram.euclidean.pullback baseMatrix

/-- The true pullback keeps the actual diagonal metric entries one and four. -/
private theorem form_matrix : form.matrix = (⟨1, 0, 0, 4⟩ : Matrix2 Rational) := by
  dsimp only [form]
  rewrite [base_matrix_value]
  apply Matrix2.ext <;> decide

/-- The same pullback has its genuine positive determinant four. -/
public theorem form_determinant : form.determinant = (4 : Rational) := by
  rewrite [form.determinant_eq, form_matrix]
  decide

/-- Both actual principal minors admit the source metric. -/
public theorem form_positive : form.Positive := by
  constructor
  · rewrite [form_matrix]
    decide
  · rewrite [form_determinant]
    decide

/-- Build both original faces, checked corner lists and the independent scanned reference once. -/
@[expose] public def reference : PlanarReference Quadrilateral.surface positions form :=
  PlanarReference.build 4 2 Quadrilateral.disk Quadrilateral.gluing Quadrilateral.orders
    Quadrilateral.surface positions form form_positive oriented

/-- Every retained face uses the same genuine source form. -/
public theorem face_form (face : Fin 2) : (reference.inputs face).form = form :=
  congrArg FaceData.form (reference.inputs_eq face)

/-- The original map carries determinant four into parameter one by its positive factor two. -/
@[expose] public def change : Pair.ParameterMap Rational form.determinant 1 :=
  Pair.ParameterMap.ofFactor 2 (by decide) (form_determinant.trans (by decide))

/-- The retained base axis has its actual unit source quadrance. -/
public theorem axis_quadrance : (1 : Rational) = form.quadrance ⟨1, 0⟩ := by
  dsimp only [Gram.quadrance, Gram.pairing]
  rewrite [form_matrix]
  decide

/-- Construct the missing constant base frame once from its real quadrance and nonunit parameter factor. -/
@[expose] public def frame : Gram.Frame form change (⟨1, 0⟩ : Point Rational) :=
  Gram.Frame.ofQuadrance change (by decide) ⟨1, 0⟩ 1 axis_quadrance (by decide)

/-- The original common/frame adopter retains that one frame across the two true face-form indices. -/
@[expose] public def adopted := CommonParameter.ofFrame (realization := reference.realization)
  form face_form (by decide : (0 : Rational) < 1) change (by decide) frame

/-- Read the same target-one common-parameter bank. -/
public abbrev common := adopted.1

/-- Read the two typed views of the same retained base frame. -/
public abbrev frames := adopted.2

/-- Every adopted original face frame has precisely the retained base Jacobian matrix. -/
public theorem frame_matrix (face : Fin 2) : (frames.get face).map.matrix = baseMatrix := by
  have retained := CommonParameter.ofFrame_map (realization := reference.realization)
    form face_form (by decide : (0 : Rational) < 1) change (by decide) frame face
  have actual := frame.first_axis_matrix
  have scalar : frame.map.matrix = (⟨1, 0, 0, 2⟩ : Matrix2 Rational) := by
    rewrite [actual, form_matrix]
    rfl
  exact (congrArg Matrix2.Invertible.matrix retained).trans (scalar.trans base_matrix_value.symm)

/-- The same retained frame matrix identifies the original source-to-physical map. -/
private theorem adopted_frame_matrix : frame.map.matrix = baseMatrix := by
  have scalar : frame.map.matrix = (⟨1, 0, 0, 2⟩ : Matrix2 Rational) := by
    rewrite [frame.first_axis_matrix, form_matrix]
    rfl
  exact scalar.trans base_matrix_value.symm

/-- All six original face-corner entries retain genuine mapped endpoints and independent scans. -/
private def segments : common.FrameSegments (fun _ => (⟨1, 0⟩ : Point Rational)) frames :=
  common.frameSegments (fun _ => (⟨1, 0⟩ : Point Rational)) frames

/-- The target-one Euler path uses the same original realization, contribution and genuine corner enumeration. -/
@[expose] public def eulerPath : Refinement.TurnPath common.positive Direction.one
    (Expression.evaluate common (Expression.totalContribution (orders := Quadrilateral.orders)
        (realization := reference.realization.bank))) :=
  Eq.mp (congrArg (fun value => Refinement.TurnPath common.positive Direction.one
    (Expression.evaluate common value)) reference.expression_eq)
      (Expression.path common reference.expression Direction.one)

/-- The target-one scan retains the original signed expression's exact construction provenance. -/
public theorem euler_path_original :
    eulerPath = Expression.path common Expression.totalContribution Direction.one := by
  have retained (first last : Expression reference.realization.bank) (same : first = last) :
      Eq.mp (congrArg (fun value => Refinement.TurnPath common.positive Direction.one
        (Expression.evaluate common value)) same) (Expression.path common first Direction.one) =
          Expression.path common last Direction.one := by
    cases same
    rfl
  exact retained reference.expression _ reference.expression_eq

/-- Its independent full turn is derived from original manifold incidence and Euler counting. -/
public theorem euler_turn : eulerPath.original.turn = Lifted.integerTurns common.positive 1 :=
  (congrArg (fun actual => actual.original.turn) euler_path_original).trans
    ((Expression.total_path_turn common reference.enumeration Direction.one).trans
      (congrArg (Lifted.integerTurns common.positive) Quadrilateral.euler))

/-- The same genuine reference closes at its original actual source ray. -/
private theorem euler_terminal : eulerPath.terminal = Direction.one :=
  (congrArg (fun actual => actual.terminal) euler_path_original).trans
    (Expression.total_path_terminal common reference.enumeration Direction.one)

/-- The independent original scan derives the Euler crossing coefficient rather than accepting it. -/
public theorem euler_crossings : eulerPath.original.crossings = 1 :=
  (congrArg (fun actual => actual.original.crossings) euler_path_original).trans
    ((Expression.total_path_crossings common reference.enumeration).trans Quadrilateral.euler)

/-- All six independently scanned face corners and genuine link half-units give the retained Euler path.

The two-face corner permutation and actual triangle geometry remain the
original owners. No four-exterior-corner count or desired reference reading
is substituted for their complete six-occurrence signed inventory.
-/
private theorem frame_vertex_reading :
    Lifted.compose
      (Lifted.multiple (Lifted.halfTurn common.positive)
        (2 * (Quadrilateral.surface.interiorVertices.length : Int) +
          (Quadrilateral.surface.boundaryVertices.length : Int)))
      (Lifted.sum common.positive
        (fun occurrence => (common.frameSegmentAt segments occurrence).comparison.traversal.turn)
        reference.enumeration.faces).inverse = eulerPath.original.turn := by
  let actual := common.frameSegmentAt segments
  have mapMatrix (face : Fin 2) : (frames.get face).map.matrix = frame.map.matrix :=
    (frame_matrix face).trans adopted_frame_matrix.symm
  have first (occurrence : Corner Quadrilateral.disk) :
      (⟨(actual occurrence).first.re, (actual occurrence).first.im⟩ : Point Rational) =
        transform frame.map.matrix
          ((reference.realization.face occurrence.face).triangle.edgeVectorAt occurrence.position) :=
    (actual occurrence).first_original.trans
      (congrArg (fun matrix => transform matrix
        ((reference.realization.face occurrence.face).triangle.edgeVectorAt occurrence.position))
        (mapMatrix occurrence.face))
  have last (occurrence : Corner Quadrilateral.disk) :
      (⟨(actual occurrence).last.re, (actual occurrence).last.im⟩ : Point Rational) =
        transform frame.map.matrix
          ((reference.realization.face occurrence.face).triangle.rightVectorAt occurrence.position) :=
    (actual occurrence).last_original.trans
      (congrArg (fun matrix => transform matrix
        ((reference.realization.face occurrence.face).triangle.rightVectorAt occurrence.position))
        (mapMatrix occurrence.face))
  have real (occurrence : Corner Quadrilateral.disk) (time : Rational) :
      (actual occurrence).edge.realPart.eval time =
        (actual occurrence).first.re + time * ((actual occurrence).last.re - (actual occurrence).first.re) :=
    (congrArg (fun edge : PolynomialEdge => edge.realPart.eval time) (actual occurrence).edge_original).trans
      (Gaussian.Path.Segment.coordinate_real (actual occurrence).first (actual occurrence).last time)
  have imaginary (occurrence : Corner Quadrilateral.disk) (time : Rational) :
      (actual occurrence).edge.imagPart.eval time =
        (actual occurrence).first.im + time * ((actual occurrence).last.im - (actual occurrence).first.im) :=
    (congrArg (fun edge : PolynomialEdge => edge.imagPart.eval time) (actual occurrence).edge_original).trans
      (Gaussian.Path.Segment.coordinate_imaginary (actual occurrence).first (actual occurrence).last time)
  have start (occurrence : Corner Quadrilateral.disk) : (actual occurrence).edge.start = 0 :=
    (congrArg PolynomialEdge.start (actual occurrence).edge_original).trans
      (Gaussian.Path.Segment.coordinate_parameters (actual occurrence).first (actual occurrence).last).1
  have stop (occurrence : Corner Quadrilateral.disk) : (actual occurrence).edge.stop = 1 :=
    (congrArg PolynomialEdge.stop (actual occurrence).edge_original).trans
      (Gaussian.Path.Segment.coordinate_parameters (actual occurrence).first (actual occurrence).last).2
  have metric : form.matrix = (Gram.euclidean.pullback frame.map.matrix).matrix := by
    rewrite [adopted_frame_matrix]
    rfl
  have factor : change.factor = frame.map.matrix.determinant := by
    rewrite [adopted_frame_matrix, base_matrix_value]
    decide
  have mapped := reference.mapped_vertex_sum Gram.euclidean (by constructor <;> decide) rfl
    frame.map metric change (by decide) false factor
    (fun occurrence => (actual occurrence).first) (fun occurrence => (actual occurrence).last)
    first last (fun occurrence => (actual occurrence).edge) (fun occurrence => (actual occurrence).comparison)
    real imaginary start stop
  have original := congrArg (Lifted.transport change (by decide) common.positive) reference.turn
  rewrite [Lifted.transport_integerTurns] at original
  exact mapped.trans (original.trans
    ((congrArg (Lifted.integerTurns common.positive) Quadrilateral.euler).trans euler_turn.symm))

/-- The same true six-corner inventory has its independently counted Euler reading. -/
private theorem frame_euler_reading :
    Lifted.compose
      (Lifted.multiple (Lifted.halfTurn common.positive)
        (2 * (Quadrilateral.surface.interiorVertices.length : Int) +
          (Quadrilateral.surface.boundaryVertices.length : Int)))
      (Lifted.sum common.positive
        (fun occurrence => (common.frameSegmentAt segments occurrence).comparison.traversal.turn)
        reference.enumeration.faces).inverse = Lifted.integerTurns common.positive 1 :=
  frame_vertex_reading.trans euler_turn

/-- Read the original two global corner rays under the supplied actual matrix. -/
private def cornerPair (matrix : Matrix2 Rational) (occurrence : Corner Quadrilateral.disk) : Pair Rational 1 :=
  let left := transform matrix (displacement (positions occurrence.vertex) (positions occurrence.next.vertex))
  let right := transform matrix (displacement (positions occurrence.vertex) (positions occurrence.previous.vertex))
  (⟨left.x, left.y⟩ : Pair Rational 1).conjugate * ⟨right.x, right.y⟩

/-- The actual frame and both cached triangle rays give the original normalized corner pair. -/
private theorem corner_value (occurrence : Corner Quadrilateral.disk) :
    (common.corner occurrence).direction.value = Direction.normalizedPair (cornerPair baseMatrix occurrence) := by
  have actual := reference.corner_frame_value common occurrence (frames.get occurrence.face)
  rewrite [frame_matrix] at actual
  exact actual

/-- The genuine positive quadrant sector in the retained common parameter. -/
private abbrev quarter : Lifted 1 :=
  Lifted.positiveTurn common.positive (Direction.ofPair ⟨0, 1⟩ (by decide))

/-- One genuine diagonal split has its actual positive metric coordinate pair. -/
private abbrev shallow : Lifted 1 :=
  Lifted.positiveTurn common.positive (Direction.ofPair ⟨4, 2⟩ (by decide))

/-- The complementary genuine diagonal split has its actual positive metric coordinate pair. -/
private abbrev steep : Lifted 1 :=
  Lifted.positiveTurn common.positive (Direction.ofPair ⟨1, 2⟩ (by decide))

/-- All six actual face corners read their retained source geometry, including both real diagonal splits. -/
private theorem corner_values :
    common.corner (Corner.ofCode Quadrilateral.disk 0) = shallow ∧
    common.corner (Corner.ofCode Quadrilateral.disk 1) = steep ∧
    common.corner (Corner.ofCode Quadrilateral.disk 2) = quarter ∧
    common.corner (Corner.ofCode Quadrilateral.disk 3) = steep ∧
    common.corner (Corner.ofCode Quadrilateral.disk 4) = quarter ∧
    common.corner (Corner.ofCode Quadrilateral.disk 5) = shallow := by
  have read (occurrence : Corner Quadrilateral.disk) (expected : Lifted 1)
      (winding : expected.winding = 0)
      (value : Direction.normalizedPair (cornerPair (⟨1, 0, 0, 2⟩ : Matrix2 Rational) occurrence) =
        expected.direction.value) : common.corner occurrence = expected := by
    apply Lifted.ext
    · apply Direction.ext
      exact (corner_value occurrence).trans ((congrArg
        (fun matrix => Direction.normalizedPair (cornerPair matrix occurrence)) base_matrix_value).trans value)
    · exact (common.corner_winding occurrence).trans winding.symm
  refine ⟨read _ shallow rfl ?_, read _ steep rfl ?_, read _ quarter rfl ?_,
    read _ steep rfl ?_, read _ quarter rfl ?_, read _ shallow rfl ?_⟩
  all_goals decide

/-- The two actual diagonal sectors join to the same genuine quadrant sector with its full signed lift. -/
private theorem diagonal_turn : Lifted.compose shallow steep = quarter := by
  let first := transform baseMatrix (displacement (positions 0) (positions 3))
  let middle := transform baseMatrix (displacement (positions 0) (positions 1))
  let last := transform baseMatrix (displacement (positions 0) (positions 2))
  have firstValue : first = (⟨1, 0⟩ : Point Rational) := by
    dsimp only [first]
    rewrite [base_matrix_value]
    decide
  have middleValue : middle = (⟨1, 2⟩ : Point Rational) := by
    dsimp only [middle]
    rewrite [base_matrix_value]
    decide
  have lastValue : last = (⟨0, 2⟩ : Point Rational) := by
    dsimp only [last]
    rewrite [base_matrix_value]
    decide
  have firstNonzero : first ≠ ⟨0, 0⟩ := by rewrite [firstValue]; decide
  have middleNonzero : middle ≠ ⟨0, 0⟩ := by rewrite [middleValue]; decide
  have lastNonzero : last ≠ ⟨0, 0⟩ := by rewrite [lastValue]; decide
  have split := Gram.euclidean.positiveTurn_split (by constructor <;> decide)
    first middle last firstNonzero middleNonzero lastNonzero
    (by rewrite [firstValue, middleValue]; decide)
    (by rewrite [middleValue, lastValue]; decide)
    (by rewrite [firstValue, lastValue]; decide)
  have before : Gram.euclidean.direction (by constructor <;> decide)
      first middle firstNonzero middleNonzero = steep.direction := by
    apply Direction.ext
    change Direction.normalizedPair (Gram.euclidean.turn first middle) = steep.direction.value
    rewrite [firstValue, middleValue]
    apply Pair.ext <;> decide
  have after : Gram.euclidean.direction (by constructor <;> decide)
      middle last middleNonzero lastNonzero = shallow.direction := by
    apply Direction.ext
    change Direction.normalizedPair (Gram.euclidean.turn middle last) = shallow.direction.value
    rewrite [middleValue, lastValue]
    apply Pair.ext <;> decide
  have whole : Gram.euclidean.direction (by constructor <;> decide)
      first last firstNonzero lastNonzero = quarter.direction := by
    apply Direction.ext
    change Direction.normalizedPair (Gram.euclidean.turn first last) = quarter.direction.value
    rewrite [firstValue, lastValue]
    apply Pair.ext <;> decide
  rewrite [before, after, whole] at split
  exact (Lifted.compose_comm shallow steep).trans split

/-- Each true original boundary link has its complete quadrant-sector interior reading. -/
private theorem interior_turn (vertex : Fin 4) :
    Lifted.sum common.positive common.corner (Quadrilateral.orders vertex).corners = quarter := by
  have cases : ∀ selected : Fin 4, selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 := by decide
  rcases cases vertex with same | same | same | same <;> cases same
  · change Lifted.compose (common.corner (Corner.ofCode Quadrilateral.disk 0))
      (Lifted.compose (common.corner (Corner.ofCode Quadrilateral.disk 3)) (Lifted.zero common.positive)) = quarter
    rewrite [corner_values.1, corner_values.2.2.2.1, Lifted.compose_zero]
    exact diagonal_turn
  · change Lifted.compose (common.corner (Corner.ofCode Quadrilateral.disk 5))
      (Lifted.compose (common.corner (Corner.ofCode Quadrilateral.disk 1)) (Lifted.zero common.positive)) = quarter
    rewrite [corner_values.2.2.2.2.2, corner_values.2.1, Lifted.compose_zero]
    exact diagonal_turn
  · change Lifted.compose (common.corner (Corner.ofCode Quadrilateral.disk 2)) (Lifted.zero common.positive) = quarter
    rewrite [corner_values.2.2.1, Lifted.compose_zero]
    rfl
  · change Lifted.compose (common.corner (Corner.ofCode Quadrilateral.disk 4)) (Lifted.zero common.positive) = quarter
    rewrite [corner_values.2.2.2.2.1, Lifted.compose_zero]
    rfl

/-- The true opposite-ray complement of the retained interior quadrant is the same exterior quadrant. -/
private theorem quarter_complement : Lifted.compose (Lifted.halfTurn common.positive) quarter.inverse = quarter := by
  let first := transform baseMatrix (displacement (positions 0) (positions 3))
  let middle := transform baseMatrix (displacement (positions 0) (positions 2))
  have firstValue : first = (⟨1, 0⟩ : Point Rational) := by
    dsimp only [first]
    rewrite [base_matrix_value]
    decide
  have middleValue : middle = (⟨0, 2⟩ : Point Rational) := by
    dsimp only [middle]
    rewrite [base_matrix_value]
    decide
  have firstNonzero : first ≠ ⟨0, 0⟩ := by rewrite [firstValue]; decide
  have middleNonzero : middle ≠ ⟨0, 0⟩ := by rewrite [middleValue]; decide
  have oppositeNonzero : Point.Vector.opposite first ≠ ⟨0, 0⟩ := by rewrite [firstValue]; decide
  have half := Gram.euclidean.positiveTurn_half (by constructor <;> decide)
    first middle firstNonzero middleNonzero oppositeNonzero
    (by rewrite [firstValue, middleValue]; decide)
  have before : Gram.euclidean.direction (by constructor <;> decide)
      first middle firstNonzero middleNonzero = quarter.direction := by
    apply Direction.ext
    change Direction.normalizedPair (Gram.euclidean.turn first middle) = quarter.direction.value
    rewrite [firstValue, middleValue]
    apply Pair.ext <;> decide
  have after : Gram.euclidean.direction (by constructor <;> decide)
      middle (Point.Vector.opposite first) middleNonzero oppositeNonzero = quarter.direction := by
    apply Direction.ext
    change Direction.normalizedPair (Gram.euclidean.turn middle (Point.Vector.opposite first)) =
      quarter.direction.value
    rewrite [middleValue, firstValue]
    apply Pair.ext <;> decide
  rewrite [before, after] at half
  exact (congrArg (fun turn : Lifted 1 => Lifted.compose turn quarter.inverse) half.symm).trans
    ((Lifted.compose_assoc quarter quarter quarter.inverse).trans
      ((congrArg (Lifted.compose quarter) (Lifted.compose_inverse quarter)).trans
        (Lifted.compose_zero common.positive quarter)))

/-- Each SAME retained exterior reference scan has the full positively oriented quadrant turn. -/
private theorem exterior_turn (side : Fin 4) : (referenceScans.get side).traversal.turn = quarter := by
  have oriented : 0 < (referenceRays.get side).re * (referenceRays.get (Sewing.following side)).im -
      (referenceRays.get side).im * (referenceRays.get (Sewing.following side)).re := by
    rewrite [reference_ray, reference_ray, base_matrix_value]
    rcases side_cases side with rfl | rfl | rfl | rfl <;> decide
  let product := (⟨(referenceRays.get side).re, (referenceRays.get side).im⟩ : Pair Rational 1).conjugate *
    ⟨(referenceRays.get (Sewing.following side)).re, (referenceRays.get (Sewing.following side)).im⟩
  have imaginary : product.im =
      (referenceRays.get side).re * (referenceRays.get (Sewing.following side)).im -
      (referenceRays.get side).im * (referenceRays.get (Sewing.following side)).re := by
    change (referenceRays.get side).re * (referenceRays.get (Sewing.following side)).im +
      -(referenceRays.get side).im * (referenceRays.get (Sewing.following side)).re = _
    ring1
  have nonzero : product ≠ 0 := by
    intro zero
    have actual := congrArg Pair.im zero
    exact oriented.ne' (imaginary.symm.trans actual)
  let actual := (referenceScans.get side).cast (reference_original side)
  have sector := actual.turn_of_segment (referenceRays.get side)
    (referenceRays.get (Sewing.following side)) oriented
  have relative := actual.relative_direction_of_segment (referenceRays.get side)
    (referenceRays.get (Sewing.following side)) nonzero
  have normalized : Direction.ofPair product nonzero = quarter.direction := by
    apply Direction.ext
    change Direction.normalizedPair product = (⟨0, 1⟩ : Pair Rational 1)
    dsimp only [product]
    rewrite [reference_ray, reference_ray, base_matrix_value]
    rcases side_cases side with rfl | rfl | rfl | rfl <;> decide
  exact (Comparison.cast_turn (reference_original side) (referenceScans.get side)).symm.trans
    (sector.trans (congrArg (Lifted.positiveTurn actual.traversal.positive) (relative.trans normalized)))

/-- Retain the actual original boundary cells in the same four physical source-side order. -/
@[expose] public def boundaryCells : VectorData (Fin Quadrilateral.disk.boundary.length) 4 := vectorOfFn fun side =>
  Fin.cast Quadrilateral.cell_counts.1.symm
    (if side.val = 0 then (2 : Fin 4) else if side.val = 1 then 3 else if side.val = 2 then 0 else 1)

/-- The source-side starts are the actual start vertices of their same retained original boundary cells. -/
public theorem boundary_start (side : Fin 4) :
    positions (Quadrilateral.surface.boundaryStart (boundaryCells.get side)).val =
      (⟨(starts.get side).re, (starts.get side).im⟩ : Point Rational) := by
  rewrite [Quadrilateral.surface.boundaryStart_vertex]
  rcases side_cases side with rfl | rfl | rfl | rfl <;> decide

/-- The source-side finishes are the actual finish vertices of those same original boundary cells. -/
public theorem boundary_finish (side : Fin 4) :
    positions (Quadrilateral.surface.boundaryFinish (boundaryCells.get side)).val =
      (⟨(finishes.get side).re, (finishes.get side).im⟩ : Point Rational) := by
  rewrite [Quadrilateral.surface.boundaryFinish_vertex]
  rcases side_cases side with rfl | rfl | rfl | rfl <;> decide

/-- The genuine boundary cells encounter every original vertex once in their actual physical order. -/
private theorem boundary_vertex_order : List.Perm
    (Cycle.word.map fun side => (Quadrilateral.surface.boundaryFinish (boundaryCells.get side)).val)
    (List.ofFn fun vertex : Fin 4 => vertex) := by
  change List.Perm ([3, 1, 2, 0] : List (Fin 4)) [0, 1, 2, 3]
  exact (Purelib.Data.List.Permutation.symm (Purelib.Data.List.Permutation.move_head (0 : Fin 4) [3, 1, 2] [])).trans
    (.cons 0 (Purelib.Data.List.Permutation.move_head (3 : Fin 4) [1, 2] []))

/-- Whole-path exterior geometry equals the opposite-ray complement of the SAME actual incident face sectors. -/
public theorem exterior_vertex_turn (side : Fin 4) :
    (referenceScans.get side).traversal.turn =
      (Expression.boundaryTurning (orders := Quadrilateral.orders)
        (realization := reference.realization.bank)
        (Quadrilateral.surface.boundaryFinish (boundaryCells.get side)).val).evaluate common := by
  have geometric := Expression.evaluate_boundaryTurning common
    (Quadrilateral.surface.boundaryFinish (boundaryCells.get side)).val
  rewrite [interior_turn] at geometric
  exact (exterior_turn side).trans (geometric.trans quarter_complement).symm

/-- Every actual original link is a boundary path in the same retained two-face surface. -/
private theorem open_links (vertex : Fin 4) : (Quadrilateral.orders vertex).closed = false := by
  have cases : ∀ selected : Fin 4, selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 := by decide
  rcases cases vertex with rfl | rfl | rfl | rfl <;> decide

/-- Actual boundary-path selection retains the original vertex contribution and its true corner-sector complement. -/
private theorem boundary_contribution (vertex : Fin 4) :
    (Expression.vertexContribution (orders := Quadrilateral.orders)
        (realization := reference.realization.bank) vertex).evaluate common =
      (Expression.boundaryTurning (orders := Quadrilateral.orders)
        (realization := reference.realization.bank) vertex).evaluate common := by
  dsimp only [Expression.vertexContribution]
  rewrite [open_links]
  rfl

/-- The actual four retained exterior scans adopt the same six cached face scans through original boundary incidence.

Each local sector is derived from its real rays and positive split/half
geometry. The original boundary permutation and corner enumeration then
normalize this same ordered bank, before any independent Euler reading.
-/
private theorem exterior_face_reading :
    Lifted.sum common.positive (fun side : Fin 4 => (referenceScans.get side).traversal.turn) Cycle.word =
      Lifted.compose
        (Lifted.multiple (Lifted.halfTurn common.positive)
          (2 * (Quadrilateral.surface.interiorVertices.length : Int) +
            (Quadrilateral.surface.boundaryVertices.length : Int)))
        (Lifted.sum common.positive
          (fun occurrence => (common.frameSegmentAt segments occurrence).comparison.traversal.turn)
          reference.enumeration.faces).inverse := by
  let boundary := fun vertex : Fin 4 =>
    (Expression.boundaryTurning (orders := Quadrilateral.orders)
        (realization := reference.realization.bank) vertex).evaluate common
  let contribution := fun vertex : Fin 4 =>
    (Expression.vertexContribution (orders := Quadrilateral.orders)
        (realization := reference.realization.bank) vertex).evaluate common
  let vertex := fun side => (Quadrilateral.surface.boundaryFinish (boundaryCells.get side)).val
  have geometric := Lifted.sum_congr common.positive Cycle.word
    (fun side : Fin 4 => (referenceScans.get side).traversal.turn) (fun side => boundary (vertex side))
    (fun side _ => exterior_vertex_turn side)
  have incidence := (Lifted.sum_map common.positive boundary vertex Cycle.word).symm.trans
    (Lifted.sum_permutation common.positive boundary boundary_vertex_order)
  have selected := Lifted.sum_congr common.positive (List.ofFn fun vertex : Fin 4 => vertex)
    boundary contribution (fun vertex _ => (boundary_contribution vertex).symm)
  have evaluated := (Expression.evaluate_sum common
    ((List.ofFn fun vertex : Fin 4 => vertex).map
      (Expression.vertexContribution (orders := Quadrilateral.orders)
        (realization := reference.realization.bank)))).trans
    (Lifted.sum_map common.positive (Expression.evaluate common)
      (Expression.vertexContribution (orders := Quadrilateral.orders)
        (realization := reference.realization.bank)) (List.ofFn fun vertex : Fin 4 => vertex))
  have normalized := common.vertex_sum reference.enumeration
  have corners := Lifted.sum_congr common.positive reference.enumeration.faces
    (fun occurrence => (common.frameSegmentAt segments occurrence).comparison.traversal.turn)
    common.corner (fun occurrence _ => common.frameSegmentAt_turn segments occurrence)
  have geometricCorners := congrArg (fun turn : Lifted 1 =>
    Lifted.compose
      (Lifted.multiple (Lifted.halfTurn common.positive)
        (2 * (Quadrilateral.surface.interiorVertices.length : Int) +
          (Quadrilateral.surface.boundaryVertices.length : Int))) turn.inverse) corners
  exact geometric.trans (incidence.trans (selected.trans
    (evaluated.symm.trans (normalized.trans geometricCorners.symm))))

/-- The four actual exterior scans and all six interior sectors give the SAME independently constructed Euler path.

Whole affine sector readings determine each signed exterior lift. The
actual boundary-cell permutation and original open-link selection then
identify the retained signed source expression, including both diagonal
splits, before reading its independently derived Euler coefficient.
-/
public theorem exterior_reference_turn :
    Lifted.sum common.positive (fun side : Fin 4 => (referenceScans.get side).traversal.turn) Cycle.word =
      eulerPath.original.turn :=
  exterior_face_reading.trans frame_vertex_reading

/-- The actual physical eight-grid boundary has the genuine independently constructed source-surface Euler lift. -/
public theorem physical_euler_turn :
    Lifted.sum common.positive (fun item : Bool × Fin 4 =>
      ((Connectors.whole item.1 item.2).comparisons.get 1).traversal.turn) Connectors.word =
      Lifted.integerTurns common.positive Quadrilateral.disk.eulerCharacteristic :=
  physical_reference_turn.trans (exterior_reference_turn.trans
    (euler_turn.trans (congrArg (Lifted.integerTurns common.positive) Quadrilateral.euler.symm)))

end SurfaceReference

end Jacobian.Boundary

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
