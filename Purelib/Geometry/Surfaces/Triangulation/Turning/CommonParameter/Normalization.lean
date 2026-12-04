module

import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum

public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Sewing

public import Purelib.Integration.Program.Gaussian.Admission.Reversal

import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reversal
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian

import Purelib.Geometry.Surfaces.Triangulation.Turning.Evaluation
public import Purelib.Geometry.Surfaces.Triangulation.Realization.Planar
import Purelib.Geometry.Surfaces.Triangulation.Face.Isometry
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix
import Purelib.Geometry.Surfaces.Triangulation.Face
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Topology.Surface.Triangulation.Corner
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Topology.Polygon.Stokes
import Purelib.Geometry.Rational.Plane.Turn.Direction
import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Multivariate.Rational.Bounds
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Path
public import Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter.Normalization.Meshes

/-! # Readings of original normalization paths

Retained preparations and meshes derive the actual connector incidence,
whole boundary inventory and signed normalized frame readings.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold Corner CornerEnumeration Slot)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)

open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)

/-- An abstract source sample retains its length and original ray after the coordinate parameter roundtrip. -/
private theorem sample_roundtrip {edge : Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge}
    {parameter time : Rational} (sample : Turn.Path.Sample edge parameter time) :
    (sample.withParameter 1).length = sample.length ∧
      (sample.withParameter 1).direction.withParameter parameter = sample.direction := by
  refine ⟨(Turn.Path.Sample.withParameter_caches sample 1).1, ?_⟩
  rewrite [(Turn.Path.Sample.withParameter_caches sample 1).2]
  apply Direction.ext
  rewrite [Direction.withParameter_value, Direction.withParameter_value]
  exact Pair.ext rfl rfl

/-- Project the scalar strip lift while its original leaf, comparison bank and sample remain abstract. -/
private theorem strip_connector_turn {box : Box} {coordinates : VectorData (Sparse Rational 2) 2}
    {floor parameter : Rational} (factor : Rational) (positive : 0 < factor) (vector : Point Rational)
    (original : Grid.Matrix.Strip.Realization (fun _ => Matrix2.scalarScale factor Matrix2.identity)
      vector coordinates)
    (leaf : Grid.LeafData (coordinates 0) (coordinates 1) box floor)
    (canonical : leaf.vertices = Grid.vertices box) (initial : box.xLower = 0) (terminal : box.xUpper = 1)
    {rawEdge : Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge} {time : Rational}
    (sample : Turn.Path.Sample rawEdge parameter time)
    (sourceOriginal : (⟨vector.x, vector.y⟩ : Pair Rational 1) = Turn.Path.value rawEdge 1 time)
    (supplied : Comparisons leaf.originalPaths parameter) (reversed : Bool) :
    let slot : Slot Purelib.Topology.Surface.Triangulation.Quadrilateral.disk :=
      .boundary (if reversed then ⟨0, by decide⟩ else ⟨2, by decide⟩)
    (comparison supplied slot).traversal.turn = Lifted.zero (comparison supplied slot).traversal.positive := by
  have reading := Grid.Matrix.Strip.scale_connector_readings_of_comparisons factor positive vector original leaf
    canonical initial terminal (sample.withParameter 1) sourceOriginal supplied reversed
  exact reading.2.2.2.2.1

universe u

/-- Pointwise zero scalar readings determine both finite connector words. -/
private theorem zero_connector_folds {Index : Type u} {parameter : Rational} (positive : 0 < parameter)
    (first previous : Index → Lifted parameter) (items : List Index)
    (initial : ∀ index, first index = Lifted.zero positive)
    (terminal : ∀ index, previous index = Lifted.zero positive) :
    Lifted.sum positive first items = Lifted.zero positive ∧
      Lifted.sum positive previous items = Lifted.zero positive :=
  ⟨(Lifted.sum_congr positive items first (fun _ => Lifted.zero positive)
      (fun index _ => initial index)).trans (Lifted.sum_zero _ _),
    (Lifted.sum_congr positive items previous (fun _ => Lifted.zero positive)
      (fun index _ => terminal index)).trans (Lifted.sum_zero _ _)⟩

/-- Zero scalar connector words contract their three-word composition to the middle word. -/
private theorem contract_zero_connectors {Index : Type u} {parameter : Rational} (positive : 0 < parameter)
    (first middle previous : Index → Lifted parameter) (items : List Index)
    (initial : ∀ index, first index = Lifted.zero positive)
    (terminal : ∀ index, previous index = Lifted.zero positive) :
    Lifted.compose (Lifted.sum positive first items)
      (Lifted.compose (Lifted.sum positive middle items) (Lifted.sum positive previous items)) =
        Lifted.sum positive middle items := by
  have folds := zero_connector_folds positive first previous items initial terminal
  have contracted := congrArg₂ (fun left right =>
    Lifted.compose left (Lifted.compose (Lifted.sum positive middle items) right)) folds.1 folds.2
  exact (contracted.trans (Lifted.zero_compose positive _)).trans (Lifted.compose_zero positive _)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  (common : CommonParameter realization.bank parameter) {axes : Fin faceCount → Point Rational}
  {frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face)}
  (segments : common.FrameSegments axes frames)

namespace Normalization

open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison Reversal)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Topology.Surface.Triangulation.Quadrilateral (disk)

variable (actual : Preparations common segments)

/-- The predecessor code is computed from the same actual decoded corner occurrence. -/
@[expose] def priorIndex (index : Fin (faceCount * 3)) : Fin (faceCount * 3) :=
  (Corner.ofCode owner index).previous.code

/-- Actual scalar-matrix and equal-ray cache equations derive the whole original strip realization. -/
theorem strip_realized (index : Fin (faceCount * 3)) : Grid.Matrix.Strip.Realization
    (fun _ => Matrix2.scalarScale (source common segments index).comparison.traversal.initial.length⁻¹
      Matrix2.identity)
    (left common segments index) ((stripCoordinates common segments actual).val.get index) :=
  Grid.Matrix.Strip.scale_realization (source common segments index).comparison.traversal.initial.length⁻¹
    (left common segments index) ((stripMatrices common segments actual).val.get index)
    (((stripMatrices common segments actual).property index).trans
      (congrArg (fun factor => Matrix2.scalarScale factor Matrix2.identity)
        ((factors common segments actual).property index)))
    ((stripCoordinates common segments actual).val.get index) ((stripCoordinates common segments actual).property index)

/-- Read the initial connector's SAME original whole polynomial edge. -/
abbrev firstEdge (index : Fin (faceCount * 3)) :=
  path ((strips common segments actual).get index).val.originalPaths (.boundary ⟨2, by decide⟩)

/-- Read the actual predecessor's SAME original terminal connector edge. -/
abbrev previousEdge (index : Fin (faceCount * 3)) :=
  path ((strips common segments actual).get (priorIndex (owner := owner) index)).val.originalPaths
    (.boundary ⟨0, by decide⟩)

/-- Original endpoint/ray/length incidence derives both whole connector matches from retained stage caches.

The current and predecessor strips keep their original realizations, leaves
and canonical vertices. The original CommonParameter law supplies both
whole images; neither a match nor any turn/source/Euler conclusion is an
input, and the positive parameter is the original common parameter.
-/
theorem connector_values (index : Fin (faceCount * 3)) :
    (∀ time, Turn.Path.value (firstEdge common segments actual index) parameter time =
      (⟨(Grid.image (((coordinates common segments actual).val.get index) 0)
        (((coordinates common segments actual).val.get index) 1) ⟨time, 0⟩).x,
        (Grid.image (((coordinates common segments actual).val.get index) 0)
          (((coordinates common segments actual).val.get index) 1) ⟨time, 0⟩).y⟩ : Pair Rational parameter)) ∧
    (∀ time, Turn.Path.value (previousEdge common segments actual index) parameter time =
      -(⟨(Grid.image (((coordinates common segments actual).val.get index) 0)
        (((coordinates common segments actual).val.get index) 1) ⟨1 - time, 1⟩).x,
        (Grid.image (((coordinates common segments actual).val.get index) 0)
          (((coordinates common segments actual).val.get index) 1) ⟨1 - time, 1⟩).y⟩ : Pair Rational parameter)) :=
  common.normalization_connector_values segments (Corner.ofCode owner index)
    (Corner.ofCode owner (priorIndex (owner := owner) index)) (Corner.ofCode owner index).previous.ofCode_code
    (left common segments index) (right common segments index) (left common segments (priorIndex (owner := owner)
    index)) rfl rfl rfl
    ((bases common segments actual).val.get index) ((inverses common segments actual).val.get index)
    ((inverses common segments actual).property index) ((bases common segments actual).property index)
    ((matrices common segments actual).val.get index) ((matrices common segments actual).property index)
    ((coordinates common segments actual).val.get index) (realized common segments actual index)
    (strip_realized common segments actual index) (strip_realized common segments actual (priorIndex (owner :=
    owner) index))
    ((strips common segments actual).get index).val
    ((strips common segments actual).get (priorIndex (owner := owner) index)).val
    ((strips common segments actual).get index).property
    ((strips common segments actual).get (priorIndex (owner := owner) index)).property

/-- Select the exact supplied target-parameter controller on the current original connector path. -/
abbrev firstComparison (meshes : Meshes common segments actual) (index : Fin (faceCount * 3)) :=
  comparison ((stripComparisons common segments actual meshes).get index) (.boundary ⟨2, by decide⟩)

/-- Select the exact supplied target-parameter controller on the actual predecessor connector path. -/
abbrev previousComparison (meshes : Meshes common segments actual) (index : Fin (faceCount * 3)) :=
  comparison ((stripComparisons common segments actual meshes).get (priorIndex (owner := owner) index)) (.boundary
    ⟨0, by decide⟩)

/-- The current connector retains its original complete unit edge interval. -/
theorem first_unit (index : Fin (faceCount * 3)) :
    (firstEdge common segments actual index).start = 0 ∧ (firstEdge common segments actual index).stop = 1 :=
  ((strips common segments actual).get index).val.law.2.1 (.boundary ⟨2, by decide⟩)

/-- The predecessor connector retains its original complete unit edge interval. -/
theorem previous_unit (index : Fin (faceCount * 3)) :
    (previousEdge common segments actual index).start = 0 ∧ (previousEdge common segments actual index).stop = 1 :=
  ((strips common segments actual).get (priorIndex (owner := owner) index)).val.law.2.1 (.boundary ⟨0, by decide⟩)

/-- Target-D predecessor coordinate products retain the SAME original leaf's stored pivot and whole path. -/
theorem previous_products (meshes : Meshes common segments actual) (index : Fin (faceCount * 3)) :
    Comparison.CoordinateProducts (previousComparison common segments actual meshes index)
      (Vector.Pivot.axis (((strips common segments actual).get (priorIndex (owner := owner) index)).val.centers
        (Purelib.Topology.Surface.Triangulation.Quadrilateral.surface.incidence.corner
          (.boundary ⟨0, by decide⟩)).face)) :=
  Comparison.coordinateProducts_of_comparison
    (comparison ((strips common segments actual).get (priorIndex (owner := owner) index)).val.originalComparisons
      (.boundary ⟨0, by decide⟩))
    (previousComparison common segments actual meshes index) _
    (Grid.leaf_coordinate_products ((strips common segments actual).get (priorIndex (owner := owner) index)).val
      (.boundary ⟨0, by decide⟩))

section Inventory

open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian

variable (meshes : Meshes common segments actual)

/-- Read the same independently owned normalized-right edge at its original corner code. -/
abbrev physicalEdge (index : Fin (faceCount * 3)) := ((exteriorEdges common segments actual meshes).val.get index) 0

/-- Read the same descending top polynomial edge at its original corner code. -/
abbrev topEdge (index : Fin (faceCount * 3)) := ((exteriorEdges common segments actual meshes).val.get index) 1

/-- Read the same independent target-D normalized-right comparison. -/
abbrev physicalComparison (index : Fin (faceCount * 3)) :=
  ((exteriorComparisons common segments actual meshes).get index).get 0

/-- Read the same independent target-D top comparison. -/
abbrev topComparison (index : Fin (faceCount * 3)) :=
  ((exteriorComparisons common segments actual meshes).get index).get 1

/-- The actual selected exterior sides share the original geometric side endpoints. -/
private theorem exterior_endpoints (side : Fin 2) :
    Grid.WholeSides.start Box.unit (exteriorSide side) = Corners.sideStart Box.unit (exteriorSide side) ∧
    Grid.WholeSides.finish Box.unit (exteriorSide side) = Corners.sideFinish Box.unit (exteriorSide side) := by
  refine Fin.cases ⟨rfl, rfl⟩ ?_ side
  intro next
  exact Fin.cases ⟨rfl, rfl⟩ (fun empty => Fin.elim0 empty) next

/-- The original selected coordinate restrictions derive complete whole-side values in the same target parameter. -/
theorem exterior_value (index : Fin (faceCount * 3)) (side : Fin 2) (time : Rational) :
    Turn.Path.value (((exteriorEdges common segments actual meshes).val.get index) side) parameter time =
      let point := Affine.line (Corners.sideStart Box.unit (exteriorSide side))
        (Corners.sideFinish Box.unit (exteriorSide side) - Corners.sideStart Box.unit (exteriorSide side)) time
      let value := Grid.image (((coordinates common segments actual).val.get index) 0)
        (((coordinates common segments actual).val.get index) 1) point
      (⟨value.x, value.y⟩ : Pair Rational parameter) := by
  have original := (exteriorEdges common segments actual meshes).property index side
  let cast := fun value : Pair Rational 1 => (⟨value.re, value.im⟩ : Pair Rational parameter)
  have whole := congrArg cast (Grid.segment_value
    (((coordinates common segments actual).val.get index) 0)
    (((coordinates common segments actual).val.get index) 1)
    (Grid.WholeSides.start Box.unit (exteriorSide side))
    (Grid.WholeSides.finish Box.unit (exteriorSide side)) time)
  have point := congrArg₂ (fun first last : Canonical => Affine.line first (last - first) time)
    (exterior_endpoints side).1 (exterior_endpoints side).2
  exact (congrArg (fun edge => Turn.Path.value edge parameter time) original).trans
    (whole.trans (congrArg (fun point : Canonical =>
      (⟨(Grid.image (((coordinates common segments actual).val.get index) 0)
        (((coordinates common segments actual).val.get index) 1) point).x,
        (Grid.image (((coordinates common segments actual).val.get index) 0)
          (((coordinates common segments actual).val.get index) 1) point).y⟩ : Pair Rational parameter)) point))

/-- Each retained selected exterior polynomial keeps its complete original unit edge interval. -/
theorem exterior_unit (index : Fin (faceCount * 3)) (side : Fin 2) :
    (((exteriorEdges common segments actual meshes).val.get index) side).start = 0 ∧
      (((exteriorEdges common segments actual meshes).val.get index) side).stop = 1 := by
  have original := (exteriorEdges common segments actual meshes).property index side
  have unit := Grid.segment_unit (((coordinates common segments actual).val.get index) 0)
    (((coordinates common segments actual).val.get index) 1)
    (Grid.WholeSides.start Box.unit (exteriorSide side)) (Grid.WholeSides.finish Box.unit (exteriorSide side))
  exact ⟨(congrArg PolynomialEdge.start original).trans unit.1,
    (congrArg PolynomialEdge.stop original).trans unit.2⟩

/-- The unit bottom parameter is its actual original grid coordinate. -/
private theorem unit_bottom (time : Rational) : Affine.line (Corners.sideStart Box.unit 0)
    (Corners.sideFinish Box.unit 0 - Corners.sideStart Box.unit 0) time = (⟨time, 0⟩ : Canonical) := by
  apply Canonical.ext
  · change 0 + (time * (1 - 0) - 0 * (0 - 0)) = time
    ring1
  · change 0 + (time * (0 - 0) + 0 * (1 - 0)) = 0
    ring1

/-- The unit descending top preserves its actual whole parameter orientation. -/
private theorem unit_top (time : Rational) : Affine.line (Corners.sideStart Box.unit 2)
    (Corners.sideFinish Box.unit 2 - Corners.sideStart Box.unit 2) time = (⟨1 - time, 1⟩ : Canonical) := by
  apply Canonical.ext
  · change 1 + (time * (0 - 1) - 0 * (1 - 1)) = 1 - time
    ring1
  · change 1 + (time * (1 - 1) + 0 * (0 - 1)) = 1
    ring1

/-- The unit descending left preserves the original reversed raw-side convention. -/
private theorem unit_left (time : Rational) : Affine.line (Corners.sideStart Box.unit 3)
    (Corners.sideFinish Box.unit 3 - Corners.sideStart Box.unit 3) time = (⟨0, 1 - time⟩ : Canonical) := by
  apply Canonical.ext
  · change 0 + (time * (0 - 0) - 0 * (0 - 1)) = 0
    ring1
  · change 1 + (time * (0 - 1) + 0 * (0 - 0)) = 1 - time
    ring1

/-- The SAME original raw reversal is the whole left image of its retained normalization grid. -/
theorem raw_left_value (index : Fin (faceCount * 3)) (time : Rational) :
    Turn.Path.value (source common segments index).edge.reverse parameter time =
      let point := Affine.line (Corners.sideStart Box.unit 3)
        (Corners.sideFinish Box.unit 3 - Corners.sideStart Box.unit 3) (1 - time)
      let value := Grid.image (((coordinates common segments actual).val.get index) 0)
        (((coordinates common segments actual).val.get index) 1) point
      (⟨value.x, value.y⟩ : Pair Rational parameter) := by
  dsimp only
  rewrite [unit_left]
  have whole := Grid.Matrix.Corner.normalization_left (left common segments index) (right common segments index)
    ((matrices common segments actual).val.get index) ((coordinates common segments actual).val.get index)
    (realized common segments actual index) (raw common segments index) (1 - time)
  have scalar : 1 - (1 - time) = time := by ring1
  rewrite [scalar] at whole
  rewrite [scalar]
  exact congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational parameter)) whole.symm

/-- The actual descending top restriction has its complete original grid parameter. -/
theorem top_value (index : Fin (faceCount * 3)) (time : Rational) :
    Turn.Path.value (topEdge common segments actual meshes index) parameter time =
      (⟨(Grid.image (((coordinates common segments actual).val.get index) 0)
        (((coordinates common segments actual).val.get index) 1) ⟨1 - time, 1⟩).x,
        (Grid.image (((coordinates common segments actual).val.get index) 0)
          (((coordinates common segments actual).val.get index) 1) ⟨1 - time, 1⟩).y⟩ : Pair Rational parameter) :=
  (exterior_value common segments actual meshes index 1 time).trans
    (congrArg (fun point : Canonical =>
      (⟨(Grid.image (((coordinates common segments actual).val.get index) 0)
        (((coordinates common segments actual).val.get index) 1) point).x,
        (Grid.image (((coordinates common segments actual).val.get index) 0)
          (((coordinates common segments actual).val.get index) 1) point).y⟩ : Pair Rational parameter)) (unit_top
            time))

/-- Whole original predecessor incidence makes the SAME terminal connector the true negative top path. -/
theorem top_opposite (index : Fin (faceCount * 3)) (time : Rational) :
    Turn.Path.value (previousEdge common segments actual index) parameter time =
      -Turn.Path.value (topEdge common segments actual meshes index) parameter time :=
  ((connector_values common segments actual index).2 time).trans
    (congrArg (fun value => -value) (top_value common segments actual meshes index time).symm)

/-- Read the original predecessor leaf's stored pivot; no new frame or scan axis is selected. -/
abbrev previousAxis (index : Fin (faceCount * 3)) : Bool :=
  Vector.Pivot.axis (((strips common segments actual).get (priorIndex (owner := owner) index)).val.centers
    (Purelib.Topology.Surface.Triangulation.Quadrilateral.surface.incidence.corner (.boundary ⟨0, by decide⟩)).face)

/-- Scalar opposite-path transport keeps both original comparisons and their same interval products. -/
private theorem opposite_products {firstEdge secondEdge : PolynomialEdge}
    (first : Comparison firstEdge parameter) (second : Comparison secondEdge parameter)
    (lower : second.interval.lower = first.interval.lower)
    (upper : second.interval.upper = first.interval.upper)
    (opposite : ∀ time, Turn.Path.value secondEdge parameter time = -Turn.Path.value firstEdge parameter time)
    (axis : Bool) (products : Comparison.CoordinateProducts second axis) :
    Comparison.CoordinateProducts first axis := by
  intro time inside
  have priorInside : second.interval.Contains time :=
    ⟨lower.trans_le inside.1, inside.2.trans_eq upper.symm⟩
  have paid := products time priorInside
  have initial := opposite first.interval.lower
  have terminal := opposite time
  cases axis with
  | false =>
    have initialReal := congrArg Pair.re initial
    have terminalReal := congrArg Pair.re terminal
    rewrite [Pair.neg_re] at initialReal terminalReal
    change secondEdge.realPart.eval first.interval.lower =
      -firstEdge.realPart.eval first.interval.lower at initialReal
    change secondEdge.realPart.eval time = -firstEdge.realPart.eval time at terminalReal
    change 0 < secondEdge.realPart.eval second.interval.lower * secondEdge.realPart.eval time at paid
    change 0 < firstEdge.realPart.eval first.interval.lower * firstEdge.realPart.eval time
    rewrite [lower, initialReal, terminalReal] at paid
    exact paid.trans_eq (by ring1)
  | true =>
    have initialImaginary := congrArg Pair.im initial
    have terminalImaginary := congrArg Pair.im terminal
    rewrite [Pair.neg_im] at initialImaginary terminalImaginary
    change secondEdge.imagPart.eval first.interval.lower =
      -firstEdge.imagPart.eval first.interval.lower at initialImaginary
    change secondEdge.imagPart.eval time = -firstEdge.imagPart.eval time at terminalImaginary
    change 0 < secondEdge.imagPart.eval second.interval.lower * secondEdge.imagPart.eval time at paid
    change 0 < firstEdge.imagPart.eval first.interval.lower * firstEdge.imagPart.eval time
    rewrite [lower, initialImaginary, terminalImaginary] at paid
    exact paid.trans_eq (by ring1)

/-- The exact negative top inherits whole-coordinate products from the SAME original predecessor controller. -/
theorem top_products (index : Fin (faceCount * 3)) :
    Comparison.CoordinateProducts (topComparison common segments actual meshes index)
      (previousAxis common segments actual index) := by
  let first := topComparison common segments actual meshes index
  let before := previousComparison common segments actual meshes index
  have lower := (before.start_eq.trans (previous_unit common segments actual index).1).trans
    (first.start_eq.trans (exterior_unit common segments actual meshes index 1).1).symm
  have upper := (before.stop_eq.trans (previous_unit common segments actual index).2).trans
    (first.stop_eq.trans (exterior_unit common segments actual meshes index 1).2).symm
  exact opposite_products first before lower upper (top_opposite common segments actual meshes index)
    (previousAxis common segments actual index) (previous_products common segments actual meshes index)

/-- The whole top reads the original independent terminal-length eigenray action. -/
private theorem top_action (index : Fin (faceCount * 3)) (time : Rational) :
    Turn.Path.value (topEdge common segments actual meshes index) parameter time =
      (⟨(Vector.scale (time + (1 - time) *
        (source common segments index).comparison.traversal.terminal.length⁻¹) (right common segments index)).x,
        (Vector.scale (time + (1 - time) *
          (source common segments index).comparison.traversal.terminal.length⁻¹) (right common segments index)).y⟩ :
        Pair Rational parameter) := by
  exact (top_value common segments actual meshes index time).trans (congrArg (fun point : Point Rational =>
    (⟨point.x, point.y⟩ : Pair Rational parameter))
    (Grid.Matrix.Corner.normalization_top (source common segments index).comparison
      (left common segments index) (right common segments index)
      ((bases common segments actual).val.get index) ((inverses common segments actual).val.get index)
      ((inverses common segments actual).property index) ((bases common segments actual).property index)
      ((matrices common segments actual).val.get index) ((matrices common segments actual).property index)
      ((coordinates common segments actual).val.get index) (realized common segments actual index) time))

/-- The affine top starts at the SAME original cached terminal direction coordinates. -/
@[expose] def topFirst (index : Fin (faceCount * 3)) : Canonical :=
  ⟨(source common segments index).comparison.traversal.terminal.direction.value.re,
    (source common segments index).comparison.traversal.terminal.direction.value.im⟩

/-- The affine top ends at the SAME original raw incoming ray coordinates. -/
@[expose] def topLast (index : Fin (faceCount * 3)) : Canonical := (source common segments index).last

include actual in
/-- Original normalization actions identify the cached terminal direction without an endpoint-only path claim. -/
private theorem terminal_normalized (index : Fin (faceCount * 3)) :
    Vector.scale (source common segments index).comparison.traversal.terminal.length⁻¹
      (right common segments index) =
      (⟨(topFirst common segments index).re, (topFirst common segments index).im⟩ : Point Rational) := by
  have action := (Grid.Matrix.Corner.normalization_actions (source common segments index).comparison
    (left common segments index) (right common segments index)
    ((bases common segments actual).val.get index) ((inverses common segments actual).val.get index)
    ((inverses common segments actual).property index) ((bases common segments actual).property index)
    ((matrices common segments actual).val.get index) ((matrices common segments actual).property index)).2
  have endpoints := (Grid.Matrix.Corner.normalization_endpoints (source common segments index).comparison
    (left common segments index) (right common segments index)
    ((bases common segments actual).val.get index) ((inverses common segments actual).val.get index)
    ((inverses common segments actual).property index) ((bases common segments actual).property index)
    ((matrices common segments actual).val.get index) ((matrices common segments actual).property index)
    (raw common segments index) (unit common segments index)).2
  exact action.symm.trans endpoints

/-- The actual top's real polynomial is affine between its SAME original cached endpoints. -/
theorem top_real (index : Fin (faceCount * 3)) (time : Rational) :
    (topEdge common segments actual meshes index).realPart.eval time = (topFirst common segments index).re +
      time * ((topLast common segments index).re - (topFirst common segments index).re) := by
  have value := congrArg Pair.re (top_action common segments actual meshes index time)
  have initial := congrArg Point.x (terminal_normalized common segments actual index)
  change (source common segments index).comparison.traversal.terminal.length⁻¹ *
    (right common segments index).x = (topFirst common segments index).re at initial
  change (topEdge common segments actual meshes index).realPart.eval time =
    (time + (1 - time) * (source common segments index).comparison.traversal.terminal.length⁻¹) *
      (right common segments index).x at value
  have last : (topLast common segments index).re = (right common segments index).x := rfl
  exact value.trans (by rewrite [← initial, last]; ring1)

/-- The actual top's imaginary polynomial is affine between its SAME original cached endpoints. -/
theorem top_imaginary (index : Fin (faceCount * 3)) (time : Rational) :
    (topEdge common segments actual meshes index).imagPart.eval time = (topFirst common segments index).im +
      time * ((topLast common segments index).im - (topFirst common segments index).im) := by
  have value := congrArg Pair.im (top_action common segments actual meshes index time)
  have initial := congrArg Point.y (terminal_normalized common segments actual index)
  change (source common segments index).comparison.traversal.terminal.length⁻¹ *
    (right common segments index).y = (topFirst common segments index).im at initial
  change (topEdge common segments actual meshes index).imagPart.eval time =
    (time + (1 - time) * (source common segments index).comparison.traversal.terminal.length⁻¹) *
      (right common segments index).y at value
  have last : (topLast common segments index).im = (right common segments index).y := rfl
  exact value.trans (by rewrite [← initial, last]; ring1)

/-- The actual completed normalization grids derive the original signed connector/corner inventory.

Every mesh, side word and target-D controller is retained. Whole-side
geometry and original raw-reversal provenance derive each local relation
through the existing grid law before the finite ordered word is folded.
The relation retains both connector folds and the original raw frame word;
no interior/developed/phase/source/Euler residual is discarded or assumed.
-/
@[expose] def Inventory (items : List (Fin (faceCount * 3))) : Prop :=
    Lifted.compose
      (Lifted.sum common.positive (fun index =>
        (firstComparison common segments actual meshes index).traversal.turn) items)
      (Lifted.compose
        (Lifted.sum common.positive (fun index =>
          (physicalComparison common segments actual meshes index).traversal.turn) items)
        (Lifted.sum common.positive (fun index =>
          (previousComparison common segments actual meshes index).traversal.turn) items)) =
    Lifted.sum common.positive (fun index => (source common segments index).comparison.traversal.turn) items

/-- The retained grid meshes derive their signed whole-boundary inventory. -/
theorem inventory (items : List (Fin (faceCount * 3))) : Inventory common segments actual meshes items := by
  have bottom (index : Fin (faceCount * 3)) (time : Rational) :
      Turn.Path.value (firstEdge common segments actual index) parameter time =
        let point := Affine.line (Corners.sideStart Box.unit 0)
          (Corners.sideFinish Box.unit 0 - Corners.sideStart Box.unit 0) time
        let value := Grid.image (((coordinates common segments actual).val.get index) 0)
          (((coordinates common segments actual).val.get index) 1) point
        (⟨value.x, value.y⟩ : Pair Rational parameter) := by
    dsimp only
    rewrite [unit_bottom]
    exact (connector_values common segments actual index).1 time
  have rawUnit (index : Fin (faceCount * 3)) :
      (source common segments index).edge.start = 0 ∧ (source common segments index).edge.stop = 1 :=
    ⟨(source common segments index).comparison.start_eq.symm.trans (unit common segments index).1,
      (source common segments index).comparison.stop_eq.symm.trans (unit common segments index).2⟩
  exact Grid.Filled.corner_sum_of_comparisons common.positive items (fun _ => Box.unit)
    (fun index => ((coordinates common segments actual).val.get index) 0)
    (fun index => ((coordinates common segments actual).val.get index) 1)
    (fun index => (horizontal common segments actual).val.get index)
    (fun index => (vertical common segments actual).val.get index)
    (fun index => Grid.Matrix.Corner.scaledFloor ((matrices common segments actual).val.get index)
      (left common segments index) (right common segments index)
      (source common segments index).comparison.traversal.initial.length⁻¹
      (source common segments index).comparison.traversal.terminal.length⁻¹)
    (preparedAt common segments actual) (fun index => (fillings common segments actual meshes).get index)
    (fun index => (meshComparisons common segments actual meshes).get index)
    (fun _ => unit_proper) (fun index => ((corners common segments actual).get index).property)
    (fun index => (decompositions common segments actual meshes).val.get index)
    (decompositions common segments actual meshes).property
    (fun index => (codes common segments actual meshes).val.get index)
    (codes common segments actual meshes).property
    (fun index => (slots common segments actual meshes).val.get index)
    (slots_selected common segments actual (fillings common segments actual meshes)
      (decompositions common segments actual meshes) (codes common segments actual meshes)
      (slots common segments actual meshes))
    (firstEdge common segments actual) (physicalEdge common segments actual meshes)
    (topEdge common segments actual meshes) (fun index => (source common segments index).edge)
    (previousEdge common segments actual) (firstComparison common segments actual meshes)
    (physicalComparison common segments actual meshes) (topComparison common segments actual meshes)
    (fun index => (source common segments index).comparison) (previousComparison common segments actual meshes)
    (fun index => (backwards common segments actual meshes).val.get index)
    (first_unit common segments actual) (fun index => exterior_unit common segments actual meshes index 0)
    (fun index => exterior_unit common segments actual meshes index 1) rawUnit (previous_unit common segments actual)
    bottom (fun index time => exterior_value common segments actual meshes index 0 time)
    (fun index time => exterior_value common segments actual meshes index 1 time) (raw_left_value common segments
      actual)
    (topFirst common segments) (topLast common segments) (top_real common segments actual meshes)
    (top_imaginary common segments actual meshes) (top_opposite common segments actual meshes)
    (previousAxis common segments actual) (previousAxis common segments actual)
    (top_products common segments actual meshes) (previous_products common segments actual meshes)
    (backwards common segments actual meshes).property

/-- Original coding transports the complete raw frame word to the SAME retained corner enumeration.

The equality preserves the original finite order and every complete lifted
scan reading. The independently derived frame_segments_vertex_sum and
Euler reference can consume its right side unchanged; no proposed total,
count or period calibration is introduced.
-/
theorem raw_frame_sum (enumeration : CornerEnumeration surface) :
    Lifted.sum common.positive (fun index => (source common segments index).comparison.traversal.turn)
        (enumeration.faces.map (fun occurrence => occurrence.code)) =
      Lifted.sum common.positive (fun occurrence =>
        (common.frameSegmentAt segments occurrence).comparison.traversal.turn) enumeration.faces := by
  have order := Lifted.sum_map common.positive
    (fun index => (source common segments index).comparison.traversal.turn)
    (fun occurrence : Corner owner => occurrence.code) enumeration.faces
  have entries := Lifted.sum_congr common.positive enumeration.faces
    (fun occurrence => (source common segments occurrence.code).comparison.traversal.turn)
    (fun occurrence => (common.frameSegmentAt segments occurrence).comparison.traversal.turn)
    (fun occurrence _ => congrArg (fun corner : Corner owner =>
      (common.frameSegmentAt segments corner).comparison.traversal.turn) occurrence.ofCode_code)
  exact order.trans entries

end Inventory

variable (meshes : Meshes common segments actual)

/-- Retained whole-strip geometry, endpoint samples and independent scan readings at the original common parameter.

The two orientations select the same original leaf's initial or terminal
connector. Its original source sample retains the ray and L1 length, while
the supplied target-parameter comparison retains its own cover, crossings,
endpoint cuts and raw winding. No parameter multiplication is identified.
-/
@[expose] def ConnectorReadings (index : Fin (faceCount * 3)) (reversed : Bool) : Prop :=
  let slot : Slot Purelib.Topology.Surface.Triangulation.Quadrilateral.disk :=
    .boundary (if reversed then ⟨0, by decide⟩ else ⟨2, by decide⟩)
  let edge := path ((strips common segments actual).get index).val.originalPaths slot
  let comparison := comparison ((stripComparisons common segments actual meshes).get index) slot
  let sample := (source common segments index).comparison.traversal.initial
  let factor := sample.length⁻¹
  (∀ time, Turn.Path.value edge parameter time =
    Pair.scale (((1 - (if reversed then 1 - time else time)) +
      (if reversed then 1 - time else time) * factor) * sample.length) sample.direction.value) ∧
    comparison.traversal.initial.direction = sample.direction ∧
    comparison.traversal.terminal.direction = sample.direction ∧
    comparison.traversal.crossings = 0 ∧
    comparison.traversal.turn = Lifted.zero common.positive ∧
    edge.doubledWinding = Turn.Path.Winding.quarterPhase edge edge.stop -
      Turn.Path.Winding.quarterPhase edge edge.start + 4 * comparison.traversal.crossings ∧
    Turn.Path.Winding.quarterPhase edge edge.stop = Turn.Path.Winding.quarterPhase edge edge.start ∧
    edge.doubledWinding = 0

/-- The original initial endpoint has the same coordinates in its retained parameter-one sample view. -/
private theorem initial_value_one (index : Fin (faceCount * 3)) :
    (⟨(left common segments index).x, (left common segments index).y⟩ : Pair Rational 1) =
      Turn.Path.value (source common segments index).edge 1
        (source common segments index).comparison.interval.lower := by
  have initial := (congrArg (Turn.Path.value (source common segments index).edge parameter)
    (unit common segments index).1).trans ((raw common segments index 0).trans
      (show _ = (⟨(left common segments index).x, (left common segments index).y⟩ : Pair Rational parameter) by
        apply Pair.ext <;> ring1))
  exact Pair.ext (congrArg (fun value : Pair Rational parameter => value.re) initial).symm
    (congrArg (fun value : Pair Rational parameter => value.im) initial).symm

/-- Whole positive scaling derives both connector orientations' complete readings without another scan.

The source sample's parameter-one view changes only its coordinate index.
The original strip realization and target-parameter comparison then give
the actual whole ray before endpoint directions, zero crossings and lift,
and the explicit open raw law before endpoint-phase equality and raw zero.
-/
theorem connector_readings (index : Fin (faceCount * 3)) (reversed : Bool) :
    ConnectorReadings common segments actual meshes index reversed := by
  let sample := (source common segments index).comparison.traversal.initial
  have retained := Grid.Matrix.Strip.scale_connector_readings_of_comparisons sample.length⁻¹
    (Field.inv_pos_direct sample.positive)
    (left common segments index) (strip_realized common segments actual index)
    ((strips common segments actual).get index).val ((strips common segments actual).get index).property
    rfl rfl (sample.withParameter 1) (initial_value_one common segments index)
    ((stripComparisons common segments actual meshes).get index) reversed
  refine ⟨?_, retained.2.1.trans (sample_roundtrip sample).2,
    retained.2.2.1.trans (sample_roundtrip sample).2, retained.2.2.2⟩
  intro time
  have length := congrArg (fun value : Rational =>
    ((1 - (if reversed then 1 - time else time)) +
      (if reversed then 1 - time else time) * sample.length⁻¹) * value) (sample_roundtrip sample).1
  exact (retained.1 time).trans (congrArg₂ (fun size direction => Pair.scale size direction) length
    (congrArg Direction.value (sample_roundtrip sample).2))

/-- The scalar lift field of the same retained connector at its original parameter and orientation. -/
@[expose] def ConnectorTurn (index : Fin (faceCount * 3)) (reversed : Bool) : Prop :=
    let slot : Slot Purelib.Topology.Surface.Triangulation.Quadrilateral.disk :=
      .boundary (if reversed then ⟨0, by decide⟩ else ⟨2, by decide⟩)
    (comparison ((stripComparisons common segments actual meshes).get index) slot).traversal.turn =
      Lifted.zero common.positive

/-- Each retained connector's scalar full lift is zero by its abstract leaf/sample geometry. -/
theorem connector_turn (index : Fin (faceCount * 3)) (reversed : Bool) :
    ConnectorTurn common segments actual meshes index reversed := by
  let sample := (source common segments index).comparison.traversal.initial
  have reading := strip_connector_turn sample.length⁻¹ (Field.inv_pos_direct sample.positive)
    (left common segments index) (strip_realized common segments actual index)
    ((strips common segments actual).get index).val ((strips common segments actual).get index).property
    rfl rfl sample (initial_value_one common segments index)
    ((stripComparisons common segments actual meshes).get index) reversed
  exact reading

/-- The two exact original connector words retain their pointwise-derived zero lift readings. -/
@[expose] def ConnectorFolds (items : List (Fin (faceCount * 3))) : Prop :=
    Lifted.sum common.positive (fun index =>
      (firstComparison common segments actual meshes index).traversal.turn) items = Lifted.zero common.positive ∧
    Lifted.sum common.positive (fun index =>
      (previousComparison common segments actual meshes index).traversal.turn) items = Lifted.zero common.positive

/-- Both actual connector folds vanish through the same retained whole positive-ray geometry. -/
theorem connector_folds (items : List (Fin (faceCount * 3))) :
    ConnectorFolds common segments actual meshes items :=
  zero_connector_folds common.positive
    (fun index => (firstComparison common segments actual meshes index).traversal.turn)
    (fun index => (previousComparison common segments actual meshes index).traversal.turn) items
    (fun index => connector_turn common segments actual meshes index false)
    (fun index => connector_turn common segments actual meshes (priorIndex (owner := owner) index) true)

/-- The actual filled normalization word equals its independently retained original frame-segment word.

The existing signed mesh inventory retains both connector words. Their
whole-ray readings prove the cancellations, and original corner coding
then preserves the supplied enumeration and every original frame scan.
No metric isometry, developed/source residual or Euler equality is assumed.
-/
theorem normalized_frame_sum (enumeration : CornerEnumeration surface) :
    Lifted.sum common.positive (fun index =>
      (physicalComparison common segments actual meshes index).traversal.turn)
      (enumeration.faces.map (fun occurrence => occurrence.code)) =
    Lifted.sum common.positive (fun occurrence =>
      (common.frameSegmentAt segments occurrence).comparison.traversal.turn) enumeration.faces := by
  let items := enumeration.faces.map (fun occurrence => occurrence.code)
  have scalar := contract_zero_connectors common.positive
    (fun index => (firstComparison common segments actual meshes index).traversal.turn)
    (fun index => (physicalComparison common segments actual meshes index).traversal.turn)
    (fun index => (previousComparison common segments actual meshes index).traversal.turn) items
    (fun index => connector_turn common segments actual meshes index false)
    (fun index => connector_turn common segments actual meshes (priorIndex (owner := owner) index) true)
  exact (scalar.symm.trans (inventory common segments actual meshes items)).trans
    (raw_frame_sum common segments enumeration)

/-- Every retained normalized right-side scan reads its SAME original frame-segment scan, with all cut terms.

The original preparation chain supplies the same basis, inverse, matrix
and polynomial realization. The exterior edge's complete original factory
equation identifies its whole right side; neither comparison is rebuilt.
-/
theorem physical_readings (index : Fin (faceCount * 3)) :
    Grid.Matrix.Corner.NormalizationReadings (source common segments index).comparison
      (physicalComparison common segments actual meshes index) := by
  have edgeOriginal := (exteriorEdges common segments actual meshes).property index 0
  change physicalEdge common segments actual meshes index = Grid.segment
    (((coordinates common segments actual).val.get index) 0)
    (((coordinates common segments actual).val.get index) 1) ⟨1, 0⟩ ⟨1, 1⟩ at edgeOriginal
  exact Grid.Matrix.Corner.normalization_readings (source common segments index).comparison
    (left common segments index) (right common segments index)
    ((bases common segments actual).val.get index) ((inverses common segments actual).val.get index)
    ((inverses common segments actual).property index) ((bases common segments actual).property index)
    ((matrices common segments actual).val.get index) ((matrices common segments actual).property index)
    ((coordinates common segments actual).val.get index) (realized common segments actual index)
    (raw common segments index) (unit common segments index) edgeOriginal
    (physicalComparison common segments actual meshes index)

end Normalization

end Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter

end
