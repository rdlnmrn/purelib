module

public import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale

import Purelib.Geometry.Surfaces.Triangulation.Turning.Evaluation
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Transport
public import Purelib.Geometry.Plane.Metric.Frame
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Geometry.Surfaces.Triangulation.Realization
public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Seam
public import Purelib.Geometry.Surfaces.Triangulation.Face.Isometry
import Purelib.Geometry.Triangles.Metric.Direction
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Original paired-cell metric transitions

Each original internal cell owns its two actual face-corner occurrences.
The retained common-parameter factors and face quadrances construct rational
frames at the original source vector and the opposite target vector. Their
actual cached quadrance match supplies an oriented isometry of the original
face metrics, retaining the computed inverse and product.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Algebra.Quadratic
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Plane.Point.Vector (opposite transform)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}

/-- Regard an ordinary realization as an occurrence matching on its original face bank.

The original incidence supplies the occurrence tables, and the existing
matched-edge certificates refer to the same slots and cached quadrances.
-/
@[expose] def Realization.occurrenceMatching (realization : Realization surface inputs) :
    Occurrence.Matching (Surface.Triangulation.OccurrenceIncidence.ofIncidence surface.incidence) inputs :=
  ⟨realization.bank, realization.matched⟩

namespace Turning

namespace CommonParameter

/-- A genuine signed chart pullback relates an independent corner scan to the same original common-parameter corner.

The actual face, dissection vectors and positive stored face map remain
indexed by the supplied occurrence. Its retained target parameter map
composes with that same face map; true metric and determinant equations
identify the original affine endpoint images. Both direction and full
signed winding follow from the independent scan's whole-edge geometry.
-/
theorem corner_pullback_segment_turn (common : CommonParameter realization.bank parameter)
    (occurrence : Surface.Triangulation.Corner owner) (target : Gram Rational) (targetPositive : target.Positive)
    (canonical : target.matrix = ⟨1, 0, 0, target.determinant⟩) (map : Matrix2.Invertible Rational)
    (matrixOriginal : (inputs occurrence.face).form.matrix = (target.pullback map.matrix).matrix)
    (change : Pair.ParameterMap Rational parameter target.determinant) (changePositive : 0 < change.factor)
    (reversed : Bool)
    (factorOriginal : change.factor * (common.maps.get occurrence.face).factor =
      if reversed then -map.matrix.determinant else map.matrix.determinant)
    (first last : Canonical)
    (firstOriginal : (⟨first.re, first.im⟩ : Point Rational) =
      transform map.matrix ((realization.bank.get occurrence.face).triangle.edgeVectorAt occurrence.position))
    (lastOriginal : (⟨last.re, last.im⟩ : Point Rational) =
      transform map.matrix ((realization.bank.get occurrence.face).triangle.rightVectorAt occurrence.position))
    (edge : PolynomialEdge) (comparison : Comparison edge target.determinant)
    (real : ∀ time, edge.realPart.eval time = first.re + time * (last.re - first.re))
    (imaginary : ∀ time, edge.imagPart.eval time = first.im + time * (last.im - first.im))
    (start : edge.start = 0) (stop : edge.stop = 1) :
    comparison.traversal.turn = if reversed then
      (Lifted.transport change changePositive targetPositive.2 (common.corner occurrence)).inverse
    else Lifted.transport change changePositive targetPositive.2 (common.corner occurrence) := by
  let face := realization.bank.get occurrence.face
  let combined := (common.maps.get occurrence.face).compose change
  have combinedPositive : 0 < combined.factor :=
    Arithmetic.mul_pos_direct changePositive (common.factor_positive occurrence.face)
  have actual := face.pullback_comparison_turn occurrence.position target targetPositive canonical map matrixOriginal
    combined combinedPositive reversed factorOriginal first last firstOriginal lastOriginal
    edge comparison real imaginary start stop
  have transported := Lifted.transport_parameters_compose (common.maps.get occurrence.face) change
    (common.factor_positive occurrence.face) changePositive common.positive targetPositive.2
    (face.cornerTurn occurrence.position)
  cases reversed with
  | false => exact actual.trans transported
  | true => exact actual.trans (congrArg Lifted.inverse transported)

/-- Construct a rational frame at the original cached outgoing vector using its retained face quadrance and factor. -/
@[expose] def frame (common : CommonParameter realization.bank parameter)
    (occurrence : Surface.Triangulation.Corner owner) :
    Gram.Frame (inputs occurrence.face).form (common.maps.get occurrence.face)
      ((realization.bank.get occurrence.face).triangle.edgeVectorAt occurrence.position) :=
  realization.occurrenceMatching.frame (fun face => common.maps.get face) common.factor_positive occurrence

/-- Construct the opposite original outgoing frame while adopting that same retained quadrance and parameter factor. -/
@[expose] def oppositeFrame (common : CommonParameter realization.bank parameter)
    (occurrence : Surface.Triangulation.Corner owner) :
    Gram.Frame (inputs occurrence.face).form (common.maps.get occurrence.face)
      (opposite ((realization.bank.get occurrence.face).triangle.edgeVectorAt occurrence.position)) :=
  realization.occurrenceMatching.oppositeFrame (fun face => common.maps.get face) common.factor_positive occurrence

/-- The actual two frame-coordinate rays at one original dissection corner have positive endpoint determinant.

The original cached dissection supplies its genuine orientation. The same
retained frame has positive determinant, so its actual matrix action
preserves the selected ordered corner rays.
-/
theorem corner_frame_orientation (common : CommonParameter realization.bank parameter)
    (occurrence : Surface.Triangulation.Corner owner) {axis : Point Rational}
    (frame : Gram.Frame (inputs occurrence.face).form (common.maps.get occurrence.face) axis) :
    let face := realization.bank.get occurrence.face
    let left := transform frame.map.matrix (face.triangle.edgeVectorAt occurrence.position)
    let right := transform frame.map.matrix (face.triangle.rightVectorAt occurrence.position)
    0 < left.x * right.y - left.y * right.x := by
  have actual := Purelib.Geometry.Plane.Point.Vector.transform_determinant frame.map.matrix
    ((realization.bank.get occurrence.face).triangle.edgeVectorAt occurrence.position)
    ((realization.bank.get occurrence.face).triangle.rightVectorAt occurrence.position)
  have paid := Fraction.Order.Arithmetic.mul_pos_direct frame.oriented
    ((realization.bank.get occurrence.face).triangle.edge_orientation occurrence.position)
  have geometric := paid.trans_eq actual.symm
  have scalar (left right : Point Rational) : Point.Determinant.positionDeterminant left right =
      left.x * right.y - left.y * right.x := by
    unfold Point.Determinant.positionDeterminant
    ring1
  exact geometric.trans_eq (scalar _ _)

/-- An original frame-corner segment retains its actual two coordinate rays and independent comparison owner. -/
abbrev FrameSegment (common : CommonParameter realization.bank parameter)
    (occurrence : Surface.Triangulation.Corner owner) {axis : Point Rational}
    (frame : Gram.Frame (inputs occurrence.face).form (common.maps.get occurrence.face) axis) :=
  let face := realization.bank.get occurrence.face
  let left := transform frame.map.matrix (face.triangle.edgeVectorAt occurrence.position)
  let right := transform frame.map.matrix (face.triangle.rightVectorAt occurrence.position)
  Path.Winding.Comparison
    (Gaussian.Path.Segment.segment coordinatePolynomial (⟨left.x, left.y⟩ : Canonical) ⟨right.x, right.y⟩) parameter

/-- An actual independently scanned frame-corner segment has the same complete signed turn as its retained corner.

The true dissection and frame determinants derive positive sector order.
The two actual cached endpoint samples derive the relative coordinate
reading, and the original segment theorem supplies the full lifted turn.
No winding, crossing count or proposed corner equality is supplied.
-/
theorem corner_frame_segment_turn (common : CommonParameter realization.bank parameter)
    (occurrence : Surface.Triangulation.Corner owner) {axis : Point Rational}
    (frame : Gram.Frame (inputs occurrence.face).form (common.maps.get occurrence.face) axis)
    (comparison : common.FrameSegment occurrence frame) :
    comparison.traversal.turn = common.corner occurrence := by
  let face := realization.bank.get occurrence.face
  let left := transform frame.map.matrix (face.triangle.edgeVectorAt occurrence.position)
  let right := transform frame.map.matrix (face.triangle.rightVectorAt occurrence.position)
  have rawNonzero := frame.turn_coordinates_nonzero face.positive _ _
    (face.triangle.edgeVectorAt_nonzero occurrence.position)
    (face.triangle.rightVectorAt_nonzero occurrence.position)
  have relative := comparison.relative_direction_of_segment (⟨left.x, left.y⟩ : Canonical)
    ⟨right.x, right.y⟩ rawNonzero
  have actualDirection := common.corner_frame_direction occurrence frame
  have sector := comparison.turn_of_segment (⟨left.x, left.y⟩ : Canonical) ⟨right.x, right.y⟩
    (common.corner_frame_orientation occurrence frame)
  rewrite [relative, ← actualDirection] at sector
  exact sector.trans (Lifted.ext rfl (common.corner_winding occurrence).symm)

/-- Actual independent corner scans retain a separately supplied original frame at each face.

The dependent rows preserve every original face, metric, common-parameter
map and axis. Each entry is the original mapped-segment tuple, including
its computed endpoints, affine edge and independently computed comparison.
-/
abbrev FrameSegments (common : CommonParameter realization.bank parameter)
    (axes : Fin faceCount → Point Rational)
    (frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face)) :=
  DependentVector fun face : Fin faceCount => DependentVector fun position : Fin 3 =>
    Face.MappedSegment (realization.bank.get face) (frames.get face).map parameter position

/-- Construct the retained face-frame corner rows once from their original realized faces and supplied frames.

Each row reads its same original face and frame map once. The original
mapped-segment constructor then computes two endpoint images, one affine
edge and one independent scan per corner; later readers use those entries.
-/
def frameSegments (common : CommonParameter realization.bank parameter)
    (axes : Fin faceCount → Point Rational)
    (frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face)) :
    FrameSegments common axes frames :=
  DependentVector.ofFn fun face =>
    let original := realization.bank.get face
    let map := (frames.get face).map
    DependentVector.ofFn fun position => original.mappedSegment position map parameter common.positive

/-- Read the same retained face-frame segment at its original bounded occurrence without rebuilding an edge or scan. -/
@[expose] def frameSegmentAt (common : CommonParameter realization.bank parameter)
    {axes : Fin faceCount → Point Rational}
    {frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face)}
    (segments : common.FrameSegments axes frames) (occurrence : Surface.Triangulation.Corner owner) :
    Face.MappedSegment (realization.bank.get occurrence.face) (frames.get occurrence.face).map parameter
      occurrence.position := (segments.get occurrence.face).get occurrence.position

/-- Each actual retained face-frame comparison has the original corner's complete signed lift.

The supplied tuple's exact edge and endpoint equations identify the same
original frame segment. Positive frame and triangle determinants give the
whole-path sector reading, including its winding; no crossing or turn is
supplied as a premise and neither scan nor frame is reconstructed.
-/
theorem frameSegmentAt_turn (common : CommonParameter realization.bank parameter)
    {axes : Fin faceCount → Point Rational}
    {frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face)}
    (segments : common.FrameSegments axes frames) (occurrence : Surface.Triangulation.Corner owner) :
    (common.frameSegmentAt segments occurrence).comparison.traversal.turn = common.corner occurrence := by
  let actual := common.frameSegmentAt segments occurrence
  let frame := frames.get occurrence.face
  have coordinate (value : Canonical) (point : Point Rational)
      (same : (⟨value.re, value.im⟩ : Point Rational) = point) : value = ⟨point.x, point.y⟩ := by
    cases value
    cases point
    cases same
    rfl
  have first := coordinate actual.first _ actual.first_original
  have last := coordinate actual.last _ actual.last_original
  have edge := actual.edge_original.trans
    (congrArg₂ (Gaussian.Path.Segment.segment coordinatePolynomial) first last)
  have original := common.corner_frame_segment_turn occurrence frame (actual.comparison.cast edge)
  exact (Comparison.cast_turn edge actual.comparison).symm.trans original

end CommonParameter

namespace Seam

/-- The source frame retains this original internal cell's actual source occurrence and outgoing vector. -/
@[expose] def SourceFrame (common : CommonParameter realization.bank parameter)
    (cell : Fin owner.internalEdges.length) : Type :=
  let occurrence := surface.incidence.corner (.interior cell false)
  Gram.Frame (inputs occurrence.face).form (common.maps.get occurrence.face)
    ((realization.bank.get occurrence.face).triangle.edgeVectorAt occurrence.position)

/-- The target frame retains this same original cell's actual target occurrence and opposite outgoing vector. -/
@[expose] def TargetFrame (common : CommonParameter realization.bank parameter)
    (cell : Fin owner.internalEdges.length) : Type :=
  let occurrence := surface.incidence.corner (.interior cell true)
  Gram.Frame (inputs occurrence.face).form (common.maps.get occurrence.face)
    (opposite ((realization.bank.get occurrence.face).triangle.edgeVectorAt occurrence.position))

end Seam

set_option genInjectivity false in
/-- An oriented metric transition across one original paired cell in its supplied original common parameter.

The original realization, parameter-map bank and cell remain indices. The two
frames adopt actual face caches; their transition retains the actual inverse,
matrix product, original metric isometry and source-to-opposite-target law.
-/
structure Seam (common : CommonParameter realization.bank parameter) (cell : Fin owner.internalEdges.length) where
  /-- The retained original source ray frame. -/
  source : Seam.SourceFrame common cell
  /-- The retained opposite original target ray frame. -/
  target : Seam.TargetFrame common cell
  /-- The actual oriented transition built from those same retained frames. -/
  transition : Gram.Frame.Transition source target

constructive_injectivity Seam

namespace Seam

/-- The actual seam's parameter transport is the same original retained face-to-face parameter map. -/
theorem parameterMap_eq {common : CommonParameter realization.bank parameter} {cell : Fin owner.internalEdges.length}
    (seam : Seam common cell) :
    seam.transition.isometry.parameterMap = common.between
      (surface.incidence.corner (.interior cell false)).face
      (surface.incidence.corner (.interior cell true)).face := by
  apply Pair.ParameterMap.ext
  change seam.transition.isometry.factor =
    (common.maps.get (surface.incidence.corner (.interior cell true)).face).factor⁻¹ *
      (common.maps.get (surface.incidence.corner (.interior cell false)).face).factor
  calc
    _ = _ := seam.transition.factor_readback
    _ = _ := Fraction.mul_comm _ _

/-- Construct the actual seam isometry from the same original paired occurrences and their retained quadrance match. -/
@[expose] def ofCell (common : CommonParameter realization.bank parameter) (cell : Fin owner.internalEdges.length) :
    Seam common cell :=
  let first := surface.incidence.corner (.interior cell false)
  let last := surface.incidence.corner (.interior cell true)
  let source := common.frame first
  let target := common.oppositeFrame last
  let matched : source.quadrance = target.quadrance := realization.matched cell
  let transition := Gram.Frame.Transition.ofFrames source target matched
  ⟨source, target, transition⟩

/-- The actual original seam product maps the original source outgoing vector to the opposite target outgoing vector. -/
theorem edge_readback {common : CommonParameter realization.bank parameter} {cell : Fin owner.internalEdges.length}
    (seam : Seam common cell) :
    transform seam.transition.map.matrix
      ((realization.bank.get (surface.incidence.corner (.interior cell false)).face).triangle.edgeVectorAt
        (surface.incidence.corner (.interior cell false)).position) =
      opposite ((realization.bank.get (surface.incidence.corner (.interior cell true)).face).triangle.edgeVectorAt
        (surface.incidence.corner (.interior cell true)).position) := seam.transition.axis_eq

/-- Two actual physical chart isometries identify the retained seam map from its original axis and factor laws.

The same original source quadrance constructs only an erased common-frame
witness. The supplied seam, both chart matrices and both actual face metrics
remain unchanged; no transition-matrix equality is an input.
-/
theorem map_of_isometries {common : CommonParameter realization.bank parameter}
    {cell : Fin owner.internalEdges.length} (seam : Seam common cell)
    {physicalForm : Gram Rational} (physicalChange : Pair.ParameterMap Rational physicalForm.determinant parameter)
    (positive : 0 < physicalChange.factor) (sourceMap targetMap : Matrix2.Invertible Rational)
    (sourceIsometry : Gram.Isometry
      (inputs (surface.incidence.corner (.interior cell false)).face).form physicalForm sourceMap)
    (targetIsometry : Gram.Isometry
      (inputs (surface.incidence.corner (.interior cell true)).face).form physicalForm targetMap)
    (sourceFactor : (common.maps.get (surface.incidence.corner (.interior cell false)).face).factor =
      physicalChange.factor * sourceIsometry.factor)
    (targetFactor : (common.maps.get (surface.incidence.corner (.interior cell true)).face).factor =
      physicalChange.factor * targetIsometry.factor)
    (axes : transform sourceMap.matrix
      ((realization.bank.get (surface.incidence.corner (.interior cell false)).face).triangle.edgeVectorAt
        (surface.incidence.corner (.interior cell false)).position) =
      transform targetMap.matrix
        (opposite ((realization.bank.get (surface.incidence.corner (.interior cell true)).face).triangle.edgeVectorAt
          (surface.incidence.corner (.interior cell true)).position))) :
    seam.transition.map = Matrix2.Invertible.mul targetMap.inverse sourceMap := by
  let axis := (realization.bank.get (surface.incidence.corner (.interior cell false)).face).triangle.edgeVectorAt
    (surface.incidence.corner (.interior cell false)).position
  let physical := Gram.Frame.ofQuadrance physicalChange positive (transform sourceMap.matrix axis)
    seam.source.quadrance
    (seam.source.quadrance_eq.trans (sourceIsometry.quadrance axis).symm) seam.source.positive
  have source := seam.source.map_isometry physical sourceIsometry rfl sourceFactor
  have target := seam.target.map_isometry physical targetIsometry axes targetFactor
  rewrite [seam.transition.map_eq, seam.transition.inverse_eq, source, target,
    Matrix2.Invertible.inverse_product (by decide), Matrix2.Invertible.mul_assoc,
    ← Matrix2.Invertible.mul_assoc physical.map.inverse physical.map sourceMap,
    Matrix2.Invertible.inverse_mul (by decide), Matrix2.Invertible.identity_mul]
  rfl

end Seam

end Turning

end Purelib.Geometry.Surfaces.Triangulation

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam

open Purelib.Data.Rat
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (opposite transform)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {surface : Manifold gluing orders} {inputs chartInputs : VectorData FaceData faceCount}
  {realization : Realization surface inputs} {parameter : Rational}
  {matrices : VectorData (Matrix2.Invertible Rational) faceCount}
  {changes : DependentVector fun index => Gram.Isometry (inputs index).form (chartInputs index).form
    (matrices index)} {shifts : VectorData (Point Rational) faceCount}

/-- Genuine chart transport conjugates the same original paired cell's two retained physical seam maps.

Both supplied seams keep their own cached frames, inverse and product.
The actual transformed outgoing vectors also transport the opposite target
axis. Original inverse-chart common factors and positive isometry factors
derive the coordinate compatibility, so no map, winding or cut equality is
assumed. This matrix result alone asserts no raw scanner agreement.
-/
theorem rechart_map (common : CommonParameter realization.bank parameter)
    (comparison : Realization.Isometry realization chartInputs matrices changes shifts)
    {cell : Fin owner.internalEdges.length} (original : Seam common cell)
    (refined : Seam (common.rechart comparison) cell) :
    refined.transition.map = Matrix2.Invertible.mul
      (Matrix2.Invertible.mul (matrices (surface.incidence.corner (.interior cell true)).face)
        original.transition.map) (matrices (surface.incidence.corner (.interior cell false)).face).inverse := by
  have factors (index : Fin faceCount) : (common.maps.get index).factor =
      ((common.rechart comparison).maps.get index).factor * (changes.get index).factor := by
    rewrite [common.rechart_factor comparison index, Fraction.mul_assoc,
      Fraction.Field.inv_mul_cancel _ (changes.get index).positive.ne']
    exact (Fraction.Field.mul_one_direct _).symm
  let first := surface.incidence.corner (.interior cell false)
  let last := surface.incidence.corner (.interior cell true)
  have sourceAxis := comparison.face_edgeVector first.face first.position
  have targetAxis := (congrArg opposite (comparison.face_edgeVector last.face last.position)).trans
    (Point.Vector.transform_opposite (matrices last.face).matrix
      ((realization.bank.get last.face).triangle.edgeVectorAt last.position)).symm
  exact original.transition.map_isometries refined.transition (matrices first.face) (matrices last.face)
    (changes.get first.face) (changes.get last.face) sourceAxis targetAxis (factors first.face) (factors last.face)

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold Corner)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Algebra.Quadratic (Pair)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}

/-- Positive clearing of a retained face-frame segment preserves its complete independently scanned corner reading.

The original frame, triangle, mapped-segment entry and separate comparison
remain supplied. Actual whole-interval positive scaling in the same source
parameter derives both endpoint directions, full signed corner lift,
independent cut crossings and raw factor-four normalization. No endpoint-only,
turn, count or Euler relation is an input.
-/
theorem frameSegmentAt_scaled_readings (common : CommonParameter realization.bank parameter)
    {axes : Fin faceCount → Point Rational}
    {frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face)}
    (segments : common.FrameSegments axes frames) (occurrence : Corner owner)
    {edge : PolynomialEdge} (comparison : Comparison edge parameter)
    (interval : (common.frameSegmentAt segments occurrence).comparison.interval = comparison.interval)
    (factor : Rational → Rational)
    (positive : ∀ time, (common.frameSegmentAt segments occurrence).comparison.interval.Contains time →
      0 < factor time)
    (values : ∀ time, (common.frameSegmentAt segments occurrence).comparison.interval.Contains time →
      Path.value edge parameter time = Pair.scale (factor time)
        (Path.value (common.frameSegmentAt segments occurrence).edge parameter time)) :
    let actual := common.frameSegmentAt segments occurrence
    comparison.traversal.initial.direction = actual.comparison.traversal.initial.direction ∧
      comparison.traversal.terminal.direction = actual.comparison.traversal.terminal.direction ∧
      comparison.traversal.turn = common.corner occurrence ∧
      comparison.traversal.crossings = actual.comparison.traversal.crossings ∧
      edge.doubledWinding = actual.edge.doubledWinding := by
  let actual := common.frameSegmentAt segments occurrence
  have directions := actual.comparison.directions_eq_of_positive_scale comparison interval factor positive values
  exact ⟨directions.1, directions.2,
    (actual.comparison.turn_eq_of_positive_scale comparison interval factor positive values).trans
      (common.frameSegmentAt_turn segments occurrence),
    actual.comparison.crossings_eq_of_positive_scale comparison interval factor positive values,
    actual.comparison.raw_eq_of_positive_scale comparison interval factor positive values⟩

/-- Adopt one retained frame into equal original face forms without recomputing any frame matrix.

The true face-form equations transport the same parameter map and frame to
each bounded face. Only the original dependent-vector spines are materialized;
the supplied factor, quadrance and invertible coordinate map remain retained.
-/
@[expose] def ofFrame (form : Gram Rational) (form_eq : ∀ face, (inputs face).form = form)
    (positive : 0 < parameter) (change : Pair.ParameterMap Rational form.determinant parameter)
    (factor_positive : 0 < change.factor) {axis : Point Rational} (frame : Gram.Frame form change axis) :
    (common : CommonParameter realization.bank parameter) ×
      DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) axis :=
  let entries := fun face => change.castSource (congrArg Gram.determinant (form_eq face).symm)
  let maps := DependentVector.ofFn entries
  let common : CommonParameter realization.bank parameter := ofMaps positive maps (fun face => by
    have retained := congrArg Pair.ParameterMap.factor (DependentVector.ofFn_get entries face)
    exact factor_positive.trans_eq (retained.trans
      (Pair.ParameterMap.castSource_factor _ change)).symm)
  let frames := DependentVector.ofFn fun face => show Gram.Frame (inputs face).form (common.maps.get face) axis from by
    change Gram.Frame (inputs face).form (maps.get face) axis
    rewrite [DependentVector.ofFn_get]
    dsimp only [entries]
    have same := form_eq face
    cases same
    exact frame
  ⟨common, frames⟩

/-- The adopted common-parameter bank retains the supplied frame's original positive factor at every face. -/
theorem ofFrame_factor (form : Gram Rational) (form_eq : ∀ face, (inputs face).form = form)
    (positive : 0 < parameter) (change : Pair.ParameterMap Rational form.determinant parameter)
    (factor_positive : 0 < change.factor) {axis : Point Rational} (frame : Gram.Frame form change axis)
    (face : Fin faceCount) :
    ((ofFrame (realization := realization) form form_eq positive change factor_positive frame).1.maps.get face).factor =
      change.factor := by
  dsimp only [ofFrame, ofMaps]
  let entries := fun index => change.castSource (congrArg Gram.determinant (form_eq index).symm)
  exact (congrArg (fun entry : Pair.ParameterMap Rational (inputs face).form.determinant parameter => entry.factor)
    (DependentVector.ofFn_get entries face)).trans (Pair.ParameterMap.castSource_factor _ change)

/-- Every adopted face frame uses the same complete cached invertible map as the supplied original frame. -/
theorem ofFrame_map (form : Gram Rational) (form_eq : ∀ face, (inputs face).form = form)
    (positive : 0 < parameter) (change : Pair.ParameterMap Rational form.determinant parameter)
    (factor_positive : 0 < change.factor) {axis : Point Rational} (frame : Gram.Frame form change axis)
    (face : Fin faceCount) :
    (((ofFrame (realization := realization) form form_eq positive change factor_positive frame).2.get face).map) =
      frame.map := by
  exact Gram.Frame.map_congr frame
    ((ofFrame (realization := realization) form form_eq positive change factor_positive frame).2.get face)
    (form_eq face) (ofFrame_factor form form_eq positive change factor_positive frame face) rfl

end Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
