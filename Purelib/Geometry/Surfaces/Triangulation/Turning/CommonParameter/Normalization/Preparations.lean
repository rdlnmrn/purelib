module
import Purelib.Geometry.Triangles.Metric
import Purelib.Geometry.Plane.Point.Affine

import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum

public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Sewing

public import Purelib.Integration.Program.Gaussian.Admission.Reversal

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
import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression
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
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Polynomial.Multivariate.Rational.Bounds
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Path

/-! # Original normalization preparations

Original corner paths, normalization fields, preparations and completed meshes
retain their actual parents and derive the ordered connector inventory.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold Corner CornerEnumeration)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}

/-- Genuine retained Jacobian corner rows derive their native vertex normalization and independent Euler reading.

Each row retains its original map, expressions, corner clearing source,
face-local frame, ordered dissection rays and independent comparison.
Actual base Jacobian and polynomial identities derive every endpoint,
full-turn, cut-count and raw reading before the original corner enumeration
is folded. The same common-parameter vertex normalization and geometric
Gauss--Bonnet balance then supply Euler; no raw-turn or Euler equality is
an input and no frame, scan or source controller is reconstructed.
-/
theorem jacobian_corners_vertex_sum (common : CommonParameter realization.bank parameter)
    (enumeration : CornerEnumeration surface) {axes : Fin faceCount → Point Rational}
    {frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face)}
    (segments : common.FrameSegments axes frames)
    (maps : Corner owner → RationalMap)
    (expressions : ∀ occurrence, RationalMap.Expressions (maps occurrence))
    (bases vertices : Corner owner → Canonical) (left right : Corner owner → Point Rational)
    (actual : ∀ occurrence, Grid.Jacobian.Corner (expressions occurrence) (bases occurrence)
      (vertices occurrence) (left occurrence) (right occurrence))
    (matrices : Corner owner → Matrix2 Rational)
    (matrixOriginal : ∀ occurrence, matrices occurrence = Matrix2.RationalFunctions.eval
      (Point.environment (⟨(bases occurrence).re, (bases occurrence).im⟩ : Point Rational))
        (expressions occurrence).jacobian)
    (defined : ∀ occurrence, (maps occurrence).Defined
      (⟨(bases occurrence).re, (bases occurrence).im⟩ : Point Rational))
    (frameOriginal : ∀ occurrence, matrices occurrence = (frames.get occurrence.face).map.matrix)
    (leftOriginal : ∀ occurrence,
      left occurrence = (realization.face occurrence.face).triangle.edgeVectorAt occurrence.position)
    (rightOriginal : ∀ occurrence,
      right occurrence = (realization.face occurrence.face).triangle.rightVectorAt occurrence.position)
    (edges : Corner owner → PolynomialEdge) (comparisons : ∀ occurrence, Comparison (edges occurrence) parameter)
    (rawOriginal : ∀ occurrence, edges occurrence = Grid.segment
      ((actual occurrence).coordinates 0) ((actual occurrence).coordinates 1) ⟨0, 0⟩ ⟨0, 1⟩)
    (interval : ∀ occurrence,
      (common.frameSegmentAt segments occurrence).comparison.interval = (comparisons occurrence).interval) :
    (∀ occurrence : Corner owner,
      let reference := common.frameSegmentAt segments occurrence
      (comparisons occurrence).traversal.initial.direction = reference.comparison.traversal.initial.direction ∧
        (comparisons occurrence).traversal.terminal.direction = reference.comparison.traversal.terminal.direction ∧
        (comparisons occurrence).traversal.turn = common.corner occurrence ∧
        (comparisons occurrence).traversal.crossings = reference.comparison.traversal.crossings ∧
        (edges occurrence).doubledWinding = reference.edge.doubledWinding) ∧
    let units := Lifted.multiple (Lifted.halfTurn common.positive)
      (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int))
    let corners := Lifted.sum common.positive (fun occurrence => (comparisons occurrence).traversal.turn)
      enumeration.faces
    Lifted.compose units corners.inverse =
      (Expression.totalContribution (orders := orders) (realization := realization.bank)).evaluate common ∧
      Lifted.compose units corners.inverse = Lifted.integerTurns common.positive owner.eulerCharacteristic := by
  have each (occurrence : Corner owner) := common.jacobian_corner_readings_of_parameter segments occurrence
    (actual occurrence) (matrices occurrence) (matrixOriginal occurrence) (defined occurrence)
    (frameOriginal occurrence) (leftOriginal occurrence) (rightOriginal occurrence)
    (comparisons occurrence) (rawOriginal occurrence) (interval occurrence)
  refine ⟨each, ?_⟩
  dsimp only
  have corners := Lifted.sum_congr common.positive enumeration.faces
    (fun occurrence => (comparisons occurrence).traversal.turn) common.corner
    (fun occurrence _member => (each occurrence).2.2.1)
  have normalized := (congrArg (fun turn : Lifted parameter => Lifted.compose
    (Lifted.multiple (Lifted.halfTurn common.positive)
      (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int))) turn.inverse)
      corners).trans (common.vertex_sum enumeration).symm
  exact ⟨normalized, normalized.trans ((common.gaussBonnet enumeration).trans
    (Lifted.multiple_fullTurn common.positive owner.eulerCharacteristic))⟩

section NormalizationConnectors

open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Plane.Point
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Algebra.Quadratic (Pair)

/-- Original adjacent frame-segment incidence identifies both whole retained normalization connectors.

The current normalization and both scalar strips keep their actual supplied
matrices, coordinates, leaves and canonical vertices. The same original
mapped-segment predecessor rays and independently cached endpoint lengths
derive the bottom and negative-top matches in the genuine common positive
parameter, without a whole-match, turn, source or Euler premise.
-/
theorem normalization_connector_values (common : CommonParameter realization.bank parameter)
    {axes : Fin faceCount → Point Rational}
    {frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face)}
    (segments : common.FrameSegments axes frames) (current prior : Corner owner)
    (precedes : prior = current.previous) (left right priorLeft : Point Rational)
    (_firstOriginal : left =
      (⟨(common.frameSegmentAt segments current).first.re,
        (common.frameSegmentAt segments current).first.im⟩ : Point Rational))
    (lastOriginal : right =
      (⟨(common.frameSegmentAt segments current).last.re,
        (common.frameSegmentAt segments current).last.im⟩ : Point Rational))
    (priorOriginal : priorLeft =
      (⟨(common.frameSegmentAt segments prior).first.re,
        (common.frameSegmentAt segments prior).first.im⟩ : Point Rational))
    (basis inverse : Matrix2.Invertible Rational) (inverseOriginal : inverse = basis.inverse)
    (basisOriginal : basis.matrix = ⟨left.x, right.x, left.y, right.y⟩)
    (matrix : Matrix2 Rational)
    (matrixOriginal : matrix = Grid.Matrix.Corner.normalizationMatrix
      (common.frameSegmentAt segments current).comparison left right basis inverse inverseOriginal)
    (coordinates : VectorData (Sparse Rational 2) 2)
    (realized : Grid.Matrix.Corner.Realization matrix left right coordinates)
    {firstCoordinates priorCoordinates : VectorData (Sparse Rational 2) 2}
    {firstFloor priorFloor : Rational}
    (firstRealized : Grid.Matrix.Strip.Realization
      (fun _ => Matrix2.scalarScale
        (common.frameSegmentAt segments current).comparison.traversal.initial.length⁻¹ Matrix2.identity)
      left firstCoordinates)
    (priorRealized : Grid.Matrix.Strip.Realization
      (fun _ => Matrix2.scalarScale
        (common.frameSegmentAt segments prior).comparison.traversal.initial.length⁻¹ Matrix2.identity)
      priorLeft priorCoordinates)
    (firstLeaf : Grid.LeafData (firstCoordinates 0) (firstCoordinates 1) Box.unit firstFloor)
    (priorLeaf : Grid.LeafData (priorCoordinates 0) (priorCoordinates 1) Box.unit priorFloor)
    (firstCanonical : firstLeaf.vertices = Grid.vertices Box.unit)
    (priorCanonical : priorLeaf.vertices = Grid.vertices Box.unit) :
    (∀ time, Turn.Path.value (path firstLeaf.originalPaths (.boundary ⟨2, by decide⟩)) parameter time =
      (⟨(Grid.image (coordinates 0) (coordinates 1) ⟨time, 0⟩).x,
        (Grid.image (coordinates 0) (coordinates 1) ⟨time, 0⟩).y⟩ : Pair Rational parameter)) ∧
    (∀ time, Turn.Path.value (path priorLeaf.originalPaths (.boundary ⟨0, by decide⟩)) parameter time =
      -(⟨(Grid.image (coordinates 0) (coordinates 1) ⟨1 - time, 1⟩).x,
        (Grid.image (coordinates 0) (coordinates 1) ⟨1 - time, 1⟩).y⟩ : Pair Rational parameter)) := by
  let actual := common.frameSegmentAt segments current
  let before := common.frameSegmentAt segments prior
  have ray : right = Vector.opposite priorLeft := by
    have original :
        (⟨actual.last.re, actual.last.im⟩ : Point Rational) =
          Vector.opposite (⟨before.first.re, before.first.im⟩ : Point Rational) := by
      cases precedes
      exact (common.frameSegmentAt segments current).last_previous
        (common.frameSegmentAt segments current.previous)
    exact lastOriginal.trans (original.trans (congrArg Vector.opposite priorOriginal.symm))
  have length : actual.comparison.traversal.terminal.length = before.comparison.traversal.initial.length := by
    cases precedes
    exact (common.frameSegmentAt segments current).terminal_length_previous
      (common.frameSegmentAt segments current.previous)
  let pair := fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational parameter)
  let coordinate := fun point : Pair Rational 1 => (⟨point.re, point.im⟩ : Pair Rational parameter)
  constructor
  · intro time
    have connector := Grid.Matrix.Strip.connector_value firstRealized firstLeaf firstCanonical rfl rfl false time
    have action := Grid.Matrix.Strip.scale_value actual.comparison.traversal.initial.length⁻¹ left time
    have whole := connector.trans (congrArg (fun point : Point Rational =>
      (⟨point.x, point.y⟩ : Pair Rational 1)) action)
    have bottom := Grid.Matrix.Corner.normalization_bottom actual.comparison left right basis inverse
      inverseOriginal basisOriginal matrix matrixOriginal coordinates realized time
    exact (congrArg coordinate whole).trans (congrArg pair bottom.symm)
  · intro time
    have connector := Grid.Matrix.Strip.connector_value priorRealized priorLeaf priorCanonical rfl rfl true time
    have action := Grid.Matrix.Strip.scale_value before.comparison.traversal.initial.length⁻¹ priorLeft (1 - time)
    have scalar : 1 - (1 - time) = time := by ring1
    rewrite [scalar] at action
    have whole := connector.trans (congrArg (fun point : Point Rational =>
      (⟨point.x, point.y⟩ : Pair Rational 1)) action)
    have top := Grid.Matrix.Corner.normalization_top actual.comparison left right basis inverse
      inverseOriginal basisOriginal matrix matrixOriginal coordinates realized time
    have opposite : pair (Vector.scale (time + (1 - time) * before.comparison.traversal.initial.length⁻¹)
        priorLeft) = -pair (Vector.scale (time + (1 - time) * actual.comparison.traversal.terminal.length⁻¹)
          right) := by
      rewrite [ray, length]
      apply Pair.ext
      · rewrite [Pair.neg_re]
        dsimp only [pair, Vector.scale, Vector.opposite]
        ring1
      · rewrite [Pair.neg_im]
        dsimp only [pair, Vector.scale, Vector.opposite]
        ring1
    exact (congrArg coordinate whole).trans (opposite.trans
      (congrArg (fun point => -pair point) top.symm))

end NormalizationConnectors

section NormalizationPreparations

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Plane
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)

variable (common : CommonParameter realization.bank parameter) {axes : Fin faceCount → Point Rational}
  {frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face)}
  (segments : common.FrameSegments axes frames)

namespace Normalization

/-- Read the same retained original mapped segment in its original bounded corner-code order. -/
@[expose] def source (index : Fin (faceCount * 3)) :=
  common.frameSegmentAt segments (Corner.ofCode owner index)

/-- Read the original outgoing ray from the same retained segment, without preparing an endpoint. -/
@[expose] def left (index : Fin (faceCount * 3)) : Point Rational :=
  ⟨(source common segments index).first.re, (source common segments index).first.im⟩

/-- Read the original incoming ray from the same retained segment, without preparing an endpoint. -/
@[expose] def right (index : Fin (faceCount * 3)) : Point Rational :=
  ⟨(source common segments index).last.re, (source common segments index).last.im⟩

/-- Original positive frame and triangle orientation make the retained endpoint rays independent. -/
theorem independent (index : Fin (faceCount * 3)) :
    Determinant.positionDeterminant (left common segments index) (right common segments index) ≠ 0 := by
  let occurrence := Corner.ofCode owner index
  let actual := source common segments index
  have positive := common.corner_frame_orientation occurrence (frames.get occurrence.face)
  have same := congrArg₂ (fun first last : Point Rational => first.x * last.y - first.y * last.x)
    actual.first_original.symm actual.last_original.symm
  have oriented := positive.trans_eq same
  have scalar : Determinant.positionDeterminant (left common segments index) (right common segments index) =
      (left common segments index).x * (right common segments index).y -
        (left common segments index).y * (right common segments index).x := by
    dsimp only [Determinant.positionDeterminant]
    ring1
  exact fun zero => oriented.ne' (scalar.symm.trans zero)

/-- The same original retained edge is the whole affine chord of its actual endpoint rays. -/
theorem raw (index : Fin (faceCount * 3)) (time : Rational) :
    Turn.Path.value (source common segments index).edge parameter time =
      (⟨(left common segments index).x + time * ((right common segments index).x -
        (left common segments index).x),
        (left common segments index).y + time * ((right common segments index).y -
          (left common segments index).y)⟩ : Pair Rational parameter) :=
  (source common segments index).value_eq time

/-- The original source comparison keeps its complete original unit interval. -/
theorem unit (index : Fin (faceCount * 3)) :
    (source common segments index).comparison.interval.lower = 0 ∧
      (source common segments index).comparison.interval.upper = 1 :=
  (source common segments index).interval_unit

/-- Internal dependent transport retains the complete original frame-segment tuple. -/
private theorem segment_heq (first last : Corner owner) (same : first = last) :
    HEq (common.frameSegmentAt segments first) (common.frameSegmentAt segments last) := by
  cases same
  exact HEq.rfl

/-- Original corner coding recovers the SAME retained source tuple at every actual occurrence. -/
theorem source_original (occurrence : Corner owner) :
    HEq (source common segments occurrence.code) (common.frameSegmentAt segments occurrence) := by
  exact segment_heq common segments (Corner.ofCode owner occurrence.code) occurrence occurrence.ofCode_code

/-- The coded predecessor remains the actual original predecessor occurrence. -/
theorem previous_original (occurrence : Corner owner) :
    Corner.ofCode owner occurrence.previous.code = occurrence.previous := occurrence.previous.ofCode_code

/-- The exact retained bases bank carries its original per-entry ownership equations. -/
@[expose] def Bases : Type _ :=
  {bank : DependentVector fun _ : Fin (faceCount * 3) => Matrix2.Invertible Rational //
    ∀ index, (bank.get index).matrix = ⟨(left common segments index).x, (right common segments index).x,
      (left common segments index).y, (right common segments index).y⟩}

/-- Optional original bases entries retain the same original field and factory equation. -/
@[expose] def BasesSeeds : Type _ :=
  DependentVector fun index : Fin (faceCount * 3) => Option {value : Matrix2.Invertible Rational //
    value.matrix = ⟨(left common segments index).x, (right common segments index).x,
      (left common segments index).y, (right common segments index).y⟩}

/-- The exact retained inverses bank carries its original per-entry ownership equations. -/
@[expose] def Inverses (bases : Bases common segments) : Type _ :=
  {bank : DependentVector fun _ : Fin (faceCount * 3) => Matrix2.Invertible Rational //
    ∀ index, (bank.get index) = (bases.val.get index).inverse}

/-- Optional original inverses entries retain the same original field and factory equation. -/
@[expose] def InversesSeeds (bases : Bases common segments) : Type _ :=
  DependentVector fun index : Fin (faceCount * 3) => Option {value : Matrix2.Invertible Rational //
    value = (bases.val.get index).inverse}

/-- The exact retained matrices bank carries its original per-entry ownership equations. -/
@[expose] def Matrices (bases : Bases common segments) (inverses : Inverses common segments bases) : Type _ :=
  {bank : DependentVector fun _ : Fin (faceCount * 3) => Matrix2 Rational //
    ∀ index, (bank.get index) = Grid.Matrix.Corner.normalizationMatrix (source common segments index).comparison
      (left common segments index) (right common segments index) (bases.val.get index) (inverses.val.get index)
      (inverses.property index)}

/-- Optional original matrices entries retain the same original field and factory equation. -/
@[expose] def MatricesSeeds (bases : Bases common segments) (inverses : Inverses common segments bases) : Type _ :=
  DependentVector fun index : Fin (faceCount * 3) => Option {value : Matrix2 Rational //
    value = Grid.Matrix.Corner.normalizationMatrix (source common segments index).comparison
      (left common segments index) (right common segments index) (bases.val.get index) (inverses.val.get index)
      (inverses.property index)}

/-- The exact retained coordinates bank carries its original per-entry ownership equations. -/
@[expose] def Coordinates (bases : Bases common segments) (inverses : Inverses common segments bases)
    (matrices : Matrices common segments bases inverses) : Type _ :=
  {bank : DependentVector fun _ : Fin (faceCount * 3) => VectorData (Sparse Rational 2) 2 //
    ∀ index, (bank.get index) = Grid.Matrix.Corner.coefficients (matrices.val.get index)
      (left common segments index) (right common segments index)}

/-- Optional original coordinates entries retain the same original field and factory equation. -/
@[expose] def CoordinatesSeeds (bases : Bases common segments) (inverses : Inverses common segments bases)
    (matrices : Matrices common segments bases inverses) : Type _ :=
  DependentVector fun index : Fin (faceCount * 3) => Option {value : VectorData (Sparse Rational 2) 2 //
    value = Grid.Matrix.Corner.coefficients (matrices.val.get index)
      (left common segments index) (right common segments index)}

/-- The exact retained Horner bank keeps the original coordinate/box coefficient-bound equation. -/
@[expose] def Bounds {bases : Bases common segments} {inverses : Inverses common segments bases}
    {matrices : Matrices common segments bases inverses}
    (coordinates : Coordinates common segments bases inverses matrices) (axis : Fin 2) : Type _ :=
  {bank : DependentVector fun _ : Fin (faceCount * 3) => Horner //
    ∀ index, bank.get index = Sparse.Bounds.bounds ((coordinates.val.get index) axis) Box.unit.normSqBound}

/-- Optional Horner entries retain the actual original coordinate owner and the same unit box. -/
@[expose] def BoundsSeeds {bases : Bases common segments} {inverses : Inverses common segments bases}
    {matrices : Matrices common segments bases inverses}
    (coordinates : Coordinates common segments bases inverses matrices) (axis : Fin 2) : Type _ :=
  DependentVector fun index : Fin (faceCount * 3) => Option {value : Horner //
    value = Sparse.Bounds.bounds ((coordinates.val.get index) axis) Box.unit.normSqBound}

/-- Original corner preparations retain every source, endpoint, matrix, polynomial and Horner cache as indices. -/
@[expose] def CornerAt {bases : Bases common segments} {inverses : Inverses common segments bases}
    {matrices : Matrices common segments bases inverses}
    (coordinates : Coordinates common segments bases inverses matrices)
    (horizontal : Bounds common segments coordinates 0) (vertical : Bounds common segments coordinates 1)
    (index : Fin (faceCount * 3)) : Type _ :=
  Grid.Matrix.Corner.NormalizationPreparation
    (source common segments index).comparison (left common segments index) (right common segments index)
    (matrices.val.get index) (coordinates.val.get index) (horizontal.val.get index) (vertical.val.get index) Box.unit

/-- The original corner preparation family is materialized in exact corner-code order. -/
@[expose] def Corners {bases : Bases common segments} {inverses : Inverses common segments bases}
    {matrices : Matrices common segments bases inverses}
    (coordinates : Coordinates common segments bases inverses matrices)
    (horizontal : Bounds common segments coordinates 0) (vertical : Bounds common segments coordinates 1) : Type _ :=
  DependentVector (CornerAt common segments coordinates horizontal vertical)

/-- Original inverse-length factors retain the same actual source comparison at each corner code. -/
@[expose] def Factors : Type _ :=
  {bank : DependentVector fun _ : Fin (faceCount * 3) => Rational //
    ∀ index, bank.get index = (source common segments index).comparison.traversal.initial.length⁻¹}

/-- Optional factors retain their original inverse-initial-sample-length certificate. -/
@[expose] def FactorSeeds : Type _ :=
  DependentVector fun index : Fin (faceCount * 3) => Option {value : Rational //
    value = (source common segments index).comparison.traversal.initial.length⁻¹}

/-- Scalar-strip matrices retain the exact cached original factor action. -/
@[expose] def StripMatrices (factors : Factors common segments) : Type _ :=
  {bank : DependentVector fun _ : Fin (faceCount * 3) => Matrix2 Rational //
    ∀ index, bank.get index = Matrix2.scalarScale (factors.val.get index) Matrix2.identity}

/-- Optional scalar matrices keep the same cached factor as their original index. -/
@[expose] def StripMatrixSeeds (factors : Factors common segments) : Type _ :=
  DependentVector fun index : Fin (faceCount * 3) => Option {value : Matrix2 Rational //
    value = Matrix2.scalarScale (factors.val.get index) Matrix2.identity}

/-- Equal-ray strip coordinates retain the original scalar matrix and actual source outgoing ray. -/
@[expose] def StripCoordinates {factors : Factors common segments}
    (matrices : StripMatrices common segments factors) : Type _ :=
  {bank : DependentVector fun _ : Fin (faceCount * 3) => VectorData (Sparse Rational 2) 2 //
    ∀ index, bank.get index = Grid.Matrix.Corner.coefficients (matrices.val.get index)
      (left common segments index) (left common segments index)}

/-- Optional strip polynomial pairs preserve their complete original equal-ray coefficient equation. -/
@[expose] def StripCoordinateSeeds {factors : Factors common segments}
    (matrices : StripMatrices common segments factors) : Type _ :=
  DependentVector fun index : Fin (faceCount * 3) => Option {value : VectorData (Sparse Rational 2) 2 //
    value = Grid.Matrix.Corner.coefficients (matrices.val.get index)
      (left common segments index) (left common segments index)}

/-- Original scalar-strip leaves retain their complete coordinate/floor indices and canonical vertices. -/
@[expose] def StripAt {factors : Factors common segments} {matrices : StripMatrices common segments factors}
    (coordinates : StripCoordinates common segments matrices) (index : Fin (faceCount * 3)) : Type _ :=
  Grid.Matrix.Strip.ScalePreparation Box.unit (factors.val.get index)
    (left common segments index) (coordinates.val.get index)

/-- The original scalar-strip leaf family is materialized in exact corner-code order. -/
@[expose] def Strips {factors : Factors common segments} {matrices : StripMatrices common segments factors}
    (coordinates : StripCoordinates common segments matrices) : Type _ :=
  DependentVector (StripAt common segments coordinates)

set_option genInjectivity false in
/-- Retained corner normalization basis, inverse, matrix, coordinate, Horner and corner-preparation banks. -/
structure CornerPreparations where
  /-- The original certified two-ray basis bank. -/
  bases : Bases common segments
  /-- The original certified inverse bank from its same retained basis owner. -/
  inverses : Inverses common segments bases
  /-- The original certified normalization matrices from the same source/basis/inverse owners. -/
  matrices : Matrices common segments bases inverses
  /-- The original normalization coefficient bank from the same retained matrix/ray owners. -/
  coordinates : Coordinates common segments bases inverses matrices
  /-- The original horizontal Horner bank without evaluating its coefficient producer. -/
  horizontal : Bounds common segments coordinates 0
  /-- The original vertical Horner bank without evaluating its coefficient producer. -/
  vertical : Bounds common segments coordinates 1
  /-- The complete original corner preparations at their retained polynomial and Horner indices. -/
  corners : Corners common segments coordinates horizontal vertical

set_option genInjectivity false in
/-- Retained scalar-strip factor, matrix, equal-ray coordinate and leaf-preparation banks. -/
structure StripPreparations where
  /-- The original positive inverse-length factors from the same source samples. -/
  factors : Factors common segments
  /-- The original certified scalar matrices from the same cached factor bank. -/
  stripMatrices : StripMatrices common segments factors
  /-- The original equal-ray coordinate bank from the same cached scalar matrices. -/
  stripCoordinates : StripCoordinates common segments stripMatrices
  /-- The complete original scalar-strip leaves and their canonical vertices without reconstruction. -/
  strips : Strips common segments stripCoordinates

set_option genInjectivity false in
/-- A retained normalization chain is the nominal record of its original stage banks.

No new certificate record replaces any stage. Each exact field type retains
its original source/endpoint/cache parents, and the last two grid families
remain the existing corner Prepared and scalar-strip LeafData owners.
-/
structure Preparations where
  /-- The retained corner normalization basis, matrix, coordinate, Horner and corner-preparation banks. -/
  corner : CornerPreparations common segments
  /-- The retained scalar-strip factor, matrix, coordinate and leaf-preparation banks. -/
  strip : StripPreparations common segments

namespace Preparations

variable {common segments}

/-- The original certified two-ray basis bank. -/
abbrev bases (actual : Preparations common segments) : Bases common segments :=
  actual.corner.bases

/-- The original certified inverse bank from its same retained basis owner. -/
abbrev inverses (actual : Preparations common segments) : Inverses common segments actual.bases :=
  actual.corner.inverses

/-- The original certified normalization matrices from the same source/basis/inverse owners. -/
abbrev matrices (actual : Preparations common segments) : Matrices common segments actual.bases actual.inverses :=
  actual.corner.matrices

/-- The original normalization coefficient bank from the same retained matrix/ray owners. -/
abbrev coordinates (actual : Preparations common segments) :
    Coordinates common segments actual.bases actual.inverses actual.matrices :=
  actual.corner.coordinates

/-- The original horizontal Horner bank without evaluating its coefficient producer. -/
abbrev horizontal (actual : Preparations common segments) : Bounds common segments actual.coordinates 0 :=
  actual.corner.horizontal

/-- The original vertical Horner bank without evaluating its coefficient producer. -/
abbrev vertical (actual : Preparations common segments) : Bounds common segments actual.coordinates 1 :=
  actual.corner.vertical

/-- The complete original corner preparations at their retained polynomial and Horner indices. -/
abbrev corners (actual : Preparations common segments) :
    Corners common segments actual.coordinates actual.horizontal actual.vertical :=
  actual.corner.corners

/-- The original positive inverse-length factors from the same source samples. -/
abbrev factors (actual : Preparations common segments) : Factors common segments :=
  actual.strip.factors

/-- The original certified scalar matrices from the same cached factor bank. -/
abbrev stripMatrices (actual : Preparations common segments) : StripMatrices common segments actual.factors :=
  actual.strip.stripMatrices

/-- The original equal-ray coordinate bank from the same cached scalar matrices. -/
abbrev stripCoordinates (actual : Preparations common segments) :
    StripCoordinates common segments actual.stripMatrices :=
  actual.strip.stripCoordinates

/-- The complete original scalar-strip leaves and their canonical vertices without reconstruction. -/
abbrev strips (actual : Preparations common segments) : Strips common segments actual.stripCoordinates :=
  actual.strip.strips

end Preparations

/-- The staged factory accepts optional original entries at their exact already-retained parent banks. -/
@[expose] def Constructor : Type _ :=
  BasesSeeds common segments →
  ((bases : Bases common segments) → InversesSeeds common segments bases) →
  ((bases : Bases common segments) → (inverses : Inverses common segments bases) →
    MatricesSeeds common segments bases inverses) →
  ((bases : Bases common segments) → (inverses : Inverses common segments bases) →
    (matrices : Matrices common segments bases inverses) → CoordinatesSeeds common segments bases inverses matrices) →
  ((bases : Bases common segments) → (inverses : Inverses common segments bases) →
    (matrices : Matrices common segments bases inverses) →
    (coordinates : Coordinates common segments bases inverses matrices) → BoundsSeeds common segments coordinates 0) →
  ((bases : Bases common segments) → (inverses : Inverses common segments bases) →
    (matrices : Matrices common segments bases inverses) →
    (coordinates : Coordinates common segments bases inverses matrices) → BoundsSeeds common segments coordinates 1) →
  ((bases : Bases common segments) → (inverses : Inverses common segments bases) →
    (matrices : Matrices common segments bases inverses) →
    (coordinates : Coordinates common segments bases inverses matrices) →
    (horizontal : Bounds common segments coordinates 0) → (vertical : Bounds common segments coordinates 1) →
    DependentVector fun index => Option (CornerAt common segments coordinates horizontal vertical index)) →
  FactorSeeds common segments →
  ((factors : Factors common segments) → StripMatrixSeeds common segments factors) →
  ((factors : Factors common segments) → (matrices : StripMatrices common segments factors) →
    StripCoordinateSeeds common segments matrices) →
  ((bases : Bases common segments) → (factors : Factors common segments) →
    (matrices : StripMatrices common segments factors) → (coordinates : StripCoordinates common segments matrices) →
    DependentVector fun index => Option (StripAt common segments coordinates index)) →
  Preparations common segments

/-- Construct original corner and neighboring scalar-strip preparation banks from retained frame segments.

All stages read their actual cached predecessors once and invoke the
existing optional-cache factories. Original frame geometry derives the
source rays, independence and whole unit chord; no floor, whole connector
match, turn, phase, residual, source balance or Euler equation is supplied.
-/
def ofStages : Constructor common segments :=
  fun basisSaved inverseSaved matrixSaved coordinateSaved horizontalSaved verticalSaved cornerSaved
      factorSaved stripMatrixSaved stripCoordinateSaved stripSaved =>
    let bases : Bases common segments :=
      ⟨Grid.Matrix.Corner.normalizationBases (left common segments) (right common segments)
          (independent common segments) basisSaved,
        Grid.Matrix.Corner.normalizationBases_columns (left common segments) (right common segments)
          (independent common segments) basisSaved⟩
    let inverseSeeds := inverseSaved bases
    let inverses : Inverses common segments bases :=
      ⟨Grid.Matrix.Corner.normalizationInverses bases.val inverseSeeds,
        Grid.Matrix.Corner.normalizationInverses_values bases.val inverseSeeds⟩
    let matrixSeeds := matrixSaved bases inverses
    let matrices : Matrices common segments bases inverses :=
      ⟨Grid.Matrix.Corner.normalizationMatrices (fun index => (source common segments index).comparison)
          (left common segments) (right common segments) bases.val inverses.val inverses.property matrixSeeds,
        Grid.Matrix.Corner.normalizationMatrices_values (fun index => (source common segments index).comparison)
          (left common segments) (right common segments) bases.val inverses.val inverses.property matrixSeeds⟩
    let coordinateSeeds := coordinateSaved bases inverses matrices
    let coordinates : Coordinates common segments bases inverses matrices :=
      ⟨Grid.Matrix.Corner.normalizationCoordinates matrices.val (left common segments) (right common segments)
          coordinateSeeds,
        Grid.Matrix.Corner.normalizationCoordinates_values matrices.val (left common segments) (right common segments)
          coordinateSeeds⟩
    let horizontalSeeds := horizontalSaved bases inverses matrices coordinates
    let horizontal : Bounds common segments coordinates 0 :=
      ⟨Grid.Matrix.Corner.normalizationBounds coordinates.val Box.unit 0 horizontalSeeds,
        Grid.Matrix.Corner.normalizationBounds_values coordinates.val Box.unit 0 horizontalSeeds⟩
    let verticalSeeds := verticalSaved bases inverses matrices coordinates
    let vertical : Bounds common segments coordinates 1 :=
      ⟨Grid.Matrix.Corner.normalizationBounds coordinates.val Box.unit 1 verticalSeeds,
        Grid.Matrix.Corner.normalizationBounds_values coordinates.val Box.unit 1 verticalSeeds⟩
    let realized := fun index point =>
      (congrArg (fun actual : VectorData (Sparse Rational 2) 2 => Grid.image (actual 0) (actual 1) point)
        (coordinates.property index)).trans
        (Grid.Matrix.Corner.coefficients_value (matrices.val.get index) (left common segments index)
          (right common segments index) point)
    let corners := Grid.Matrix.Corner.normalizationPreparations
      (fun index => (source common segments index).comparison) (left common segments) (right common segments)
      bases.val inverses.val inverses.property bases.property matrices.val matrices.property coordinates.val
      realized (raw common segments) (unit common segments) Box.unit horizontal.val vertical.val
      horizontal.property vertical.property (by decide) (by decide)
      (cornerSaved bases inverses matrices coordinates horizontal vertical)
    let factors : Factors common segments :=
      ⟨Grid.Matrix.Corner.normalizationStripFactors (fun index => (source common segments index).comparison)
          factorSaved,
        Grid.Matrix.Corner.normalizationStripFactors_values (fun index => (source common segments index).comparison)
          factorSaved⟩
    let stripMatrixSeeds := stripMatrixSaved factors
    let stripMatrices : StripMatrices common segments factors :=
      ⟨Grid.Matrix.Corner.normalizationStripMatrices factors.val stripMatrixSeeds,
        Grid.Matrix.Corner.normalizationStripMatrices_values factors.val stripMatrixSeeds⟩
    let stripCoordinateSeeds := stripCoordinateSaved factors stripMatrices
    let stripCoordinates : StripCoordinates common segments stripMatrices :=
      ⟨Grid.Matrix.Corner.normalizationCoordinates stripMatrices.val (left common segments) (left common segments)
          stripCoordinateSeeds,
        Grid.Matrix.Corner.normalizationCoordinates_values stripMatrices.val (left common segments)
          (left common segments) stripCoordinateSeeds⟩
    let strips := Grid.Matrix.Corner.normalizationStrips
      (fun index => (source common segments index).comparison) (left common segments) (right common segments)
      bases.val bases.property factors.val factors.property stripMatrices.val stripMatrices.property
      stripCoordinates.val stripCoordinates.property Box.unit rfl (by decide)
      (stripSaved bases factors stripMatrices stripCoordinates)
    ⟨⟨bases, inverses, matrices, coordinates, horizontal, vertical, corners⟩,
      ⟨factors, stripMatrices, stripCoordinates, strips⟩⟩

/-- Adopt a complete original preparation chain, evaluating the staged constructor only when it is absent. -/
def prepare (saved : Option (Preparations common segments)) : Constructor common segments :=
  match saved with
  | some original => fun _ _ _ _ _ _ _ _ _ _ _ => original
  | none => ofStages common segments

/-- The complete preparation factory retains the exact original explicit whole-cache branch. -/
private theorem prepare_original_proof (saved : Option (Preparations common segments)) :
    prepare common segments saved = match saved with
      | some original => fun _ _ _ _ _ _ _ _ _ _ _ => original
      | none => ofStages common segments := rfl

/-- The complete preparation factory retains the exact original explicit whole-cache branch. -/
theorem prepare_original (saved : Option (Preparations common segments)) :
    prepare common segments saved = match saved with
      | some original => fun _ _ _ _ _ _ _ _ _ _ _ => original
      | none => ofStages common segments := prepare_original_proof common segments saved

/-- A supplied complete preparation chain bypasses every missing stage producer. -/
theorem prepare_some (original : Preparations common segments) :
    prepare common segments (some original) = (fun _ _ _ _ _ _ _ _ _ _ _ => original) :=
  prepare_original common segments (some original)

/-- An absent complete preparation chain uses the original staged optional-cache constructor. -/
theorem prepare_none : prepare common segments none = ofStages common segments :=
  prepare_original common segments none

/-- Build the actual normalization grids, retaining a supplied whole chain before any absent stage is evaluated. -/
def build (saved : Option (Preparations common segments)) : Preparations common segments :=
  match saved with
  | some original => original
  | none => ofStages common segments
      (DependentVector.ofFn fun _ => none)
      (fun _ => DependentVector.ofFn fun _ => none)
      (fun _ _ => DependentVector.ofFn fun _ => none)
      (fun _ _ _ => DependentVector.ofFn fun _ => none)
      (fun _ _ _ _ => DependentVector.ofFn fun _ => none)
      (fun _ _ _ _ => DependentVector.ofFn fun _ => none)
      (fun _ _ _ _ _ _ => DependentVector.ofFn fun _ => none)
      (DependentVector.ofFn fun _ => none)
      (fun _ => DependentVector.ofFn fun _ => none)
      (fun _ _ => DependentVector.ofFn fun _ => none)
      (fun _ _ _ _ => DependentVector.ofFn fun _ => none)

/-- Internal complete whole-cache factory identity keeps the computational implementation opaque. -/
private theorem build_original_proof (saved : Option (Preparations common segments)) :
    build common segments saved = match saved with
      | some original => original
      | none => ofStages common segments
          (DependentVector.ofFn fun _ => none)
          (fun _ => DependentVector.ofFn fun _ => none)
          (fun _ _ => DependentVector.ofFn fun _ => none)
          (fun _ _ _ => DependentVector.ofFn fun _ => none)
          (fun _ _ _ _ => DependentVector.ofFn fun _ => none)
          (fun _ _ _ _ => DependentVector.ofFn fun _ => none)
          (fun _ _ _ _ _ _ => DependentVector.ofFn fun _ => none)
          (DependentVector.ofFn fun _ => none)
          (fun _ => DependentVector.ofFn fun _ => none)
          (fun _ _ => DependentVector.ofFn fun _ => none)
          (fun _ _ _ _ => DependentVector.ofFn fun _ => none) := rfl

/-- The complete direct factory returns the supplied chain or the original missing-stage construction. -/
theorem build_original (saved : Option (Preparations common segments)) :
    build common segments saved = match saved with
      | some original => original
      | none => ofStages common segments
          (DependentVector.ofFn fun _ => none)
          (fun _ => DependentVector.ofFn fun _ => none)
          (fun _ _ => DependentVector.ofFn fun _ => none)
          (fun _ _ _ => DependentVector.ofFn fun _ => none)
          (fun _ _ _ _ => DependentVector.ofFn fun _ => none)
          (fun _ _ _ _ => DependentVector.ofFn fun _ => none)
          (fun _ _ _ _ _ _ => DependentVector.ofFn fun _ => none)
          (DependentVector.ofFn fun _ => none)
          (fun _ => DependentVector.ofFn fun _ => none)
          (fun _ _ => DependentVector.ofFn fun _ => none)
          (fun _ _ _ _ => DependentVector.ofFn fun _ => none) := build_original_proof common segments saved

/-- Supplied whole caches retain their complete original value without running any missing-stage producer. -/
theorem build_some (original : Preparations common segments) :
    build common segments (some original) = original := build_original common segments (some original)

/-- Read the original certified two-ray basis bank from the retained nominal record. -/
abbrev bases (actual : Preparations common segments) := Preparations.bases actual

/-- Read the original certified inverse bank from its same retained basis owner. -/
abbrev inverses (actual : Preparations common segments) := Preparations.inverses actual

/-- Read the original certified normalization matrices from the same source/basis/inverse owners. -/
abbrev matrices (actual : Preparations common segments) := Preparations.matrices actual

/-- Read the original normalization coefficient bank from the same retained matrix/ray owners. -/
abbrev coordinates (actual : Preparations common segments) := Preparations.coordinates actual

/-- Read the original horizontal Horner bank without evaluating its coefficient producer. -/
abbrev horizontal (actual : Preparations common segments) := Preparations.horizontal actual

/-- Read the original vertical Horner bank without evaluating its coefficient producer. -/
abbrev vertical (actual : Preparations common segments) := Preparations.vertical actual

/-- Read the complete original corner preparations at their retained polynomial and Horner indices. -/
abbrev corners (actual : Preparations common segments) := Preparations.corners actual

/-- Read the original positive inverse-length factors from the same source samples. -/
abbrev factors (actual : Preparations common segments) := Preparations.factors actual

/-- Read the original certified scalar matrices from the same cached factor bank. -/
abbrev stripMatrices (actual : Preparations common segments) := Preparations.stripMatrices actual

/-- Read the original equal-ray coordinate bank from the same cached scalar matrices. -/
abbrev stripCoordinates (actual : Preparations common segments) := Preparations.stripCoordinates actual

/-- Read the complete original scalar-strip leaves and their canonical vertices without reconstruction. -/
abbrev strips (actual : Preparations common segments) := Preparations.strips actual

end Normalization

end NormalizationPreparations

end Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter

end
