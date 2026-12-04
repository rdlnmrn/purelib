module

import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Affine

import Purelib.Data.Rat.Sign.Jump

import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Data.Rat.Fraction.Cast.Order

import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Word.Homotopy
import Purelib.Geometry.Surfaces.Triangulation.Turning.Vertex
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Transport.Coordinates
import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Boundary
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Polynomial.Multivariate.Rational.Dense
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Polynomial.Multivariate.Rational.Bounds
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Algebra.Quadratic.Pair.Scale
public import TestPurelib.Topology.Surface.Tetrahedron
public import Purelib.Geometry.Surfaces.Triangulation.Spatial
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Evaluation
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Path
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Square.Check

import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Angular
import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Geometry.Rational.Plane.Turn.Path
import Purelib.Geometry.Rational.Plane.Turn.Direction.Carry
import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Data.Rat.Interval.Basic
import Purelib.Tactic.Ring
import Purelib.Data.Int.Arithmetic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Complete original rational spatial tetrahedra

Both metric realizations use the same original four-face topology. Their
global positions determine every original chart edge, and cached edge
readbacks derive all original seam matches. The mixed example keeps its
distinct determinant classes; the regular example evaluates the geometric
balance in common parameter three using the actual factor-four maps.
-/

namespace TestPurelib.Geometry.Tetrahedra

open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

open TestPurelib.Topology.Surface
open Purelib.Geometry.Space.Face (Chart)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning (Expression Balance CommonParameter Seam)
open Purelib.Geometry.Plane.Point.Vector (transform opposite)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Topology.Surface.Triangulation (Corner CornerEnumeration)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Algebra.Quadratic

namespace Mixed

/-- The same original tetrahedron vertices are the displayed rational points O, A, B and C. -/
@[expose] public def positions : VectorData (Vector3 Rational) 4 := vectorOfFn fun vertex =>
  if vertex.val = 0 then ⟨0, 0, 0⟩ else if vertex.val = 1 then ⟨1, 0, 0⟩
  else if vertex.val = 2 then ⟨1, 1, 1⟩ else ⟨1, 1, 2⟩

/-- Every original face's actual spatial edge pair has a nonzero cross product. -/
public theorem noncollinear : ∀ index : Fin 4,
    Vector3.cross (Spatial.firstEdge Tetrahedron.owner positions index)
      (Spatial.secondEdge Tetrahedron.owner positions index) ≠ ⟨0, 0, 0⟩ := by decide

/-- Store the original four intrinsic charts at their same actual bounded face indices once. -/
public def charts : Spatial.Charts Tetrahedron.owner positions := DependentVector.ofFn fun index =>
  Chart.ofEdges (Spatial.firstEdge Tetrahedron.owner positions index)
    (Spatial.secondEdge Tetrahedron.owner positions index) (noncollinear index)

/-- The actual original mixed tetrahedron retains all four face caches and its derived original seam equalities. -/
public def realization : Realization Tetrahedron.surface (Spatial.inputs charts) :=
  Realization.ofSpatial Tetrahedron.surface positions charts

/-- The original realization uses its retained topology, positions and chart bank. -/
public theorem realization_eq : realization = Realization.ofSpatial Tetrahedron.surface positions charts := (rfl)

/-- The original whole-metric procedure accepts the same actual spatial realization. -/
private theorem prepared : (Realization.prepare Tetrahedron.surface (Spatial.inputs charts)).Accepted := by
  rewrite [Realization.prepare_of_spatial Tetrahedron.surface positions charts]
  exact True.intro

/-- The original four faces preserve their actual determinant classes two, five, two and one. -/
public theorem parameters : ∀ index : Fin 4, (Spatial.inputs charts index).form.determinant =
    if index.val = 0 then 2 else if index.val = 1 then 5 else if index.val = 2 then 2 else 1 := by decide

/-- Every retained original mixed face edge reads its same actual global spatial displacement quadrance. -/
private theorem quadrance_readback (index : Fin 4) (position : Fin 3) :
    (realization.face index).quadrances position =
      (Spatial.edge positions (⟨index, position⟩ : Corner Tetrahedron.owner)).quadrance :=
  Realization.ofSpatial_quadrance Tetrahedron.surface positions charts index position

/-- The mixed tetrahedron receives its actual geometric two-full-turn balance while keeping unlike parameters. -/
public def geometric_balance : Balance realization.bank
    (Expression.totalContribution (realization := realization.bank) (orders := Tetrahedron.orders))
    (Expression.fullTurns 2) := by
  have original := Balance.gaussBonnet (realization := realization)
    (CornerEnumeration.ofManifold Tetrahedron.surface)
  have count : Tetrahedron.owner.eulerCharacteristic = 2 := rfl
  rewrite [count] at original
  exact original

/-- The original exact rational-square inspector excludes every rational square root of two. -/
private theorem two_nonsquare : ∀ candidate : Rational, candidate * candidate ≠ 2 :=
  (Fraction.Square.inspect (2 : Rational)).not_square_of_missing (by decide +kernel)

/-- The admitted mixed tetrahedron has no common-parameter evaluator for any rational target parameter. -/
public theorem common_parameter_obstruction (parameter : Rational) :
    CommonParameter realization.bank parameter → False := by
  have unit := parameters (3 : Fin 4)
  change (Spatial.inputs charts 3).form.determinant = 1 at unit
  have excludes : ∀ candidate : Rational, candidate * candidate ≠ (Spatial.inputs charts 0).form.determinant := by
    have original := parameters (0 : Fin 4)
    change (Spatial.inputs charts 0).form.determinant = 2 at original
    rewrite [original]
    exact two_nonsquare
  exact CommonParameter.excludes_unit_face (bank := realization.bank) 0 3 unit excludes parameter

end Mixed

namespace Regular

/-- The four original vertices are the rational sign-coordinate realization of a regular tetrahedron. -/
@[expose] public def positions : VectorData (Vector3 Rational) 4 := vectorOfFn fun vertex =>
  if vertex.val = 0 then ⟨1, 1, 1⟩ else if vertex.val = 1 then ⟨1, -1, -1⟩
  else if vertex.val = 2 then ⟨-1, 1, -1⟩ else ⟨-1, -1, 1⟩

/-- Every original regular tetrahedron face has its actual nonzero spatial cross product. -/
public theorem noncollinear : ∀ index : Fin 4,
    Vector3.cross (Spatial.firstEdge Tetrahedron.owner positions index)
      (Spatial.secondEdge Tetrahedron.owner positions index) ≠ ⟨0, 0, 0⟩ := by decide

/-- Retain the four original regular face charts in their actual original dependent family. -/
public def charts : Spatial.Charts Tetrahedron.owner positions := DependentVector.ofFn fun index =>
  Chart.ofEdges (Spatial.firstEdge Tetrahedron.owner positions index)
    (Spatial.secondEdge Tetrahedron.owner positions index) (noncollinear index)

/-- The same original regular tetrahedron retains its actual prepared faces and all derived seam matches. -/
public def realization : Realization Tetrahedron.surface (Spatial.inputs charts) :=
  Realization.ofSpatial Tetrahedron.surface positions charts

/-- The original realization uses its retained topology, spatial positions and chart bank. -/
public theorem realization_eq : realization = Realization.ofSpatial Tetrahedron.surface positions charts := (rfl)

/-- Each original regular face parameter has the actual factor-four square relation to parameter three. -/
public theorem parameters : ∀ index : Fin 4, (Spatial.inputs charts index).form.determinant = 4 * 4 * 3 := by decide

/-- Each original face's retained parameter map uses its actual determinant and the displayed factor four. -/
private def mapEntry (index : Fin 4) : Pair.ParameterMap Rational (Spatial.inputs charts index).form.determinant 3 :=
  Pair.ParameterMap.ofFactor 4 (by decide) (parameters index)

/-- Materialize those same original parameter maps once, keeping their dependent original face indices. -/
private def maps : DependentVector (fun index =>
    Pair.ParameterMap Rational (Spatial.inputs charts index).form.determinant 3) := DependentVector.ofFn mapEntry

/-- Every original stored parameter map retains its positive factor four. -/
private theorem factor_positive (index : Fin 4) : 0 < (maps.get index).factor := by
  change 0 < ((DependentVector.ofFn mapEntry).get index).factor
  rewrite [DependentVector.ofFn_get]
  change (0 : Rational) < 4
  decide

/-- Adopt the same retained factor-four map bank in exact common parameter three. -/
public def common : CommonParameter realization.bank 3 := CommonParameter.ofMaps (by decide) maps factor_positive

/-- Every original geometric edge of the regular tetrahedron has actual spatial quadrance eight. -/
public theorem scalar_quadrances : ∀ index : Fin 4, ∀ position : Fin 3,
    (Spatial.edge positions (⟨index, position⟩ : Corner Tetrahedron.owner)).quadrance = 8 := by decide

/-- The actual retained regular-face edge caches read quadrance eight at every original occurrence. -/
private theorem cached_quadrances (index : Fin 4) (position : Fin 3) :
    (realization.face index).quadrances position = 8 :=
  (Realization.ofSpatial_quadrance Tetrahedron.surface positions charts index position).trans
    (scalar_quadrances index position)

/-- The first original regular-tetrahedron cell retains its actual common-class metric transition. -/
private def firstSeam := Seam.ofCell common ⟨0, by decide⟩

/-- The actual first seam is a nonidentity oriented map sending the source basis ray to the opposite target edge. -/
private theorem first_seam_matrix : firstSeam.transition.map.matrix = (⟨0, -1, 1, 1⟩ : Matrix2 Rational) := by
  apply Matrix2.ext <;> decide

/-- Every original internal cell's constructed seam carries the actual retained source vector to the opposite target. -/
private theorem seams_readback (cell : Fin Tetrahedron.owner.internalEdges.length) :
    transform (Seam.ofCell common cell).transition.map.matrix
      ((realization.face (Tetrahedron.surface.incidence.corner (.interior cell false)).face).triangle.edgeVectorAt
        (Tetrahedron.surface.incidence.corner (.interior cell false)).position) =
      opposite
        ((realization.face (Tetrahedron.surface.incidence.corner (.interior cell true)).face).triangle.edgeVectorAt
          (Tetrahedron.surface.incidence.corner (.interior cell true)).position) :=
  (Seam.ofCell common cell).edge_readback

/-- Every actual cell's isometry transports parameters by its same retained original face maps. -/
private theorem seams_parameterMap (cell : Fin Tetrahedron.owner.internalEdges.length) :
    (Seam.ofCell common cell).transition.isometry.parameterMap = common.between
      (Tetrahedron.surface.incidence.corner (.interior cell false)).face
      (Tetrahedron.surface.incidence.corner (.interior cell true)).face :=
  (Seam.ofCell common cell).parameterMap_eq

/-- Cache all original seams and their inverses once for the same original regular tetrahedron. -/
private def seamBank := Seam.Bank.ofCommon common

/-- Both orientations of every original cell use the same retained original parameter transport. -/
private theorem cached_seam_parameters (cell : Fin Tetrahedron.owner.internalEdges.length) (reversed : Bool) :
    (seamBank.isometry cell reversed).parameterMap = common.between
      (Seam.sourceCorner (surface := Tetrahedron.surface) cell reversed).face
      (Seam.targetCorner (surface := Tetrahedron.surface) cell reversed).face :=
  seamBank.parameterMap_eq cell reversed

/-- The ordered original cell word crosses the three faces incident at original vertex zero. -/
private def aroundZero : Seam.Word common 0 0 :=
  .cons (⟨0, by decide⟩ : Fin Tetrahedron.owner.internalEdges.length) false
    (.cons (⟨4, by decide⟩ : Fin Tetrahedron.owner.internalEdges.length) true
      (.cons (⟨2, by decide⟩ : Fin Tetrahedron.owner.internalEdges.length) true (.nil 0)))

/-- The actual word retains its three original bounded cells and their separate signed orientations. -/
private theorem aroundZero_cells : aroundZero.crossings =
    [(⟨0, by decide⟩, false), (⟨4, by decide⟩, true), (⟨2, by decide⟩, true)] := rfl

/-- Each displayed crossing starts at the same original vertex zero in its actual source face. -/
private theorem aroundZero_origins :
    (Seam.sourceCorner (surface := Tetrahedron.surface) ⟨0, by decide⟩ false).vertex = 0 ∧
    (Seam.sourceCorner (surface := Tetrahedron.surface) ⟨4, by decide⟩ true).vertex = 0 ∧
    (Seam.sourceCorner (surface := Tetrahedron.surface) ⟨2, by decide⟩ true).vertex = 0 := by
  constructor
  · decide
  · constructor <;> decide

/-- Construct the actual nonempty closed transport from that same original cell word and cached seam bank. -/
private def vertexTransport := Seam.Transport.ofWord seamBank aroundZero

/-- The three actual seams give the nonidentity half-turn holonomy matrix. -/
private theorem vertex_matrix : vertexTransport.map.matrix = (⟨-1, 0, 0, -1⟩ : Matrix2 Rational) := by
  apply Matrix2.ext <;> decide

/-- The closed original word has unit retained determinant factor despite its nonidentity matrix. -/
private theorem vertex_factor : vertexTransport.isometry.factor = 1 := vertexTransport.loop_factor seamBank

/-- The actual reversed word's cached transport is the inverse of the retained original holonomy map. -/
private theorem reversed_vertex_matrix : (vertexTransport.reverse seamBank).map = vertexTransport.map.inverse := rfl

/-- Concatenating the same original loop with its reverse cancels the retained actual matrix products. -/
private theorem vertex_roundtrip :
    (vertexTransport.append seamBank (vertexTransport.reverse seamBank)).map.matrix = Matrix2.identity :=
  vertexTransport.map.inverse_mul_matrix

/-- The original regular tetrahedron defect total evaluates to two signed full turns in parameter three. -/
public theorem total_turning : (Expression.totalContribution (realization := realization.bank)
  (orders := Tetrahedron.orders)).evaluate common =
    Lifted.multiple (Lifted.fullTurn common.positive) 2 := by
  have original := common.gaussBonnet (CornerEnumeration.ofManifold Tetrahedron.surface)
  have count : Tetrahedron.owner.eulerCharacteristic = 2 := rfl
  rewrite [count] at original
  exact original

/-- The regular tetrahedron's actual evaluated total retains winding two. -/
public theorem total_winding :
    ((Expression.totalContribution (realization := realization.bank)
      (orders := Tetrahedron.orders)).evaluate common).winding = 2 :=
  (congrArg Lifted.winding total_turning).trans (by
    change (Lifted.multiple (Lifted.fullTurn (by decide : (0 : Rational) < 3)) 2).winding = 2
    decide)

end Regular

end TestPurelib.Geometry.Tetrahedra
namespace TestPurelib.Geometry.Tetrahedra.Regular.Transition

open Purelib.Data.Rat (Interval)
open Purelib.Geometry.Rational.Plane

open TestPurelib.Topology.Surface
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning (Seam)
open Purelib.Geometry.Rational.Plane.Turn (Lifted Direction)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison quarterPhase)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Topology.Surface.Triangulation

/-- Retain the same first nonidentity original tetrahedral seam occurrence. -/
private def cell : Fin Tetrahedron.owner.internalEdges.length := ⟨0, by decide⟩

/-- Read the actual original source face of that same retained seam. -/
private abbrev sourceFace := (Seam.sourceCorner (surface := Tetrahedron.surface) cell false).face

/-- Read its genuinely different original target face. -/
private abbrev targetFace := (Seam.targetCorner (surface := Tetrahedron.surface) cell false).face

/-- The actual old spatial chart owns the same original face metric. -/
private theorem form_original (face : Fin 4) :
    (Spatial.inputs charts face).form = (charts.get face).form :=
  (congrArg FaceData.form (Spatial.inputs_eq charts face)).trans (FaceData.ofSpatial_form (charts.get face))

/-- The stored chart Gram matrices have their actual rational equilateral entries. -/
private theorem form_value : ∀ face : Fin 4, (charts.get face).form.matrix = ⟨8, 4, 4, 8⟩ := by decide

/-- An erased form-index transport adopts the same completed coordinate frame literally. -/
private def frameOfCache {first last : Gram Rational} (same : first = last)
    (change : Pair.ParameterMap Rational first.determinant (3 : Rational))
    (actual : Gram.Frame last (change.castSource (congrArg Gram.determinant same)) (⟨1, 0⟩ : Point Rational)) :
    Gram.Frame first change (⟨1, 0⟩ : Point Rational) := by
  cases same
  exact actual

/-- Form transport preserves the complete retained frame, not only its displayed coordinates. -/
private theorem frameOfCache_original {first last : Gram Rational} (same : first = last)
    (change : Pair.ParameterMap Rational first.determinant (3 : Rational))
    (actual : Gram.Frame last (change.castSource (congrArg Gram.determinant same)) (⟨1, 0⟩ : Point Rational)) :
    HEq (frameOfCache same change actual) actual := by
  cases same
  rfl

/-- The same retained source quadrance survives the erased original form-index transport. -/
private theorem frameOfCache_quadrance {first last : Gram Rational} (same : first = last)
    (change : Pair.ParameterMap Rational first.determinant (3 : Rational))
    (actual : Gram.Frame last (change.castSource (congrArg Gram.determinant same)) (⟨1, 0⟩ : Point Rational)) :
    (frameOfCache same change actual).quadrance = actual.quadrance := by
  cases same
  rfl

/-- Build only the missing first-axis frame from the original chart/form, parameter map and quadrance caches. -/
private def frame (face : Fin 4) : Gram.Frame (Spatial.inputs charts face).form
    (common.maps.get face) (⟨1, 0⟩ : Point Rational) :=
  let oldChart := charts.get face
  let oldMap := common.maps.get face
  let oldQuadrance := (realization.face face).quadrances 0
  let changed := oldMap.castSource (congrArg Gram.determinant (form_original face))
  let factorPositive : 0 < changed.factor := by
    rewrite [Pair.ParameterMap.castSource_factor]
    exact common.factor_positive face
  let quadrance : oldQuadrance = oldChart.form.quadrance (⟨1, 0⟩ : Point Rational) := by
    change (realization.face face).quadrances 0 = (charts.get face).form.quadrance _
    rewrite [cached_quadrances]
    dsimp only [Gram.quadrance, Gram.pairing]
    rewrite [form_value]
    decide
  let positive : 0 < oldQuadrance := by
    change 0 < (realization.face face).quadrances 0
    rewrite [cached_quadrances]
    decide
  let actual := Gram.Frame.ofQuadrance changed factorPositive (⟨1, 0⟩ : Point Rational)
    oldQuadrance quadrance positive
  frameOfCache (form_original face) oldMap actual

/-- The missing frame consumes the same retained original face quadrance without recomputing it. -/
private theorem frame_quadrance (face : Fin 4) :
    (frame face).quadrance = (realization.face face).quadrances 0 := by
  dsimp only [frame]
  rewrite [frameOfCache_quadrance]
  rfl

/-- Retain the missing original source coordinate frame once. -/
private def sourceFrame := frame sourceFace

/-- Retain the missing original target coordinate frame once. -/
private def targetFrame := frame targetFace

/-- Each new first-axis frame reads its original chart and common factor. -/
private theorem frame_value (face : Fin 4) : (frame face).map.matrix = ⟨8, 4, 0, 4⟩ := by
  have original := (frame face).first_axis_matrix
  have form := congrArg Gram.matrix (form_original face)
  have matrix := form.trans (form_value face)
  have factor : (common.maps.get face).factor = (4 : Rational) := by
    change ((DependentVector.ofFn mapEntry).get face).factor = 4
    rewrite [DependentVector.ofFn_get]
    rfl
  exact original.trans (congrArg₂ (fun actual : Matrix2 Rational => fun scale : Rational =>
    (⟨actual.a, actual.b, 0, scale⟩ : Matrix2 Rational)) matrix factor)

/-- The selected stored bank map is exactly the existing nonidentity first seam. -/
private theorem seam_value : (seamBank.map cell false).matrix = ⟨0, -1, 1, 1⟩ := by
  have original := Seam.Bank.ofCommon_seam common cell
  have map := congrArg (fun actual => actual.transition.map.matrix) original
  exact map.trans first_seam_matrix

/-- The actual source connector starts at a retained edge ray of its same original face. -/
private def firstVector := (realization.face sourceFace).triangle.rightVectorAt 2

/-- Its terminal is the same original face's retained initial outgoing edge. -/
private def lastVector := (realization.face sourceFace).triangle.edgeVectorAt 0

/-- Those exact old rays have their original unit-coordinate readings. -/
private theorem vectors_value : firstVector = (⟨1, -1⟩ : Point Rational) ∧ lastVector = ⟨1, 0⟩ := by
  constructor
  · have original := (realization.face sourceFace).rightVector_readback 2
    exact original.trans (by decide)
  · have original := (realization.face sourceFace).edgeVector_readback 0
    exact original.trans (by decide)

/-- Read only the two genuinely missing retained endpoint coordinates in each original frame. -/
private def endpoints : (Canonical × Canonical) × (Canonical × Canonical) :=
  let first := transform sourceFrame.map.matrix firstVector
  let last := transform sourceFrame.map.matrix lastVector
  let firstImage := transform targetFrame.map.matrix (transform (seamBank.map cell false).matrix firstVector)
  let lastImage := transform targetFrame.map.matrix (transform (seamBank.map cell false).matrix lastVector)
  ((⟨first.x, first.y⟩, ⟨last.x, last.y⟩), (⟨firstImage.x, firstImage.y⟩, ⟨lastImage.x, lastImage.y⟩))

/-- Both endpoint pairs follow from the actual original seam and both cached frame matrices. -/
private theorem endpoints_value : endpoints = ((⟨4, -4⟩, ⟨8, 0⟩), (⟨8, 0⟩, ⟨4, 4⟩)) := by
  dsimp only [endpoints]
  rewrite [show sourceFrame.map.matrix = _ from frame_value sourceFace,
    show targetFrame.map.matrix = _ from frame_value targetFace,
    vectors_value.1, vectors_value.2, seam_value]
  decide

/-- Cache the actual seam factor once on those same retained frame operands. -/
private def phase := seamBank.framePhase cell false sourceFrame targetFrame

/-- The true nontrivial phase is derived from the retained original bank/frame readbacks. -/
private theorem phase_value : phase = (⟨1 / 2, 1 / 2⟩ : Pair Rational 3) := by
  dsimp only [phase, Seam.Bank.framePhase]
  rewrite [show targetFrame.map.matrix = _ from frame_value targetFace, seam_value]
  have quadrance : sourceFrame.quadrance = 8 := by
    change (frame sourceFace).quadrance = 8
    exact (frame_quadrance sourceFace).trans (cached_quadrances sourceFace 0)
  rewrite [quadrance]
  decide

/-- The actual original source rays determine the whole retained affine connector vector. -/
private def vector (time : Rational) : Point Rational :=
  ⟨firstVector.x + time * (lastVector.x - firstVector.x),
    firstVector.y + time * (lastVector.y - firstVector.y)⟩

/-- Construct only the missing rational source connector from its retained original endpoint coordinates. -/
private def sourceCurve := Line.segment endpoints.1.1 endpoints.1.2

/-- Construct only the missing true seam image connector in the retained target frame. -/
private def targetCurve := Line.segment endpoints.2.1 endpoints.2.2

/-- Cache the source connector's genuine formal derivative and cleared edge once. -/
private def sourcePrepared : Prepared sourceCurve 0 1 := Prepared.ofCurve sourceCurve 0 1

/-- Cache the image connector's independent genuine formal derivative and cleared edge once. -/
private def targetPrepared : Prepared targetCurve 0 1 := Prepared.ofCurve targetCurve 0 1

/-- The retained source connector reads its actual complete original frame-coordinate curve. -/
private theorem source_position (time : Rational) : sourcePrepared.position 3 time =
    (let point := transform sourceFrame.map.matrix (vector time); (⟨point.x, point.y⟩ : Pair Rational 3)) := by
  dsimp only [Prepared.position, sourceCurve]
  rewrite [Line.segment_point, endpoints_value,
    show sourceFrame.map.matrix = _ from frame_value sourceFace]
  dsimp only [vector]
  rewrite [vectors_value.1, vectors_value.2]
  apply Pair.ext <;> dsimp only [transform] <;> ring1

/-- The independently retained image connector reads the genuine seam action at every parameter. -/
private theorem target_position (time : Rational) : targetPrepared.position 3 time =
    (let point := transform targetFrame.map.matrix (transform (seamBank.map cell false).matrix (vector time));
      (⟨point.x, point.y⟩ : Pair Rational 3)) := by
  dsimp only [Prepared.position, targetCurve]
  rewrite [Line.segment_point, endpoints_value,
    show targetFrame.map.matrix = _ from frame_value targetFace, seam_value]
  dsimp only [vector]
  rewrite [vectors_value.1, vectors_value.2]
  apply Pair.ext <;> dsimp only [transform] <;> ring1

/-- The actual bank isometry supplies the full parameterwise phase product, beyond endpoint agreement. -/
private theorem position_multiple (time : Rational) :
    targetPrepared.position 3 time = phase * sourcePrepared.position 3 time :=
  (target_position time).trans ((seamBank.framePhase_value cell false sourceFrame targetFrame (vector time)).trans
    (congrArg (fun point : Pair Rational 3 => phase * point) (source_position time).symm))

/-- The actual retained endpoint determinant supplies the original source connector clearance. -/
private theorem source_noncollinear :
    endpoints.1.1.re * endpoints.1.2.im - endpoints.1.1.im * endpoints.1.2.re ≠ 0 := by
  rewrite [endpoints_value]
  decide

/-- The distinct original target endpoint determinant supplies its own independent whole-connector clearance. -/
private theorem target_noncollinear :
    endpoints.2.1.re * endpoints.2.2.im - endpoints.2.1.im * endpoints.2.2.re ≠ 0 := by
  rewrite [endpoints_value]
  decide

/-- Independently scan the original source connector with its true whole-interval affine clearance. -/
private def sourceComparison : Comparison sourcePrepared.edge 3 :=
  Comparison.ofAffine sourcePrepared.edge common.positive endpoints.1.1 endpoints.1.2
    (Line.segment_edge_real _ _ sourcePrepared) (Line.segment_edge_imaginary _ _ sourcePrepared)
    sourcePrepared.edge_start sourcePrepared.edge_stop source_noncollinear

/-- Independently scan the genuine target connector with its own retained whole-interval clearance. -/
private def targetComparison : Comparison targetPrepared.edge 3 :=
  Comparison.ofAffine targetPrepared.edge common.positive endpoints.2.1 endpoints.2.2
    (Line.segment_edge_real _ _ targetPrepared) (Line.segment_edge_imaginary _ _ targetPrepared)
    targetPrepared.edge_start targetPrepared.edge_stop target_noncollinear

/-- The two original scans retain the full seam turn and their actual endpoint cut-carry difference. -/
private theorem readings : targetComparison.traversal.turn = sourceComparison.traversal.turn ∧
    targetComparison.traversal.crossings - sourceComparison.traversal.crossings =
      Direction.branchCarry targetComparison.traversal.initial.direction
        targetComparison.traversal.terminal.direction -
        Direction.branchCarry sourceComparison.traversal.initial.direction
          sourceComparison.traversal.terminal.direction := by
  have sourceInterval : sourceComparison.interval = ⟨0, 1, by decide⟩ := by
    apply (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
    exact ⟨sourceComparison.start_eq.trans sourcePrepared.edge_start,
      sourceComparison.stop_eq.trans sourcePrepared.edge_stop⟩
  have targetInterval : targetComparison.interval = ⟨0, 1, by decide⟩ := by
    apply (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
    exact ⟨targetComparison.start_eq.trans targetPrepared.edge_start,
      targetComparison.stop_eq.trans targetPrepared.edge_stop⟩
  have sourceValue (time : Rational) : Turn.Path.value sourcePrepared.edge 3 time = sourcePrepared.position 3 time := by
    have original := sourcePrepared.value_eq 3 time (Line.segment_defined _ _ time)
    change Turn.Path.value sourcePrepared.edge 3 time =
      Pair.scale ((Line.segment endpoints.1.1 endpoints.1.2).denominatorAt time).normSq
        (sourcePrepared.position 3 time) at original
    rewrite [Line.segment_denominator, show (1 : Canonical).normSq = 1 by decide, Pair.scale_one] at original
    exact original
  have targetValue (time : Rational) : Turn.Path.value targetPrepared.edge 3 time = targetPrepared.position 3 time := by
    have original := targetPrepared.value_eq 3 time (Line.segment_defined _ _ time)
    change Turn.Path.value targetPrepared.edge 3 time =
      Pair.scale ((Line.segment endpoints.2.1 endpoints.2.2).denominatorAt time).normSq
        (targetPrepared.position 3 time) at original
    rewrite [Line.segment_denominator, show (1 : Canonical).normSq = 1 by decide, Pair.scale_one] at original
    exact original
  have actual := sourceComparison.similarity_readings targetComparison (targetInterval.trans sourceInterval.symm)
    (by rewrite [sourceInterval]; decide) phase
    (seamBank.framePhase_nonzero cell false sourceFrame targetFrame) (fun _ => 1)
    (fun _ _ => by decide) (fun time _ => by
      rewrite [sourceValue, targetValue, Pair.scale_one]
      exact position_multiple time)
  exact ⟨actual.1, actual.2.1⟩

/-- A retained segment sample reads its actual quotient point through the original positive denominator clearing. -/
private theorem sample_value (start finish : Canonical) (prepared : Prepared (Line.segment start finish) 0 1)
    (time : Rational) (sample : Purelib.Geometry.Rational.Plane.Turn.Path.Sample prepared.edge 3 time) :
    sample.direction.value = Direction.normalizedPair
      (⟨start.re + time * (finish.re - start.re), start.im + time * (finish.im - start.im)⟩ : Pair Rational 3) := by
  have actual := congrArg Direction.value sample.direction_eq
  change Direction.normalizedPair _ = sample.direction.value at actual
  have physical := prepared.normalized_sample 3 time sample (Line.segment_defined _ _ time)
  have position : prepared.position 3 time =
      (⟨start.re + time * (finish.re - start.re), start.im + time * (finish.im - start.im)⟩ : Pair Rational 3) := by
    dsimp only [Prepared.position]
    rewrite [Line.segment_point]
    rfl
  exact actual.symm.trans (physical.trans (congrArg Direction.normalizedPair position))

/-- Both independent source endpoint caches retain their genuine original cut directions. -/
private theorem source_directions :
    sourceComparison.traversal.initial.direction.value = (⟨1 / 2, -1 / 2⟩ : Pair Rational 3) ∧
      sourceComparison.traversal.terminal.direction.value = (⟨1, 0⟩ : Pair Rational 3) := by
  have first := sample_value endpoints.1.1 endpoints.1.2 sourcePrepared _ sourceComparison.traversal.initial
  have last := sample_value endpoints.1.1 endpoints.1.2 sourcePrepared _ sourceComparison.traversal.terminal
  have start := sourceComparison.start_eq.trans sourcePrepared.edge_start
  have stop := sourceComparison.stop_eq.trans sourcePrepared.edge_stop
  have initial : Direction.normalizedPair
      (⟨endpoints.1.1.re + sourceComparison.interval.lower * (endpoints.1.2.re - endpoints.1.1.re),
        endpoints.1.1.im + sourceComparison.interval.lower * (endpoints.1.2.im - endpoints.1.1.im)⟩ :
          Pair Rational 3) = ⟨1 / 2, -1 / 2⟩ := by
    rewrite [start, endpoints_value]
    decide
  have terminal : Direction.normalizedPair
      (⟨endpoints.1.1.re + sourceComparison.interval.upper * (endpoints.1.2.re - endpoints.1.1.re),
        endpoints.1.1.im + sourceComparison.interval.upper * (endpoints.1.2.im - endpoints.1.1.im)⟩ :
          Pair Rational 3) = ⟨1, 0⟩ := by
    rewrite [stop, endpoints_value]
    decide
  exact ⟨first.trans initial, last.trans terminal⟩

/-- The genuine seam image retains its own positive-cut initial and terminal samples. -/
private theorem target_directions :
    targetComparison.traversal.initial.direction.value = (⟨1, 0⟩ : Pair Rational 3) ∧
      targetComparison.traversal.terminal.direction.value = (⟨1 / 2, 1 / 2⟩ : Pair Rational 3) := by
  have first := sample_value endpoints.2.1 endpoints.2.2 targetPrepared _ targetComparison.traversal.initial
  have last := sample_value endpoints.2.1 endpoints.2.2 targetPrepared _ targetComparison.traversal.terminal
  have start := targetComparison.start_eq.trans targetPrepared.edge_start
  have stop := targetComparison.stop_eq.trans targetPrepared.edge_stop
  have initial : Direction.normalizedPair
      (⟨endpoints.2.1.re + targetComparison.interval.lower * (endpoints.2.2.re - endpoints.2.1.re),
        endpoints.2.1.im + targetComparison.interval.lower * (endpoints.2.2.im - endpoints.2.1.im)⟩ :
          Pair Rational 3) = ⟨1, 0⟩ := by
    rewrite [start, endpoints_value]
    decide
  have terminal : Direction.normalizedPair
      (⟨endpoints.2.1.re + targetComparison.interval.upper * (endpoints.2.2.re - endpoints.2.1.re),
        endpoints.2.1.im + targetComparison.interval.upper * (endpoints.2.2.im - endpoints.2.1.im)⟩ :
          Pair Rational 3) = ⟨1 / 2, 1 / 2⟩ := by
    rewrite [stop, endpoints_value]
    decide
  exact ⟨first.trans initial, last.trans terminal⟩

/-- The same original full seam turn has a nonzero open-cut correction between its independently retained scans. -/
private theorem crossing_correction :
    targetComparison.traversal.crossings - sourceComparison.traversal.crossings = -1 := by
  have original := readings.2
  have sourceFirst : sourceComparison.traversal.initial.direction =
      (⟨⟨1 / 2, -1 / 2⟩, by decide⟩ : Direction 3) := Direction.ext source_directions.1
  have sourceLast : sourceComparison.traversal.terminal.direction = Direction.one :=
    Direction.ext source_directions.2
  have targetFirst : targetComparison.traversal.initial.direction = Direction.one :=
    Direction.ext target_directions.1
  have targetLast : targetComparison.traversal.terminal.direction =
      (⟨⟨1 / 2, 1 / 2⟩, by decide⟩ : Direction 3) := Direction.ext target_directions.2
  rewrite [sourceFirst, sourceLast, targetFirst, targetLast] at original
  exact original.trans (by decide)

/-- The original target reference edge is the same actual unit first-axis vector in its retained chart. -/
private theorem target_axis : (realization.face targetFace).triangle.edgeVectorAt 0 =
    (⟨1, 0⟩ : Point Rational) :=
  ((realization.face targetFace).edgeVector_readback 0).trans (by decide)

/-- The full coordinate multiplier reads the same original Bank phase in its actual chart references. -/
private theorem bank_phase : (seamBank.phase cell false).value = phase := by
  have original := common.ray_frame_value (Seam.referenceCorner (owner := Tetrahedron.owner) targetFace)
    targetFrame (transform (seamBank.map cell false).matrix lastVector)
      (Purelib.Geometry.Plane.Point.Vector.transform_nonzero (seamBank.map cell false) lastVector
        ((realization.face sourceFace).triangle.edgeVectorAt_nonzero 0))
  change (seamBank.phase cell false).value = _ at original
  change _ = Direction.normalizedPair _ at original
  have scalar : Direction.normalizedPair
      ((⟨(transform targetFrame.map.matrix ((realization.face targetFace).triangle.edgeVectorAt 0)).x,
          (transform targetFrame.map.matrix ((realization.face targetFace).triangle.edgeVectorAt 0)).y⟩ :
            Pair Rational 3).conjugate *
        ⟨(transform targetFrame.map.matrix (transform (seamBank.map cell false).matrix lastVector)).x,
          (transform targetFrame.map.matrix (transform (seamBank.map cell false).matrix lastVector)).y⟩) =
        (⟨1 / 2, 1 / 2⟩ : Pair Rational 3) := by
    rewrite [target_axis, vectors_value.2, seam_value,
      show targetFrame.map.matrix = _ from frame_value targetFace]
    decide
  exact original.trans (scalar.trans phase_value.symm)

/-- The independently scanned target connector has zero cut crossings by its actual positive affine sector. -/
private theorem target_crossings : targetComparison.traversal.crossings = 0 := by
  have oriented : 0 < endpoints.2.1.re * endpoints.2.2.im - endpoints.2.1.im * endpoints.2.2.re := by
    rewrite [endpoints_value]
    decide
  have turn := Comparison.turn_of_affine targetPrepared.edge endpoints.2.1 endpoints.2.2
    (Line.segment_edge_real _ _ targetPrepared) (Line.segment_edge_imaginary _ _ targetPrepared)
    targetPrepared.edge_start targetPrepared.edge_stop targetComparison oriented
  have winding := targetComparison.traversal.final_winding
  have first : targetComparison.traversal.initial.direction = Direction.one :=
    Direction.ext target_directions.1
  have last : targetComparison.traversal.terminal.direction =
      (⟨⟨1 / 2, 1 / 2⟩, by decide⟩ : Direction 3) := Direction.ext target_directions.2
  rewrite [turn, first, last] at winding
  have scalar (positive : (0 : Rational) < 3) :
      (Lifted.compose (Lifted.positiveTurn positive Direction.one)
        (Lifted.positiveTurn positive
          (Direction.multiply positive Direction.one.conjugate
            (⟨⟨1 / 2, 1 / 2⟩, by decide⟩ : Direction 3)))).winding = 0 := by
    rewrite [Lifted.compose_winding]
    dsimp only [Lifted.positiveTurn]
    rewrite [Direction.carry_one_left]
    rfl
  exact winding.symm.trans (scalar targetComparison.traversal.positive)

/-- The source's actual included-cut crossing is one, derived without evaluating or replacing its scanner. -/
private theorem source_crossings : sourceComparison.traversal.crossings = 1 := by
  have correction := crossing_correction
  rewrite [target_crossings] at correction
  omega0

/-- The source raw index keeps its true terminal-minus-initial quarter phases, including the cut crossing. -/
private theorem source_phases : quarterPhase sourcePrepared.edge sourcePrepared.edge.start = 3 ∧
    quarterPhase sourcePrepared.edge sourcePrepared.edge.stop = 0 := by
  constructor
  · dsimp only [quarterPhase]
    rewrite [sourcePrepared.edge_start, Line.segment_edge_real _ _ sourcePrepared,
      Line.segment_edge_imaginary _ _ sourcePrepared, endpoints_value]
    decide
  · dsimp only [quarterPhase]
    rewrite [sourcePrepared.edge_stop, Line.segment_edge_real _ _ sourcePrepared,
      Line.segment_edge_imaginary _ _ sourcePrepared, endpoints_value]
    decide

/-- The target retains its separate included positive-real cut endpoint and terminal quarter phase. -/
private theorem target_phases : quarterPhase targetPrepared.edge targetPrepared.edge.start = 0 ∧
    quarterPhase targetPrepared.edge targetPrepared.edge.stop = 1 := by
  constructor
  · dsimp only [quarterPhase]
    rewrite [targetPrepared.edge_start, Line.segment_edge_real _ _ targetPrepared,
      Line.segment_edge_imaginary _ _ targetPrepared, endpoints_value]
    decide
  · dsimp only [quarterPhase]
    rewrite [targetPrepared.edge_stop, Line.segment_edge_real _ _ targetPrepared,
      Line.segment_edge_imaginary _ _ targetPrepared, endpoints_value]
    decide

/-- Both original raw index readbacks are one despite their genuinely different open crossing counts. -/
private theorem raw_indices : sourcePrepared.edge.doubledWinding = 1 ∧
    targetPrepared.edge.doubledWinding = 1 := by
  have source := sourceComparison.raw_eq
  have target := targetComparison.raw_eq
  rewrite [source_phases.1, source_phases.2, source_crossings] at source
  rewrite [target_phases.1, target_phases.2, target_crossings] at target
  exact ⟨source.trans (by decide), target.trans (by decide)⟩

/-- The original closed seam word retains its nontrivial minus-identity transport.

The full connector comparison does not replace its independent holonomy.
-/
private theorem retained_holonomy : vertexTransport.map.matrix = (⟨-1, 0, 0, -1⟩ : Matrix2 Rational) :=
  vertex_matrix

end TestPurelib.Geometry.Tetrahedra.Regular.Transition

namespace TestPurelib.Geometry.Tetrahedra.Regular.Transition.Strip

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Data renaming Vector → VectorData
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison Reversal)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian

/-- Retain the actual original seam-phase interpolation coefficients once. -/
private def phaseCoordinates : VectorData (Sparse Rational 2) 2 :=
  .cons (Sparse.ofDense 0 (⟨[phase.re - 1, 1]⟩ : DensePolynomial Rational))
    (.cons (Sparse.ofDense 0 (⟨[phase.im, 0]⟩ : DensePolynomial Rational)) .nil)

/-- Retain the actual old source connector coefficients in its unchanged vertical parameter. -/
private def sourceCoordinates : VectorData (Sparse Rational 2) 2 :=
  .cons (Sparse.ofDense 1 (⟨[endpoints.1.2.re - endpoints.1.1.re, endpoints.1.1.re]⟩ : DensePolynomial Rational))
    (.cons (Sparse.ofDense 1 (⟨[endpoints.1.2.im - endpoints.1.1.im, endpoints.1.1.im]⟩ :
      DensePolynomial Rational)) .nil)

/-- Materialize the genuine parameter-three product of both retained coordinate banks once. -/
private def coordinates : VectorData (Sparse Rational 2) 2 :=
  .cons (Sparse.sub (Sparse.mul (phaseCoordinates 0) (sourceCoordinates 0))
      (Sparse.mul (Sparse.constant 3) (Sparse.mul (phaseCoordinates 1) (sourceCoordinates 1))))
    (.cons (Sparse.add (Sparse.mul (phaseCoordinates 0) (sourceCoordinates 1))
      (Sparse.mul (phaseCoordinates 1) (sourceCoordinates 0))) .nil)

/-- The actual half-phase coefficient has its exact scalar real-product identity. -/
private theorem real_product (half horizontal vertical : Rational) (original : 2 * half = 1) :
    (1 + horizontal * (half - 1)) * (4 + 4 * vertical) -
      3 * (horizontal * half) * (-4 + 4 * vertical) =
        4 + 4 * vertical + 4 * horizontal - 8 * horizontal * vertical := by
  calc
    _ = (4 + 4 * vertical + 4 * horizontal - 8 * horizontal * vertical) +
        (2 * half - 1) * (8 * horizontal - 4 * horizontal * vertical) := by ring1
    _ = _ := by rewrite [original]; ring1

/-- The same true half-phase coefficient has its exact scalar imaginary-product identity. -/
private theorem imaginary_product (half horizontal vertical : Rational) (original : 2 * half = 1) :
    (1 + horizontal * (half - 1)) * (-4 + 4 * vertical) +
      (horizontal * half) * (4 + 4 * vertical) = -4 + 4 * vertical + 4 * horizontal := by
  calc
    _ = (-4 + 4 * vertical + 4 * horizontal) + (2 * half - 1) * (4 * horizontal * vertical) := by ring1
    _ = _ := by rewrite [original]; ring1

/-- The retained coefficient product reads the actual bilinear nonidentity seam homotopy. -/
private theorem coordinates_value (point : Canonical) :
    Grid.image (coordinates 0) (coordinates 1) point =
      (⟨4 + 4 * point.im + 4 * point.re - 8 * point.re * point.im,
        -4 + 4 * point.im + 4 * point.re⟩ : Point Rational) := by
  apply Point.ext
  all_goals
    dsimp only [Grid.image, coordinates, phaseCoordinates, sourceCoordinates, VectorData.get]
    repeat first
      | rewrite [Sparse.eval_sub]
      | rewrite [Sparse.eval_add]
      | rewrite [Sparse.eval_mul]
      | rewrite [Sparse.eval_constant]
      | rewrite [Sparse.ofDense_eval]
    rewrite [Point.environment_zero, Point.environment_one, phase_value, endpoints_value]
    simp only [-eq_self, -iff_self, DensePolynomial.eval, DensePolynomial.evalCoeffs,
      List.foldl_cons, List.foldl_nil]
  · calc
      _ = (1 + point.re * ((1 / 2 : Rational) - 1)) * (4 + 4 * point.im) -
          3 * (point.re * (1 / 2 : Rational)) * (-4 + 4 * point.im) := by ring1
      _ = _ := real_product _ _ _ (by decide)
  · calc
      _ = (1 + point.re * ((1 / 2 : Rational) - 1)) * (-4 + 4 * point.im) +
          (point.re * (1 / 2 : Rational)) * (4 + 4 * point.im) := by ring1
      _ = _ := imaginary_product _ _ _ (by decide)

/-- The same retained source preparation reads its true complete affine position. -/
private theorem source_value (time : Rational) : sourcePrepared.position 3 time =
    (⟨4 + 4 * time, -4 + 4 * time⟩ : Pair Rational 3) := by
  dsimp only [Prepared.position, sourceCurve]
  rewrite [Line.segment_point, endpoints_value]
  apply Pair.ext <;> ring1

/-- The same retained target preparation reads its actual complete seam-image position. -/
private theorem target_value (time : Rational) : targetPrepared.position 3 time =
    (⟨8 - 4 * time, 4 * time⟩ : Pair Rational 3) := by
  dsimp only [Prepared.position, targetCurve]
  rewrite [Line.segment_point, endpoints_value]
  apply Pair.ext <;> ring1

/-- Every actual coefficient value is the original phase interpolation times the original whole source position. -/
private theorem homotopy_value (point : Canonical) :
    (⟨(Grid.image (coordinates 0) (coordinates 1) point).x,
      (Grid.image (coordinates 0) (coordinates 1) point).y⟩ : Pair Rational 3) =
      (⟨1 + point.re * (phase.re - 1), point.re * phase.im⟩ : Pair Rational 3) *
        sourcePrepared.position 3 point.im := by
  rewrite [coordinates_value, source_value, phase_value]
  apply Pair.ext
  · change _ = (1 + point.re * ((1 / 2 : Rational) - 1)) * (4 + 4 * point.im) -
      3 * (point.re * (1 / 2 : Rational)) * (-4 + 4 * point.im)
    exact (real_product _ _ _ (by decide)).symm
  · change _ = (1 + point.re * ((1 / 2 : Rational) - 1)) * (-4 + 4 * point.im) +
      (point.re * (1 / 2 : Rational)) * (4 + 4 * point.im)
    exact (imaginary_product _ _ _ (by decide)).symm

/-- The actual strip's left side is the same saved original source connector. -/
private theorem left (time : Rational) :
    (⟨(Grid.image (coordinates 0) (coordinates 1) (⟨0, time⟩ : Canonical)).x,
      (Grid.image (coordinates 0) (coordinates 1) (⟨0, time⟩ : Canonical)).y⟩ : Pair Rational 3) =
      sourcePrepared.position 3 time := by
  rewrite [coordinates_value, source_value]
  apply Pair.ext <;> ring1

/-- The actual bottom phase connector is that same retained source curve at every parameter. -/
private theorem bottom (time : Rational) :
    (⟨(Grid.image (coordinates 0) (coordinates 1) (⟨time, 0⟩ : Canonical)).x,
      (Grid.image (coordinates 0) (coordinates 1) (⟨time, 0⟩ : Canonical)).y⟩ : Pair Rational 3) =
      sourcePrepared.position 3 time := by
  rewrite [coordinates_value, source_value]
  apply Pair.ext <;> ring1

/-- The actual right side is the same saved original seam image connector. -/
private theorem right (time : Rational) :
    (⟨(Grid.image (coordinates 0) (coordinates 1) (⟨1, time⟩ : Canonical)).x,
      (Grid.image (coordinates 0) (coordinates 1) (⟨1, time⟩ : Canonical)).y⟩ : Pair Rational 3) =
      targetPrepared.position 3 time := by
  rewrite [coordinates_value, target_value]
  apply Pair.ext <;> ring1

/-- The actual terminal phase connector is the same retained target curve before signed reversal. -/
private theorem top (time : Rational) :
    (⟨(Grid.image (coordinates 0) (coordinates 1) (⟨time, 1⟩ : Canonical)).x,
      (Grid.image (coordinates 0) (coordinates 1) (⟨time, 1⟩ : Canonical)).y⟩ : Pair Rational 3) =
      targetPrepared.position 3 time := by
  rewrite [coordinates_value, target_value]
  apply Pair.ext <;> ring1

/-- Genuine unit-box geometry keeps the full retained homotopy's real coordinate at least four. -/
private theorem real_lower (point : Canonical) (inside : Box.unit.Contains point) :
    4 ≤ (Grid.image (coordinates 0) (coordinates 1) point).x := by
  have initial := Arithmetic.mul_nonneg_direct inside.1 (Arithmetic.sub_nonneg_direct inside.2.2.2)
  have terminal := Arithmetic.mul_nonneg_direct inside.2.2.1 (Arithmetic.sub_nonneg_direct inside.2.1)
  have sum : 0 ≤ point.re * (1 - point.im) + point.im * (1 - point.re) :=
    (show (0 : Rational) ≤ 0 + 0 by decide).trans (Arithmetic.add_le_add_direct initial terminal)
  have scaled := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) sum
  have paid := Arithmetic.add_le_add_direct (Purelib.Data.Rat.Fraction.Order.Basic.le_refl (4 : Rational)) scaled
  rewrite [coordinates_value]
  exact (show (4 : Rational) = 4 + 0 by ring1).trans_le
    (paid.trans_eq (by ring1))

/-- A true positive real-coordinate floor pays the same squared two-coordinate image bound. -/
private theorem coordinate_floor (horizontal vertical : Rational) (lower : 4 ≤ horizontal) :
    (16 : Rational) ≤ horizontal ^ 2 + vertical ^ 2 := by
  have nonnegative := (by decide : (0 : Rational) ≤ 4).trans lower
  have first := Arithmetic.mul_le_mul_of_nonneg_right_direct lower (by decide : (0 : Rational) ≤ 4)
  have last := Arithmetic.mul_le_mul_of_nonneg_left_direct lower nonnegative
  have productSquare (value : Rational) : value * value = value ^ 2 := by ring1
  have square : (16 : Rational) ≤ horizontal ^ 2 :=
    (show (16 : Rational) = 4 * 4 by decide).trans_le
      ((first.trans last).trans_eq (productSquare _))
  have total := Arithmetic.add_le_add_direct square (Arithmetic.sq_nonneg_direct vertical)
  have zero : (16 : Rational) + 0 = 16 := _root_.add_zero _
  exact Eq.mp (congrArg (fun bound : Rational => bound ≤ horizontal ^ 2 + vertical ^ 2) zero) total

/-- The original coefficient image has an actual positive squared floor on the whole retained parameter box. -/
private theorem image_floor : Grid.ImageFloor (coordinates 0) (coordinates 1) Box.unit 16 := by
  intro point inside
  exact coordinate_floor (Grid.image (coordinates 0) (coordinates 1) point).x
    (Grid.image (coordinates 0) (coordinates 1) point).y (real_lower point inside)

/-- Retain the two original coefficient bounds outside every leaf-producing callback. -/
private def bounds : Horner × Horner :=
  (Sparse.Bounds.bounds (coordinates 0) Box.unit.normSqBound,
    Sparse.Bounds.bounds (coordinates 1) Box.unit.normSqBound)

/-- The exact retained original preparation type keeps its coefficient and floor owners. -/
private abbrev Preparation := Grid.Prepared Box.unit (coordinates 0) (coordinates 1) bounds.1 bounds.2 16

/-- Construct only the missing original quantitative homotopy grid from its true uniform floor. -/
private def preparation : Preparation :=
  Grid.ofBounds Box.unit (coordinates 0) (coordinates 1) bounds.1 bounds.2 rfl rfl 16 (by decide) image_floor

/-- The same retained preparation has the original canonical parameter vertices. -/
private theorem canonical : Grid.CanonicalVertices preparation :=
  Grid.ofBounds_vertices Box.unit (coordinates 0) (coordinates 1) bounds.1 bounds.2 rfl rfl 16
    (by decide) image_floor

/-- The actual unit parameter box has four proper positively oriented sides. -/
private theorem proper : Box.unit.Proper := by
  change (0 : Rational) < 1 ∧ (0 : Rational) < 1
  exact ⟨by decide, by decide⟩

/-- Construct only the missing original mesh and global bank over the same quantitative leaf preparation. -/
private def filling : Grid.Filled preparation := Grid.fill preparation proper

/-- Adopt each same saved global resolution at the actual quadratic parameter three.

This constructs only the missing parameter-three traversal and endpoint
normalizations; the completed parameter-one resolution and its scan tree
remain the actual source operand, without scanner or grid replay.
-/
private def comparisons : Comparisons filling.originalPaths (3 : Rational) :=
  DependentVector.ofFn fun index =>
    let old := filling.originalComparisons.get index
    Comparison.ofResolution common.positive old.start_eq old.stop_eq old.resolution

/-- The original source connector's cleared edge reads its unchanged whole quotient position. -/
private theorem source_edge_value (time : Rational) :
    Plane.Turn.Path.value sourcePrepared.edge (3 : Rational) time = sourcePrepared.position 3 time := by
  have actual := sourcePrepared.value_eq 3 time (Line.segment_defined endpoints.1.1 endpoints.1.2 time)
  dsimp only [sourceCurve] at actual
  rewrite [Line.segment_denominator, show (1 : Canonical).normSq = 1 by decide, Pair.scale_one] at actual
  exact actual

/-- The original target connector's cleared edge reads its unchanged whole quotient position. -/
private theorem target_edge_value (time : Rational) :
    Plane.Turn.Path.value targetPrepared.edge (3 : Rational) time = targetPrepared.position 3 time := by
  have actual := targetPrepared.value_eq 3 time (Line.segment_defined endpoints.2.1 endpoints.2.2 time)
  dsimp only [targetCurve] at actual
  rewrite [Line.segment_denominator, show (1 : Canonical).normSq = 1 by decide, Pair.scale_one] at actual
  exact actual

/-- Retain the same source scan as its genuine original reversal, with no new scan or normalization. -/
private def sourceReverse : Reversal sourcePrepared.edge.reverse (3 : Rational) :=
  Reversal.ofComparison sourceComparison

/-- Retain the same target scan as its genuine original reversal, with no new scan or normalization. -/
private def targetReverse : Reversal targetPrepared.edge.reverse (3 : Rational) :=
  Reversal.ofComparison targetComparison

/-- The four actual oriented sides retain the two original whole connectors and their genuine reversals. -/
private def wholeEdges : VectorData PolynomialEdge 4 :=
  .cons sourcePrepared.edge (.cons targetPrepared.edge
    (.cons targetPrepared.edge.reverse (.cons sourcePrepared.edge.reverse .nil)))

/-- The actual signed side inventory adopts exactly the two old comparisons and two reversal views. -/
private def whole : ∀ side : Fin 4, Comparison (wholeEdges side) (3 : Rational) ⊕
    Reversal (wholeEdges side) (3 : Rational) :=
  Fin.cases (.inl sourceComparison) (Fin.cases (.inl targetComparison)
    (Fin.cases (.inr targetReverse) (Fin.cases (.inr sourceReverse) (fun index => Fin.elim0 index))))

/-- The same four signed operands preserve both genuine endpoint parameter orientations. -/
private theorem whole_unit (side : Fin 4) :
    Sum.elim (fun _ => (wholeEdges side).start = 0 ∧ (wholeEdges side).stop = 1)
      (fun _ => (wholeEdges side).start = 1 ∧ (wholeEdges side).stop = 0) (whole side) := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun index => Fin.elim0 index)))) side
  · exact ⟨sourcePrepared.edge_start, sourcePrepared.edge_stop⟩
  · exact ⟨targetPrepared.edge_start, targetPrepared.edge_stop⟩
  · exact ⟨targetPrepared.edge_stop, targetPrepared.edge_start⟩
  · exact ⟨sourcePrepared.edge_stop, sourcePrepared.edge_start⟩

/-- The four original unit-box sides have their actual ordered endpoint coordinates. -/
private theorem side_endpoints :
    Corners.sideStart Box.unit 0 = (⟨0, 0⟩ : Canonical) ∧
    Corners.sideFinish Box.unit 0 = (⟨1, 0⟩ : Canonical) ∧
    Corners.sideStart Box.unit 1 = (⟨1, 0⟩ : Canonical) ∧
    Corners.sideFinish Box.unit 1 = (⟨1, 1⟩ : Canonical) ∧
    Corners.sideStart Box.unit 2 = (⟨1, 1⟩ : Canonical) ∧
    Corners.sideFinish Box.unit 2 = (⟨0, 1⟩ : Canonical) ∧
    Corners.sideStart Box.unit 3 = (⟨0, 1⟩ : Canonical) ∧
    Corners.sideFinish Box.unit 3 = (⟨0, 0⟩ : Canonical) := by decide

/-- The actual four oriented affine side maps retain the reversal's true parameter complement. -/
private theorem side_parameter (time : Rational) :
    Affine.line (Corners.sideStart Box.unit 0)
      (Corners.sideFinish Box.unit 0 - Corners.sideStart Box.unit 0) time = (⟨time, 0⟩ : Canonical) ∧
    Affine.line (Corners.sideStart Box.unit 1)
      (Corners.sideFinish Box.unit 1 - Corners.sideStart Box.unit 1) time = (⟨1, time⟩ : Canonical) ∧
    Affine.line (Corners.sideStart Box.unit 2)
      (Corners.sideFinish Box.unit 2 - Corners.sideStart Box.unit 2) (1 - time) = (⟨time, 1⟩ : Canonical) ∧
    Affine.line (Corners.sideStart Box.unit 3)
      (Corners.sideFinish Box.unit 3 - Corners.sideStart Box.unit 3) (1 - time) = (⟨0, time⟩ : Canonical) := by
  rcases side_endpoints with ⟨s0, f0, s1, f1, s2, f2, s3, f3⟩
  rewrite [s0, f0, s1, f1, s2, f2, s3, f3]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply Basic.ext
    all_goals
      simp only [Affine.line, Basic.add_re, Basic.add_im,
        Basic.sub_re, Basic.sub_im,
        Basic.mul_re, Basic.mul_im,
        Cast.ofCoordinate_re, Cast.ofCoordinate_im]
      ring1

/-- The actual signed side views retain the two forward and two descending parameter expressions. -/
private theorem whole_parameter (time : Rational) :
    Sum.elim (fun _ => time) (fun _ => 1 - time) (whole 0) = time ∧
    Sum.elim (fun _ => time) (fun _ => 1 - time) (whole 1) = time ∧
    Sum.elim (fun _ => time) (fun _ => 1 - time) (whole 2) = 1 - time ∧
    Sum.elim (fun _ => time) (fun _ => 1 - time) (whole 3) = 1 - time := ⟨rfl, rfl, rfl, rfl⟩

/-- All four true side restrictions read the same retained whole source and target paths, with signed reversals. -/
private theorem whole_values (side : Fin 4) (time : Rational) :
    Plane.Turn.Path.value (wholeEdges side) (3 : Rational) time =
      let point := Affine.line (Corners.sideStart Box.unit side)
        (Corners.sideFinish Box.unit side - Corners.sideStart Box.unit side)
        (Sum.elim (fun _ => time) (fun _ => 1 - time) (whole side))
      (⟨(Grid.image (coordinates 0) (coordinates 1) point).x,
        (Grid.image (coordinates 0) (coordinates 1) point).y⟩ : Pair Rational 3) := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun index => Fin.elim0 index)))) side
  · change Plane.Turn.Path.value sourcePrepared.edge 3 time =
      let point := Affine.line (Corners.sideStart Box.unit 0)
        (Corners.sideFinish Box.unit 0 - Corners.sideStart Box.unit 0) (time)
      (⟨(Grid.image (coordinates 0) (coordinates 1) point).x,
        (Grid.image (coordinates 0) (coordinates 1) point).y⟩ : Pair Rational 3)
    rewrite [source_edge_value, (side_parameter time).1]
    exact (bottom time).symm
  · change Plane.Turn.Path.value targetPrepared.edge 3 time =
      let point := Affine.line (Corners.sideStart Box.unit 1)
        (Corners.sideFinish Box.unit 1 - Corners.sideStart Box.unit 1) (time)
      (⟨(Grid.image (coordinates 0) (coordinates 1) point).x,
        (Grid.image (coordinates 0) (coordinates 1) point).y⟩ : Pair Rational 3)
    rewrite [target_edge_value, (side_parameter time).2.1]
    exact (right time).symm
  · change Plane.Turn.Path.value targetPrepared.edge 3 time =
      let point := Affine.line (Corners.sideStart Box.unit 2)
        (Corners.sideFinish Box.unit 2 - Corners.sideStart Box.unit 2) (1 - time)
      (⟨(Grid.image (coordinates 0) (coordinates 1) point).x,
        (Grid.image (coordinates 0) (coordinates 1) point).y⟩ : Pair Rational 3)
    rewrite [target_edge_value, (side_parameter time).2.2.1]
    exact (top time).symm
  · change Plane.Turn.Path.value sourcePrepared.edge 3 time =
      let point := Affine.line (Corners.sideStart Box.unit 3)
        (Corners.sideFinish Box.unit 3 - Corners.sideStart Box.unit 3) (1 - time)
      (⟨(Grid.image (coordinates 0) (coordinates 1) point).x,
        (Grid.image (coordinates 0) (coordinates 1) point).y⟩ : Pair Rational 3)
    rewrite [source_edge_value, (side_parameter time).2.2.2]
    exact (left time).symm

/-- Retain the original side decomposition at the same actual saved depth. -/
private def decomposition : PreparedBoxPartitions.SideDecomposition preparation.actualDepth :=
  PreparedBoxPartitions.decomposeSides preparation.actualDepth

/-- Adopt the original ordered side-code words over the same saved leaf bank. -/
private def codes : VectorData (List (Fin preparation.leaves.length)) 4 :=
  Grid.sideIndices preparation decomposition

/-- The same original side-code words identify the geometric parent-side occurrences. -/
private theorem codes_original (side : Fin 4) : codes side = Grid.boundaryIndices preparation side :=
  Grid.sideIndices_original preparation decomposition rfl side

/-- Retain the actual checked boundary-slot words obtained from those same original side codes. -/
private def slots : VectorData (List (Fin filling.realization.mesh.triangulation.boundary.length)) 4 :=
  Grid.boundarySlots preparation filling.realization.mesh filling.realization.incidence
    proper canonical codes codes_original

/-- Each original side code retains its genuine checked incidence slot in the same boundary word. -/
private theorem slots_original (side : Fin 4) : List.Forall₂ (fun code boundary =>
    filling.realization.incidence.slot (Grid.boundaryCorner preparation filling.realization.mesh code side) =
      .boundary boundary) (codes side) (slots side) :=
  Grid.boundarySlots_retained preparation filling.realization.mesh filling.realization.incidence
    proper canonical codes codes_original side

/-- The genuine nonidentity parameter-three strip fills its complete oriented word using the same two old scans.

The actual homotopy's uniform positive floor supplies the independent
filled geometry. All side restrictions, endpoint orientations and global
resolution adoptions are retained; this local strip does not cancel the
original tetrahedral vertex holonomy or assume a global frame charge.
-/
private theorem boundary_zero :
    Plane.Turn.Lifted.sum common.positive
      (fun side : Fin 4 => Sum.elim
        (fun compared : Comparison (wholeEdges side) (3 : Rational) => compared.traversal.turn)
        (fun reversed : Reversal (wholeEdges side) (3 : Rational) => reversed.turn) (whole side))
      (List.ofFn (fun side : Fin 4 => side)) = Plane.Turn.Lifted.zero common.positive :=
  Grid.Filled.boundary_whole_turn_zero_of_comparisons filling common.positive comparisons proper canonical
    decomposition rfl codes rfl slots slots_original wholeEdges whole whole_unit whole_values

end TestPurelib.Geometry.Tetrahedra.Regular.Transition.Strip

namespace TestPurelib.Geometry.Tetrahedra.Regular.Subdivision

open TestPurelib.Topology.Surface
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning (Seam CommonParameter)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (SegmentPoint)
open Purelib.Geometry.Rational.Plane.Turn (Lifted Direction)
open Purelib.Geometry.Rational.Polygon.Turning (point)
open Purelib.Polynomial.Winding.Polygon
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Topology.Surface.Triangulation (Incidence Corner)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Data.Rat.Fraction (Rational)

/-- Retain the actual first original nonidentity paired cell of the same tetrahedron. -/
private def selected : Fin Tetrahedron.owner.internalEdges.length := Transition.cell

/-- The actual old vertex-zero link is closed in its same retained original corner order. -/
private theorem closed : (Tetrahedron.orders 0).closed = true := rfl

/-- Retain the original closed vertex-link path once, with all three actual signed crossings. -/
private def path := (Tetrahedron.surface.links 0).closedPath closed

/-- The old link's actual base is the same original face zero used by the saved holonomy. -/
private theorem base_original : (Tetrahedron.surface.links 0).first.face = 0 := rfl

/-- The original closed-link traversal has the exact three signed cells of the saved nonidentity word. -/
private theorem path_crossings : path.crossings =
    [(⟨0, by decide⟩, false), (⟨4, by decide⟩, true), (⟨2, by decide⟩, true)] := by decide

/-- Both complete endpoint transports identify the actual saved word with the true closed-link seam word. -/
private theorem word_original : aroundZero.cast base_original.symm base_original.symm =
    Seam.Word.ofPath (common := common) path := by
  apply Seam.Word.ext_crossings
  rewrite [Seam.Word.cast_crossings, aroundZero_cells, Seam.Word.ofPath_crossings, path_crossings]
  rfl

/-- Adopt the complete original vertex holonomy through erased endpoint and true occurrence equations. -/
private def transport : Seam.Transport seamBank (Seam.Word.ofPath (common := common) path) :=
  Seam.Transport.along (Seam.Word.Homotopy.of_eq word_original)
    (vertexTransport.cast seamBank base_original.symm base_original.symm)

/-- The actual closed-link transport retains the exact old nonidentity matrix cache. -/
private theorem transport_map : transport.map = vertexTransport.map :=
  (Seam.Transport.along_map (Seam.Word.Homotopy.of_eq word_original) _).trans
    (vertexTransport.cast_map seamBank base_original.symm base_original.symm)

/-- Construct only the missing original corner scan chain of that true retained closed link. -/
private def corners := common.cornerPath path

/-- Retain its genuine reversal cache once without scanning the old path again. -/
private def backward := corners.chain.reverse

/-- Construct only the missing original two-face period at the same corner chain's actual terminal ray. -/
private def period := common.facePeriod (Tetrahedron.surface.links 0).first.face corners.terminal

/-- The actual original vertex star retains its old transport and all complete independent coordinate caches. -/
private def star : Seam.Filling seamBank (Seam.Word.ofPath (common := common) path).reverse :=
  .star 0 closed path rfl transport corners backward rfl period

/-- The old star retains the actual positive vertex-zero occurrence, independent of Euler totals. -/
private theorem star_occurrences : star.occurrences = [(0, false)] := rfl
/-- The same source star's actual cut data retains its original corner and period scanner owners. -/
private theorem star_raw :
    Basic.chainRaw coordinatePolynomial (point corners.terminal) (period.points ++ backward.targets) =
      4 - Basic.chainRaw coordinatePolynomial (point (Direction.one : Direction (3 : Rational))) corners.points :=
  Seam.Filling.star_raw (common := common) corners backward period

/-- Construct the original star realizer from its supplied caches without preparing unrelated seam arcs. -/
private def sourceRealizer : Seam.Filling.Realizer star :=
  Seam.Filling.Realizer.ofStar 0 closed path rfl transport corners backward rfl period

/-- The original cached outgoing reference vector is retained as the genuine coordinate input. -/
private def input := Transition.lastVector

/-- That same original outgoing vector has the retained nonzero certificate. -/
private theorem input_nonzero : input ≠ (⟨0, 0⟩ : Point Rational) :=
  (realization.face Transition.sourceFace).triangle.edgeVectorAt_nonzero 0

/-- Materialize only the missing full original filled-boundary coordinate observation at that actual input. -/
private def sourceCoordinates : sourceRealizer.transport.Coordinates input input_nonzero :=
  sourceRealizer.build input input_nonzero
end TestPurelib.Geometry.Tetrahedra.Regular.Subdivision

namespace TestPurelib.Geometry.Tetrahedra.Regular.FilledPair

open TestPurelib.Topology.Surface
open Purelib.Geometry.Surfaces.Triangulation.Turning (Seam CommonParameter Expression)
open Purelib.Geometry.Rational.Plane.Turn (Lifted Direction)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector
  (transform transform_nonzero transform_inverse_after transform_identity)
open Purelib.Geometry.Rational.Polygon.Turning (point)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Winding.Polygon
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- The second original vertex has its actual exhaustive closed link. -/
private theorem oneClosed : (Tetrahedron.orders 1).closed = true := rfl

/-- Retain only the missing vertex-one link, with its actual original corner order. -/
private def onePath := (Tetrahedron.surface.links 1).closedPath oneClosed

/-- The second star uses the original face-zero base, with a different outgoing edge. -/
private theorem oneBase : (Tetrahedron.surface.links 1).first.face = 0 := rfl

/-- Its three actual signed cells include the same shared edge as the first star. -/
private theorem oneCrossings : onePath.crossings =
    [(⟨2, by decide⟩, false), (⟨3, by decide⟩, false), (⟨1, by decide⟩, true)] := by decide

/-- Materialize only the missing original vertex-one transport over the retained seam bank. -/
private def oneTransport := Seam.Transport.ofPath seamBank onePath

/-- The genuine second original vertex holonomy is the same nonidentity half-turn matrix. -/
private theorem oneMatrix : oneTransport.map.matrix = (⟨-1, 0, 0, -1⟩ : Matrix2 Rational) := by
  apply Matrix2.ext <;> decide

/-- Retain the missing original corner scans once, without rebuilding either seam bank. -/
private def oneCorners := common.cornerPath onePath

/-- Retain the reversal of those same completed original corner scans. -/
private def oneBackward := oneCorners.chain.reverse

/-- Retain the missing two-face period at the actual second corner chain's terminal ray. -/
private def onePeriod := common.facePeriod (Tetrahedron.surface.links 1).first.face oneCorners.terminal

/-- The second positive original star uses its exact path, transport and independent coordinate caches. -/
private def oneStar : Seam.Filling seamBank (Seam.Word.ofPath (common := common) onePath).reverse :=
  .star 1 oneClosed onePath rfl oneTransport oneCorners oneBackward rfl onePeriod

/-- The entering two-edge boundary runs through the actual faces opposite the shared edge. -/
private def before : Seam.Word common 0 1 :=
  .cons (⟨1, by decide⟩ : Fin Tetrahedron.owner.internalEdges.length) false
    (.cons (⟨3, by decide⟩ : Fin Tetrahedron.owner.internalEdges.length) true (.nil 1))

/-- The common dual edge is retained with its actual face-one to face-zero orientation. -/
private def shared : Seam.Word common 1 0 :=
  .cons (⟨2, by decide⟩ : Fin Tetrahedron.owner.internalEdges.length) true (.nil 0)

/-- The departing two-edge boundary retains the old vertex-zero star's genuine remaining cells. -/
private def after : Seam.Word common 1 0 :=
  .cons (⟨4, by decide⟩ : Fin Tetrahedron.owner.internalEdges.length) false
    (.cons (⟨0, by decide⟩ : Fin Tetrahedron.owner.internalEdges.length) true (.nil 0))

/-- Exact signed incidence factors the second original star at the common dual edge. -/
private theorem oneWord : (Seam.Word.ofPath (common := common) onePath).reverse = before.append shared := by
  apply Seam.Word.ext_crossings
  rewrite [Seam.Word.crossings_reverse, Seam.Word.ofPath_crossings, oneCrossings]
  rfl

/-- The first retained star begins by returning along that same actual shared dual edge. -/
private theorem zeroWord : (Seam.Word.ofPath (common := common) Subdivision.path).reverse =
    shared.reverse.append after := by
  apply Seam.Word.ext_crossings
  rewrite [Seam.Word.crossings_reverse, Seam.Word.ofPath_crossings, Subdivision.path_crossings]
  rfl

/-- Cancel only the common edge between the two genuine original attached star boundaries. -/
private def attachment : Seam.Word.Homotopy
    ((Seam.Word.ofPath (common := common) onePath).reverse.append
      (Seam.Word.ofPath (common := common) Subdivision.path).reverse) (before.append after) :=
  (Seam.Word.Homotopy.of_eq
    ((congrArg₂ Seam.Word.append oneWord zeroWord).trans
      (Seam.Word.append_assoc before shared (shared.reverse.append after)))).trans
    (Seam.Word.Homotopy.cancel_between before shared after)

/-- Both actual positive stars now belong to one original admitted four-edge filling boundary. -/
private def filling : Seam.Filling seamBank (before.append after) :=
  .boundary (.append oneStar Subdivision.star) attachment

/-- The admitted filling retains the two distinct original vertices in their true attachment order. -/
private theorem occurrences : filling.occurrences = [(1, false), (0, false)] := rfl

/-- Its remaining four crossings form the actual simple dual cycle after shared-edge cancellation. -/
private theorem boundaryCrossings : (before.append after).crossings =
    [(⟨1, by decide⟩, false), (⟨3, by decide⟩, true),
      (⟨4, by decide⟩, false), (⟨0, by decide⟩, true)] := rfl

/-- Every retained original cell has the signed boundary coefficient of this exact two-star filling. -/
private theorem boundaryCoefficient (cell : Fin Tetrahedron.owner.internalEdges.length) :
    (before.append after).coefficient cell = filling.enclosedCoefficient cell := filling.boundary_coefficient cell

/-- The same parameter-three equilateral sector is a true positive sixth of a full turn. -/
private def sixth : Lifted (3 : Rational) :=
  Lifted.positiveTurn common.positive (Direction.ofPair ⟨1, 1⟩ (by decide))

/-- The original cached numerical corner pair reads that same positive sector at every face and position. -/
private theorem cornerSixth (face : Fin 4) (position : Fin 3) : common.corner ⟨face, position⟩ = sixth := by
  apply Lifted.ext
  · apply Direction.ext
    decide +revert
  · rfl

/-- Three genuine retained equilateral sectors compose to the original half turn. -/
private theorem threeSixths : Lifted.compose sixth (Lifted.compose sixth sixth) =
    Lifted.halfTurn common.positive := by
  apply Lifted.ext
  · apply Direction.ext
    decide
  · decide

/-- The first actual vertex link has the original half-turn corner sum, independently of Euler. -/
private theorem zeroSum : Lifted.sum common.positive common.corner (Tetrahedron.orders 0).corners =
    Lifted.halfTurn common.positive := by
  change Lifted.compose (common.corner ⟨0, 0⟩)
    (Lifted.compose (common.corner ⟨2, 0⟩)
      (Lifted.compose (common.corner ⟨1, 0⟩) (Lifted.zero common.positive))) = _
  rewrite [cornerSixth, cornerSixth, cornerSixth, Lifted.compose_zero]
  exact threeSixths

/-- The second actual vertex has the same half turn from its different three original corner occurrences. -/
private theorem oneSum : Lifted.sum common.positive common.corner (Tetrahedron.orders 1).corners =
    Lifted.halfTurn common.positive := by
  change Lifted.compose (common.corner ⟨0, 2⟩)
    (Lifted.compose (common.corner ⟨1, 1⟩)
      (Lifted.compose (common.corner ⟨3, 0⟩) (Lifted.zero common.positive))) = _
  rewrite [cornerSixth, cornerSixth, cornerSixth, Lifted.compose_zero]
  exact threeSixths

/-- The actual full-turn-minus-half-turn defect is the same retained positive half turn. -/
private theorem defectHalf : Lifted.compose (Lifted.fullTurn common.positive)
    (Lifted.halfTurn common.positive).inverse = Lifted.halfTurn common.positive := by
  apply Lifted.ext
  · apply Direction.ext
    decide
  · decide

/-- A compact exact proposition retains the original geometric defect at its actual bounded vertex. -/
private def DefectHalf (vertex : Fin 4) : Prop :=
  Expression.evaluate common (Expression.interiorDefect
    (orders := Tetrahedron.orders) vertex) = Lifted.halfTurn common.positive

/-- The first geometric defect is derived from its actual three-sector sum. -/
private theorem zeroDefect : DefectHalf 0 := by
  dsimp only [DefectHalf]
  rewrite [Expression.evaluate_interiorDefect common 0, zeroSum]
  exact defectHalf

/-- The second geometric defect retains its different original three-corner inventory. -/
private theorem oneDefect : DefectHalf 1 := by
  dsimp only [DefectHalf]
  rewrite [Expression.evaluate_interiorDefect common 1, oneSum]
  exact defectHalf

/-- The original two-star filling retains one full turn even when its matrix projection is identity. -/
private theorem fullTurn : filling.turn = Lifted.fullTurn common.positive := by
  have actual := filling.turn_eq
  change filling.turn = Lifted.compose (Expression.evaluate common (Expression.interiorDefect 1))
    (Lifted.compose (Expression.evaluate common (Expression.interiorDefect 0))
      (Lifted.zero common.positive)) at actual
  rewrite [(show Expression.evaluate common (Expression.interiorDefect 1) = _ from oneDefect),
    (show Expression.evaluate common (Expression.interiorDefect 0) = _ from zeroDefect),
    Lifted.compose_zero, Lifted.halfTurn_compose] at actual
  exact actual

/-- Adopt only the missing second star realizer from its retained original path and observation caches. -/
private def oneRealizer : Seam.Filling.Realizer oneStar :=
  Seam.Filling.Realizer.ofStar 1 oneClosed onePath rfl oneTransport oneCorners oneBackward rfl onePeriod

/-- Compute the missing initial vector using the retained forward map, whose inverse is the star map. -/
private def start := transform oneTransport.map.matrix Subdivision.input

/-- The retained forward map supplies the original nonzero certificate at that new input. -/
private theorem start_nonzero : start ≠ (⟨0, 0⟩ : Point Rational) :=
  transform_nonzero oneTransport.map Subdivision.input Subdivision.input_nonzero

/-- The genuine intermediate vector is exactly the original first star's already retained coordinate input. -/
private theorem joins : transform oneRealizer.transport.map.matrix start = Subdivision.input :=
  transform_inverse_after oneTransport.map Subdivision.input

/-- Construct only the missing second-star coordinate observation at the true initial vector. -/
private def oneCoordinates : oneRealizer.transport.Coordinates start start_nonzero :=
  oneRealizer.build start start_nonzero

/-- Transport the complete saved first-star observation along the actual intermediate vector equality. -/
private def zeroCoordinates : Subdivision.sourceRealizer.transport.Coordinates
    (transform oneRealizer.transport.map.matrix start)
      (transform_nonzero oneRealizer.transport.map start start_nonzero) :=
  Seam.Transport.Coordinates.castVector Subdivision.sourceRealizer.transport joins.symm
    Subdivision.input_nonzero (transform_nonzero oneRealizer.transport.map start start_nonzero)
      Subdivision.sourceCoordinates

/-- The intermediate input cast returns the same saved points, lift and cut count without another scan. -/
private theorem zeroReadings : zeroCoordinates.1 = Subdivision.sourceCoordinates.1 ∧
    zeroCoordinates.2.turn = Subdivision.sourceCoordinates.2.turn ∧
    zeroCoordinates.2.crossings = Subdivision.sourceCoordinates.2.crossings :=
  Seam.Transport.Coordinates.castVector_readings Subdivision.sourceRealizer.transport joins.symm
    Subdivision.input_nonzero (transform_nonzero oneRealizer.transport.map start start_nonzero)
      Subdivision.sourceCoordinates

/-- Cache only the missing concatenated transport from both original retained realizer map/isometry payloads. -/
private def joinedTransport := oneRealizer.transport.append seamBank Subdivision.sourceRealizer.transport

/-- Adopt that same whole map and metric payload through the genuine common-edge cancellation homotopy. -/
private def boundaryTransport := Seam.Transport.along attachment joinedTransport

/-- The admitted two-star filling and supplied boundary transport have the same original complete map. -/
private theorem fillingMap : filling.transport.map = boundaryTransport.map :=
  filling.transport.map_eq.trans boundaryTransport.map_eq.symm

/-- The second original half-turn cache has its actual inverse half-turn matrix. -/
private theorem oneInverse : oneRealizer.transport.map.matrix = (⟨-1, 0, 0, -1⟩ : Matrix2 Rational) := by
  change oneTransport.map.inverse.matrix = _
  apply Eq.symm
  apply oneTransport.map.inverse_unique
  rewrite [oneMatrix]
  apply Matrix2.ext <;> decide

/-- The old first-star inverse cache retains its same original nonidentity half-turn matrix. -/
private theorem zeroInverse : Subdivision.sourceRealizer.transport.map.matrix =
    (⟨-1, 0, 0, -1⟩ : Matrix2 Rational) := by
  change Subdivision.transport.map.inverse.matrix = _
  apply Eq.symm
  apply Subdivision.transport.map.inverse_unique
  rewrite [Subdivision.transport_map, vertex_matrix]
  apply Matrix2.ext <;> decide

/-- Genuine multiplication of the two original half-turn holonomies projects this admitted boundary to identity. -/
private theorem projectedIdentity : boundaryTransport.map.matrix = Matrix2.identity := by
  change joinedTransport.map.matrix = _
  rewrite [Seam.Transport.join_matrix oneRealizer.transport Subdivision.sourceRealizer.transport joinedTransport,
    oneInverse, zeroInverse]
  apply Matrix2.ext <;> decide

/-- The original filling's actual map also projects to identity, by its same-word transport law. -/
private theorem fillingIdentity : filling.transport.map.matrix = Matrix2.identity :=
  (congrArg Matrix2.Invertible.matrix fillingMap).trans projectedIdentity

/-- Join the two complete original observations at their genuine intermediate vector without observer replay. -/
private def joinedCoordinates : joinedTransport.Coordinates start start_nonzero :=
  Seam.Transport.joinCoordinates oneRealizer.transport Subdivision.sourceRealizer.transport joinedTransport
    start start_nonzero oneCoordinates zeroCoordinates

/-- The same completed point/refinement tuple serves the actual shared-edge-cancelled boundary. -/
private def boundaryCoordinates : boundaryTransport.Coordinates start start_nonzero := joinedCoordinates

/-- Boundary homotopy adoption keeps the whole original coordinate tuple literally. -/
private theorem completeCoordinates : boundaryCoordinates = joinedCoordinates := rfl

/-- Both saved coordinate controllers derive the same full turn as the genuine two-star filling. -/
private theorem observedTurn : boundaryCoordinates.2.turn = filling.turn := by
  have joined := Seam.Transport.joinCoordinates_turn oneRealizer.transport Subdivision.sourceRealizer.transport
    joinedTransport start start_nonzero oneCoordinates zeroCoordinates
  have before := oneRealizer.build_turn start start_nonzero
  have after := zeroReadings.2.1.trans (Subdivision.sourceRealizer.build_turn
    Subdivision.input Subdivision.input_nonzero)
  exact joined.trans (congrArg₂ Lifted.compose before after)

/-- The independently retained full boundary scanner reads one positive full turn from the actual two stars. -/
private theorem observedFullTurn : boundaryCoordinates.2.turn = Lifted.fullTurn common.positive :=
  observedTurn.trans fullTurn

/-- The same actual observation retains signed winding one although its projected holonomy is identity. -/
private theorem observedWinding : boundaryCoordinates.2.turn.winding = 1 := congrArg Lifted.winding observedFullTurn

/-- The half-open scanner count is one after its genuine included-cut carry is discharged. -/
private theorem observedCrossings : boundaryCoordinates.2.crossings = 1 := by
  have actual := boundaryCoordinates.2.crossings_eq_carry
  rewrite [observedFullTurn] at actual
  change boundaryCoordinates.2.crossings = 1 + Direction.carry common.positive _ Direction.one at actual
  rewrite [Direction.carry_one_right] at actual
  exact actual

/-- The actual identity matrix identifies the two coordinate endpoints without inferring any lift. -/
private theorem endpoint : common.ray (Seam.referenceCorner (owner := Tetrahedron.owner) 0)
    (transform boundaryTransport.map.matrix start) (transform_nonzero boundaryTransport.map start start_nonzero) =
      common.ray (Seam.referenceCorner (owner := Tetrahedron.owner) 0) start start_nonzero :=
  common.ray_congr rfl
    ((congrArg (fun matrix : Matrix2 Rational => transform matrix start) projectedIdentity).trans
      (transform_identity start))
    (transform_nonzero boundaryTransport.map start start_nonzero) start_nonzero

/-- The original raw observation retains four signed axis units, using its actual closed endpoint and cut count. -/
private theorem observedRaw : Basic.chainRaw coordinatePolynomial
    (point (common.ray (Seam.referenceCorner (owner := Tetrahedron.owner) 0) start start_nonzero))
      boundaryCoordinates.2.points = 4 := by
  have actual := boundaryCoordinates.2.raw_eq
  have phases := congrArg (fun direction : Direction (3 : Rational) =>
    Purelib.Geometry.Rational.Polygon.Turning.vertexQuarterPhase coordinatePolynomial (point direction)) endpoint
  exact actual.trans ((congrArg₂ (fun phase count : Int => phase -
    Purelib.Geometry.Rational.Polygon.Turning.vertexQuarterPhase coordinatePolynomial
      (point (common.ray (Seam.referenceCorner (owner := Tetrahedron.owner) 0) start start_nonzero)) + 4 * count)
      phases observedCrossings).trans (by ring1))

/-- The same admitted boundary keeps a full-turn correction distinct from the zero lifted correction. -/
private theorem nonzeroLift : boundaryCoordinates.2.turn ≠ Lifted.zero common.positive :=
  fun same => Lifted.fullTurn_ne_zero common.positive (observedFullTurn.symm.trans same)

end TestPurelib.Geometry.Tetrahedra.Regular.FilledPair

namespace TestPurelib.Geometry.Tetrahedra.Regular.Transition.PhysicalStrip

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning (Seam)
open Purelib.Geometry.Plane.Metric
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat
open TestPurelib.Topology.Surface
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)

/-- Retain the actual old source-frame inverse once. -/
private def sourceInverse := sourceFrame.map.inverse

/-- Retain the actual old target-frame inverse once. -/
private def targetInverse := targetFrame.map.inverse

/-- Both inverse caches are read from the same original retained frame maps. -/
private theorem inverse_value (face : Fin 4) : (frame face).map.inverse.matrix = ⟨1/8,-1/8,0,1/4⟩ := by
  symm
  apply Matrix2.Invertible.inverse_unique
  rewrite [frame_value]
  decide

/-- The source keeps its already retained two connector-axis endpoints. -/
private def sourceAxes : Point Rational × Point Rational := (firstVector, lastVector)

/-- Read the two missing target-axis endpoints from its original face once. -/
private def targetAxes : Point Rational × Point Rational :=
  ((realization.face targetFace).triangle.rightVectorAt 2,
    (realization.face targetFace).triangle.edgeVectorAt 0)

/-- The target-axis endpoints have their genuine original face-coordinate values. -/
private theorem target_axes_value : targetAxes = (⟨1,-1⟩,⟨1,0⟩) := by
  apply Prod.ext
  · exact ((realization.face targetFace).rightVector_readback 2).trans (by decide)
  · exact ((realization.face targetFace).edgeVector_readback 0).trans (by decide)

/-- Interpolate the same supplied pair of axis endpoints. -/
private def axis (ends : Point Rational × Point Rational) (time : Rational) : Point Rational :=
  ⟨ends.1.x + time * (ends.2.x - ends.1.x), ends.1.y + time * (ends.2.y - ends.1.y)⟩

/-- The retained source-axis interpolation is exactly the old whole connector. -/
private theorem source_axis_original (time : Rational) : axis sourceAxes time = vector time := rfl

/-- Adopt the same source parameter map at its exact retained chart-form index. -/
private def sourceMap := (common.maps.get sourceFace).castSource
  (congrArg Gram.determinant (form_original sourceFace))

/-- Adopt the same target parameter map at its exact retained chart-form index. -/
private def targetMap := (common.maps.get targetFace).castSource
  (congrArg Gram.determinant (form_original targetFace))

/-- The original common parameter maps retain their actual factor four. -/
private theorem factor_value (face : Fin 4) : (common.maps.get face).factor = (4 : Rational) := by
  change ((DependentVector.ofFn mapEntry).get face).factor = 4
  rewrite [DependentVector.ofFn_get]
  rfl

/-- Read the actual moving source frame relative to its retained original first-axis frame. -/
private def sourceMatrix (time : Rational) : Matrix2 Rational :=
  Matrix2.mul (Gram.Frame.coordinateMatrix (charts.get sourceFace).form sourceMap (axis sourceAxes time))
    sourceInverse.matrix

/-- Read the actual target frame with the genuine reflected original-axis parameter. -/
private def targetMatrix (time : Rational) : Matrix2 Rational :=
  Matrix2.mul (Gram.Frame.coordinateMatrix (charts.get targetFace).form targetMap
    (axis targetAxes (7/4-time))) targetInverse.matrix

/-- The source matrices are derived from the actual Gram, factor, axis and inverse caches. -/
private theorem source_matrix_value (time : Rational) : sourceMatrix time =
    ⟨1-(1/2)*(1-time),-3*((1/2)*(1-time)),(1/2)*(1-time),1-(1/2)*(1-time)⟩ := by
  dsimp only [sourceMatrix, sourceInverse, sourceMap, sourceAxes, axis]
  rewrite [vectors_value.1, vectors_value.2,
    show sourceFrame.map.inverse.matrix = _ from inverse_value sourceFace]
  dsimp only [Gram.Frame.coordinateMatrix]
  rewrite [form_value, Pair.ParameterMap.castSource_factor, factor_value,
    show (1/4 : Rational) = 2*(1/8) by decide,
    show (-1/8 : Rational) = -(1/8) by decide]
  calc
    _ = (⟨8*(1/8)-(4*(1/8))*(1-time),-3*((4*(1/8))*(1-time)),
      (4*(1/8))*(1-time),8*(1/8)-(4*(1/8))*(1-time)⟩ : Matrix2 Rational) := by
      apply Matrix2.ext <;> dsimp only [Matrix2.mul] <;> ring1
    _ = _ := by rewrite [show (8 : Rational)*(1/8)=1 by decide, show (4 : Rational)*(1/8)=1/2 by decide]; rfl

/-- The target matrices use the same original Gram data and the explicit reflected parameter. -/
private theorem target_matrix_value (time : Rational) : targetMatrix time =
    ⟨1-(1/2)*(1-(7/4-time)),-3*((1/2)*(1-(7/4-time))),
      (1/2)*(1-(7/4-time)),1-(1/2)*(1-(7/4-time))⟩ := by
  dsimp only [targetMatrix, targetInverse, targetMap]
  rewrite [target_axes_value, show targetFrame.map.inverse.matrix = _ from inverse_value targetFace]
  dsimp only [Gram.Frame.coordinateMatrix, axis]
  rewrite [form_value, Pair.ParameterMap.castSource_factor, factor_value,
    show (1/4 : Rational) = 2*(1/8) by decide,
    show (-1/8 : Rational) = -(1/8) by decide]
  calc
    _ = (⟨8*(1/8)-(4*(1/8))*(1-(7/4-time)),-3*((4*(1/8))*(1-(7/4-time))),
      (4*(1/8))*(1-(7/4-time)),8*(1/8)-(4*(1/8))*(1-(7/4-time))⟩ : Matrix2 Rational) := by
      apply Matrix2.ext <;> dsimp only [Matrix2.mul] <;> ring1
    _ = _ := by rewrite [show (8 : Rational)*(1/8)=1 by decide, show (4 : Rational)*(1/8)=1/2 by decide]; rfl

/-- Retain the original seam map in the same two cached first-axis coordinate frames. -/
private def seamMatrix := Matrix2.mul targetFrame.map.matrix
  (Matrix2.mul (seamBank.map cell false).matrix sourceInverse.matrix)

/-- The nonidentity coordinate seam is derived from the original map and both original frames. -/
private theorem seam_matrix_value : seamMatrix = (⟨1/2,-3/2,1/2,1/2⟩ : Matrix2 Rational) := by
  dsimp only [seamMatrix, sourceInverse]
  rewrite [show targetFrame.map.matrix = _ from frame_value targetFace, seam_value,
    show sourceFrame.map.inverse.matrix = _ from inverse_value sourceFace]
  decide

/-- The genuine reflected target family intertwines the same original nonidentity seam map. -/
private theorem intertwining (time : Rational) :
    Matrix2.mul (targetMatrix (7/4-time)) seamMatrix = Matrix2.mul seamMatrix (sourceMatrix time) := by
  rewrite [source_matrix_value, target_matrix_value, seam_matrix_value]
  rewrite [show (-3/2 : Rational) = -3*(1/2) by decide]
  apply Matrix2.ext <;> dsimp only [Matrix2.mul] <;> ring1

/-- Read the exact paired source edge from the original seam incidence. -/
private def sourceEdge := (realization.face sourceFace).triangle.edgeVectorAt
  (Seam.sourceCorner (surface := Tetrahedron.surface) cell false).position

/-- Read its opposite target edge from the same original seam incidence. -/
private def targetEdge := (realization.face targetFace).triangle.edgeVectorAt
  (Seam.targetCorner (surface := Tetrahedron.surface) cell false).position

/-- Cache the actual paired source edge in the same original source frame once. -/
private def sourceVector := transform sourceFrame.map.matrix sourceEdge

/-- Cache the actual paired target edge in the same original target frame once. -/
private def targetVector := transform targetFrame.map.matrix targetEdge

/-- Both physical vectors retain their actual original incidence and chart coordinates. -/
private theorem vector_values : sourceVector = (⟨8,0⟩ : Point Rational) ∧ targetVector = ⟨-4,-4⟩ := by
  constructor
  · dsimp only [sourceVector, sourceEdge]
    rewrite [show sourceFrame.map.matrix = _ from frame_value sourceFace,
      (realization.face sourceFace).edgeVector_readback]
    decide
  · dsimp only [targetVector, targetEdge]
    rewrite [show targetFrame.map.matrix = _ from frame_value targetFace,
      (realization.face targetFace).edgeVector_readback]
    decide

/-- The same retained edge pair has the genuine opposite seam relation in canonical coordinates. -/
private theorem vector_incidence : targetVector =
    Purelib.Geometry.Plane.Point.Vector.opposite (transform seamMatrix sourceVector) := by
  rewrite [vector_values.1, vector_values.2, seam_matrix_value]
  decide

/-- The actual last-quarter occurrence retains its original axis-time endpoints. -/
private def box : Purelib.Geometry.Rational.Box := ⟨0,1,3/4,1,by decide,by decide⟩

/-- The selected source occurrence is the true restriction of the original whole axis connector. -/
private theorem restricted_axis (time : Rational) :
    axis sourceAxes (box.yLower + time*(box.yUpper-box.yLower)) = vector (3/4+time*(1/4)) := by
  change vector (3/4+time*(1-3/4)) = _
  rewrite [show (1-3/4 : Rational) = 1/4 by decide]
  rfl

/-- The actual reflected axis-time parameter exchanges the same retained occurrence endpoints. -/
private theorem reflection_endpoints :
    (7/4-box.yLower : Rational) = box.yUpper ∧ 7/4-box.yUpper = box.yLower := by decide

/-- Source moving-frame coefficients are materialized once from the same old seam phase. -/
private def sourceDelta : Sparse Rational 2 :=
  Sparse.ofDense 1 (⟨[-phase.im,phase.im]⟩ : DensePolynomial Rational)

/-- Target coefficients retain the genuine reflected original-axis parameter. -/
private def targetDelta : Sparse Rational 2 :=
  Sparse.ofDense 1 (⟨[phase.im,phase.im*(1-7/4)]⟩ : DensePolynomial Rational)

/-- Build the four polynomial entries of a parameter-three coordinate-frame rotation from its retained coefficient. -/
private def tables (delta : Sparse Rational 2) : Matrix2 (Sparse Rational 2) :=
  let diagonal := Sparse.sub (Sparse.constant 1) delta
  ⟨diagonal,Sparse.mul (Sparse.constant (-3)) delta,delta,diagonal⟩

/-- The source coefficient table reads its actual retained Gram-frame displacement. -/
private theorem source_tables_value (point : Canonical) :
    Matrix2.map (fun table : Sparse Rational 2 => table.eval (Point.environment ⟨point.re,point.im⟩))
      (tables sourceDelta) = sourceMatrix point.im := by
  rewrite [source_matrix_value]
  apply Matrix2.ext
  all_goals
    dsimp only [Matrix2.map,tables,sourceDelta]
    repeat first
      | rewrite [Sparse.eval_sub]
      | rewrite [Sparse.eval_mul]
      | rewrite [Sparse.eval_constant]
      | rewrite [Sparse.ofDense_eval]
    rewrite [Point.environment_one,phase_value]
    simp only [-eq_self,-iff_self,DensePolynomial.eval,DensePolynomial.evalCoeffs,List.foldl_cons,List.foldl_nil]
    ring1

/-- The target coefficient table reads the same actual reflected Gram-frame displacement. -/
private theorem target_tables_value (point : Canonical) :
    Matrix2.map (fun table : Sparse Rational 2 => table.eval (Point.environment ⟨point.re,point.im⟩))
      (tables targetDelta) = targetMatrix point.im := by
  rewrite [target_matrix_value]
  apply Matrix2.ext
  all_goals
    dsimp only [Matrix2.map,tables,targetDelta]
    repeat first
      | rewrite [Sparse.eval_sub]
      | rewrite [Sparse.eval_mul]
      | rewrite [Sparse.eval_constant]
      | rewrite [Sparse.ofDense_eval]
    rewrite [Point.environment_one,phase_value]
    simp only [-eq_self,-iff_self,DensePolynomial.eval,DensePolynomial.evalCoeffs,List.foldl_cons,List.foldl_nil]
    ring1

/-- Materialize only the missing constant polynomial view of a retained physical vector. -/
private def constantVector (value : Point Rational) : Point (Sparse Rational 2) :=
  ⟨Sparse.constant value.x,Sparse.constant value.y⟩

/-- Retain the original source vector while constructing its two missing physical interpolation polynomials once. -/
private def sourceCoordinates := Grid.Matrix.coefficients (tables sourceDelta) (constantVector sourceVector)

/-- Retain the original target vector while constructing its distinct physical interpolation polynomials once. -/
private def targetCoordinates := Grid.Matrix.coefficients (tables targetDelta) (constantVector targetVector)

/-- The same source tables are the actual whole polynomial realization of the moving-frame strip. -/
private theorem source_original : Grid.Matrix.Strip.Realization sourceMatrix sourceVector sourceCoordinates := by
  intro point
  have actual := Grid.Matrix.coefficients_value (tables sourceDelta) (constantVector sourceVector) point
  have vector : (⟨((constantVector sourceVector).x).eval (Point.environment ⟨point.re,point.im⟩),
      ((constantVector sourceVector).y).eval (Point.environment ⟨point.re,point.im⟩)⟩ : Point Rational) =
      sourceVector := by
    apply Point.ext <;> exact Sparse.eval_constant _ _
  exact actual.trans (congrArg₂ (fun matrix input => transform (Matrix2.identityInterpolation matrix point.re) input)
    (source_tables_value point) vector)

/-- The target realization retains its own vector, frame family and true reflected parameter. -/
private theorem target_original : Grid.Matrix.Strip.Realization targetMatrix targetVector targetCoordinates := by
  intro point
  have actual := Grid.Matrix.coefficients_value (tables targetDelta) (constantVector targetVector) point
  have vector : (⟨((constantVector targetVector).x).eval (Point.environment ⟨point.re,point.im⟩),
      ((constantVector targetVector).y).eval (Point.environment ⟨point.re,point.im⟩)⟩ : Point Rational) =
      targetVector := by
    apply Point.ext <;> exact Sparse.eval_constant _ _
  exact actual.trans (congrArg₂ (fun matrix input => transform (Matrix2.identityInterpolation matrix point.re) input)
    (target_tables_value point) vector)

/-- The actual parameter-three rotating matrix has its exact squared displacement from the identity. -/
private theorem displacement (time : Rational) :
    ((sourceMatrix time).a-1)^2+(sourceMatrix time).b^2+(sourceMatrix time).c^2+
      ((sourceMatrix time).d-1)^2 = 3*(1-time)^2 := by
  rewrite [source_matrix_value]
  calc
    _ = (12*(1/2 : Rational)^2)*(1-time)^2 := by ring1
    _ = _ := by rewrite [show (12*(1/2 : Rational)^2)=3 by decide]; rfl

/-- The reflected family retains the same true displacement at the reflected original parameter. -/
private theorem target_displacement (time : Rational) :
    ((targetMatrix time).a-1)^2+(targetMatrix time).b^2+(targetMatrix time).c^2+
      ((targetMatrix time).d-1)^2 = 3*(1-(7/4-time))^2 := by
  rewrite [target_matrix_value]
  calc
    _ = (12*(1/2 : Rational)^2)*(1-(7/4-time))^2 := by ring1
    _ = _ := by rewrite [show (12*(1/2 : Rational)^2)=3 by decide]; rfl

/-- Both actual restricted frame families satisfy the genuine whole-box close-frame budget. -/
private theorem budgets (point : Canonical) (inside : box.Contains point) :
    ((sourceMatrix point.im).a-1)^2+(sourceMatrix point.im).b^2+(sourceMatrix point.im).c^2+
      ((sourceMatrix point.im).d-1)^2 ≤ 3/16 ∧
    ((targetMatrix point.im).a-1)^2+(targetMatrix point.im).b^2+(targetMatrix point.im).c^2+
      ((targetMatrix point.im).d-1)^2 ≤ 3/16 := by
  have lower : (3/4 : Rational) ≤ point.im := inside.2.2.1
  have upper : point.im ≤ (1 : Rational) := inside.2.2.2
  have firstNonnegative := Arithmetic.sub_nonneg_direct upper
  have firstBound : 1-point.im ≤ (1/4 : Rational) :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by decide)
  have reflected : 1-(7/4-point.im) = point.im-3/4 := by
    calc _ = point.im+(1-7/4) := by ring1
         _ = _ := by rewrite [show (1-7/4 : Rational) = -(3/4) by decide]; ring1
  have reflectedNonnegative : 0 ≤ 1-(7/4-point.im) :=
    (Arithmetic.sub_nonneg_direct lower).trans_eq reflected.symm
  have reflectedBound : 1-(7/4-point.im) ≤ (1/4 : Rational) :=
    reflected.trans_le ((Arithmetic.sub_le_sub_right_direct upper (3/4)).trans_eq (by decide))
  have firstSquare := Arithmetic.pow_le_pow_direct firstNonnegative firstBound 2
  have lastSquare := Arithmetic.pow_le_pow_direct reflectedNonnegative reflectedBound 2
  rewrite [displacement,target_displacement]
  constructor
  · exact (Arithmetic.mul_le_mul_of_nonneg_left_direct firstSquare (by decide : (0 : Rational) ≤ 3)).trans_eq
      (by decide)
  · exact (Arithmetic.mul_le_mul_of_nonneg_left_direct lastSquare (by decide : (0 : Rational) ≤ 3)).trans_eq
      (by decide)

/-- Retain the genuinely missing squared source-vector floor once. -/
private def sourceFloor : Rational := sourceVector.x^2+sourceVector.y^2

/-- Retain the distinct missing squared target-vector floor once. -/
private def targetFloor : Rational := targetVector.x^2+targetVector.y^2

/-- The actual retained source vector supplies its exact squared floor. -/
private theorem source_floor : sourceFloor = (64 : Rational) := by
  have actual := congrArg (fun vector : Point Rational => vector.x^2+vector.y^2) vector_values.1
  exact actual.trans (show (8 : Rational)^2+0^2=64 by
    rewrite [show (64 : Rational) = Fraction.Cast.fromInt 64 from
      Fraction.Cast.natCast_eq_fromInt 64]
    decide)

/-- The distinct retained target vector supplies its own exact squared floor. -/
private theorem target_floor : targetFloor = (32 : Rational) := by
  have actual := congrArg (fun vector : Point Rational => vector.x^2+vector.y^2) vector_values.2
  exact actual.trans (show (-4 : Rational)^2+(-4)^2=32 by decide)

/-- The source floor is genuinely positive by its original coordinate readback. -/
private theorem source_positive : 0 < sourceFloor :=
  (show (0 : Rational) < 64 from
    Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)).trans_eq source_floor.symm

/-- The target floor is independently positive. -/
private theorem target_positive : 0 < targetFloor :=
  (show (0 : Rational) < 32 from
    Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide)).trans_eq target_floor.symm

/-- The original horizontal interpolation interval begins at the identity. -/
private theorem box_initial : box.xLower = 0 := rfl

/-- The original horizontal interpolation interval ends at the actual moving frame. -/
private theorem box_terminal : box.xUpper ≤ 1 := Basic.le_refl 1

/-- Construct the genuinely missing six-path source leaf and its independent scans once from the actual frame bounds. -/
private def sourceLeaf : {retained : Grid.LeafData (sourceCoordinates 0) (sourceCoordinates 1) box sourceFloor //
    retained.vertices = Grid.vertices box} :=
  Grid.Matrix.Strip.prepare box sourceMatrix sourceVector sourceCoordinates source_original
    sourceFloor rfl source_positive box_initial box_terminal (3/16)
    (fun point inside => (budgets point inside).1) (by decide)

/-- Construct the distinct target leaf once from its same retained geometric vector and reflected matrix family. -/
private def targetLeaf : {retained : Grid.LeafData (targetCoordinates 0) (targetCoordinates 1) box targetFloor //
    retained.vertices = Grid.vertices box} :=
  Grid.Matrix.Strip.prepare box targetMatrix targetVector targetCoordinates target_original
    targetFloor rfl target_positive box_initial box_terminal (3/16)
    (fun point inside => (budgets point inside).2) (by decide)

/-- Adopt the source leaf's completed resolutions at the genuine original quadratic parameter three. -/
private def sourceComparisons : Comparisons sourceLeaf.val.originalPaths (3 : Rational) :=
  DependentVector.ofFn fun index =>
    let saved := sourceLeaf.val.originalComparisons.get index
    Comparison.ofResolution common.positive
      saved.start_eq saved.stop_eq saved.resolution

/-- Adopt the distinct target leaf's completed resolutions without rescanning any original or new path. -/
private def targetComparisons : Comparisons targetLeaf.val.originalPaths (3 : Rational) :=
  DependentVector.ofFn fun index =>
    let saved := targetLeaf.val.originalComparisons.get index
    Comparison.ofResolution common.positive
      saved.start_eq saved.stop_eq saved.resolution

open Purelib.Geometry.Plane.Point.Vector
open Purelib.Geometry.Rational.Plane.Turn

/-- The two independent physical side paths remain in their original newly constructed leaf banks. -/
private def sourcePhysical := path sourceLeaf.val.originalPaths (.boundary ⟨3,by decide⟩)

/-- The target physical side retains its own independently scanned original leaf occurrence. -/
private def targetPhysical := path targetLeaf.val.originalPaths (.boundary ⟨3,by decide⟩)

/-- Retain the genuine source physical-side comparison at parameter three. -/
private def sourcePhysicalComparison := comparison sourceComparisons (.boundary ⟨3,by decide⟩)

/-- Retain the distinct target physical-side comparison without constructing another scan. -/
private def targetPhysicalComparison := comparison targetComparisons (.boundary ⟨3,by decide⟩)

/-- The same source physical side reads the actual restricted original moving-frame action at every parameter. -/
private theorem source_physical_value (time : Rational) : Path.value sourcePhysical (3 : Rational) time =
    let actual := transform (sourceMatrix (box.yLower+time*(box.yUpper-box.yLower))) sourceVector
    (⟨actual.x,actual.y⟩ : Pair Rational 3) := by
  have original := Grid.Matrix.Strip.physical_value source_original sourceLeaf.val sourceLeaf.property rfl time
  apply Pair.ext
  · exact congrArg (fun value : Pair Rational 1 => value.re) original
  · exact congrArg (fun value : Pair Rational 1 => value.im) original

/-- The target physical side reads its actual reflected original moving-frame action throughout the same occurrence. -/
private theorem target_physical_value (time : Rational) : Path.value targetPhysical (3 : Rational) time =
    let actual := transform (targetMatrix (box.yLower+time*(box.yUpper-box.yLower))) targetVector
    (⟨actual.x,actual.y⟩ : Pair Rational 3) := by
  have original := Grid.Matrix.Strip.physical_value target_original targetLeaf.val targetLeaf.property rfl time
  apply Pair.ext
  · exact congrArg (fun value : Pair Rational 1 => value.re) original
  · exact congrArg (fun value : Pair Rational 1 => value.im) original

/-- The original nonidentity canonical seam matrix acts by exactly the same cached quadratic phase. -/
private theorem seam_action (value : Point Rational) :
    (⟨(transform seamMatrix value).x,(transform seamMatrix value).y⟩ : Pair Rational 3) =
      phase * (⟨value.x,value.y⟩ : Pair Rational 3) := by
  rewrite [seam_matrix_value,phase_value,show (-3/2 : Rational) = -3*(1/2) by decide]
  apply Pair.ext <;> dsimp only [transform,Pair.mul_re,Pair.mul_im] <;> ring1

/-- The actual reflection carries both retained physical interval parameters, including their endpoints. -/
private theorem physical_reflection (time : Rational) :
    box.yLower+(1-time)*(box.yUpper-box.yLower) =
      7/4-(box.yLower+time*(box.yUpper-box.yLower)) := by
  change 3/4+(1-time)*(1-3/4) = 7/4-(3/4+time*(1-3/4))
  calc
    _ = (2*(3/4)+(1-3/4))-(3/4+time*(1-3/4)) := by ring1
    _ = _ := by rewrite [show (2*(3/4)+(1-3/4) : Rational)=7/4 by decide]; rfl

/-- The actual two moving-frame actions retain their genuine reversed opposite-seam incidence. -/
private theorem action_incidence (time : Rational) :
    transform (targetMatrix time) targetVector =
      opposite (transform seamMatrix (transform (sourceMatrix (7/4-time)) sourceVector)) := by
  have matrices := intertwining (7/4-time)
  have reflection : (7/4-(7/4-time) : Rational) = time := by ring1
  rewrite [reflection] at matrices
  rewrite [vector_incidence,transform_opposite,←transform_mul,matrices,transform_mul]
  rfl

/-- The same canonical transition matrix reads the retained original quadratic phase. -/
private theorem seam_phase_matrix : seamMatrix =
    (⟨phase.re,-3*phase.im,phase.im,phase.re⟩ : Matrix2 Rational) := by
  rewrite [seam_matrix_value,phase_value]
  decide

/-- The actual bank phase remains nonzero independently of the physical scans. -/
private theorem seam_phase_nonzero : phase ≠ (0 : Pair Rational 3) :=
  seamBank.framePhase_nonzero cell false sourceFrame targetFrame

/-- The same genuine moving-frame relation is read at the actual target parameter. -/
private theorem target_intertwining (time : Rational) :
    Matrix2.mul (targetMatrix time) seamMatrix = Matrix2.mul seamMatrix (sourceMatrix (7/4-time)) := by
  have original := intertwining (7/4-time)
  rewrite [show (7/4-(7/4-time) : Rational) = time by ring1] at original
  exact original

/-- The two new physical paths are related at every parameter by the same old negative phase and true reversal.

Both path banks and their independent original comparisons remain retained.
The reflected moving-frame identity and the actual paired edge incidence
supply this relation; no endpoint or winding equality is an input.
-/
private theorem physical_multiple (time : Rational) :
    Path.value targetPhysical (3 : Rational) time =
      (-phase) * Path.value sourcePhysical (3 : Rational) (1-time) := by
  exact Grid.Matrix.Strip.physical_multiple_of_transition source_original target_original
    sourceLeaf.val targetLeaf.val sourceLeaf.property targetLeaf.property rfl rfl
    seamMatrix phase seam_phase_matrix (7/4) reflection_endpoints.1 reflection_endpoints.2
    target_intertwining vector_incidence time

/-- Both actual physical paths retain the same unit scan interval as their original leaf occurrences. -/
private theorem physical_intervals :
    sourcePhysicalComparison.interval.lower = 0 ∧ sourcePhysicalComparison.interval.upper = 1 ∧
      targetPhysicalComparison.interval.lower = 0 ∧ targetPhysicalComparison.interval.upper = 1 := by
  have source := sourceLeaf.val.law.2.1 (.boundary ⟨3,by decide⟩)
  have target := targetLeaf.val.law.2.1 (.boundary ⟨3,by decide⟩)
  exact ⟨sourcePhysicalComparison.start_eq.trans source.1,
    sourcePhysicalComparison.stop_eq.trans source.2,targetPhysicalComparison.start_eq.trans target.1,
    targetPhysicalComparison.stop_eq.trans target.2⟩

/-- Every actual source-axis point is nonzero in its same original chart. -/
private theorem source_axis_nonzero (time : Rational) : axis sourceAxes time ≠ ⟨0,0⟩ := by
  intro zero
  have coordinate : (axis sourceAxes time).x = 1 := by
    dsimp only [axis,sourceAxes]
    rewrite [vectors_value.1,vectors_value.2]
    ring1
  exact (show (1 : Rational) ≠ 0 by decide) (coordinate.symm.trans (congrArg Point.x zero))

/-- Every reflected target-axis point is nonzero in its original target chart. -/
private theorem target_axis_nonzero (time : Rational) : axis targetAxes (7/4-time) ≠ ⟨0,0⟩ := by
  intro zero
  have coordinate : (axis targetAxes (7/4-time)).x = 1 := by
    rewrite [target_axes_value]
    dsimp only [axis]
    ring1
  exact (show (1 : Rational) ≠ 0 by decide) (coordinate.symm.trans (congrArg Point.x zero))

/-- The actual source matrix family is the coordinate quotient of genuine metric frames at those same original axes.

The frame witness uses the retained chart's positivity and common parameter
map. It is mathematical evidence only; the executable strip consumes its
already materialized matrix tables and retained old inverse.
-/
private theorem source_frame (time : Rational) :
    ∃ actual : Gram.Frame (charts.get sourceFace).form sourceMap (axis sourceAxes time),
      sourceMatrix time = Matrix2.mul actual.map.matrix sourceInverse.matrix := by
  have factor : 0 < sourceMap.factor := by
    dsimp only [sourceMap]
    rewrite [Pair.ParameterMap.castSource_factor]
    exact common.factor_positive sourceFace
  let actual := Gram.Frame.ofAxis (charts.get sourceFace).positive sourceMap factor
    (axis sourceAxes time) (source_axis_nonzero time)
  exact ⟨actual,congrArg (fun matrix => Matrix2.mul matrix sourceInverse.matrix) actual.map_eq.symm⟩

/-- The reflected target family likewise retains genuine local metric frames and the original target inverse. -/
private theorem target_frame (time : Rational) :
    ∃ actual : Gram.Frame (charts.get targetFace).form targetMap (axis targetAxes (7/4-time)),
      targetMatrix time = Matrix2.mul actual.map.matrix targetInverse.matrix := by
  have factor : 0 < targetMap.factor := by
    dsimp only [targetMap]
    rewrite [Pair.ParameterMap.castSource_factor]
    exact common.factor_positive targetFace
  let actual := Gram.Frame.ofAxis (charts.get targetFace).positive targetMap factor
    (axis targetAxes (7/4-time)) (target_axis_nonzero time)
  exact ⟨actual,congrArg (fun matrix => Matrix2.mul matrix targetInverse.matrix) actual.map_eq.symm⟩

/-- Both independently scanned physical occurrences retain their inverse full turn and exact cut/raw corrections.

The original negative seam phase and actual whole reflected-path relation
supply the comparison. Both completed scan counts remain explicit, including
the source inverse-turn cut; no zero winding or endpoint-identity premise
is used.
-/
private theorem physical_readings :
    targetPhysicalComparison.traversal.turn = sourcePhysicalComparison.traversal.turn.inverse ∧
      targetPhysicalComparison.traversal.crossings+sourcePhysicalComparison.traversal.crossings =
        Direction.branchCarry targetPhysicalComparison.traversal.initial.direction
          targetPhysicalComparison.traversal.terminal.direction+
        Direction.branchCarry sourcePhysicalComparison.traversal.initial.direction
          sourcePhysicalComparison.traversal.terminal.direction-
        Direction.branchCarry sourcePhysicalComparison.traversal.turn.direction Direction.one ∧
      targetPhysical.doubledWinding = -sourcePhysical.doubledWinding-
        (Sign.Jump.signJump 1
          (targetPhysical.imagPart.eval targetPhysicalComparison.interval.lower*
            ((-phase).im*sourcePhysical.imagPart.eval sourcePhysicalComparison.interval.upper)) : Int)+
        Sign.Jump.signJump 1
          (targetPhysical.imagPart.eval targetPhysicalComparison.interval.upper*
            ((-phase).im*sourcePhysical.imagPart.eval sourcePhysicalComparison.interval.lower)) := by
  exact Grid.Matrix.Strip.physical_readings_of_transition source_original target_original
    sourceLeaf.val targetLeaf.val sourceLeaf.property targetLeaf.property rfl rfl
    sourcePhysicalComparison targetPhysicalComparison seamMatrix phase seam_phase_nonzero seam_phase_matrix
    (7/4) reflection_endpoints.1 reflection_endpoints.2 target_intertwining vector_incidence

end TestPurelib.Geometry.Tetrahedra.Regular.Transition.PhysicalStrip

namespace TestPurelib.Geometry.Tetrahedra.Regular.Transition.PhysicalStrip.Partition

open Purelib.Algebra.Quadratic (Pair)

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric
open Purelib.Data.Vector (DependentVector)
open Purelib.Data renaming Vector → VectorData
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- The three missing close-strip reference axes retain their original whole-path times. -/
private def bases : VectorData Rational 3 := .cons 0 (.cons (1/4) (.cons (3/4) .nil))

/-- The three missing source frames are prepared once at those same original axis occurrences. -/
private def sourceFrames : DependentVector (fun index : Fin 3 =>
    Gram.Frame (charts.get sourceFace).form sourceMap (axis sourceAxes (bases index))) :=
  let chart := charts.get sourceFace
  let change := sourceMap
  let factor : 0 < change.factor := by
    dsimp only [change,sourceMap]
    rewrite [Pair.ParameterMap.castSource_factor]
    exact common.factor_positive sourceFace
  DependentVector.ofFn fun index =>
    Gram.Frame.ofAxis chart.positive change factor (axis sourceAxes (bases index))
      (source_axis_nonzero (bases index))

/-- The three target frames retain their distinct original chart and parameter-map parents. -/
private def targetFrames : DependentVector (fun index : Fin 3 =>
    Gram.Frame (charts.get targetFace).form targetMap (axis targetAxes (bases index))) :=
  let chart := charts.get targetFace
  let change := targetMap
  let factor : 0 < change.factor := by
    dsimp only [change,targetMap]
    rewrite [Pair.ParameterMap.castSource_factor]
    exact common.factor_positive targetFace
  DependentVector.ofFn fun index =>
    let nonzero : axis targetAxes (bases index) ≠ ⟨0,0⟩ := by
      have actual := target_axis_nonzero (7/4-bases index)
      rewrite [show (7/4-(7/4-bases index) : Rational) = bases index by ring1] at actual
      exact actual
    Gram.Frame.ofAxis chart.positive change factor (axis targetAxes (bases index)) nonzero

/-- Cache the genuinely missing source-frame inverses once, outside all polynomial/path producers. -/
private def sourceInverses : DependentVector (fun _ : Fin 3 => Matrix2.Invertible Rational) :=
  DependentVector.ofFn fun index => (sourceFrames.get index).map.inverse

/-- Cache each distinct target-frame inverse once. -/
private def targetInverses : DependentVector (fun _ : Fin 3 => Matrix2.Invertible Rational) :=
  DependentVector.ofFn fun index => (targetFrames.get index).map.inverse

/-- The source base frames read their original cached Gram, factor and axis coordinates. -/
private theorem source_frame_value (index : Fin 3) : (sourceFrames.get index).map.matrix =
    (⟨4+4*bases index,-4+8*bases index,4-4*bases index,4⟩ : Matrix2 Rational) := by
  rewrite [(sourceFrames.get index).map_eq]
  dsimp only [Gram.Frame.coordinateMatrix,sourceMap,sourceAxes,axis]
  rewrite [form_value,vectors_value.1,vectors_value.2,
    Pair.ParameterMap.castSource_factor,factor_value]
  apply Matrix2.ext <;> ring1

/-- The target base frames retain the same true coordinate values from their own original chart. -/
private theorem target_frame_value (index : Fin 3) : (targetFrames.get index).map.matrix =
    (⟨4+4*bases index,-4+8*bases index,4-4*bases index,4⟩ : Matrix2 Rational) := by
  rewrite [(targetFrames.get index).map_eq,target_axes_value]
  dsimp only [Gram.Frame.coordinateMatrix,targetMap,axis]
  rewrite [form_value,Pair.ParameterMap.castSource_factor,factor_value]
  apply Matrix2.ext <;> ring1

/-- Closed coefficient readbacks specify the actual three computed inverse caches. -/
private abbrev inverseCoordinates (index : Fin 3) : Matrix2 Rational :=
  (VectorData.cons (⟨1/8,1/8,-1/8,1/8⟩ : Matrix2 Rational)
    (.cons ⟨2/13,1/13,-3/26,5/26⟩ (.cons ⟨2/13,-1/13,-1/26,7/26⟩ .nil))) index

/-- The three displayed inverse values are derived by exact multiplication of the actual original base matrices. -/
private theorem inverse_coefficients : ∀ index : Fin 3,
    Matrix2.mul (⟨4+4*bases index,-4+8*bases index,4-4*bases index,4⟩ : Matrix2 Rational)
      (inverseCoordinates index) = Matrix2.identity := by decide

/-- Source inverse readback consumes the same completed original invertible frame cache. -/
private theorem source_inverse_value (index : Fin 3) :
    (sourceInverses.get index).matrix = inverseCoordinates index := by
  dsimp only [sourceInverses]
  rewrite [DependentVector.ofFn_get]
  symm
  apply Matrix2.Invertible.inverse_unique
  rewrite [source_frame_value]
  exact inverse_coefficients index

/-- Target inverse readback is independently tied to its own retained original frame. -/
private theorem target_inverse_value (index : Fin 3) :
    (targetInverses.get index).matrix = inverseCoordinates index := by
  dsimp only [targetInverses]
  rewrite [DependentVector.ofFn_get]
  symm
  apply Matrix2.Invertible.inverse_unique
  rewrite [target_frame_value]
  exact inverse_coefficients index

/-- The source raw frame family retains the whole original axis connector. -/
private def sourceRaw (time : Rational) :=
  Gram.Frame.coordinateMatrix (charts.get sourceFace).form sourceMap (axis sourceAxes time)

/-- The target raw frame family retains its distinct original chart and whole axis connector. -/
private def targetRaw (time : Rational) :=
  Gram.Frame.coordinateMatrix (charts.get targetFace).form targetMap (axis targetAxes time)

/-- Cache the true source-axis formal first variation once from its same old endpoints. -/
private def sourceJet := Gram.Frame.coordinateMatrix (charts.get sourceFace).form sourceMap
  (⟨sourceAxes.2.x-sourceAxes.1.x,sourceAxes.2.y-sourceAxes.1.y⟩ : Point Rational)

/-- Cache the target-axis formal first variation from its own retained endpoints. -/
private def targetJet := Gram.Frame.coordinateMatrix (charts.get targetFace).form targetMap
  (⟨targetAxes.2.x-targetAxes.1.x,targetAxes.2.y-targetAxes.1.y⟩ : Point Rational)

/-- The source frame first jet is derived from the original Gram, common factor and endpoint variation. -/
private theorem source_jet_value : sourceJet = (⟨4,8,-4,0⟩ : Matrix2 Rational) := by
  dsimp only [sourceJet,Gram.Frame.coordinateMatrix,sourceMap,sourceAxes]
  rewrite [form_value,vectors_value.1,vectors_value.2,
    Pair.ParameterMap.castSource_factor,factor_value]
  decide

/-- The target first jet is independently read from its own original chart and rays. -/
private theorem target_jet_value : targetJet = (⟨4,8,-4,0⟩ : Matrix2 Rational) := by
  dsimp only [targetJet,Gram.Frame.coordinateMatrix,targetMap]
  rewrite [form_value,target_axes_value,
    Pair.ParameterMap.castSource_factor,factor_value]
  decide

/-- The actual source family has the derived affine first-jet law at every original base time. -/
private theorem source_raw_affine (base time : Rational) : sourceRaw time =
    Matrix2.add (sourceRaw base) (Matrix2.scalarScale (time-base) sourceJet) := by
  apply Matrix2.ext <;>
    dsimp only [sourceRaw,sourceJet,Gram.Frame.coordinateMatrix,axis,Matrix2.add,Matrix2.scalarScale] <;> ring1

/-- The target family has the same exact first-jet law on its original chart. -/
private theorem target_raw_affine (base time : Rational) : targetRaw time =
    Matrix2.add (targetRaw base) (Matrix2.scalarScale (time-base) targetJet) := by
  apply Matrix2.ext <;>
    dsimp only [targetRaw,targetJet,Gram.Frame.coordinateMatrix,axis,Matrix2.add,Matrix2.scalarScale] <;> ring1

/-- Cache only the missing source variation coefficients in each actual reanchored frame. -/
private def sourceCoefficients : DependentVector (fun _ : Fin 3 => Matrix2 Rational) :=
  DependentVector.ofFn fun index => Matrix2.mul sourceJet (sourceInverses.get index).matrix

/-- Cache each independent target variation coefficient once. -/
private def targetCoefficients : DependentVector (fun _ : Fin 3 => Matrix2 Rational) :=
  DependentVector.ofFn fun index => Matrix2.mul targetJet (targetInverses.get index).matrix

/-- The reanchored source matrices use the same actual moving frames and their completed inverse caches. -/
private def sourceMatrices (index : Fin 3) (time : Rational) :=
  Matrix2.mul (sourceRaw time) (sourceInverses.get index).matrix

/-- The target matrices retain the reflected original occurrence at each true quarter interval. -/
private def targetMatrices (index : Fin 3) (origin time : Rational) :=
  Matrix2.mul (targetRaw (origin-time)) (targetInverses.get index).matrix

/-- Source inverse adoption preserves its complete same retained invertible value. -/
private theorem source_inverse_original (index : Fin 3) :
    sourceInverses.get index = (sourceFrames.get index).map.inverse := by
  dsimp only [sourceInverses]
  exact DependentVector.ofFn_get _ index

/-- Target inverse adoption preserves its complete original invertible value. -/
private theorem target_inverse_original (index : Fin 3) :
    targetInverses.get index = (targetFrames.get index).map.inverse := by
  dsimp only [targetInverses]
  exact DependentVector.ofFn_get _ index

/-- The same reanchored source family is identity plus its genuine cached linear variation. -/
private theorem source_affine (index : Fin 3) (time : Rational) : sourceMatrices index time =
    Matrix2.add Matrix2.identity (Matrix2.scalarScale (time-bases index) (sourceCoefficients.get index)) := by
  have base : sourceRaw (bases index) = (sourceFrames.get index).map.matrix :=
    (sourceFrames.get index).map_eq.symm
  have inverse := (sourceFrames.get index).map.mul_inverse_matrix
  change Matrix2.mul (sourceFrames.get index).map.matrix (sourceFrames.get index).map.inverse.matrix = _ at inverse
  dsimp only [sourceMatrices,sourceCoefficients]
  rewrite [DependentVector.ofFn_get,source_raw_affine (bases index) time,Matrix2.add_mul,
    base,source_inverse_original,inverse]
  apply congrArg (Matrix2.add Matrix2.identity)
  apply Matrix2.ext <;> dsimp only [Matrix2.mul,Matrix2.scalarScale] <;> ring1

/-- The reflected target family retains the exact corresponding cached linear variation. -/
private theorem target_affine (index : Fin 3) (origin time : Rational) : targetMatrices index origin time =
    Matrix2.add Matrix2.identity (Matrix2.scalarScale (origin-time-bases index) (targetCoefficients.get index)) := by
  have base : targetRaw (bases index) = (targetFrames.get index).map.matrix :=
    (targetFrames.get index).map_eq.symm
  have inverse := (targetFrames.get index).map.mul_inverse_matrix
  change Matrix2.mul (targetFrames.get index).map.matrix (targetFrames.get index).map.inverse.matrix = _ at inverse
  dsimp only [targetMatrices,targetCoefficients]
  rewrite [DependentVector.ofFn_get,target_raw_affine (bases index) (origin-time),Matrix2.add_mul,
    base,target_inverse_original,inverse]
  apply congrArg (Matrix2.add Matrix2.identity)
  apply Matrix2.ext <;> dsimp only [Matrix2.mul,Matrix2.scalarScale] <;> ring1

/-- The common close-strip budget is an exact rational computed from the real reanchored coefficient values. -/
private def budget : Rational := Purelib.Data.Rat.Fraction.Cast.fromInt 42 /
  Purelib.Data.Rat.Fraction.Cast.fromInt 169

/-- Every actual retained reanchoring coefficient satisfies the genuine squared matrix-variation bound. -/
private theorem coefficient_bound : ∀ index : Fin 3,
    let actual := Matrix2.mul (⟨4,8,-4,0⟩ : Matrix2 Rational) (inverseCoordinates index)
    actual.a^2+actual.b^2+actual.c^2+actual.d^2 ≤ 16*budget := by decide

/-- The derived budget is strictly below the original close-strip threshold. -/
private theorem budget_small : budget < (1/4 : Rational) := by decide

/-- The source squared-displacement bound consumes the actual original inverse and first-jet caches. -/
private theorem source_coefficient_bound (index : Fin 3) :
    (sourceCoefficients.get index).a^2+(sourceCoefficients.get index).b^2+
      (sourceCoefficients.get index).c^2+(sourceCoefficients.get index).d^2 ≤ 16*budget := by
  dsimp only [sourceCoefficients]
  rewrite [DependentVector.ofFn_get,source_jet_value,source_inverse_value]
  exact coefficient_bound index

/-- The target coefficient bound is derived from its distinct original inverse and formal first jet. -/
private theorem target_coefficient_bound (index : Fin 3) :
    (targetCoefficients.get index).a^2+(targetCoefficients.get index).b^2+
      (targetCoefficients.get index).c^2+(targetCoefficients.get index).d^2 ≤ 16*budget := by
  dsimp only [targetCoefficients]
  rewrite [DependentVector.ofFn_get,target_jet_value,target_inverse_value]
  exact coefficient_bound index

open Purelib.Geometry.Rational
open Purelib.Data.Gaussian.Basic (Canonical)

/-- The three remaining actual quarter occurrences retain their original increasing parameter intervals. -/
private def boxes : VectorData Box 3 :=
  .cons ⟨0,1,0,1/4,by decide,by decide⟩
    (.cons ⟨0,1,1/4,1/2,by decide,by decide⟩ (.cons ⟨0,1,1/2,3/4,by decide,by decide⟩ .nil))

/-- Each reanchoring time is a true endpoint of its same original quarter occurrence. -/
private theorem base_endpoint : ∀ index : Fin 3,
    bases index = (boxes index).yLower ∨ bases index = (boxes index).yUpper := by decide

/-- All three original parameter intervals have their genuine quarter width. -/
private theorem widths : ∀ index : Fin 3,
    (boxes index).yUpper-(boxes index).yLower = (1/4 : Rational) := by decide

/-- The same original endpoint incidence bounds each parameter displacement from its actual cached frame base. -/
private theorem distance_bound (index : Fin 3) (point : Canonical) (inside : (boxes index).Contains point) :
    (point.im-bases index)^2 ≤ (1/4 : Rational)^2 := by
  rcases base_endpoint index with first | last
  · rewrite [first]
    have positive := Arithmetic.sub_nonneg_direct inside.2.2.1
    have bounded := Arithmetic.sub_le_sub_right_direct inside.2.2.2 (boxes index).yLower
    rewrite [widths index] at bounded
    exact Arithmetic.pow_le_pow_direct positive bounded 2
  · rewrite [last]
    have positive := Arithmetic.sub_nonneg_direct inside.2.2.2
    have bounded := Arithmetic.sub_le_sub_left_direct inside.2.2.1 (boxes index).yUpper
    rewrite [widths index] at bounded
    have actual := Arithmetic.pow_le_pow_direct positive bounded 2
    have opposite : (point.im-(boxes index).yUpper)^2 = ((boxes index).yUpper-point.im)^2 := by ring1
    exact opposite.trans_le actual

/-- The original quarter interval endpoints are the actual reflection origin once per retained occurrence. -/
private def origins : DependentVector (fun _ : Fin 3 => Rational) :=
  DependentVector.ofFn fun index => (boxes index).yLower+(boxes index).yUpper

/-- Reflection inside each actual quarter interval retains the same whole-box domain. -/
private theorem reflected_inside (index : Fin 3) (point : Canonical) (inside : (boxes index).Contains point) :
    (boxes index).Contains (⟨point.re,origins.get index-point.im⟩ : Canonical) := by
  have original : origins.get index = (boxes index).yLower+(boxes index).yUpper := by
    dsimp only [origins]
    exact DependentVector.ofFn_get _ index
  refine ⟨inside.1,inside.2.1,?_,?_⟩
  · have actual := Arithmetic.add_le_add_direct (Basic.le_refl (boxes index).yLower)
      (Arithmetic.sub_nonneg_direct inside.2.2.2)
    exact (show (boxes index).yLower = (boxes index).yLower+0 by ring1).trans_le
      (actual.trans_eq (by rewrite [original]; ring1))
  · have actual := Arithmetic.sub_le_sub_left_direct inside.2.2.1
      ((boxes index).yLower+(boxes index).yUpper)
    exact (show origins.get index-point.im = (boxes index).yLower+(boxes index).yUpper-point.im by
      rewrite [original]; rfl).trans_le (actual.trans_eq (by ring1))

/-- Source displacement is its actual cached squared first variation times the squared parameter change. -/
private theorem source_displacement (index : Fin 3) (time : Rational) :
    ((sourceMatrices index time).a-1)^2+(sourceMatrices index time).b^2+
      (sourceMatrices index time).c^2+((sourceMatrices index time).d-1)^2 =
    (time-bases index)^2*((sourceCoefficients.get index).a^2+(sourceCoefficients.get index).b^2+
      (sourceCoefficients.get index).c^2+(sourceCoefficients.get index).d^2) := by
  rewrite [source_affine]
  dsimp only [Matrix2.add,Matrix2.scalarScale,Matrix2.identity]
  ring1

/-- The target reflected displacement retains its own actual cached first-variation coefficient. -/
private theorem target_displacement (index : Fin 3) (time : Rational) :
    ((targetMatrices index (origins.get index) time).a-1)^2+
      (targetMatrices index (origins.get index) time).b^2+
      (targetMatrices index (origins.get index) time).c^2+
      ((targetMatrices index (origins.get index) time).d-1)^2 =
    (origins.get index-time-bases index)^2*
      ((targetCoefficients.get index).a^2+(targetCoefficients.get index).b^2+
        (targetCoefficients.get index).c^2+(targetCoefficients.get index).d^2) := by
  rewrite [target_affine]
  dsimp only [Matrix2.add,Matrix2.scalarScale,Matrix2.identity]
  ring1

/-- Both genuine original matrix families satisfy the strict close-strip budget on every retained quarter occurrence. -/
private theorem matrix_budgets (index : Fin 3) (point : Canonical) (inside : (boxes index).Contains point) :
    ((sourceMatrices index point.im).a-1)^2+(sourceMatrices index point.im).b^2+
      (sourceMatrices index point.im).c^2+((sourceMatrices index point.im).d-1)^2 ≤ budget ∧
    ((targetMatrices index (origins.get index) point.im).a-1)^2+
      (targetMatrices index (origins.get index) point.im).b^2+
      (targetMatrices index (origins.get index) point.im).c^2+
      ((targetMatrices index (origins.get index) point.im).d-1)^2 ≤ budget := by
  have sourceSize := distance_bound index point inside
  have targetSize := distance_bound index _ (reflected_inside index point inside)
  have nonnegative (matrix : Matrix2 Rational) : 0 ≤ matrix.a^2+matrix.b^2+matrix.c^2+matrix.d^2 := by
    have actual := Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct matrix.a) (Arithmetic.sq_nonneg_direct matrix.b))
        (Arithmetic.sq_nonneg_direct matrix.c)) (Arithmetic.sq_nonneg_direct matrix.d)
    exact (show (0 : Rational) = 0+0+0+0 by ring1).trans_le actual
  have sourceNonnegative := nonnegative (sourceCoefficients.get index)
  have targetNonnegative := nonnegative (targetCoefficients.get index)
  have payment : (1/4 : Rational)^2*(16*budget) = budget := by
    calc _ = (16*(1/4 : Rational)^2)*budget := by ring1
         _ = _ := by rewrite [show (16*(1/4 : Rational)^2)=1 by decide]; ring1
  rewrite [source_displacement,target_displacement]
  constructor
  · exact (Arithmetic.mul_le_mul_direct sourceSize (source_coefficient_bound index)
      sourceNonnegative (Arithmetic.sq_nonneg_direct _)).trans_eq payment
  · exact (Arithmetic.mul_le_mul_direct targetSize (target_coefficient_bound index)
      targetNonnegative (Arithmetic.sq_nonneg_direct _)).trans_eq payment

open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling

/-- Cache the physical source reference vector in each genuinely missing original base frame once. -/
private def sourceVectors : DependentVector (fun _ : Fin 3 => Point Rational) :=
  DependentVector.ofFn fun index => transform (sourceFrames.get index).map.matrix sourceEdge

/-- Cache the opposite-edge target reference vectors from their own original frame parents. -/
private def targetVectors : DependentVector (fun _ : Fin 3 => Point Rational) :=
  DependentVector.ofFn fun index => transform (targetFrames.get index).map.matrix targetEdge

/-- The source reference vectors have their exact original incident-edge coordinate values. -/
private theorem source_vector_value (index : Fin 3) : sourceVectors.get index =
    (⟨4+4*bases index,4-4*bases index⟩ : Point Rational) := by
  dsimp only [sourceVectors]
  rewrite [DependentVector.ofFn_get,source_frame_value]
  have edge : sourceEdge = (⟨1,0⟩ : Point Rational) := by
    dsimp only [sourceEdge]
    exact ((realization.face sourceFace).edgeVector_readback _).trans (by decide)
  rewrite [edge]
  apply Point.ext <;> dsimp only [transform] <;> ring1

/-- Each target reference vector retains its actual same-seam opposite edge. -/
private theorem target_vector_value (index : Fin 3) : targetVectors.get index =
    (⟨4-8*bases index,-4⟩ : Point Rational) := by
  dsimp only [targetVectors]
  rewrite [DependentVector.ofFn_get,target_frame_value]
  have edge : targetEdge = (⟨0,-1⟩ : Point Rational) := by
    dsimp only [targetEdge]
    exact ((realization.face targetFace).edgeVector_readback _).trans (by decide)
  rewrite [edge]
  apply Point.ext <;> dsimp only [transform] <;> ring1

/-- Retain the genuinely missing squared source floors outside every leaf-producing function. -/
private def sourceFloors : DependentVector (fun _ : Fin 3 => Rational) :=
  let vectors := sourceVectors
  DependentVector.ofFn fun index => (vectors.get index).x^2+(vectors.get index).y^2

/-- Retain each independent target squared floor once. -/
private def targetFloors : DependentVector (fun _ : Fin 3 => Rational) :=
  let vectors := targetVectors
  DependentVector.ofFn fun index => (vectors.get index).x^2+(vectors.get index).y^2

/-- Source floor readback preserves the same saved reference-vector operand. -/
private theorem source_floor_original (index : Fin 3) : sourceFloors.get index =
    (sourceVectors.get index).x^2+(sourceVectors.get index).y^2 := by
  dsimp only [sourceFloors]
  exact DependentVector.ofFn_get _ index

/-- Target floor readback preserves its distinct saved geometric vector. -/
private theorem target_floor_original (index : Fin 3) : targetFloors.get index =
    (targetVectors.get index).x^2+(targetVectors.get index).y^2 := by
  dsimp only [targetFloors]
  exact DependentVector.ofFn_get _ index

/-- All actual source reference vectors have positive squared floors. -/
private theorem source_floor_positive (index : Fin 3) : 0 < sourceFloors.get index := by
  rewrite [source_floor_original,source_vector_value]
  have actual : ∀ index : Fin 3, (0 : Rational) <
      (4+4*bases index)^2+(4-4*bases index)^2 := by decide
  exact actual index

/-- All actual target reference vectors independently have positive squared floors. -/
private theorem target_floor_positive (index : Fin 3) : 0 < targetFloors.get index := by
  rewrite [target_floor_original,target_vector_value]
  have actual : ∀ index : Fin 3, (0 : Rational) < (4-8*bases index)^2+(-4)^2 := by decide
  exact actual index

/-- Cache the three source parameter-displacement polynomials from their true original base times. -/
private def sourceOffsets : DependentVector (fun _ : Fin 3 => Sparse Rational 2) :=
  DependentVector.ofFn fun index => Sparse.ofDense 1 (⟨[1,-bases index]⟩ : DensePolynomial Rational)

/-- Cache the three genuinely reflected target parameter-displacement polynomials once. -/
private def targetOffsets : DependentVector (fun _ : Fin 3 => Sparse Rational 2) :=
  let origin := origins
  DependentVector.ofFn fun index =>
    Sparse.ofDense 1 (⟨[-1,origin.get index-bases index]⟩ : DensePolynomial Rational)

/-- The source displacement polynomial reads its actual original parameter difference. -/
private theorem source_offset_value (index : Fin 3) (point : Canonical) :
    (sourceOffsets.get index).eval (Point.environment ⟨point.re,point.im⟩) = point.im-bases index := by
  dsimp only [sourceOffsets]
  rewrite [DependentVector.ofFn_get,Sparse.ofDense_eval,Point.environment_one]
  simp only [-eq_self,-iff_self,DensePolynomial.eval,DensePolynomial.evalCoeffs,List.foldl_cons,List.foldl_nil]
  ring1

/-- The target polynomial retains the genuine reflected occurrence and actual original base. -/
private theorem target_offset_value (index : Fin 3) (point : Canonical) :
    (targetOffsets.get index).eval (Point.environment ⟨point.re,point.im⟩) =
      origins.get index-point.im-bases index := by
  dsimp only [targetOffsets]
  rewrite [DependentVector.ofFn_get,Sparse.ofDense_eval,Point.environment_one]
  simp only [-eq_self,-iff_self,DensePolynomial.eval,DensePolynomial.evalCoeffs,List.foldl_cons,List.foldl_nil]
  ring1

/-- Materialize the missing identity-plus-variation polynomial view of the same cached matrix coefficients. -/
private def matrixTables (coefficient : Matrix2 Rational) (offset : Sparse Rational 2) :
    Matrix2 (Sparse Rational 2) :=
  ⟨Sparse.add (Sparse.constant 1) (Sparse.mul offset (Sparse.constant coefficient.a)),
    Sparse.mul offset (Sparse.constant coefficient.b),Sparse.mul offset (Sparse.constant coefficient.c),
    Sparse.add (Sparse.constant 1) (Sparse.mul offset (Sparse.constant coefficient.d))⟩

/-- The polynomial view reads exactly the supplied cached identity-plus-variation matrix. -/
private theorem matrix_tables_value (coefficient : Matrix2 Rational) (offset : Sparse Rational 2)
    (point : Canonical) :
    Matrix2.map (fun table : Sparse Rational 2 => table.eval (Point.environment ⟨point.re,point.im⟩))
      (matrixTables coefficient offset) = Matrix2.add Matrix2.identity
        (Matrix2.scalarScale (offset.eval (Point.environment ⟨point.re,point.im⟩)) coefficient) := by
  apply Matrix2.ext
  all_goals
    dsimp only [matrixTables,Matrix2.map,Matrix2.add,Matrix2.identity,Matrix2.scalarScale]
    repeat first
      | rewrite [Sparse.eval_add]
      | rewrite [Sparse.eval_mul]
      | rewrite [Sparse.eval_constant]
    ring1

/-- Retain the three missing source matrix banks with their saved coefficient and displacement parents. -/
private def sourceTables : DependentVector (fun _ : Fin 3 => Matrix2 (Sparse Rational 2)) :=
  let coefficients := sourceCoefficients
  let offsets := sourceOffsets
  DependentVector.ofFn fun index => matrixTables (coefficients.get index) (offsets.get index)

/-- Retain each distinct target matrix bank from its own cached geometric coefficient and reflected displacement. -/
private def targetTables : DependentVector (fun _ : Fin 3 => Matrix2 (Sparse Rational 2)) :=
  let coefficients := targetCoefficients
  let offsets := targetOffsets
  DependentVector.ofFn fun index => matrixTables (coefficients.get index) (offsets.get index)

/-- The cached source tables realize the same original reanchored frame family at every parameter. -/
private theorem source_tables_value (index : Fin 3) (point : Canonical) :
    Matrix2.map (fun table : Sparse Rational 2 => table.eval (Point.environment ⟨point.re,point.im⟩))
      (sourceTables.get index) = sourceMatrices index point.im := by
  dsimp only [sourceTables]
  rewrite [DependentVector.ofFn_get,matrix_tables_value,source_offset_value]
  exact (source_affine index point.im).symm

/-- The target tables realize their own same retained reflected frame family. -/
private theorem target_tables_value (index : Fin 3) (point : Canonical) :
    Matrix2.map (fun table : Sparse Rational 2 => table.eval (Point.environment ⟨point.re,point.im⟩))
      (targetTables.get index) = targetMatrices index (origins.get index) point.im := by
  dsimp only [targetTables]
  rewrite [DependentVector.ofFn_get,matrix_tables_value,target_offset_value]
  exact (target_affine index (origins.get index) point.im).symm

/-- Construct only the missing source interpolation-coordinate banks from their same saved matrices and vectors. -/
private def sourceCoordinates : DependentVector (fun _ : Fin 3 => VectorData (Sparse Rational 2) 2) :=
  let tables := sourceTables
  let vectors := sourceVectors
  DependentVector.ofFn fun index => Grid.Matrix.coefficients (tables.get index) (constantVector (vectors.get index))

/-- Construct the independent target interpolation-coordinate banks once from their retained original parents. -/
private def targetCoordinates : DependentVector (fun _ : Fin 3 => VectorData (Sparse Rational 2) 2) :=
  let tables := targetTables
  let vectors := targetVectors
  DependentVector.ofFn fun index => Grid.Matrix.coefficients (tables.get index) (constantVector (vectors.get index))

/-- The source coordinate bank realizes its actual frame family and paired edge vector on the whole box. -/
private theorem source_original (index : Fin 3) :
    Grid.Matrix.Strip.Realization (sourceMatrices index) (sourceVectors.get index) (sourceCoordinates.get index) := by
  intro point
  dsimp only [sourceCoordinates]
  rewrite [DependentVector.ofFn_get]
  have actual := Grid.Matrix.coefficients_value (sourceTables.get index) (constantVector (sourceVectors.get index))
    point
  have vector : (⟨((constantVector (sourceVectors.get index)).x).eval (Point.environment ⟨point.re,point.im⟩),
      ((constantVector (sourceVectors.get index)).y).eval (Point.environment ⟨point.re,point.im⟩)⟩ : Point Rational) =
      sourceVectors.get index := by
    apply Point.ext <;> exact Sparse.eval_constant _ _
  exact actual.trans (congrArg₂ (fun matrix input => transform (Matrix2.identityInterpolation matrix point.re) input)
    (source_tables_value index point) vector)

/-- The target coordinate bank retains its true reflected parameter, original frame and independent vector cache. -/
private theorem target_original (index : Fin 3) :
    Grid.Matrix.Strip.Realization (targetMatrices index (origins.get index)) (targetVectors.get index)
      (targetCoordinates.get index) := by
  intro point
  dsimp only [targetCoordinates]
  rewrite [DependentVector.ofFn_get]
  have actual := Grid.Matrix.coefficients_value (targetTables.get index) (constantVector (targetVectors.get index))
    point
  have vector : (⟨((constantVector (targetVectors.get index)).x).eval (Point.environment ⟨point.re,point.im⟩),
      ((constantVector (targetVectors.get index)).y).eval (Point.environment ⟨point.re,point.im⟩)⟩ : Point Rational) =
      targetVectors.get index := by
    apply Point.ext <;> exact Sparse.eval_constant _ _
  exact actual.trans (congrArg₂ (fun matrix input => transform (Matrix2.identityInterpolation matrix point.re) input)
    (target_tables_value index point) vector)

open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)

/-- Each retained original box begins at the actual identity interpolation coordinate. -/
private theorem box_initial : ∀ index : Fin 3, (boxes index).xLower = 0 := by decide

/-- Each retained original box reaches its true physical-side frame coordinate. -/
private theorem box_terminal : ∀ index : Fin 3, (boxes index).xUpper = 1 := by decide

/-- The missing source leaf type retains the exact coordinate, interval and cached physical-vector floor parents. -/
private abbrev SourceLeaf (index : Fin 3) :=
  {retained : Grid.LeafData ((sourceCoordinates.get index) 0) ((sourceCoordinates.get index) 1)
    (boxes index) (sourceFloors.get index) // retained.vertices = Grid.vertices (boxes index)}

/-- The target leaf type keeps its independent coordinate bank and physical vector on the same true occurrence. -/
private abbrev TargetLeaf (index : Fin 3) :=
  {retained : Grid.LeafData ((targetCoordinates.get index) 0) ((targetCoordinates.get index) 1)
    (boxes index) (targetFloors.get index) // retained.vertices = Grid.vertices (boxes index)}

/-- Construct the three genuinely missing source six-path leaves once from the actual close-frame geometry. -/
private def sourceLeaves : DependentVector SourceLeaf :=
  let coordinates := sourceCoordinates
  let vectors := sourceVectors
  let floors := sourceFloors
  DependentVector.ofFn fun index => Grid.Matrix.Strip.prepare (boxes index) (sourceMatrices index)
    (vectors.get index) (coordinates.get index) (source_original index) (floors.get index)
    (source_floor_original index) (source_floor_positive index) (box_initial index)
    ((box_terminal index).trans_le (Basic.le_refl 1)) budget
    (fun point inside => (matrix_budgets index point inside).1) budget_small

/-- Construct the three distinct target leaves once, retaining their genuine reflected-axis matrix parents. -/
private def targetLeaves : DependentVector TargetLeaf :=
  let coordinates := targetCoordinates
  let vectors := targetVectors
  let floors := targetFloors
  DependentVector.ofFn fun index => Grid.Matrix.Strip.prepare (boxes index)
    (targetMatrices index (origins.get index)) (vectors.get index) (coordinates.get index)
    (target_original index) (floors.get index) (target_floor_original index) (target_floor_positive index)
    (box_initial index) ((box_terminal index).trans_le (Basic.le_refl 1)) budget
    (fun point inside => (matrix_budgets index point inside).2) budget_small

/-- Adopt the same completed source leaf resolutions at the genuine retained common parameter three. -/
private def sourceComparisons : DependentVector (fun index : Fin 3 =>
    Comparisons (sourceLeaves.get index).val.originalPaths (3 : Rational)) :=
  let leaves := sourceLeaves
  DependentVector.ofFn fun index =>
    let leaf := leaves.get index
    DependentVector.ofFn fun slot =>
      let saved := leaf.val.originalComparisons.get slot
      Comparison.ofResolution common.positive saved.start_eq saved.stop_eq saved.resolution

/-- Adopt each distinct target resolution without replaying a path, grid or scanner factory. -/
private def targetComparisons : DependentVector (fun index : Fin 3 =>
    Comparisons (targetLeaves.get index).val.originalPaths (3 : Rational)) :=
  let leaves := targetLeaves
  DependentVector.ofFn fun index =>
    let leaf := leaves.get index
    DependentVector.ofFn fun slot =>
      let saved := leaf.val.originalComparisons.get slot
      Comparison.ofResolution common.positive saved.start_eq saved.stop_eq saved.resolution

open Purelib.Geometry.Plane.Point.Vector
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Data.Rat

/-- The actual reanchored coordinate-frame conjugations retain the same original canonical seam map. -/
private theorem transition_original (index : Fin 3) :
    Matrix2.mul (targetFrames.get index).map.matrix
      (Matrix2.mul (seamBank.map cell false).matrix (sourceInverses.get index).matrix) = seamMatrix := by
  rewrite [target_frame_value,seam_value,source_inverse_value,seam_matrix_value]
  have actual : ∀ index : Fin 3,
      Matrix2.mul (⟨4+4*bases index,-4+8*bases index,4-4*bases index,4⟩ : Matrix2 Rational)
        (Matrix2.mul (⟨0,-1,1,1⟩ : Matrix2 Rational) (inverseCoordinates index)) = ⟨1/2,-3/2,1/2,1/2⟩ := by decide
  exact actual index

/-- Both retained coefficient banks satisfy the genuine source/target canonical seam intertwining. -/
private theorem coefficient_intertwining (index : Fin 3) :
    Matrix2.mul (targetCoefficients.get index) seamMatrix =
      Matrix2.mul seamMatrix (sourceCoefficients.get index) := by
  dsimp only [sourceCoefficients,targetCoefficients]
  rewrite [DependentVector.ofFn_get,DependentVector.ofFn_get,source_jet_value,target_jet_value,
    source_inverse_value,target_inverse_value,seam_matrix_value]
  have actual : ∀ index : Fin 3,
      Matrix2.mul (Matrix2.mul (⟨4,8,-4,0⟩ : Matrix2 Rational) (inverseCoordinates index))
        (⟨1/2,-3/2,1/2,1/2⟩ : Matrix2 Rational) =
      Matrix2.mul (⟨1/2,-3/2,1/2,1/2⟩ : Matrix2 Rational)
        (Matrix2.mul (⟨4,8,-4,0⟩ : Matrix2 Rational) (inverseCoordinates index)) := by decide
  exact actual index

/-- The whole reanchored matrix families intertwine under their true original interval reflection. -/
private theorem intertwining (index : Fin 3) (time : Rational) :
    Matrix2.mul (targetMatrices index (origins.get index) time) seamMatrix =
      Matrix2.mul seamMatrix (sourceMatrices index (origins.get index-time)) := by
  rewrite [target_affine,source_affine]
  calc
    _ = Matrix2.add seamMatrix (Matrix2.scalarScale (origins.get index-time-bases index)
        (Matrix2.mul (targetCoefficients.get index) seamMatrix)) := by
      apply Matrix2.ext <;> dsimp only [Matrix2.add,Matrix2.mul,Matrix2.scalarScale,Matrix2.identity] <;> ring1
    _ = Matrix2.add seamMatrix (Matrix2.scalarScale (origins.get index-time-bases index)
        (Matrix2.mul seamMatrix (sourceCoefficients.get index))) :=
      congrArg (fun matrix => Matrix2.add seamMatrix
        (Matrix2.scalarScale (origins.get index-time-bases index) matrix)) (coefficient_intertwining index)
    _ = _ := by
      apply Matrix2.ext <;> dsimp only [Matrix2.add,Matrix2.mul,Matrix2.scalarScale,Matrix2.identity] <;> ring1

/-- Every original paired edge retains its genuine opposite-seam incidence in the same actual reanchored frames. -/
private theorem vector_incidence (index : Fin 3) : targetVectors.get index =
    opposite (transform seamMatrix (sourceVectors.get index)) := by
  rewrite [source_vector_value,target_vector_value,seam_matrix_value]
  have actual : ∀ index : Fin 3, (⟨4-8*bases index,-4⟩ : Point Rational) =
    opposite (transform (⟨1/2,-3/2,1/2,1/2⟩ : Matrix2 Rational)
      (⟨4+4*bases index,4-4*bases index⟩ : Point Rational)) := by decide
  exact actual index

/-- The same genuine original quarter endpoints give both signed reflection equalities. -/
private theorem reflection_endpoints (index : Fin 3) :
    origins.get index-(boxes index).yLower = (boxes index).yUpper ∧
      origins.get index-(boxes index).yUpper = (boxes index).yLower := by
  dsimp only [origins]
  rewrite [DependentVector.ofFn_get]
  constructor <;> ring1

/-- Read each same retained source physical-side path from its original leaf bank. -/
private def sourcePhysical (index : Fin 3) :=
  path (sourceLeaves.get index).val.originalPaths (.boundary ⟨3,by decide⟩)

/-- Read each independent target physical path from its actual reflected leaf occurrence. -/
private def targetPhysical (index : Fin 3) :=
  path (targetLeaves.get index).val.originalPaths (.boundary ⟨3,by decide⟩)

/-- Select the same already retained parameter-three source physical comparison. -/
private def sourcePhysicalComparison (index : Fin 3) :=
  comparison (sourceComparisons.get index) (.boundary ⟨3,by decide⟩)

/-- Select its independent target counterpart without changing its original scan or interval. -/
private def targetPhysicalComparison (index : Fin 3) :=
  comparison (targetComparisons.get index) (.boundary ⟨3,by decide⟩)

/-- Every missing physical pair has its actual inverse full turn and independently retained cut/raw corrections. -/
private theorem physical_readings (index : Fin 3) :
    (targetPhysicalComparison index).traversal.turn = (sourcePhysicalComparison index).traversal.turn.inverse ∧
      (targetPhysicalComparison index).traversal.crossings+(sourcePhysicalComparison index).traversal.crossings =
        Direction.branchCarry (targetPhysicalComparison index).traversal.initial.direction
          (targetPhysicalComparison index).traversal.terminal.direction+
        Direction.branchCarry (sourcePhysicalComparison index).traversal.initial.direction
          (sourcePhysicalComparison index).traversal.terminal.direction-
        Direction.branchCarry (sourcePhysicalComparison index).traversal.turn.direction Direction.one ∧
      (targetPhysical index).doubledWinding = -(sourcePhysical index).doubledWinding-
        (Sign.Jump.signJump 1 ((targetPhysical index).imagPart.eval (targetPhysicalComparison index).interval.lower*
          ((-phase).im*(sourcePhysical index).imagPart.eval (sourcePhysicalComparison index).interval.upper)) : Int)+
        Sign.Jump.signJump 1 ((targetPhysical index).imagPart.eval (targetPhysicalComparison index).interval.upper*
          ((-phase).im*(sourcePhysical index).imagPart.eval (sourcePhysicalComparison index).interval.lower)) := by
  exact Grid.Matrix.Strip.physical_readings_of_transition (source_original index) (target_original index)
    (sourceLeaves.get index).val (targetLeaves.get index).val (sourceLeaves.get index).property
    (targetLeaves.get index).property (box_terminal index) (box_terminal index)
    (sourcePhysicalComparison index) (targetPhysicalComparison index) seamMatrix phase
    seam_phase_nonzero seam_phase_matrix
    (origins.get index) (reflection_endpoints index).1 (reflection_endpoints index).2
    (intertwining index) (vector_incidence index)

/-- Each same source leaf gives its genuine connector/physical telescope with the complete signed scan residuals. -/
private theorem source_telescope (index : Fin 3) :
    Lifted.compose (comparison (sourceComparisons.get index) (.boundary ⟨2,by decide⟩)).traversal.turn
      (comparison (sourceComparisons.get index) (.boundary ⟨3,by decide⟩)).traversal.turn =
        (comparison (sourceComparisons.get index) (.boundary ⟨0,by decide⟩)).traversal.turn.inverse ∧
      boundaryCrossings (sourceComparisons.get index) = 0 ∧
        Purelib.Algebra.FiniteSum.Fin.sumFin
          (fun side => (path (sourceLeaves.get index).val.originalPaths (.boundary side)).doubledWinding) = 0 :=
  Grid.Matrix.Strip.connector_readings_of_comparisons (source_original index) (sourceLeaves.get index).val
    (sourceLeaves.get index).property (box_initial index) common.positive (sourceComparisons.get index)

/-- The distinct reflected target leaf retains the same full connector telescope and its own signed scan residuals. -/
private theorem target_telescope (index : Fin 3) :
    Lifted.compose (comparison (targetComparisons.get index) (.boundary ⟨2,by decide⟩)).traversal.turn
      (comparison (targetComparisons.get index) (.boundary ⟨3,by decide⟩)).traversal.turn =
        (comparison (targetComparisons.get index) (.boundary ⟨0,by decide⟩)).traversal.turn.inverse ∧
      boundaryCrossings (targetComparisons.get index) = 0 ∧
        Purelib.Algebra.FiniteSum.Fin.sumFin
          (fun side => (path (targetLeaves.get index).val.originalPaths (.boundary side)).doubledWinding) = 0 :=
  Grid.Matrix.Strip.connector_readings_of_comparisons (target_original index) (targetLeaves.get index).val
    (targetLeaves.get index).property (box_initial index) common.positive (targetComparisons.get index)

open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical

/-- Retain the actual four source physical paths in chronological original-axis order. -/
private def sourcePaths : VectorData PolynomialEdge 4 :=
  .cons (sourcePhysical 0) (.cons (sourcePhysical 1) (.cons (sourcePhysical 2)
    (.cons PhysicalStrip.sourcePhysical .nil)))

/-- Retain the distinct target paths at the same four original quarter occurrences. -/
private def targetPaths : VectorData PolynomialEdge 4 :=
  .cons (targetPhysical 0) (.cons (targetPhysical 1) (.cons (targetPhysical 2)
    (.cons PhysicalStrip.targetPhysical .nil)))

/-- The source word adopts all three new scan caches and the same retained final-quarter comparison literally. -/
private def sourceScans : DependentVector (fun index : Fin 4 => Comparison (sourcePaths index) (3 : Rational)) :=
  .cons (sourcePhysicalComparison 0) (.cons (sourcePhysicalComparison 1) (.cons (sourcePhysicalComparison 2)
    (.cons PhysicalStrip.sourcePhysicalComparison .nil)))

/-- The target word adopts its three new comparison caches and the exact previous final-quarter cache. -/
private def targetScans : DependentVector (fun index : Fin 4 => Comparison (targetPaths index) (3 : Rational)) :=
  .cons (targetPhysicalComparison 0) (.cons (targetPhysicalComparison 1) (.cons (targetPhysicalComparison 2)
    (.cons PhysicalStrip.targetPhysicalComparison .nil)))

/-- The actual final source scan is the same complete retained earlier value. -/
private theorem source_last_original : sourceScans.get 3 = PhysicalStrip.sourcePhysicalComparison := rfl

/-- The final target comparison likewise retains its entire old scan and endpoint-normalization tuple. -/
private theorem target_last_original : targetScans.get 3 = PhysicalStrip.targetPhysicalComparison := rfl

/-- The four actual original parameter boxes retain all three missing occurrences and the same previous last quarter. -/
private def wholeBoxes : VectorData Box 4 :=
  .cons (boxes 0) (.cons (boxes 1) (.cons (boxes 2) (.cons PhysicalStrip.box .nil)))

/-- The four retained quarter intervals meet chronologically at their actual original endpoints. -/
private theorem boxes_meet : ∀ index : Fin 3,
    (wholeBoxes index.castSucc).yUpper = (wholeBoxes index.succ).yLower := by decide

/-- The actual first and last quarter endpoints are the original complete axis interval. -/
private theorem boxes_endpoints : (wholeBoxes 0).yLower = 0 ∧ (wholeBoxes 3).yUpper = 1 := by decide

/-- Materialize only the missing whole source-curve endpoint view from the same saved physical vectors. -/
private def sourceWholeEndpoints : Canonical × Canonical :=
  let first := sourceVectors.get 0
  let last := PhysicalStrip.sourceVector
  (⟨first.x,first.y⟩,⟨last.x,last.y⟩)

/-- Retain the reversed whole target-curve endpoints from its same actual old and new physical-vector caches. -/
private def targetWholeEndpoints : Canonical × Canonical :=
  let first := PhysicalStrip.targetVector
  let last := targetVectors.get 0
  (⟨first.x,first.y⟩,⟨last.x,last.y⟩)

/-- Both missing whole endpoint views have their true original chart-coordinate readbacks. -/
private theorem whole_endpoints : sourceWholeEndpoints = ((⟨4,4⟩ : Canonical),⟨8,0⟩) ∧
    targetWholeEndpoints = ((⟨-4,-4⟩ : Canonical),⟨4,-4⟩) := by
  constructor
  · dsimp only [sourceWholeEndpoints]
    rewrite [source_vector_value,PhysicalStrip.vector_values.1]
    decide
  · dsimp only [targetWholeEndpoints]
    rewrite [target_vector_value,PhysicalStrip.vector_values.2]
    decide

/-- Construct the genuinely missing whole physical source curve on the original complete axis interval. -/
private def sourceWholeCurve := Line.segment sourceWholeEndpoints.1 sourceWholeEndpoints.2

/-- Construct its distinct actual reflected target physical curve without altering either old seam connector. -/
private def targetWholeCurve := Line.segment targetWholeEndpoints.1 targetWholeEndpoints.2

/-- Cache only the missing whole source formal derivative and cleared polynomial edge once. -/
private def sourceWholePrepared : Prepared sourceWholeCurve 0 1 := Prepared.ofCurve sourceWholeCurve 0 1

/-- Cache the whole target's own genuine derivative and cleared edge once. -/
private def targetWholePrepared : Prepared targetWholeCurve 0 1 := Prepared.ofCurve targetWholeCurve 0 1

/-- The actual source whole endpoints have nonzero affine determinant. -/
private theorem source_whole_noncollinear : sourceWholeEndpoints.1.re*sourceWholeEndpoints.2.im-
    sourceWholeEndpoints.1.im*sourceWholeEndpoints.2.re ≠ 0 := by
  rewrite [whole_endpoints.1]
  decide

/-- The independent target endpoints have their own genuine nonzero affine determinant. -/
private theorem target_whole_noncollinear : targetWholeEndpoints.1.re*targetWholeEndpoints.2.im-
    targetWholeEndpoints.1.im*targetWholeEndpoints.2.re ≠ 0 := by
  rewrite [whole_endpoints.2]
  decide

/-- Independently scan the genuinely missing whole source physical edge once using its true affine clearance. -/
private def sourceWholeComparison : Comparison sourceWholePrepared.edge (3 : Rational) :=
  Comparison.ofAffine sourceWholePrepared.edge common.positive sourceWholeEndpoints.1 sourceWholeEndpoints.2
    (Line.segment_edge_real _ _ sourceWholePrepared) (Line.segment_edge_imaginary _ _ sourceWholePrepared)
    sourceWholePrepared.edge_start sourceWholePrepared.edge_stop source_whole_noncollinear

/-- Independently retain the distinct whole reflected target scan and its original endpoint normalization caches. -/
private def targetWholeComparison : Comparison targetWholePrepared.edge (3 : Rational) :=
  Comparison.ofAffine targetWholePrepared.edge common.positive targetWholeEndpoints.1 targetWholeEndpoints.2
    (Line.segment_edge_real _ _ targetWholePrepared) (Line.segment_edge_imaginary _ _ targetWholePrepared)
    targetWholePrepared.edge_start targetWholePrepared.edge_stop target_whole_noncollinear

/-- The actual whole source edge retains its full parameterwise physical-coordinate value. -/
private theorem source_whole_value (time : Rational) : Path.value sourceWholePrepared.edge (3 : Rational) time =
    (⟨4+4*time,4-4*time⟩ : Pair Rational 3) := by
  have actual := sourceWholePrepared.value_eq 3 time
    (Line.segment_defined sourceWholeEndpoints.1 sourceWholeEndpoints.2 time)
  dsimp only [sourceWholeCurve,Prepared.position] at actual
  rewrite [Line.segment_denominator,show (1 : Canonical).normSq = 1 by decide,Pair.scale_one,
    Line.segment_point] at actual
  apply actual.trans
  rewrite [whole_endpoints.1]
  apply Pair.ext <;> ring1

/-- The target whole edge retains its true reflected physical family on the original complete interval. -/
private theorem target_whole_value (time : Rational) : Path.value targetWholePrepared.edge (3 : Rational) time =
    (⟨-4+8*time,-4⟩ : Pair Rational 3) := by
  have actual := targetWholePrepared.value_eq 3 time
    (Line.segment_defined targetWholeEndpoints.1 targetWholeEndpoints.2 time)
  dsimp only [targetWholeCurve,Prepared.position] at actual
  rewrite [Line.segment_denominator,show (1 : Canonical).normSq = 1 by decide,Pair.scale_one,
    Line.segment_point] at actual
  apply actual.trans
  rewrite [whole_endpoints.2]
  apply Pair.ext <;> ring1

/-- The actual source edge coordinate is read from its same original bounded seam incidence. -/
private theorem source_edge_value : sourceEdge = (⟨1,0⟩ : Point Rational) := by
  dsimp only [sourceEdge]
  exact ((realization.face sourceFace).edgeVector_readback _).trans (by decide)

/-- The target edge is its original opposite seam occurrence. -/
private theorem target_edge_value : targetEdge = (⟨0,-1⟩ : Point Rational) := by
  dsimp only [targetEdge]
  exact ((realization.face targetFace).edgeVector_readback _).trans (by decide)

/-- The complete original source frame action is derived from its genuine Gram, axis and formal linear family. -/
private theorem source_raw_value (time : Rational) : transform (sourceRaw time) sourceEdge =
    (⟨4+4*time,4-4*time⟩ : Point Rational) := by
  dsimp only [sourceRaw,Gram.Frame.coordinateMatrix,sourceMap,sourceAxes,axis]
  rewrite [form_value,vectors_value.1,vectors_value.2,
    Pair.ParameterMap.castSource_factor,factor_value,source_edge_value]
  apply Point.ext <;> dsimp only [transform] <;> ring1

/-- The whole target frame action retains its actual original chart and opposite edge at every original axis time. -/
private theorem target_raw_value (time : Rational) : transform (targetRaw time) targetEdge =
    (⟨4-8*time,-4⟩ : Point Rational) := by
  dsimp only [targetRaw,Gram.Frame.coordinateMatrix,targetMap]
  rewrite [form_value,target_axes_value,
    Pair.ParameterMap.castSource_factor,factor_value,target_edge_value]
  apply Point.ext <;> dsimp only [transform,axis] <;> ring1

/-- Each reanchored source action is exactly the same original physical frame action, with its base cache cancelled. -/
private theorem source_action (index : Fin 3) (time : Rational) :
    transform (sourceMatrices index time) (sourceVectors.get index) = transform (sourceRaw time) sourceEdge := by
  dsimp only [sourceMatrices,sourceVectors]
  rewrite [DependentVector.ofFn_get,transform_mul,source_inverse_original,transform_inverse_after]
  rfl

/-- The target reanchoring cancels its own same retained base frame under the true reflected original time. -/
private theorem target_action (index : Fin 3) (time : Rational) :
    transform (targetMatrices index (origins.get index) time) (targetVectors.get index) =
      transform (targetRaw (origins.get index-time)) targetEdge := by
  dsimp only [targetMatrices,targetVectors]
  rewrite [DependentVector.ofFn_get,transform_mul,target_inverse_original,transform_inverse_after]
  rfl

/-- The original final-quarter source frame likewise cancels only its same retained old inverse. -/
private theorem old_source_action (time : Rational) :
    transform (PhysicalStrip.sourceMatrix time) PhysicalStrip.sourceVector = transform (sourceRaw time) sourceEdge := by
  change transform (Matrix2.mul (sourceRaw time) sourceFrame.map.inverse.matrix)
    (transform sourceFrame.map.matrix sourceEdge) = _
  rewrite [transform_mul,transform_inverse_after]
  rfl

/-- The previous target quarter retains its own old inverse and the genuine original reflected time. -/
private theorem old_target_action (time : Rational) :
    transform (PhysicalStrip.targetMatrix time) PhysicalStrip.targetVector =
      transform (targetRaw (7/4-time)) targetEdge := by
  change transform (Matrix2.mul (targetRaw (7/4-time)) targetFrame.map.inverse.matrix)
    (transform targetFrame.map.matrix targetEdge) = _
  rewrite [transform_mul,transform_inverse_after]
  rfl

/-- Every source physical piece is the true original whole-frame family restricted to its own original quarter. -/
private theorem source_piece_value (index : Fin 3) (time : Rational) :
    Path.value (sourcePhysical index) (3 : Rational) time =
      (⟨4+4*((boxes index).yLower+time*((boxes index).yUpper-(boxes index).yLower)),
        4-4*((boxes index).yLower+time*((boxes index).yUpper-(boxes index).yLower))⟩ : Pair Rational 3) := by
  have actual := Grid.Matrix.Strip.physical_value (source_original index) (sourceLeaves.get index).val
    (sourceLeaves.get index).property (box_terminal index) time
  let parameter := (boxes index).yLower+time*((boxes index).yUpper-(boxes index).yLower)
  have geometry := (source_action index parameter).trans (source_raw_value parameter)
  have finished := actual.trans
    (congrArg (fun vector : Point Rational => (⟨vector.x,vector.y⟩ : Pair Rational 1)) geometry)
  apply Pair.ext
  · exact congrArg (fun value : Pair Rational 1 => value.re) finished
  · exact congrArg (fun value : Pair Rational 1 => value.im) finished

/-- Every target physical piece retains its true reflected original axis-family parameter. -/
private theorem target_piece_value (index : Fin 3) (time : Rational) :
    Path.value (targetPhysical index) (3 : Rational) time =
      (⟨4-8*(origins.get index-((boxes index).yLower+time*((boxes index).yUpper-(boxes index).yLower))),
        -4⟩ : Pair Rational 3) := by
  have actual := Grid.Matrix.Strip.physical_value (target_original index) (targetLeaves.get index).val
    (targetLeaves.get index).property (box_terminal index) time
  let parameter := (boxes index).yLower+time*((boxes index).yUpper-(boxes index).yLower)
  have geometry := (target_action index parameter).trans (target_raw_value (origins.get index-parameter))
  have finished := actual.trans
    (congrArg (fun vector : Point Rational => (⟨vector.x,vector.y⟩ : Pair Rational 1)) geometry)
  apply Pair.ext
  · exact congrArg (fun value : Pair Rational 1 => value.re) finished
  · exact congrArg (fun value : Pair Rational 1 => value.im) finished

/-- The retained previous source physical path has its same original last-quarter restriction identity. -/
private theorem source_last_value (time : Rational) :
    Path.value PhysicalStrip.sourcePhysical (3 : Rational) time =
      (⟨4+4*(PhysicalStrip.box.yLower+time*(PhysicalStrip.box.yUpper-PhysicalStrip.box.yLower)),
        4-4*(PhysicalStrip.box.yLower+time*(PhysicalStrip.box.yUpper-PhysicalStrip.box.yLower))⟩ :
          Pair Rational 3) := by
  have actual := PhysicalStrip.source_physical_value time
  let parameter := PhysicalStrip.box.yLower+time*(PhysicalStrip.box.yUpper-PhysicalStrip.box.yLower)
  have geometry := (old_source_action parameter).trans (source_raw_value parameter)
  exact actual.trans (congrArg (fun vector : Point Rational => (⟨vector.x,vector.y⟩ : Pair Rational 3)) geometry)

/-- The same previous target physical path retains the true original reflected last-quarter occurrence. -/
private theorem target_last_value (time : Rational) :
    Path.value PhysicalStrip.targetPhysical (3 : Rational) time =
      (⟨4-8*(7/4-(PhysicalStrip.box.yLower+time*(PhysicalStrip.box.yUpper-PhysicalStrip.box.yLower))),
        -4⟩ : Pair Rational 3) := by
  have actual := PhysicalStrip.target_physical_value time
  let parameter := PhysicalStrip.box.yLower+time*(PhysicalStrip.box.yUpper-PhysicalStrip.box.yLower)
  have geometry := (old_target_action parameter).trans (target_raw_value (7/4-parameter))
  exact actual.trans (congrArg (fun vector : Point Rational => (⟨vector.x,vector.y⟩ : Pair Rational 3)) geometry)

open Purelib.Integration.Partition renaming Interval → EndpointInterval

/-- The original source quarter occurrences are retained in their true chronological order. -/
private def sourceItems : List (Fin 4) := [0,1,2,3]

/-- The target physical word follows the genuine reflected original-axis order. -/
private def targetItems : List (Fin 4) := sourceItems.reverse

/-- The source affine substitutions use the same retained original interval endpoints. -/
private def sourceOrigins (index : Fin 4) : Rational := (wholeBoxes index).yLower

/-- Both physical words use their genuine positive original quarter widths. -/
private def slopes (index : Fin 4) : Rational := (wholeBoxes index).yUpper-(wholeBoxes index).yLower

/-- Target whole-curve parameters follow the original reflected physical axis. -/
private def targetOrigins (index : Fin 4) : Rational := 1-(wholeBoxes index).yUpper

/-- Each source occurrence retains its actual original interval. -/
private def sourceIntervals (index : Fin 4) : EndpointInterval :=
  ⟨(wholeBoxes index).yLower,(wholeBoxes index).yUpper⟩

/-- Each target occurrence retains its actual reflected whole-curve interval. -/
private def targetIntervals (index : Fin 4) : EndpointInterval :=
  ⟨1-(wholeBoxes index).yUpper,1-(wholeBoxes index).yLower⟩

/-- Every retained source physical scan still belongs to its original unit-parameter path. -/
private theorem source_units : ∀ index : Fin 4,
    (sourcePaths index).start = 0 ∧ (sourcePaths index).stop = 1 := by
  have first (index : Fin 3) : (sourcePhysical index).start = 0 ∧ (sourcePhysical index).stop = 1 :=
    (sourceLeaves.get index).val.law.2.1 (.boundary ⟨3,by decide⟩)
  have last : PhysicalStrip.sourcePhysical.start = 0 ∧ PhysicalStrip.sourcePhysical.stop = 1 :=
    PhysicalStrip.sourceLeaf.val.law.2.1 (.boundary ⟨3,by decide⟩)
  exact Fin.cases (first 0) (Fin.cases (first 1) (Fin.cases (first 2) (Fin.cases last (fun index => Fin.elim0 index))))

/-- Every target occurrence keeps its own original unit-parameter scan and endpoints. -/
private theorem target_units : ∀ index : Fin 4,
    (targetPaths index).start = 0 ∧ (targetPaths index).stop = 1 := by
  have first (index : Fin 3) : (targetPhysical index).start = 0 ∧ (targetPhysical index).stop = 1 :=
    (targetLeaves.get index).val.law.2.1 (.boundary ⟨3,by decide⟩)
  have last : PhysicalStrip.targetPhysical.start = 0 ∧ PhysicalStrip.targetPhysical.stop = 1 :=
    PhysicalStrip.targetLeaf.val.law.2.1 (.boundary ⟨3,by decide⟩)
  exact Fin.cases (first 0) (Fin.cases (first 1) (Fin.cases (first 2) (Fin.cases last (fun index => Fin.elim0 index))))

/-- The source word covers the entire original whole interval with its exact four adjacent restrictions. -/
private theorem source_chain : EndpointInterval.Chain sourceWholePrepared.edge.start sourceWholePrepared.edge.stop
    (sourceItems.map sourceIntervals) := by
  rewrite [sourceWholePrepared.edge_start,sourceWholePrepared.edge_stop]
  change EndpointInterval.Chain 0 1 [⟨0,1/4⟩,⟨1/4,1/2⟩,⟨1/2,3/4⟩,⟨3/4,1⟩]
  exact .cons (.cons (.cons (.cons (.nil 1))))

/-- The reflected target word likewise covers its whole interval in the actual opposite occurrence order. -/
private theorem target_chain : EndpointInterval.Chain targetWholePrepared.edge.start targetWholePrepared.edge.stop
    (targetItems.map targetIntervals) := by
  rewrite [targetWholePrepared.edge_start,targetWholePrepared.edge_stop]
  change EndpointInterval.Chain 0 1
    [⟨1-1,1-3/4⟩,⟨1-3/4,1-1/2⟩,⟨1-1/2,1-1/4⟩,⟨1-1/4,1-0⟩]
  have zero : (1 : Rational)-1 = 0 := by decide
  have one : (1 : Rational)-0 = 1 := by decide
  rewrite [zero,one]
  exact .cons (.cons (.cons (.cons (.nil 1))))

/-- All source polynomial coordinates are genuine restrictions of the same whole physical frame curve. -/
private theorem source_restrictions : ∀ index time,
    Path.value (sourcePaths index) (3 : Rational) time =
      Path.value sourceWholePrepared.edge (3 : Rational) (sourceOrigins index+slopes index*time) := by
  have first (index : Fin 3) (time : Rational) :
      Path.value (sourcePhysical index) (3 : Rational) time =
        Path.value sourceWholePrepared.edge (3 : Rational)
          ((boxes index).yLower+((boxes index).yUpper-(boxes index).yLower)*time) := by
    rewrite [source_piece_value,source_whole_value]
    apply Pair.ext <;> ring1
  have last (time : Rational) :
      Path.value PhysicalStrip.sourcePhysical (3 : Rational) time =
        Path.value sourceWholePrepared.edge (3 : Rational)
          (PhysicalStrip.box.yLower+(PhysicalStrip.box.yUpper-PhysicalStrip.box.yLower)*time) := by
    rewrite [source_last_value,source_whole_value]
    apply Pair.ext <;> ring1
  exact Fin.cases (first 0) (Fin.cases (first 1) (Fin.cases (first 2) (Fin.cases last (fun index => Fin.elim0 index))))

/-- The target affine restrictions retain their true reflected original-time relation at every parameter value. -/
private theorem target_restrictions : ∀ index time,
    Path.value (targetPaths index) (3 : Rational) time =
      Path.value targetWholePrepared.edge (3 : Rational) (targetOrigins index+slopes index*time) := by
  have first (index : Fin 3) (time : Rational) :
      Path.value (targetPhysical index) (3 : Rational) time =
        Path.value targetWholePrepared.edge (3 : Rational)
          (1-(boxes index).yUpper+((boxes index).yUpper-(boxes index).yLower)*time) := by
    rewrite [target_piece_value,target_whole_value]
    have origin : origins.get index = (boxes index).yLower+(boxes index).yUpper := by
      dsimp only [origins]
      rewrite [DependentVector.ofFn_get]
      rfl
    rewrite [origin]
    apply Pair.ext <;> ring1
  have last (time : Rational) :
      Path.value PhysicalStrip.targetPhysical (3 : Rational) time =
        Path.value targetWholePrepared.edge (3 : Rational)
          (1-PhysicalStrip.box.yUpper+(PhysicalStrip.box.yUpper-PhysicalStrip.box.yLower)*time) := by
    rewrite [target_last_value,target_whole_value]
    have origin : (7/4 : Rational) = PhysicalStrip.box.yLower+PhysicalStrip.box.yUpper := by decide
    rewrite [origin]
    apply Pair.ext <;> ring1
  exact Fin.cases (first 0) (Fin.cases (first 1) (Fin.cases (first 2) (Fin.cases last (fun index => Fin.elim0 index))))

/-- The same source unit paths retain both true affine endpoint images. -/
private theorem source_endpoints (index : Fin 4) :
    sourceOrigins index+slopes index*(sourcePaths index).start = (sourceIntervals index).start ∧
      sourceOrigins index+slopes index*(sourcePaths index).stop = (sourceIntervals index).finish := by
  rewrite [(source_units index).1,(source_units index).2]
  constructor <;> dsimp only [sourceOrigins,slopes,sourceIntervals] <;> ring1

/-- Each reflected target unit occurrence has its own true whole-interval endpoint images. -/
private theorem target_endpoints (index : Fin 4) :
    targetOrigins index+slopes index*(targetPaths index).start = (targetIntervals index).start ∧
      targetOrigins index+slopes index*(targetPaths index).stop = (targetIntervals index).finish := by
  rewrite [(target_units index).1,(target_units index).2]
  constructor <;> dsimp only [targetOrigins,slopes,targetIntervals] <;> ring1

/-- The actual four source scans reassemble the independently retained whole physical scan's crossing count. -/
private theorem source_crossings :
    (sourceItems.map (fun index => (sourceScans.get index).traversal.crossings)).foldl Int.add 0 =
      sourceWholeComparison.traversal.crossings :=
  sourceWholeComparison.crossings_sum_of_affine_restrictions sourceItems sourcePaths sourceScans.get
    sourceOrigins slopes sourceIntervals source_chain source_restrictions
    (fun index => (source_endpoints index).1) (fun index => (source_endpoints index).2)

/-- The original reflected target word preserves the independently computed whole crossing cache. -/
private theorem target_crossings :
    (targetItems.map (fun index => (targetScans.get index).traversal.crossings)).foldl Int.add 0 =
      targetWholeComparison.traversal.crossings :=
  targetWholeComparison.crossings_sum_of_affine_restrictions targetItems targetPaths targetScans.get
    targetOrigins slopes targetIntervals target_chain target_restrictions
    (fun index => (target_endpoints index).1) (fun index => (target_endpoints index).2)

/-- Genuine whole-path restriction geometry identifies the complete source lift, including cut and winding. -/
private theorem source_turn :
    Lifted.sum common.positive (fun index => (sourceScans.get index).traversal.turn) sourceItems =
      sourceWholeComparison.traversal.turn :=
  sourceWholeComparison.sum_turns_eq_of_affine_restrictions sourceItems sourcePaths sourceScans.get
    sourceOrigins slopes sourceIntervals source_chain source_restrictions
    (fun index => (source_endpoints index).1) (fun index => (source_endpoints index).2)

/-- The opposite chronological target word reassembles its own entire original physical lift. -/
private theorem target_turn :
    Lifted.sum common.positive (fun index => (targetScans.get index).traversal.turn) targetItems =
      targetWholeComparison.traversal.turn :=
  targetWholeComparison.sum_turns_eq_of_affine_restrictions targetItems targetPaths targetScans.get
    targetOrigins slopes targetIntervals target_chain target_restrictions
    (fun index => (target_endpoints index).1) (fun index => (target_endpoints index).2)

/-- Every original paired physical occurrence retains its complete inverse lift from the true seam incidence. -/
private theorem paired_turns : ∀ index : Fin 4,
    (targetScans.get index).traversal.turn = (sourceScans.get index).traversal.turn.inverse := by
  have first (index : Fin 3) := (physical_readings index).1
  have last := PhysicalStrip.physical_readings.1
  exact Fin.cases (first 0) (Fin.cases (first 1) (Fin.cases (first 2)
    (Fin.cases last (fun index => Fin.elim0 index))))

/-- The independent original whole physical scans have inverse full lifts through the genuine four-strip bank.

The source word follows increasing original axis time and the target word
follows decreasing original axis time. Restriction soundness and each
actual seam-paired occurrence establish the entire lift, including its
integer part, without using projected holonomy or a supplied count.
-/
private theorem whole_turns : targetWholeComparison.traversal.turn =
    sourceWholeComparison.traversal.turn.inverse := by
  have reversed := Lifted.sum_reverse common.positive
    (fun index => (targetScans.get index).traversal.turn) sourceItems
  have pairs := Lifted.sum_congr common.positive sourceItems
    (fun index => (targetScans.get index).traversal.turn)
    (fun index => (sourceScans.get index).traversal.turn.inverse) (fun index _ => paired_turns index)
  have inverse := Lifted.inverse_sum common.positive
    (fun index => (sourceScans.get index).traversal.turn) sourceItems
  exact target_turn.symm.trans (reversed.trans (pairs.trans
    (inverse.symm.trans (congrArg Lifted.inverse source_turn))))

/-- Read the same retained four source boundary-turn caches at a supplied actual side occurrence. -/
private def sourceBoundaryTurns (side : Fin 4) : VectorData (Lifted (3 : Rational)) 4 :=
  let retained := sourceComparisons
  let previous := PhysicalStrip.sourceComparisons
  .cons (comparison (retained.get 0) (.boundary side)).traversal.turn
    (.cons (comparison (retained.get 1) (.boundary side)).traversal.turn
      (.cons (comparison (retained.get 2) (.boundary side)).traversal.turn
        (.cons (comparison previous (.boundary side)).traversal.turn .nil)))

/-- Read the target's own original boundary-turn caches without reconstructing any leaf or scan. -/
private def targetBoundaryTurns (side : Fin 4) : VectorData (Lifted (3 : Rational)) 4 :=
  let retained := targetComparisons
  let previous := PhysicalStrip.targetComparisons
  .cons (comparison (retained.get 0) (.boundary side)).traversal.turn
    (.cons (comparison (retained.get 1) (.boundary side)).traversal.turn
      (.cons (comparison (retained.get 2) (.boundary side)).traversal.turn
        (.cons (comparison previous (.boundary side)).traversal.turn .nil)))

/-- All four source leaves retain their genuine connector telescope at the same parameter three. -/
private theorem source_leaf_turns : ∀ index : Fin 4,
    Lifted.compose (sourceBoundaryTurns 2 index) (sourceScans.get index).traversal.turn =
      (sourceBoundaryTurns 0 index).inverse := by
  have first (index : Fin 3) := (source_telescope index).1
  have last := (Grid.Matrix.Strip.connector_readings_of_comparisons PhysicalStrip.source_original
    PhysicalStrip.sourceLeaf.val PhysicalStrip.sourceLeaf.property rfl common.positive
    PhysicalStrip.sourceComparisons).1
  exact Fin.cases (first 0) (Fin.cases (first 1) (Fin.cases (first 2)
    (Fin.cases last (fun index => Fin.elim0 index))))

/-- The target leaves keep their separate same-cache connector telescopes and reflected physical word. -/
private theorem target_leaf_turns : ∀ index : Fin 4,
    Lifted.compose (targetBoundaryTurns 2 index) (targetScans.get index).traversal.turn =
      (targetBoundaryTurns 0 index).inverse := by
  have first (index : Fin 3) := (target_telescope index).1
  have last := (Grid.Matrix.Strip.connector_readings_of_comparisons PhysicalStrip.target_original
    PhysicalStrip.targetLeaf.val PhysicalStrip.targetLeaf.property rfl common.positive
    PhysicalStrip.targetComparisons).1
  exact Fin.cases (first 0) (Fin.cases (first 1) (Fin.cases (first 2)
    (Fin.cases last (fun index => Fin.elim0 index))))

/-- The actual finite source filling telescopes to its independently scanned whole physical lift.

Both ordered endpoint-connector banks remain explicit. Their full turns
come from the original same-leaf filling laws; the physical whole is
identified by genuine affine restrictions, never by endpoint equality.
-/
private theorem source_connector_telescope :
    Lifted.compose (Lifted.sum common.positive (sourceBoundaryTurns 2) sourceItems)
      sourceWholeComparison.traversal.turn =
        (Lifted.sum common.positive (sourceBoundaryTurns 0) sourceItems).inverse := by
  have retained := Lifted.sum_congr common.positive sourceItems
    (fun index => Lifted.compose (sourceBoundaryTurns 2 index) (sourceScans.get index).traversal.turn)
    (fun index => (sourceBoundaryTurns 0 index).inverse) (fun index _ => source_leaf_turns index)
  rewrite [Lifted.sum_compose,source_turn,← Lifted.inverse_sum] at retained
  exact retained

/-- The reflected target filling keeps both original ordered connector folds and its own complete whole lift. -/
private theorem target_connector_telescope :
    Lifted.compose (Lifted.sum common.positive (targetBoundaryTurns 2) targetItems)
      targetWholeComparison.traversal.turn =
        (Lifted.sum common.positive (targetBoundaryTurns 0) targetItems).inverse := by
  have retained := Lifted.sum_congr common.positive targetItems
    (fun index => Lifted.compose (targetBoundaryTurns 2 index) (targetScans.get index).traversal.turn)
    (fun index => (targetBoundaryTurns 0 index).inverse) (fun index _ => target_leaf_turns index)
  rewrite [Lifted.sum_compose,target_turn,← Lifted.inverse_sum] at retained
  exact retained

/-- The same prior source leaf's complete signed crossing and raw factor-four residuals are retained. -/
private theorem source_last_residuals : boundaryCrossings PhysicalStrip.sourceComparisons = 0 ∧
    Purelib.Algebra.FiniteSum.Fin.sumFin
      (fun side => (path PhysicalStrip.sourceLeaf.val.originalPaths (.boundary side)).doubledWinding) = 0 :=
  (Grid.Matrix.Strip.connector_readings_of_comparisons PhysicalStrip.source_original
    PhysicalStrip.sourceLeaf.val PhysicalStrip.sourceLeaf.property rfl common.positive
    PhysicalStrip.sourceComparisons).2

/-- The previous target leaf keeps its independently derived signed crossing and raw boundary residuals. -/
private theorem target_last_residuals : boundaryCrossings PhysicalStrip.targetComparisons = 0 ∧
    Purelib.Algebra.FiniteSum.Fin.sumFin
      (fun side => (path PhysicalStrip.targetLeaf.val.originalPaths (.boundary side)).doubledWinding) = 0 :=
  (Grid.Matrix.Strip.connector_readings_of_comparisons PhysicalStrip.target_original
    PhysicalStrip.targetLeaf.val PhysicalStrip.targetLeaf.property rfl common.positive
    PhysicalStrip.targetComparisons).2

/-- The complete physical curves retain the actual nonidentity seam phase and reflected original parameter. -/
private theorem whole_physical_multiple (time : Rational) :
    Path.value targetWholePrepared.edge (3 : Rational) time =
      (-phase)*Path.value sourceWholePrepared.edge (3 : Rational) (1-time) := by
  rewrite [target_whole_value,source_whole_value,phase_value]
  have realFormula (half time : Rational) :
      (-half)*(4+4*(1-time))-3*(-half)*(4-4*(1-time)) = -(8*half)+(16*half)*time := by ring1
  have imaginaryFormula (half time : Rational) :
      (-half)*(4-4*(1-time))+(-half)*(4+4*(1-time)) = -(8*half) := by ring1
  apply Pair.ext
  · dsimp only [Pair.mul_re,Pair.neg_re,Pair.neg_im]
    have actual := realFormula (1/2) time
    rewrite [show 8*(1/2 : Rational) = 4 by decide,show 16*(1/2 : Rational) = 8 by decide] at actual
    exact actual.symm
  · dsimp only [Pair.mul_im,Pair.neg_re,Pair.neg_im]
    have actual := imaginaryFormula (1/2) time
    rewrite [show 8*(1/2 : Rational) = 4 by decide] at actual
    exact actual.symm

/-- Both independent whole physical scans keep their true original complete-interval endpoints. -/
private theorem whole_scan_endpoints :
    sourceWholeComparison.interval.lower = 0 ∧ sourceWholeComparison.interval.upper = 1 ∧
      targetWholeComparison.interval.lower = 0 ∧ targetWholeComparison.interval.upper = 1 :=
  ⟨sourceWholeComparison.start_eq.trans sourceWholePrepared.edge_start,
    sourceWholeComparison.stop_eq.trans sourceWholePrepared.edge_stop,
    targetWholeComparison.start_eq.trans targetWholePrepared.edge_start,
    targetWholeComparison.stop_eq.trans targetWholePrepared.edge_stop⟩

/-- The same independently scanned whole physical curves retain all endpoint cut and raw normalization corrections.

The full geometric phase product supplies the original reflected
similarity theorem. Its integer relation includes both actual endpoint
branch carries and the inverse-source carry; the raw reading retains
both signed endpoint jumps and is independent of the leaf-count sums.
-/
private theorem whole_readings :
    targetWholeComparison.traversal.turn = sourceWholeComparison.traversal.turn.inverse ∧
      targetWholeComparison.traversal.crossings+sourceWholeComparison.traversal.crossings =
        Direction.branchCarry targetWholeComparison.traversal.initial.direction
          targetWholeComparison.traversal.terminal.direction+
        Direction.branchCarry sourceWholeComparison.traversal.initial.direction
          sourceWholeComparison.traversal.terminal.direction-
        Direction.branchCarry sourceWholeComparison.traversal.turn.direction Direction.one ∧
      targetWholePrepared.edge.doubledWinding = -sourceWholePrepared.edge.doubledWinding-
        (Sign.Jump.signJump 1
          (targetWholePrepared.edge.imagPart.eval targetWholeComparison.interval.lower*
            ((-phase).im*sourceWholePrepared.edge.imagPart.eval sourceWholeComparison.interval.upper)) : Int)+
        Sign.Jump.signJump 1
          (targetWholePrepared.edge.imagPart.eval targetWholeComparison.interval.upper*
            ((-phase).im*sourceWholePrepared.edge.imagPart.eval sourceWholeComparison.interval.lower)) := by
  have proper : targetWholeComparison.interval.lower < targetWholeComparison.interval.upper := by
    rewrite [whole_scan_endpoints.2.2.1,whole_scan_endpoints.2.2.2]
    decide
  have initial : (1 : Rational)-targetWholeComparison.interval.lower =
      sourceWholeComparison.interval.upper := by
    rewrite [whole_scan_endpoints.2.2.1,whole_scan_endpoints.2.1]
    decide
  have terminal : (1 : Rational)-targetWholeComparison.interval.upper =
      sourceWholeComparison.interval.lower := by
    rewrite [whole_scan_endpoints.2.2.2,whole_scan_endpoints.1]
    decide
  have nonzero : -phase ≠ (0 : Pair Rational 3) := by rewrite [phase_value]; decide
  exact sourceWholeComparison.reflected_similarity_readings targetWholeComparison proper 1 initial terminal
    (-phase) nonzero (fun _ => 1) (fun _ _ => by decide)
    (fun time _ => (whole_physical_multiple time).trans (Pair.scale_one _).symm)

/-- The same old coordinate frame is transported only in erased metric indices, retaining its complete saved value. -/
private theorem source_coordinate_frame :
    ∃ actual : Gram.Frame (charts.get sourceFace).form sourceMap (⟨1,0⟩ : Point Rational),
      actual.map = sourceFrame.map ∧ HEq actual sourceFrame := by
  have adopt {first last : Gram Rational} (same : first = last)
      (change : Pair.ParameterMap Rational first.determinant (3 : Rational))
      (saved : Gram.Frame first change (⟨1,0⟩ : Point Rational)) :
      ∃ actual : Gram.Frame last (change.castSource (congrArg Gram.determinant same)) (⟨1,0⟩ : Point Rational),
        actual.map = saved.map ∧ HEq actual saved := by
    cases same
    exact ⟨saved,rfl,HEq.rfl⟩
  exact adopt (form_original sourceFace) (common.maps.get sourceFace) sourceFrame

/-- The actual complete moving-frame physical curve is the same-time conjugate of its retained coordinate curve.

The original positive first Gram coefficient cancels in the intrinsic
frame product identity. Both frames, the fixed original edge and the
actual original axis family remain those used by the saved independent
scans; no endpoint-only or scanner-count relation supplies this equality.
-/
private theorem source_whole_conjugate (time : Rational) :
    Path.value sourceWholePrepared.edge (3 : Rational) time =
      (Path.value sourcePrepared.edge (3 : Rational) time).conjugate := by
  rcases source_coordinate_frame with ⟨coordinate,coordinateOriginal,_⟩
  rcases PhysicalStrip.source_frame time with ⟨moving,_⟩
  have originalValue : Path.value sourcePrepared.edge (3 : Rational) time =
      sourcePrepared.position 3 time := by
    have original := sourcePrepared.value_eq 3 time (Line.segment_defined _ _ time)
    change Path.value sourcePrepared.edge 3 time =
      Pair.scale ((Line.segment endpoints.1.1 endpoints.1.2).denominatorAt time).normSq
        (sourcePrepared.position 3 time) at original
    rewrite [Line.segment_denominator,show (1 : Canonical).normSq = 1 by decide,Pair.scale_one] at original
    exact original
  have axisCoordinates :
      (⟨(transform coordinate.map.matrix (axis sourceAxes time)).x,
        (transform coordinate.map.matrix (axis sourceAxes time)).y⟩ : Pair Rational 3) =
          Path.value sourcePrepared.edge (3 : Rational) time := by
    rewrite [coordinateOriginal,source_axis_original]
    exact (source_position time).symm.trans originalValue.symm
  have edgeCoordinates :
      (⟨(transform coordinate.map.matrix sourceEdge).x,
        (transform coordinate.map.matrix sourceEdge).y⟩ : Pair Rational 3) =
          Pair.scalar (charts.get sourceFace).form.matrix.a := by
    rewrite [coordinate.first_axis_matrix,source_edge_value]
    apply Pair.ext <;> dsimp only [transform,Pair.scalar] <;> ring1
  have physicalCoordinates :
      (⟨(transform moving.map.matrix sourceEdge).x,
        (transform moving.map.matrix sourceEdge).y⟩ : Pair Rational 3) =
          Path.value sourceWholePrepared.edge (3 : Rational) time := by
    rewrite [moving.map_eq]
    exact (congrArg (fun vector : Point Rational => (⟨vector.x,vector.y⟩ : Pair Rational 3))
      (source_raw_value time)).trans (source_whole_value time).symm
  have intrinsic := Gram.Frame.conjugate_coordinates coordinate moving sourceEdge
  rewrite [axisCoordinates,edgeCoordinates,physicalCoordinates] at intrinsic
  have positive := (charts.get sourceFace).positive.1
  apply Pair.ext
  · apply Fraction.mul_left_cancel_of_nonzero positive.ne'
    exact (congrArg Pair.re intrinsic).symm.trans (by
      dsimp only [Pair.mul_re,Pair.scalar,Pair.conjugate]
      ring1)
  · apply Fraction.mul_left_cancel_of_nonzero positive.ne'
    exact (congrArg Pair.im intrinsic).symm.trans (by
      dsimp only [Pair.mul_im,Pair.scalar,Pair.conjugate]
      ring1)

/-- Both existing complete scans have the same actual original interval, without transporting either scan. -/
private theorem source_coordinate_interval : sourceWholeComparison.interval = sourceComparison.interval := by
  have first : sourceWholeComparison.interval = ⟨0,1,by decide⟩ := by
    apply (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
    exact ⟨sourceWholeComparison.start_eq.trans sourceWholePrepared.edge_start,
      sourceWholeComparison.stop_eq.trans sourceWholePrepared.edge_stop⟩
  have last : sourceComparison.interval = ⟨0,1,by decide⟩ := by
    apply (Interval.Bounds.mk.injEq _ _ _ _ _ _).mpr
    exact ⟨sourceComparison.start_eq.trans sourcePrepared.edge_start,
      sourceComparison.stop_eq.trans sourcePrepared.edge_stop⟩
  exact first.trans last.symm

/-- The original D3 coordinate and whole physical scans have inverse full lifts and their actual cut/raw corrections.

The intrinsic fixed/moving-frame identity supplies the same-time
conjugation. Both old complete comparisons are consumed directly;
no path, sample, programme, source head or scan is constructed here.
-/
private theorem source_coordinate_readings :
    sourceWholeComparison.traversal.turn = sourceComparison.traversal.turn.inverse ∧
      sourceWholeComparison.traversal.crossings+sourceComparison.traversal.crossings =
        Direction.branchCarry sourceWholeComparison.traversal.initial.direction
          sourceWholeComparison.traversal.terminal.direction+
        Direction.branchCarry sourceComparison.traversal.initial.direction
          sourceComparison.traversal.terminal.direction-
        Direction.branchCarry sourceComparison.traversal.turn.direction Direction.one ∧
      sourceWholePrepared.edge.doubledWinding = -sourcePrepared.edge.doubledWinding+
        (Sign.Jump.signJump 1 ((1 : Pair Rational 3).im*
          (sourcePrepared.edge.imagPart.eval sourceComparison.interval.lower*
            sourceWholePrepared.edge.imagPart.eval sourceComparison.interval.lower)) : Int)-
        Sign.Jump.signJump 1 ((1 : Pair Rational 3).im*
          (sourcePrepared.edge.imagPart.eval sourceComparison.interval.upper*
            sourceWholePrepared.edge.imagPart.eval sourceComparison.interval.upper)) := by
  have proper : sourceComparison.interval.lower < sourceComparison.interval.upper := by
    rewrite [sourceComparison.start_eq,sourceComparison.stop_eq,
      sourcePrepared.edge_start,sourcePrepared.edge_stop]
    decide
  exact sourceComparison.conjugate_similarity_readings sourceWholeComparison source_coordinate_interval proper
    (1 : Pair Rational 3) (by decide) (fun _ => 1) (fun _ _ => by decide) (fun time _ => by
      rewrite [Pair.scale_one]
      exact (source_whole_conjugate time).trans (by
        apply Pair.ext <;> simp only [Pair.mul_re,Pair.mul_im,Pair.one_re,Pair.one_im] <;> ring1))

end TestPurelib.Geometry.Tetrahedra.Regular.Transition.PhysicalStrip.Partition
