module

import Purelib.Geometry.Plane.Metric.Frame

import TestPurelib.Topology.Surface.Cube
import TestPurelib.Topology.Surface.StarPatch
import TestPurelib.Topology.Surface.StarPatch.Preparation
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Contraction
import Purelib.Geometry.Triangles.InteriorPoint
import Purelib.Geometry.Plane.Point.Segment
import Purelib.Geometry.Surfaces.Triangulation.Spatial
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Holonomy
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Winding
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Coordinates
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Angular
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Boundary
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Source
import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Source.Path
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Source
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source.Observation
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source.Observation.Reversed
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Program.Word
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.Data.Gaussian.Basic
import Purelib.RationalFunctions.Curve.Turning.Restriction
import Purelib.Integration.Program.Gaussian.Admission.Reversal
import Purelib.Algebra.Ring.IntCast
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
import Purelib.Approximation.Gaussian.Arithmetic.Distributive
import Purelib.Geometry.Surfaces.Triangulation.Turning.Vertex
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Topology.Chain.PathBoundary

/-!
# Complete rational spatial cube

The twelve original triangles use actual unit-cube vertices and their own
spatial Gram charts. The whole metric realization derives every retained
seam quadrance match from those original positions. Its evaluated geometric
defect balance retains two full turns in the common Gaussian parameter.
-/

namespace TestPurelib.Geometry.Cube

open TestPurelib.Topology
open Purelib.Geometry.Triangles (InteriorPoint)
open Purelib.Geometry.Space.Face (Chart)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (SegmentPoint)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning (CommonParameter Expression Seam)
open Purelib.Geometry.Rational.Plane.Turn (Lifted Direction)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Refinement)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Winding.Polygon
open Purelib.Topology.Surface.Triangulation (Corner CornerEnumeration VertexLink Incidence)
open Purelib.Topology.Surface.Triangulation renaming Contraction → CellularContraction
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane.Point.Vector (transform transform_nonzero)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat

/-- The original eight vertices retain the three binary unit-cube coordinates. -/
private def positions : VectorData (Vector3 Rational) 8 := vectorOfFn fun vertex =>
  ⟨if vertex.val % 2 = 0 then 0 else 1,
    if vertex.val / 2 % 2 = 0 then 0 else 1,
    if vertex.val / 4 = 0 then 0 else 1⟩

/-- Every original cube triangle has nonzero actual spatial area. -/
private theorem noncollinear : ∀ index : Fin 12,
    Vector3.cross (Spatial.firstEdge Surface.Cube.owner positions index)
      (Spatial.secondEdge Surface.Cube.owner positions index) ≠ ⟨0, 0, 0⟩ := by decide

/-- Retain the original dependent bank of spatial charts from those actual cube vertices. -/
private def charts : Spatial.Charts Surface.Cube.owner positions := DependentVector.ofFn fun index =>
  Chart.ofEdges (Spatial.firstEdge Surface.Cube.owner positions index)
    (Spatial.secondEdge Surface.Cube.owner positions index) (noncollinear index)

/-- The whole original cube metric realization derives every actual paired-cell quadrance match. -/
private def realization : Realization Surface.Cube.surface (Spatial.inputs charts) :=
  Realization.ofSpatial Surface.Cube.surface positions charts

/-- Every retained original cube chart has determinant one despite its distinct local basis. -/
private theorem parameters : ∀ index : Fin 12, (Spatial.inputs charts index).form.determinant = 1 := by decide

/-- Materialize the original unit-factor maps to the common Gaussian parameter. -/
private def common : CommonParameter realization.bank 1 := CommonParameter.ofConstant (by decide) parameters

/-- The constructed metric bank is the same original successful executable preparation result. -/
private theorem original_preparation : Realization.prepare Surface.Cube.surface (Spatial.inputs charts) =
    .realization realization := Realization.prepare_of_spatial Surface.Cube.surface positions charts

/-- The actual cube defect total evaluates to two complete turns, with its original signed winding. -/
private theorem total_turning :
    (Expression.totalContribution (realization := realization.bank) (orders := Surface.Cube.orders)).evaluate common =
    Lifted.multiple (Lifted.fullTurn common.positive) 2 := by
  have original := common.gaussBonnet (CornerEnumeration.ofManifold Surface.Cube.surface)
  have count : Surface.Cube.owner.eulerCharacteristic = 2 := rfl
  rewrite [count] at original
  exact original

/-- The computed lifted cube defect total retains winding two. -/
private theorem total_winding :
    ((Expression.totalContribution (realization := realization.bank)
      (orders := Surface.Cube.orders)).evaluate common).winding = 2 :=
  (congrArg Lifted.winding total_turning).trans (by
    change (Lifted.multiple (Lifted.fullTurn (by decide : (0 : Rational) < 1)) 2).winding = 2
    decide)

/-- Every original paired cube cell constructs its actual common-class oriented metric seam. -/
private def seam (cell : Fin Surface.Cube.owner.internalEdges.length) : Seam common cell := Seam.ofCell common cell

/-- Cache the actual original cube seams and their inverse maps once. -/
private def seamBank := Seam.Bank.ofCommon common

/-- Read the actual original checked corner cycle at cube vertex zero. -/
private theorem zeroLink : VertexLink Surface.Cube.surface.incidence 0 (Surface.Cube.orders 0) :=
  Surface.Cube.surface.links (0 : Fin 8)

/-- Construct the complete original closed corner path, including its actual last successor cell. -/
private def zeroPath := zeroLink.closedPath (by decide)

/-- Materialize the original corner path's matrix transport from the same retained seam bank. -/
private def zeroTransport := Seam.Transport.ofPath seamBank zeroPath

/-- The original diagonal direction represents the same canonical positive eighth turn. -/
private def eighth : Lifted 1 := Lifted.positiveTurn common.positive (Direction.ofPair ⟨1, 1⟩ (by decide))

/-- Each actual original face incident at vertex zero reads its retained first corner as the diagonal direction. -/
private theorem zero_source_pair (index : Fin 12)
    (selected : index = 0 ∨ index = 9 ∨ index = 8 ∨ index = 5 ∨ index = 4 ∨ index = 1) :
    ((realization.face index).directions 0).value = ⟨1 / 2, 1 / 2⟩ := by
  rewrite [(realization.face index).direction_eq 0]
  change Direction.normalizedPair (realization.face index).triangle.first.turn = _
  rewrite [(realization.face index).triangle.first.turn_readback]
  rcases selected with first | second | third | fourth | fifth | sixth <;> cases ‹index = _›
    <;> apply Pair.ext <;> decide

/-- The original unit-factor common map reads each same first-corner cache as the canonical eighth turn. -/
private theorem zero_corner (index : Fin 12)
    (selected : index = 0 ∨ index = 9 ∨ index = 8 ∨ index = 5 ∨ index = 4 ∨ index = 1) :
    common.corner ⟨index, 0⟩ = eighth := by
  apply common.corner_eq_of_pair _ eighth _ rfl
  change (common.maps.get index).apply ((realization.face index).directions 0).value = _
  rewrite [zero_source_pair index selected]
  apply Pair.ext
  · rfl
  · change (common.maps.get index).factor * (1 / 2) = 1 / 2
    have factor : (common.maps.get index).factor = 1 :=
      CommonParameter.ofConstant_factor (realization := realization) (by decide) parameters index
    rewrite [factor, Fraction.one_mul]
    rfl

/-- The canonical positive quarter turn retains its original Gaussian axis. -/
private def quarter : Lifted 1 := Lifted.positiveTurn common.positive (Direction.ofPair ⟨0, 1⟩ (by decide))

/-- Two original diagonal eighth turns give the same canonical quarter without a complete cut crossing. -/
private theorem two_eighths : Lifted.compose eighth eighth = quarter := by
  apply Lifted.ext
  · apply Direction.ext
    decide
  · decide

/-- Two original positive quarter turns give the actual zero-winding half turn. -/
private theorem two_quarters : Lifted.compose quarter quarter = Lifted.halfTurn common.positive := by
  apply Lifted.ext
  · apply Direction.ext
    decide
  · decide

/-- The original six incident corners sum to three quarters of a full turn with zero complete winding. -/
private theorem zero_corner_sum : Lifted.sum common.positive common.corner (Surface.Cube.orders 0).corners =
    Lifted.positiveTurn common.positive (Direction.ofPair ⟨0, -1⟩ (by decide)) := by
  change Lifted.compose (common.corner ⟨0, 0⟩) (Lifted.compose (common.corner ⟨9, 0⟩)
    (Lifted.compose (common.corner ⟨8, 0⟩) (Lifted.compose (common.corner ⟨5, 0⟩)
      (Lifted.compose (common.corner ⟨4, 0⟩) (Lifted.compose (common.corner ⟨1, 0⟩)
        (Lifted.zero common.positive)))))) = _
  rewrite [zero_corner 0 (by decide), zero_corner 9 (by decide), zero_corner 8 (by decide),
    zero_corner 5 (by decide), zero_corner 4 (by decide), zero_corner 1 (by decide)]
  rewrite [Lifted.compose_zero, ← Lifted.compose_assoc eighth eighth, two_eighths,
    ← Lifted.compose_assoc eighth eighth, two_eighths, two_quarters]
  apply Lifted.ext
  · apply Direction.ext
    decide
  · decide

/-- The forward actual cube holonomy reads the negative imaginary axis relative to its original outgoing ray. -/
private theorem forward_holonomy :
    (common.ray zeroLink.first
      (transform zeroTransport.map.matrix
        ((realization.face zeroLink.first.face).triangle.edgeVectorAt zeroLink.first.position))
      (transform_nonzero zeroTransport.map _
        ((realization.face zeroLink.first.face).triangle.edgeVectorAt_nonzero zeroLink.first.position))).value =
      ⟨0, -1⟩ := by
  have actual := Seam.Transport.closedPath_direction seamBank zeroLink (by decide)
  rewrite [zero_corner_sum] at actual
  exact congrArg Direction.value actual

/-- The inverse actual cube holonomy reads the positive imaginary axis, fixing the defect transport convention. -/
private theorem inverse_holonomy :
    (common.ray zeroLink.first
      (transform zeroTransport.map.inverse.matrix
        ((realization.face zeroLink.first.face).triangle.edgeVectorAt zeroLink.first.position))
      (transform_nonzero zeroTransport.map.inverse _
        ((realization.face zeroLink.first.face).triangle.edgeVectorAt_nonzero zeroLink.first.position))).value =
      ⟨0, 1⟩ := by
  have actual := Seam.Transport.closedPath_inverse_direction seamBank zeroLink (by decide)
  rewrite [zero_corner_sum] at actual
  exact congrArg Direction.value actual

/-- The actual original cube vertex has positive quarter-turn defect, including its computed zero winding. -/
private theorem zero_defect : (Expression.interiorDefect (orders := Surface.Cube.orders) (0 : Fin 8)).evaluate common =
    Lifted.positiveTurn common.positive (Direction.ofPair ⟨0, 1⟩ (by decide)) := by
  rewrite [Expression.evaluate_interiorDefect, zero_corner_sum]
  apply Lifted.ext
  · apply Direction.ext
    decide
  · decide

/-- Construct the actual independently compared path of the same original cube corner cycle. -/
private def sewn := common.cornerPath zeroPath

/-- The original cube's sewn path retains its complete signed three-quarter-turn displacement. -/
private theorem sewn_turn : sewn.chain.turn =
    Lifted.positiveTurn common.positive (Direction.ofPair ⟨0, -1⟩ (by decide)) :=
  (common.vertexPath_turn zeroLink (by decide)).trans zero_corner_sum

/-- The original scanner retains zero complete crossings for this open coordinate path. -/
private theorem sewn_winding : sewn.chain.crossings = 0 := by
  have actual := common.vertexPath_winding zeroLink (by decide)
  rewrite [zero_corner_sum] at actual
  exact actual

/-- The original raw coordinate program retains the negative-axis endpoint correction three. -/
private theorem sewn_raw : Basic.chainRaw coordinatePolynomial ⟨1, 0⟩ sewn.points = 3 := by
  have actual := common.vertexPath_raw zeroLink (by decide)
  rewrite [zero_corner_sum] at actual
  exact actual

/-- The path's actual cached terminal normalization is the reading of the retained original seam transport. -/
private theorem sewn_endpoint : sewn.chain.terminalDirection =
    common.ray zeroLink.first
      (transform zeroTransport.map.matrix
        ((realization.face zeroLink.first.face).triangle.edgeVectorAt zeroLink.first.position))
      (transform_nonzero zeroTransport.map _
        ((realization.face zeroLink.first.face).triangle.edgeVectorAt_nonzero zeroLink.first.position)) :=
  Seam.Transport.cornerPath_endpoint seamBank zeroPath zeroTransport

/-- Materialize the actual original first-face period at the same retained geometric reversal source. -/
private def reference := common.facePeriod zeroLink.first.face sewn.terminal

/-- The constructed reference retains one full signed turn from its six original face-corner segments. -/
private theorem reference_turn : reference.chain.turn = Lifted.fullTurn common.positive :=
  common.facePeriod_turn _ _

/-- The same original reference polygon has independently normalized raw winding four. -/
private theorem reference_raw : Basic.chainRaw coordinatePolynomial (Polygon.Turning.point sewn.terminal)
    reference.points = 4 := common.facePeriod_raw _ _

/-- The actual joined path crosses the global cut once although its displacement has zero complete winding. -/
private theorem defect_crossings : reference.chain.crossings + sewn.chain.reverse.crossings = 1 := by
  have actual := common.defect_crossings (0 : Fin 8) (by decide)
  rewrite [zero_corner_sum] at actual
  exact actual

/-- The retained original reference and reversed corner path compute the actual signed quarter-turn defect. -/
private theorem signed_defect : Lifted.compose reference.chain.turn sewn.chain.reverse.turn =
    Lifted.positiveTurn common.positive (Direction.ofPair ⟨0, 1⟩ (by decide)) :=
  (common.defect_turn (0 : Fin 8) (by decide)).trans zero_defect

/-- The actual joined original polygon retains raw index one with its source and endpoint cut corrections. -/
private theorem defect_raw : Basic.chainRaw coordinatePolynomial (Polygon.Turning.point sewn.terminal)
    (reference.points ++ sewn.chain.reverse.targets) = 1 := by
  have actual := common.defect_raw (0 : Fin 8) (by decide)
  change Basic.chainRaw coordinatePolynomial (Polygon.Turning.point sewn.terminal)
    (reference.points ++ sewn.chain.reverse.targets) =
      4 - Basic.chainRaw coordinatePolynomial ⟨1, 0⟩ sewn.points at actual
  rewrite [sewn_raw] at actual
  exact actual

/-- The positive original cube star adopts its actual path, transport and both original scanner caches. -/
private def zeroFilling : Seam.Filling seamBank (Seam.Word.ofPath (common := common) zeroPath).reverse :=
  .star 0 (by decide) zeroPath rfl zeroTransport sewn sewn.chain.reverse rfl reference

/-- The positive cube filling retains its exact original enclosed vertex occurrence. -/
example : zeroFilling.occurrences = [(0, false)] := rfl

/-- The same original retained star scanners give the filling its positive quarter-turn displacement. -/
example : zeroFilling.turn = Lifted.positiveTurn common.positive (Direction.ofPair ⟨0, 1⟩ (by decide)) :=
  signed_defect

/-- Every original bounded cell has the derived boundary coefficient of the actual positive cube star filling. -/
example (index : Fin Surface.Cube.owner.internalEdges.length) :
    (Seam.Word.ofPath (common := common) zeroPath).reverse.coefficient index = zeroFilling.enclosedCoefficient index :=
  zeroFilling.boundary_coefficient index

/-- The actual seam boundary keeps each original star path cell in reverse order and opposite orientation. -/
example : (Seam.Word.ofPath (common := common) zeroPath).reverse.crossings =
    zeroPath.crossings.reverse.map (fun occurrence => (occurrence.1, !occurrence.2)) := by
  rewrite [Seam.Word.crossings_reverse, Seam.Word.ofPath_crossings]
  rfl

/-- A second actual cube vertex star shares the same original face base while retaining its distinct original vertex. -/
private def secondFilling := Seam.Filling.ofVertex seamBank (2 : Fin 8) (by decide)

/-- Joining the two actual original star disks retains their distinct signed original vertex occurrences. -/
private def joinedFilling := zeroFilling.append secondFilling

/-- The actual joined cube filling retains both original enclosed occurrences in attachment order. -/
example : joinedFilling.occurrences = [(0, false), (2, false)] := rfl

/-- The actual joined boundary has the original signed incidence coefficients of both enclosed stars. -/
example (index : Fin Surface.Cube.owner.internalEdges.length) :
    ((Seam.Word.ofPath (common := common) zeroPath).reverse.append
      (Seam.Word.ofPath (common := common)
        ((Surface.Cube.surface.links 2).closedPath (by decide))).reverse).coefficient index =
        joinedFilling.enclosedCoefficient index := joinedFilling.boundary_coefficient index

/-- The actual joined original boundary transport acts by the two same independently derived star displacements. -/
example (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    common.ray zeroLink.first (transform joinedFilling.transport.map.matrix vector)
        (transform_nonzero joinedFilling.transport.map vector nonzero) =
      Direction.multiply common.positive joinedFilling.turn.direction (common.ray zeroLink.first vector nonzero) :=
  joinedFilling.ray_action zeroLink.first rfl vector nonzero

/-- The original first cube successor crossing reads its same actual retained internal cell and corner parents. -/
private def firstCrossing : Incidence.Crossing Surface.Cube.surface.incidence zeroLink.first
    (Corner.ofCode Surface.Cube.owner 27) := Incidence.Crossing.ofSuccessor _ (by decide)

/-- The actual base change adopts the reverse of that same original crossing transport. -/
private def baseTransport := (Seam.Transport.ofCrossing seamBank firstCrossing).reverse seamBank

/-- Whiskering the actual star uses its same original cell path and exact reversed base transport. -/
private def basedFilling := Seam.Filling.whisker baseTransport zeroFilling

/-- The actual based star keeps its same original enclosed vertex occurrence. -/
example : basedFilling.occurrences = [(0, false)] := rfl

/-- The supplied original base isometry preserves the actual star phase at its new original reference chart. -/
example (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    common.ray (Corner.ofCode Surface.Cube.owner 27) (transform basedFilling.transport.map.matrix vector)
        (transform_nonzero basedFilling.transport.map vector nonzero) =
      Direction.multiply common.positive basedFilling.turn.direction
        (common.ray (Corner.ofCode Surface.Cube.owner 27) vector nonzero) :=
  basedFilling.ray_action _ rfl vector nonzero

/-- Every actual nonzero source vector supplies the geometric endpoints of an independently realized cube star. -/
example (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    let corners := Seam.Filling.starCornersFrom zeroPath zeroTransport vector nonzero
    let backward := corners.chain.reverse
    let period := common.facePeriod zeroLink.first.face corners.terminal
    Polygon.Chain.terminal (Polygon.Turning.point (common.ray zeroLink.first vector nonzero))
        (period.points ++ backward.targets) =
      Polygon.Turning.point (common.ray zeroLink.first (transform zeroTransport.map.inverse.matrix vector)
        (transform_nonzero zeroTransport.map.inverse vector nonzero)) := by
  intro corners backward period
  have actual := Seam.Filling.starFrom_terminal corners backward period
  have initial := Seam.Filling.starCornersFrom_terminal zeroPath zeroTransport vector nonzero corners
  exact (congrArg (fun direction => Polygon.Chain.terminal (Polygon.Turning.point direction)
    (period.points ++ backward.targets)) initial).symm.trans actual

/-- The independently scanned cube star at every actual input ray retains its endpoint phases and cut crossings. -/
example (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    let corners := Seam.Filling.starCornersFrom zeroPath zeroTransport vector nonzero
    let backward := corners.chain.reverse
    let period := common.facePeriod zeroLink.first.face corners.terminal
    Basic.chainRaw coordinatePolynomial (Polygon.Turning.point (common.ray zeroLink.first vector nonzero))
        (period.points ++ backward.targets) =
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial
          (Polygon.Turning.point (common.ray zeroLink.first (transform zeroTransport.map.inverse.matrix vector)
            (transform_nonzero zeroTransport.map.inverse vector nonzero))) -
        Polygon.Turning.vertexQuarterPhase coordinatePolynomial
          (Polygon.Turning.point (common.ray zeroLink.first vector nonzero)) + 4 * (1 - corners.chain.crossings) := by
  intro corners backward period
  have actual := Seam.Filling.starFrom_raw_crossings corners backward period
  have initial := Seam.Filling.starCornersFrom_terminal zeroPath zeroTransport vector nonzero corners
  have source := congrArg (fun direction => Basic.chainRaw coordinatePolynomial
    (Polygon.Turning.point direction) (period.points ++ backward.targets)) initial
  have phase := congrArg (fun direction =>
    Polygon.Turning.vertexQuarterPhase coordinatePolynomial
      (Polygon.Turning.point (common.ray zeroLink.first (transform zeroTransport.map.inverse.matrix vector)
        (transform_nonzero zeroTransport.map.inverse vector nonzero))) -
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial (Polygon.Turning.point direction) +
        4 * (1 - corners.chain.crossings)) initial
  exact source.symm.trans (actual.trans phase)

/-- Every based original cube star derives the same signed defect from its actual retained coordinate comparisons. -/
example (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    let corners := Seam.Filling.starCornersFrom zeroPath zeroTransport vector nonzero
    let backward := corners.chain.reverse
    let period := common.facePeriod zeroLink.first.face corners.terminal
    Lifted.compose period.chain.turn backward.turn = zeroFilling.turn := by
  intro corners backward period
  exact (Seam.Filling.starFrom_turn 0 (by decide) zeroPath rfl corners backward rfl period).trans
    (Seam.Filling.star_turn 0 (by decide) zeroPath rfl zeroTransport sewn sewn.chain.reverse rfl reference).symm

/-- This original cube route follows the retained remaining vertex-zero successors from face nine back to face zero. -/
private def baseRoute : Incidence.Path Surface.Cube.surface.incidence (Corner.ofCode Surface.Cube.owner 27)
    zeroLink.first := Incidence.Path.ofChain _ (Corner.ofCode Surface.Cube.owner 27)
      [Corner.ofCode Surface.Cube.owner 24, Corner.ofCode Surface.Cube.owner 15,
        Corner.ofCode Surface.Cube.owner 12, Corner.ofCode Surface.Cube.owner 3, zeroLink.first] (by decide)

/-- The actual route transport adopts its same original bounded cell occurrences and retained seam bank. -/
private def baseRouteTransport := Seam.Transport.ofPath seamBank baseRoute

/-- The actual star boundary is whiskered by that original route and its literal reversed seam word. -/
private def routedFilling := Seam.Filling.whisker baseRouteTransport zeroFilling

/-- The actual whiskered cube boundary has independently scanned coordinates between its actual matrix endpoints. -/
example (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    let source := Corner.ofCode Surface.Cube.owner 27
    let before := transform baseRouteTransport.map.matrix vector
    let beforeNonzero := transform_nonzero baseRouteTransport.map vector nonzero
    let after := transform zeroTransport.map.inverse.matrix before
    let afterNonzero := transform_nonzero zeroTransport.map.inverse before beforeNonzero
    let result := transform baseRouteTransport.map.inverse.matrix after
    let resultNonzero := transform_nonzero baseRouteTransport.map.inverse after afterNonzero
    let front := common.cornerPathFrom baseRoute (common.ray source vector nonzero)
    let inside := Seam.Filling.starCornersFrom zeroPath zeroTransport before beforeNonzero
    let backward := inside.chain.reverse
    let period := common.facePeriod zeroLink.first.face inside.terminal
    let back := common.cornerPathFrom baseRoute (common.ray source result resultNonzero)
    let returned := back.chain.reverse
    let points := Seam.Filling.whiskerFrom_points front inside backward period back returned
    Polygon.Chain.terminal (Polygon.Turning.point (common.ray source vector nonzero)) points =
        Polygon.Turning.point (common.ray source result resultNonzero) ∧
      Basic.chainRaw coordinatePolynomial (Polygon.Turning.point (common.ray source vector nonzero)) points =
        Polygon.Turning.vertexQuarterPhase coordinatePolynomial (Polygon.Turning.point
          (common.ray source result resultNonzero)) -
        Polygon.Turning.vertexQuarterPhase coordinatePolynomial (Polygon.Turning.point
          (common.ray source vector nonzero)) +
          4 * (front.chain.crossings + 1 - inside.chain.crossings - back.chain.crossings) ∧
      Lifted.compose front.chain.turn (Lifted.compose (Lifted.compose period.chain.turn backward.turn) returned.turn) =
        zeroFilling.turn ∧
      transform routedFilling.transport.map.matrix vector = result := by
  intro source before beforeNonzero after afterNonzero result resultNonzero
    front inside backward period back returned points
  have firstEndpoint := Seam.Transport.cornerFrom_endpoint seamBank baseRoute baseRouteTransport
    vector nonzero front
  have starEndpoint := Seam.Filling.starCornersFrom_terminal zeroPath zeroTransport before beforeNonzero inside
  have firstJoin := firstEndpoint.trans starEndpoint.symm
  have returnEndpoint := Seam.Transport.cornerInverse_endpoint seamBank baseRoute baseRouteTransport
    after afterNonzero back
  have lastJoin := returnEndpoint.symm
  constructor
  · exact Seam.Filling.whiskerFrom_terminal front inside backward period back returned firstJoin lastJoin
  constructor
  · exact Seam.Filling.whiskerFrom_raw front inside backward period back returned firstJoin lastJoin
  constructor
  · exact (Seam.Filling.whiskerFrom_turn 0 (by decide) baseRoute zeroPath rfl
      front inside backward rfl period back returned rfl).trans
      (Seam.Filling.star_turn 0 (by decide) zeroPath rfl zeroTransport sewn sewn.chain.reverse rfl reference).symm
  · exact (congrArg (fun matrix => transform matrix vector)
      (Seam.Filling.transport_whisker_matrix baseRouteTransport zeroFilling)).trans
      ((Point.Vector.transform_mul
        (Matrix2.mul baseRouteTransport.map.inverse.matrix zeroTransport.map.inverse.matrix)
        baseRouteTransport.map.matrix vector).trans
        (Point.Vector.transform_mul baseRouteTransport.map.inverse.matrix zeroTransport.map.inverse.matrix before))

/-- Every actual routed cube boundary retains a joined coordinate certificate with its original matrix endpoints. -/
example (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    ∃ vertices : List Canonical, ∃ coordinate : Refinement common.positive
      (common.ray (Corner.ofCode Surface.Cube.owner 27) vector nonzero)
      (common.ray (Corner.ofCode Surface.Cube.owner 27) (transform routedFilling.transport.map.matrix vector)
        (transform_nonzero routedFilling.transport.map vector nonzero)) vertices,
      coordinate.turn = routedFilling.turn ∧
      Basic.chainRaw coordinatePolynomial
        (Polygon.Turning.point (common.ray (Corner.ofCode Surface.Cube.owner 27) vector nonzero)) coordinate.points =
        Polygon.Turning.vertexQuarterPhase coordinatePolynomial
          (Polygon.Turning.point (common.ray (Corner.ofCode Surface.Cube.owner 27)
            (transform routedFilling.transport.map.matrix vector)
            (transform_nonzero routedFilling.transport.map vector nonzero))) -
        Polygon.Turning.vertexQuarterPhase coordinatePolynomial
          (Polygon.Turning.point (common.ray (Corner.ofCode Surface.Cube.owner 27) vector nonzero)) +
          4 * coordinate.crossings := by
  let source := Corner.ofCode Surface.Cube.owner 27
  let before := transform baseRouteTransport.map.matrix vector
  have beforeNonzero := transform_nonzero baseRouteTransport.map vector nonzero
  let after := transform zeroTransport.map.inverse.matrix before
  have afterNonzero := transform_nonzero zeroTransport.map.inverse before beforeNonzero
  let result := transform baseRouteTransport.map.inverse.matrix after
  have resultNonzero := transform_nonzero baseRouteTransport.map.inverse after afterNonzero
  let front := common.cornerPathFrom baseRoute (common.ray source vector nonzero)
  let inside := Seam.Filling.starCornersFrom zeroPath zeroTransport before beforeNonzero
  let backward := inside.chain.reverse
  let period := common.facePeriod zeroLink.first.face inside.terminal
  let back := common.cornerPathFrom baseRoute (common.ray source result resultNonzero)
  let returned := back.chain.reverse
  have firstJoin := (Seam.Transport.cornerFrom_endpoint seamBank baseRoute baseRouteTransport
    vector nonzero front).trans
    (Seam.Filling.starCornersFrom_terminal zeroPath zeroTransport before beforeNonzero inside).symm
  have lastJoin := (Seam.Transport.cornerInverse_endpoint seamBank baseRoute baseRouteTransport
    after afterNonzero back).symm
  let coordinate := Seam.Filling.whiskerFrom_refinement front inside backward period back returned
    rfl rfl firstJoin lastJoin
  have matrixReading : transform routedFilling.transport.map.matrix vector = result :=
    (congrArg (fun matrix => transform matrix vector)
      (Seam.Filling.transport_whisker_matrix baseRouteTransport zeroFilling)).trans
      ((Point.Vector.transform_mul (Matrix2.mul baseRouteTransport.map.inverse.matrix zeroTransport.map.inverse.matrix)
        baseRouteTransport.map.matrix vector).trans
        (Point.Vector.transform_mul baseRouteTransport.map.inverse.matrix zeroTransport.map.inverse.matrix before))
  have rays := common.ray_congr (first := source) (last := source) rfl matrixReading
    (transform_nonzero routedFilling.transport.map vector nonzero) resultNonzero
  let value := coordinate.cast rfl rays.symm
  refine ⟨_, value, ?_, value.raw_eq⟩
  exact (Refinement.turn_cast rfl rays.symm coordinate).trans
    ((Seam.Filling.whiskerFrom_refinement_turn front inside backward period back returned
      rfl rfl firstJoin lastJoin).trans
      ((Seam.Filling.whiskerFrom_turn 0 (by decide) baseRoute zeroPath rfl
        front inside backward rfl period back returned rfl).trans
        (Seam.Filling.star_turn 0 (by decide) zeroPath rfl
          zeroTransport sewn sewn.chain.reverse rfl reference).symm))

/-- Cache the independent original arc scanners from the same retained cube seam bank. -/
private def angularBank := Seam.Bank.Arcs.ofBank seamBank

/-- Every original cube word realizes the supplied transport's actual endpoints and derives its scanner displacement. -/
private theorem word_coordinates {first last : Fin 12} (word : Seam.Word common first last)
    (retained : Seam.Transport seamBank word) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    ∃ vertices : List Canonical, ∃ coordinate : Refinement common.positive
      (common.ray (Seam.referenceCorner (owner := Surface.Cube.owner) first) vector nonzero)
      (common.ray (Seam.referenceCorner (owner := Surface.Cube.owner) last) (transform retained.map.matrix vector)
        (transform_nonzero retained.map vector nonzero)) vertices,
      coordinate.turn = word.displacement angularBank ∧
        Basic.chainRaw coordinatePolynomial
          (Polygon.Turning.point (common.ray (Seam.referenceCorner (owner := Surface.Cube.owner) first)
            vector nonzero)) coordinate.points =
          Polygon.Turning.vertexQuarterPhase coordinatePolynomial
            (Polygon.Turning.point (common.ray (Seam.referenceCorner (owner := Surface.Cube.owner) last)
              (transform retained.map.matrix vector) (transform_nonzero retained.map vector nonzero))) -
          Polygon.Turning.vertexQuarterPhase coordinatePolynomial
            (Polygon.Turning.point (common.ray (Seam.referenceCorner (owner := Surface.Cube.owner) first)
              vector nonzero)) + 4 * coordinate.crossings := by
  let coordinate := retained.coordinates angularBank vector nonzero
  exact ⟨coordinate.1, coordinate.2, retained.coordinates_turn angularBank vector nonzero, coordinate.2.raw_eq⟩

/-- The actual retained cube base route and every nonzero source vector consume the arbitrary-word construction. -/
example (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (baseRouteTransport.coordinates angularBank vector nonzero).2.turn =
      (Seam.Word.ofPath baseRoute).displacement angularBank :=
  baseRouteTransport.coordinates_turn angularBank vector nonzero

/-- Prepare the actual joined original cube stars once, retaining their whole product and every child cache. -/
private def joinedBoundary := Seam.Filling.realize angularBank joinedFilling

/-- Prepare the actual original routed star once using its retained route and inverse caches. -/
private def routedBoundary := Seam.Filling.realize angularBank routedFilling

/-- Every joined original cube boundary scan derives its same signed original vertex-occurrence defect sum. -/
example (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (joinedBoundary.build vector nonzero).2.turn =
      Lifted.sum common.positive (Seam.Filling.vertexTurn (common := common)) joinedFilling.occurrences :=
  joinedBoundary.build_defects vector nonzero

/-- Every actual routed cube boundary has its independently scanned lift, including its true returning route. -/
example (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (routedBoundary.build vector nonzero).2.turn = routedFilling.turn := routedBoundary.build_turn vector nonzero

/-- The actual retained routed boundary cache is the same complete original transport, including its isometry data. -/
example : routedBoundary.transport = routedFilling.transport := routedBoundary.transport_eq

/-- Every original finite cube filling constructor derives a real coordinate scan and its endpoint branch equation. -/
private theorem filled_boundary {base : Fin 12} {word : Seam.Word common base base}
    (filling : Seam.Filling seamBank word) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    let prepared := Seam.Filling.realize angularBank filling
    let coordinate := prepared.build vector nonzero
    coordinate.2.turn = filling.turn ∧
      Lifted.compose (Lifted.positiveTurn common.positive
        (common.ray (Seam.referenceCorner (owner := Surface.Cube.owner) base) vector nonzero)) coordinate.2.turn =
      Lifted.compose (Lifted.positiveTurn common.positive
        (common.ray (Seam.referenceCorner (owner := Surface.Cube.owner) base)
          (transform prepared.transport.map.matrix vector) (transform_nonzero prepared.transport.map vector nonzero)))
        (Lifted.integerTurns common.positive coordinate.2.crossings) := by
  let prepared := Seam.Filling.realize angularBank filling
  let coordinate := prepared.build vector nonzero
  exact ⟨prepared.build_turn vector nonzero, coordinate.2.branch_eq⟩

namespace AdjacentStars

open Purelib.Topology.Surface.Triangulation.Contraction

/-- Every original cube vertex has its same retained exhaustive closed link. -/
private theorem closed : ∀ vertex : Fin 8, (Surface.Cube.orders vertex).closed = true := by decide

/-- Compute the actual two-star outer boundary and its metric-free contraction at each original cube cell. -/
private def schedule (cell : Fin Surface.Cube.owner.internalEdges.length) :=
  Adjacent.schedule Surface.Cube.surface cell (closed _) (closed _)

/-- Keep the actual computed original seam boundary's dependent endpoint type compact. -/
private def word (cell : Fin Surface.Cube.owner.internalEdges.length) :
    Seam.Word common (Surface.Cube.surface.incidence.corner (.interior cell false)).face
      (Surface.Cube.surface.incidence.corner (.interior cell false)).face :=
  Seam.Contraction.boundaryWord (common := common) (schedule cell)

/-- Cache the same original star scanners and actual entering/suffix transports before constructing each filling. -/
private def caches (cell : Fin Surface.Cube.owner.internalEdges.length) :
    Seam.Contraction.Caches (common := common) seamBank (schedule cell) :=
  Seam.Contraction.prepare (common := common) seamBank (schedule cell)

/-- Replay the independently constructed actual two-cell contraction in the original cube seam bank. -/
private def filling (cell : Fin Surface.Cube.owner.internalEdges.length) : Seam.Filling seamBank (word cell) :=
  Seam.Contraction.filling (common := common) seamBank (schedule cell) (caches cell)

/-- Each actual geometric filling retains precisely the two positive original endpoint vertex occurrences. -/
example (cell : Fin Surface.Cube.owner.internalEdges.length) : (filling cell).occurrences =
    [((Surface.Cube.surface.incidence.corner (.interior cell false)).vertex, false),
      ((Surface.Cube.surface.incidence.corner (.interior cell true)).vertex, false)] :=
  (Seam.Contraction.filling_occurrences seamBank (schedule cell) (caches cell)).trans
    (Adjacent.schedule_occurrences Surface.Cube.surface cell (closed _) (closed _))

/-- Independently realize each actual computed outer boundary with its same original seam phase/arc bank. -/
private def boundary (cell : Fin Surface.Cube.owner.internalEdges.length) : Seam.Filling.Realizer (filling cell) :=
  Seam.Contraction.realize (common := common) seamBank angularBank (schedule cell) (caches cell)

/-- Every original shared cube cell has the independent scanner displacement of its derived vertex chain. -/
example (cell : Fin Surface.Cube.owner.internalEdges.length) (vector : Point Rational)
    (nonzero : vector ≠ ⟨0, 0⟩) :
    ((boundary cell).build vector nonzero).2.turn =
      Lifted.sum common.positive (Seam.Filling.vertexTurn (common := common)) (schedule cell).occurrences :=
  Seam.Contraction.scanner_turn seamBank (schedule cell) (caches cell) (boundary cell) vector nonzero

/-- The first actual computed outer boundary encloses original cube vertices zero and two with positive orientation. -/
example : (filling ⟨0, by decide⟩).occurrences = [(0, false), (2, false)] :=
  (Seam.Contraction.filling_occurrences seamBank (schedule ⟨0, by decide⟩) (caches ⟨0, by decide⟩)).trans
    ((Adjacent.schedule_occurrences Surface.Cube.surface ⟨0, by decide⟩ (closed _) (closed _)).trans (by decide))

/-- The same original zero-vertex corner route followed by its actual reverse has a metric-free contraction. -/
private def retraced := retrace (surface := Surface.Cube.surface) zeroPath.word_path

/-- Prepare the actual original retrace contraction's empty star-cache payload. -/
private def retracedCaches : Seam.Contraction.Caches seamBank retraced := Seam.Contraction.prepare seamBank retraced

/-- Independently realize the actual original retraced corner route in the unchanged angular bank. -/
private def retracedBoundary := Seam.Contraction.realize seamBank angularBank retraced retracedCaches

/-- The independently scanned actual original retrace has zero signed lift for every nonzero input ray. -/
example (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (retracedBoundary.build vector nonzero).2.turn = Lifted.zero common.positive :=
  (Seam.Contraction.scanner_turn seamBank retraced retracedCaches retracedBoundary vector nonzero).trans
    (congrArg (Lifted.sum common.positive (Seam.Filling.vertexTurn (common := common)))
      (retrace_occurrences (surface := Surface.Cube.surface) zeroPath.word_path))

/-- Any supplied original cube boundary with an actual finite contraction retains that exact original word. -/
example {base : Fin 12} (original : Seam.Word common base base)
    (value : CellularContraction Surface.Cube.surface original.signedWord base)
    (cached : Seam.Contraction.Caches seamBank value) :
    (Seam.Contraction.fillingFor seamBank original value cached).occurrences = value.occurrences :=
  Seam.Contraction.fillingFor_occurrences seamBank original value cached

end AdjacentStars

namespace StarRegions

/-- Retain the actual materialized original star/route cache payload for the computed three-star region. -/
private def threeCaches : Seam.Contraction.Caches seamBank Surface.StarPatch.three.2.schedule :=
  Seam.Contraction.prepare seamBank Surface.StarPatch.three.2.schedule

/-- Retain the same original cache owners for the actual computed four-star region. -/
private def fourCaches : Seam.Contraction.Caches seamBank Surface.StarPatch.four.2.schedule :=
  Seam.Contraction.prepare seamBank Surface.StarPatch.four.2.schedule

/-- Produce the actual original three-star filling from the computed geometric shelling. -/
private def three := Seam.Contraction.filling seamBank Surface.StarPatch.three.2.schedule threeCaches

/-- Produce the actual original four-star filling from the computed geometric shelling. -/
private def four := Seam.Contraction.filling seamBank Surface.StarPatch.four.2.schedule fourCaches

/-- The three-star geometric producer derives precisely its three positive original vertex occurrences. -/
example : three.occurrences = [(1, false), (2, false), (0, false)] :=
  (Seam.Contraction.filling_occurrences seamBank Surface.StarPatch.three.2.schedule threeCaches).trans
    Surface.StarPatch.three_occurrences

/-- The four-star geometric producer derives precisely its four positive original vertex occurrences. -/
example : four.occurrences = [(4, false), (1, false), (2, false), (0, false)] :=
  (Seam.Contraction.filling_occurrences seamBank Surface.StarPatch.four.2.schedule fourCaches).trans
    Surface.StarPatch.four_occurrences

/-- Independently realize the actual computed three-star boundary with the same retained original angular bank. -/
private def threeBoundary :=
  Seam.Contraction.realize seamBank angularBank Surface.StarPatch.three.2.schedule threeCaches

/-- Independently realize the actual computed four-star boundary using the same original crossing and star caches. -/
private def fourBoundary := Seam.Contraction.realize seamBank angularBank Surface.StarPatch.four.2.schedule fourCaches

/-- Every nonzero input ray scans the derived three-star boundary with exactly its original signed defect chain. -/
example (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (threeBoundary.build vector nonzero).2.turn =
      Lifted.sum common.positive (Seam.Filling.vertexTurn (common := common)) [(1, false), (2, false), (0, false)] :=
  (Seam.Contraction.scanner_turn seamBank Surface.StarPatch.three.2.schedule threeCaches
    threeBoundary vector nonzero).trans
      (congrArg (Lifted.sum common.positive (Seam.Filling.vertexTurn (common := common)))
        Surface.StarPatch.three_occurrences)

/-- Every nonzero input ray scans the actual four-star boundary with its derived four original positive defects. -/
example (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (fourBoundary.build vector nonzero).2.turn = Lifted.sum common.positive
      (Seam.Filling.vertexTurn (common := common)) [(4, false), (1, false), (2, false), (0, false)] :=
  (Seam.Contraction.scanner_turn seamBank Surface.StarPatch.four.2.schedule fourCaches
    fourBoundary vector nonzero).trans
      (congrArg (Lifted.sum common.positive (Seam.Filling.vertexTurn (common := common)))
        Surface.StarPatch.four_occurrences)

namespace ProperArcs

open Surface.StarPatch

/-- Retain the materialized replay caches for the actual three-star proper-arc region. -/
private def threeCaches : Seam.Contraction.Caches seamBank ArcRegions.three.2.schedule :=
  Seam.Contraction.prepare seamBank ArcRegions.three.2.schedule

/-- Retain the original replay caches for the four-star region's two successive proper-arc attachments. -/
private def fourCaches : Seam.Contraction.Caches seamBank ArcRegions.four.2.schedule :=
  Seam.Contraction.prepare seamBank ArcRegions.four.2.schedule

/-- Derive the actual original filling from the three-star geometric proper-arc producer. -/
private def three := Seam.Contraction.filling seamBank ArcRegions.three.2.schedule threeCaches

/-- Derive the four-star filling by consuming the exact retained original contraction and caches. -/
private def four := Seam.Contraction.filling seamBank ArcRegions.four.2.schedule fourCaches

/-- The proper two-cell attachment derives its actual three positive original vertex occurrences. -/
example : three.occurrences = [(3, false), (2, false), (0, false)] :=
  (Seam.Contraction.filling_occurrences seamBank ArcRegions.three.2.schedule threeCaches).trans
    ArcRegions.three_occurrences

/-- Two successive proper two-cell attachments derive exactly their four positive original vertex occurrences. -/
example : four.occurrences = [(1, false), (3, false), (2, false), (0, false)] :=
  (Seam.Contraction.filling_occurrences seamBank ArcRegions.four.2.schedule fourCaches).trans
    ArcRegions.four_occurrences

/-- Independently realize the three-star computed outer boundary with the same original bank and cached children. -/
private def threeBoundary :=
  Seam.Contraction.realize seamBank angularBank ArcRegions.three.2.schedule threeCaches

/-- Independently realize the four-star actual boundary, adopting the same retained original bank and caches. -/
private def fourBoundary :=
  Seam.Contraction.realize seamBank angularBank ArcRegions.four.2.schedule fourCaches

/-- Every nonzero original input ray scans the actual three-star boundary with its derived positive defect chain. -/
example (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (threeBoundary.build vector nonzero).2.turn = Lifted.sum common.positive
      (Seam.Filling.vertexTurn (common := common)) [(3, false), (2, false), (0, false)] :=
  (Seam.Contraction.scanner_turn seamBank ArcRegions.three.2.schedule threeCaches
    threeBoundary vector nonzero).trans
      (congrArg (Lifted.sum common.positive (Seam.Filling.vertexTurn (common := common)))
        ArcRegions.three_occurrences)

/-- Every nonzero input ray scans the four-star boundary with precisely its four derived original positive defects. -/
example (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (fourBoundary.build vector nonzero).2.turn = Lifted.sum common.positive
      (Seam.Filling.vertexTurn (common := common)) [(1, false), (3, false), (2, false), (0, false)] :=
  (Seam.Contraction.scanner_turn seamBank ArcRegions.four.2.schedule fourCaches
    fourBoundary vector nonzero).trans
      (congrArg (Lifted.sum common.positive (Seam.Filling.vertexTurn (common := common)))
        ArcRegions.four_occurrences)

/-- Retain the original replay payload for the actual position-requested and successfully prepared cube region. -/
private def preparedCaches : Seam.Contraction.Caches seamBank Preparation.three.2.schedule :=
  Seam.Contraction.prepare seamBank Preparation.three.2.schedule

/-- Realize the actual automatically prepared boundary through the same original angular bank and cached children. -/
private def preparedBoundary :=
  Seam.Contraction.realize seamBank angularBank Preparation.three.2.schedule preparedCaches

/-- Every nonzero input ray scans the actually prepared boundary with its derived original positive defect chain. -/
example (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (preparedBoundary.build vector nonzero).2.turn = Lifted.sum common.positive
      (Seam.Filling.vertexTurn (common := common)) [(3, false), (2, false), (0, false)] :=
  (Seam.Contraction.scanner_turn seamBank Preparation.three.2.schedule preparedCaches
    preparedBoundary vector nonzero).trans
      (congrArg (Lifted.sum common.positive (Seam.Filling.vertexTurn (common := common)))
        Preparation.occurrences)

end ProperArcs

end StarRegions

namespace AllLinks

/-- Retain the same original closed surface's exhaustive boundary-component inventory, which has no boundary cells. -/
private def boundary := Purelib.Topology.Surface.Triangulation.BoundaryComponents.ofManifold Surface.Cube.surface

/-- Independently realize every original cube link once using the same original seam and angular banks. -/
private def cached := Seam.Filling.prepareLinks seamBank angularBank

/-- Every saved original cube link contributes through the genuine all-link assembly to the independent Euler turn. -/
example : Seam.Filling.linksTurn cached boundary = Lifted.multiple (Lifted.fullTurn common.positive) 2 := by
  have actual := Seam.Filling.linksTurn_euler cached boundary (CornerEnumeration.ofManifold Surface.Cube.surface)
  have count : Surface.Cube.owner.eulerCharacteristic = 2 := rfl
  exact actual.trans (congrArg (Lifted.multiple (Lifted.fullTurn common.positive)) count)

end AllLinks

namespace ScannedCorrection

/-- Retain the actual original based closed word once before producing any supplied-vector coordinate request. -/
private def canonicalWord := (Seam.Word.ofPath (common := common) baseRoute).append
  ((Seam.Word.ofPath (common := common) zeroPath).reverse.append
    (Seam.Word.ofPath (common := common) baseRoute).reverse)

/-- The same complete original transport is adopted at that retained original word without another matrix product. -/
private def canonicalTransport : Seam.Transport seamBank canonicalWord := routedBoundary.transport

/-- The same saved routed cube realizer indexes both independent coordinate paths at each actual supplied vector. -/
private abbrev Coordinates (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :=
  routedBoundary.transport.Coordinates vector nonzero

/-- Retain both genuine full paths and their computed cut correction once from the same original saved cube realizer. -/
private def readings (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    Coordinates vector nonzero × (Coordinates vector nonzero × Int) :=
  let filled := routedBoundary.build vector nonzero
  let canonical : Coordinates vector nonzero := canonicalTransport.coordinates angularBank vector nonzero
  let correction := routedBoundary.canonicalCorrection vector nonzero filled canonical
  (filled, canonical, correction)

/-- The retained filled coordinate path is the actual original saved builder result. -/
private theorem readings_filled (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (readings vector nonzero).1 = routedBoundary.build vector nonzero := rfl

/-- The independent retained canonical path comes from the same saved transport and actual original angular bank. -/
private theorem readings_canonical (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (readings vector nonzero).2.1 = routedBoundary.transport.coordinates angularBank vector nonzero := rfl

/-- The actual paired cache retains its own original computed correction value. -/
private theorem readings_correction (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (readings vector nonzero).2.2 = routedBoundary.canonicalCorrection vector nonzero
      (readings vector nonzero).1 (readings vector nonzero).2.1 := rfl

/-- The same original routed star and canonical word keep their complete integer circuit correction. -/
private theorem canonical_turn (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (readings vector nonzero).2.1.2.turn = Lifted.compose routedFilling.turn
      (Lifted.integerTurns common.positive (readings vector nonzero).2.2) := by
  have actual := routedBoundary.canonical_displacement angularBank vector nonzero
    (readings vector nonzero).1 (readings_filled vector nonzero)
    (readings vector nonzero).2.1 (readings_canonical vector nonzero)
  have canonical := (congrArg (fun coordinate => coordinate.2.turn) (readings_canonical vector nonzero)).trans
    (routedBoundary.transport.coordinates_turn angularBank vector nonzero)
  exact canonical.trans (actual.trans (congrArg (fun count => Lifted.compose routedFilling.turn
    (Lifted.integerTurns common.positive count)) (readings_correction vector nonzero).symm))

/-- The exact same-source raw statement keeps both actual paths and their retained integer correction. -/
private def Raw (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) : Prop :=
  let initial := Polygon.Turning.point (common.ray
    (Seam.referenceCorner (owner := Surface.Cube.owner) (Corner.ofCode Surface.Cube.owner 27).face) vector nonzero)
  Basic.chainRaw coordinatePolynomial initial (readings vector nonzero).2.1.2.points -
    Basic.chainRaw coordinatePolynomial initial (readings vector nonzero).1.2.points =
      4 * (readings vector nonzero).2.2

/-- Both actual original raw-four readings retain their same common axes and full computed cut correction. -/
private theorem raw (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) : Raw vector nonzero := by
  have actual := routedBoundary.canonical_raw vector nonzero
    (readings vector nonzero).1 (readings vector nonzero).2.1
  exact actual.trans (congrArg (fun count : Int => 4 * count) (readings_correction vector nonzero).symm)

end ScannedCorrection

namespace AdmittedSegments

open Purelib.Geometry.Rational.Polygon.Turning renaming Realization → CoordinateRealization

/-- Retain the genuinely admitted line-source banks for the same original six-segment cube corner path. -/
private def cornerSources : CoordinateRealization.Sources sewn := CoordinateRealization.sources sewn

/-- Retain the same analytic source construction on the independently scanned original face-period reference. -/
private def referenceSources : CoordinateRealization.Sources reference := CoordinateRealization.sources reference

/-- The genuine source preparations' independent line scans retain the original corner path's signed turn. -/
private theorem corner_turn : CoordinateRealization.Sources.turn sewn cornerSources =
    Lifted.positiveTurn common.positive (Direction.ofPair ⟨0, -1⟩ (by decide)) :=
  (CoordinateRealization.Sources.turn_eq sewn cornerSources).trans sewn_turn

/-- The admitted-source line scans retain the actual corner path's zero cuts and nonzero endpoint phase. -/
private theorem corner_crossings : CoordinateRealization.Sources.crossings sewn cornerSources = 0 :=
  (CoordinateRealization.Sources.crossings_eq sewn cornerSources).trans sewn_winding

/-- The same independent line-source scans retain the original open raw-three normalization. -/
private theorem corner_raw : CoordinateRealization.Sources.raw sewn cornerSources = 3 :=
  (CoordinateRealization.Sources.raw_eq sewn cornerSources).trans sewn_raw

/-- The independent reference source scans retain the same complete original period without losing its circuit. -/
private theorem reference_turn : CoordinateRealization.Sources.turn reference referenceSources =
    Lifted.fullTurn common.positive :=
  (CoordinateRealization.Sources.turn_eq reference referenceSources).trans Cube.reference_turn

/-- The same independent reference source lines retain the actual raw-four period normalization. -/
private theorem reference_raw : CoordinateRealization.Sources.raw reference referenceSources = 4 :=
  (CoordinateRealization.Sources.raw_eq reference referenceSources).trans Cube.reference_raw

/-- Count the same original retained corner realization once before all bounded table factories. -/
private def cornerCount := sewn.length

/-- Count the independently retained reference realization once before all its table factories. -/
private def referenceCount := reference.length

/-- Retain the same actual six corner-source curve pointers in bounded occurrence order. -/
private def cornerCurves := CoordinateRealization.Sources.curveTable sewn cornerSources cornerCount sewn.length_eq

/-- Retain each complete corner preparation beside that same supplied curve table. -/
private def cornerWhole := CoordinateRealization.Sources.preparationTable sewn cornerSources cornerCount
  sewn.length_eq cornerCurves
  (CoordinateRealization.Sources.curveTable_get sewn cornerSources cornerCount sewn.length_eq)

/-- Retain the same independent corner scans under only their exact prepared-edge equations. -/
private def cornerComparisons := CoordinateRealization.Sources.comparisonTable sewn cornerSources cornerCount
  sewn.length_eq cornerCurves
  (CoordinateRealization.Sources.curveTable_get sewn cornerSources cornerCount sewn.length_eq) cornerWhole
  (CoordinateRealization.Sources.preparationTable_get sewn cornerSources cornerCount sewn.length_eq cornerCurves
    (CoordinateRealization.Sources.curveTable_get sewn cornerSources cornerCount sewn.length_eq))

/-- Retain the actual corner source partitions at the same stored endpoint samples. -/
private def cornerPartitions := CoordinateRealization.Sources.partitionTable sewn cornerSources cornerCount
  sewn.length_eq

/-- Retain all genuinely admitted original corner cell banks beside those same curve and partition tables. -/
private def cornerCells := CoordinateRealization.Sources.cellTable sewn cornerSources cornerCount sewn.length_eq
  cornerCurves
  (CoordinateRealization.Sources.curveTable_get sewn cornerSources cornerCount sewn.length_eq) cornerPartitions
  (CoordinateRealization.Sources.partitionTable_get sewn cornerSources cornerCount sewn.length_eq)

/-- The actual six corner-source samples form the original ordered open endpoint word. -/
private theorem corner_path : Purelib.Topology.Chain.PathBoundary.PathEndpoints
    (CoordinateRealization.Sources.initial sewn cornerSources)
    (CoordinateRealization.Sources.terminal sewn cornerSources) sewn.positions Direction.one sewn.terminal :=
  CoordinateRealization.Sources.path sewn cornerSources

/-- The actual saved corner comparison table preserves the full original open lifted turn. -/
private theorem corner_table_turn : Lifted.sum common.positive
    (fun index => (cornerComparisons.get index).traversal.turn) sewn.positions =
    Lifted.positiveTurn common.positive (Direction.ofPair ⟨0, -1⟩ (by decide)) :=
  (CoordinateRealization.Sources.comparisonTable_turn sewn cornerSources cornerCount sewn.length_eq cornerCurves
    (CoordinateRealization.Sources.curveTable_get sewn cornerSources cornerCount sewn.length_eq) cornerWhole
    (CoordinateRealization.Sources.preparationTable_get sewn cornerSources cornerCount sewn.length_eq cornerCurves
      (CoordinateRealization.Sources.curveTable_get sewn cornerSources cornerCount sewn.length_eq))).trans corner_turn

/-- The actual saved corner comparison table retains zero cuts together with its genuine nonzero endpoint phase. -/
private theorem corner_table_crossings : sewn.positions.foldr
    (fun index total => (cornerComparisons.get index).traversal.crossings + total) 0 = 0 :=
  (CoordinateRealization.Sources.comparisonTable_crossings sewn cornerSources cornerCount sewn.length_eq cornerCurves
    (CoordinateRealization.Sources.curveTable_get sewn cornerSources cornerCount sewn.length_eq) cornerWhole
    (CoordinateRealization.Sources.preparationTable_get sewn cornerSources cornerCount sewn.length_eq cornerCurves
      (CoordinateRealization.Sources.curveTable_get sewn cornerSources cornerCount sewn.length_eq))).trans
        corner_crossings

/-- The same original corner occurrence word reads its retained raw-three Cauchy caches. -/
private theorem corner_word_raw : sewn.positions.foldr
    (fun index total => CoordinateRealization.Sources.entryRaw sewn cornerSources index + total) 0 = 3 :=
  (CoordinateRealization.Sources.fold_raw sewn cornerSources).trans corner_raw

/-- Retain the independently computed reference source curves in their original six-corner order. -/
private def referenceCurves := CoordinateRealization.Sources.curveTable reference referenceSources
  referenceCount reference.length_eq

/-- Retain the same complete independent reference preparations beside their supplied curve table. -/
private def referenceWhole := CoordinateRealization.Sources.preparationTable reference referenceSources
  referenceCount reference.length_eq referenceCurves
  (CoordinateRealization.Sources.curveTable_get reference referenceSources
  referenceCount reference.length_eq)

/-- Retain every independent reference scan rather than adopting a corner-path scan. -/
private def referenceComparisons := CoordinateRealization.Sources.comparisonTable reference referenceSources
  referenceCount reference.length_eq
  referenceCurves
  (CoordinateRealization.Sources.curveTable_get reference referenceSources
  referenceCount reference.length_eq) referenceWhole
  (CoordinateRealization.Sources.preparationTable_get reference referenceSources
  referenceCount reference.length_eq referenceCurves
    (CoordinateRealization.Sources.curveTable_get reference referenceSources
  referenceCount reference.length_eq))

/-- Retain the independently computed reference's own ordered source partitions. -/
private def referencePartitions := CoordinateRealization.Sources.partitionTable reference referenceSources
  referenceCount reference.length_eq

/-- Retain the same admitted reference programs, preparations and completed heads in their original cell banks. -/
private def referenceCells := CoordinateRealization.Sources.cellTable reference referenceSources
  referenceCount reference.length_eq referenceCurves
  (CoordinateRealization.Sources.curveTable_get reference referenceSources
  referenceCount reference.length_eq) referencePartitions
  (CoordinateRealization.Sources.partitionTable_get reference referenceSources
  referenceCount reference.length_eq)

/-- The actual independently retained reference samples form their genuine original endpoint path. -/
private theorem reference_path : Purelib.Topology.Chain.PathBoundary.PathEndpoints
    (CoordinateRealization.Sources.initial reference referenceSources)
    (CoordinateRealization.Sources.terminal reference referenceSources)
      reference.positions sewn.terminal reference.terminal :=
  CoordinateRealization.Sources.path reference referenceSources

/-- Original reference geometry closes its retained endpoint word while preserving its nonzero full lift. -/
private theorem reference_terminal : reference.terminal = sewn.terminal := by
  have original := reference.terminal_eq
  have direction := congrArg Lifted.direction (reference.chain_turn.symm.trans Cube.reference_turn)
  rewrite [direction] at original
  exact original.trans (Direction.multiply_one common.positive sewn.terminal)

/-- The same independently retained reference is a genuinely closed source word with its own complete scan. -/
private theorem reference_closed : Purelib.Topology.Chain.PathBoundary.PathEndpoints
    (CoordinateRealization.Sources.initial reference referenceSources)
    (CoordinateRealization.Sources.terminal reference referenceSources)
      reference.positions sewn.terminal sewn.terminal := reference_path.castFinish reference_terminal

/-- The actual independent reference comparison bank retains its full signed period circuit. -/
private theorem reference_table_turn : Lifted.sum common.positive
    (fun index => (referenceComparisons.get index).traversal.turn) reference.positions =
    Lifted.fullTurn common.positive :=
  (CoordinateRealization.Sources.comparisonTable_turn reference referenceSources
  referenceCount reference.length_eq referenceCurves
    (CoordinateRealization.Sources.curveTable_get reference referenceSources
  referenceCount reference.length_eq) referenceWhole
    (CoordinateRealization.Sources.preparationTable_get reference referenceSources
  referenceCount reference.length_eq referenceCurves
      (CoordinateRealization.Sources.curveTable_get reference referenceSources
  referenceCount reference.length_eq))).trans reference_turn

/-- The same closed reference occurrence word retains its actual raw-four normalization. -/
private theorem reference_word_raw : reference.positions.foldr
    (fun index total => CoordinateRealization.Sources.entryRaw reference referenceSources index + total) 0 = 4 :=
  (CoordinateRealization.Sources.fold_raw reference referenceSources).trans reference_raw

namespace Operational

open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement renaming Sources → RefinementSources

open Purelib.Geometry.Rational.Polygon.Turning.Realization.Sources renaming Observation → SourceObservation

open Purelib.Geometry.Rational.Polygon.Turning (point)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Line.Radial
open Line.Radial.Diamond.Source
open Line.Radial.Diamond.Source.Primitive
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- Retain the four genuine canonical diamond curves once for both original source words. -/
private def canonicalCurves : VectorData RationalCurve 4 := vectorOfFn diamondSide

/-- Retain each canonical curve's actual differential and cleared edge once. -/
private def canonicalPreparations : DependentVector fun index => Prepared (canonicalCurves index) 0 1 :=
  DependentVector.ofFn fun index => Prepared.ofCurve (canonicalCurves index) 0 1

/-- Construct the genuine canonical source programs from those same original curves and preparations. -/
private def canonical : Diamond.Source 1 := Diamond.Source.ofPrepared 1 common.positive canonicalCurves
  (vectorOfFn_apply _) canonicalPreparations

/-- Retain the original canonical period producer once beside both endpoint and physical-word comparisons. -/
private def period := canonical.periodProgram

/-- Retain the completed output head of every same canonical quarter program once. -/
private def quarterOutputs : VectorData CoherentNamed 4 := vectorOfFn fun index => (canonical.programs index).output

/-- Each retained canonical head belongs to its exact original quarter program. -/
private theorem quarterOutputs_original (index : Fin 4) :
    quarterOutputs index = (canonical.programs index).output := vectorOfFn_apply _ index

/-- Retain both original canonical whole readings from the same four supplied output heads and program pointers. -/
private def periodFolds : CoherentNamed × GeometricApproximation :=
  (Sum.sumList [quarterOutputs 0, quarterOutputs 1, quarterOutputs 2, quarterOutputs 3],
    RefinementProgram.geometricSum canonical.word)

/-- The retained canonical output fold is the exact original program-output sum. -/
private theorem periodFolds_output : periodFolds.1 = RefinementProgram.outputSum canonical.word := by
  rewrite [RefinementProgram.outputSum_eq_sumList]
  change Sum.sumList [quarterOutputs 0, quarterOutputs 1, quarterOutputs 2, quarterOutputs 3] =
    Sum.sumList [(canonical.programs 0).output, (canonical.programs 1).output,
      (canonical.programs 2).output, (canonical.programs 3).output]
  rewrite [quarterOutputs_original 0, quarterOutputs_original 1, quarterOutputs_original 2, quarterOutputs_original 3]
  rfl

/-- Retain a genuine canonical prefix for the actual initial corner ray. -/
private def initialPrefix := Endpoint.Prefix.ofDirection canonical (Direction.one : Direction 1)

/-- Retain the same genuine endpoint prefix for the corner terminal and both closed-reference anchors. -/
private def terminalPrefix := Endpoint.Prefix.ofDirection canonical sewn.terminal

/-- Retain the completed genuine initial-prefix output once. -/
private def initialOutput := initialPrefix.program.output

/-- Retain the completed shared terminal-prefix output once. -/
private def terminalOutput := terminalPrefix.program.output

/-- Retain both original initial-prefix folds from the saved quarter and prefix heads. -/
private def initialRaw := Endpoint.folds canonical initialPrefix.quadrant initialPrefix.program
  quarterOutputs initialOutput

/-- Retain both original shared-terminal folds from the same saved heads and genuine prefix program. -/
private def terminalRaw := Endpoint.folds canonical terminalPrefix.quadrant terminalPrefix.program
  quarterOutputs terminalOutput

/-- Retain the actual included-cut correction of the initial endpoint against the same original period. -/
private def initialFold := Endpoint.ofFolds initialPrefix.quadrant initialPrefix.time initialRaw periodFolds

/-- Retain the actual included-cut correction of the shared terminal anchor against that same period. -/
private def terminalFold := Endpoint.ofFolds terminalPrefix.quadrant terminalPrefix.time terminalRaw periodFolds

/-- Adopt the same actual initial prefix, completed head and both retained cut-corrected endpoint folds. -/
private def initialObserved : Endpoint.Observation canonical periodFolds (Direction.one : Direction 1) :=
  Endpoint.Observation.ofCaches initialPrefix initialOutput rfl initialRaw
    (Endpoint.folds_output canonical initialPrefix.quadrant initialPrefix.program
      quarterOutputs initialOutput quarterOutputs_original rfl)
    (Endpoint.folds_geometric canonical initialPrefix.quadrant initialPrefix.program quarterOutputs initialOutput)
    initialFold rfl

/-- Adopt the shared original terminal anchor without constructing another prefix or endpoint fold. -/
private def terminalObserved : Endpoint.Observation canonical periodFolds sewn.terminal :=
  Endpoint.Observation.ofCaches terminalPrefix terminalOutput rfl terminalRaw
    (Endpoint.folds_output canonical terminalPrefix.quadrant terminalPrefix.program
      quarterOutputs terminalOutput quarterOutputs_original rfl)
    (Endpoint.folds_geometric canonical terminalPrefix.quadrant terminalPrefix.program quarterOutputs terminalOutput)
    terminalFold rfl

/-- Exact cache adoption keeps the same complete original initial endpoint structure. -/
private theorem initialObserved_original : initialObserved =
  ⟨initialPrefix, initialOutput, rfl,
    initialRaw, Endpoint.folds_output canonical initialPrefix.quadrant initialPrefix.program
      quarterOutputs initialOutput quarterOutputs_original rfl,
    Endpoint.folds_geometric canonical initialPrefix.quadrant initialPrefix.program quarterOutputs initialOutput,
    initialFold, rfl⟩ :=
  Endpoint.Observation.ofCaches_original initialPrefix initialOutput rfl initialRaw
    (Endpoint.folds_output canonical initialPrefix.quadrant initialPrefix.program
      quarterOutputs initialOutput quarterOutputs_original rfl)
    (Endpoint.folds_geometric canonical initialPrefix.quadrant initialPrefix.program quarterOutputs initialOutput)
    initialFold rfl

/-- The typed initial observation reads its same retained original included-cut fold. -/
private theorem initialObserved_fold : initialObserved.fold = initialFold :=
  (Endpoint.Observation.ofCaches_readback initialPrefix initialOutput rfl initialRaw
    (Endpoint.folds_output canonical initialPrefix.quadrant initialPrefix.program
      quarterOutputs initialOutput quarterOutputs_original rfl)
    (Endpoint.folds_geometric canonical initialPrefix.quadrant initialPrefix.program quarterOutputs initialOutput)
    initialFold rfl).2.2.2

/-- Exact cache adoption keeps the same complete original terminal endpoint structure. -/
private theorem terminalObserved_original : terminalObserved =
  ⟨terminalPrefix, terminalOutput, rfl,
    terminalRaw, Endpoint.folds_output canonical terminalPrefix.quadrant terminalPrefix.program
      quarterOutputs terminalOutput quarterOutputs_original rfl,
    Endpoint.folds_geometric canonical terminalPrefix.quadrant terminalPrefix.program quarterOutputs terminalOutput,
    terminalFold, rfl⟩ :=
  Endpoint.Observation.ofCaches_original terminalPrefix terminalOutput rfl terminalRaw
    (Endpoint.folds_output canonical terminalPrefix.quadrant terminalPrefix.program
      quarterOutputs terminalOutput quarterOutputs_original rfl)
    (Endpoint.folds_geometric canonical terminalPrefix.quadrant terminalPrefix.program quarterOutputs terminalOutput)
    terminalFold rfl

/-- The typed terminal observation reads its same retained original included-cut fold. -/
private theorem terminalObserved_fold : terminalObserved.fold = terminalFold :=
  (Endpoint.Observation.ofCaches_readback terminalPrefix terminalOutput rfl terminalRaw
    (Endpoint.folds_output canonical terminalPrefix.quadrant terminalPrefix.program
      quarterOutputs terminalOutput quarterOutputs_original rfl)
    (Endpoint.folds_geometric canonical terminalPrefix.quadrant terminalPrefix.program quarterOutputs terminalOutput)
    terminalFold rfl).2.2.2

/-- Retain the original corner cell-bank radial matrices in the same bounded row order. -/
private def cornerMatrices := CellPrograms.matrixRows cornerCells

/-- Retain the original corner cell-bank restricted matrices in the same bounded row order. -/
private def cornerRestrictions := CellPrograms.restrictionRows cornerCells

/-- Retain the original corner cell-bank radial floors in the same bounded row order. -/
private def cornerMinima := CellPrograms.minimumRows cornerCells

/-- Retain the original corner cell-bank physical preparations in the same bounded row order. -/
private def cornerPhysical := CellPrograms.physicalRows cornerCells

/-- Retain the original corner cell-bank source programs in the same bounded row order. -/
private def cornerPrograms := CellPrograms.programRows cornerCells

/-- Retain the original corner cell-bank completed output heads in the same bounded row order. -/
private def cornerHeads := CellPrograms.headRows cornerCells

/-- Each same corner matrix row reads its complete original cell-bank matrix cache. -/
private theorem cornerMatrices_read (entry : Fin sewn.length)
    (cell : Fin (cornerPartitions.get entry).count) :
    (cornerMatrices.get entry) cell = CellPrograms.matrix (cornerCells.get entry) cell := by
  change ((CellPrograms.matrixRows cornerCells).get entry) cell = _
  rewrite (config := {transparency := .default}) [CellPrograms.matrixRows_get]
  exact CellPrograms.matrices_get _ cell

/-- Retain the same complete corner projected preparations beside those exact original matrix rows. -/
private def cornerProjected := CellPrograms.projectionRows cornerCells cornerMatrices cornerMatrices_read

/-- The saved corner heads are outputs of the same original admitted program pointers. -/
private theorem cornerHeads_read (entry : Fin sewn.length)
    (cell : Fin (cornerPartitions.get entry).count) :
    (cornerHeads.get entry) cell = ((cornerPrograms.get entry) cell).output := by
  change ((CellPrograms.headRows cornerCells).get entry) cell =
    (((CellPrograms.programRows cornerCells).get entry) cell).output
  rewrite (config := {transparency := .default}) [CellPrograms.headRows_get, CellPrograms.programRows_get]
  exact CellPrograms.heads_original _ cell

/-- Retain every actual corner bounded cell in the same original signed word occurrence order. -/
private def cornerOccurrences := wordCells
  (point := point) (starts := CoordinateRealization.Sources.initial sewn cornerSources)
  (finishes := CoordinateRealization.Sources.terminal sewn cornerSources)
  cornerPartitions sewn.positions

/-- Retain both original whole corner source readings from the saved programs and completed heads. -/
private def cornerFolds := CellPrograms.wordFolds (partitions := cornerPartitions)
  cornerPrograms cornerHeads cornerOccurrences

/-- Retain the original reference cell-bank radial matrices in the same bounded row order. -/
private def referenceMatrices := CellPrograms.matrixRows referenceCells

/-- Retain the original reference cell-bank restricted matrices in the same bounded row order. -/
private def referenceRestrictions := CellPrograms.restrictionRows referenceCells

/-- Retain the original reference cell-bank radial floors in the same bounded row order. -/
private def referenceMinima := CellPrograms.minimumRows referenceCells

/-- Retain the original reference cell-bank physical preparations in the same bounded row order. -/
private def referencePhysical := CellPrograms.physicalRows referenceCells

/-- Retain the original reference cell-bank source programs in the same bounded row order. -/
private def referencePrograms := CellPrograms.programRows referenceCells

/-- Retain the original reference cell-bank completed output heads in the same bounded row order. -/
private def referenceHeads := CellPrograms.headRows referenceCells

/-- Each same reference matrix row reads its complete original cell-bank matrix cache. -/
private theorem referenceMatrices_read (entry : Fin reference.length)
    (cell : Fin (referencePartitions.get entry).count) :
    (referenceMatrices.get entry) cell = CellPrograms.matrix (referenceCells.get entry) cell := by
  change ((CellPrograms.matrixRows referenceCells).get entry) cell = _
  rewrite (config := {transparency := .default}) [CellPrograms.matrixRows_get]
  exact CellPrograms.matrices_get _ cell

/-- Retain the same complete reference projected preparations beside those exact original matrix rows. -/
private def referenceProjected := CellPrograms.projectionRows referenceCells referenceMatrices referenceMatrices_read

/-- The saved reference heads are outputs of the same original admitted program pointers. -/
private theorem referenceHeads_read (entry : Fin reference.length)
    (cell : Fin (referencePartitions.get entry).count) :
    (referenceHeads.get entry) cell = ((referencePrograms.get entry) cell).output := by
  change ((CellPrograms.headRows referenceCells).get entry) cell =
    (((CellPrograms.programRows referenceCells).get entry) cell).output
  rewrite (config := {transparency := .default}) [CellPrograms.headRows_get, CellPrograms.programRows_get]
  exact CellPrograms.heads_original _ cell

/-- Retain every actual reference bounded cell in the same original signed word occurrence order. -/
private def referenceOccurrences := wordCells
  (point := point) (starts := CoordinateRealization.Sources.initial reference referenceSources)
  (finishes := CoordinateRealization.Sources.terminal reference referenceSources)
  referencePartitions reference.positions

/-- Retain both original whole reference source readings from the saved programs and completed heads. -/
private def referenceFolds := CellPrograms.wordFolds (partitions := referencePartitions)
  referencePrograms referenceHeads referenceOccurrences

/-- Retain the same complete corner source tables, row pointers, occurrences and both whole observations. -/
private def CornerObservation : Type 3 :=
  SourceObservation sewn cornerSources cornerCount sewn.length_eq

/-- Adopt the same original cached source data at its exact retained dependent family. -/
private def cornerObserved : CornerObservation :=
  SourceObservation.ofCaches
    (original := sewn) (sources := cornerSources) (count := cornerCount)
    (countOriginal := sewn.length_eq)
    ⟨cornerCurves, CoordinateRealization.Sources.curveTable_get sewn cornerSources
        cornerCount sewn.length_eq⟩
    ⟨cornerWhole, CoordinateRealization.Sources.preparationTable_get sewn cornerSources
        cornerCount sewn.length_eq cornerCurves
        (CoordinateRealization.Sources.curveTable_get sewn cornerSources cornerCount sewn.length_eq)⟩
    ⟨cornerComparisons, rfl⟩
    ⟨cornerPartitions, CoordinateRealization.Sources.partitionTable_get sewn cornerSources
        cornerCount sewn.length_eq⟩
    ⟨cornerCells, rfl⟩
    ⟨cornerMatrices, rfl⟩
    ⟨cornerRestrictions, rfl⟩
    ⟨cornerMinima, rfl⟩
    ⟨cornerPhysical, rfl⟩
    ⟨cornerProjected, rfl⟩
    ⟨cornerPrograms, rfl⟩
    ⟨cornerHeads, rfl⟩
    ⟨cornerOccurrences, rfl⟩
    ⟨cornerFolds,
        CellPrograms.wordFolds_output (partitions := cornerPartitions)
          cornerPrograms cornerHeads cornerHeads_read cornerOccurrences,
        CellPrograms.wordFolds_geometric (partitions := cornerPartitions)
          cornerPrograms cornerHeads cornerOccurrences⟩

/-- Retain the same complete reference source tables, row pointers, occurrences and both whole observations. -/
private def ReferenceObservation : Type 3 :=
  SourceObservation reference referenceSources referenceCount reference.length_eq

/-- Adopt the same original cached source data at its exact retained dependent family. -/
private def referenceObserved : ReferenceObservation :=
  SourceObservation.ofCaches
    (original := reference) (sources := referenceSources) (count := referenceCount)
    (countOriginal := reference.length_eq)
    ⟨referenceCurves, CoordinateRealization.Sources.curveTable_get reference referenceSources
        referenceCount reference.length_eq⟩
    ⟨referenceWhole, CoordinateRealization.Sources.preparationTable_get reference referenceSources
        referenceCount reference.length_eq referenceCurves
        (CoordinateRealization.Sources.curveTable_get reference referenceSources referenceCount reference.length_eq)⟩
    ⟨referenceComparisons, rfl⟩
    ⟨referencePartitions, CoordinateRealization.Sources.partitionTable_get reference referenceSources
        referenceCount reference.length_eq⟩
    ⟨referenceCells, rfl⟩
    ⟨referenceMatrices, rfl⟩
    ⟨referenceRestrictions, rfl⟩
    ⟨referenceMinima, rfl⟩
    ⟨referencePhysical, rfl⟩
    ⟨referenceProjected, rfl⟩
    ⟨referencePrograms, rfl⟩
    ⟨referenceHeads, rfl⟩
    ⟨referenceOccurrences, rfl⟩
    ⟨referenceFolds,
        CellPrograms.wordFolds_output (partitions := referencePartitions)
          referencePrograms referenceHeads referenceHeads_read referenceOccurrences,
        CellPrograms.wordFolds_geometric (partitions := referencePartitions)
          referencePrograms referenceHeads referenceOccurrences⟩

/-- The original saved corner source is its true endpoint residual plus the independent signed count of one period.

Both endpoint prefixes and all period folds are genuine original sources.
The same physical cell programs, admissions, completed heads and geometric
fold determine this operational comparison; no desired integral or count
reading is supplied.
-/
private def corner_output : NamedEquivalent cornerFolds.1.name
    (CoherentNamed.add (subtractName terminalFold.1 initialFold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        (wordCrossings cornerComparisons sewn.positions : Canonical)) periodFolds.1)).name :=
  SourceObservation.reading_ofFolds
    (original := sewn) (sources := cornerSources) (count := cornerCount) (countOriginal := sewn.length_eq)
    cornerObserved canonical periodFolds periodFolds_output rfl quarterOutputs quarterOutputs_original
    initialObserved terminalObserved cornerFolds.1 initialFold.1 terminalFold.1
    (wordCrossings cornerComparisons sewn.positions) rfl
    (congrArg Prod.fst initialObserved_fold) (congrArg Prod.fst terminalObserved_fold) rfl

/-- The original saved reference source is its true endpoint residual plus the independent signed count of one period.

Both endpoint prefixes and all period folds are genuine original sources.
The same physical cell programs, admissions, completed heads and geometric
fold determine this operational comparison; no desired integral or count
reading is supplied.
-/
private def reference_output : NamedEquivalent referenceFolds.1.name
    (CoherentNamed.add (subtractName terminalFold.1 terminalFold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        (wordCrossings referenceComparisons reference.positions : Canonical)) periodFolds.1)).name :=
  SourceObservation.reading_ofFolds
    (original := reference) (sources := referenceSources) (count := referenceCount)
    (countOriginal := reference.length_eq) referenceObserved canonical periodFolds periodFolds_output rfl
    quarterOutputs quarterOutputs_original terminalObserved (terminalObserved.cast reference_terminal.symm)
    referenceFolds.1 terminalFold.1 terminalFold.1 (wordCrossings referenceComparisons reference.positions)
    rfl (congrArg Prod.fst terminalObserved_fold)
    (congrArg Prod.fst ((Endpoint.Observation.cast_fold reference_terminal.symm terminalObserved).trans
      terminalObserved_fold)) rfl

/-- Retain each missing genuine reversed corner source producer once beside its same original source row. -/
private def reverseCornerPrograms := CellPrograms.reverseProgramRows (partitions := cornerPartitions) cornerPrograms

/-- Retain the completed output of each same reversed producer once for every repeated occurrence. -/
private def reverseCornerHeads := CellPrograms.programHeadRows (partitions := cornerPartitions) reverseCornerPrograms

/-- Retain the complete backward corner cell-occurrence order from the same supplied source word. -/
private def reverseCornerOccurrences := cornerOccurrences.reverse

/-- Retain both reversed source readings from the same backward word, program pointers and saved heads. -/
private def reverseCornerFolds := CellPrograms.wordFolds (partitions := cornerPartitions)
  reverseCornerPrograms reverseCornerHeads reverseCornerOccurrences

/-- The reversed corner source negates the saved original output without replacing either scan or whole fold. -/
private def reverseCorner_output : NamedEquivalent reverseCornerFolds.1.name
    (CoherentNamed.neg cornerFolds.1).name :=
  CellPrograms.reversed_output_ofObservations (partitions := cornerPartitions)
    cornerPrograms reverseCornerPrograms (fun _ => rfl) cornerHeads reverseCornerHeads
    (fun occurrence => cornerHeads_read occurrence.1 occurrence.2)
    (fun occurrence => CellPrograms.programHeadRows_get (partitions := cornerPartitions)
      reverseCornerPrograms occurrence.1 occurrence.2)
    cornerOccurrences reverseCornerOccurrences rfl cornerFolds.1 reverseCornerFolds.1
    cornerFolds.2 reverseCornerFolds.2
    (CellPrograms.wordFolds_output (partitions := cornerPartitions)
      cornerPrograms cornerHeads cornerHeads_read cornerOccurrences)
    (CellPrograms.wordFolds_output (partitions := cornerPartitions)
      reverseCornerPrograms reverseCornerHeads
      (fun entry cell => CellPrograms.programHeadRows_get (partitions := cornerPartitions)
        reverseCornerPrograms entry cell) reverseCornerOccurrences)
    (CellPrograms.wordFolds_geometric (partitions := cornerPartitions)
      cornerPrograms cornerHeads cornerOccurrences)
    (CellPrograms.wordFolds_geometric (partitions := cornerPartitions)
      reverseCornerPrograms reverseCornerHeads reverseCornerOccurrences)

/-- Reversal retains the actual endpoint-prefix correction and the original independently scanned period. -/
private def reverseCorner_period : NamedEquivalent reverseCornerFolds.1.name
    (CoherentNamed.neg
      (CoherentNamed.add (subtractName terminalFold.1 initialFold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (wordCrossings cornerComparisons sewn.positions : Canonical)) periodFolds.1))).name :=
  reverseCorner_output.trans (coherentNeg_respects _ _ corner_output)

open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

/-- The actual backward source preserves its swapped original anchors and negated independent scan coefficient. -/
private def reverseCorner_endpoint_period : NamedEquivalent reverseCornerFolds.1.name
    (CoherentNamed.add (subtractName initialFold.1 terminalFold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        (-(wordCrossings cornerComparisons sewn.positions : Canonical))) periodFolds.1)).name :=
  reverseCorner_period.trans (Endpoint.reverseAnchored initialFold.1 terminalFold.1 periodFolds.1
    (wordCrossings cornerComparisons sewn.positions : Canonical))

/-- The reversed programs admit the complementary coefficients of their same retained physical cells. -/
private theorem reverseCorner_admitted
    (occurrence : CellOccurrence (point := point)
      (starts := CoordinateRealization.Sources.initial sewn cornerSources)
      (finishes := CoordinateRealization.Sources.terminal sewn cornerSources) cornerPartitions) :
    ((reverseCornerPrograms.get occurrence.1) occurrence.2).Admits
      (fun time => -(((cornerPhysical.get occurrence.1).get occurrence.2).turningCoefficient 1 (1 - time))) := by
  apply CellPrograms.reverseProgramRows_admitted (partitions := cornerPartitions) cornerPrograms
    (fun entry time => ((cornerPhysical.get entry.1).get entry.2).turningCoefficient 1 time)
  intro entry
  change ((CellPrograms.programRows cornerCells).get entry.1 entry.2).Admits
    ((((CellPrograms.physicalRows cornerCells).get entry.1).get entry.2).turningCoefficient 1)
  rewrite [CellPrograms.programRows_get, CellPrograms.physicalRows_get]
  exact CellPrograms.programs_admitted (cornerCells.get entry.1) entry.2

/-- Retain the independently scanned reference refinement with its genuine closed terminal ray. -/
private def defectReference := (Refinement.ofOriginal reference).cast rfl reference_terminal

/-- Retain the genuine complete backward corner refinement and all its same original positive segment scans. -/
private def defectCorner := (Refinement.ofOriginal sewn).reverse

/-- Retain the actual joined reference and descending corner coordinate word at their same physical endpoint ray. -/
private def defectCoordinates := defectReference.append defectCorner

/-- The independent source-table cut fold equals the same reference realization's complete original scanner reading. -/
private theorem reference_count : wordCrossings referenceComparisons reference.positions = reference.chain.crossings :=
  (wordCrossings_eq referenceComparisons reference.positions).trans
    ((CoordinateRealization.Sources.comparisonTable_crossings reference referenceSources
    referenceCount reference.length_eq referenceCurves
    (CoordinateRealization.Sources.curveTable_get reference referenceSources referenceCount reference.length_eq)
    referenceWhole
    (CoordinateRealization.Sources.preparationTable_get reference referenceSources referenceCount reference.length_eq
      referenceCurves
      (CoordinateRealization.Sources.curveTable_get reference referenceSources referenceCount
        reference.length_eq))).trans
        (CoordinateRealization.Sources.crossings_eq reference referenceSources))

/-- The independent physical source-table cut fold equals the same corner realization's complete original scan. -/
private theorem corner_count : wordCrossings cornerComparisons sewn.positions = sewn.chain.crossings :=
  (wordCrossings_eq cornerComparisons sewn.positions).trans
    ((CoordinateRealization.Sources.comparisonTable_crossings sewn cornerSources cornerCount sewn.length_eq cornerCurves
    (CoordinateRealization.Sources.curveTable_get sewn cornerSources cornerCount sewn.length_eq) cornerWhole
    (CoordinateRealization.Sources.preparationTable_get sewn cornerSources cornerCount sewn.length_eq cornerCurves
      (CoordinateRealization.Sources.curveTable_get sewn cornerSources cornerCount sewn.length_eq))).trans
        (CoordinateRealization.Sources.crossings_eq sewn cornerSources))

/-- Original joining and genuine reversal derive the complete signed count of the retained physical defect word. -/
private theorem defect_coordinates_count : defectCoordinates.crossings =
    wordCrossings referenceComparisons reference.positions + -(wordCrossings cornerComparisons sewn.positions) := by
  dsimp only [defectCoordinates, defectReference, defectCorner]
  rewrite [Refinement.crossings_append, Refinement.crossings_cast, Refinement.crossings_reverse,
    Refinement.crossings_ofOriginal, Refinement.crossings_ofOriginal, reference_count, corner_count]
  rfl

/-- The exact scalar period coefficient comes from the actual original signed scanner, with its full integer sign. -/
private theorem defect_coefficient :
    ((defectCoordinates.crossings : Int) : Canonical) =
      (wordCrossings referenceComparisons reference.positions : Canonical) +
        -(wordCrossings cornerComparisons sewn.positions : Canonical) := by
  rewrite [defect_coordinates_count, Purelib.Algebra.Ring.IntCast.add]
  exact congrArg (fun value : Canonical =>
    (wordCrossings referenceComparisons reference.positions : Canonical) + value)
      (Purelib.Algebra.Ring.IntCast.neg (wordCrossings cornerComparisons sewn.positions))

/-- Retain every missing backward physical cell preparation once with its actual swapped source interval. -/
private def reverseCornerPhysical := CellPrograms.reversePhysicalRows (partitions := cornerPartitions) cornerPhysical

/-- The exact backward observation retains the same original source bank and all actual backward cache parents. -/
private def CornerReversed : Type 2 := SourceObservation.Reversed cornerObserved

/-- Adopt the same already retained backward program, preparation, head, occurrence and whole-fold caches. -/
private def reverseCornerObserved : CornerReversed :=
  { programs := reverseCornerPrograms
    physical := reverseCornerPhysical
    heads := reverseCornerHeads
    occurrences := reverseCornerOccurrences
    folds := reverseCornerFolds
    laws :=
      { programs_eq := rfl
        physical_eq := rfl
        heads_eq := fun entry cell =>
          CellPrograms.programHeadRows_get (partitions := cornerPartitions) reverseCornerPrograms entry cell
        occurrences_eq := rfl
        folds_output := CellPrograms.wordFolds_output (partitions := cornerPartitions)
          reverseCornerPrograms reverseCornerHeads
          (fun entry cell => CellPrograms.programHeadRows_get (partitions := cornerPartitions)
            reverseCornerPrograms entry cell) reverseCornerOccurrences
        folds_geometric := CellPrograms.wordFolds_geometric (partitions := cornerPartitions)
          reverseCornerPrograms reverseCornerHeads reverseCornerOccurrences } }

/-- The reversed programs admit the actual same backward physical preparations by genuine coefficient reversal. -/
private theorem reverseCorner_physical_admitted
    (occurrence : CellOccurrence (point := point)
      (starts := CoordinateRealization.Sources.initial sewn cornerSources)
      (finishes := CoordinateRealization.Sources.terminal sewn cornerSources) cornerPartitions) :
    ((reverseCornerPrograms.get occurrence.1) occurrence.2).Admits
      (((reverseCornerPhysical.get occurrence.1).get occurrence.2).turningCoefficient 1) :=
  (SourceObservation.Reversed.admitted
    (actual := cornerObserved) reverseCornerObserved occurrence.1 occurrence.2).congr (fun time _ _ =>
      SourceObservation.Reversed.coefficient_apply
        (actual := cornerObserved) reverseCornerObserved occurrence.1 occurrence.2 time)

/-- Retain the same start anchor after the exact endpoint transport of the original reference refinement. -/
private def sourceStart : Endpoint.Observation canonical periodFolds sewn.terminal := terminalObserved.cast rfl

/-- Retain the exact shared middle anchor through both genuine reference-terminal index transports. -/
private def sourceMiddle : Endpoint.Observation canonical periodFolds sewn.terminal :=
  (terminalObserved.cast reference_terminal.symm).cast reference_terminal

/-- The original reference leaf retains its exact complete saved source and endpoint anchors. -/
private def ReferenceSourceLeaf := RefinementSources canonical periodFolds false
  (Refinement.ofOriginal reference) terminalObserved (terminalObserved.cast reference_terminal.symm)

/-- Adopt the same original forward reference cache without constructing another source table or fold. -/
private def referenceSourceLeaf : ReferenceSourceLeaf := RefinementSources.ofForward
  (canonical := canonical) (period := periodFolds) (negative := false)
  reference reference.points rfl terminalObserved (terminalObserved.cast reference_terminal.symm)
  (RefinementSources.Original.forward referenceSources ⟨referenceCount, reference.length_eq⟩ referenceObserved)

/-- The corner leaf adopts both genuine orientations of its same original physical source rows. -/
private def cornerSourceLeaf := RefinementSources.ofForward
  (canonical := canonical) (period := periodFolds) (negative := true)
  sewn sewn.points rfl initialObserved sourceMiddle
  (RefinementSources.Original.backward cornerSources ⟨cornerCount, sewn.length_eq⟩
    cornerObserved reverseCornerObserved)

/-- The actual reversed corner refinement adopts the same complementary source tree and shared anchors. -/
private def CornerSourceTree :=
  RefinementSources canonical periodFolds false defectCorner sourceMiddle initialObserved

/-- Retain the same complementary corner source tree at its genuine reversed path. -/
private def cornerSourceTree : CornerSourceTree :=
  RefinementSources.ofReversed (canonical := canonical) (period := periodFolds) (negative := false)
    (Refinement.ofOriginal sewn) _ rfl sourceMiddle initialObserved cornerSourceLeaf

/-- The exact retained signed source family belongs to the original joined geometric defect refinement. -/
private def DefectSources :=
  RefinementSources canonical periodFolds false defectCoordinates sourceStart initialObserved

/-- Join the retained banks through the genuine reference endpoint meeting and the same original whole path. -/
private def defectSources : DefectSources :=
  RefinementSources.ofJoinedCast (parameter := (1 : Rational)) (positive := common.positive)
    (canonical := canonical) (period := periodFolds) (negative := false)
    (first := sewn.terminal) (middle := reference.terminal) (otherMiddle := sewn.terminal)
    (last := (Direction.one : Direction 1)) (leftVertices := reference.points)
    (rightVertices := Polygon.Chain.reversedTargets (point (Direction.one : Direction 1)) sewn.points)
    (Refinement.ofOriginal reference) defectCorner reference_terminal
    terminalObserved (terminalObserved.cast reference_terminal.symm) initialObserved
    sourceStart sourceMiddle rfl rfl referenceSourceLeaf cornerSourceTree defectCoordinates rfl

/-- Retain the exact result family of the original recursive signed-source interpreter. -/
private def DefectObservation :=
  RefinementSources.Observation (canonical := canonical) (period := periodFolds) (negative := false)
    (firstAnchor := sourceStart) (lastAnchor := initialObserved) defectCoordinates defectSources

/-- Retain the complete actual reference child observation at the original joined source anchor. -/
private def defectReferenceObserved :=
  RefinementSources.prepare canonical periodFolds periodFolds_output rfl quarterOutputs quarterOutputs_original
    (negative := false) (firstAnchor := sourceStart) (lastAnchor := defectSources.middleAnchor)
    defectReference defectSources.left

/-- Retain the complete actual reversed corner observation at that same complete middle endpoint. -/
private def defectCornerObserved :=
  RefinementSources.prepare canonical periodFolds periodFolds_output rfl quarterOutputs quarterOutputs_original
    (negative := false) (firstAnchor := defectSources.middleAnchor) (lastAnchor := initialObserved)
    defectCorner defectSources.right

/-- The whole defect adopts both retained completed children without another source or endpoint preparation. -/
private def defectObserved : DefectObservation :=
  RefinementSources.Observation.ofJoined defectReference defectCorner _ rfl sourceStart initialObserved
    defectSources defectReferenceObserved defectCornerObserved

/-- Completed-child adoption equals the complete original recursive defect observation. -/
private theorem defectObserved_original : defectObserved =
    RefinementSources.prepare canonical periodFolds periodFolds_output rfl quarterOutputs quarterOutputs_original
      (negative := false) (firstAnchor := sourceStart) (lastAnchor := initialObserved)
      defectCoordinates defectSources :=
  (RefinementSources.Observation.prepare_joined (canonical := canonical) (period := periodFolds) periodFolds_output rfl
    quarterOutputs quarterOutputs_original defectReference defectCorner _ rfl sourceStart initialObserved
    defectSources).symm

/-- Read the same completed recursive source output without rebuilding any program, head or whole fold. -/
private def defectOutput : CoherentNamed :=
  RefinementSources.Observation.output (canonical := canonical) (period := periodFolds) (negative := false)
    (path := defectCoordinates) (firstAnchor := sourceStart) (lastAnchor := initialObserved)
    (actual := defectSources) defectObserved

/-- The actual signed physical source retains its endpoint anchors and its own complete independent coordinate count. -/
private def defect_scanned_period : NamedEquivalent defectOutput.name
    (CoherentNamed.add (subtractName initialFold.1 terminalFold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (defectCoordinates.crossings : Canonical))
        periodFolds.1)).name :=
  RefinementSources.Observation.reading_ofFolds
    (canonical := canonical) (period := periodFolds) (negative := false)
    (path := defectCoordinates) (firstAnchor := sourceStart) (lastAnchor := initialObserved)
    (actual := defectSources) defectObserved defectOutput terminalFold.1 initialFold.1
    defectCoordinates.crossings rfl
    (congrArg Prod.fst ((Endpoint.Observation.cast_fold rfl terminalObserved).trans terminalObserved_fold))
    (congrArg Prod.fst initialObserved_fold) rfl

/-- The actual joined source keeps its genuine endpoint residual and the difference of both independent cut counts. -/
private def defect_endpoint_period : NamedEquivalent defectOutput.name
    (CoherentNamed.add (subtractName initialFold.1 terminalFold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        ((wordCrossings referenceComparisons reference.positions : Canonical) +
          -(wordCrossings cornerComparisons sewn.positions : Canonical))) periodFolds.1)).name :=
  Eq.ndrec (motive := fun amount : Canonical => NamedEquivalent defectOutput.name
    (CoherentNamed.add (subtractName initialFold.1 terminalFold.1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact amount) periodFolds.1)).name)
    defect_scanned_period defect_coefficient

/-- The same retained signed coordinate word keeps its exact endpoint quarter phases and raw-four convention. -/
private theorem defect_scanned_raw :
    Basic.chainRaw coordinatePolynomial (point sewn.terminal) defectCoordinates.points =
    Polygon.Turning.vertexQuarterPhase coordinatePolynomial (point (Direction.one : Direction 1)) -
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial (point sewn.terminal) + 4 * defectCoordinates.crossings :=
  (RefinementSources.Observation.raw (canonical := canonical) (period := periodFolds) (negative := false)
    (path := defectCoordinates) (firstAnchor := sourceStart) (lastAnchor := initialObserved)
    (actual := defectSources) defectObserved).trans
    (congrArg (fun cuts : Int =>
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial (point (Direction.one : Direction 1)) -
        Polygon.Turning.vertexQuarterPhase coordinatePolynomial (point sewn.terminal) + 4 * cuts)
      (RefinementSources.Observation.crossings_original (canonical := canonical) (period := periodFolds)
        (negative := false) (path := defectCoordinates) (firstAnchor := sourceStart) (lastAnchor := initialObserved)
        (actual := defectSources) defectObserved))

end Operational

end AdmittedSegments

namespace ScannedCorrection

open AdmittedSegments.Operational
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement renaming Sources → RefinementSources

/-- The same supplied coordinate tuple is the original general realizer producer's complete result. -/
private theorem readings_original (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    readings vector nonzero = routedBoundary.readings angularBank vector nonzero :=
  (routedBoundary.readings_eq angularBank vector nonzero).symm

/-- The actual routed pair retains its original coordinate tuple and complete common-anchor source observations. -/
private abbrev SourceReadings (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :=
  routedBoundary.SourceObservation angularBank canonical periodFolds vector nonzero

/-- Adopt the same saved original tuple once through the reusable realizer source producer. -/
private def sourceReadings (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) : SourceReadings vector nonzero :=
  routedBoundary.sourceObservationOfReadings angularBank canonical periodFolds periodFolds_output rfl
    quarterOutputs quarterOutputs_original vector nonzero ⟨readings vector nonzero, readings_original vector nonzero⟩

/-- The original realizer source law derives the full signed correction of the same routed coordinate pair. -/
private def source_reading (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : SourceReadings vector nonzero) : NamedEquivalent actual.2.output.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (actual.1.val.2.2 : Canonical)) periodFolds.1).name :=
  routedBoundary.sourceObservation_reading angularBank canonical periodFolds vector nonzero actual

/-- Every nonzero routed input constructs genuine source observations for its retained paths and computed correction. -/
example (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    let actual := sourceReadings vector nonzero
    NamedEquivalent actual.2.output.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (actual.1.val.2.2 : Canonical)) periodFolds.1).name :=
  source_reading vector nonzero (sourceReadings vector nonzero)

end ScannedCorrection

namespace AllLinks

open AdmittedSegments.Operational
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Source

/-- Construct only the missing original total-expression path on the same actual cube metric and frame bank. -/
private def eulerReference := Expression.Source.reference common

/-- The same genuine source kernel and period interpret the independent cube reference using one shared anchor. -/
private def eulerObserved := Reference.observe eulerReference
  (CornerEnumeration.ofManifold Surface.Cube.surface) canonical periodFolds periodFolds_output rfl
    quarterOutputs quarterOutputs_original

/-- The actual original source fold derives the independently enumerated cube Euler multiple of its retained period. -/
private def euler_period : NamedEquivalent (Reference.Observation.output eulerObserved).name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (Surface.Cube.owner.eulerCharacteristic : Canonical))
      periodFolds.1).name :=
  Reference.Observation.reading eulerObserved

/-- The retained independently scanned cube reference supplies the same genuine source-period/Euler comparison. -/
example : NamedEquivalent (Reference.Observation.output eulerObserved).name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (Surface.Cube.owner.eulerCharacteristic : Canonical))
      periodFolds.1).name := euler_period

/-- Every original cube link is genuinely closed before reading its retained closed-star payload. -/
private theorem links_closed (vertex : Fin 8) : (Surface.Cube.orders vertex).closed = true :=
  (by decide : ∀ vertex : Fin 8, (Surface.Cube.orders vertex).closed = true) vertex

/-- Materialize missing source observations for all eight same already scanned original cube link results once. -/
private def observedLinks := Seam.Filling.linkSourceObservations cached angularBank canonical periodFolds
  periodFolds_output rfl quarterOutputs quarterOutputs_original

/-- A saved interior branch indexes the same completed original canonical-minus-filled source observation. -/
private abbrev InteriorSource (vertex : Fin 8) :=
  Seam.Filling.ClosedLinkCache.SourceObservation ((cached.get vertex).interior (links_closed vertex))
    angularBank canonical periodFolds

/-- Read the actual closed-star source observation from the same complete eight-link bank without replaying it. -/
private def interiorSource (vertex : Fin 8) : InteriorSource vertex :=
  Seam.Filling.LinkCache.interiorSourceObservation (cached.get vertex) (links_closed vertex)
    (observedLinks.get vertex)

/-- Each actual saved cube star derives its complete retained canonical-minus-filled period correction. -/
private def interior_period (vertex : Fin 8) (observed : InteriorSource vertex) :
    NamedEquivalent observed.2.output.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (observed.1.val.2.2 : Canonical)) periodFolds.1).name :=
  Seam.Filling.ClosedLinkCache.reading ((cached.get vertex).interior (links_closed vertex)) observed

/-- All original cube stars use the same source/period bank and preserve their independent actual scan corrections. -/
example (vertex : Fin 8) :
    let observed := interiorSource vertex
    NamedEquivalent observed.2.output.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (observed.1.val.2.2 : Canonical)) periodFolds.1).name :=
  interior_period vertex (interiorSource vertex)

/-- The actual saved eight-star source bank retains its full correction in the independent cube Euler balance. -/
example : Lifted.compose
    (Lifted.sum common.positive (fun vertex => (cached.get vertex).correctedTurn (observedLinks.get vertex))
      Surface.Cube.surface.interiorVertices)
    (Lifted.sum common.positive (fun component => Lifted.sum common.positive
      (fun cell => (cached.get (Surface.Cube.surface.boundaryStart cell).val).turn) component.nodes)
      boundary.decomposition.components) =
    Lifted.compose (Lifted.multiple (Lifted.fullTurn common.positive) Surface.Cube.owner.eulerCharacteristic)
      (Lifted.integerTurns common.positive
        ((Surface.Cube.surface.interiorVertices.map
          (fun vertex => (cached.get vertex).sourceCorrection (observedLinks.get vertex))).foldl Int.add 0)) :=
  Seam.Filling.links_source_euler (arcs := angularBank) (canonical := canonical) (period := periodFolds)
    cached observedLinks boundary (CornerEnumeration.ofManifold Surface.Cube.surface)

/-- The same original closed cube boundary-component decomposition has no geometric component entries. -/
private theorem boundary_count : boundary.decomposition.components.length = 0 := by decide

/-- Retain the genuine empty original physical-component bank of this closed cube without constructing paths. -/
private def physicalComponents : Seam.Filling.BoundaryCache.Components common.positive
    (Seam.Filling.BoundaryCache.boundaryRay common) boundary :=
  DependentVector.ofFn (fun index => Fin.elim0 (Fin.cast boundary_count index))

/-- Retain the corresponding actual empty source-observation bank without source or anchor factories. -/
private def physicalObserved : Seam.Filling.BoundaryCache.ComponentSources common.positive
    physicalComponents canonical periodFolds :=
  DependentVector.ofFn (fun index => Fin.elim0 (Fin.cast boundary_count index))

/-- Construct only missing whole folds from the saved eight-star sources and independent retained Euler source. -/
private def sourceBalance := Seam.Filling.sourceBalance cached observedLinks physicalComponents physicalObserved
  eulerReference (CornerEnumeration.ofManifold Surface.Cube.surface) eulerObserved

/-- The actual saved cube source residual derives its complete coefficient from independent original scans and Euler. -/
example : NamedEquivalent (Seam.Filling.SourceBalance.output sourceBalance).name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      (Seam.Filling.physicalSourceResidual cached observedLinks physicalComponents physicalObserved : Canonical))
      periodFolds.1).name := Seam.Filling.SourceBalance.reading sourceBalance

end AllLinks

namespace AdmittedSegments.Operational

open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement renaming Sources → RefinementSources

/-- Every occurrence of the actual joined defect source admits its retained physical coefficient.

The original theorem is specialized directly to the same closed source
tree, including its genuine reversed corner branch. Its complete bounded
index family is inferred from that original theorem without a separate
closed callback conversion.
-/
private theorem defect_admitted :
    RefinementSources.Admitted (parameter := (1 : Rational)) (positive := common.positive)
      (canonical := canonical) (period := periodFolds) (negative := false)
      (firstAnchor := sourceStart) (lastAnchor := initialObserved) defectCoordinates defectSources :=
  RefinementSources.admitted_all (parameter := (1 : Rational)) (positive := common.positive)
    (canonical := canonical) (period := periodFolds) (negative := false)
    (firstAnchor := sourceStart) (lastAnchor := initialObserved) defectCoordinates defectSources

end AdmittedSegments.Operational

namespace AllLinks

open AdmittedSegments.Operational
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- Construct only the two missing complete folds from all eight retained canonical and filled cube-star sources. -/
private def interiorFolds := Seam.Filling.interiorSourceFolds cached observedLinks

/-- The same retained correction fold compares with the actual separate canonical and filled whole-source outputs. -/
private def interior_difference : NamedEquivalent sourceBalance.folds.2.1.name
    (CoherentNamed.add interiorFolds.1 (CoherentNamed.neg interiorFolds.2.val)).name :=
  Seam.Filling.sourceFolds_interior_difference cached observedLinks physicalComponents physicalObserved
    sourceBalance.folds interiorFolds.1 interiorFolds.2.val interiorFolds.2.property.1 interiorFolds.2.property.2

/-- Both independent eight-star source inventories derive their actual complete signed period difference. -/
private def interior_difference_period :
    NamedEquivalent (CoherentNamed.add interiorFolds.1 (CoherentNamed.neg interiorFolds.2.val)).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        (((Surface.Cube.surface.interiorVertices.map (fun vertex =>
          (cached.get vertex).sourceCorrection (observedLinks.get vertex))).foldl Int.add 0 : Int) : Canonical))
        periodFolds.1).name :=
  Seam.Filling.sourceFolds_interior_difference_reading cached observedLinks physicalComponents physicalObserved
    sourceBalance.folds interiorFolds.1 interiorFolds.2.val interiorFolds.2.property.1 interiorFolds.2.property.2

/-- All eight saved cube-star source pairs retain their independently computed canonical-minus-filled period. -/
example : NamedEquivalent (CoherentNamed.add interiorFolds.1 (CoherentNamed.neg interiorFolds.2.val)).name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      (((Surface.Cube.surface.interiorVertices.map (fun vertex =>
        (cached.get vertex).sourceCorrection (observedLinks.get vertex))).foldl Int.add 0 : Int) : Canonical))
      periodFolds.1).name := interior_difference_period

end AllLinks

namespace ScannedCorrection

open AdmittedSegments.Operational
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial

/-- An exact view keeps the same routed canonical coordinate path and its saved endpoint/source observations. -/
private abbrev DevelopedSource (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : SourceReadings vector nonzero) :=
  Seam.Transport.SourceObservation routedBoundary.transport vector nonzero actual.1.val.2.1 canonical periodFolds

/-- Adopt the existing complete canonical source payload of the same routed pair without invoking a producer again. -/
private def developedSource (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : SourceReadings vector nonzero) : DevelopedSource vector nonzero actual :=
  Seam.Transport.sourceObservationOfCaches routedBoundary.transport vector nonzero actual.1.val.2.1
    canonical periodFolds actual.2.firstAnchor actual.2.lastAnchor actual.2.leftSources actual.2.left

/-- The routed source view retains the entire original anchor pair, source tree and independent observation. -/
private theorem developed_retained (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : SourceReadings vector nonzero) :
    developedSource vector nonzero actual =
      ⟨actual.2.firstAnchor, actual.2.lastAnchor, actual.2.leftSources, actual.2.left⟩ :=
  Seam.Transport.sourceObservationOfCaches_original routedBoundary.transport vector nonzero actual.1.val.2.1
    canonical periodFolds actual.2.firstAnchor actual.2.lastAnchor actual.2.leftSources actual.2.left

/-- The retained routed pair supplies the exact original developed-coordinate factory equation. -/
private theorem developed_original (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : SourceReadings vector nonzero) :
    actual.1.val.2.1 = routedBoundary.transport.coordinates angularBank vector nonzero :=
  routedBoundary.sourceObservation_canonical_original angularBank canonical periodFolds vector nonzero actual

/-- The same routed canonical source keeps both actual endpoint residuals and its own complete independent count. -/
private def developed_reading (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : SourceReadings vector nonzero) :=
  Seam.Transport.SourceObservation.reading (developedSource vector nonzero actual)

/-- The exact developed-word branch statement keeps both original holonomy rays and the saved source count. -/
private def DevelopedDisplacement (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : SourceReadings vector nonzero) : Prop :=
  let corner := Seam.referenceCorner (owner := Surface.Cube.owner) (Corner.ofCode Surface.Cube.owner 27).face
  let first := common.ray corner vector nonzero
  let last := common.ray corner (transform routedBoundary.transport.map.matrix vector)
    (transform_nonzero routedBoundary.transport.map vector nonzero)
  Lifted.compose (Lifted.positiveTurn common.positive first) (canonicalWord.displacement angularBank) =
    Lifted.compose (Lifted.positiveTurn common.positive last)
      (Lifted.integerTurns common.positive (developedSource vector nonzero actual).observation.crossings)

/-- The actual developed word's full displacement reads the same source count together with its genuine endpoints. -/
private theorem developed_displacement (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : SourceReadings vector nonzero) : DevelopedDisplacement vector nonzero actual :=
  Seam.Transport.SourceObservation.displacement angularBank (developed_original vector nonzero actual)
    (developedSource vector nonzero actual)

/-- The exact developed raw statement keeps the same original owned cut convention and complete source count. -/
private def DevelopedRaw (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : SourceReadings vector nonzero) : Prop :=
  let corner := Seam.referenceCorner (owner := Surface.Cube.owner) (Corner.ofCode Surface.Cube.owner 27).face
  let first := common.ray corner vector nonzero
  let last := common.ray corner (transform routedBoundary.transport.map.matrix vector)
    (transform_nonzero routedBoundary.transport.map vector nonzero)
  Basic.chainRaw coordinatePolynomial (Polygon.Turning.point first) actual.1.val.2.1.2.points =
    Polygon.Turning.vertexQuarterPhase coordinatePolynomial (Polygon.Turning.point last) -
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial (Polygon.Turning.point first) +
        4 * (developedSource vector nonzero actual).observation.crossings

/-- The original routed raw-four scanner retains the same source count and owned endpoint-cut convention. -/
private theorem developed_raw (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (actual : SourceReadings vector nonzero) : DevelopedRaw vector nonzero actual :=
  Seam.Transport.SourceObservation.raw (developedSource vector nonzero actual)

end ScannedCorrection

namespace AdjacentStars.Physical

open Purelib.Geometry.Plane.Metric (Gram)
open AdmittedSegments.Operational
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- Select the original first closed two-star boundary, enclosing vertices zero and two. -/
private def cell : Fin Surface.Cube.owner.internalEdges.length := ⟨0, by decide⟩

/-- Retain the original complete two-star realizer once, including its cached physical transport and coordinate
builder. -/
private def retained := boundary cell

/-- Keep the original boundary's actual base chart as the frame's endpoint owner. -/
private def base := (Surface.Cube.surface.incidence.corner (.interior cell false)).face

/-- The same original first-axis input is nonzero in the original physical chart. -/
private theorem axis_nonzero : (⟨1, 0⟩ : Point Rational) ≠ ⟨0, 0⟩ := by
  intro zero
  exact (by decide : (1 : Rational) ≠ 0) (congrArg Point.x zero)

/-- Construct only the missing first-axis frame for the same retained positive original base metric. -/
private def frame := Gram.Frame.ofAxis (realization.face base).positive (common.maps.get base)
  (common.factor_positive base) (⟨1, 0⟩ : Point Rational) axis_nonzero

/-- Read the complete physical holonomy multiplier from the same original cached whole-boundary matrix. -/
private def phase : Pair Rational 1 := retained.transport.framePhase frame frame

/-- Every original physical vector is transported by the same retained multiplier in the original base frame. -/
private theorem physical_action (vector : Point Rational) :
    (⟨(transform frame.map.matrix (transform retained.transport.map.matrix vector)).x,
      (transform frame.map.matrix (transform retained.transport.map.matrix vector)).y⟩ : Pair Rational 1) =
      phase * ⟨(transform frame.map.matrix vector).x, (transform frame.map.matrix vector).y⟩ :=
  retained.transport.framePhase_value frame frame vector

/-- The same actual closed physical isometry has unit quadratic norm without a source or endpoint premise. -/
private theorem phase_norm : phase.norm = 1 := retained.transport.framePhase_norm frame

/-- The independently scanned original canonical boundary reads the same actual whole physical multiplier. -/
private theorem phase_scan : Direction.ofPair phase (retained.transport.framePhase_nonzero frame frame) =
    ((word cell).displacement angularBank).direction := retained.transport.framePhase_direction frame angularBank

/-- Keep the original realized coordinate path's exact retained endpoint and word indices compact. -/
private abbrev Coordinates := retained.transport.Coordinates (⟨1, 0⟩ : Point Rational) axis_nonzero

/-- Keep both original coordinate owners and their computed scanner correction in the existing tuple type. -/
private abbrev Readings := Coordinates × (Coordinates × Int)

/-- Retain the filled and independent canonical coordinate paths once on the original physical first-axis input. -/
private def readings : Readings := retained.readings angularBank (⟨1, 0⟩ : Point Rational) axis_nonzero

/-- Materialize only missing source observations over the same saved coordinate pair and old canonical quarter heads. -/
private def observed := retained.sourceObservationOfReadings angularBank canonical periodFolds periodFolds_output rfl
  quarterOutputs quarterOutputs_original (⟨1, 0⟩ : Point Rational) axis_nonzero ⟨readings, rfl⟩

/-- The same retained source observation derives its integer from the original canonical and filling scanners. -/
private theorem correction : observed.1.val.2.2 =
    ((word cell).displacement angularBank).winding - (filling cell).turn.winding :=
  retained.sourceObservation_correction angularBank canonical periodFolds
    (⟨1, 0⟩ : Point Rational) axis_nonzero observed

/-- The actual same boundary encloses precisely the two positive original cube vertices zero and two. -/
private theorem enclosed : (filling cell).occurrences = [(0, false), (2, false)] :=
  (Seam.Contraction.filling_occurrences seamBank (schedule cell) (caches cell)).trans
    ((Purelib.Topology.Surface.Triangulation.Contraction.Adjacent.schedule_occurrences
      Surface.Cube.surface cell (closed _) (closed _)).trans (by decide))

/-- The computed source correction retains the same physical word and the genuine ordered two-vertex defect sum. -/
private theorem source_defects : observed.1.val.2.2 =
    ((word cell).displacement angularBank).winding -
      (Lifted.sum common.positive (Seam.Filling.vertexTurn (common := common)) [(0, false), (2, false)]).winding := by
  have original := correction
  rewrite [(filling cell).turn_eq, enclosed] at original
  exact original

/-- The genuine source tree reads the same computed canonical-minus-filled correction in the original saved period. -/
private def source_reading : NamedEquivalent observed.2.output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (observed.1.val.2.2 : Canonical)) periodFolds.1).name :=
  retained.sourceObservation_reading angularBank canonical periodFolds
    (⟨1, 0⟩ : Point Rational) axis_nonzero observed

/-- Every original vector, including zero, uses the retained physical action whose independent lift and source
correction are saved above. -/
example (vector : Point Rational) :
    (⟨(transform frame.map.matrix (transform retained.transport.map.matrix vector)).x,
      (transform frame.map.matrix (transform retained.transport.map.matrix vector)).y⟩ : Pair Rational 1) =
      phase * ⟨(transform frame.map.matrix vector).x, (transform frame.map.matrix vector).y⟩ := physical_action vector

/-- The complete source comparison retains the actual independently computed integer of the same physical boundary. -/
example : NamedEquivalent observed.2.output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      (((((word cell).displacement angularBank).winding - (filling cell).turn.winding : Int)) : Canonical))
      periodFolds.1).name := by
  rewrite [← correction]
  exact source_reading

/-- The actual retained star reversal inverts the whole physical multiplier in the saved frame. -/
example : zeroFilling.transport.framePhase frame frame = (zeroTransport.framePhase frame frame).inverse :=
  zeroTransport.framePhase_reverse frame frame

/-- The actual two-star concatenation multiplies its same saved physical endpoint-frame factors. -/
example : joinedFilling.transport.framePhase frame frame =
    secondFilling.transport.framePhase frame frame * zeroFilling.transport.framePhase frame frame :=
  zeroFilling.transport.framePhase_append frame frame secondFilling.transport frame

/-- The retained adjacent-star whole transport has the actual inverse multiplier in its original frame. -/
example : (retained.transport.reverse seamBank).framePhase frame frame = phase.inverse :=
  retained.transport.framePhase_reverse frame frame

end AdjacentStars.Physical

end TestPurelib.Geometry.Cube
