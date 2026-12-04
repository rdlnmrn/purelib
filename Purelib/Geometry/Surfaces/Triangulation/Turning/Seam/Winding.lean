module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Holonomy
public import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Geometry.Surfaces.Triangulation.Turning.Vertex
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Tactic.QuotientFreeOmega

/-!
# Independent winding of original sewn corner paths

The original checked corner path determines actual coordinate segments in
its same retained common parameter. Their independent scanner comparisons
retain all original corners, zero exclusion and cut endpoints. The actual
cached seam transport reads the resulting terminal ray. A period path uses
twice the three corners of one original face, and retains independent raw
winding four before it is combined with the original reversed vertex path.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Incidence VertexLink LinkOrder)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform transform_nonzero)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Winding.Polygon
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter}

namespace CommonParameter

/-- Construct the actual coordinate path of the original ordered target corners, based at its original outgoing ray. -/
@[expose] def cornerPath (common : CommonParameter realization.bank parameter) {first last : Corner owner}
    (path : Incidence.Path surface.incidence first last) :
    Polygon.Turning.Realization common.positive common.corner Direction.one path.targets :=
  Polygon.Turning.Realization.ofTurns common.positive common.corner Direction.one path.targets
    (fun corner _member => ⟨common.corner_winding corner, common.corner_im_pos corner⟩)

/-- Construct the same original ordered corner path from a supplied actual initial ray.

Every original corner remains indexed by the unchanged path. The retained
segments independently compare their coordinate traversal at the supplied ray.
-/
@[expose] def cornerPathFrom (common : CommonParameter realization.bank parameter) {first last : Corner owner}
    (path : Incidence.Path surface.incidence first last) (base : Direction parameter) :
    Polygon.Turning.Realization common.positive common.corner base path.targets :=
  Polygon.Turning.Realization.ofTurns common.positive common.corner base path.targets
    (fun corner _member => ⟨common.corner_winding corner, common.corner_im_pos corner⟩)

/-- The independently compared path from any supplied ray reads the same original ordered corner sum. -/
theorem cornerPathFrom_turn (common : CommonParameter realization.bank parameter) {first last : Corner owner}
    (path : Incidence.Path surface.incidence first last) (base : Direction parameter) :
    (common.cornerPathFrom path base).chain.turn = Lifted.sum common.positive common.corner path.targets :=
  (common.cornerPathFrom path base).chain_turn

/-- The actual independently compared corner path reads its original ordered full signed sum. -/
theorem cornerPath_turn (common : CommonParameter realization.bank parameter) {first last : Corner owner}
    (path : Incidence.Path surface.incidence first last) :
    (common.cornerPath path).chain.turn = Lifted.sum common.positive common.corner path.targets :=
  (common.cornerPath path).chain_turn

/-- The actual original scanner crossing count is the winding of the same retained corner sum. -/
theorem cornerPath_crossings (common : CommonParameter realization.bank parameter) {first last : Corner owner}
    (path : Incidence.Path surface.incidence first last) :
    (common.cornerPath path).chain.crossings = (Lifted.sum common.positive common.corner path.targets).winding :=
  (common.cornerPath path).crossings_eq

/-- The terminal ray of the original corner path is the projection of its same full signed sum. -/
theorem cornerPath_terminal (common : CommonParameter realization.bank parameter) {first last : Corner owner}
    (path : Incidence.Path surface.incidence first last) :
    (common.cornerPath path).terminal = (Lifted.sum common.positive common.corner path.targets).direction :=
  (common.cornerPath path).terminal_eq.trans (Direction.one_multiply common.positive _)

/-- The original corner path retains its endpoint phase and raw normalization beside its full signed sum winding. -/
theorem cornerPath_raw (common : CommonParameter realization.bank parameter) {first last : Corner owner}
    (path : Incidence.Path surface.incidence first last) :
    Basic.chainRaw coordinatePolynomial (Polygon.Turning.point (Direction.one : Direction parameter))
      (common.cornerPath path).points =
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial
        (Polygon.Turning.point (Lifted.sum common.positive common.corner path.targets).direction) -
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial
        (Polygon.Turning.point (Direction.one : Direction parameter)) +
        4 * (Lifted.sum common.positive common.corner path.targets).winding := by
  have endpoint := (common.cornerPath path).terminal_point.trans
    (congrArg Polygon.Turning.point (common.cornerPath_terminal path))
  have phase := congrArg (Polygon.Turning.vertexQuarterPhase coordinatePolynomial) endpoint
  exact (common.cornerPath path).raw_eq.trans (congrArg (fun reading : Int =>
    reading - Polygon.Turning.vertexQuarterPhase coordinatePolynomial
      (Polygon.Turning.point (Direction.one : Direction parameter)) +
        4 * (Lifted.sum common.positive common.corner path.targets).winding) phase)

/-- Closing the actual original link reads every original corner with its complete signed winding. -/
theorem vertexPath_turn (common : CommonParameter realization.bank parameter) {vertex : Fin vertexCount}
    {order : LinkOrder owner} (link : VertexLink surface.incidence vertex order) (closed : order.closed = true) :
    (common.cornerPath (link.closedPath closed)).chain.turn =
      Lifted.sum common.positive common.corner order.corners :=
  (common.cornerPath_turn (link.closedPath closed)).trans (common.closedPath_sum link closed)

/-- The independently computed winding of the actual original vertex path retains every complete corner-sum turn. -/
theorem vertexPath_winding (common : CommonParameter realization.bank parameter) {vertex : Fin vertexCount}
    {order : LinkOrder owner} (link : VertexLink surface.incidence vertex order) (closed : order.closed = true) :
    (common.cornerPath (link.closedPath closed)).chain.crossings =
      (Lifted.sum common.positive common.corner order.corners).winding :=
  (common.cornerPath_crossings (link.closedPath closed)).trans
    (congrArg Lifted.winding (common.closedPath_sum link closed))

/-- The actual original vertex path retains its projected endpoint phase and every complete corner-sum winding. -/
theorem vertexPath_raw (common : CommonParameter realization.bank parameter) {vertex : Fin vertexCount}
    {order : LinkOrder owner} (link : VertexLink surface.incidence vertex order) (closed : order.closed = true) :
    Basic.chainRaw coordinatePolynomial (Polygon.Turning.point (Direction.one : Direction parameter))
      (common.cornerPath (link.closedPath closed)).points =
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial
        (Polygon.Turning.point (Lifted.sum common.positive common.corner order.corners).direction) -
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial
        (Polygon.Turning.point (Direction.one : Direction parameter)) +
        4 * (Lifted.sum common.positive common.corner order.corners).winding :=
  (common.cornerPath_raw (link.closedPath closed)).trans
    (congrArg (fun reading : Lifted parameter =>
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial (Polygon.Turning.point reading.direction) -
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial
        (Polygon.Turning.point (Direction.one : Direction parameter)) +
        4 * reading.winding) (common.closedPath_sum link closed))

/-- Reversing the same retained vertex path negates its actual full signed corner-sum displacement. -/
theorem vertexPath_reverse (common : CommonParameter realization.bank parameter) {vertex : Fin vertexCount}
    {order : LinkOrder owner} (link : VertexLink surface.incidence vertex order) (closed : order.closed = true) :
    (common.cornerPath (link.closedPath closed)).chain.reverse.turn =
      (Lifted.sum common.positive common.corner order.corners).inverse :=
  (common.cornerPath (link.closedPath closed)).chain.reverse.turn_eq.trans
    (congrArg Lifted.inverse (common.vertexPath_turn link closed))

/-- Construct an actual complete period from two traversals of the same original face's three retained corners. -/
@[expose] def facePeriod (common : CommonParameter realization.bank parameter) (face : Fin faceCount)
    (base : Direction parameter) :
    Polygon.Turning.Realization common.positive common.corner base
      [⟨face, 0⟩, ⟨face, 1⟩, ⟨face, 2⟩, ⟨face, 0⟩, ⟨face, 1⟩, ⟨face, 2⟩] :=
  Polygon.Turning.Realization.ofTurns common.positive common.corner base _
    (fun corner _member => ⟨common.corner_winding corner, common.corner_im_pos corner⟩)

/-- The independently computed original face period is one full turn, including its integer winding. -/
theorem facePeriod_turn (common : CommonParameter realization.bank parameter) (face : Fin faceCount)
    (base : Direction parameter) : (common.facePeriod face base).chain.turn = Lifted.fullTurn common.positive := by
  have half : Lifted.sum common.positive common.corner [⟨face, 0⟩, ⟨face, 1⟩, ⟨face, 2⟩] =
      Lifted.halfTurn common.positive := by
    change Lifted.compose (common.corner ⟨face, 0⟩)
      (Lifted.compose (common.corner ⟨face, 1⟩)
        (Lifted.compose (common.corner ⟨face, 2⟩) (Lifted.zero common.positive))) = _
    rewrite [Lifted.compose_zero, ← Lifted.compose_assoc]
    exact common.face_halfTurn face
  have doubled := Lifted.sum_append common.positive common.corner
    [⟨face, 0⟩, ⟨face, 1⟩, ⟨face, 2⟩] [⟨face, 0⟩, ⟨face, 1⟩, ⟨face, 2⟩]
  exact (common.facePeriod face base).chain_turn.trans
    (doubled.trans ((congrArg₂ Lifted.compose half half).trans (Lifted.halfTurn_compose common.positive)))

/-- The actual face-derived period returns to its same retained original normalized source point. -/
theorem facePeriod_closed (common : CommonParameter realization.bank parameter) (face : Fin faceCount)
    (base : Direction parameter) :
    Polygon.Chain.terminal (Polygon.Turning.point base) (common.facePeriod face base).points =
      Polygon.Turning.point base := by
  have terminal := (common.facePeriod face base).terminal_eq
  have reading := congrArg Lifted.direction
    ((common.facePeriod face base).chain_turn.symm.trans (common.facePeriod_turn face base))
  have projected := terminal.trans (congrArg (Direction.multiply common.positive base) reading)
  exact (common.facePeriod face base).terminal_point.trans
    (congrArg Polygon.Turning.point (projected.trans (Direction.multiply_one common.positive base)))

/-- The original face period's independently computed raw index is exactly four, with its original normalization. -/
theorem facePeriod_raw (common : CommonParameter realization.bank parameter) (face : Fin faceCount)
    (base : Direction parameter) :
    Basic.chainRaw coordinatePolynomial (Polygon.Turning.point base)
      (common.facePeriod face base).points = 4 := by
  have raw := (common.facePeriod face base).chain.raw_eq_four_mul_of_closed (common.facePeriod_closed face base)
  rewrite [common.facePeriod_turn face base] at raw
  exact raw

/-- The actual original face period's scanner retains one complete cut crossing at every admitted base ray. -/
theorem facePeriod_crossings (common : CommonParameter realization.bank parameter) (face : Fin faceCount)
    (base : Direction parameter) : (common.facePeriod face base).chain.crossings = 1 := by
  have closedValue := congrArg (Polygon.Turning.vertexValue coordinatePolynomial parameter)
    (common.facePeriod_closed face base)
  have reading := congrArg Lifted.winding ((common.facePeriod face base).chain.turn_of_closed closedValue)
  change (common.facePeriod face base).chain.turn.winding = (common.facePeriod face base).chain.crossings at reading
  exact reading.symm.trans (congrArg Lifted.winding (common.facePeriod_turn face base))

/-- The actual face period and cached reversed vertex path have the same retained geometric joining point. -/
theorem defect_join (common : CommonParameter realization.bank parameter) (vertex : Fin vertexCount)
    (closed : (orders vertex).closed = true) :
    Polygon.Chain.terminal
        (Polygon.Turning.point (common.cornerPath ((surface.links vertex).closedPath closed)).terminal)
        (common.facePeriod (surface.links vertex).first.face
          (common.cornerPath ((surface.links vertex).closedPath closed)).terminal).points =
      (common.cornerPath ((surface.links vertex).closedPath closed)).chain.reverse.source :=
  (common.facePeriod_closed _ _).trans
    ((common.cornerPath ((surface.links vertex).closedPath closed)).chain.reverse.source_eq.trans
      (common.cornerPath ((surface.links vertex).closedPath closed)).terminal_point).symm

/-- The actual face period and original reversed vertex traversal give the same evaluated signed interior defect. -/
theorem defect_turn (common : CommonParameter realization.bank parameter) (vertex : Fin vertexCount)
    (closed : (orders vertex).closed = true) :
    Lifted.compose (common.facePeriod (surface.links vertex).first.face
        (common.cornerPath ((surface.links vertex).closedPath closed)).terminal).chain.turn
      (common.cornerPath ((surface.links vertex).closedPath closed)).chain.reverse.turn =
        (Expression.interiorDefect (orders := orders) vertex).evaluate common := by
  have period := common.facePeriod_turn (surface.links vertex).first.face
    (common.cornerPath ((surface.links vertex).closedPath closed)).terminal
  have reversed := common.vertexPath_reverse (surface.links vertex) closed
  exact (congrArg₂ Lifted.compose period reversed).trans (Expression.evaluate_interiorDefect common vertex).symm

/-- The actual two scanner counts of the joined defect path retain one minus the original corner-sum winding. -/
theorem defect_crossings (common : CommonParameter realization.bank parameter) (vertex : Fin vertexCount)
    (closed : (orders vertex).closed = true) :
    let forward := common.cornerPath ((surface.links vertex).closedPath closed)
    let period := common.facePeriod (surface.links vertex).first.face forward.terminal
    period.chain.crossings + forward.chain.reverse.crossings =
      1 - (Lifted.sum common.positive common.corner (orders vertex).corners).winding := by
  let forward := common.cornerPath ((surface.links vertex).closedPath closed)
  let period := common.facePeriod (surface.links vertex).first.face forward.terminal
  have periodCount := common.facePeriod_crossings (surface.links vertex).first.face forward.terminal
  have forwardCount := common.vertexPath_winding (surface.links vertex) closed
  have reversed := forward.chain.reverse.crossings_eq
  change forward.chain.reverse.crossings = -forward.chain.crossings at reversed
  have back := reversed.trans (congrArg (fun count : Int => -count) forwardCount)
  have computed := congrArg₂ (fun first last : Int => first + last) periodCount back
  have final : (1 : Int) + -(Lifted.sum common.positive common.corner (orders vertex).corners).winding =
      1 - (Lifted.sum common.positive common.corner (orders vertex).corners).winding := by omega0
  exact computed.trans final

/-- The actual concatenated period and reversed vertex path retain raw index four minus the original vertex reading. -/
theorem defect_raw (common : CommonParameter realization.bank parameter) (vertex : Fin vertexCount)
    (closed : (orders vertex).closed = true) :
    let forward := common.cornerPath ((surface.links vertex).closedPath closed)
    let period := common.facePeriod (surface.links vertex).first.face forward.terminal
    Basic.chainRaw coordinatePolynomial (Polygon.Turning.point forward.terminal)
      (period.points ++ forward.chain.reverse.targets) =
        4 - Basic.chainRaw coordinatePolynomial (Polygon.Turning.point (Direction.one : Direction parameter))
          forward.points := by
  let forward := common.cornerPath ((surface.links vertex).closedPath closed)
  let period := common.facePeriod (surface.links vertex).first.face forward.terminal
  have raw := Basic.chainRaw_append coordinatePolynomial (Polygon.Turning.point forward.terminal)
    period.points forward.chain.reverse.targets
  have closedPoint := common.facePeriod_closed (surface.links vertex).first.face forward.terminal
  have periodRaw := common.facePeriod_raw (surface.links vertex).first.face forward.terminal
  have source := forward.chain.reverse.source_eq.trans forward.terminal_point
  have changed := congrArg (fun point => Basic.chainRaw coordinatePolynomial point forward.chain.reverse.targets) source
  have tail := changed.symm.trans forward.chain.reverse.raw_eq
  have tailAtJoin := (congrArg (fun point =>
    Basic.chainRaw coordinatePolynomial point forward.chain.reverse.targets) closedPoint).trans tail
  have sumReading := congrArg₂ (fun first last : Int => first + last) periodRaw tailAtJoin
  have final : (4 : Int) + -Basic.chainRaw coordinatePolynomial
      (Polygon.Turning.point (Direction.one : Direction parameter)) forward.points =
    4 - Basic.chainRaw coordinatePolynomial
      (Polygon.Turning.point (Direction.one : Direction parameter)) forward.points := by omega0
  exact raw.trans (sumReading.trans final)

end CommonParameter

namespace Seam.Transport

/-- A retained transport reads its original corner word's signed sum without rebuilding its matrix cache. -/
theorem ray_path (bank : Bank common) {first last : Corner owner}
    (path : Incidence.Path surface.incidence first last) (retained : Transport bank (Word.ofPath path))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    common.ray last (transform retained.map.matrix vector) (transform_nonzero retained.map vector nonzero) =
      Direction.multiply common.positive (Lifted.sum common.positive common.corner path.targets).direction
        (common.ray first vector nonzero) := by
  have maps := retained.map_eq.trans (ofPath bank path).map_eq.symm
  have same := common.ray_congr (first := last) (last := last) rfl
    (congrArg (fun map : Matrix2.Invertible Rational => transform map.matrix vector) maps)
    (transform_nonzero retained.map vector nonzero)
    (transform_nonzero (ofPath bank path).map vector nonzero)
  exact same.trans (ray_ofPath bank path vector nonzero)

/-- Every supplied coordinate corner realization from the actual input ray ends at the original matrix's output ray. -/
theorem cornerFrom_endpoint (bank : Bank common) {first last : Corner owner}
    (path : Incidence.Path surface.incidence first last) (retained : Transport bank (Word.ofPath path))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (corners : Polygon.Turning.Realization common.positive common.corner
      (common.ray first vector nonzero) path.targets) :
    corners.terminal = common.ray last (transform retained.map.matrix vector)
      (transform_nonzero retained.map vector nonzero) :=
  corners.terminal_eq.trans ((Direction.multiply_comm common.positive _ _).trans
    (ray_path bank path retained vector nonzero).symm)

/-- Realizing the original corner path from its cached inverse image returns to the supplied actual target ray. -/
theorem cornerInverse_endpoint (bank : Bank common) {first last : Corner owner}
    (path : Incidence.Path surface.incidence first last) (retained : Transport bank (Word.ofPath path))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (corners : Polygon.Turning.Realization common.positive common.corner
      (common.ray first (transform retained.map.inverse.matrix vector)
        (transform_nonzero retained.map.inverse vector nonzero)) path.targets) :
    corners.terminal = common.ray last vector nonzero :=
  (cornerFrom_endpoint bank path retained (transform retained.map.inverse.matrix vector)
    (transform_nonzero retained.map.inverse vector nonzero) corners).trans
    (common.ray_congr (first := last) (last := last) rfl
      (Point.Vector.transform_after_inverse retained.map vector)
      (transform_nonzero retained.map (transform retained.map.inverse.matrix vector)
        (transform_nonzero retained.map.inverse vector nonzero)) nonzero)

/-- The actual cached corner-path endpoint reads the retained original seam matrix on its original outgoing vector. -/
theorem cornerPath_endpoint (bank : Bank common) {first last : Corner owner}
    (path : Incidence.Path surface.incidence first last) (retained : Transport bank (Word.ofPath path)) :
    (common.cornerPath path).chain.terminalDirection =
      common.ray last (transform retained.map.matrix
        ((realization.face first.face).triangle.edgeVectorAt first.position))
        (transform_nonzero retained.map _
          ((realization.face first.face).triangle.edgeVectorAt_nonzero first.position)) := by
  have reading := ray_path bank path retained ((realization.face first.face).triangle.edgeVectorAt first.position)
    ((realization.face first.face).triangle.edgeVectorAt_nonzero first.position)
  rewrite [common.ray_self] at reading
  exact ((common.cornerPath path).chain_terminal.trans (common.cornerPath_terminal path)).trans
    (reading.trans (Direction.multiply_one common.positive _)).symm

end Seam.Transport

end Purelib.Geometry.Surfaces.Triangulation.Turning
