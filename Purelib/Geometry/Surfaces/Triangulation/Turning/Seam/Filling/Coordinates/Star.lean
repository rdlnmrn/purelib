module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Winding
import Purelib.Geometry.Surfaces.Triangulation.Turning.Vertex
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Geometry.Rational.Polygon.Turning.Reversal
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Tactic.Ring
import Purelib.Data.Vector.Basic

/-!
# Coordinate realizations of based original star boundaries

The original path transport supplies actual input and output rays. The same
original corner occurrences produce independently compared coordinate paths
between those rays. A face period and the retained reversed path realize the
positive star defect. Scanner crossings retain their endpoint cut phases.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Incidence)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Polygon.Turning renaming Realization → CoordinateRealization
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform transform_nonzero)
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Winding.Polygon

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter} {bank : Bank common}

/-- The same original corner path has independently compared coordinate segments from a supplied initial ray. -/
abbrev CornerCacheFrom {first last : Corner owner} (path : Incidence.Path surface.incidence first last)
    (base : Direction parameter) := Polygon.Turning.Realization common.positive common.corner base path.targets

/-- The actual reversal retains the same supplied corner realization and all its original scanner observations. -/
abbrev ReverseCacheFrom {first last : Corner owner} {path : Incidence.Path surface.incidence first last}
    {base : Direction parameter} (corners : CornerCacheFrom (common := common) path base) :=
  Polygon.Turning.Chain.Reversal coordinatePolynomial parameter common.positive
    (Polygon.Turning.point base) corners.points

/-- The actual face period starts at the terminal ray of that same supplied original corner realization. -/
abbrev PeriodCacheFrom {first last : Corner owner} {path : Incidence.Path surface.incidence first last}
    {base : Direction parameter} (corners : CornerCacheFrom (common := common) path base) :=
  Polygon.Turning.Realization common.positive common.corner corners.terminal
    [⟨first.face, 0⟩, ⟨first.face, 1⟩, ⟨first.face, 2⟩,
      ⟨first.face, 0⟩, ⟨first.face, 1⟩, ⟨first.face, 2⟩]

/-- Independently realize the original positive star corners from the actual inverse transport's output ray.

The original transport remains supplied. Its same cached inverse matrix
chooses the coordinate ray; no defect lift is used to select that ray.
-/
@[expose] def starCornersFrom {first : Corner owner}
    (path : Incidence.Path surface.incidence first first) (retained : Transport bank (Word.ofPath path))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    CornerCacheFrom (common := common) path (common.ray first (transform retained.map.inverse.matrix vector)
      (transform_nonzero retained.map.inverse vector nonzero)) :=
  common.cornerPathFrom path (common.ray first (transform retained.map.inverse.matrix vector)
    (transform_nonzero retained.map.inverse vector nonzero))

/-- The independently realized star's terminal is the supplied input ray of the same original inverse matrix. -/
theorem starCornersFrom_terminal {first : Corner owner}
    (path : Incidence.Path surface.incidence first first) (retained : Transport bank (Word.ofPath path))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (corners : CornerCacheFrom (common := common) path (common.ray first (transform retained.map.inverse.matrix vector)
      (transform_nonzero retained.map.inverse vector nonzero))) :
    corners.terminal = common.ray first vector nonzero := by
  have actual := Transport.ray_path bank path retained (transform retained.map.inverse.matrix vector)
    (transform_nonzero retained.map.inverse vector nonzero)
  have recovered := common.ray_congr (first := first) (last := first) rfl
    (Point.Vector.transform_after_inverse retained.map vector)
    (transform_nonzero retained.map (transform retained.map.inverse.matrix vector)
      (transform_nonzero retained.map.inverse vector nonzero)) nonzero
  exact corners.terminal_eq.trans
    ((Direction.multiply_comm common.positive _ _).trans (actual.symm.trans recovered))

section StarCaches

variable {first last : Corner owner} {path : Incidence.Path surface.incidence first last}
  {base : Direction parameter}
  (corners : CornerCacheFrom (common := common) path base) (backward : ReverseCacheFrom corners)
  (period : PeriodCacheFrom corners)

/-- The independently compared original face period has one full turn at every supplied initial ray. -/
private theorem periodFrom_turn : period.chain.turn = Lifted.fullTurn common.positive :=
  period.chain_turn.trans ((common.facePeriod first.face corners.terminal).chain_turn.symm.trans
    (common.facePeriod_turn first.face corners.terminal))

/-- The actual face period closes at the same original terminal ray of the supplied corner path. -/
private theorem periodFrom_closed :
    Polygon.Chain.terminal (Polygon.Turning.point corners.terminal) period.points =
      Polygon.Turning.point corners.terminal := by
  have phase := congrArg Lifted.direction (period.chain_turn.symm.trans (periodFrom_turn corners period))
  exact period.terminal_point.trans (congrArg Polygon.Turning.point
    (period.terminal_eq.trans ((congrArg (Direction.multiply common.positive corners.terminal) phase).trans
      (Direction.multiply_one common.positive corners.terminal))))

/-- The retained period returns to the same actual corner terminal direction. -/
theorem periodFrom_terminal : period.terminal = corners.terminal := by
  have phase := congrArg Lifted.direction (period.chain_turn.symm.trans (periodFrom_turn corners period))
  exact period.terminal_eq.trans ((congrArg (Direction.multiply common.positive corners.terminal) phase).trans
    (Direction.multiply_one common.positive corners.terminal))

/-- Adopt the supplied actual period and reversed corner caches as one coordinate realization refinement. -/
@[expose] def starFrom_refinement (original_eq : backward.original = corners.chain) :
    CoordinateRealization.Refinement common.positive corners.terminal base (period.points ++ backward.targets) :=
  let face := CoordinateRealization.Refinement.ofOriginal period
  let returned := CoordinateRealization.Refinement.backward corners backward original_eq
  (face.cast rfl (periodFrom_terminal corners period)).append returned

/-- The star refinement retains the literal period and reversed original corner words in their original order. -/
theorem starFrom_refinement_points (original_eq : backward.original = corners.chain) :
    (starFrom_refinement corners backward period original_eq).points = period.points ++ backward.targets :=
  (starFrom_refinement corners backward period original_eq).points_eq

/-- The star refinement adopts the same independently compared period and reversed-corner displacements. -/
theorem starFrom_refinement_turn (original_eq : backward.original = corners.chain) :
    (starFrom_refinement corners backward period original_eq).turn =
      Lifted.compose period.chain.turn backward.turn := by
  change Lifted.compose ((CoordinateRealization.Refinement.ofOriginal period).cast rfl (periodFrom_terminal corners
      period)).turn
    backward.turn = _
  exact congrArg (fun turn => Lifted.compose turn backward.turn)
    (CoordinateRealization.Refinement.turn_cast rfl (periodFrom_terminal corners period)
        (CoordinateRealization.Refinement.ofOriginal period))

/-- The actual period and cached reversed corners meet at their same original coordinate point. -/
theorem starFrom_join :
    Polygon.Chain.terminal (Polygon.Turning.point corners.terminal) period.points = backward.source :=
  (periodFrom_closed corners period).trans (corners.terminal_point.symm.trans backward.source_eq.symm)

/-- The same joined coordinate path returns to the supplied original corner realization's initial point. -/
theorem starFrom_terminal :
    Polygon.Chain.terminal (Polygon.Turning.point corners.terminal) (period.points ++ backward.targets) =
      Polygon.Turning.point base := by
  rewrite [Polygon.Chain.terminal_append, starFrom_join corners backward period, backward.targets_eq]
  exact (congrArg (fun source => Polygon.Chain.terminal source
    (Polygon.Chain.reversedTargets (Polygon.Turning.point base) corners.points)) backward.source_eq).trans
    (Polygon.Chain.terminal_reversedTargets (Polygon.Turning.point base) corners.points)

/-- Every supplied original period scanner computes raw winding four at that same retained source. -/
private theorem periodFrom_raw :
    Basic.chainRaw coordinatePolynomial (Polygon.Turning.point corners.terminal) period.points = 4 := by
  have raw := period.chain.raw_eq_four_mul_of_closed (periodFrom_closed corners period)
  rewrite [periodFrom_turn corners period] at raw
  exact raw

/-- The independent scanner of the joined based star reads four minus the actual original corner scanner. -/
theorem starFrom_raw :
    Basic.chainRaw coordinatePolynomial (Polygon.Turning.point corners.terminal) (period.points ++ backward.targets) =
      4 - Basic.chainRaw coordinatePolynomial (Polygon.Turning.point base) corners.points := by
  have raw := Basic.chainRaw_append coordinatePolynomial (Polygon.Turning.point corners.terminal)
    period.points backward.targets
  have tail := congrArg (fun source => Basic.chainRaw coordinatePolynomial source backward.targets)
    (starFrom_join corners backward period)
  exact raw.trans ((congrArg₂ (fun left right : Int => left + right) (periodFrom_raw corners period)
    (tail.trans backward.raw_eq)).trans (by ring1))

/-- The actual based-star scanner retains its two endpoint quarter phases and computed cut crossing count. -/
theorem starFrom_raw_crossings :
    Basic.chainRaw coordinatePolynomial (Polygon.Turning.point corners.terminal) (period.points ++ backward.targets) =
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial (Polygon.Turning.point base) -
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial (Polygon.Turning.point corners.terminal) +
        4 * (1 - corners.chain.crossings) := by
  have raw := corners.chain.raw_eq
  rewrite [corners.terminal_point] at raw
  rewrite [starFrom_raw corners backward period, raw]
  ring1

/-- The based-star scanner transports the actual source branch with its computed cut-dependent crossing count.

The signed displacement and the scanner crossing count differ by the two
retained endpoint branches. No equality of those integer readings is assumed.
-/
theorem starFrom_branch (original_eq : backward.original = corners.chain) :
    Lifted.compose (Lifted.positiveTurn common.positive corners.terminal)
        (Lifted.compose period.chain.turn backward.turn) =
      Lifted.compose (Lifted.positiveTurn common.positive base)
        (Lifted.integerTurns common.positive (1 - corners.chain.crossings)) := by
  have initial := backward.initial_eq.trans
    ((congrArg (fun chain => chain.terminalDirection) original_eq).trans corners.chain_terminal)
  have terminal := backward.terminal_eq.trans
    ((congrArg (fun chain => chain.initialDirection) original_eq).trans corners.chain_initial)
  have count := backward.crossings_eq.trans (congrArg (fun chain => -chain.crossings) original_eq)
  have reversed := backward.initial_compose_turn
  rewrite [initial, terminal, count] at reversed
  rewrite [periodFrom_turn corners period, ← Lifted.compose_assoc,
    Lifted.compose_comm (Lifted.positiveTurn common.positive corners.terminal) (Lifted.fullTurn common.positive),
    Lifted.compose_assoc, reversed, ← Lifted.compose_assoc,
    Lifted.compose_comm (Lifted.fullTurn common.positive) (Lifted.positiveTurn common.positive base),
    Lifted.compose_assoc]
  change Lifted.compose (Lifted.positiveTurn common.positive base)
    (Lifted.compose (Lifted.integerTurns common.positive 1)
      (Lifted.integerTurns common.positive (-corners.chain.crossings))) = _
  rewrite [Lifted.integerTurns_compose]
  rfl

end StarCaches

/-- The independently compared based-star coordinate traversal derives its same original signed interior defect. -/
theorem starFrom_turn (vertex : Fin vertexCount) (closed : (orders vertex).closed = true)
    (path : Incidence.Path surface.incidence (surface.links vertex).first (surface.links vertex).first)
    (path_eq : path = (surface.links vertex).closedPath closed) {base : Direction parameter}
    (corners : CornerCacheFrom (common := common) path base) (backward : ReverseCacheFrom corners)
    (original_eq : backward.original = corners.chain) (period : PeriodCacheFrom corners) :
    Lifted.compose period.chain.turn backward.turn =
      (Expression.interiorDefect (orders := orders) vertex).evaluate common := by
  have original : corners.chain.turn = Lifted.sum common.positive common.corner (orders vertex).corners := by
    cases path_eq
    exact corners.chain_turn.trans (common.closedPath_sum (surface.links vertex) closed)
  have reversed := backward.turn_eq.trans ((congrArg (fun chain => chain.turn.inverse) original_eq).trans
    (congrArg Lifted.inverse original))
  exact (congrArg₂ Lifted.compose (periodFrom_turn corners period) reversed).trans
    (Expression.evaluate_interiorDefect common vertex).symm

section WhiskerCaches

variable {first target : Corner owner} {route : Incidence.Path surface.incidence first target}
  {starPath : Incidence.Path surface.incidence target target}
  {initial starBase final : Direction parameter}
  (front : CornerCacheFrom (common := common) route initial)
  (inside : CornerCacheFrom (common := common) starPath starBase)
  (backward : ReverseCacheFrom inside) (period : PeriodCacheFrom inside)
  (back : CornerCacheFrom (common := common) route final) (returned : ReverseCacheFrom back)

/-- The actual whiskered coordinate boundary keeps the forward route, star and reversed return route in order. -/
@[expose] def whiskerFrom_points := front.points ++ ((period.points ++ backward.targets) ++ returned.targets)

/-- Retain the actual forward route, based star and reversed return caches with their certified coordinate joins. -/
@[expose] def whiskerFrom_refinement (original_eq : backward.original = inside.chain)
    (return_eq : returned.original = back.chain)
    (front_join : front.terminal = inside.terminal) (back_join : starBase = back.terminal) :
    CoordinateRealization.Refinement common.positive initial final
      (front.points ++ ((period.points ++ backward.targets) ++ returned.targets)) :=
  let enter := (CoordinateRealization.Refinement.ofOriginal front).cast rfl front_join
  let star := starFrom_refinement inside backward period original_eq
  let leave := (CoordinateRealization.Refinement.backward back returned return_eq).cast back_join.symm rfl
  enter.append (star.append leave)

/-- The routed refinement reads the same actual ordered coordinate boundary word. -/
theorem whiskerFrom_refinement_points (original_eq : backward.original = inside.chain)
    (return_eq : returned.original = back.chain)
    (front_join : front.terminal = inside.terminal) (back_join : starBase = back.terminal) :
    (whiskerFrom_refinement front inside backward period back returned
      original_eq return_eq front_join back_join).points =
      whiskerFrom_points front inside backward period back returned :=
  (whiskerFrom_refinement front inside backward period back returned
    original_eq return_eq front_join back_join).points_eq

/-- The routed refinement adopts the independent displacement of each same original forward or reversed piece. -/
theorem whiskerFrom_refinement_turn (original_eq : backward.original = inside.chain)
    (return_eq : returned.original = back.chain)
    (front_join : front.terminal = inside.terminal) (back_join : starBase = back.terminal) :
    (whiskerFrom_refinement front inside backward period back returned
      original_eq return_eq front_join back_join).turn =
      Lifted.compose front.chain.turn
        (Lifted.compose (Lifted.compose period.chain.turn backward.turn) returned.turn) := by
  change Lifted.compose ((CoordinateRealization.Refinement.ofOriginal front).cast rfl front_join).turn
    (Lifted.compose (starFrom_refinement inside backward period original_eq).turn
      ((CoordinateRealization.Refinement.backward back returned return_eq).cast back_join.symm rfl).turn) = _
  exact congrArg₂ Lifted.compose
    (CoordinateRealization.Refinement.turn_cast rfl front_join (CoordinateRealization.Refinement.ofOriginal front))
    (congrArg₂ Lifted.compose (starFrom_refinement_turn inside backward period original_eq)
      (CoordinateRealization.Refinement.turn_cast back_join.symm rfl (CoordinateRealization.Refinement.backward back
          returned return_eq)))

/-- The actual joined whiskered coordinate boundary ends at the retained return route's original initial point. -/
theorem whiskerFrom_terminal (front_join : front.terminal = inside.terminal) (back_join : starBase = back.terminal) :
    Polygon.Chain.terminal (Polygon.Turning.point initial)
        (whiskerFrom_points front inside backward period back returned) = Polygon.Turning.point final := by
  have firstJoin := front.terminal_point.trans (congrArg Polygon.Turning.point front_join)
  have secondJoin := (starFrom_terminal inside backward period).trans
    ((congrArg Polygon.Turning.point back_join).trans (back.terminal_point.symm.trans returned.source_eq.symm))
  rewrite [whiskerFrom_points, Polygon.Chain.terminal_append, firstJoin,
    Polygon.Chain.terminal_append, secondJoin, returned.targets_eq]
  exact (congrArg (fun source => Polygon.Chain.terminal source
    (Polygon.Chain.reversedTargets (Polygon.Turning.point final) back.points)) returned.source_eq).trans
    (Polygon.Chain.terminal_reversedTargets (Polygon.Turning.point final) back.points)

/-- The independent scanner of the actual whiskered coordinate word retains its endpoint phases and all three cuts. -/
theorem whiskerFrom_raw (front_join : front.terminal = inside.terminal) (back_join : starBase = back.terminal) :
    Basic.chainRaw coordinatePolynomial (Polygon.Turning.point initial)
        (whiskerFrom_points front inside backward period back returned) =
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial (Polygon.Turning.point final) -
        Polygon.Turning.vertexQuarterPhase coordinatePolynomial (Polygon.Turning.point initial) +
          4 * (front.chain.crossings + 1 - inside.chain.crossings - back.chain.crossings) := by
  have firstJoin := front.terminal_point.trans (congrArg Polygon.Turning.point front_join)
  have secondJoin := (starFrom_terminal inside backward period).trans
    ((congrArg Polygon.Turning.point back_join).trans (back.terminal_point.symm.trans returned.source_eq.symm))
  have firstRaw := front.chain.raw_eq
  rewrite [front.terminal_point, front_join] at firstRaw
  have lastRaw := back.chain.raw_eq
  rewrite [back.terminal_point, ← back_join] at lastRaw
  have starRaw := starFrom_raw_crossings inside backward period
  have returnedRaw := returned.raw_eq.trans (congrArg (fun reading : Int => -reading) lastRaw)
  change Basic.chainRaw coordinatePolynomial (Polygon.Turning.point initial)
    (front.points ++ ((period.points ++ backward.targets) ++ returned.targets)) = _
  rewrite [Basic.chainRaw_append, firstJoin, Basic.chainRaw_append, secondJoin,
    firstRaw, starRaw, returnedRaw]
  ring1

/-- Composing two actually compared endpoint branches adds their retained cut crossing counts. -/
private theorem branches_compose (first middle last : Direction parameter) (left right : Lifted parameter)
    (leftCount rightCount : Int)
    (left_eq : Lifted.compose (Lifted.positiveTurn common.positive first) left =
      Lifted.compose (Lifted.positiveTurn common.positive middle) (Lifted.integerTurns common.positive leftCount))
    (right_eq : Lifted.compose (Lifted.positiveTurn common.positive middle) right =
      Lifted.compose (Lifted.positiveTurn common.positive last) (Lifted.integerTurns common.positive rightCount)) :
    Lifted.compose (Lifted.positiveTurn common.positive first) (Lifted.compose left right) =
      Lifted.compose (Lifted.positiveTurn common.positive last)
        (Lifted.integerTurns common.positive (leftCount + rightCount)) := by
  rewrite [← Lifted.compose_assoc, left_eq, Lifted.compose_assoc,
    Lifted.compose_comm (Lifted.integerTurns common.positive leftCount) right, ← Lifted.compose_assoc,
    right_eq, Lifted.compose_assoc, Lifted.integerTurns_compose]
  exact congrArg (fun count => Lifted.compose (Lifted.positiveTurn common.positive last)
    (Lifted.integerTurns common.positive count)) (by ring1)

/-- The independently compared whiskered boundary carries its initial branch to its actual final branch and cuts. -/
theorem whiskerFrom_branch (original_eq : backward.original = inside.chain)
    (return_eq : returned.original = back.chain)
    (front_join : front.terminal = inside.terminal) (back_join : starBase = back.terminal) :
    Lifted.compose (Lifted.positiveTurn common.positive initial)
        (Lifted.compose front.chain.turn
          (Lifted.compose (Lifted.compose period.chain.turn backward.turn) returned.turn)) =
      Lifted.compose (Lifted.positiveTurn common.positive final)
        (Lifted.integerTurns common.positive
          (front.chain.crossings + 1 - inside.chain.crossings - back.chain.crossings)) := by
  have firstBranch := front.chain.initial_compose_turn
  rewrite [front.chain_initial, front.chain_terminal, front_join] at firstBranch
  have starBranch := starFrom_branch inside backward period original_eq
  have returnBranch := returned.initial_compose_turn
  have returnInitial := returned.initial_eq.trans
    ((congrArg (fun chain => chain.terminalDirection) return_eq).trans back.chain_terminal)
  have returnTerminal := returned.terminal_eq.trans
    ((congrArg (fun chain => chain.initialDirection) return_eq).trans back.chain_initial)
  have returnCount := returned.crossings_eq.trans (congrArg (fun chain => -chain.crossings) return_eq)
  rewrite [returnInitial, returnTerminal, returnCount, ← back_join] at returnBranch
  have lastBranch := branches_compose (common := common) inside.terminal starBase final
    (Lifted.compose period.chain.turn backward.turn) returned.turn
    (1 - inside.chain.crossings) (-back.chain.crossings) starBranch returnBranch
  have whole := branches_compose (common := common) initial inside.terminal final front.chain.turn
    (Lifted.compose (Lifted.compose period.chain.turn backward.turn) returned.turn)
    front.chain.crossings ((1 - inside.chain.crossings) + -back.chain.crossings) firstBranch lastBranch
  exact whole.trans (congrArg (fun count => Lifted.compose (Lifted.positiveTurn common.positive final)
    (Lifted.integerTurns common.positive count)) (by ring1))

end WhiskerCaches

/-- The independently compared route, based star and actual reversed return path derive the original enclosed defect. -/
theorem whiskerFrom_turn (vertex : Fin vertexCount) (closed : (orders vertex).closed = true)
    {first : Corner owner} (route : Incidence.Path surface.incidence first (surface.links vertex).first)
    (path : Incidence.Path surface.incidence (surface.links vertex).first (surface.links vertex).first)
    (path_eq : path = (surface.links vertex).closedPath closed)
    {initial starBase final : Direction parameter}
    (front : CornerCacheFrom (common := common) route initial)
    (inside : CornerCacheFrom (common := common) path starBase) (backward : ReverseCacheFrom inside)
    (original_eq : backward.original = inside.chain) (period : PeriodCacheFrom inside)
    (back : CornerCacheFrom (common := common) route final) (returned : ReverseCacheFrom back)
    (return_eq : returned.original = back.chain) :
    Lifted.compose front.chain.turn (Lifted.compose (Lifted.compose period.chain.turn backward.turn) returned.turn) =
      (Expression.interiorDefect (orders := orders) vertex).evaluate common := by
  have starTurn := starFrom_turn vertex closed path path_eq inside backward original_eq period
  have returnTurn := returned.turn_eq.trans ((congrArg (fun chain => chain.turn.inverse) return_eq).trans
    (congrArg Lifted.inverse back.chain_turn))
  rewrite [front.chain_turn, starTurn, returnTurn,
    Lifted.compose_comm ((Expression.interiorDefect (orders := orders) vertex).evaluate common), ← Lifted.compose_assoc,
    Lifted.compose_inverse, Lifted.zero_compose]
  rfl

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling

end
