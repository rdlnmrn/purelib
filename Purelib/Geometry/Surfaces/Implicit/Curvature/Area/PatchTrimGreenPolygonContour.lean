module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.PatchTrimGreenPolygon
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureConnectionParentPathOrbit
import Purelib.Geometry.Rational.Polygon.Vertical.Period.SourceBoundary.Clock
import Purelib.Data.List.Filter
import Purelib.Data.List.Map
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Sweep subdivision of a retained implicit contour connection word -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank

open Purelib.Data.Fin.Bijection (Orbit)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Polygon
open Vertical (Region SourceSegment)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Boundary (ChartWithin)

/-- The rational planar coordinates of an original contour tag. -/
private def point (tag : Canonical) : Point Rational := ⟨tag.re, tag.im⟩

/-- The ordered sinks are the tail of the ordered sources with the exact final point appended. -/
private theorem endpointLists {word : List (Canonical × Canonical)} {start finish : Canonical}
    (path : PathEndpoints Prod.fst Prod.snd word start finish) :
    point start :: word.map (fun edge => point edge.2) =
      word.map (fun edge => point edge.1) ++ [point finish] := by
  induction path with
  | nil => rfl
  | @cons edge remaining finish later tail =>
    exact congrArg (List.cons (point edge.1)) tail

/-- Pairing the two projections preserves each directed edge of the original word. -/
private theorem zipEdgePoints : ∀ word : List (Canonical × Canonical),
    List.zip (word.map fun edge => point edge.1) (word.map fun edge => point edge.2) =
      word.map (fun edge => (point edge.1, point edge.2))
  | [] => rfl
  | edge :: rest => congrArg (List.cons (point edge.1, point edge.2)) (zipEdgePoints rest)

/-- Consecutive vertices of the original closed point word recover every directed occurrence. -/
private theorem closedPointPairs {word : List (Canonical × Canonical)} {anchor : Canonical}
    (path : PathEndpoints Prod.fst Prod.snd word anchor anchor) :
    let points := word.map fun edge => point edge.1
    List.zip points (points.tail ++ points.take 1) = word.map (fun edge => (point edge.1, point edge.2)) := by
  cases word with
  | nil => rfl
  | cons edge tail =>
    have ends := congrArg List.tail (endpointLists path)
    rw [path.cons_start] at ends
    change ((edge :: tail).map fun pair => point pair.2) =
      (tail.map fun pair => point pair.1) ++ [point edge.1] at ends
    change List.zip ((edge :: tail).map fun pair => point pair.1)
      ((tail.map fun pair => point pair.1) ++ [point edge.1]) = _
    rw [← ends]
    exact zipEdgePoints (edge :: tail)

/-- A source chord changes position exactly when its two retained endpoints differ. -/
private def changesPoint (edge : Canonical × Canonical) : Bool := decide (edge.1 ≠ edge.2)

/-- A stationary edge is omitted from the polygon sweep. -/
private theorem stationaryRejected (edge : Canonical × Canonical) (same : edge.1 = edge.2) :
    ¬ changesPoint edge = true := by
  intro accepted
  exact (of_decide_eq_true accepted : edge.1 ≠ edge.2) same

/-- Dropping stationary edges preserves the exact initial and final point of the original path. -/
private theorem changingPath {word : List (Canonical × Canonical)} {start finish : Canonical}
    (path : PathEndpoints Prod.fst Prod.snd word start finish) :
    PathEndpoints Prod.fst Prod.snd (word.filter changesPoint) start finish := by
  induction path with
  | nil => exact .nil _
  | @cons edge rest finish later tail =>
    by_cases same : edge.1 = edge.2
    · rw [Filter.filter_cons_of_neg (stationaryRejected edge same)]
      exact tail.castStart same.symm
    · rw [Filter.filter_cons_of_pos (predicate := changesPoint) (decide_eq_true same)]
      exact .cons tail

variable {equation trim : Sparse Rational 3} {count : Nat} {bank : Fin count → ChartArc equation trim}
variable {attempts : FaceAttempts bank} (closed : ClosedBank attempts) {start : Fin count}
variable (orbit : Orbit closed.permutation start)
variable {requests : ∀ position : Fin orbit.length, Boundary.ReadingRequest (bank (orbit.node position)).patch trim}
variable {observed : BoundaryObservation orbit requests} {clock : Quadrature}
variable (paths : ∀ position, Observation.AngularObservation (observed.get position) clock)

/-- Keep the original directed contour occurrences whose endpoints differ. -/
public def connectionPolygonEdges : List (Canonical × Canonical) :=
  (closed.connectionContourEdges orbit paths).filter changesPoint

/-- Read the same positively oriented contour points, omitting only stationary original edges. -/
public def connectionPolygonPoints : List (Point Rational) :=
  (closed.connectionPolygonEdges orbit paths).map fun edge => point edge.1

/-- Prepare the original sampled contour with the existing checked polygon sweep. -/
public def prepareConnectionPolygon : Region.Preparation [closed.connectionPolygonPoints orbit paths] :=
  Region.prepare [closed.connectionPolygonPoints orbit paths]

/-- The coarse sweep sides recover the nonstationary original directed contour edges in order. -/
public theorem connectionPolygon_edges (region : Region [closed.connectionPolygonPoints orbit paths]) :
    (region.sweep.edges.map fun edge => ((⟨edge.start.x, edge.start.y⟩ : Canonical),
      (⟨edge.finish.x, edge.finish.y⟩ : Canonical))) =
      closed.connectionPolygonEdges orbit paths := by
  let points := closed.connectionPolygonPoints orbit paths
  let read (p : Point Rational × Point Rational) : Canonical × Canonical := ⟨⟨p.1.x, p.1.y⟩, ⟨p.2.x, p.2.y⟩⟩
  rw [region.sweep.edges_eq]
  calc
    _ = ((Vertical.edges [points] 0).map fun edge => (edge.start, edge.finish)).map read := by
      rw [Map.map_map]
      rfl
    _ = (List.zip points (points.tail ++ points.take 1)).map read :=
      congrArg (List.map read) (Vertical.edges_single_endpoints points 0)
    _ = closed.connectionPolygonEdges orbit paths := by
      let word := closed.connectionPolygonEdges orbit paths
      have moves : PathEndpoints Prod.fst Prod.snd word _ _ :=
        changingPath (closed.connectionContourEdges_path orbit paths)
      have pairs := closedPointPairs moves
      have pointsRead : points = word.map (fun edge => point edge.1) := rfl
      change (List.zip points (points.tail ++ points.take 1)).map read = _
      rw [pointsRead, pairs, Map.map_map]
      change word.map id = word
      exact Map.map_id word

/-- The boundary observation reads exactly the sweep cuts of each original contour side. -/
public theorem connectionPolygon_splitEdges (region : Region [closed.connectionPolygonPoints orbit paths]) :
    PolygonGreen.sourceEdges region =
      (region.sweep.edges.flatMap fun edge => edge.segments region.sweep.axis.coordinates region.triangles.events).map
        SourceSegment.endpoints := by
  have keep : (region.sweep.edges.filter fun edge => decide (edge.component = 0)) = region.sweep.edges := by
    rw [region.sweep.edges_eq]
    exact Vertical.edges_single_filter (closed.connectionPolygonPoints orbit paths) 0
  rw [PolygonGreen.sourceEdges_eq]
  rw [show (region.triangles.sourceTransitions.map fun transition => transition.1.endpoints) =
    (region.triangles.sourceTransitions.map Prod.fst).map SourceSegment.endpoints by
      rw [Map.map_map]
      rfl]
  rw [region.triangles.sourceTransitions_single (by rfl), keep]

variable {ambient : Box} {normal : Fin 3} {parent : Patch equation ambient normal}
variable {derivatives : DerivativeRanges equation ambient} {jet : PolynomialJet derivatives}
variable {grid : Quadrature} {depth : Nat}
variable {loops : List (List (Point Rational))} {region : Region loops}

/-- A stationary edge has zero signed connection in the exact common graph lift. -/
private theorem stationaryChord (parent : Patch equation ambient normal)
    (derivatives : DerivativeRanges equation ambient) (grid : Quadrature) (depth : Nat)
    (edge : Canonical × Canonical) (same : edge.1 = edge.2) :
    liftedChord parent derivatives grid depth edge = 0 := by
  let value := liftedChord parent derivatives grid depth edge
  have swapped : edge.swap = edge := Prod.ext same.symm same
  have zero := liftedChord_swap parent derivatives grid depth edge
  rw [swapped] at zero
  have half : (value + value) / 2 = 0 :=
    (congrArg (fun source : Rational => source / 2) zero).trans (Fraction.Field.zero_div_direct _)
  calc
    value = value / 2 + value / 2 := (Fraction.Field.two_halves value).symm
    _ = (value + value) / 2 := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ = 0 := half

/-- The original measured coarse chord sum is unchanged by omitting stationary edges. -/
private theorem sum_changingChords (parent : Patch equation ambient normal)
    (derivatives : DerivativeRanges equation ambient) (grid : Quadrature) (depth : Nat)
    (word : List (Canonical × Canonical)) :
    let read := liftedChord parent derivatives grid depth
    ((word.filter changesPoint).map read).sum = (word.map read).sum := by
  dsimp only
  induction word with
  | nil => rfl
  | cons edge rest tail =>
    by_cases same : edge.1 = edge.2
    · rw [Filter.filter_cons_of_neg (stationaryRejected edge same)]
      change _ = liftedChord parent derivatives grid depth edge + _
      rw [stationaryChord parent derivatives grid depth edge same, Fraction.Field.zero_add]
      exact tail
    · rw [Filter.filter_cons_of_pos (predicate := changesPoint) (decide_eq_true same)]
      change liftedChord parent derivatives grid depth edge + _ = liftedChord parent derivatives grid depth edge + _
      exact congrArg (fun value => liftedChord parent derivatives grid depth edge + value) tail

set_option genInjectivity false in
/-- Compare the original implicit boundary connection with its exact swept polygon boundary.

The selected polygon comes from the sampled contour or the checked kept
wall polygon. The common graph lift reads both the original sampled
contour and the actual polygon. Their signed-reading discrepancy is
charged separately from the original retag fee.
-/
public structure ConnectionPolygon (boundary : BoundaryTotal observed)
    (polygon : PolygonGreen.Reading parent jet grid depth region) where
  /-- The comparison uses one of the two original curve-supported polygon loops. -/
  source_eq : loops = [closed.connectionPolygonPoints orbit paths] ∨ loops = [closed.keptPolygon orbit]
  /-- The original directed chord reading before the polygon's sweep cuts. -/
  contour : Rational
  /-- Every coarse chord comes from the same retained contour and common lift. -/
  contour_eq : contour = ((closed.connectionContourEdges orbit paths).map
    (liftedChord parent derivatives grid depth)).sum
  /-- The accumulated original local chord, common retag and wall connector fee. -/
  connectorFee : Rational
  /-- The fee pays the original boundary connection retagging. -/
  connector_gap_le : Fraction.abs (boundary.terms.connection - contour) ≤ connectorFee

namespace ConnectionPolygon

variable {closed orbit paths} {boundary : BoundaryTotal observed}
variable {polygon : PolygonGreen.Reading parent jet grid depth region}

/-- The same retained pre-cut reading is the actual sweep's coarse side sum. -/
public theorem contour_eq_original {sampled : Region [closed.connectionPolygonPoints orbit paths]}
    {polygon : PolygonGreen.Reading parent jet grid depth sampled}
    (saved : closed.ConnectionPolygon orbit paths boundary polygon) :
    saved.contour = (sampled.sweep.edges.map fun edge => liftedChord parent derivatives grid depth
      (⟨edge.start.x, edge.start.y⟩, ⟨edge.finish.x, edge.finish.y⟩)).sum := by
  rw [saved.contour_eq,
    ← sum_changingChords parent derivatives grid depth (closed.connectionContourEdges orbit paths)]
  change ((closed.connectionPolygonEdges orbit paths).map
    (liftedChord parent derivatives grid depth)).sum = _
  rw [← closed.connectionPolygon_edges orbit paths sampled]
  rw [Map.map_map]
  rfl

/-- Pay the measured difference from the original sampled contour to the actual polygon boundary. -/
public def polygonFee (saved : closed.ConnectionPolygon orbit paths boundary polygon) : Rational :=
  Fraction.abs (saved.contour - polygon.boundary)

/-- The original signed connection differs from the polygon boundary within both retained fees. -/
public theorem gap_le (saved : closed.ConnectionPolygon orbit paths boundary polygon) :
    Fraction.abs (boundary.terms.connection - polygon.boundary) ≤ saved.connectorFee + saved.polygonFee := by
  rw [show boundary.terms.connection - polygon.boundary =
    (boundary.terms.connection - saved.contour) + (saved.contour - polygon.boundary) by ring1]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct saved.connector_gap_le le_rfl)

end ConnectionPolygon

/-- Read the original contour once and retain the certified source of the selected polygon. -/
private def compareConnectionPolygon (boundary : BoundaryTotal observed)
    (polygon : PolygonGreen.Reading parent jet grid depth region)
    (source : loops = [closed.connectionPolygonPoints orbit paths] ∨ loops = [closed.keptPolygon orbit])
    (charts : ∀ index, ChartWithin ambient normal (bank index))
    (period_eq : ∀ position, (requests position).period = grid) :
    closed.ConnectionPolygon orbit paths boundary polygon :=
  let saved := closed.readConnectionContour orbit paths parent derivatives depth grid charts period_eq boundary
  ⟨source, saved.val.1, saved.property.1, saved.val.2, saved.property.2⟩

/-- Compare the original observations against the checked sampled contour polygon. -/
public def readConnectionPolygon {sampled : Region [closed.connectionPolygonPoints orbit paths]}
    (boundary : BoundaryTotal observed) (polygon : PolygonGreen.Reading parent jet grid depth sampled)
    (charts : ∀ index, ChartWithin ambient normal (bank index))
    (period_eq : ∀ position, (requests position).period = grid) :
    closed.ConnectionPolygon orbit paths boundary polygon :=
  closed.compareConnectionPolygon orbit paths boundary polygon (Or.inl rfl) charts period_eq

/-- Pay the comparison against the independently checked original shared-wall polygon.

This path also applies when the sampled contour has a witnessed polygon
admission failure. The actual removed bends and sweep cuts are charged
by the measured difference of the two signed readings.
-/
public def readKeptConnectionPolygon {kept : Region [closed.keptPolygon orbit]}
    (boundary : BoundaryTotal observed) (polygon : PolygonGreen.Reading parent jet grid depth kept)
    (charts : ∀ index, ChartWithin ambient normal (bank index))
    (period_eq : ∀ position, (requests position).period = grid) :
    closed.ConnectionPolygon orbit paths boundary polygon :=
  closed.compareConnectionPolygon orbit paths boundary polygon (Or.inr rfl) charts period_eq

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank
