module
import Purelib.Data.List.Map
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Nat.Order
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.ClosingReadings
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.BoundaryReturn
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.ClosingCoordinates
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.FineSideArea
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.JoinedSideArea
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.JoinedSidePolygons
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.JoinedSideReadings
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Integration.Path.IncrementArea
import Purelib.Riemann.Normalization.InverseRootPolynomial
import Purelib.Riemann.Topology.SquareRootContinuationChain
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.ClosingPolygons
public import Purelib.Integration.Path.IncrementAreaClosure
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Order.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Sequence
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Boundary
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PathArea
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PathCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocalCurve
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Riemann.Integration.PreparedSubdivisionModelCore
import Purelib.Riemann.Paths.OwnerTraceReadings
import Purelib.Riemann.Paths.PreparedPathGluing
import Purelib.Riemann.Paths.PreparedPathParentCaches
import Purelib.Riemann.Paths.PreparedPathPrimitiveCover
import Purelib.Riemann.Paths.PreparedPathTrace
import Purelib.Tactic.Ring

public section

/-!
# Closed cap boundary polygons with requested integration and area errors

One cap polynomial sample and one retained parent bank supply all readings.
The final common stage pays the internal junctions and the actual root-return
join. The closing edge is the cached endpoint discrepancy; it closes exactly,
preserves the signed polygon area, and is below the requested total budget.
-/

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Boundary

open Purelib.Curves
open Purelib.Data
open Purelib
open Purelib.Geometry
open Purelib.Integration
open Purelib.Riemann

open Purelib.Data.Gaussian.Basic.Canonical

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PathCover.Bank.FineSamples (Junction ClosingRequest)

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {collar :
  ReciprocalExteriorCollar.Data curve}
  {cap : ReciprocalInnerInverse.Data curve collar}
  {owner : Topology.SquareRootContinuationChain.Owner
    ((HyperellipticReciprocal.polynomial curve).eval collar.box.anchor)}
  {differential : Differentials.Basic.Differential genus}

set_option genInjectivity false in
/-- A joined cap comparison and closing request with separate total and area targets.

The total comparison receives one quarter of its target; closing retains the original endpoint requests. -/
structure AreaRequest (data : Data cap owner differential) (totalTarget
  areaTarget : Normalization.InverseRootPolynomial.Coordinate) (floor : Nat) where
  /-- The original joined comparison with a quarter of the total target. -/ comparison :
    PathCover.AreaRequest data.covered (totalTarget / 4) areaTarget floor
  /-- The closing request on the original comparison's endpoint owners. -/ closing :
    PathCover.Bank.ClosingJoin data.covered.bank
  /-- The original total target is positive. -/ positive : 0 < totalTarget

constructive_injectivity AreaRequest

namespace AreaRequest

variable {data : Data cap owner differential} {totalTarget areaTarget :
  Normalization.InverseRootPolynomial.Coordinate} {floor : Nat}

/-- Read the original comparison request's sufficient stage. -/
@[expose] public def index (request : AreaRequest data totalTarget
  areaTarget floor) : Nat := request.comparison.index

/-- Prepare the original quarter-target area comparison and its retained closing coordinates. -/
@[expose] public def build (data : Data cap owner differential)
  (totalTarget areaTarget : Normalization.InverseRootPolynomial.Coordinate)
    (totalPositive : 0 < totalTarget) (areaPositive : 0 < areaTarget) (floor : Nat) :
      AreaRequest data totalTarget areaTarget floor :=
  ⟨PathCover.AreaRequest.build data.covered (totalTarget / 4) areaTarget
    (Data.Rat.Bounds.Quarter.quarter_pos totalPositive) areaPositive floor,
      closingCoordinates data, totalPositive⟩

/-- The retained comparison stage meets the requested floor. -/
theorem floor_le (request : AreaRequest data totalTarget areaTarget floor)
  : floor ≤ request.index := request.comparison.floor_le

set_option genInjectivity false in
/-- Retained joined comparison, closing readings, endpoint connector and closed polygon for `Evaluation`. -/
structure EvaluationReadings (request : AreaRequest data totalTarget areaTarget floor)
    {capIndex : Nat} {box : Rational.Box} (sample : Primitives.Sample cap differential capIndex box) where
  /-- The actual original joined comparison. -/
  joined : PathCover.AreaRequest.Evaluation request.comparison sample
  /-- The retained closing readings. -/
  closing : List (Junction (totalTarget / 4))
  /-- The actual endpoint-closing increment. -/
  connector : Normalization.InverseRootPolynomial.Gaussian
  /-- The literal flattened original connection followed by its connector. -/
  polygon : Path.IncrementArea.Summary
    ((joined.connections.map (fun block => block.1 :: block.2)).flatten ++ [connector])

set_option genInjectivity false in
/-- Closing-reading count, stage-index and connector laws for `Evaluation`. -/
structure EvaluationClosingLaws (request : AreaRequest data totalTarget areaTarget floor)
    {capIndex : Nat} {box : Rational.Box} (sample : Primitives.Sample cap differential capIndex box)
    (readings : EvaluationReadings request sample) : Prop where
  /-- There are no closing readings for an empty parent family and one otherwise. -/
  closing_count : readings.closing.length = if data.covered.cache.parents = [] then 0 else 1
  /-- Both original closing indices meet the retained joined stage. -/
  closing_indices : ∀ item ∈ readings.closing,
    item.comparison.leftIndex ≤ readings.joined.stage ∧ item.comparison.rightIndex ≤ readings.joined.stage
  /-- The connector is the negative of the original joined total. -/
  connector_eq : readings.connector = -readings.joined.chart.total
  /-- The connector is the first endpoint minus the last endpoint. -/
  connector_endpoints :
    readings.connector = readings.joined.separated.fine.firstValue - readings.joined.separated.fine.lastValue
  /-- The connector is exactly the sum of the retained closing readings. -/
  connector_readings : readings.connector =
    Gaussian.Norm.Sum.Basic.gaussianSum (readings.closing.map (fun item =>
      item.source.first.sample readings.joined.stage - item.source.last.sample readings.joined.stage))
  /-- The actual connector magnitude is below one quarter of the total target. -/
  connector_small : Gaussian.Norm.Basic.normSq readings.connector < totalTarget / 4

set_option genInjectivity false in
/-- Closed-polygon total, area and accuracy laws for `Evaluation`. -/
structure EvaluationPolygonLaws (request : AreaRequest data totalTarget areaTarget floor)
    {capIndex : Nat} {box : Rational.Box} (sample : Primitives.Sample cap differential capIndex box)
    (readings : EvaluationReadings request sample) : Prop where
  /-- The retained polygon has total zero. -/
  polygon_total : readings.polygon.total = 0
  /-- Closing preserves the original joined path's area. -/
  polygon_area : readings.polygon.area = readings.joined.chart.area
  /-- The original comparison and closed polygon totals differ by less than the total target. -/
  total_close : Gaussian.Norm.Basic.normSq (readings.polygon.total - readings.joined.right.total) < totalTarget
  /-- Their actual areas differ by less than the independently retained area target. -/
  area_close : Gaussian.Norm.Basic.normSq (readings.polygon.area - readings.joined.right.area) < areaTarget

set_option genInjectivity false in
/-- The actual joined comparison, retained closing readings and closed polygon.

The endpoint connector closes the literal flattened path, preserves its area and retains separate total and area error
bounds. -/
structure Evaluation (request : AreaRequest data totalTarget areaTarget floor)
    {capIndex : Nat} {box : Rational.Box} (sample : Primitives.Sample cap differential capIndex box) where
  /-- The retained joined comparison, closing readings, connector and closed polygon. -/
  readings : EvaluationReadings request sample
  /-- The closing-reading and connector laws. -/
  closingLaws : EvaluationClosingLaws request sample readings
  /-- The closed-polygon total, area and accuracy laws. -/
  polygonLaws : EvaluationPolygonLaws request sample readings

constructive_injectivity Evaluation

namespace Evaluation

/-- The actual original joined comparison. -/
abbrev joined {request : AreaRequest data totalTarget areaTarget floor}
    {capIndex : Nat} {box : Rational.Box} {sample : Primitives.Sample cap differential capIndex box}
    (evaluation : Evaluation request sample) :
    PathCover.AreaRequest.Evaluation request.comparison sample :=
  evaluation.readings.joined

/-- The retained closing readings. -/
abbrev closing {request : AreaRequest data totalTarget areaTarget floor}
    {capIndex : Nat} {box : Rational.Box} {sample : Primitives.Sample cap differential capIndex box}
    (evaluation : Evaluation request sample) : List (Junction (totalTarget / 4)) :=
  evaluation.readings.closing

/-- The actual endpoint-closing increment. -/
abbrev connector {request : AreaRequest data totalTarget areaTarget floor}
    {capIndex : Nat} {box : Rational.Box} {sample : Primitives.Sample cap differential capIndex box}
    (evaluation : Evaluation request sample) : Normalization.InverseRootPolynomial.Gaussian :=
  evaluation.readings.connector

/-- The literal flattened original connection followed by its connector. -/
abbrev polygon {request : AreaRequest data totalTarget areaTarget floor}
    {capIndex : Nat} {box : Rational.Box} {sample : Primitives.Sample cap differential capIndex box}
    (evaluation : Evaluation request sample) :
    Path.IncrementArea.Summary
      ((evaluation.joined.connections.map (fun block => block.1 :: block.2)).flatten ++ [evaluation.connector]) :=
  evaluation.readings.polygon

/-- There are no closing readings for an empty parent family and one otherwise. -/
theorem closing_count {request : AreaRequest data totalTarget areaTarget floor}
    {capIndex : Nat} {box : Rational.Box} {sample : Primitives.Sample cap differential capIndex box}
    (evaluation : Evaluation request sample) :
    evaluation.closing.length = if data.covered.cache.parents = [] then 0 else 1 :=
  evaluation.closingLaws.closing_count

/-- Both original closing indices meet the retained joined stage. -/
theorem closing_indices {request : AreaRequest data totalTarget areaTarget floor}
    {capIndex : Nat} {box : Rational.Box} {sample : Primitives.Sample cap differential capIndex box}
    (evaluation : Evaluation request sample) :
    ∀ item ∈ evaluation.closing,
      item.comparison.leftIndex ≤ evaluation.joined.stage ∧ item.comparison.rightIndex ≤ evaluation.joined.stage :=
  evaluation.closingLaws.closing_indices

/-- The connector is the negative of the original joined total. -/
theorem connector_eq {request : AreaRequest data totalTarget areaTarget floor}
    {capIndex : Nat} {box : Rational.Box} {sample : Primitives.Sample cap differential capIndex box}
    (evaluation : Evaluation request sample) :
    evaluation.connector = -evaluation.joined.chart.total :=
  evaluation.closingLaws.connector_eq

/-- The connector is the first endpoint minus the last endpoint. -/
theorem connector_endpoints {request : AreaRequest data totalTarget areaTarget floor}
    {capIndex : Nat} {box : Rational.Box} {sample : Primitives.Sample cap differential capIndex box}
    (evaluation : Evaluation request sample) :
    evaluation.connector = evaluation.joined.separated.fine.firstValue - evaluation.joined.separated.fine.lastValue :=
  evaluation.closingLaws.connector_endpoints

/-- The connector is exactly the sum of the retained closing readings. -/
theorem connector_readings {request : AreaRequest data totalTarget areaTarget floor}
    {capIndex : Nat} {box : Rational.Box} {sample : Primitives.Sample cap differential capIndex box}
    (evaluation : Evaluation request sample) :
    evaluation.connector =
      Gaussian.Norm.Sum.Basic.gaussianSum (evaluation.closing.map (fun item =>
        item.source.first.sample evaluation.joined.stage - item.source.last.sample evaluation.joined.stage)) :=
  evaluation.closingLaws.connector_readings

/-- The actual connector magnitude is below one quarter of the total target. -/
theorem connector_small {request : AreaRequest data totalTarget areaTarget floor}
    {capIndex : Nat} {box : Rational.Box} {sample : Primitives.Sample cap differential capIndex box}
    (evaluation : Evaluation request sample) :
    Gaussian.Norm.Basic.normSq evaluation.connector < totalTarget / 4 :=
  evaluation.closingLaws.connector_small

/-- The retained polygon has total zero. -/
theorem polygon_total {request : AreaRequest data totalTarget areaTarget floor}
    {capIndex : Nat} {box : Rational.Box} {sample : Primitives.Sample cap differential capIndex box}
    (evaluation : Evaluation request sample) :
    evaluation.polygon.total = 0 :=
  evaluation.polygonLaws.polygon_total

/-- Closing preserves the original joined path's area. -/
theorem polygon_area {request : AreaRequest data totalTarget areaTarget floor}
    {capIndex : Nat} {box : Rational.Box} {sample : Primitives.Sample cap differential capIndex box}
    (evaluation : Evaluation request sample) :
    evaluation.polygon.area = evaluation.joined.chart.area :=
  evaluation.polygonLaws.polygon_area

/-- The original comparison and closed polygon totals differ by less than the total target. -/
theorem total_close {request : AreaRequest data totalTarget areaTarget floor}
    {capIndex : Nat} {box : Rational.Box} {sample : Primitives.Sample cap differential capIndex box}
    (evaluation : Evaluation request sample) :
    Gaussian.Norm.Basic.normSq (evaluation.polygon.total - evaluation.joined.right.total) < totalTarget :=
  evaluation.polygonLaws.total_close

/-- Their actual areas differ by less than the independently retained area target. -/
theorem area_close {request : AreaRequest data totalTarget areaTarget floor}
    {capIndex : Nat} {box : Rational.Box} {sample : Primitives.Sample cap differential capIndex box}
    (evaluation : Evaluation request sample) :
    Gaussian.Norm.Basic.normSq (evaluation.polygon.area - evaluation.joined.right.area) < areaTarget :=
  evaluation.polygonLaws.area_close

end Evaluation

/-- Refine the original comparison once to the common junction and closing stage, then close its cached path with the
retained endpoint connector. -/
@[expose] public def evaluate (request : AreaRequest data totalTarget
  areaTarget floor)
    {capIndex : Nat} {box : Rational.Box}
    (sample : Primitives.Sample cap differential capIndex box) (later :
      request.index ≤ capIndex) :
    Evaluation request sample := open Purelib.Polynomial in by
  change request.comparison.separated.index ≤ capIndex at later
  have indices := request.comparison.separated.index_eq ▸ later
  have polynomialLater := (Data.Nat.Order.le_max_left _ _).trans indices
  have fineLater := (Data.Nat.Order.le_max_right _ _).trans indices
  let polynomial := request.comparison.separated.polynomial.evaluatePolynomial sample polynomialLater
  let initial := PathCover.Bank.FineSamples.build polynomial.samples
    request.comparison.separated.fine fineLater
  let junctions := PathCover.Bank.FineSamples.JunctionRequests.build initial
    (PathCover.Bank.FineSamples.EndpointJoins.build initial
      data.covered.coordinates)
    request.comparison.budget.tolerance request.comparison.budget.positive
  let closing := ClosingRequest.build initial request.closing (totalTarget / 4) (Data.Rat.Bounds.Quarter.quarter_pos
    request.positive)
  let stage := max initial.stage (max junctions.stage closing.stage)
  have firstReady : initial.stage ≤ stage := Data.Nat.Order.le_max_left _ _
  have junctionReady : junctions.stage ≤ stage := (Data.Nat.Order.le_max_left _ _).trans (Data.Nat.Order.le_max_right _
    _)
  have closingReady : closing.stage ≤ stage := (Data.Nat.Order.le_max_right _ _).trans (Data.Nat.Order.le_max_right _ _)
  let fine := initial.refine fineLater stage firstReady
  have junctionValues : fine.gaps = junctions.items.map (fun item => item.source.first.sample stage -
    item.source.last.sample stage) := by
    rw [PathCover.Bank.FineSamples.gaps_refine, ← junctions.sources_eq,
      Data.List.Map.map_map]
    rfl
  let joined := request.comparison.evaluateReadings sample later polynomial fine junctions.items stage
    (fun item member => let bounds := Junction.indices_le junctions.items item member
      ⟨bounds.1.trans (junctions.stage_eq ▸ junctionReady), bounds.2.trans (junctions.stage_eq ▸ junctionReady)⟩)
    junctionValues (fun gap member => (junctions.gaps_small fineLater stage firstReady junctionReady gap member).le)
  have totalEq : joined.chart.total = fine.lastValue - fine.firstValue := fine.connected_total_endpoints
  have connectorEq : -joined.chart.total = fine.firstValue - fine.lastValue := by rw [totalEq]; ring1
  have small : Gaussian.Norm.Basic.normSq (-joined.chart.total) < totalTarget / 4 := by
    rw [connectorEq]
    exact closing.close fineLater stage firstReady closingReady
  let polygon := Path.IncrementAreaClosure.Summary.close joined.chart
  have totalClose : Gaussian.Norm.Basic.normSq (polygon.total - joined.right.total) < totalTarget := by
    have estimate := Clearance.Box.Boundary.Basic.BoundaryClearance.normSq_add_lt_of_quarters small
      joined.total_close.le
    change Gaussian.Norm.Basic.normSq (0 - joined.right.total) < totalTarget
    exact (congrArg Gaussian.Norm.Basic.normSq (show (0 : Normalization.InverseRootPolynomial.Gaussian) -
      joined.right.total =
      -joined.chart.total + (joined.chart.total - joined.right.total) by ring1)).trans_lt estimate
  exact ⟨⟨joined, closing.items, -joined.chart.total, polygon⟩,
    ⟨closing.count_eq,
      (fun item member => let bounds := Junction.indices_le closing.items item member
        ⟨bounds.1.trans (closing.stage_eq ▸ closingReady), bounds.2.trans (closing.stage_eq ▸ closingReady)⟩),
      rfl, connectorEq, connectorEq.trans (closing.value_eq fineLater stage firstReady), small⟩,
    ⟨rfl, rfl, totalClose, joined.area_close⟩⟩

end AreaRequest
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Boundary
