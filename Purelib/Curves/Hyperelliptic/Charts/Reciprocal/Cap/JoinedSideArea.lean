module
import Purelib.Data.Nat.Order
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.List.Map
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.Polynomial.Geometry.ClearPath

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.FineSideArea
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.JoinedSideReadings
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PathArea
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PathCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Data.Rat.Fraction.Compatibility
import Purelib.Geometry.Path.Gaussian.IncrementArea
import Purelib.Integration.Path.IncrementAreaJoins
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.JoinedSidePolygons
import Init.Prelude
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Sequence
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocalCurve
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Integration.Polynomial.Gaussian.Cell.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Roots.SquareRoot.Continuation

open Purelib.Data.Gaussian.Norm

public section

/-!
# Requested area of the joined cap-side path

The default side request refines every retained polygon at one common chart
index and inserts the actual endpoint differences between successive parents.
Both connector totals and their complete area cost are paid independently of
the number of children. Source polynomial calculations are retained throughout.
-/

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PathCover

open Purelib
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PathArea
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PathCover
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PathCover.Bank
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PathCover.Bank.FineSamples
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Rat.Bounds
open Purelib.Integration.Path
open Purelib.Integration.Polynomial.Gaussian.Path.Basic
open Purelib.Curves.Hyperelliptic.Integration
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Approximation.InverseRootPolynomial (Gaussian Coordinate)
open Purelib.Data.Gaussian.Basic.Canonical
open _root_.Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Integration.Path.IncrementArea (pathArea Summary)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PathCover.Bank.FineSamples (Junction)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PathArea (PolynomialRequest SideAreaBudget)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements (DirectBlockRefinement)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)

variable {genus : Nat} {curve : HyperellipticCurve genus} {collar :
  ReciprocalExteriorCollar.Data curve}
  {cap : ReciprocalInnerInverse.Data curve collar} {differential :
    Differential genus}
  {capIndex : Nat} {box : Geometry.Rational.Box}
  {first last : InverseRootPolynomial.Gaussian}
  {path : Polynomial.Geometry.ClearPath
    (HyperellipticReciprocal.polynomial curve) collar.box first last}
  {owner : SquareRootContinuationChain.Owner
    ((HyperellipticReciprocal.polynomial curve).eval first)}

/-- A complete cap-side area request with retained fine polygons and paid junction connectors.

The original polynomial requests and finite parent-count budget pay separate total and area targets at a common
chart-reading stage. -/
structure AreaRequest (data : Data cap path owner differential) (totalTarget areaTarget :
  InverseRootPolynomial.Coordinate) (floor : Nat) where
  /-- The retained separated-polygon request or its exact evaluated cache. -/ separated : SeparatedAreaRequest
    data (totalTarget / 4) (areaTarget / 4) floor
  /-- The cached uniform magnitude bound for each retained fine polygon. -/ bound : InverseRootPolynomial.Coordinate
  /-- The magnitude bound is exactly the retained slope and tolerance expression. -/ bound_eq : bound = 10 *
    (separated.polynomial.slope + 3 * separated.polynomial.budget.tolerance)
  /-- The retained polygon magnitude bound is nonnegative. -/ bound_nonnegative : 0 ≤ bound
  /-- The cached finite parent-count budget for all actual connector totals and area terms. -/ budget :
    SideAreaBudget bound data.parentCount (totalTarget / 4) (areaTarget / 4)

constructive_injectivity AreaRequest

namespace AreaRequest

/-- Read the retained separated request's common polynomial stage. -/
@[expose] public def index {data : Data cap path owner differential} {totalTarget areaTarget :
  InverseRootPolynomial.Coordinate} {floor : Nat}
    (request : AreaRequest data totalTarget areaTarget floor) : Nat
      := request.separated.index

/-- Cache the original separated-polygon request and a finite budget for its actual parent connectors. -/
@[expose] public def build (data : Data cap path owner differential) (totalTarget areaTarget :
  InverseRootPolynomial.Coordinate)
    (totalPositive : 0 < totalTarget) (areaPositive : 0 < areaTarget) (floor : Nat) :
      AreaRequest data totalTarget areaTarget floor := by
  have totalQuarter := Quarter.quarter_pos totalPositive
  have areaQuarter := Quarter.quarter_pos areaPositive
  let separated := SeparatedAreaRequest.build data (totalTarget / 4) (areaTarget / 4) totalQuarter areaQuarter floor
  let bound := 10 * (separated.polynomial.slope + 3 * separated.polynomial.budget.tolerance)
  have nonnegative : 0 ≤ bound := Fraction.Order.Arithmetic.mul_nonneg_direct (by decide)
    (add_nonneg (separated.polynomial.slope_eq ▸ Bank.areaSlopeMaximum_nonnegative data.bank)
      (Fraction.Order.Arithmetic.mul_nonneg_direct (by decide) separated.polynomial.budget.positive.le))
  exact ⟨separated, bound, rfl, nonnegative, SideAreaBudget.build bound nonnegative data.parentCount _ _ totalQuarter
    areaQuarter⟩

variable {data : Data cap path owner differential}
  {totalTarget areaTarget : InverseRootPolynomial.Coordinate} {floor : Nat}

/-- The complete cap-side request retains the supplied polynomial-stage floor. -/
theorem floor_le (request : AreaRequest data totalTarget areaTarget
  floor) : floor ≤ request.index := request.separated.floor_le

/-- Cached separated evaluation, junctions, stage, connections, summaries and blocks for `Evaluation`. -/
structure EvaluationData (request : AreaRequest data totalTarget areaTarget floor)
    (capSample : Primitives.Sample cap differential capIndex box) where
  /-- The retained separated-polygon request or its exact evaluated cache. -/
  separated : SeparatedAreaRequest.Evaluation request.separated capSample
  /-- The retained operational endpoint comparisons in actual parent-boundary order. -/
  junctions : List (Junction request.budget.tolerance)
  /-- The cached common chart-reading stage for polygons and junction comparisons. -/
  stage : Nat
  /-- The cached incoming connectors and complete retained fine polygon paths. -/
  connections : List (InverseRootPolynomial.Gaussian × List InverseRootPolynomial.Gaussian)
  /-- The cached complete connected-chart path summary, including internal and cross terms. -/
  chart : Summary (connections.map (fun block => block.1 :: block.2)).flatten
  /-- The cached original integration-path summary. -/
  right : Summary (separated.polynomial.pairs.map Prod.snd).flatten
  /-- The original retained direct-refinement blocks. -/
  blocks : DirectBlockRefinement data.cache.parents

/-- Junction-stage, connection-block and connected-area decomposition laws for `Evaluation`. -/
structure EvaluationConnectionLaws (request : AreaRequest data totalTarget areaTarget floor)
    (capSample : Primitives.Sample cap differential capIndex box)
    (payload : EvaluationData request capSample) : Prop where
  /-- Both indices of every retained endpoint comparison fit the common stage. -/
  junction_indices :
    ∀ item ∈ payload.junctions,
      item.comparison.leftIndex ≤ payload.stage ∧ item.comparison.rightIndex ≤ payload.stage
  /-- The actual retained polygon gaps are exactly the compared endpoint-stream differences. -/
  junction_values :
    payload.separated.fine.gaps =
      payload.junctions.map (fun item => item.source.first.sample payload.stage - item.source.last.sample payload.stage)
  /-- The connection blocks are exactly those of the retained fine polygons with zero initial connector. -/
  connections_eq : payload.connections = payload.separated.fine.connectedBlocks 0
  /-- The connection-block count is exactly the original retained parent count. -/
  connection_count : payload.connections.length = data.parentCount
  /-- Every actual incoming connector satisfies the paid shared tolerance. -/
  connections_small : ∀ block ∈ payload.connections, Basic.normSq block.1 ≤ request.budget.tolerance
  /-- The complete area splits into actual block areas plus the polygon of their retained totals. -/
  chart_decomposition :
    payload.chart.area =
      gaussianSum (payload.connections.map (fun block => pathArea (block.1 :: block.2))) +
        pathArea (payload.connections.map (fun block => block.1 + gaussianSum block.2))

/-- Integration readback and paid connected-path discrepancy laws for `Evaluation`. -/
structure EvaluationComparisonLaws (request : AreaRequest data totalTarget areaTarget floor)
    (capSample : Primitives.Sample cap differential capIndex box)
    (payload : EvaluationData request capSample) : Prop where
  /-- The integration summary is exactly the separated comparison's retained summary. -/
  right_eq : payload.right = payload.separated.right
  /-- The refinement blocks are exactly those retained by the separated comparison. -/
  blocks_eq : payload.blocks = payload.separated.blocks
  /-- The integration total reads the exact original refined path-model sample. -/
  right_total :
    payload.right.total = (PathModel.mk (payload.blocks.children.map CenteredEdge.model)).integralSample
  /-- The actual connected-chart and integration totals satisfy the requested target. -/
  total_close : Basic.normSq (payload.chart.total - payload.right.total) < totalTarget
  /-- The actual connected-chart and integration areas satisfy the requested target. -/
  area_close : Basic.normSq (payload.chart.area - payload.right.area) < areaTarget

/-- Cached original fine polygons with their actual connectors and complete paid path summary. -/
structure Evaluation (request : AreaRequest data totalTarget areaTarget floor)
    (capSample : Primitives.Sample cap differential capIndex box) where
  /-- The cached separated evaluation, junctions, stage, connections, summaries and blocks. -/
  payload : EvaluationData request capSample
  /-- The junction-stage, connection-block and connected-area decomposition laws. -/
  connectionLaws : EvaluationConnectionLaws request capSample payload
  /-- The integration readback and paid connected-path discrepancy laws. -/
  comparisonLaws : EvaluationComparisonLaws request capSample payload

constructive_injectivity Evaluation

namespace Evaluation

variable {request : AreaRequest data totalTarget areaTarget floor}
  {capSample : Primitives.Sample cap differential capIndex box}

/-- The retained separated-polygon request or its exact evaluated cache. -/
abbrev separated (evaluated : Evaluation request capSample) :
    SeparatedAreaRequest.Evaluation request.separated capSample :=
  evaluated.payload.separated

/-- The retained operational endpoint comparisons in actual parent-boundary order. -/
abbrev junctions (evaluated : Evaluation request capSample) :
    List (Junction request.budget.tolerance) :=
  evaluated.payload.junctions

/-- The cached common chart-reading stage for polygons and junction comparisons. -/
abbrev stage (evaluated : Evaluation request capSample) : Nat :=
  evaluated.payload.stage

/-- The cached incoming connectors and complete retained fine polygon paths. -/
abbrev connections (evaluated : Evaluation request capSample) :
    List (InverseRootPolynomial.Gaussian × List InverseRootPolynomial.Gaussian) :=
  evaluated.payload.connections

/-- The cached complete connected-chart path summary, including internal and cross terms. -/
abbrev chart (evaluated : Evaluation request capSample) :
    Summary (evaluated.connections.map (fun block => block.1 :: block.2)).flatten :=
  evaluated.payload.chart

/-- The cached original integration-path summary. -/
abbrev right (evaluated : Evaluation request capSample) :
    Summary (evaluated.separated.polynomial.pairs.map Prod.snd).flatten :=
  evaluated.payload.right

/-- The original retained direct-refinement blocks. -/
abbrev blocks (evaluated : Evaluation request capSample) :
    DirectBlockRefinement data.cache.parents :=
  evaluated.payload.blocks

/-- Both indices of every retained endpoint comparison fit the common stage. -/
theorem junction_indices (evaluated : Evaluation request capSample) :
    ∀ item ∈ evaluated.junctions,
      item.comparison.leftIndex ≤ evaluated.stage ∧ item.comparison.rightIndex ≤ evaluated.stage :=
  evaluated.connectionLaws.junction_indices

/-- The actual retained polygon gaps are exactly the compared endpoint-stream differences. -/
theorem junction_values (evaluated : Evaluation request capSample) :
    evaluated.separated.fine.gaps =
      evaluated.junctions.map (fun item =>
        item.source.first.sample evaluated.stage - item.source.last.sample evaluated.stage) :=
  evaluated.connectionLaws.junction_values

/-- The connection blocks are exactly those of the retained fine polygons with zero initial connector. -/
theorem connections_eq (evaluated : Evaluation request capSample) :
    evaluated.connections = evaluated.separated.fine.connectedBlocks 0 :=
  evaluated.connectionLaws.connections_eq

/-- The connection-block count is exactly the original retained parent count. -/
theorem connection_count (evaluated : Evaluation request capSample) :
    evaluated.connections.length = data.parentCount :=
  evaluated.connectionLaws.connection_count

/-- Every actual incoming connector satisfies the paid shared tolerance. -/
theorem connections_small (evaluated : Evaluation request capSample) :
    ∀ block ∈ evaluated.connections, Basic.normSq block.1 ≤ request.budget.tolerance :=
  evaluated.connectionLaws.connections_small

/-- The complete area splits into actual block areas plus the polygon of their retained totals. -/
theorem chart_decomposition (evaluated : Evaluation request capSample) :
    evaluated.chart.area =
      gaussianSum (evaluated.connections.map (fun block => pathArea (block.1 :: block.2))) +
        pathArea (evaluated.connections.map (fun block => block.1 + gaussianSum block.2)) :=
  evaluated.connectionLaws.chart_decomposition

/-- The integration summary is exactly the separated comparison's retained summary. -/
theorem right_eq (evaluated : Evaluation request capSample) :
    evaluated.right = evaluated.separated.right :=
  evaluated.comparisonLaws.right_eq

/-- The refinement blocks are exactly those retained by the separated comparison. -/
theorem blocks_eq (evaluated : Evaluation request capSample) :
    evaluated.blocks = evaluated.separated.blocks :=
  evaluated.comparisonLaws.blocks_eq

/-- The integration total reads the exact original refined path-model sample. -/
theorem right_total (evaluated : Evaluation request capSample) :
    evaluated.right.total =
      (PathModel.mk (evaluated.blocks.children.map CenteredEdge.model)).integralSample :=
  evaluated.comparisonLaws.right_total

/-- The actual connected-chart and integration totals satisfy the requested target. -/
theorem total_close (evaluated : Evaluation request capSample) :
    Basic.normSq (evaluated.chart.total - evaluated.right.total) < totalTarget :=
  evaluated.comparisonLaws.total_close

/-- The actual connected-chart and integration areas satisfy the requested target. -/
theorem area_close (evaluated : Evaluation request capSample) :
    Basic.normSq (evaluated.chart.area - evaluated.right.area) < areaTarget :=
  evaluated.comparisonLaws.area_close

end Evaluation

/-- Assemble the comparison from retained polynomial samples and certified fine readings. Additional endpoint
comparisons may raise the common stage before this constructor, without repeating polynomial evaluation. -/
@[expose] public def evaluateReadings (request : AreaRequest data
  totalTarget areaTarget floor)
    (capSample : Primitives.Sample cap differential capIndex box) (later : request.index ≤ capIndex)
    (polynomial : PolynomialRequest.PolynomialEvaluation request.separated.polynomial capSample)
    (fine : FineSamples polynomial.samples request.separated.fine)
    (junctions : List (Junction request.budget.tolerance)) (stage : Nat)
    (junctionIndices : ∀ item ∈ junctions, item.comparison.leftIndex ≤ stage ∧ item.comparison.rightIndex ≤ stage)
    (junctionValues : fine.gaps = junctions.map (fun item => item.source.first.sample stage - item.source.last.sample
      stage))
    (gapsSmall : ∀ gap ∈ fine.gaps, Basic.normSq gap ≤ request.budget.tolerance) :
      Evaluation request capSample := by
  change request.separated.index ≤ capIndex at later
  have indices := request.separated.index_eq ▸ later
  have polynomialLater := (Data.Nat.Order.le_max_left _ _).trans indices
  let separated := request.separated.evaluateReadings capSample later polynomial fine
  let connections := fine.connectedBlocks 0
  let chart := fine.connectedSummary 0
  have connectionCount : connections.length = data.parentCount := (fine.connectedBlocks_length 0).trans
    data.parents_length
  have source : connections.map Prod.snd = separated.pairs.map Prod.fst := fine.connectedBlocks_source 0
  have small : ∀ block ∈ connections, Basic.normSq block.1 ≤ request.budget.tolerance :=
    fine.connectedBlocks_small 0 (by simpa only [Basic.normSq_zero] using request.budget.positive.le)
      gapsSmall
  have fineBound := FineSamples.bounds fine (request.separated.polynomial.index_eq ▸ polynomialLater)
    request.separated.polynomial.slope_eq.ge
  have bounded : ∀ block ∈ connections, Basic.normSq
    (gaussianSum block.2) ≤ request.bound := by
    intro block member
    have retained : block.2 ∈ separated.pairs.map Prod.fst := source ▸ Map.mem_map.mpr ⟨block, member, rfl⟩
    obtain ⟨pair, retained, equal⟩ := Map.mem_map.mp retained
    rw [← equal, request.bound_eq]
    exact (fineBound pair retained).2.2.1
  have totalClose : Basic.normSq (chart.total - separated.chart.total) < totalTarget / 4 :=
    by
    rw [chart.total_eq, separated.chart.total_eq, ← source]
    have estimate := IncrementAreaJoins.joined_blocks_total_bound connections small
    rw [connectionCount] at estimate
    have nonnegative := Fraction.Order.Arithmetic.mul_nonneg_direct (Fraction.Order.Arithmetic.sq_nonneg_direct
      (data.parentCount : InverseRootPolynomial.Coordinate))
      request.budget.positive.le
    exact estimate.trans_lt (((Fraction.Compatibility.coordinate_le_add_of_nonneg_right _ _
      (Fraction.Order.Arithmetic.mul_nonneg_direct (by decide : (0 : InverseRootPolynomial.Coordinate) ≤ 3)
        nonnegative)).trans_eq (by ring1)).trans_lt request.budget.total_paid)
  have areaClose : Basic.normSq (chart.area - separated.chart.area) < areaTarget / 4 := by
    rw [chart.area_eq, separated.chart.area_eq, ← source]
    have estimate := IncrementAreaJoins.joined_blocks_area_bound connections request.budget.positive.le
      request.bound_nonnegative small bounded
    rw [connectionCount] at estimate
    have cost := IncrementAreaJoins.joined_blocks_cost (data.parentCount : InverseRootPolynomial.Coordinate)
      request.budget.tolerance request.bound
      (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)) request.budget.positive.le request.bound_nonnegative
    rw [← request.budget.scale_eq] at cost
    exact (estimate.trans cost).trans_lt request.budget.area_paid
  have decomposition : chart.area = gaussianSum (connections.map (fun block =>
    pathArea (block.1 :: block.2))) +
      pathArea (connections.map (fun block => block.1 + gaussianSum
        block.2)) := by
    rw [chart.area_eq, IncrementArea.pathArea_flatten]
    repeat' rewrite [Map.map_map]
    dsimp only [Function.comp_def, gaussianSum]
  exact ⟨⟨separated, junctions, stage, connections, chart, separated.right, separated.blocks⟩,
    ⟨junctionIndices, junctionValues, rfl, connectionCount, small, decomposition⟩,
    ⟨rfl, rfl, separated.right_total,
      Bounds.normSq_sub_lt_of_quarter_bounds totalClose separated.total_close,
      Bounds.normSq_sub_lt_of_quarter_bounds areaClose separated.area_close⟩⟩

/-- Evaluate the original polynomial caches once, compare actual endpoint streams and refine all polygons to their
shared paid reading stage. -/
@[expose] public def evaluate (request : AreaRequest data
  totalTarget areaTarget floor)
    (capSample : Primitives.Sample cap differential capIndex box) (later : request.index ≤ capIndex) :
      Evaluation request capSample := by
  change request.separated.index ≤ capIndex at later
  have indices := request.separated.index_eq ▸ later
  have polynomialLater := (Data.Nat.Order.le_max_left _ _).trans indices
  have fineLater := (Data.Nat.Order.le_max_right _ _).trans indices
  let polynomial := request.separated.polynomial.evaluatePolynomial capSample polynomialLater
  let initial := FineSamples.build polynomial.samples request.separated.fine fineLater
  let joins := EndpointJoins.build initial data.coordinates
  let junctions := JunctionRequests.build initial joins request.budget.tolerance request.budget.positive
  let stage := max initial.stage junctions.stage
  let fine := initial.refine fineLater stage (Data.Nat.Order.le_max_left _ _)
  have junctionValues : fine.gaps = junctions.items.map (fun item => item.source.first.sample stage -
    item.source.last.sample stage) := by
    rw [gaps_refine, ← junctions.sources_eq, Map.map_map]
    rfl
  exact request.evaluateReadings capSample later polynomial fine junctions.items stage
    (fun item member => let bounds := Junction.indices_le junctions.items item member
      ⟨bounds.1.trans (junctions.stage_eq ▸ Data.Nat.Order.le_max_right initial.stage junctions.stage),
        bounds.2.trans (junctions.stage_eq ▸ Data.Nat.Order.le_max_right initial.stage junctions.stage)⟩)
    junctionValues
    (fun gap member => (junctions.gaps_small fineLater stage (Data.Nat.Order.le_max_left _ _)
      (Data.Nat.Order.le_max_right _ _) gap member).le)

end AreaRequest
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PathCover
