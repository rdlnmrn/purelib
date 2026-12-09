module
import Purelib.Data.Nat.Order
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PathCover
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.ChartPolygons
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.ChartVertices
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.FineCharts
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.FineEndpoints
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PreparedArea
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PreparedPrimitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Data.Rat.Fraction.Compatibility
import Purelib.Integration.Path.IncrementArea
public import Purelib.Integration.Path.IncrementAreaComparison
import Purelib.Riemann.Normalization.InverseRootPolynomial
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PathRequests
import Init.Prelude
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PrimitiveComparison
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.TerminalComparison
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocalCurve
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Path.Gaussian.Lifted.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Riemann.Branches.PreparedSheetContinuationCore
import Purelib.Riemann.Integration.PreparedConstantModels
import Purelib.Riemann.Integration.PreparedEdgeRecasting
import Purelib.Riemann.Integration.PreparedSubdivisionModelCore
import Purelib.Tactic.Ring

open Purelib.Data.Gaussian.Norm

open Purelib.Data.Rat.Fraction.Order

public section

/-!
# Requested chart area on every retained integration child

All child counts are known before the common polynomial stage is selected.
The endpoint budget pays the full finite area comparison, including internal
excursions, and keeps the literal local-polynomial and integration paths.
-/

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.FineCharts

open Purelib
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.FineCharts
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PreparedArea
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Integration.Path
open Purelib.Riemann.Normalization

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Riemann.Normalization.InverseRootPolynomial (Gaussian Coordinate)
open Purelib.Data.Gaussian.Basic.Canonical
open _root_.Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PathCover (Parent ParentData)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PreparedArea.ReciprocalCapPreparedPrimitives (areaSlope
  areaSlope_nonnegative)
open Purelib.Integration.Path.IncrementArea (pathArea Summary)

/-- Factor the original retained count-dependent area weight from its endpoint error allowance. -/
public theorem area_weight (count error bound : Coordinate) :
    64 * count ^ 4 * error * (2 * (4 + bound)) = (64 * count ^ 4 * (2 * (4 + bound))) * error := by ring1

/-- Normalize the original finite path-area comparison coefficient using its actual child count. -/
public theorem area_count (count error bound : Coordinate) :
    16 * count ^ 4 * (4 * error) * (2 * (4 + bound)) = 64 * count ^ 4 * error * (2 * (4 + bound)) := by ring1

/-- A positive original allowance below the target divided by weight plus one strictly pays a nonnegative weight. -/
public theorem allowance_paid {weight error target : Coordinate} (nonnegative : 0 ≤ weight)
    (positive : 0 < error) (selected : error ≤ target / (weight + 1)) : weight * error < target := by
  have larger : weight < weight + 1 := by
    simpa only [_root_.add_zero] using
      Arithmetic.add_lt_add_left_direct (by decide : (0 : Coordinate) < 1) weight
  have denominator : 0 < weight + 1 := Arithmetic.add_pos_of_nonneg_of_pos_direct nonnegative (by decide)
  apply (Arithmetic.mul_lt_mul_of_pos_right_direct larger positive).trans_le
  apply (Arithmetic.mul_le_mul_of_nonneg_left_direct selected denominator.le).trans_eq
  rw [Fraction.Field.mul_comm]
  exact Fraction.Field.div_mul_cancel_of_ne _ _ denominator.ne'

set_option genInjectivity false in
/-- A shared endpoint-error allowance paying the original finite child-count total and area targets. -/
structure Budget (count : Nat) (bound totalTarget areaTarget : Coordinate) where
  /-- The cached endpoint discrepancy allowance for the original finite child count. -/ error :
    Coordinate
  /-- The retained endpoint allowance is strictly positive. -/ positive : 0 < error
  /-- The original endpoint allowance is bounded by one. -/ at_most_one : error ≤ 1
  /-- The retained allowance pays the original count-squared total discrepancy target. -/ total_paid : 4 * (count :
    Coordinate) ^ 2 * error < totalTarget
  /-- The retained allowance pays the original count-fourth-power area discrepancy target. -/ area_paid : 64 * (count :
    Coordinate) ^ 4 * error * (2 * (4 + bound)) < areaTarget

constructive_injectivity Budget

/-- Cache the original finite child-count budget and shared chart requests before selecting the common polynomial stage.
-/
@[expose] public def Budget.build (count : Nat) (bound : Coordinate) (nonnegative : 0 ≤ bound)
    (totalTarget areaTarget : Coordinate) (totalPositive : 0 < totalTarget) (areaPositive : 0 <
      areaTarget) :
    Budget count bound totalTarget areaTarget := by
  let totalWeight := 4 * (count : Coordinate) ^ 2
  let areaWeight := 64 * (count : Coordinate) ^ 4 * (2 * (4 + bound))
  have totalNonnegative : 0 ≤ totalWeight := Arithmetic.mul_nonneg_direct (by decide)
    (Arithmetic.sq_nonneg_direct _)
  have areaNonnegative : 0 ≤ areaWeight := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide +kernel)
      (Arithmetic.pow_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le count)) 4))
    (Arithmetic.mul_nonneg_direct (by decide) (add_nonneg (by decide) nonnegative))
  let error := min 1 (min (totalTarget / (totalWeight + 1)) (areaTarget / (areaWeight + 1)))
  have positive : 0 < error := Basic.lt_min (by decide) (Basic.lt_min
    (Field.div_pos_direct totalPositive (Arithmetic.add_pos_of_nonneg_of_pos_direct
      totalNonnegative (by decide)))
    (Field.div_pos_direct areaPositive (Arithmetic.add_pos_of_nonneg_of_pos_direct
      areaNonnegative (by decide))))
  refine ⟨error, positive, Basic.min_le_left _ _,
    allowance_paid totalNonnegative positive
    ((Basic.min_le_right _ _).trans (Basic.min_le_left _ _)), ?_⟩
  have selected : error ≤ areaTarget / (areaWeight + 1) := (Basic.min_le_right _ _).trans
    (Basic.min_le_right _ _)
  have paid : areaWeight * error < areaTarget :=
    allowance_paid areaNonnegative positive selected
  calc
    _ = areaWeight * error := area_weight (count :
      Coordinate) error bound
    _ < areaTarget := paid

variable {genus : Nat} {curve : HyperellipticCurve genus} {collar :
  ReciprocalExteriorCollar.Data curve}
  {cap : ReciprocalInnerInverse.Data curve collar} {differential :
    Differential genus} {count : Nat}
  {parent : Parent curve differential} {data : ParentData cap differential count parent}
  {integrationTarget : Coordinate} {floor : Nat}

set_option genInjectivity false in
/-- Cached chart endpoint requests for every actual child of an original prepared cap block.

The retained count and source bound pay separate total and area targets; shared child vertices and the common polynomial
floor remain explicit. -/
structure AreaRequest (base : PreparedPrimitives.Request data integrationTarget floor)
    (totalTarget areaTarget : Coordinate) where
  /-- The cached original child polynomial magnitude ceiling. -/ bound : Coordinate
  /-- The bound is four times the original parent area slope plus three integration targets. -/ bound_eq : bound = 4 *
    (ReciprocalCapPreparedPrimitives.areaSlope data + 3 * integrationTarget)
  /-- The paid endpoint allowance for the exact original child count and magnitude ceiling. -/ budget :
    Budget base.block.children.length bound totalTarget areaTarget
  /-- The cached chart requests on the actual original retained child chain. -/ children : Requests
    data.comparison budget.error floor base.block.children
  /-- Consecutive original children retain literally shared endpoint requests or evaluated chart vertices. -/ shared :
    Requests.Shared children
  /-- The cached common polynomial stage paying the original preparation and all child requests. -/ index : Nat
  /-- The common index is the maximum of the original base and child-request stages. -/ index_eq : index = max
    base.index children.index

constructive_injectivity AreaRequest

namespace AreaRequest

/-- Cache the original finite child-count budget and shared chart requests before selecting the common polynomial stage.
-/
@[expose] public def build (base : PreparedPrimitives.Request data integrationTarget floor)
    (totalTarget areaTarget : Coordinate) (totalPositive : 0 < totalTarget) (areaPositive : 0 <
      areaTarget) :
    AreaRequest base totalTarget areaTarget :=
  let bound := 4 * (ReciprocalCapPreparedPrimitives.areaSlope data + 3 * integrationTarget)
  let budget := Budget.build base.block.children.length bound
    (Arithmetic.mul_nonneg_direct (by decide) (add_nonneg
      (ReciprocalCapPreparedPrimitives.areaSlope_nonnegative data)
      (Arithmetic.mul_nonneg_direct (by decide) base.positive.le))) totalTarget areaTarget totalPositive
        areaPositive
  let children := Requests.build base budget.error budget.positive base.block.children (fun _ member => member)
  ⟨bound, rfl, budget, children,
    Requests.build_shared base budget.error budget.positive base.block.children (fun _ member => member)
      base.block.chain,
    max base.index children.index, rfl⟩

variable {base : PreparedPrimitives.Request data integrationTarget
  floor}
  {totalTarget areaTarget : Coordinate} {index : Nat} {box :
    Geometry.Rational.Box}
  {capSample : Primitives.Sample cap differential index box}

/-- The retained original chart-area request respects the caller's polynomial floor. -/
theorem floor_le (request : AreaRequest base totalTarget
  areaTarget) : floor ≤ request.index := by
  rw [request.index_eq]
  exact base.floor_le.trans (Data.Nat.Order.le_max_left _ _)

/-- The original prepared cap block's finite dyadic child chain is nonempty. -/
theorem children_nonempty (_request : AreaRequest base totalTarget
  areaTarget) : base.block.children ≠ [] := by
  intro empty
  have length := base.block.childCount
  rw [empty] at length
  exact (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2))).elim length.symm

set_option genInjectivity false in
/-- Cached chart samples, endpoints, rows, vertices and path summaries for `Evaluation`. -/
structure EvaluationData (request : AreaRequest base totalTarget areaTarget)
    (retained : PreparedPrimitives.Sample base capSample) where
  /-- The cached evaluations of the exact original child chart requests. -/
  charts : Samples retained.retained.retained.comparison request.children
  /-- The retained original parent-start endpoint evaluation. -/
  first : RetainedPoint data.comparison retained.retained.retained.comparison
    (parent.edge.point 0) request.budget.error floor
  /-- The retained original parent-finish endpoint evaluation. -/
  last : RetainedPoint data.comparison retained.retained.retained.comparison
    (parent.edge.point 1) request.budget.error floor
  /-- The cached chart and original polynomial increment rows. -/
  pairs : List (Gaussian × Gaussian)
  /-- The cached literal chart polygon vertices in original child order. -/
  vertices : List (Vertex capSample request.budget.error)
  /-- The cached total and area summary of the original chart increments. -/
  chart : Summary (pairs.map Prod.fst)
  /-- The cached total and area summary of the original polynomial increments. -/
  polynomial : Summary (pairs.map Prod.snd)

set_option genInjectivity false in
/-- Sharing, endpoint, row and vertex readback laws for `Evaluation`. -/
structure EvaluationReadbackLaws (request : AreaRequest base totalTarget areaTarget)
    (retained : PreparedPrimitives.Sample base capSample)
    (payload : EvaluationData request retained) : Prop where
  /-- Consecutive original children retain literally shared endpoint requests or evaluated chart vertices. -/
  shared : payload.charts.Shared
  /-- The first endpoint is the original child spine's retained first reading transported to the parent start. -/
  first_eq : payload.first =
    (payload.charts.firstPoint ⟨base.block.chain⟩ request.children_nonempty).cast parent.edge.point_zero.symm
  /-- The last endpoint is the original child spine's retained last reading transported to the parent finish. -/
  last_eq : payload.last =
    (payload.charts.lastPoint ⟨base.block.chain⟩ request.children_nonempty).cast parent.edge.point_one.symm
  /-- The cached rows are exactly the original evaluated child rows. -/
  pairs_eq : payload.pairs = payload.charts.rows
  /-- The retained polynomial projection is exactly the original prepared source increment projection. -/
  source_eq :
    payload.pairs.map Prod.snd = (ReciprocalCapPreparedPrimitives.Sample.areaPairs retained).map Prod.fst
  /-- The vertices are exactly those read from the retained original child evaluations. -/
  vertices_eq : payload.vertices = payload.charts.vertices
  /-- The retained polygon has one more actual vertex than original children. -/
  vertex_count : payload.vertices.length = base.block.children.length + 1

set_option genInjectivity false in
/-- Polygon geometry and paid total, area and integral-area discrepancy laws for `Evaluation`. -/
structure EvaluationGeometryLaws (request : AreaRequest base totalTarget areaTarget)
    (retained : PreparedPrimitives.Sample base capSample)
    (payload : EvaluationData request retained) : Prop where
  /-- The retained vertex points are the original parent start followed by each actual child endpoint. -/
  vertex_points :
    payload.vertices.map Vertex.point =
      parent.edge.point 0 :: base.block.children.map (fun child => child.edge.point 1)
  /-- The first retained polygon vertex is the original first endpoint reading. -/
  vertex_first : payload.vertices.head? = some payload.first.vertex
  /-- The last retained polygon vertex is the original last endpoint reading. -/
  vertex_last : payload.vertices.getLast? = some payload.last.vertex
  /-- The actual retained vertex increments are exactly the cached chart row projection. -/
  vertex_increments : Vertex.increments payload.vertices = payload.pairs.map Prod.fst
  /-- The cached chart area includes exactly the original polygon's explicit closing edge. -/
  chart_polygon : payload.chart.area = Vertex.closedArea payload.vertices
  /-- The actual retained chart and polynomial totals satisfy the original total target. -/
  total_close : Basic.normSq (payload.chart.total - payload.polynomial.total) < totalTarget
  /-- The actual retained chart and polynomial areas satisfy the original area target. -/
  area_close : Basic.normSq (payload.chart.area - payload.polynomial.area) < areaTarget
  /-- The original chart area satisfies the combined paid polynomial and integration-area discrepancy bound. -/
  integral_area_close :
    Basic.normSq (payload.chart.area -
      pathArea ((ReciprocalCapPreparedPrimitives.Sample.areaPairs retained).map Prod.snd)) <
    2 * (areaTarget + 256 * integrationTarget *
      (ReciprocalCapPreparedPrimitives.areaSlope data + 3 * integrationTarget))

set_option genInjectivity false in
/-- The actual original child readings, chart polygon and retained polynomial path summaries.

Exact endpoint and source readbacks tie the cached polygon to the original child chain, while separate total, area and
integration-area bounds retain their paid targets. -/
structure Evaluation (request : AreaRequest base totalTarget areaTarget)
    (retained : PreparedPrimitives.Sample base capSample) where
  /-- The cached chart samples, endpoints, rows, vertices and path summaries. -/
  payload : EvaluationData request retained
  /-- The sharing, endpoint, row and vertex readback laws. -/
  readbackLaws : EvaluationReadbackLaws request retained payload
  /-- The polygon geometry and paid discrepancy laws. -/
  geometryLaws : EvaluationGeometryLaws request retained payload

constructive_injectivity Evaluation

namespace Evaluation

variable {request : AreaRequest base totalTarget areaTarget}
  {retained : PreparedPrimitives.Sample base capSample}

/-- The cached evaluations of the exact original child chart requests. -/
abbrev charts (evaluated : Evaluation request retained) :
    Samples retained.retained.retained.comparison request.children :=
  evaluated.payload.charts

/-- The retained original parent-start endpoint evaluation. -/
abbrev first (evaluated : Evaluation request retained) :
    RetainedPoint data.comparison retained.retained.retained.comparison
      (parent.edge.point 0) request.budget.error floor :=
  evaluated.payload.first

/-- The retained original parent-finish endpoint evaluation. -/
abbrev last (evaluated : Evaluation request retained) :
    RetainedPoint data.comparison retained.retained.retained.comparison
      (parent.edge.point 1) request.budget.error floor :=
  evaluated.payload.last

/-- The cached chart and original polynomial increment rows. -/
abbrev pairs (evaluated : Evaluation request retained) : List (Gaussian × Gaussian) :=
  evaluated.payload.pairs

/-- The cached literal chart polygon vertices in original child order. -/
abbrev vertices (evaluated : Evaluation request retained) :
    List (Vertex capSample request.budget.error) :=
  evaluated.payload.vertices

/-- The cached total and area summary of the original chart increments. -/
abbrev chart (evaluated : Evaluation request retained) : Summary (evaluated.pairs.map Prod.fst) :=
  evaluated.payload.chart

/-- The cached total and area summary of the original polynomial increments. -/
abbrev polynomial (evaluated : Evaluation request retained) : Summary (evaluated.pairs.map Prod.snd) :=
  evaluated.payload.polynomial

/-- Consecutive original children retain literally shared endpoint requests or evaluated chart vertices. -/
theorem shared (evaluated : Evaluation request retained) : evaluated.charts.Shared :=
  evaluated.readbackLaws.shared

/-- The first endpoint is exactly the original child spine's retained first reading transported to the parent start. -/
theorem first_eq (evaluated : Evaluation request retained) :
    evaluated.first =
      (evaluated.charts.firstPoint ⟨base.block.chain⟩ request.children_nonempty).cast parent.edge.point_zero.symm :=
  evaluated.readbackLaws.first_eq

/-- The last endpoint is exactly the original child spine's retained last reading transported to the parent finish. -/
theorem last_eq (evaluated : Evaluation request retained) :
    evaluated.last =
      (evaluated.charts.lastPoint ⟨base.block.chain⟩ request.children_nonempty).cast parent.edge.point_one.symm :=
  evaluated.readbackLaws.last_eq

/-- The cached rows are exactly the original evaluated child rows. -/
theorem pairs_eq (evaluated : Evaluation request retained) : evaluated.pairs = evaluated.charts.rows :=
  evaluated.readbackLaws.pairs_eq

/-- The retained polynomial projection is exactly the original prepared source increment projection. -/
theorem source_eq (evaluated : Evaluation request retained) :
    evaluated.pairs.map Prod.snd = (ReciprocalCapPreparedPrimitives.Sample.areaPairs retained).map Prod.fst :=
  evaluated.readbackLaws.source_eq

/-- The vertices are exactly those read from the retained original child evaluations. -/
theorem vertices_eq (evaluated : Evaluation request retained) :
    evaluated.vertices = evaluated.charts.vertices :=
  evaluated.readbackLaws.vertices_eq

/-- The retained polygon has one more actual vertex than original children. -/
theorem vertex_count (evaluated : Evaluation request retained) :
    evaluated.vertices.length = base.block.children.length + 1 :=
  evaluated.readbackLaws.vertex_count

/-- The retained vertex points are the original parent start followed by each actual child endpoint. -/
theorem vertex_points (evaluated : Evaluation request retained) :
    evaluated.vertices.map Vertex.point =
      parent.edge.point 0 :: base.block.children.map (fun child => child.edge.point 1) :=
  evaluated.geometryLaws.vertex_points

/-- The first retained polygon vertex is the original first endpoint reading. -/
theorem vertex_first (evaluated : Evaluation request retained) :
    evaluated.vertices.head? = some evaluated.first.vertex :=
  evaluated.geometryLaws.vertex_first

/-- The last retained polygon vertex is the original last endpoint reading. -/
theorem vertex_last (evaluated : Evaluation request retained) :
    evaluated.vertices.getLast? = some evaluated.last.vertex :=
  evaluated.geometryLaws.vertex_last

/-- The actual retained vertex increments are exactly the cached chart row projection. -/
theorem vertex_increments (evaluated : Evaluation request retained) :
    Vertex.increments evaluated.vertices = evaluated.pairs.map Prod.fst :=
  evaluated.geometryLaws.vertex_increments

/-- The cached chart area includes exactly the original polygon's explicit closing edge. -/
theorem chart_polygon (evaluated : Evaluation request retained) :
    evaluated.chart.area = Vertex.closedArea evaluated.vertices :=
  evaluated.geometryLaws.chart_polygon

/-- The actual retained chart and polynomial totals satisfy the original total target. -/
theorem total_close (evaluated : Evaluation request retained) :
    Basic.normSq (evaluated.chart.total - evaluated.polynomial.total) < totalTarget :=
  evaluated.geometryLaws.total_close

/-- The actual retained chart and polynomial areas satisfy the original area target. -/
theorem area_close (evaluated : Evaluation request retained) :
    Basic.normSq (evaluated.chart.area - evaluated.polynomial.area) < areaTarget :=
  evaluated.geometryLaws.area_close

/-- The original chart area satisfies the combined paid polynomial and integration-area discrepancy bound. -/
theorem integral_area_close (evaluated : Evaluation request retained) :
    Basic.normSq (evaluated.chart.area -
      pathArea ((ReciprocalCapPreparedPrimitives.Sample.areaPairs retained).map Prod.snd)) <
    2 * (areaTarget + 256 * integrationTarget *
      (ReciprocalCapPreparedPrimitives.areaSlope data + 3 * integrationTarget)) :=
  evaluated.geometryLaws.integral_area_close

end Evaluation

/-- Expose the original evaluated chart polygon using its already cached vertices, total and closed area. -/
@[expose] public def Evaluation.polygon {request : AreaRequest
  base totalTarget areaTarget}
    {retained : PreparedPrimitives.Sample base capSample} (evaluated :
      Evaluation request retained) :
      Polygon capSample :=
  ⟨request.budget.error, evaluated.vertices, evaluated.chart.total,
    evaluated.chart.total_eq.trans (congrArg gaussianSum
      evaluated.vertex_increments.symm),
    evaluated.chart.area, evaluated.chart_polygon⟩

/-- Reuse the supplied original chart readings and polynomial summary, caching exact polygon readbacks and all paid
discrepancies. -/
@[expose] public def evaluateReadings (request : AreaRequest base
  totalTarget areaTarget)
    (retained : PreparedPrimitives.Sample base capSample) (later : request.index ≤ index)
    (charts : Samples retained.retained.retained.comparison request.children) (shared : charts.Shared)
    (pairs : List (Gaussian × Gaussian)) (pairsEq : pairs = charts.rows)
      (polynomial : Summary (pairs.map Prod.snd)) :
    Evaluation request retained := by
  have indices := request.index_eq ▸ later
  have baseLater : base.index ≤ index := (Data.Nat.Order.le_max_left _ _).trans indices
  let vertices := charts.vertices
  have nonempty := request.children_nonempty
  let first := (charts.firstPoint ⟨base.block.chain⟩ nonempty).cast parent.edge.point_zero.symm
  let last := (charts.lastPoint ⟨base.block.chain⟩ nonempty).cast parent.edge.point_one.symm
  have vertexFirst : vertices.head? = some first.vertex :=
    (charts.vertices_first ⟨base.block.chain⟩ nonempty).trans
      (congrArg some (RetainedPoint.cast_vertex _ parent.edge.point_zero.symm).symm)
  have vertexLast : vertices.getLast? = some last.vertex :=
    (charts.vertices_last ⟨base.block.chain⟩ nonempty).trans
      (congrArg some (RetainedPoint.cast_vertex _ parent.edge.point_one.symm).symm)
  have vertexPoints : vertices.map Vertex.point = parent.edge.point 0 :: base.block.children.map (fun child =>
    child.edge.point 1) := by
    rw [Samples.vertices_points charts nonempty base.block.chain, parent.edge.point_zero]
  have source : pairs.map Prod.snd = (ReciprocalCapPreparedPrimitives.Sample.areaPairs retained).map Prod.fst := by
    rw (config := {transparency := .default}) [pairsEq, Samples.rows_source]
    rewrite [ReciprocalCapPreparedPrimitives.Sample.areaPairs, Map.map_map, retained.block_eq]
    exact Eq.refl _
  have countEq : pairs.length = base.block.children.length := pairsEq ▸ charts.rows_length
  have boundNonnegative : 0 ≤ request.bound := by
    rw [request.bound_eq]
    exact Arithmetic.mul_nonneg_direct (by decide) (add_nonneg
      (ReciprocalCapPreparedPrimitives.areaSlope_nonnegative data)
      (Arithmetic.mul_nonneg_direct (by decide) base.positive.le))
  have sourceBound : ∀ pair ∈ pairs, Basic.normSq pair.2 ≤ request.bound := by
    intro pair member
    have inSource : pair.2 ∈ (ReciprocalCapPreparedPrimitives.Sample.areaPairs retained).map Prod.fst := source ▸
      Map.mem_map.mpr ⟨pair, member, rfl⟩
    rewrite [ReciprocalCapPreparedPrimitives.Sample.areaPairs, Map.map_map] at inSource
    dsimp only [Function.comp_def] at inSource
    obtain ⟨child, inChildren, equal⟩ := Map.mem_map.mp inSource
    rw [← equal, request.bound_eq]
    exact (ReciprocalCapPreparedPrimitives.Sample.polynomial_child_bound retained) baseLater inChildren
  have errorBound : ∀ pair ∈ pairs, Basic.normSq (pair.1 - pair.2) ≤ 4 *
    request.budget.error := by
    rw [pairsEq]
    exact charts.rows_accurate
  have chartBound : ∀ pair ∈ pairs, Basic.normSq pair.1 ≤ 2 * (4 + request.bound) := by
    intro pair member
    have estimate := Bounds.normSq_add_le_two (pair.1 - pair.2) pair.2
    rw [sub_add_cancel] at estimate
    exact estimate.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (add_le_add ((errorBound pair member).trans (by
        simpa only [Fraction.Field.mul_one_direct] using
          Arithmetic.mul_le_mul_of_nonneg_left_direct request.budget.at_most_one (by
              decide : (0 : Coordinate) ≤ 4)))
        (sourceBound pair member)) (by decide))
  have commonBound : request.bound ≤ 2 * (4 + request.bound) :=
    (Fraction.Compatibility.coordinate_le_add_of_nonneg_right _ _ (add_nonneg (by
        decide : (0 : Coordinate) ≤ 8) boundNonnegative)).trans_eq (by ring1)
  let chart := Summary.build (pairs.map Prod.fst)
  have totalClose : Basic.normSq (chart.total - polynomial.total) < totalTarget := by
    rw [chart.total_eq, polynomial.total_eq]
    have estimate := PathRequests.row_error_le pairs (4 * request.budget.error) errorBound
    rw [countEq] at estimate
    exact estimate.trans_lt ((by ring1 : (base.block.children.length : Coordinate) ^ 2 * (4 *
      request.budget.error) =
      4 * (base.block.children.length : Coordinate) ^ 2 * request.budget.error) ▸
        request.budget.total_paid)
  have areaClose : Basic.normSq (chart.area - polynomial.area) < areaTarget := by
    rw [chart.area_eq, polynomial.area_eq]
    have estimate := IncrementAreaComparison.pathArea_difference_bound pairs
      (Arithmetic.mul_nonneg_direct (by decide : (0 : Coordinate) ≤ 4)
        request.budget.positive.le)
      (Arithmetic.mul_nonneg_direct (by decide : (0 : Coordinate) ≤ 2) (add_nonneg
        (by decide) boundNonnegative))
      errorBound chartBound (fun pair member => (sourceBound pair member).trans commonBound)
    rw [countEq] at estimate
    exact (estimate.trans_eq (area_count
      (base.block.children.length : Coordinate) request.budget.error request.bound)).trans_lt
      request.budget.area_paid
  have chartPolygon : chart.area = Vertex.closedArea vertices :=
    chart.area_eq.trans ((congrArg (fun rows => pathArea (rows.map Prod.fst)) pairsEq).trans
      (charts.polygon_area shared))
  refine ⟨⟨charts, first, last, pairs, vertices, chart, polynomial⟩,
    ⟨shared, rfl, rfl, pairsEq, source, rfl, charts.vertices_length_of_nonempty nonempty⟩,
    ⟨vertexPoints, vertexFirst, vertexLast,
      (charts.increments_eq shared).trans (congrArg (fun rows => rows.map Prod.fst) pairsEq).symm,
      chartPolygon, totalClose, areaClose, ?_⟩⟩
  have original := (ReciprocalCapPreparedPrimitives.Sample.area_error_lt retained) baseLater
  rw [← source, ← polynomial.area_eq] at original
  rw [show chart.area - pathArea ((ReciprocalCapPreparedPrimitives.Sample.areaPairs retained).map
    Prod.snd) =
    (chart.area - polynomial.area) + (polynomial.area - pathArea
      ((ReciprocalCapPreparedPrimitives.Sample.areaPairs retained).map Prod.snd)) by ring1]
  exact (Bounds.normSq_add_le_two _ _).trans_lt
    (Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Coordinate) < 2)
    (Arithmetic.add_lt_add_direct areaClose original))

/-- Evaluate the original shared child requests once and cache their literal chart polygon and source path summary. -/
@[expose] public def evaluate (request : AreaRequest base
  totalTarget areaTarget)
    (retained : PreparedPrimitives.Sample base capSample) (later : request.index ≤ index) :
      Evaluation request retained :=
  let ready := (Data.Nat.Order.le_max_right _ _).trans (request.index_eq ▸ later)
  let charts := Samples.build retained.retained.retained.comparison request.children ready
  let pairs := charts.rows
  request.evaluateReadings retained later charts
    (Samples.build_shared retained.retained.retained.comparison request.children request.shared base.block.chain ready)
    pairs rfl (Summary.build (pairs.map Prod.snd))

end AreaRequest
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.FineCharts
