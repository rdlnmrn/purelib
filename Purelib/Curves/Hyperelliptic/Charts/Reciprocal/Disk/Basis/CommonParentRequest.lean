module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Nat.Order
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonAdjacency
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCoordinateRequest
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonJunctions
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedBasisBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Riemann.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Riemann.Integration.PreparedSubdivisionModelCore
import Purelib.Riemann.Normalization.InverseRootPolynomial
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonArcRequest
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonDepthRequest
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartBudget
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonConnectorBudget
public import Purelib.Integration.Budget.Trace.Restoration
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.PreparedAreaRequest
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartSchedule
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.PreparedCommonRequest
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction.Order

open Purelib.Curves

open Purelib.Data.Rat

open Purelib.Integration

open Purelib.Riemann

public section

/-! Select one common-parent geometry and numerical schedule before acquiring
polynomials. All subordinate requests retain their original common cover. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentRequest

variable {genus count : Nat} {curve : Basic.HyperellipticCurve genus} {differential :
  Differentials.Basic.Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {parent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {patch : Branches.UniformPrimitiveSheetCompatibility.PreparedPatch parent} {data :
    UniformReciprocalModels.Data patch count}
  {cover : UniformReciprocalCover.Cover data} {covers :
    SourceLocations.BasisSourceCovers parent}
  {regular : RegularBounds.Data cap} {bounds :
    ReciprocalPaddedInverse.UniformBounds regular.padded}
  {depth floor sourceFloor : Nat} {target allowance : Normalization.InverseRootPolynomial.Coordinate}

open Purelib.Data.Rat.Fraction.Compatibility

variable {minimum : Nat} {common : CommonCover.BasisCommonCover cover covers
  minimum}
  {basis : ReciprocalPaddedBasisBounds.BasisBounds bounds}

/-- The retained chart local allowance is bounded by the square of its parent allowance.

The cached weight is nonnegative, so division by its positive successor
retains the squared parent ceiling. The original minimum selects the allowance. -/
theorem chart_local_le_square {depth floor sourceFloor : Nat} {target allowance :
  Normalization.InverseRootPolynomial.Coordinate}
    (budget : CommonChartBudget.BasisCommonChartBudget common regular depth
      target allowance floor sourceFloor) :
    budget.localAllowance ≤ allowance^2 := by
  have weightNonnegative : 0 ≤ budget.weight := by
    rw [budget.weight_eq]
    exact add_nonneg (Arithmetic.mul_nonneg_direct (by decide)
      (Arithmetic.sq_nonneg_direct _))
      (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel)
        (Arithmetic.pow_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)) 4))
        (add_nonneg (Arithmetic.mul_nonneg_direct (by decide)
          (add_nonneg
            (CommonPrimitiveBounds.BasisSourceCovers.primitiveSlope_nonnegative
            covers) (by decide))) (by decide)))
  rw [budget.local_eq]
  apply (Basic.min_le_right _ _).trans
  apply (Field.div_le_iff_pos (Arithmetic.add_pos_of_nonneg_of_pos_direct
    weightNonnegative (by decide : (0 : Normalization.InverseRootPolynomial.Coordinate) < 1))).mpr
  exact (show allowance^2 = allowance^2 * 1 by ring1).trans_le
    (Arithmetic.mul_le_mul_of_nonneg_left_direct ((AddZeroClass.zero_add _).symm.trans_le
      (Arithmetic.add_le_add_direct weightNonnegative (le_refl _)))
      (Arithmetic.sq_nonneg_direct _))

set_option genInjectivity false in
/-- Retained restoration, depth-refinement, coordinate and arc requests for `BasisCommonParentRequest`. -/
structure BasisCommonGeometryData (common : CommonCover.BasisCommonCover cover covers minimum)
    (basis : ReciprocalPaddedBasisBounds.BasisBounds bounds)
    (allowance : Normalization.InverseRootPolynomial.Coordinate) (floor : Nat) where
  /-- The retained restoration allocation for the same parent allowance. -/
  restoration : Budget.Trace.Restoration.BasisCommonRestorationAllowance allowance
  /-- The common-cover refinement at the supplied floor. -/
  refinement : CommonDepthRequest.BasisCommonDepthRequest common allowance floor
  /-- The retained coordinate requests on the original common intervals. -/
  coordinates : CommonCoordinateRequest.BasisCommonCoordinateRequest regular
    common.intervals refinement.depth
  /-- The arc requests using those same coordinates and basis bounds. -/
  arcs : CommonArcRequest.BasisCommonArcRequest common basis coordinates allowance

set_option genInjectivity false in
/-- Cached chart allowance, chart, connector, prepared-area and threshold data for `BasisCommonParentRequest`. -/
structure BasisCommonChartData (common : CommonCover.BasisCommonCover cover covers minimum)
    (basis : ReciprocalPaddedBasisBounds.BasisBounds bounds)
    (allowance coefficientTarget : Normalization.InverseRootPolynomial.Coordinate) (floor : Nat)
    (geometry : BasisCommonGeometryData common basis allowance floor) where
  /-- The cached allowance used by every chart request. -/
  chartAllowance : Normalization.InverseRootPolynomial.Coordinate
  /-- The original chart requests using the retained arc depth and tolerance. -/
  charts : CommonChartBudget.BasisCommonChartBudget common regular geometry.arcs.depth
    geometry.arcs.tolerance chartAllowance floor floor
  /-- The physical connector requests on those original chart requests. -/
  connectors : CommonConnectorBudget.BasisCommonConnectorBudget basis charts.requests
    allowance floor
  /-- The prepared integral and coefficient request on the same common cover. -/
  prepared : PreparedAreaRequest.BasisPreparedAreaRequest regular common allowance
    coefficientTarget floor
  /-- The cached joint chart and prepared-integral threshold. -/
  index : Nat
  /-- The cached stage floor for acquiring the actual chart readings. -/
  readingFloor : Nat

set_option genInjectivity false in
/-- Allowance-positivity, chart-budget and threshold laws for `BasisCommonParentRequest`. -/
structure BasisCommonParentRequestLaws (common : CommonCover.BasisCommonCover cover covers minimum)
    (basis : ReciprocalPaddedBasisBounds.BasisBounds bounds)
    (allowance coefficientTarget : Normalization.InverseRootPolynomial.Coordinate) (floor : Nat)
    (geometry : BasisCommonGeometryData common basis allowance floor)
    (chartData : BasisCommonChartData common basis allowance coefficientTarget floor geometry) : Prop where
  /-- The original parent allowance is positive. -/
  positive : 0 < allowance
  /-- The chart allowance is the minimum of one, the parent allowance and the incoming restoration allowance. -/
  chartAllowance_eq :
    chartData.chartAllowance = min 1 (min allowance geometry.restoration.incomingAllowance)
  /-- The cached chart allowance is positive. -/
  chart_positive : 0 < chartData.chartAllowance
  /-- The chart allowance is paid by the parent allowance. -/
  chart_le : chartData.chartAllowance ≤ allowance
  /-- The local chart error is paid by the incoming restoration allowance. -/
  source_le : chartData.charts.localAllowance ≤ geometry.restoration.incomingAllowance
  /-- The joint threshold is the maximum of the original prepared and chart thresholds. -/
  index_eq : chartData.index = max chartData.prepared.request.index chartData.charts.requests.index
  /-- The reading floor includes the supplied floor and every retained connector junction stage. -/
  readingFloor_eq :
    chartData.readingFloor =
      max floor (CommonJunctions.Junctions.stage chartData.charts.requests chartData.connectors.junctions)

set_option genInjectivity false in
/-- A complete common-parent geometric and numerical request on the original shared cover.

It retains coordinate and arc refinements, restoration and chart allowances, physical connector requests and the
prepared integral request before any polynomial acquisition. -/
structure BasisCommonParentRequest (common : CommonCover.BasisCommonCover cover covers minimum)
    (basis : ReciprocalPaddedBasisBounds.BasisBounds bounds)
    (allowance coefficientTarget : Normalization.InverseRootPolynomial.Coordinate) (floor : Nat) where
  /-- The retained restoration, refinement, coordinate and arc requests. -/
  geometry : BasisCommonGeometryData common basis allowance floor
  /-- The cached chart allowance, chart, connector, prepared-area and threshold data. -/
  chartData : BasisCommonChartData common basis allowance coefficientTarget floor geometry
  /-- The allowance-positivity, chart-budget and threshold laws. -/
  laws : BasisCommonParentRequestLaws common basis allowance coefficientTarget floor geometry chartData

constructive_injectivity BasisCommonParentRequest

namespace BasisCommonParentRequest

/-- Prepare the complete common-parent schedule and its paid subordinate allowances.

The construction preserves the original common cover, basis bounds and coefficient target, with separate joint request
and reading thresholds. -/
@[expose] def build (common : CommonCover.BasisCommonCover cover covers
  minimum)
    (basis : ReciprocalPaddedBasisBounds.BasisBounds bounds)
    (allowance coefficientTarget : Normalization.InverseRootPolynomial.Coordinate) (positive : 0 < allowance)
      (coefficientPositive : 0 < coefficientTarget)
    (floor : Nat) : BasisCommonParentRequest common basis
      allowance coefficientTarget floor := by
  let restoration := Budget.Trace.Restoration.BasisCommonRestorationAllowance.build allowance positive
  let refinement := CommonDepthRequest.BasisCommonDepthRequest.build common
    allowance positive floor
  let coordinates :=
    CommonCoordinateRequest.BasisCommonCoordinateRequest.build regular
    common.intervals refinement.depth
  let arcs := CommonArcRequest.BasisCommonArcRequest.build common basis
    coordinates allowance positive
  let chartAllowance := min 1 (min allowance restoration.incomingAllowance)
  have chartPositive : 0 < chartAllowance := Basic.lt_min (by decide)
    (Basic.lt_min positive restoration.incoming_positive)
  have small : chartAllowance ≤ 1 := Basic.min_le_left _ _
  have squareLe : chartAllowance^2 ≤ chartAllowance :=
    (show chartAllowance^2 = chartAllowance * chartAllowance by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct small chartPositive.le).trans_eq
        (Fraction.Field.mul_one_direct _))
  let charts := CommonChartBudget.BasisCommonChartBudget.build common regular
    arcs.depth arcs.tolerance chartAllowance
    arcs.tolerance_positive chartPositive floor floor
  have sourceLe : charts.localAllowance ≤ restoration.incomingAllowance :=
    (chart_local_le_square charts).trans (squareLe.trans
      ((Basic.min_le_right _ _).trans
      (Basic.min_le_right _ _)))
  let connectors := CommonConnectorBudget.BasisCommonConnectorBudget.build
    basis charts.requests (CommonAdjacency.BasisCommonCover.links common)
    allowance positive floor
  let prepared := PreparedAreaRequest.BasisPreparedAreaRequest.build regular
    common allowance coefficientTarget positive coefficientPositive floor
  exact ⟨⟨restoration, refinement, coordinates, arcs⟩,
    ⟨chartAllowance, charts, connectors, prepared,
      max prepared.request.index charts.requests.index,
      max floor (CommonJunctions.Junctions.stage charts.requests connectors.junctions)⟩,
    ⟨positive, rfl, chartPositive, (Basic.min_le_right _ _).trans (Basic.min_le_left _ _),
      sourceLe, rfl, rfl⟩⟩

variable {allowance coefficientTarget : Normalization.InverseRootPolynomial.Coordinate} {floor : Nat}

/-- The retained restoration allocation for the same parent allowance. -/
abbrev restoration (request : BasisCommonParentRequest common basis allowance coefficientTarget floor) :
    Budget.Trace.Restoration.BasisCommonRestorationAllowance allowance :=
  request.geometry.restoration

/-- The common-cover refinement at the supplied floor. -/
abbrev refinement (request : BasisCommonParentRequest common basis allowance coefficientTarget floor) :
    CommonDepthRequest.BasisCommonDepthRequest common allowance floor :=
  request.geometry.refinement

/-- The retained coordinate requests on the original common intervals. -/
abbrev coordinates (request : BasisCommonParentRequest common basis allowance coefficientTarget floor) :
    CommonCoordinateRequest.BasisCommonCoordinateRequest regular common.intervals request.refinement.depth :=
  request.geometry.coordinates

/-- The arc requests using those same coordinates and basis bounds. -/
abbrev arcs (request : BasisCommonParentRequest common basis allowance coefficientTarget floor) :
    CommonArcRequest.BasisCommonArcRequest common basis request.coordinates allowance :=
  request.geometry.arcs

/-- The cached allowance used by every chart request. -/
abbrev chartAllowance (request : BasisCommonParentRequest common basis allowance coefficientTarget floor) :
    Normalization.InverseRootPolynomial.Coordinate :=
  request.chartData.chartAllowance

/-- The original chart requests using the retained arc depth and tolerance. -/
abbrev charts (request : BasisCommonParentRequest common basis allowance coefficientTarget floor) :
    CommonChartBudget.BasisCommonChartBudget common regular request.arcs.depth
      request.arcs.tolerance request.chartAllowance floor floor :=
  request.chartData.charts

/-- The physical connector requests on those original chart requests. -/
abbrev connectors (request : BasisCommonParentRequest common basis allowance coefficientTarget floor) :
    CommonConnectorBudget.BasisCommonConnectorBudget basis request.charts.requests allowance floor :=
  request.chartData.connectors

/-- The prepared integral and coefficient request on the same common cover. -/
abbrev prepared (request : BasisCommonParentRequest common basis allowance coefficientTarget floor) :
    PreparedAreaRequest.BasisPreparedAreaRequest regular common allowance coefficientTarget floor :=
  request.chartData.prepared

/-- The cached joint chart and prepared-integral threshold. -/
abbrev index (request : BasisCommonParentRequest common basis allowance coefficientTarget floor) : Nat :=
  request.chartData.index

/-- The cached stage floor for acquiring the actual chart readings. -/
abbrev readingFloor (request : BasisCommonParentRequest common basis allowance coefficientTarget floor) : Nat :=
  request.chartData.readingFloor

/-- The original parent allowance is positive. -/
theorem positive (request : BasisCommonParentRequest common basis allowance coefficientTarget floor) :
    0 < allowance :=
  request.laws.positive

/-- The chart allowance is the minimum of one, the parent allowance and the incoming restoration allowance. -/
theorem chartAllowance_eq
    (request : BasisCommonParentRequest common basis allowance coefficientTarget floor) :
    request.chartAllowance = min 1 (min allowance request.restoration.incomingAllowance) :=
  request.laws.chartAllowance_eq

/-- The cached chart allowance is positive. -/
theorem chart_positive
    (request : BasisCommonParentRequest common basis allowance coefficientTarget floor) :
    0 < request.chartAllowance :=
  request.laws.chart_positive

/-- The chart allowance is paid by the parent allowance. -/
theorem chart_le
    (request : BasisCommonParentRequest common basis allowance coefficientTarget floor) :
    request.chartAllowance ≤ allowance :=
  request.laws.chart_le

/-- The local chart error is paid by the incoming restoration allowance. -/
theorem source_le
    (request : BasisCommonParentRequest common basis allowance coefficientTarget floor) :
    request.charts.localAllowance ≤ request.restoration.incomingAllowance :=
  request.laws.source_le

/-- The joint threshold is the maximum of the original prepared and chart thresholds. -/
theorem index_eq
    (request : BasisCommonParentRequest common basis allowance coefficientTarget floor) :
    request.index = max request.prepared.request.index request.charts.requests.index :=
  request.laws.index_eq

/-- The reading floor includes the supplied floor and every retained connector junction stage. -/
theorem readingFloor_eq
    (request : BasisCommonParentRequest common basis allowance coefficientTarget floor) :
    request.readingFloor =
      max floor (CommonJunctions.Junctions.stage request.charts.requests request.connectors.junctions) :=
  request.laws.readingFloor_eq

/-- The retained arc depth is at least the original common refinement depth. -/
theorem refinement_le (request : BasisCommonParentRequest
  common basis allowance coefficientTarget floor) :
    request.refinement.depth ≤ request.arcs.depth := request.coordinates.minimum_le.trans request.arcs.coordinate_le

/-- The joint threshold covers the original prepared integral request. -/
theorem prepared_le (request : BasisCommonParentRequest
  common basis allowance coefficientTarget floor) :
    request.prepared.request.index ≤ request.index := (Data.Nat.Order.le_max_left ..).trans_eq
      request.index_eq.symm

/-- The joint threshold covers every original chart request. -/
theorem charts_le (request : BasisCommonParentRequest
  common basis allowance coefficientTarget floor) :
    request.charts.requests.index ≤ request.index := (Data.Nat.Order.le_max_right ..).trans_eq
      request.index_eq.symm

/-- The reading floor covers every retained physical connector junction. -/
theorem connectors_le (request : BasisCommonParentRequest
  common basis allowance coefficientTarget floor) :
    CommonJunctions.Junctions.stage request.charts.requests
      request.connectors.junctions ≤ request.readingFloor :=
  (Data.Nat.Order.le_max_right ..).trans_eq request.readingFloor_eq.symm

end BasisCommonParentRequest
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentRequest
