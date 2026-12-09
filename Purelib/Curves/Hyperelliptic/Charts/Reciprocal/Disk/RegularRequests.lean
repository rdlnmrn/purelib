module
meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Data.Nat.Addition
import Purelib.Data.Nat.Order
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentBank
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentComparison
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentPaths
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularCells
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularEstimates
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularParent
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalBoundaryArea
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalPrimitives
import Purelib.Integration.Path.Dyadic.DyadicBoundaryRibbon
import Purelib.Integration.Path.IncrementArea
import Purelib.Riemann.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Riemann.Integration.PreparedSubdivisionModelCore
import Purelib.Riemann.Normalization.InverseRootPolynomial
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularEndpoints
import Init.Data.Nat.Basic
import Init.Prelude
import Mathlib.Data.Nat.Basic
import Mathlib.Order.Defs.PartialOrder
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentOwners
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Riemann.Integration.PreparedConstantModels
import Purelib.Riemann.Normalization.ContinuedInverseRoot
import Purelib.Riemann.Normalization.OwnerSeededInverseRoot

public section

open Purelib
open Purelib.Approximation.Rational
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentBank
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularCells
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularEndpoints
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularEstimates
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularParent
open Purelib.Integration.Path
open Purelib.Integration.Path.Dyadic
open Purelib.Riemann.Normalization

/-!
# Requested regular-cap comparison consuming a prepared exterior parent

The finite maximum is cached before the shared stage is selected. Evaluation
consumes the existing compared cells, their source paths and retained root
joins. It returns the full shared-polynomial path with both requested errors.
-/

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularRequests

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Riemann.Normalization.InverseRootPolynomial (Gaussian Coordinate Polynomial)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover (Cover)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalPrimitives (SourcePrimitive)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentBank (Budget)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentPaths (ComparedCells)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularEndpoints (RegularEndpoint)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentComparison (Preparation Request)
open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Integration.Path.IncrementArea (Summary)
open Purelib.Integration.Path.Dyadic.DyadicBoundaryRibbon (dyadicArea)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow)

variable {genus count : Nat} {curve : HyperellipticCurve genus} {differential :
  Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {parent : Riemann.Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {patch : Riemann.Branches.UniformPrimitiveSheetCompatibility.PreparedPatch parent} {data :
    UniformReciprocalModels.Data patch count}
  {regular : RegularBounds.Data cap} {cover :
    Cover data}

set_option genInjectivity false in
/-- Chart-regularity, scale and stage-selection laws for `RegularRequest`. -/
structure RegularRequestStageLaws (prepared : Preparation regular cover)
    (totalTarget areaTarget : Coordinate) (floor : Nat) (budget : Budget data) (index : Nat) : Prop where
  /-- The reciprocal chart is regular at the origin. -/
  regular_chart : HyperellipticReciprocal.originOrder curve = 0
  /-- The budget scale is the actual retained regular-cell maximum. -/
  scale_eq : budget.scale = Bank.regularMaximum prepared.bank
  /-- The stage is the maximum of the two finite quarter-radius searches above the caller floor and stage two. -/
  index_eq : index = max (firstQuarterBelow budget.scale (max floor 2) totalTarget)
    (firstQuarterBelow budget.boundaryAreaScale (max floor 2) areaTarget)
  /-- The common stage respects the original supplied floor. -/
  floor_le : floor ≤ index
  /-- The common stage is at least two, as required by retained sign comparisons. -/
  ready : 2 ≤ index

set_option genInjectivity false in
/-- Total-error and boundary-area-error laws for `RegularRequest`. -/
structure RegularRequestErrorLaws (totalTarget areaTarget : Coordinate)
    (budget : Budget data) (index : Nat) (totalError areaError : Coordinate) : Prop where
  /-- The total-error bound is exactly the retained scale's quarter radius. -/
  totalError_eq : totalError = quarterRadius budget.scale index
  /-- The retained total-error bound is below its requested target. -/
  total_lt : totalError < totalTarget
  /-- The area-error bound is exactly the retained boundary scale's quarter radius. -/
  areaError_eq : areaError = quarterRadius budget.boundaryAreaScale index
  /-- The retained area-error bound is below its requested target. -/
  area_lt : areaError < areaTarget

set_option genInjectivity false in
/-- A cached shared-stage request for the complete regular cap-parent comparison.

The exact retained cell maximum pays separate total and area targets, with a stage of at least two to identify the
common signed cap primitive. -/
structure RegularRequest (prepared : Preparation regular cover) (totalTarget areaTarget : Coordinate)
    (floor : Nat) where
  /-- The cached comparison budget on the exact original exterior parent. -/
  budget : Budget data
  /-- The cached common polynomial stage for both error targets. -/
  index : Nat
  /-- The cached whole-parent total-error bound. -/
  totalError : Coordinate
  /-- The cached complete boundary-area error bound. -/
  areaError : Coordinate
  /-- The chart-regularity, scale and stage-selection laws. -/
  stageLaws : RegularRequestStageLaws prepared totalTarget areaTarget floor budget index
  /-- The total-error and boundary-area-error laws. -/
  errorLaws : RegularRequestErrorLaws totalTarget areaTarget budget index totalError areaError

constructive_injectivity RegularRequest

namespace RegularRequest

/-- Cache the actual regular-cell budget and select one finite stage paying both complete-parent targets. -/
@[expose] def build (prepared : Preparation regular cover) (regularChart :
  HyperellipticReciprocal.originOrder curve = 0)
    (totalTarget areaTarget : Coordinate) (totalPositive : 0 < totalTarget) (areaPositive : 0 <
      areaTarget)
    (floor : Nat) : RegularRequest prepared totalTarget
      areaTarget floor := by
  let budget := Budget.build data (Bank.regularMaximum prepared.bank)
    (Bank.regularMaximum_nonnegative prepared.bank)
  let totalIndex := firstQuarterBelow budget.scale (max floor 2) totalTarget
  let areaIndex := firstQuarterBelow budget.boundaryAreaScale (max floor 2) areaTarget
  let index := max totalIndex areaIndex
  have later : max floor 2 ≤ index :=
    (Search.firstQuarterBelow_ge budget.scale (max floor 2) totalTarget).trans (Data.Nat.Order.le_max_left _ _)
  exact ⟨budget, index, quarterRadius budget.scale index, quarterRadius budget.boundaryAreaScale index,
    ⟨regularChart, rfl, rfl, (Data.Nat.Order.le_max_left _ _).trans later,
      (Data.Nat.Order.le_max_right _ _).trans later⟩,
    ⟨rfl,
      (quarterRadius_antitone budget.nonnegative (Data.Nat.Order.le_max_left totalIndex areaIndex)).trans_lt
        (Search.firstQuarterBelow_accurate _ budget.nonnegative _ _ totalPositive),
      rfl,
      (quarterRadius_antitone budget.boundaryAreaScale_nonnegative (Data.Nat.Order.le_max_right totalIndex
        areaIndex)).trans_lt
        (Search.firstQuarterBelow_accurate _ budget.boundaryAreaScale_nonnegative _ _ areaPositive)⟩⟩

/-- Derive the regular reciprocal chart from the original even degree and construct its shared-stage comparison request.
-/
@[expose] def ofEvenDegree (prepared : Preparation regular cover) (degree : curve.polynomial.natDegree
  = 2 * genus + 2)
    (totalTarget areaTarget : Coordinate) (totalPositive : 0 < totalTarget) (areaPositive : 0 <
      areaTarget)
    (floor : Nat) : RegularRequest prepared totalTarget
      areaTarget floor := by
  have balance := HyperellipticReciprocal.degree_balance curve
  rw [degree] at balance
  have chart : HyperellipticReciprocal.originOrder curve = 0 := Data.Nat.Addition.add_left_cancel (balance :
    (2 * genus + 2) + HyperellipticReciprocal.originOrder curve = (2 * genus + 2) + 0)
  exact build prepared chart totalTarget
    areaTarget totalPositive areaPositive floor

variable {prepared : Preparation regular cover}
  {totalTarget areaTarget : Coordinate} {floor index depth : Nat}
  {source : SourcePrimitive data index} {box
    : Geometry.Rational.Box}
  {capSample : Cap.Primitives.Sample cap differential index box}

/-- The reciprocal chart is regular at the origin. -/
theorem regular_chart (request : RegularRequest prepared totalTarget areaTarget floor) :
    HyperellipticReciprocal.originOrder curve = 0 :=
  request.stageLaws.regular_chart

/-- The budget scale is the actual retained regular-cell maximum. -/
theorem scale_eq (request : RegularRequest prepared totalTarget areaTarget floor) :
    request.budget.scale = Bank.regularMaximum prepared.bank :=
  request.stageLaws.scale_eq

/-- The stage is the maximum of the two finite quarter-radius searches above the caller floor and stage two. -/
theorem index_eq (request : RegularRequest prepared totalTarget areaTarget floor) :
    request.index = max (firstQuarterBelow request.budget.scale (max floor 2) totalTarget)
      (firstQuarterBelow request.budget.boundaryAreaScale (max floor 2) areaTarget) :=
  request.stageLaws.index_eq

/-- The common stage respects the original supplied floor. -/
theorem floor_le (request : RegularRequest prepared totalTarget areaTarget floor) :
    floor ≤ request.index :=
  request.stageLaws.floor_le

/-- The common stage is at least two, as required by retained sign comparisons. -/
theorem ready (request : RegularRequest prepared totalTarget areaTarget floor) :
    2 ≤ request.index :=
  request.stageLaws.ready

/-- The total-error bound is exactly the retained scale's quarter radius. -/
theorem totalError_eq (request : RegularRequest prepared totalTarget areaTarget floor) :
    request.totalError = quarterRadius request.budget.scale request.index :=
  request.errorLaws.totalError_eq

/-- The retained total-error bound is below its requested target. -/
theorem total_lt (request : RegularRequest prepared totalTarget areaTarget floor) :
    request.totalError < totalTarget :=
  request.errorLaws.total_lt

/-- The area-error bound is exactly the retained boundary scale's quarter radius. -/
theorem areaError_eq (request : RegularRequest prepared totalTarget areaTarget floor) :
    request.areaError = quarterRadius request.budget.boundaryAreaScale request.index :=
  request.errorLaws.areaError_eq

/-- The retained area-error bound is below its requested target. -/
theorem area_lt (request : RegularRequest prepared totalTarget areaTarget floor) :
    request.areaError < areaTarget :=
  request.errorLaws.area_lt

set_option genInjectivity false in
/-- Stage-readiness, shared-polynomial and source/cap accuracy laws for `Evaluation`. -/
structure EvaluationLaws (request : RegularRequest prepared totalTarget areaTarget floor)
    (retained : ComparedCells source capSample depth prepared.bank)
    (cells : RegularCells retained)
    (left : Summary (retained.pairs.map Prod.fst).flatten)
    (capSummary : Summary (cells.pairs.map Prod.snd).flatten)
    (primitive : Polynomial) : Prop where
  /-- The original shared sample stage meets the retained request. -/
  stage_later : request.index ≤ index
  /-- The common polynomial is exactly the primitive selected by the retained regular-cell bank. -/
  primitive_eq : primitive = RegularCells.primitive cells
  /-- The actual complete source and cap totals meet the requested target. -/
  total_close : Data.Gaussian.Norm.Basic.normSq (left.total - capSummary.total) < totalTarget
  /-- The actual complete source and cap areas meet the requested target. -/
  area_close : Data.Gaussian.Norm.Basic.normSq (left.area - capSummary.area) < areaTarget
  /-- The cap total is exactly the shared polynomial's reciprocal-arc endpoint difference. -/
  cap_total : capSummary.total =
    primitive.eval (parent.edge.point 1)⁻¹ - primitive.eval (parent.edge.point 0)⁻¹
  /-- The cap area is exactly the anchored dyadic area of the shared signed polynomial. -/
  cap_area : capSummary.area =
    dyadicArea
      (fun parameter => primitive.eval (parent.edge.point parameter)⁻¹ - primitive.eval (parent.edge.point 0)⁻¹)
      (cover.mesh.depth + depth) 0 1
  /-- The cap area equals the original unsigned cap polynomial's anchored dyadic area. -/
  cap_area_unsigned : capSummary.area =
    dyadicArea
      (fun parameter => capSample.primitive.value.eval (parent.edge.point parameter)⁻¹ -
        capSample.primitive.value.eval (parent.edge.point 0)⁻¹) (cover.mesh.depth + depth) 0 1

set_option genInjectivity false in
/-- The retained regular-cell bank and complete source/cap summaries with a single shared signed polynomial. -/
structure Evaluation (request : RegularRequest prepared totalTarget areaTarget floor)
    (retained : ComparedCells source capSample depth prepared.bank) where
  /-- The cached regular alignments of the exact original comparison-cell spine. -/
  cells : RegularCells retained
  /-- The cached complete original source-path summary. -/
  left : Summary (retained.pairs.map Prod.fst).flatten
  /-- The cached complete regular cap-path summary. -/
  cap : Summary (cells.pairs.map Prod.snd).flatten
  /-- The retained common signed cap polynomial. -/
  primitive : Polynomial
  /-- The original first endpoint view carries this exact shared polynomial. -/
  first : RegularEndpoint regular capSample prepared.boundary.first.point primitive
  /-- The original last endpoint view carries this exact shared polynomial. -/
  last : RegularEndpoint regular capSample prepared.boundary.last.point primitive
  /-- The stage-readiness, shared-polynomial and source/cap accuracy laws. -/
  laws : EvaluationLaws request retained cells left cap primitive

constructive_injectivity Evaluation

/-- The existing source and reciprocal cell records are the input. No root or primitive preparation is repeated to
explain the certified outcome. -/
@[expose] def evaluate (request : RegularRequest prepared
  totalTarget areaTarget floor)
    (retained : ComparedCells source capSample depth prepared.bank) (later : request.index ≤ index) :
    Evaluation request retained := by
  let cells := RegularCells.build request.regular_chart retained
  have bounded : Bank.RegularBounded prepared.bank request.budget.scale := by
    rw [request.scale_eq]
    exact Bank.regularMaximum_bounded prepared.bank
  have totalEq : retained.leftSummary.total = cells.leftSummary.total := by
    rw [retained.leftSummary.total_eq, cells.leftSummary.total_eq, cells.left_paths]
  have areaEq : retained.leftSummary.area = cells.leftSummary.area := by
    rw [retained.leftSummary.area_eq, cells.leftSummary.area_eq, cells.left_paths]
  have ready := request.ready.trans later
  refine ⟨cells, retained.leftSummary, cells.capSummary, RegularCells.primitive cells,
    RegularCells.boundaryFirst cover.mesh cells prepared.owners prepared.links prepared.boundary ready,
    RegularCells.boundaryLast cover.mesh cells prepared.owners prepared.links prepared.boundary ready,
    ⟨later, rfl, ?_, ?_,
      RegularCells.cap_total_eq cover.mesh cells prepared.owners prepared.links ready,
      RegularCells.cap_area_eq cover.mesh cells prepared.owners prepared.links ready,
      RegularCells.cap_area_unsigned cover.mesh cells prepared.owners prepared.links ready⟩⟩
  · rw [totalEq]
    exact ((RegularCells.whole_total_error cover.mesh request.budget cells bounded).trans
      ((quarterRadius_antitone request.budget.nonnegative later).trans_eq
        request.totalError_eq.symm)).trans_lt
      request.total_lt
  · rw [areaEq]
    exact ((RegularCells.whole_area_error cover.mesh request.budget cells bounded).trans
      ((quarterRadius_antitone request.budget.boundaryAreaScale_nonnegative later).trans_eq
        request.areaError_eq.symm)).trans_lt
      request.area_lt

namespace Evaluation

variable {request : RegularRequest prepared
  totalTarget areaTarget floor}
  {retained : ComparedCells source capSample depth
    prepared.bank}

/-- The original shared sample stage meets the retained request. -/
theorem stage_later (evaluated : Evaluation request retained) :
    request.index ≤ index :=
  evaluated.laws.stage_later

/-- The common polynomial is exactly the primitive selected by the retained regular-cell bank. -/
theorem primitive_eq (evaluated : Evaluation request retained) :
    evaluated.primitive = RegularCells.primitive evaluated.cells :=
  evaluated.laws.primitive_eq

/-- The actual complete source and cap totals meet the requested target. -/
theorem total_close (evaluated : Evaluation request retained) :
    Data.Gaussian.Norm.Basic.normSq (evaluated.left.total - evaluated.cap.total) < totalTarget :=
  evaluated.laws.total_close

/-- The actual complete source and cap areas meet the requested target. -/
theorem area_close (evaluated : Evaluation request retained) :
    Data.Gaussian.Norm.Basic.normSq (evaluated.left.area - evaluated.cap.area) < areaTarget :=
  evaluated.laws.area_close

/-- The cap total is exactly the shared polynomial's reciprocal-arc endpoint difference. -/
theorem cap_total (evaluated : Evaluation request retained) :
    evaluated.cap.total =
      evaluated.primitive.eval (parent.edge.point 1)⁻¹ - evaluated.primitive.eval (parent.edge.point 0)⁻¹ :=
  evaluated.laws.cap_total

/-- The cap area is exactly the anchored dyadic area of the shared signed polynomial. -/
theorem cap_area (evaluated : Evaluation request retained) :
    evaluated.cap.area =
      dyadicArea
        (fun parameter =>
          evaluated.primitive.eval (parent.edge.point parameter)⁻¹ -
            evaluated.primitive.eval (parent.edge.point 0)⁻¹)
        (cover.mesh.depth + depth) 0 1 :=
  evaluated.laws.cap_area

/-- The cap area equals the original unsigned cap polynomial's anchored dyadic area. -/
theorem cap_area_unsigned (evaluated : Evaluation request retained) :
    evaluated.cap.area =
      dyadicArea
        (fun parameter =>
          capSample.primitive.value.eval (parent.edge.point parameter)⁻¹ -
            capSample.primitive.value.eval (parent.edge.point 0)⁻¹)
        (cover.mesh.depth + depth) 0 1 :=
  evaluated.laws.cap_area_unsigned

/-- The retained evaluation's actual sample stage is at least two. -/
theorem ready (evaluated : Evaluation request
  retained) : 2 ≤ index := request.ready.trans evaluated.stage_later

/-- The retained source total is the exact original polynomial endpoint difference. -/
theorem source_total (evaluated : Evaluation
  request retained) :
    evaluated.left.total = source.primitive.value.eval (parent.edge.point 1) - source.primitive.value.eval
      (parent.edge.point 0) := by
  rw [evaluated.left.total_eq, ← retained.leftSummary.total_eq]
  exact retained.source_total cover.mesh

/-- The retained source area is the original polynomial's anchored dyadic area at the combined depth. -/
theorem source_area (evaluated : Evaluation
  request retained) :
    evaluated.left.area = dyadicArea
      (fun parameter => source.primitive.value.eval (parent.edge.point parameter) - source.primitive.value.eval
        (parent.edge.point 0))
      (cover.mesh.depth + depth) 0 1 := by
  rw [evaluated.left.area_eq, ← retained.leftSummary.area_eq]
  exact retained.source_area cover.mesh

end Evaluation
end RegularRequest

namespace Request.Evaluation

variable {prepared : Preparation regular cover}
  {totalTarget areaTarget : Coordinate} {floor depth : Nat}
  {originalTarget : Coordinate} {original :
    ReciprocalBoundaryArea.Cover.AreaRequest cover depth originalTarget}
  {box : Geometry.Rational.Box} {capSample :
    Cap.Primitives.Sample cap differential original.index box}
  {request : Request prepared totalTarget
    areaTarget floor}

/-- Consume the cell bank already retained by the existing parent request. The regular request chooses its sufficient
shared stage before evaluation. -/
@[expose] def withRegularCap (evaluated : Request.Evaluation request original capSample)
    {regularTotal regularArea : Coordinate} {regularFloor : Nat}
    (requested : RegularRequest prepared regularTotal
      regularArea regularFloor)
    (later : requested.index ≤ original.index) :
      RegularRequest.Evaluation requested evaluated.cells :=
  requested.evaluate evaluated.cells later

end Request.Evaluation
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularRequests
