module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartPath
import Purelib.Data.Gaussian.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Approximation.Rational.Budget.Weighted
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartAcquisition
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartRequest
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalRootChannels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Riemann.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Riemann.Integration.PreparedSubdivisionModelCore
import Purelib.Riemann.Normalization.InverseRootPolynomial
import Purelib.Riemann.Readings.PreparedObservationCoercivity
import Init.Prelude
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcOwners
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.PathValues
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.PrimitiveComparison
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.VertexPaths
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCommonCover
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Integration.Path.IncrementArea
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.List.Map
import Purelib.Integration.Path.Dyadic.DyadicPrimitivePaths
import Purelib.Integration.Path.Dyadic.DyadicAreaRefinement
import Purelib.Integration.Path.IncrementAreaComparison
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartBasisPath
import Mathlib.Algebra.Group.Defs

public section

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Gaussian.Norm

open Purelib.Data.Rat.Fraction.Order

open Purelib

open Purelib.Algebra

open Purelib.Algebra.FiniteSum.Rational

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveBounds

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveBounds.BasisCommonInterval

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartPath.BasisIntervalChartRequest.Plan

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartBasisPath

open Purelib.Data.List

open Purelib.Data.Rat

open Purelib.Integration.Path

open Purelib.Integration.Path.Dyadic

open Purelib.Riemann.Normalization

open Purelib.Riemann.Readings

/- Bound the complete acquired source/chart polygon using the same pullback
slope and the certified endpoint transports. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartArea

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Riemann.Normalization.InverseRootPolynomial (Gaussian Coordinate)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations (BasisSourceCovers BasisSourceLocations)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceRequests (BasisSourceRequest)
open Purelib.Riemann.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision (ParameterEdge)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover (Cell Cover)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalRootChannels (RootModel)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.EndpointSchedule (EndpointSources BasisTreeSources)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartRequest (BasisIntervalChartRequest)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartAcquisition.BasisIntervalChartRequest (Plan)
open
  Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartPath.BasisIntervalChartRequest.Plan.Evaluation
  (PathData)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartEndpointReadings.Point (ReadingView)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy (RegularBasisPolynomials)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover (BasisCommonInterval)

variable {genus count : Nat} {curve : HyperellipticCurve genus} {differential :
  Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {parent : Riemann.Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {patch : PreparedPatch parent} {data :
    UniformReciprocalModels.Data patch count}
  {edge : ParameterEdge} {cell :
    Cell data edge}
  {regular : RegularBounds.Data cap} {model :
    RootModel cell}
  {parameter target sourceTarget : Coordinate} {floor sourceFloor :
    Nat}
  {covers : BasisSourceCovers parent}

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)

variable {cover : Cover data}

namespace BasisIntervalChartRequest

variable {interval : BasisCommonInterval cover
  covers} {depth index minimum : Nat} {box : Geometry.Rational.Box}
  {request : BasisIntervalChartRequest
    interval regular depth target sourceTarget floor sourceFloor}
  {capSample : Cap.Primitives.Sample cap differential index box}
  {polynomials : RegularBasisPolynomials cap
    index box}

namespace Plan.Evaluation

variable {plan :
  Plan
  request capSample polynomials minimum}
  {comparison : ArcSamples.Data regular interval.anchor.cell}
  {sample : ArcSamples.Sample comparison capSample}
  {bank : BasisSourceLocations.SampleBank
    covers index} {stage : Nat}

open Purelib.Data.Rat.Fraction.Compatibility
open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Riemann.Readings.PreparedObservationCoercivity (coefficientNormSq)
open Purelib.Algebra.FiniteSum.Fin (sumFin_zero)

variable {evaluated :
  Plan.Evaluation
  plan sample bank stage}
  {originals :
    BasisSourceLocations.PrimitiveBank
    covers index} {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}
  {primitiveTarget : Coordinate} {primitiveFloor : Nat}

/-- The squared coefficient norm of the retained finite Gaussian vector is nonnegative. -/
private theorem norm_nonnegative : 0 ≤ coefficientNormSq coefficients :=
  FiniteSum.Fin.sumFin_zero.symm.trans_le
  (Order.Positivity.sumFin_mono (fun _ : Fin genus => (0 : Coordinate)) _ (fun row =>
    normSq_nonneg (coefficients row)))

namespace PathData

/-- Each retained source-path increment obeys the common primitive slope bound with the actual coefficient norm. -/
theorem source_increment (path : Evaluation.PathData evaluated originals coefficients)
    (primitive : BasisCommonInterval.PrimitiveRequest interval regular primitiveTarget primitiveFloor) (later :
      primitive.index ≤ index)
    (pair : Gaussian × Gaussian) (member : pair ∈ path.paired.pairs) :
    Basic.normSq pair.1 ≤ 2 * (BasisSourceCovers.primitiveSlope covers + primitiveTarget) *
      coefficientNormSq coefficients := by
  let pullback := BasisCommonInterval.primitiveSample interval regular polynomials originals bank
  have present : pair.1 ∈ path.paired.pairs.map Prod.fst := Map.mem_map.mpr ⟨pair, member, rfl⟩
  rw [path.source_path] at present
  have slopeNonnegative := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Coordinate) ≤ 2)
      (add_nonneg (BasisSourceCovers.primitiveSlope_nonnegative covers) primitive.positive.le))

      (norm_nonnegative
      (coefficients := coefficients))
  have bound := DyadicAreaRefinement.dyadicIncrements_bounded (pullback.pullbackValue coefficients)
    (slope := 2 * (BasisSourceCovers.primitiveSlope covers + primitiveTarget) *
      coefficientNormSq coefficients)
    (fun _ _ firstInside lastInside => (PrimitiveSample.pullback_increment_bound pullback primitive later coefficients
      firstInside lastInside).trans_eq (by ring1))
    depth ⟨le_rfl, interval.ordered⟩ ⟨interval.ordered, le_rfl⟩ interval.ordered pair.1 present
  have width : interval.edge.right.parameter - interval.edge.left.parameter ≤ 1 :=
    (Arithmetic.sub_le_sub_direct interval.edge.right.inside.2 interval.edge.left.inside.1).trans_eq
      ((show (1 : Fraction.Rational) - 0 = 1 by ring1))
  have square := (Arithmetic.pow_le_pow_direct
    (Arithmetic.sub_nonneg_direct interval.ordered) width 2).trans_eq (_root_.one_pow _)
  have clipped := Arithmetic.mul_le_mul_of_nonneg_left_direct square
    (quarterRadius_nonneg slopeNonnegative depth)
  rw [Fraction.Field.mul_one_direct] at clipped
  exact bound.trans (clipped.trans (quarterRadius_le_scale slopeNonnegative depth))

/-- The actual source/chart polygon discrepancy obeys the retained dyadic count, primitive slope and endpoint-error
bound.

Both complete polygon summaries use the same acquired path and retain the homogeneous squared coefficient-norm factor.
-/
theorem area_bound (path : Evaluation.PathData evaluated originals coefficients)
    (primitive : BasisCommonInterval.PrimitiveRequest interval regular primitiveTarget primitiveFloor) (later :
      primitive.index ≤ index) :
    Basic.normSq (path.paired.source.area - path.chart.area) ≤
      1280 * (((2 ^ depth : Nat) : Coordinate)^4) * sourceTarget *
        (40 * sourceTarget + 2 * (BasisSourceCovers.primitiveSlope covers + primitiveTarget)) *
          (coefficientNormSq coefficients)^2 := by
  let slope := 2 * (BasisSourceCovers.primitiveSlope covers + primitiveTarget)
  let error := 40 * sourceTarget
  have slopeNonnegative : 0 ≤ slope := Arithmetic.mul_nonneg_direct (by decide)
    (add_nonneg (BasisSourceCovers.primitiveSlope_nonnegative covers) primitive.positive.le)
  have errorNonnegative : 0 ≤ error := Arithmetic.mul_nonneg_direct (by decide +kernel)
    request.source_positive.le
  have commonNonnegative : 0 ≤ 2 * (slope + error) := Arithmetic.mul_nonneg_direct (by decide)
    (add_nonneg slopeNonnegative errorNonnegative)
  have slopeLe : slope ≤ 2 * (slope + error) :=
    (show slope = slope + 0 by ring1).trans_le
      ((Arithmetic.add_le_add_direct le_rfl (add_nonneg slopeNonnegative
        (Arithmetic.mul_nonneg_direct (by decide : (0 : Coordinate) ≤ 2)
        errorNonnegative))).trans_eq (by ring1))
  have sourceBound (pair : Gaussian × Gaussian) (member : pair ∈
    path.paired.pairs) :
      Basic.normSq pair.1 ≤ 2 * (slope + error) *
        coefficientNormSq coefficients :=

      (source_increment
      path primitive later pair member).trans (Arithmetic.mul_le_mul_of_nonneg_right_direct slopeLe
      norm_nonnegative)
  have chartBound (pair : Gaussian × Gaussian) (member : pair ∈
    path.paired.pairs) :
      Basic.normSq pair.2 ≤ 2 * (slope + error) *
        coefficientNormSq coefficients := by
    have bound := (Bounds.normSq_sub_le_two pair.1 (pair.1 - pair.2)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct
        (source_increment
        path primitive later pair member) (path.paired.errors pair member)) (by decide))
    rw [show pair.1 - (pair.1 - pair.2) = pair.2 by ring1] at bound
    exact bound.trans_eq (by dsimp only [slope, error]; ring1)
  have bound := IncrementAreaComparison.pathArea_difference_bound path.paired.pairs
    (Arithmetic.mul_nonneg_direct errorNonnegative
      norm_nonnegative)
      (Arithmetic.mul_nonneg_direct commonNonnegative
      norm_nonnegative)
    path.paired.errors sourceBound chartBound
  have counted : path.paired.pairs.length = 2 ^ depth := by
    have equal := congrArg List.length path.source_path
    rw [Map.length_map, DyadicPrimitivePaths.dyadicIncrements_length] at equal
    exact equal
  rw [counted, ← path.paired.source.area_eq, ← path.chart.area_eq] at bound
  exact bound.trans_eq (by dsimp only [slope, error]; ring1)

/-- The endpoint error uses the two retained extremes, so it has no segment count multiplier when these polygons are
joined across intervals. -/
theorem total_bound (path : Evaluation.PathData evaluated originals coefficients) :
    Basic.normSq (path.paired.source.total - path.chart.total) ≤ 40 * sourceTarget *
      coefficientNormSq coefficients := by
  have first := evaluated.firstSources.evaluated.accurate coefficients
  have last := evaluated.lastSources.evaluated.accurate coefficients
  change Basic.normSq (Evaluation.firstValue evaluated coefficients - polynomials.value
    coefficients evaluated.first.root.coordinate) ≤ _ at first
  change Basic.normSq (Evaluation.lastValue evaluated coefficients - polynomials.value
    coefficients evaluated.last.root.coordinate) ≤ _ at last
  rw [← path.first_eq] at first
  rw [← path.last_eq] at last
  have chartTotal := Segment.value_total (polynomials.value coefficients) (Evaluation.path evaluated).segments
    (Evaluation.path evaluated).chain
  rw [path.paired.source_total, path.chart.total_eq, path.paired.chart_eq, chartTotal]
  have bound := (Bounds.normSq_sub_le_two
    (path.lastSource - polynomials.value coefficients evaluated.last.root.coordinate)
    (path.firstSource - polynomials.value coefficients evaluated.first.root.coordinate)).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct last first)
      (by decide))
  rw [show (path.lastSource - polynomials.value coefficients evaluated.last.root.coordinate) -
    (path.firstSource - polynomials.value coefficients evaluated.first.root.coordinate) =
    path.lastSource - path.firstSource - (polynomials.value coefficients evaluated.last.root.coordinate -
      polynomials.value coefficients evaluated.first.root.coordinate) by ring1] at bound
  exact bound.trans_eq (by ring1)

end PathData
end Plan.Evaluation
end BasisIntervalChartRequest
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartArea

end

public section

open Purelib.Data.Rat.Fraction.Order

open Purelib

open Purelib.Algebra

open Purelib.Algebra.FiniteSum.Rational

open Purelib.Approximation.Rational.Budget

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveBounds

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartAcquisition

open
  Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartArea.BasisIntervalChartRequest.Plan.Evaluation

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartPath.BasisIntervalChartRequest.Plan

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartRequest

open Purelib.Data.Rat

open Purelib.Riemann.Normalization

open Purelib.Riemann.Readings

/- Pay both the complete interval polygon and its endpoint discrepancy
before sampling, using the preselected depth and retained source slope. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartBudget

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Riemann.Normalization.InverseRootPolynomial (Gaussian Coordinate)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations (BasisSourceCovers BasisSourceLocations)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceRequests (BasisSourceRequest)
open Purelib.Riemann.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision (ParameterEdge)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover (Cell Cover)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalRootChannels (RootModel)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartRequest (BasisIntervalChartRequest)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartEndpointReadings.Point (ReadingView)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy (RegularBasisPolynomials)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover (BasisCommonInterval)

variable {genus count : Nat} {curve : HyperellipticCurve genus} {differential :
  Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {parent : Riemann.Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {patch : PreparedPatch parent} {data :
    UniformReciprocalModels.Data patch count}
  {edge : ParameterEdge} {cell :
    Cell data edge}
  {regular : RegularBounds.Data cap} {model :
    RootModel cell}
  {parameter target sourceTarget : Coordinate} {floor sourceFloor :
    Nat}
  {covers : BasisSourceCovers parent}

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)

variable {cover : Cover data}

open Purelib.Data.Rat.Fraction.Compatibility
open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Riemann.Readings.PreparedObservationCoercivity (coefficientNormSq)

set_option genInjectivity false in
/-- A source-reading budget paying both the complete interval polygon and its endpoint discrepancy.

The weight uses the selected dyadic depth and retained source slope before sampling. -/
structure BasisIntervalChartBudget (interval : BasisCommonInterval cover covers)
    (regular : RegularBounds.Data cap) (depth : Nat) (target allowance : Coordinate) (floor
      sourceFloor : Nat) where
  /-- The cached combined polygon and endpoint error weight. -/ weight : Coordinate
  /-- The weight uses the fourth power of the dyadic count, retained primitive slope and endpoint constant. -/ weight_eq
    : weight = 1280 * (((2 ^ depth : Nat) : Coordinate)^4) * (40 + 2 *
    (BasisSourceCovers.primitiveSlope covers + 1)) + 40
  /-- The retained positive source-reading allowance capped at one. -/ sourceTarget : Coordinate
  /-- The source allowance is the unit-capped weighted share of the squared target allowance. -/ source_eq :
    sourceTarget = min 1 (Weighted.allowance (allowance^2) weight)
  /-- The actual interval chart request using that same retained source allowance. -/ request :
    BasisIntervalChartRequest interval regular depth target sourceTarget floor sourceFloor
  /-- The complete polygon discrepancy coefficient fits the squared allowance. -/ area_paid : 1280 * (((2 ^ depth : Nat)
    : Coordinate)^4) * sourceTarget *
    (40 * sourceTarget + 2 * (BasisSourceCovers.primitiveSlope covers + 1)) ≤ allowance^2
  /-- The endpoint discrepancy coefficient fits the squared allowance. -/ total_paid : 40 * sourceTarget ≤ allowance^2

constructive_injectivity BasisIntervalChartBudget

namespace BasisIntervalChartBudget

/-- Allocate a positive source tolerance paying both interval discrepancies and prepare its chart request. -/
@[expose] def build (interval : BasisCommonInterval cover covers) (regular : RegularBounds.Data cap)
    (depth : Nat) (target allowance : Coordinate) (positive : 0 < target) (allowancePositive : 0 <
      allowance)
    (floor sourceFloor : Nat) :
      BasisIntervalChartBudget interval regular
      depth target allowance floor sourceFloor := by
  let slope := BasisSourceCovers.primitiveSlope covers
  have slopeNonnegative : 0 ≤ slope := BasisSourceCovers.primitiveSlope_nonnegative covers
  let factor := 1280 * (((2 ^ depth : Nat) : Coordinate)^4)
  have factorNonnegative : 0 ≤ factor := Arithmetic.mul_nonneg_direct (by decide +kernel)
    (Arithmetic.pow_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)) 4)
  let areaWeight := factor * (40 + 2 * (slope + 1))
  have areaNonnegative : 0 ≤ areaWeight := Arithmetic.mul_nonneg_direct factorNonnegative
    (add_nonneg (by decide +kernel) (Arithmetic.mul_nonneg_direct (by decide) (add_nonneg
      slopeNonnegative (by decide))))
  let weight := areaWeight + 40
  have weightNonnegative : 0 ≤ weight := add_nonneg areaNonnegative (by decide +kernel)
  let sourceTarget := min 1 (Weighted.allowance (allowance^2) weight)
  have sourcePositive : 0 < sourceTarget := Basic.lt_min (by decide)
    (Weighted.allowance_positive (Arithmetic.pow_pos_direct allowancePositive 2) weightNonnegative)
  have small : sourceTarget ≤ 1 := Basic.min_le_left _ _
  have paid := (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (show sourceTarget ≤ Weighted.allowance (allowance^2) weight from Basic.min_le_right
      _ _) weightNonnegative).trans
    (Weighted.mul_allowance_le (Arithmetic.sq_nonneg_direct allowance) weightNonnegative)
  have term := Arithmetic.mul_le_mul_of_nonneg_left_direct small (by
      decide +kernel : (0 : Coordinate) ≤ 40)
  rw [Fraction.Field.mul_one_direct] at term
  have area := Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct
    term (le_rfl : 2 * (slope + 1) ≤ 2 * (slope + 1)))
    (Arithmetic.mul_nonneg_direct factorNonnegative sourcePositive.le)
  have areaLe : areaWeight * sourceTarget ≤ weight * sourceTarget :=
    Arithmetic.mul_le_mul_of_nonneg_right_direct (le_add_of_nonneg_right (by decide +kernel))
      sourcePositive.le
  have totalLe : 40 * sourceTarget ≤ weight * sourceTarget :=
    Arithmetic.mul_le_mul_of_nonneg_right_direct (le_add_of_nonneg_left areaNonnegative)
      sourcePositive.le
  let request := BasisIntervalChartRequest.build interval regular depth target sourceTarget positive sourcePositive
    floor sourceFloor
  refine ⟨weight, rfl, sourceTarget, rfl, request, ?_, totalLe.trans paid⟩
  exact area.trans ((show factor * sourceTarget * (40 + 2 * (slope + 1)) = areaWeight * sourceTarget by ring1).trans_le
    (areaLe.trans paid))

variable {interval : BasisCommonInterval cover
  covers} {depth index minimum stage : Nat}
  {allowance primitiveTarget : Coordinate} {primitiveFloor : Nat}
    {box : Geometry.Rational.Box}
  {capSample : Cap.Primitives.Sample cap differential index box}
    {polynomials : RegularBasisPolynomials cap
    index box}
  {comparison : ArcSamples.Data regular interval.anchor.cell}
  {sample : ArcSamples.Sample comparison capSample}
  {bank : BasisSourceLocations.SampleBank
    covers index} {originals :
    BasisSourceLocations.PrimitiveBank
    covers index}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}

/-- The actual source/chart area discrepancy fits the squared allowance with the squared homogeneous coefficient norm
once the primitive request is paid and unit bounded. -/
theorem area_bounded (budget :
  BasisIntervalChartBudget interval regular depth
  target allowance floor sourceFloor)
    {plan : BasisIntervalChartRequest.Plan budget.request capSample polynomials minimum} {evaluated : plan.Evaluation
      sample bank stage}
    (path : Evaluation.PathData evaluated originals coefficients)
    (primitive : BasisCommonInterval.PrimitiveRequest interval regular primitiveTarget primitiveFloor) (later :
      primitive.index ≤ index)
    (small : primitiveTarget ≤ 1) :
    Data.Gaussian.Norm.Basic.normSq (path.paired.source.area - path.chart.area) ≤ allowance^2 *
      (coefficientNormSq coefficients)^2 := by
  have term : 40 * budget.sourceTarget + 2 * (BasisSourceCovers.primitiveSlope covers + primitiveTarget) ≤
      40 * budget.sourceTarget + 2 * (BasisSourceCovers.primitiveSlope covers + 1) :=
        Arithmetic.add_le_add_direct le_rfl
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct (le_rfl :
      BasisSourceCovers.primitiveSlope covers ≤ _) small) (by decide : (0 : Coordinate) ≤ 2))
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct term
    (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by
        decide +kernel : (0 : Coordinate) ≤ 1280)
      (Arithmetic.pow_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le (2 ^ depth))) 4))
        budget.request.source_positive.le)
  exact (PathData.area_bound path primitive later).trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct (paid.trans budget.area_paid)
      (Arithmetic.sq_nonneg_direct _))

/-- The actual source/chart endpoint-total discrepancy fits the squared allowance with its homogeneous coefficient norm.
-/
theorem total_bounded (budget :
  BasisIntervalChartBudget interval regular depth
  target allowance floor sourceFloor)
    {plan : BasisIntervalChartRequest.Plan budget.request capSample polynomials minimum} {evaluated : plan.Evaluation
      sample bank stage}
    (path : Evaluation.PathData evaluated originals coefficients) :
    Data.Gaussian.Norm.Basic.normSq (path.paired.source.total - path.chart.total) ≤ allowance^2 *
      coefficientNormSq coefficients := by
  have nonnegative : 0 ≤ coefficientNormSq coefficients :=
    FiniteSum.Fin.sumFin_zero.symm.trans_le
    (Order.Positivity.sumFin_mono (fun _ : Fin genus => (0 : Coordinate)) _ (fun row =>
      normSq_nonneg (coefficients row)))
  exact (PathData.total_bound path).trans (Arithmetic.mul_le_mul_of_nonneg_right_direct budget.total_paid
    nonnegative)

end BasisIntervalChartBudget
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartBudget

end
