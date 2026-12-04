module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Curvature.Period.Observation
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Geodesic
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source.Variation
import Purelib.Integration.Program.Gaussian.Admission.Tagged
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.List.Maximum
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.List.Map
import Purelib.Data.Nat.Order
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.List.Rat.Linear
import Purelib.Tactic.Ring

/-! # Signed period-weighted connection readings on original side clocks -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Geometry.Plane.Metric
open Curvature.Expressions
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Partition renaming Interval → AuxiliaryInterval
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open QuarterPeriod (Quadrature span)
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Data.Rat.List.Maximum
open Purelib.Data.List
open Purelib.Data.List.Rat.Linear
open Purelib.Data.Gaussian.Basic (Canonical)

variable {strip : GraphStrip} {cuts : List Rational} {slabs : Slabs strip cuts} {cell : slabs.Cell}
variable {metric : Field} {partials : Field.Expressions metric} {connection : Connection.Expressions metric partials}
variable {expressions : RationalMap.Expressions strip.forward} {original : Curvature.Expressions connection}
variable {auxiliary : AuxiliaryInterval} {grid : Quadrature}

/-- The four original sides in positive boundary order. -/
private def sideIndices : List (Fin 4) := [0, 1, 2, 3]

namespace PeriodGreenSlice

/-- The real coefficient of the actual signed pulled form on an original side. -/
private def sideCoefficient (_slice : PeriodGreenSlice cell expressions original auxiliary)
    (side : Fin 4) (time : Rational) : Rational :=
  (Box.sideCoefficient (slabs.stripAt cell).box
    (rationalPullback expressions (Density.periodConnection original auxiliary.start)) side time).re

/-- The same exact signed coefficient on an original side of a selected auxiliary tag. -/
private theorem sideCoefficient_eq (slice : PeriodGreenSlice cell expressions original auxiliary)
    (side : Fin 4) (time : Rational) :
    slice.sideCoefficient side time = (Box.sideCoefficient (slabs.stripAt cell).box
      (rationalPullback expressions (Density.periodConnection original auxiliary.start)) side time).re := rfl

/-- Bound all four original boundary coefficients using the same two pulled quotient secants. -/
private def sideSlopes (slice : PeriodGreenSlice cell expressions original auxiliary) :
    (side : Fin 4) → {slope : Rational // 0 ≤ slope ∧ ∀ first last, span.Contains first → span.Contains last →
      Fraction.abs (slice.sideCoefficient side first - slice.sideCoefficient side last) ≤
        slope * Fraction.abs (first - last)} := by
  let box := (slabs.stripAt cell).box
  let pulled := rationalPullback expressions (Density.periodConnection original auxiliary.start)
  let endpoints := slabs.interval_inside (slabs.intervals[cell.val]'cell.isLt) (List.getElem_mem cell.isLt)
  have refined : box.Refines strip.box := ⟨endpoints.1.1, endpoints.2.2, Basic.le_refl _, Basic.le_refl _⟩
  let bounds (coordinate : Fin 2) := Box.AbsoluteBounds.ofQuotient (pulled.get coordinate) box
    (slice.lower.get coordinate) (slice.floors coordinate).1
    (fun tag inside => (slice.floors coordinate).2 tag (refined.contains inside))
  let horizontal := bounds 0
  let vertical := bounds 1
  intro side
  let computed := Box.sideCoefficientLipschitz box pulled side horizontal vertical
  exact ⟨computed.val, computed.property.1, fun first last left right =>
    computed.property.2 first last left.1 left.2 right.1 right.2⟩

/-- Retain the actual four signed side readings on one original side clock. -/
private def taggedSides (slice : PeriodGreenSlice cell expressions original auxiliary) (clock : Quadrature) :
    Rational :=
  (sideIndices.map fun side => AuxiliaryInterval.taggedReading clock.cells (slice.sideCoefficient side)).sum

/-- Read the real model sample of an original side program without changing its owner. -/
private def sideModelSample (slice : PeriodGreenSlice cell expressions original auxiliary)
    (stage : Nat) (side : Fin 4) : Rational :=
  ((slice.sides.get side).model stage).integralSample.re

/-- The original admitted side program agrees with its actual signed reading to the paid finite bounds. -/
private theorem sideModelSample_sub_tagged_le (slice : PeriodGreenSlice cell expressions original auxiliary)
    (side : Fin 4) (clock : Quadrature) (stage : Nat) {radius : Rational} (nonnegative : 0 ≤ radius)
    (modelPaid : quarterRadius (slice.sides.get side).errorScale stage ≤ radius ^ 2)
    (clockPaid : (slice.sideSlopes side).val * (1 / 2 : Rational) ^ clock.depth ≤ radius) :
    Fraction.abs (slice.sideModelSample stage side -
      AuxiliaryInterval.taggedReading clock.cells (slice.sideCoefficient side)) ≤ 4 * radius := by
  have admitted := (slice.side_admits side).congr
    (second := fun time => (⟨slice.sideCoefficient side time, 0⟩ : Canonical))
    (fun time _ _ => by
      rw [slice.sideCoefficient_eq, Box.sideCoefficient_value])
  rw [clock.cells_eq]
  have actual := admitted.dyadic_tagged_sample_re_sub_le stage span ⟨rfl, rfl⟩ clock.depth nonnegative
    (slice.sideSlopes side).property.1 modelPaid (slice.sideSlopes side).property.2
  apply actual.trans
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct (Basic.le_refl _) clockPaid) (by decide +kernel)).trans_eq (by ring1)

/-- A common stage and clock pay the complete four-side discrepancy of this original auxiliary row. -/
private theorem sideSample_sub_tagged_le (slice : PeriodGreenSlice cell expressions original auxiliary)
    (clock : Quadrature) (stage : Nat) {radius : Rational} (nonnegative : 0 ≤ radius)
    (modelPaid : ∀ side ∈ sideIndices, quarterRadius (slice.sides.get side).errorScale stage ≤ radius ^ 2)
    (clockPaid : ∀ side ∈ sideIndices, (slice.sideSlopes side).val * (1 / 2 : Rational) ^ clock.depth ≤ radius) :
    Fraction.abs (slice.sideSample stage - slice.taggedSides clock) ≤ 16 * radius := by
  let tagged (side : Fin 4) := AuxiliaryInterval.taggedReading clock.cells (slice.sideCoefficient side)
  let sampled (side : Fin 4) := slice.sideModelSample stage side
  have each (side : Fin 4) (member : side ∈ sideIndices) :
      Fraction.abs (sampled side - tagged side) ≤ 4 * radius :=
    slice.sideModelSample_sub_tagged_le side clock stage nonnegative (modelPaid side member) (clockPaid side member)
  rw [sideSample_eq_fold]
  change Fraction.abs ((sampled 0 + (sampled 1 + (sampled 2 + (sampled 3 + 0)))) -
    (tagged 0 + (tagged 1 + (tagged 2 + (tagged 3 + 0))))) ≤ _
  rw [show (sampled 0 + (sampled 1 + (sampled 2 + (sampled 3 + 0)))) -
      (tagged 0 + (tagged 1 + (tagged 2 + (tagged 3 + 0)))) =
    (sampled 0 - tagged 0 + (sampled 1 - tagged 1)) +
      (sampled 2 - tagged 2 + (sampled 3 - tagged 3)) by ring1]
  have firstPair := (abs_add_le_direct _ _).trans
    (Arithmetic.add_le_add_direct (each 0 (.head _)) (each 1 (.tail _ (.head _))))
  have lastPair := (abs_add_le_direct _ _).trans
    (Arithmetic.add_le_add_direct (each 2 (.tail _ (.tail _ (.head _))))
      (each 3 (.tail _ (.tail _ (.tail _ (.head _))))))
  exact ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct firstPair lastPair)).trans_eq (by ring1)

end PeriodGreenSlice

namespace PeriodGreen

/-- The actual period-weighted real boundary readings folded by original auxiliary occurrence. -/
public def taggedSides (bank : PeriodGreen cell expressions original grid) (clock : Quadrature) : Rational :=
  (bank.rows.map fun row => row.1.signedLength * row.2.taggedSides clock).sum

/-- A simultaneous upper bound for the original side allowances in one auxiliary row. -/
private def rowAllowance (row : (auxiliary : AuxiliaryInterval) ×
    PeriodGreenSlice cell expressions original auxiliary) : Rational :=
  nonnegativeMaximum (sideIndices.map fun side => (row.2.sides.get side).errorScale)

/-- A simultaneous upper bound for the original side slopes in one auxiliary row. -/
private def rowSlope (row : (auxiliary : AuxiliaryInterval) ×
    PeriodGreenSlice cell expressions original auxiliary) : Rational :=
  let slopes := row.2.sideSlopes
  nonnegativeMaximum (sideIndices.map fun side => (slopes side).val)

/-- A common allowance scale for all retained auxiliary rows and directed sides. -/
private def allowance (bank : PeriodGreen cell expressions original grid) : Rational :=
  nonnegativeMaximum (bank.rows.map rowAllowance)

/-- A common directional variation bound for the same boundary and auxiliary tags. -/
private def slope (bank : PeriodGreen cell expressions original grid) : Rational :=
  nonnegativeMaximum (bank.rows.map rowSlope)

/-- Choose a stage paying the original side models and the spatial Green comparison simultaneously. -/
public def boundaryStage (bank : PeriodGreen cell expressions original grid) (radius : Rational) : Nat :=
  max (bank.sampleStage radius) (firstQuarterBelow bank.allowance 0 ((radius / 16) ^ 2))

/-- The boundary stage pays the simultaneous original area and side comparison at the same radius. -/
public theorem sampleStage_le_boundaryStage (bank : PeriodGreen cell expressions original grid) (radius : Rational) :
    bank.sampleStage radius ≤ bank.boundaryStage radius := Data.Nat.Order.le_max_left _ _

/-- Choose the finite side-clock depth from the actual retained side coefficient bounds. -/
public def clockDepth (bank : PeriodGreen cell expressions original grid) (radius : Rational) : Nat :=
  firstQuarterBelow (bank.slope ^ 2) 0 ((radius / 16) ^ 2)

/-- Original side samples and finite tagged side sums agree at every paid stage and clock depth. -/
public theorem sideSample_sub_taggedSides_le (bank : PeriodGreen cell expressions original grid)
    (radius : Rational) (positive : 0 < radius) (clock : Quadrature) (stage : Nat)
    (later : bank.boundaryStage radius ≤ stage) (finer : bank.clockDepth radius ≤ clock.depth) :
    Fraction.abs (bank.sideSample stage - bank.taggedSides clock) ≤ radius := by
  let piece := radius / 16
  have piecePositive : 0 < piece := Fraction.Order.Field.div_pos_direct positive (by decide +kernel)
  have modelNonnegative : 0 ≤ bank.allowance := nonnegativeMaximum_nonneg _
  have pieceSquarePositive := Arithmetic.exact_rational_sq_pos piecePositive.ne'
  have modelPaid := (quarterRadius_antitone modelNonnegative ((Data.Nat.Order.le_max_right _ _).trans later)).trans
    (firstQuarterBelow_accurate bank.allowance modelNonnegative 0 _ pieceSquarePositive).le
  have clockSquare := (quarterRadius_antitone (Arithmetic.sq_nonneg_direct bank.slope) finer).trans
    (firstQuarterBelow_accurate (bank.slope ^ 2) (Arithmetic.sq_nonneg_direct _) 0 _ pieceSquarePositive).le
  have halfPowerNonnegative : 0 ≤ (1 / 2 : Rational) ^ clock.depth :=
    Arithmetic.pow_nonneg_direct (by decide +kernel) _
  have clockPaid : bank.slope * (1 / 2 : Rational) ^ clock.depth ≤ piece := by
    apply Arithmetic.le_of_sq_le_sq_direct piecePositive.le
    rw [quarterRadius_eq_mul_pow] at clockSquare
    have powerSquare : ((1 / 2 : Rational) ^ clock.depth) ^ 2 = (1 / 4 : Rational) ^ clock.depth := by
      rw [← pow_mul, Nat.mul_comm clock.depth 2, pow_mul]
      rfl
    rw [Fraction.Field.mul_pow_direct, powerSquare]
    exact clockSquare
  have target : 16 * piece = radius := by
    rw [Fraction.Field.mul_comm]
    exact Fraction.Field.div_mul_cancel_of_ne radius 16 (by decide +kernel)
  rw [← target, bank.sideSample_eq_weightedRows]
  change Fraction.abs (_ - (bank.rows.map fun row => row.1.signedLength * row.2.taggedSides clock).sum) ≤ _
  exact bank.weightedRows_error_le (fun row => row.2.sideSample stage) (fun row => row.2.taggedSides clock)
    (fun row belongs => row.2.sideSample_sub_tagged_le clock stage piecePositive.le (fun side member => by
      have scale : (row.2.sides.get side).errorScale ≤ bank.allowance :=
        (le_nonnegativeMaximum_of_mem
          (Map.mem_map_of_mem (f := fun side => (row.2.sides.get side).errorScale)
            member)).trans (le_nonnegativeMaximum_of_mem (Map.mem_map_of_mem
              (f := rowAllowance) belongs))
      exact (quarterRadius_scale_mono scale stage).trans modelPaid)
      (fun side member => by
        have rate : (row.2.sideSlopes side).val ≤ bank.slope :=
          (le_nonnegativeMaximum_of_mem
            (Map.mem_map_of_mem (f := fun side => (row.2.sideSlopes side).val)
              member)).trans (le_nonnegativeMaximum_of_mem (Map.mem_map_of_mem
                (f := rowSlope) belongs))
        exact (Arithmetic.mul_le_mul_of_nonneg_right_direct rate halfPowerNonnegative).trans clockPaid))



/-- The side's original chart agrees pointwise with its actual pulled signed form. -/
public theorem pulledSide_eq {child : GraphStrip} {map : RationalMap} (mapOriginal : map = child.forward)
    (expressions : RationalMap.Expressions map) (regular : child.Regular) (side : Boundary.Index)
    (source : Boundary.Side child side) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (auxiliary : Rational)
    (defined : ∀ physical, child.Contains physical → metric.Admitted physical) :
    (Box.sideCoefficient child.box
      (RationalMap.pullbackForm expressions (RationalMap.composeForm map (Density.periodConnection original auxiliary)))
      side time).re =
      source.connectionCoefficient connection (fun parameter => QuarterPeriod.densityKernel parameter auxiliary)
        time := by
  cases mapOriginal
  let native := Boundary.parameter child side time
  let actual := child.forward.eval native
  let forms := Density.periodConnection original auxiliary
  have inside := Boundary.Side.image_mem (side := side) regular time lower upper
  rw [Boundary.Side.image_eval (side := side) regular time lower upper] at inside
  have admitted : metric.Admitted actual := defined actual inside
  have originalPoint : (⟨(source.curve.point time).re, (source.curve.point time).im⟩ : Point Rational) = actual := by
    have same := source.eval regular time lower upper
    exact Point.ext (congrArg Canonical.re same) (congrArg Canonical.im same)
  have originalForm := Box.sideCoefficient_pullback child.box side expressions forms
    (RationalMap.composeForm child.forward forms)
    (RationalMap.pullbackForm expressions (RationalMap.composeForm child.forward forms))
    (RationalMap.composeForm_original child.forward forms) rfl source.curve source.differential time native
    (Boundary.velocity child side) (Boundary.Side.map_defined (side := side) regular time lower upper)
    (Density.periodConnection_defined original auxiliary actual admitted)
    (Boundary.parameter_eq child side time) (Boundary.velocity_eq child side)
    (source.eval regular time lower upper) (source.tangent regular expressions time lower upper)
  have weighted := source.periodConnectionCoefficient_eq original auxiliary time (originalPoint ▸ admitted)
  exact (congrArg Canonical.re originalForm).symm.trans weighted.symm

/-- Every retained row reads the same physical signed connection at the original auxiliary tag. -/
private theorem taggedSide_eq_physical (slice : PeriodGreenSlice cell expressions original auxiliary)
    (regular : strip.Regular) (admitted : MetricAdmission strip metric) (clock : Quadrature)
    (side : Boundary.Index) (source : Boundary.Side (slabs.stripAt cell) side) :
    AuxiliaryInterval.taggedReading clock.cells (slice.sideCoefficient side) =
      AuxiliaryInterval.taggedReading clock.cells (source.connectionCoefficient connection
        (fun parameter => QuarterPeriod.densityKernel parameter auxiliary.start)) := by
  change (clock.cells.map (fun tag => tag.signedLength * slice.sideCoefficient side tag.start)).sum = _
  apply sum_congr
  intro tag belongs
  have inside := (clock.contained belongs).1
  rw [slice.sideCoefficient_eq]
  exact congrArg (tag.signedLength * ·)
    (pulledSide_eq (original := original) (slabs.forwardAt cell).symm expressions (slabs.regularAt regular cell)
      side source tag.start inside.1 inside.2 auxiliary.start
      (fun point member => admitted.admitted point (slabs.contains_parent cell member)))

/-- An original side's physical coefficient permits exact interchange of the side and auxiliary tag folds. -/
public theorem sideReading_eq_period (clock grid : Quadrature)
    {child : GraphStrip} {side : Boundary.Index} (source : Boundary.Side child side) :
    AuxiliaryInterval.taggedReading clock.cells (source.connectionCoefficient connection grid.density) =
      AuxiliaryInterval.taggedReading grid.cells (fun auxiliary => AuxiliaryInterval.taggedReading clock.cells
        (source.connectionCoefficient connection (fun parameter => QuarterPeriod.densityKernel parameter auxiliary))) :=
  let parameter := fun time =>
    (metric.formAt ⟨(source.curve.point time).re, (source.curve.point time).im⟩).determinant
  let coefficient := fun time =>
    (connection.along ⟨(source.curve.point time).re, (source.curve.point time).im⟩
        ⟨(source.differential.tangent time).re, (source.differential.tangent time).im⟩).c /
      (metric.formAt ⟨(source.curve.point time).re, (source.curve.point time).im⟩).matrix.a
  calc
    _ = AuxiliaryInterval.taggedReading clock.cells (fun time => coefficient time * grid.density (parameter time)) :=
      by
        apply sum_congr
        intro tag _
        exact congrArg (tag.signedLength * ·) (Fraction.Field.mul_comm _ _)
    _ = _ := (grid.weighted_side_reading_eq_period_fold clock.cells parameter coefficient).trans (by
      apply sum_congr
      intro tag _
      apply congrArg (tag.signedLength * ·)
      apply sum_congr
      intro sideTag _
      exact congrArg (sideTag.signedLength * ·) (Fraction.Field.mul_comm _ _))

/-- The retained auxiliary bank reads the original total signed connection on the same physical side clock.

The equality uses the same four original oriented sides, all original
auxiliary intervals in their original order, and the original side tags.
-/
public theorem taggedSides_eq_physical (bank : PeriodGreen cell expressions original grid)
    (regular : strip.Regular) (admitted : MetricAdmission strip metric) (clock : Quadrature)
    (sides : Boundary.Bank (slabs.stripAt cell)) :
    bank.taggedSides clock = (List.ofFn fun side : Boundary.Index => AuxiliaryInterval.taggedReading clock.cells
      ((sides.get side).connectionCoefficient connection grid.density)).sum := by
  let resolved (auxiliary : Rational) (side : Boundary.Index) := AuxiliaryInterval.taggedReading clock.cells
    ((sides.get side).connectionCoefficient connection
      (fun parameter => QuarterPeriod.densityKernel parameter auxiliary))
  let term (side : Boundary.Index) (tag : AuxiliaryInterval) := tag.signedLength * resolved tag.start side
  change (bank.rows.map (fun row => row.1.signedLength * row.2.taggedSides clock)).sum = _
  calc
    _ = (bank.rows.map fun row => (sideIndices.map (fun side => term side row.1)).sum).sum := by
      apply congrArg List.sum
      apply Map.map_congr_left
      intro row _
      rw [show row.1.signedLength * row.2.taggedSides clock =
          row.2.taggedSides clock * row.1.signedLength by ring1]
      change (sideIndices.map (fun side =>
        AuxiliaryInterval.taggedReading clock.cells (row.2.sideCoefficient side))).sum * row.1.signedLength = _
      rw [← sum_mul_right]
      apply sum_congr
      intro side _
      rw [taggedSide_eq_physical row.2 regular admitted clock side (sides.get side)]
      change resolved row.1.start side * row.1.signedLength = row.1.signedLength * resolved row.1.start side
      ring1
    _ = (grid.cells.map fun tag => (sideIndices.map (fun side => term side tag)).sum).sum := calc
      _ = ((bank.rows.map Sigma.fst).map fun tag => (sideIndices.map (fun side => term side tag)).sum).sum :=
        congrArg List.sum (Map.map_map
          (fun tag => (sideIndices.map (fun side => term side tag)).sum) Sigma.fst bank.rows).symm
      _ = _ := congrArg (fun tags => (tags.map fun tag => (sideIndices.map (fun side => term side tag)).sum).sum)
        bank.rows_eq
    _ = (sideIndices.map (fun side => (grid.cells.map (term side)).sum)).sum :=
      sum_swap term sideIndices grid.cells
    _ = _ := by
      let physical (side : Boundary.Index) := AuxiliaryInterval.taggedReading clock.cells
        ((sides.get side).connectionCoefficient connection grid.density)
      have indices : sideIndices = List.ofFn (fun side : Boundary.Index => side) := rfl
      have mapPhysical : sideIndices.map physical = List.ofFn physical :=
        (congrArg (List.map physical) indices).trans
          (OfFn.Basic.map_ofFn (function := fun side : Boundary.Index => side) (transform := physical))
      change _ = (List.ofFn physical).sum
      rw [← mapPhysical]
      apply sum_congr
      intro side _
      exact (sideReading_eq_period (connection := connection) clock grid (sides.get side)).symm

end PeriodGreen

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
