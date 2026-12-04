module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Curvature.Period
public import Purelib.Geometry.Plane.Metric.Curvature.Density.Period.Chart
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Observation
import Purelib.Data.Rat.List.Minimum
import Purelib.Data.List.Map
import Purelib.Data.Nat.Order
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Approximation.Rational.Geometric.Search

/-! # Signed curvature payment at the original graph-chart tags -/

public section

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.PeriodGreenSlice

open Purelib.Geometry.Plane.Metric
open Curvature.Expressions
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Integration.Partition renaming Interval → AuxiliaryInterval
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Approximation.Rational.Budget.Weighted
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_antitone)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Polynomial.Multivariate (Sparse)

variable {strip : GraphStrip} {cuts : List Rational}
variable {metric : Field} {partials : Field.Expressions metric} {connection : Connection.Expressions metric partials}
variable {slabs : Slabs strip cuts} {cell : slabs.Cell}
variable {expressions : RationalMap.Expressions strip.forward} {original : Curvature.Expressions connection}
variable {auxiliary : AuxiliaryInterval}

/-- The original spatial error scale used by this auxiliary slice's rational Green program. -/
private def sourceScale (slice : PeriodGreenSlice cell expressions original auxiliary) : Rational :=
  Family.reciprocalCurlScale (reciprocalData strip
    (rationalPullback expressions (Density.periodConnection original auxiliary.start)) slice.lower)

/-- The actual two-form polynomial at the original stage of a period Green slice. -/
private def sourceModel (slice : PeriodGreenSlice cell expressions original auxiliary) (stage : Nat) :
    Sparse Rational 2 :=
  let pulled := rationalPullback expressions (Density.periodConnection original auxiliary.start)
  let data := reciprocalData strip pulled slice.lower
  Sparse.sub (Sparse.derivative 0 (reciprocalTables pulled data 1 stage))
    (Sparse.derivative 1 (reciprocalTables pulled data 0 stage))

/-- Select a sufficiently late reciprocal model stage for the original slice and radius. -/
def requestDepth (slice : PeriodGreenSlice cell expressions original auxiliary) (radius : Rational) : Nat :=
  Family.Integrates.requestDepth (sourceScale slice) radius

/-- Determine the spatial mesh tolerance for this original curvature slice's requested error. -/
def meshTolerance (slice : PeriodGreenSlice cell expressions original auxiliary) (radius : Rational) : Rational :=
  Family.Integrates.requestTolerance (slabs.stripAt cell).box
    (sourceModel slice (requestDepth slice radius)) radius

/-- Every positive slice request selects a strictly positive spatial mesh tolerance. -/
theorem meshTolerance_pos (slice : PeriodGreenSlice cell expressions original auxiliary)
    {radius : Rational} (positive : 0 < radius) : 0 < slice.meshTolerance radius := by
  have requestPositive : 0 < Family.Integrates.requestBudget radius := by
    change 0 < radius ^ 2 / 80
    exact Fraction.Order.Field.div_pos_direct (Arithmetic.exact_rational_sq_pos positive.ne')
      (by decide +kernel : (0 : Rational) < 80)
  let box := (slabs.stripAt cell).box
  let model := sourceModel slice (requestDepth slice radius)
  exact allowance_positive requestPositive
    (Sparse.Bounds.nonnegative model box.coordinateSqBound box.coordinateSqBound_nonneg).2

/-- A common sufficiently fine spatial mesh reads this slice's original area source within the original sample budget.

The model residual and finite tag variation use the same slice as the
retained signed Green output, including the chart's signed Jacobian. -/
theorem mesh_reading_error (slice : PeriodGreenSlice cell expressions original auxiliary)
    (regular : strip.Regular) (saved : MetricAdmission strip metric) (radius : Rational) (positive : 0 < radius)
    (mesh : Mesh (slabs.stripAt cell).box) (fine : mesh.Fine (slice.meshTolerance radius))
    (stage : Nat) (later : requestDepth slice radius ≤ stage) :
    let forms := Density.periodConnection original auxiliary.start
    let program := rationalCurvaturePrograms slabs expressions forms slice.lower slice.floors cell
    let source (tag : Canonical) :=
      (Density.periodExterior original auxiliary.start).eval (environment (strip.forward.eval ⟨tag.re, tag.im⟩)) *
        expressions.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))
    normSq (program.approximation.sample stage - (⟨mesh.reading source, 0⟩ : Canonical)) ≤
      (radius * Purelib.Geometry.Rational.Box.Content.boxContent (slabs.stripAt cell).box) ^ 2 :=
  (slice.mapped_integrates regular saved).request_fine_later_sample_error_sq_le radius positive stage later mesh fine

/-- A squared Gaussian budget bounds the absolute difference of the same real coordinates. -/
private theorem abs_real_error {first last : Canonical} {radius : Rational} (nonnegative : 0 ≤ radius)
    (paid : normSq (first - last) ≤ radius ^ 2) : Fraction.abs (first.re - last.re) ≤ radius := by
  change (first.re - last.re) ^ 2 + (first.im - last.im) ^ 2 ≤ _ at paid
  have square := (Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.sq_nonneg_direct
    (first.im - last.im))).trans paid
  rw [show (first.re - last.re) ^ 2 + 0 = (first.re - last.re) ^ 2 by ring1] at square
  have signed := Bounds.Square.signed_bounds_of_sq_le_sq nonnegative square
  change max (first.re - last.re) (-(first.re - last.re)) ≤ _
  exact Basic.max_le signed.2 ((Arithmetic.neg_le_neg_direct signed.1).trans_eq (by ring1))

/-- The real reading of one original slice's spatial area program at its supplied stage. -/
def areaSample (slice : PeriodGreenSlice cell expressions original auxiliary) (stage : Nat) : Rational :=
  let forms := Density.periodConnection original auxiliary.start
  let program := rationalCurvaturePrograms slabs expressions forms slice.lower slice.floors cell
  (program.approximation.sample stage).re

/-- The actual source sampled by a slice's spatial Green program. -/
def mappedExterior (_slice : PeriodGreenSlice cell expressions original auxiliary) (tag : Canonical) : Rational :=
  Density.Period.exteriorPullback expressions original auxiliary.start tag

/-- A fine mesh pays the real area discrepancy of the same original slice program. -/
theorem areaSample_error (slice : PeriodGreenSlice cell expressions original auxiliary)
    (regular : strip.Regular) (saved : MetricAdmission strip metric) (radius : Rational) (positive : 0 < radius)
    (mesh : Mesh (slabs.stripAt cell).box) (fine : mesh.Fine (slice.meshTolerance radius))
    (stage : Nat) (later : requestDepth slice radius ≤ stage) :
    Fraction.abs (slice.areaSample stage - mesh.reading slice.mappedExterior) ≤
      radius * Purelib.Geometry.Rational.Box.Content.boxContent (slabs.stripAt cell).box := by
  let program := rationalCurvaturePrograms slabs expressions (Density.periodConnection original auxiliary.start)
    slice.lower slice.floors cell
  let first := program.approximation.sample stage
  let last : Canonical := ⟨mesh.reading slice.mappedExterior, 0⟩
  have paid := slice.mesh_reading_error regular saved radius positive mesh fine stage later
  change normSq (first - last) ≤ _ at paid
  have contentNonnegative := Purelib.Geometry.Rational.Box.Content.boxContent_nonneg (slabs.stripAt cell).box
  change Fraction.abs (first.re - last.re) ≤ _
  exact abs_real_error (first := first) (last := last)
    (Arithmetic.mul_nonneg_direct positive.le contentNonnegative) paid

/-- The same-stage Green scale of this original slice and its retained side admissions. -/
private def sideScale (slice : PeriodGreenSlice cell expressions original auxiliary) : Rational :=
  rationalFormSideScale slabs expressions (Density.periodConnection original auxiliary.start) slice.lower cell
    slice.sides

/-- Select a stage paying the same-stage Green error of this actual source and its retained sides. -/
def sideStage (slice : PeriodGreenSlice cell expressions original auxiliary) (radius : Rational) : Nat :=
  firstQuarterBelow (sideScale slice) 0 (radius ^ 2)

/-- The signed real side reading of the original four side sources at a displayed stage. -/
def sideSample (slice : PeriodGreenSlice cell expressions original auxiliary) (stage : Nat) : Rational :=
  ((RefinementProgram.geometricSum (Family.sidePrograms slice.sides)).sample stage).re

/-- The signed side sample reads the real original stage models in boundary order. -/
theorem sideSample_eq_fold (slice : PeriodGreenSlice cell expressions original auxiliary) (stage : Nat) :
    slice.sideSample stage = ([0, 1, 2, 3].map fun side : Fin 4 =>
      ((slice.sides.get side).model stage).integralSample.re).sum := by
  change ((RefinementProgram.geometricSum (Family.sidePrograms slice.sides)).sample stage).re = _
  rw [RefinementProgram.geometricSum_sample]
  change (((slice.sides.get 0).model stage).integralSample +
    (((slice.sides.get 1).model stage).integralSample +
      (((slice.sides.get 2).model stage).integralSample + (((slice.sides.get 3).model stage).integralSample +
        0)))).re = _
  rfl

/-- The chosen stage pays the real original area and oriented side sample discrepancy. -/
theorem areaSample_sub_sideSample_le (slice : PeriodGreenSlice cell expressions original auxiliary)
    (radius : Rational) (positive : 0 < radius) (stage : Nat) (later : slice.sideStage radius ≤ stage) :
    Fraction.abs (slice.areaSample stage - slice.sideSample stage) ≤ radius := by
  let forms := Density.periodConnection original auxiliary.start
  have nonnegative := rationalFormSideScale_nonnegative slabs expressions forms slice.lower slice.floors cell
    slice.sides
  have radiusPositive := Arithmetic.exact_rational_sq_pos positive.ne'
  have accurate := firstQuarterBelow_accurate (sideScale slice) nonnegative 0 _ radiusPositive
  have target := (quarterRadius_antitone nonnegative later).trans accurate.le
  have actual := rationalForm_side_sample_error slabs expressions forms slice.lower slice.floors cell slice.sides
    slice.side_admits stage
  let program := rationalCurvaturePrograms slabs expressions forms slice.lower slice.floors cell
  let first := program.approximation.sample stage
  let last := (RefinementProgram.geometricSum (Family.sidePrograms slice.sides)).sample stage
  change normSq (first - last) ≤ _ at actual
  change Fraction.abs (first.re - last.re) ≤ _
  exact abs_real_error (first := first) (last := last) positive.le (actual.trans target)

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.PeriodGreenSlice

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.PeriodGreen

open Purelib.Geometry.Plane.Metric
open Curvature.Expressions
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Integration.Partition renaming Interval → AuxiliaryInterval
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open QuarterPeriod (Quadrature)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Data.Gaussian.Basic (Canonical)

variable {strip : GraphStrip}
variable {metric : Field} {partials : Field.Expressions metric} {connection : Connection.Expressions metric partials}

variable {cuts : List Rational} {slabs : Slabs strip cuts} {cell : slabs.Cell}
variable {expressions : RationalMap.Expressions strip.forward} {original : Curvature.Expressions connection}
variable {grid : Quadrature}

open Purelib.Data.List
open Purelib.Data.Rat.List.Minimum

/-- Select a spatial tolerance that pays every original Green row of the same auxiliary grid. -/
def meshTolerance (bank : PeriodGreen cell expressions original grid) (radius : Rational) : Rational :=
  positiveMinimum (bank.rows.map fun row => row.2.meshTolerance radius)

/-- The original finite row minimum is positive for any positive requested error. -/
theorem meshTolerance_pos (bank : PeriodGreen cell expressions original grid) {radius : Rational}
    (positive : 0 < radius) : 0 < bank.meshTolerance radius := by
  apply positiveMinimum_pos
  intro value member
  obtain ⟨row, _, same⟩ := Map.mem_map.mp member
  rw [← same]
  exact row.2.meshTolerance_pos positive

/-- The same bank-wide spatial tolerance is bounded by each original row's requested tolerance. -/
theorem meshTolerance_le (bank : PeriodGreen cell expressions original grid) (radius : Rational)
    (row : (auxiliary : AuxiliaryInterval) × PeriodGreenSlice cell expressions original auxiliary)
    (member : row ∈ bank.rows) :
    bank.meshTolerance radius ≤ row.2.meshTolerance radius :=
  positiveMinimum_le_of_mem (Map.mem_map_of_mem member)

/-- Select one stage that pays all originally retained auxiliary area models. -/
def areaStage (bank : PeriodGreen cell expressions original grid) (radius : Rational) : Nat :=
  (bank.rows.map fun row => row.2.requestDepth radius).foldr Nat.max 0

/-- Every displayed member is bounded by the original natural maximum fold. -/
private theorem le_nat_fold_max_of_mem {value : Nat} : ∀ values : List Nat, value ∈ values →
    value ≤ values.foldr Nat.max 0
  | [], member => nomatch member
  | head :: tail, member => by
      cases member with
      | head => exact Data.Nat.Order.le_max_left _ _
      | tail _ member =>
          exact Nat.le_trans (le_nat_fold_max_of_mem tail member) (Data.Nat.Order.le_max_right _ _)

/-- Every original row's selected reciprocal stage is reached by the shared stage. -/
theorem requestDepth_le_areaStage (bank : PeriodGreen cell expressions original grid) (radius : Rational)
    (row : (auxiliary : AuxiliaryInterval) × PeriodGreenSlice cell expressions original auxiliary)
    (member : row ∈ bank.rows) :
    row.2.requestDepth radius ≤ bank.areaStage radius :=
  le_nat_fold_max_of_mem _ (Map.mem_map_of_mem member)

/-- Sum the actual spatial area samples at the same original stage and auxiliary weights. -/
def areaSample (bank : PeriodGreen cell expressions original grid) (stage : Nat) : Rational :=
  (bank.rows.map fun row => row.1.signedLength * row.2.areaSample stage).sum

/-- The shared spatial mesh reads every signed exterior slice through its original auxiliary weights. -/
def exteriorReading (bank : PeriodGreen cell expressions original grid) (mesh : Mesh (slabs.stripAt cell).box) :
    Rational :=
  (bank.rows.map fun row => row.1.signedLength * mesh.reading row.2.mappedExterior).sum

/-- Sum local raw errors while retaining their nonnegative original weights. -/
private theorem fold_error_le {α : Type u} (weight first last : α → Rational) (error : Rational) :
    ∀ entries : List α, (∀ entry ∈ entries, 0 ≤ weight entry) →
      (∀ entry ∈ entries, Fraction.abs (first entry - last entry) ≤ error) →
      Fraction.abs ((entries.map fun entry => weight entry * first entry).sum -
        (entries.map fun entry => weight entry * last entry).sum) ≤
        (entries.map weight).sum * error
  | [], _, _ => by
      change Fraction.abs ((0 : Rational) - 0) ≤ 0 * error
      rw [show (0 : Rational) - 0 = 0 by decide, Fraction.Field.zero_mul_direct,
        abs_of_nonnegative (Basic.le_refl 0)]
  | head :: tail, positive, close => by
      let left := (tail.map fun entry => weight entry * first entry).sum
      let right := (tail.map fun entry => weight entry * last entry).sum
      have headError := Arithmetic.mul_le_mul_of_nonneg_left_direct (close head (List.Mem.head _))
        (positive head (List.Mem.head _))
      have tailError := fold_error_le weight first last error tail
        (fun entry member => positive entry (List.Mem.tail _ member))
        (fun entry member => close entry (List.Mem.tail _ member))
      change Fraction.abs ((weight head * first head + left) - (weight head * last head + right)) ≤
        (weight head + (tail.map weight).sum) * error
      rw [show weight head * first head + left - (weight head * last head + right) =
        weight head * (first head - last head) + (left - right) by ring1]
      refine (abs_add_le_direct _ _).trans ?_
      rw [abs_mul_direct, abs_of_nonnegative (positive head (List.Mem.head _))]
      exact (Arithmetic.add_le_add_direct headError tailError).trans_eq (by ring1)

/-- Select a stage paying both native area reading and oriented spatial Green comparison. -/
def sampleStage (bank : PeriodGreen cell expressions original grid) (radius : Rational) : Nat :=
  max (bank.areaStage radius) ((bank.rows.map fun row => row.2.sideStage radius).foldr Nat.max 0)

/-- Read the original real side samples with the same ordered auxiliary weights. -/
def sideSample (bank : PeriodGreen cell expressions original grid) (stage : Nat) : Rational :=
  (bank.rows.map fun row => row.1.signedLength * row.2.sideSample stage).sum

/-- The real side sample is the ordered sum of the same retained auxiliary rows. -/
theorem sideSample_eq_weightedRows (bank : PeriodGreen cell expressions original grid) (stage : Nat) :
    bank.sideSample stage = (bank.rows.map fun row => row.1.signedLength * row.2.sideSample stage).sum := (rfl)

/-- The actual ordered auxiliary interval weights sum to their original unit span. -/
private theorem weight_sum {α : Type u} (rows : List α) (time : α → AuxiliaryInterval) :
    (rows.map fun row => (time row).signedLength).sum = AuxiliaryInterval.lengthSum (rows.map time) := by
  induction rows with
  | nil => rfl
  | cons row tail ih => exact congrArg (fun sum => (time row).signedLength + sum) ih

/-- The auxiliary widths in the same original spatial Green bank sum to one. -/
private theorem positive_mass (bank : PeriodGreen cell expressions original grid) :
    (∀ row ∈ bank.rows, 0 ≤ row.1.signedLength) ∧
      (bank.rows.map fun row => row.1.signedLength).sum = 1 := by
  constructor
  · intro row member
    have belongs := Map.mem_map_of_mem (f := Sigma.fst) member
    rw [bank.rows_eq] at belongs
    exact Arithmetic.sub_nonneg_direct (grid.ordered row.1 belongs)
  · calc
      _ = AuxiliaryInterval.lengthSum (bank.rows.map Sigma.fst) :=
        weight_sum bank.rows (fun row => row.1)
      _ = AuxiliaryInterval.lengthSum grid.cells := congrArg AuxiliaryInterval.lengthSum bank.rows_eq
      _ = _ := grid.chain.lengthSum.trans (by decide +kernel)

/-- Keep the original auxiliary weights while comparing two readings of the same retained rows. -/
theorem weightedRows_error_le (bank : PeriodGreen cell expressions original grid)
    (first last : (row : (auxiliary : AuxiliaryInterval) ×
      PeriodGreenSlice cell expressions original auxiliary) → Rational)
    {error : Rational}
    (localPaid : ∀ row ∈ bank.rows, Fraction.abs (first row - last row) ≤ error) :
    Fraction.abs ((bank.rows.map fun row => row.1.signedLength * first row).sum -
      (bank.rows.map fun row => row.1.signedLength * last row).sum) ≤ error := by
  have mass := positive_mass bank
  have paid := fold_error_le (fun row => row.1.signedLength) first last error bank.rows mass.1 localPaid
  rw [mass.2, Fraction.Field.one_mul] at paid
  exact paid

/-- The bank's real area sample is close to the actual weighted exterior readings on the chosen fine mesh.

The maximum selects the actual common stage of the retained programs.
The minimum tolerance pays the same original mesh in every row. The
auxiliary weights sum to the original unit span. -/
theorem areaSample_sub_exteriorReading_le (bank : PeriodGreen cell expressions original grid)
    (regular : strip.Regular) (admitted : MetricAdmission strip metric) (radius : Rational) (positive : 0 < radius)
    (mesh : Mesh (slabs.stripAt cell).box) (fine : mesh.Fine (bank.meshTolerance radius))
    (stage : Nat) (later : bank.sampleStage radius ≤ stage) :
    Fraction.abs (bank.areaSample stage - bank.exteriorReading mesh) ≤
      radius * Box.Content.boxContent (slabs.stripAt cell).box := by
  let Row := (auxiliary : AuxiliaryInterval) × PeriodGreenSlice cell expressions original auxiliary
  let weight := fun row : Row => row.1.signedLength
  let error := radius * Box.Content.boxContent (slabs.stripAt cell).box
  let first := fun row : Row => row.2.areaSample stage
  let last := fun row : Row => mesh.reading row.2.mappedExterior
  have mass := positive_mass bank
  have paid := fold_error_le weight first last error bank.rows mass.1
    (fun (row : Row) member => row.2.areaSample_error regular admitted radius positive mesh
      (Mesh.Fine.mono mesh fine (bank.meshTolerance_le radius row member)) stage
      (Nat.le_trans (bank.requestDepth_le_areaStage radius row member)
        (Nat.le_trans (Data.Nat.Order.le_max_left _ _) later)))
  change _ ≤ (bank.rows.map fun row => row.1.signedLength).sum * error at paid
  rw [mass.2, Fraction.Field.one_mul] at paid
  exact paid

/-- The same-stage signed area and side sums satisfy Green's bound over the original auxiliary period grid. -/
theorem areaSample_sub_sideSample_le (bank : PeriodGreen cell expressions original grid) (radius : Rational)
    (positive : 0 < radius) (stage : Nat) (later : bank.sampleStage radius ≤ stage) :
    Fraction.abs (bank.areaSample stage - bank.sideSample stage) ≤ radius := by
  let Row := (auxiliary : AuxiliaryInterval) × PeriodGreenSlice cell expressions original auxiliary
  let weight := fun row : Row => row.1.signedLength
  let first := fun row : Row => row.2.areaSample stage
  let last := fun row : Row => row.2.sideSample stage
  have mass := positive_mass bank
  have ordered (row : Row) (member : row ∈ bank.rows) : row.2.sideStage radius ≤ stage := by
    have belongs := Map.mem_map_of_mem (f := fun value : Row => value.2.sideStage radius) member
    exact Nat.le_trans (le_nat_fold_max_of_mem _ belongs) (Nat.le_trans (Data.Nat.Order.le_max_right _ _) later)
  have paid := fold_error_le weight first last radius bank.rows mass.1
    (fun (row : Row) member => row.2.areaSample_sub_sideSample_le radius positive stage (ordered row member))
  change _ ≤ (bank.rows.map fun row => row.1.signedLength).sum * radius at paid
  rw [mass.2, Fraction.Field.one_mul] at paid
  exact paid

/-- Interchange the exact original auxiliary fold and spatial mesh for the mapped exterior.

The bank supplies the actual auxiliary tagged rows in original order.
Each row reads the same original chart and pointwise exterior. The
signed spatial Jacobian is independent of auxiliary time. -/
theorem exteriorReading_eq_mapped (bank : PeriodGreen cell expressions original grid)
    (mesh : Mesh (slabs.stripAt cell).box) :
    bank.exteriorReading mesh = mesh.reading (fun tag =>
      Density.Period.exteriorAt original grid (strip.forward.eval ⟨tag.re, tag.im⟩) *
        expressions.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))) := by
  let physical (tag : Canonical) := strip.forward.eval ⟨tag.re, tag.im⟩
  let jacobian (tag : Canonical) := expressions.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))
  let integrand (time : Rational) (tag : Canonical) :=
    (Density.periodExterior original time).eval (environment (physical tag)) * jacobian tag
  let Row := (auxiliary : AuxiliaryInterval) × PeriodGreenSlice cell expressions original auxiliary
  have tagFold (rows : List Row) :
      (rows.map fun row => row.1.signedLength * mesh.reading row.2.mappedExterior).sum =
        AuxiliaryInterval.taggedReading (rows.map Sigma.fst) (fun time => mesh.reading (integrand time)) := by
    induction rows with
    | nil => rfl
    | cons row tail ih =>
        change row.1.signedLength * mesh.reading (integrand row.1.start) + _ =
          row.1.signedLength * mesh.reading (integrand row.1.start) + _
        exact congrArg (fun tailTotal => row.1.signedLength * mesh.reading (integrand row.1.start) + tailTotal) ih
  change (bank.rows.map fun row => row.1.signedLength * mesh.reading row.2.mappedExterior).sum = _
  rw [tagFold bank.rows, bank.rows_eq]
  exact Density.Period.exteriorReading_eq mesh expressions original grid

/-- The actual original Gaussian area mesh and selected side samples satisfy a paid signed Green comparison.

The reciprocal Green residual, spatial mesh error, and auxiliary-period
exterior defect each pay the actual observations selected by the same
quarter-period bank. -/
theorem signed_area_sub_side_le (bank : PeriodGreen cell expressions original grid)
    (regular : strip.Regular) (saved : MetricAdmission strip metric) (radius : Rational) (positive : 0 < radius)
    (mesh : Mesh (slabs.stripAt cell).box) (fine : mesh.Fine (bank.meshTolerance radius))
    (stage : Nat) (later : bank.sampleStage radius ≤ stage)
    {lower upper magnitude : Rational} (parameterPositive : 0 < lower) (unit : lower ≤ 1)
    (imageMem : ∀ tag : Canonical, (slabs.stripAt cell).box.Contains tag →
      strip.Contains (strip.forward.eval ⟨tag.re, tag.im⟩))
    (determinantBounds : ∀ tag : Canonical, (slabs.stripAt cell).box.Contains tag →
      lower ≤ connection.determinant.eval (environment (strip.forward.eval ⟨tag.re, tag.im⟩)) ∧
      connection.determinant.eval (environment (strip.forward.eval ⟨tag.re, tag.im⟩)) ≤ upper)
    (scale : ∀ (tag : Canonical) (inside : (slabs.stripAt cell).box.Contains tag),
      Fraction.abs (Density.periodExteriorDefectScale (Curvature.Values.ofExpressions connection _
        (saved.admitted _ (imageMem tag inside))).differential) *
        Fraction.abs (expressions.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))) ≤ magnitude) :
    let area := mesh.reading (fun tag =>
      Density.Period.areaAt original grid (strip.forward.eval ⟨tag.re, tag.im⟩) *
        expressions.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational)))
    let content := Box.Content.boxContent (slabs.stripAt cell).box
    let error := (1 / 2 : Rational) ^ grid.depth * ((lower / 2)⁻¹ ^ 2 * (5 + 3 * upper)) * magnitude
    Fraction.abs (area - bank.sideSample stage) ≤ content * error + radius * content + radius := by
  let area := mesh.reading (fun tag =>
    Density.Period.areaAt original grid (strip.forward.eval ⟨tag.re, tag.im⟩) *
      expressions.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational)))
  let exterior := bank.exteriorReading mesh
  let sample := bank.areaSample stage
  let sides := bank.sideSample stage
  have defect := Density.Period.mapped_reading_sub_le original grid expressions mesh (fun tag inside =>
    saved.admitted _ (imageMem tag inside)) parameterPositive unit determinantBounds scale
  let content := Box.Content.boxContent (slabs.stripAt cell).box
  let error := (1 / 2 : Rational) ^ grid.depth * ((lower / 2)⁻¹ ^ 2 * (5 + 3 * upper)) * magnitude
  have defectBound : Fraction.abs (area - exterior) ≤ content * error := by
    rw [abs_sub_comm_direct]
    change Fraction.abs (bank.exteriorReading mesh - mesh.reading (fun tag =>
      Density.Period.areaAt original grid (strip.forward.eval ⟨tag.re, tag.im⟩) *
        expressions.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational)))) ≤ content * error
    rw [bank.exteriorReading_eq_mapped mesh]
    exact defect
  have spatial := bank.areaSample_sub_exteriorReading_le regular saved radius positive mesh fine stage later
  have green := bank.areaSample_sub_sideSample_le radius positive stage later
  change Fraction.abs (area - sides) ≤ _
  rw [show area - sides = (area - exterior) + (exterior - sample) + (sample - sides) by ring1]
  refine (abs_add_le_direct _ _).trans ?_
  have reverseSpatial : Fraction.abs (exterior - sample) ≤ radius * content :=
    (abs_sub_comm_direct exterior sample).trans_le spatial
  have inner := (abs_add_le_direct (area - exterior) (exterior - sample)).trans
    (Arithmetic.add_le_add_direct defectBound reverseSpatial)
  exact Arithmetic.add_le_add_direct inner green

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.PeriodGreen
