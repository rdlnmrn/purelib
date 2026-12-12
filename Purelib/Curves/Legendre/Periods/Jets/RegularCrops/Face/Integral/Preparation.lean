module

public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Face
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Approximation.Rational.Budget.Aggregate
public import Purelib.Data.Rat.List.Minimum
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.ScalarBudgets
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.Comparison.ScalarBudgets
public import Purelib.Curves.Hyperelliptic.Readings.PreparedControlledPrimitiveRequests
public import Purelib.Curves.Hyperelliptic.Integration.PreparedRefinementMovement
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
public import Purelib.Curves.Legendre.Periods.Jets.Source.Path.Covered.Programs
import Purelib.Data.Rat.Fraction.Cast.Order

public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Face.Integral.Bounds
public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Face.Integral.Decomposition

/-! # Value-zero programme preparation and controlled error bounds -/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

open Purelib
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits (PrimitiveAxes PrimitiveSplits)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.ScalarBudgets.BranchCellBank
open Purelib.Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh (CoveredParents)
open Purelib.Curves.Legendre.Periods
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.List (DependentProduct)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_nonneg)
open Purelib.Approximation.Rational.Geometric
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Curves.Hyperelliptic.Integration
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Integration.RectangularSharedPrimitives.SharedPrimitiveValues (atPoint)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces)
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (RequestedParents)

variable {parameter : Canonical} {frame : Paths.Frame parameter} {basis : Differential 1}
variable {count floor : Nat} {sheet : Fin 2}
variable {baseStart baseFinish : LiftedPoint 2} {original : LiftedPath 2 baseStart baseFinish} {stage : Nat}
variable {targets : CellEndpoints.Targets original stage}
variable {sourceStage : Nat} {sourceTargets : CellEndpoints.Targets original sourceStage}
variable {branches : BranchIsolation.Data (Fibre.frameCurve frame)}
variable {higher : 1 < (Fibre.frameCurve frame).polynomial.natDegree}
variable {bank : BranchCellBank (Fibre.frameCurve frame) branches higher} {faces : PuncturedFaces bank}
variable {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {axes : PrimitiveAxes bank.grid}
variable {parents : List (CenteredEdge (Fibre.frameCurve frame) basis)} {splits : PrimitiveSplits axes parents}
variable {located : LocatedPrimitiveSplits axes splits}
variable {classified : LocatedPrimitiveSplits.Classifications faces located}
variable {regular : LocatedPrimitiveSplits.RegularLocations located faces classified}
variable {localCount : Nat} {target : Rational} {requests : RequestedParents localCount target parents}
variable {occurrences : DependentProduct parents (fun index =>
  ParentOccurrence (frame := frame) (basis := basis) (count := count) (floor := floor)
    (sheet := sheet) (targets := targets) (parents[index.val]'index.isLt))}
variable {domains : FaceDomainBank frames faces.regulars}
variable (kept : RegularCrops located classified regular requests occurrences domains)
variable {fragments : Nat} {scalarTarget : Rational}
variable (budgets : FaceScalarBudgets basis fragments scalarTarget domains)
variable (tolerance : Rational) (positive : 0 < tolerance)

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_add sumFin_congr)
open Purelib.Approximation.Rational.Budget
open Purelib.Curves.Hyperelliptic.Integration.PreparedDyadicRefinements (AllParentsProper)
open Purelib.Curves.Hyperelliptic.Readings.PreparedControlledPrimitiveRequests (ControlledParents)
open Purelib.Curves.Hyperelliptic.Integration.PreparedRefinementMovement (movementSum movementSum_nonnegative)

namespace FaceBank

open PrimitiveFragmentCell.RegularRequest.UpperEndpoint.CommonReadings.Readings.PrimitiveJumps

variable {covered : Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh.CoveredParents localCount parents}
variable (prepared : PreparedParents covered floor sourceTargets) (row : Row)
variable (models : CropModels (splits := splits) covered prepared row)
variable (bank : FaceBank kept budgets tolerance positive)
variable (same : (index : Fin parents.length) → (requests.get index).patch = (covered.entry index).1)
variable (zero : basis.exponent = 0)

/-- A programme source stage and its independently prepared, paid crop bank.

The source and the fresh crop preparation are retained at the selected
stages, with their original construction equalities. The fresh bank keeps its
own later source stage and the independent request floor.
-/
@[expose] def ValueZeroProgrammePreparation (covered : CoveredParents localCount parents)
    (domains : FaceDomainBank frames faces.regulars) (requested : Rational) (requestedPositive : 0 < requested)
    (sourceMinimum requestMinimum : Nat) : Type _ :=
  let share := requested / 4
  let sharePositive := Field.div_pos_direct requestedPositive (by decide +kernel : (0 : Rational) < 4)
  (selected : {value : Search.Selection (PreparedParents.errorScale parents) sourceMinimum share //
    value = Search.Selection.build (PreparedParents.errorScale parents)
      (PreparedParents.errorScale_nonnegative parents) sourceMinimum share sharePositive}) ×
  (source : {value : PreparedParents covered floor (CellEndpoints.Targets.build original selected.val.stage) //
    value = prepareCovered covered floor (CellEndpoints.Targets.build original selected.val.stage)}) ×
  {value : ValueZeroFresh (located := located) (classified := classified) (regular := regular)
    (occurrences := occurrences) covered domains share sharePositive selected.val.stage requestMinimum //
    value = prepareValueZeroFresh (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains share sharePositive selected.val.stage requestMinimum}

/-- Select the original programme stage and retain one fresh source and crop bank. -/
@[expose] def prepareValueZeroProgramme (covered : CoveredParents localCount parents)
    (domains : FaceDomainBank frames faces.regulars) (requested : Rational) (requestedPositive : 0 < requested)
    (sourceMinimum requestMinimum : Nat) :
    ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains requested requestedPositive sourceMinimum requestMinimum := by
  let share := requested / 4
  let sharePositive := Field.div_pos_direct requestedPositive (by decide +kernel : (0 : Rational) < 4)
  let selected := Search.Selection.build (PreparedParents.errorScale parents)
    (PreparedParents.errorScale_nonnegative parents) sourceMinimum share sharePositive
  let source := prepareCovered covered floor (CellEndpoints.Targets.build original selected.stage)
  let fresh := prepareValueZeroFresh (located := located) (classified := classified) (regular := regular)
    (occurrences := occurrences) covered domains share sharePositive selected.stage requestMinimum
  exact ⟨⟨selected, rfl⟩, ⟨source, rfl⟩, ⟨fresh, rfl⟩⟩

/-- The actual controlled crop charge fits its original nested allocation.

Both the fresh source Targets and the controlled request coefficient are
selected from the original parent movements and crop counts. The physical
split uses its own scalar ceiling, while the connector tolerance remains
separate. No per-crop payment is supplied.
-/
theorem valueZeroCharge_controlled_le (requested : Rational) (requestedPositive : 0 < requested)
    (sourceMinimum : Nat) {requestMinimum : Nat}
    (scalarBank : FaceScalarBudgets basis (2 * FaceDomainBank.stepsBound domains + 5)
      (valueZeroFaceTolerance (splits := splits) requested / 16) domains)
    (faceBank : FaceBank kept scalarBank (valueZeroFaceTolerance (splits := splits) requested)
      (valueZeroFaceTolerance_positive requestedPositive))
    (controlled : ControlledParents parents localCount target
      (valueZeroCoefficientTarget (splits := splits) requested) (max requestMinimum scalarBank.index))
    (sameRequests : requests = controlled.requests)
    (source : PreparedParents covered floor (CellEndpoints.Targets.build original
      (valueZeroSourceSelection (splits := splits) requested requestedPositive sourceMinimum).stage))
    (index : Fin parents.length) (position : Fin (splits.partitionAt index).intervals.length) :
    valueZeroCharge kept scalarBank (valueZeroFaceTolerance (splits := splits) requested)
      (valueZeroFaceTolerance_positive requestedPositive) source faceBank same zero index position ≤
        valueZeroAllowance (splits := splits) requested index := by
  let tolerance := valueZeroFaceTolerance (splits := splits) requested
  let request := requests.get index
  let entry := source.entry index
  let primitive := Eq.mp (congrArg (fun patch =>
    Curves.Hyperelliptic.Normalization.InverseRootPrimitive.PrimitiveModel (patch.neighborhood localCount)
      request.request.index (Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples.differentialNumerator basis))
    (same index)) request.patchPrimitive
  let comparison := entry.preparation.query.valueZero_primitiveComparison frame basis zero
    (entry.primitiveView primitive)
  let width := ((splits.partitionAt index).intervals[position.val]'position.isLt).upper -
    ((splits.partitionAt index).intervals[position.val]'position.isLt).lower
  let physical := (faceBank.entry kept scalarBank tolerance
    (valueZeroFaceTolerance_positive requestedPositive) index position).jumps.bound
  have tolerancePositive : 0 < tolerance := valueZeroFaceTolerance_positive requestedPositive
  have physicalPaid : physical ≤ tolerance :=
    (physicalBound_controlled_lt kept tolerance (valueZeroFaceTolerance_positive requestedPositive)
      scalarBank faceBank controlled sameRequests index position).le.trans
      (Field.divide_le_self tolerancePositive.le (by decide +kernel))
  have sourcePaid : comparison.bound < tolerance / 2 :=
    valueZeroSourceBound_controlled_lt (same := same) (zero := zero)
      requested requestedPositive sourceMinimum controlled sameRequests source index
  have widthBounds : 0 ≤ width ^ 2 ∧ width ^ 2 ≤ 1 := cropWidth_sq_le_one (splits := splits) index position
  have contribution : comparison.bound * width ^ 2 ≤ tolerance := by
    have first := Arithmetic.mul_le_mul_of_nonneg_right_direct sourcePaid.le widthBounds.1
    have halfNonnegative : 0 ≤ tolerance / 2 :=
      (Field.div_pos_direct tolerancePositive (by decide +kernel)).le
    have second := Arithmetic.mul_le_mul_of_nonneg_left_direct widthBounds.2 halfNonnegative
    have bounded : comparison.bound * width ^ 2 ≤ tolerance / 2 :=
      (first.trans second).trans_eq (Data.Rat.Fraction.Field.mul_one_direct _)
    exact bounded.trans (Field.divide_le_self tolerancePositive.le (by decide +kernel))
  have faceSum := Arithmetic.add_le_add_direct physicalPaid (Data.Rat.Fraction.Order.Basic.le_refl tolerance)
  have facePart := Arithmetic.mul_le_mul_of_nonneg_left_direct faceSum (by decide +kernel : (0 : Rational) ≤ 2)
  have sourcePart := Arithmetic.mul_le_mul_of_nonneg_left_direct contribution (by decide +kernel : (0 : Rational) ≤ 2)
  have total := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct facePart sourcePart) (by decide +kernel : (0 : Rational) ≤ 2)
  change 2 * (2 * (physical + tolerance) + 2 * comparison.bound * width ^ 2) ≤ _
  rw [mul_assoc (2 : Rational) comparison.bound (width ^ 2)]
  calc
    _ ≤ 2 * (2 * (tolerance + tolerance) + 2 * tolerance) := total
    _ = 12 * tolerance := by
      have addMul (first second value : Rational) :
          (first + second) * value = first * value + second * value := by
        calc
          _ = value * (first + second) := Data.Rat.Fraction.Field.mul_comm _ _
          _ = value * first + value * second := Data.Rat.Fraction.Field.left_distrib _ _ _
          _ = first * value + second * value := congrArg₂ (· + ·)
            (Data.Rat.Fraction.Field.mul_comm _ _) (Data.Rat.Fraction.Field.mul_comm _ _)
      have twice : tolerance + tolerance = 2 * tolerance := by
        calc
          _ = 1 * tolerance + 1 * tolerance := congrArg₂ (· + ·)
            (Data.Rat.Fraction.Field.one_mul tolerance).symm (Data.Rat.Fraction.Field.one_mul tolerance).symm
          _ = (1 + 1) * tolerance := (addMul 1 1 tolerance).symm
          _ = 2 * tolerance := congrArg (fun value : Rational => value * tolerance) (by decide +kernel)
      calc
        _ = 2 * (2 * (2 * tolerance) + 2 * tolerance) :=
          congrArg (fun value : Rational => 2 * (2 * value + 2 * tolerance)) twice
        _ = 2 * ((2 * 2) * tolerance + 2 * tolerance) :=
          congrArg (fun value : Rational => 2 * (value + 2 * tolerance))
            (Data.Rat.Fraction.Field.mul_assoc 2 2 tolerance).symm
        _ = 2 * (((2 * 2) + 2) * tolerance) :=
          congrArg (fun value : Rational => 2 * value) (addMul (2 * 2) 2 tolerance).symm
        _ = (2 * ((2 * 2) + 2)) * tolerance :=
          (Data.Rat.Fraction.Field.mul_assoc 2 ((2 * 2) + 2) tolerance).symm
        _ = 12 * tolerance := congrArg (fun value : Rational => value * tolerance) (by decide +kernel)
    _ ≤ 32 * tolerance := Arithmetic.mul_le_mul_of_nonneg_right_direct
      (by decide +kernel : (12 : Rational) ≤ 32) tolerancePositive.le
    _ = tolerance * 32 := Data.Rat.Fraction.Field.mul_comm _ _
    _ ≤ _ := valueZeroFaceTolerance_mul_le requested index

/-- The retained crop charges fit the requested total when each fits its early allocation.

The hypothesis concerns the actual charges on the given source and face
banks. This finite payment includes every stored occurrence, but establishes
neither the individual charge bounds nor the separate closing-gap payment.
-/
theorem valueZeroSumBound_lt {requested : Rational} (requestedPositive : 0 < requested)
    (paid : ∀ index position, valueZeroCharge kept budgets tolerance positive prepared bank same zero index position ≤
      valueZeroAllowance (splits := splits) requested index) :
    valueZeroSumBound kept budgets tolerance positive prepared bank same zero < requested := by
  let outer := Aggregate.perTerm requested parents.length
  have outerPositive : 0 < outer :=
    Aggregate.perTerm_positive requestedPositive parents.length
  have rows : ∀ index : Fin parents.length,
      ((splits.partitionAt index).intervals.length : Rational) *
        sumFin (fun position : Fin (splits.partitionAt index).intervals.length =>
          valueZeroCharge kept budgets tolerance positive prepared bank same zero index position) ≤ outer := by
    intro index
    let n := (splits.partitionAt index).intervals.length
    have sumBound := Algebra.FiniteSum.Rational.Order.IndexedBudget.sumFin_le
      (left := fun position : Fin n =>
        valueZeroCharge kept budgets tolerance positive prepared bank same zero index position)
      (right := fun _ : Fin n => valueZeroAllowance (splits := splits) requested index)
      (paid index)
    rw [Algebra.FiniteSum.Fin.Rational.sum_constant] at sumBound
    have nNonnegative : (0 : Rational) ≤ (n : Rational) :=
      Data.Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)
    have bound := Arithmetic.mul_le_mul_of_nonneg_left_direct sumBound nNonnegative
    exact bound.trans (Aggregate.count_mul_perTerm_lt outerPositive n).le
  have sumBound := Algebra.FiniteSum.Rational.Order.IndexedBudget.sumFin_le
    (left := fun index : Fin parents.length =>
      ((splits.partitionAt index).intervals.length : Rational) *
        sumFin (fun position : Fin (splits.partitionAt index).intervals.length =>
          valueZeroCharge kept budgets tolerance positive prepared bank same zero index position))
    (right := fun _ : Fin parents.length => outer) rows
  rw [Algebra.FiniteSum.Fin.Rational.sum_constant] at sumBound
  have countNonnegative : (0 : Rational) ≤ (parents.length : Rational) :=
    Data.Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)
  have bound := Arithmetic.mul_le_mul_of_nonneg_left_direct sumBound countNonnegative
  exact bound.trans_lt (Aggregate.count_mul_perTerm_lt requestedPositive parents.length)

/-- The actual controlled crop charges meet the requested ordered aggregate.

Each individual charge is derived from the retained physical split, fresh
source stage and controlled request bank. The nested finite sum keeps its
original parent and interval counts, including empty rows.
-/
theorem valueZeroSumBound_controlled_lt (requested : Rational) (requestedPositive : 0 < requested)
    (sourceMinimum : Nat) {requestMinimum : Nat}
    (scalarBank : FaceScalarBudgets basis (2 * FaceDomainBank.stepsBound domains + 5)
      (valueZeroFaceTolerance (splits := splits) requested / 16) domains)
    (faceBank : FaceBank kept scalarBank (valueZeroFaceTolerance (splits := splits) requested)
      (valueZeroFaceTolerance_positive requestedPositive))
    (controlled : ControlledParents parents localCount target
      (valueZeroCoefficientTarget (splits := splits) requested) (max requestMinimum scalarBank.index))
    (sameRequests : requests = controlled.requests)
    (source : PreparedParents covered floor (CellEndpoints.Targets.build original
      (valueZeroSourceSelection (splits := splits) requested requestedPositive sourceMinimum).stage)) :
    valueZeroSumBound kept scalarBank (valueZeroFaceTolerance (splits := splits) requested)
      (valueZeroFaceTolerance_positive requestedPositive) source faceBank same zero < requested := by
  apply valueZeroSumBound_lt kept scalarBank _ _ source faceBank same zero requestedPositive
  intro index position
  exact valueZeroCharge_controlled_le kept same zero requested requestedPositive sourceMinimum
    scalarBank faceBank controlled sameRequests source index position

/-- The two actual ordered sums satisfy the derived count-weighted crop bound.

This finite comparison retains repeated and stationary occurrences and the
empty word. It does not identify separate seam or closing contributions.
-/
theorem valueZero_sum_error_le :
    Norm.Basic.normSq (faceIntegral kept budgets tolerance positive bank - valueZeroIntegral prepared row models) ≤
      valueZeroSumBound kept budgets tolerance positive prepared bank same zero := by
  apply Norm.Sum.Indexed.normSq_sumFin_sub_le_count_mul_sumFin
  intro index
  apply Norm.Sum.Indexed.normSq_sumFin_sub_le_count_mul_sumFin
  intro position
  exact bank.valueZero_error_le kept budgets tolerance positive prepared row models index position (same index) zero

/-- The actual controlled face and fresh source integrals meet the requested tolerance.

This compares the ordered numerical face replacements with the given
freshly staged source restrictions. Primitive jumps between different
physical crops and any comparison to an older source remain separate.
-/
theorem valueZero_controlled_error_lt
    (same : (index : Fin parents.length) → (requests.get index).patch = (covered.entry index).1)
    (zero : basis.exponent = 0) (requested : Rational) (requestedPositive : 0 < requested)
    (sourceMinimum : Nat) {requestMinimum : Nat}
    (scalarBank : FaceScalarBudgets basis (2 * FaceDomainBank.stepsBound domains + 5)
      (valueZeroFaceTolerance (splits := splits) requested / 16) domains)
    (faceBank : FaceBank kept scalarBank (valueZeroFaceTolerance (splits := splits) requested)
      (valueZeroFaceTolerance_positive requestedPositive))
    (controlled : ControlledParents parents localCount target
      (valueZeroCoefficientTarget (splits := splits) requested) (max requestMinimum scalarBank.index))
    (sameRequests : requests = controlled.requests)
    (source : PreparedParents covered floor (CellEndpoints.Targets.build original
      (valueZeroSourceSelection (splits := splits) requested requestedPositive sourceMinimum).stage))
    (row : Row) (models : CropModels (splits := splits) covered source row) :
    Norm.Basic.normSq (faceIntegral kept scalarBank (valueZeroFaceTolerance (splits := splits) requested)
      (valueZeroFaceTolerance_positive requestedPositive) faceBank - valueZeroIntegral source row models) < requested :=
  (valueZero_sum_error_le kept scalarBank _ _ source row models faceBank same zero).trans_lt
    (valueZeroSumBound_controlled_lt kept same zero requested requestedPositive sourceMinimum
      scalarBank faceBank controlled sameRequests source)

/-- The fresh preparation's actual face readings and source restrictions meet the requested tolerance.

The preparation selects both source and request stages before observation.
The original cover derives each request's patch incidence, and the comparison
consumes the exact fresh source and face-reading caches returned together.
-/
theorem prepareValueZeroFresh_error_lt (covered : CoveredParents localCount parents)
    (domains : FaceDomainBank frames faces.regulars) (zero : basis.exponent = 0)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (row : Row) :
    let fresh := prepareValueZeroFresh (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains requested requestedPositive sourceMinimum requestMinimum
    let readings := fresh.2.val
    let source := fresh.1.val
    let models := CropModels.build (splits := splits) covered source row
    Norm.Basic.normSq (faceIntegral readings.crops readings.budgets
      (valueZeroFaceTolerance (splits := splits) requested) (valueZeroFaceTolerance_positive requestedPositive)
      readings.faceBank - valueZeroIntegral source row models) < requested := by
  let fresh := prepareValueZeroFresh (located := located) (classified := classified) (regular := regular)
    (occurrences := occurrences) covered domains requested requestedPositive sourceMinimum requestMinimum
  let readings := fresh.2.val
  let source := fresh.1.val
  let models := CropModels.build (splits := splits) covered source row
  have same : (index : Fin parents.length) → (readings.controlled.requests.get index).patch =
      (covered.entry index).1 := by
    intro index
    dsimp [fresh, readings, prepareValueZeroFresh, prepareValueZeroReadings, prepareValueZeroCrops,
      prepareValueZeroRequests]
    rw [ControlledParents.acquire_get]
    rfl
  exact valueZero_controlled_error_lt readings.crops same zero requested requestedPositive sourceMinimum
    readings.budgets readings.faceBank readings.controlled rfl source row models

/-- The fresh face readings compare with a separately prepared original source at a selected stage.

The original preparation rule is fixed before the request. One geometric
selection chooses its model stage and a lower bound for the fresh source;
the controlled crop and face requests are then acquired at one quarter of
the requested error. Both source products and all crop caches stay distinct.
-/
theorem prepareValueZeroFresh_programme_error_lt (covered : CoveredParents localCount parents)
    (domains : FaceDomainBank frames faces.regulars) (zero : basis.exponent = 0)
    (programme : (index : Nat) → PreparedParents covered floor (CellEndpoints.Targets.build original index))
    {start finish : LiftedPoint 2}
    (chain : PreparedDirectDyadicRefinements.CenteredPathChain parents
      (start := start) (finish := finish))
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (row : Row) :
    let share := requested / 4
    let sharePositive := Field.div_pos_direct requestedPositive (by decide +kernel : (0 : Rational) < 4)
    let selected := Search.Selection.build (PreparedParents.errorScale parents)
      (PreparedParents.errorScale_nonnegative parents) sourceMinimum share sharePositive
    let fresh := prepareValueZeroFresh (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains share sharePositive selected.stage requestMinimum
    let readings := fresh.2.val
    let old := programme selected.stage
    let oldModels := CropModels.build (splits := splits) covered old row
    Norm.Basic.normSq (faceIntegral readings.crops readings.budgets
      (valueZeroFaceTolerance (splits := splits) share) (valueZeroFaceTolerance_positive sharePositive)
      readings.faceBank - valueZeroIntegral old row oldModels) < requested := by
  let share := requested / 4
  let sharePositive := Field.div_pos_direct requestedPositive (by decide +kernel : (0 : Rational) < 4)
  let selected := Search.Selection.build (PreparedParents.errorScale parents)
    (PreparedParents.errorScale_nonnegative parents) sourceMinimum share sharePositive
  let fresh := prepareValueZeroFresh (located := located) (classified := classified) (regular := regular)
    (occurrences := occurrences) covered domains share sharePositive selected.stage requestMinimum
  let source := fresh.1.val
  let models := CropModels.build (splits := splits) covered source row
  let old := programme selected.stage
  let oldModels := CropModels.build (splits := splits) covered old row
  apply Norm.Bounds.normSq_sub_lt_of_quarter_bounds
  · exact prepareValueZeroFresh_error_lt (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains zero share sharePositive selected.stage requestMinimum row
  · have firstAfter : selected.stage ≤
        (valueZeroSourceSelection (splits := splits) share sharePositive selected.stage).stage :=
      (valueZeroSourceSelection (splits := splits) share sharePositive selected.stage).lower
    have bound := valueZeroIntegral_later_le row source old models oldModels chain selected.stage firstAfter
      (Nat.le_refl selected.stage)
    exact bound.trans_lt (selected.later_accurate (Nat.le_refl _))

/-- The fresh face readings meet the covered-source programme sample at the selected stage.

The programme uses the original source path for its targets and the supplied
actual centered chain for its ordered model. Its callback is the original
`prepareCovered` construction. The fresh source and face bank are read from
the same preparation used by the derived comparison.
-/
theorem prepareValueZeroFresh_program_error_lt (covered : CoveredParents localCount parents)
    (domains : FaceDomainBank frames faces.regulars) (zero : basis.exponent = 0)
    {start finish : LiftedPoint 2}
    (chain : PreparedDirectDyadicRefinements.CenteredPathChain parents
      (start := start) (finish := finish))
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (row : Row) :
    let share := requested / 4
    let sharePositive := Field.div_pos_direct requestedPositive (by decide +kernel : (0 : Rational) < 4)
    let selected := Search.Selection.build (PreparedParents.errorScale parents)
      (PreparedParents.errorScale_nonnegative parents) sourceMinimum share sharePositive
    let fresh := prepareValueZeroFresh (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains share sharePositive selected.stage requestMinimum
    let readings := fresh.2.val
    let programme := PreparedParents.program covered chain
      (fun index => prepareCovered covered floor (CellEndpoints.Targets.build original index)) 0
    Norm.Basic.normSq (faceIntegral readings.crops readings.budgets
      (valueZeroFaceTolerance (splits := splits) share) (valueZeroFaceTolerance_positive sharePositive)
      readings.faceBank - (programme.model selected.stage).integralSample) < requested := by
  let share := requested / 4
  let sharePositive := Field.div_pos_direct requestedPositive (by decide +kernel : (0 : Rational) < 4)
  let selected := Search.Selection.build (PreparedParents.errorScale parents)
    (PreparedParents.errorScale_nonnegative parents) sourceMinimum share sharePositive
  let old := prepareCovered covered floor (CellEndpoints.Targets.build original selected.stage)
  let oldModels := CropModels.build (splits := splits) covered old row
  have readback : valueZeroIntegral old row oldModels =
      ((PreparedParents.program covered chain
        (fun index => prepareCovered covered floor (CellEndpoints.Targets.build original index)) 0).model
          selected.stage).integralSample := by
    rw [PreparedParents.program_model]
    exact valueZeroIntegral_eq_source old row oldModels chain
  change Norm.Basic.normSq (_ -
    ((PreparedParents.program covered chain
      (fun index => prepareCovered covered floor (CellEndpoints.Targets.build original index)) 0).model
        selected.stage).integralSample) < requested
  rw [← readback]
  exact prepareValueZeroFresh_programme_error_lt (located := located) (classified := classified)
    (regular := regular) (occurrences := occurrences) covered domains zero
    (fun index => prepareCovered covered floor (CellEndpoints.Targets.build original index))
    chain requested requestedPositive sourceMinimum requestMinimum row

/-- Read the actual ordered face integral from the retained fresh bank. -/
@[expose] def ValueZeroProgrammePreparation.faceValue (covered : CoveredParents localCount parents)
    (domains : FaceDomainBank frames faces.regulars) (requested : Rational) (requestedPositive : 0 < requested)
    (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains requested requestedPositive sourceMinimum requestMinimum) :
    Canonical :=
  let share := requested / 4
  let sharePositive := Field.div_pos_direct requestedPositive (by decide +kernel : (0 : Rational) < 4)
  let fresh := paid.2.2.val
  let readings := fresh.2.val
  faceIntegral readings.crops readings.budgets (valueZeroFaceTolerance (splits := splits) share)
    (valueZeroFaceTolerance_positive sharePositive) readings.faceBank

/-- Read the ordered value-zero integral from the retained source bank. -/
@[expose] def ValueZeroProgrammePreparation.sourceValue (covered : CoveredParents localCount parents)
    (domains : FaceDomainBank frames faces.regulars) (requested : Rational) (requestedPositive : 0 < requested)
    (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains requested requestedPositive sourceMinimum requestMinimum)
    (row : Row) : Canonical :=
  valueZeroIntegral paid.2.1.val row (CropModels.build (splits := splits) covered paid.2.1.val row)

/-- The retained source and fresh face bank satisfy the requested comparison.

The two source stages are selected independently. The integral on the right
uses the stored source, while the face integral uses the stored fresh bank.
-/
theorem ValueZeroProgrammePreparation.source_error_lt (covered : CoveredParents localCount parents)
    (domains : FaceDomainBank frames faces.regulars) (zero : basis.exponent = 0)
    {start finish : LiftedPoint 2}
    (chain : PreparedDirectDyadicRefinements.CenteredPathChain parents
      (start := start) (finish := finish))
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains requested requestedPositive sourceMinimum requestMinimum)
    (row : Row) :
    let share := requested / 4
    let sharePositive := Field.div_pos_direct requestedPositive (by decide +kernel : (0 : Rational) < 4)
    let fresh := paid.2.2.val
    let readings := fresh.2.val
    let source := paid.2.1.val
    let models := CropModels.build (splits := splits) covered source row
    Norm.Basic.normSq (faceIntegral readings.crops readings.budgets
      (valueZeroFaceTolerance (splits := splits) share) (valueZeroFaceTolerance_positive sharePositive)
      readings.faceBank - valueZeroIntegral source row models) < requested := by
  let share := requested / 4
  let sharePositive := Field.div_pos_direct requestedPositive (by decide +kernel : (0 : Rational) < 4)
  let selected := paid.1.val
  let fresh := paid.2.2.val
  let readings := fresh.2.val
  let source := fresh.1.val
  let sourceModels := CropModels.build (splits := splits) covered source row
  let old := paid.2.1.val
  let oldModels := CropModels.build (splits := splits) covered old row
  apply Norm.Bounds.normSq_sub_lt_of_quarter_bounds
  · change Norm.Basic.normSq (faceIntegral readings.crops readings.budgets
      (valueZeroFaceTolerance (splits := splits) share) (valueZeroFaceTolerance_positive sharePositive)
      readings.faceBank - valueZeroIntegral source row sourceModels) < share
    dsimp only [readings, source, sourceModels, fresh]
    rw [paid.2.2.property]
    exact prepareValueZeroFresh_error_lt (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains zero share sharePositive selected.stage requestMinimum row
  · have firstAfter : selected.stage ≤
        (valueZeroSourceSelection (splits := splits) share sharePositive selected.stage).stage :=
      (valueZeroSourceSelection (splits := splits) share sharePositive selected.stage).lower
    have bound := valueZeroIntegral_later_le row source old sourceModels oldModels chain selected.stage firstAfter
      (Nat.le_refl selected.stage)
    exact bound.trans_lt (selected.later_accurate (Nat.le_refl _))

/-- The retained face and source scalar readings meet the requested tolerance. -/
theorem ValueZeroProgrammePreparation.scalar_error_lt (covered : CoveredParents localCount parents)
    (domains : FaceDomainBank frames faces.regulars) (zero : basis.exponent = 0)
    {start finish : LiftedPoint 2}
    (chain : PreparedDirectDyadicRefinements.CenteredPathChain parents
      (start := start) (finish := finish))
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains requested requestedPositive sourceMinimum requestMinimum)
    (row : Row) :
    Norm.Basic.normSq (paid.faceValue covered domains requested requestedPositive sourceMinimum requestMinimum -
      paid.sourceValue covered domains requested requestedPositive sourceMinimum requestMinimum row) < requested :=
  ValueZeroProgrammePreparation.source_error_lt covered domains zero chain requested requestedPositive
    sourceMinimum requestMinimum paid row

/-- The stored source has the selected covered-source programme's scalar readback.

The equality identifies the stored source integral with the programme sample.
Executing the programme callback separately still constructs a separate source.
-/
theorem ValueZeroProgrammePreparation.programme_readback (covered : CoveredParents localCount parents)
    (domains : FaceDomainBank frames faces.regulars) {start finish : LiftedPoint 2}
    (chain : PreparedDirectDyadicRefinements.CenteredPathChain parents
      (start := start) (finish := finish))
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains requested requestedPositive sourceMinimum requestMinimum)
    (row : Row) :
    let source := paid.2.1.val
    let models := CropModels.build (splits := splits) covered source row
    let programme := PreparedParents.program covered chain
      (fun index => prepareCovered covered floor (CellEndpoints.Targets.build original index)) 0
    valueZeroIntegral source row models = (programme.model paid.1.val.stage).integralSample := by
  dsimp only
  rw [valueZeroIntegral_eq_source _ _ _ chain, PreparedParents.program_model]
  exact congrArg (fun source => (Integration.Polynomial.Gaussian.Path.Basic.PathModel.mk
    ((PreparedParents.sources covered source chain).cells 0)).integralSample) paid.2.1.property

/-- The retained source scalar equals the independently defined programme sample. -/
theorem ValueZeroProgrammePreparation.scalar_programme_readback (covered : CoveredParents localCount parents)
    (domains : FaceDomainBank frames faces.regulars) {start finish : LiftedPoint 2}
    (chain : PreparedDirectDyadicRefinements.CenteredPathChain parents (start := start) (finish := finish))
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains requested requestedPositive sourceMinimum requestMinimum)
    (row : Row) :
    paid.sourceValue covered domains requested requestedPositive sourceMinimum requestMinimum row =
      ((PreparedParents.program covered chain
        (fun index => prepareCovered covered floor (CellEndpoints.Targets.build original index)) 0).model
          paid.1.val.stage).integralSample :=
  ValueZeroProgrammePreparation.programme_readback covered domains chain requested requestedPositive
    sourceMinimum requestMinimum paid row

/-- The given retained source and face bank meet the selected programme sample. -/
theorem ValueZeroProgrammePreparation.programme_error_lt (covered : CoveredParents localCount parents)
    (domains : FaceDomainBank frames faces.regulars) (zero : basis.exponent = 0)
    {start finish : LiftedPoint 2}
    (chain : PreparedDirectDyadicRefinements.CenteredPathChain parents
      (start := start) (finish := finish))
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains requested requestedPositive sourceMinimum requestMinimum)
    (row : Row) :
    let share := requested / 4
    let sharePositive := Field.div_pos_direct requestedPositive (by decide +kernel : (0 : Rational) < 4)
    let fresh := paid.2.2.val
    let readings := fresh.2.val
    let programme := PreparedParents.program covered chain
      (fun index => prepareCovered covered floor (CellEndpoints.Targets.build original index)) 0
    Norm.Basic.normSq (faceIntegral readings.crops readings.budgets
      (valueZeroFaceTolerance (splits := splits) share) (valueZeroFaceTolerance_positive sharePositive)
      readings.faceBank - (programme.model paid.1.val.stage).integralSample) < requested := by
  dsimp only
  rw [← ValueZeroProgrammePreparation.programme_readback covered domains chain
    requested requestedPositive sourceMinimum requestMinimum paid row]
  exact ValueZeroProgrammePreparation.source_error_lt covered domains zero chain
    requested requestedPositive sourceMinimum requestMinimum paid row

/-- Acquired controlled requests supply the original patch incidences for the whole value-zero comparison.

The factory identifies the given request bank with the acquisition on the
given cover. The resulting sum uses the original prepared sources and face
readings; it still carries the computed, not yet paid, aggregate charge.
-/
theorem controlled_valueZero_sum_error_le
    (coefficientTarget : Rational) (targetPositive : 0 < target)
    (coefficientPositive : 0 < coefficientTarget) (proper : AllParentsProper parents) (minimum : Nat)
    (factory : requests = (ControlledParents.acquire covered target coefficientTarget targetPositive
      coefficientPositive proper minimum).requests) :
    let same : (index : Fin parents.length) → (requests.get index).patch = (covered.entry index).1 := by
      intro index
      rw [factory, ControlledParents.acquire_get]
      rfl
    Norm.Basic.normSq (faceIntegral kept budgets tolerance positive bank - valueZeroIntegral prepared row models) ≤
      valueZeroSumBound kept budgets tolerance positive prepared bank same zero := by
  exact bank.valueZero_sum_error_le kept budgets tolerance positive prepared row models _ zero

end FaceBank

end Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

end
