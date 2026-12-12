module

public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Face
public import Purelib.Approximation.Rational.Budget.Aggregate
public import Purelib.Data.Rat.List.Minimum
import Purelib.Data.List.OfFn.Basic
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.ScalarBudgets
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.Comparison.ScalarBudgets
public import Purelib.Curves.Hyperelliptic.Readings.PreparedControlledPrimitiveRequests
public import Purelib.Curves.Hyperelliptic.Integration.PreparedRefinementMovement
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
public import Purelib.Curves.Legendre.Periods.Jets.Source.Path.Covered.Programs

import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Face.Integral.Decomposition

open Purelib.Roots.Coherent

/-! # Per-crop value-zero charges, tolerances, and fresh preparation -/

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

/-- The actual per-crop face-jump, numerical and independent source-comparison charge. -/
@[expose] def valueZeroCharge (index : Fin parents.length)
    (position : Fin (splits.partitionAt index).intervals.length) : Rational :=
  let interval := (splits.partitionAt index).intervals[position.val]'position.isLt
  let request := requests.get index
  let source := prepared.entry index
  let primitive := Eq.mp (congrArg (fun patch =>
    Purelib.Curves.Hyperelliptic.Normalization.InverseRootPrimitive.PrimitiveModel (patch.neighborhood localCount)
      request.request.index (Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples.differentialNumerator
        basis))
    (same index)) request.patchPrimitive
  let face := bank.entry kept budgets tolerance positive index position
  2 * (2 * (face.jumps.bound + tolerance) +
    2 * (source.preparation.query.valueZero_primitiveComparison frame basis zero
      (source.primitiveView primitive)).bound * (interval.upper - interval.lower) ^ 2)

/-- The source charge reads the original source allowance and the actual request index.

The request's whole patch equality transports its existing primitive to the
retained source cell. The resulting bound uses the source's own target and
the request's own neighborhood and index, without rebuilding either cache.
-/
theorem valueZeroSourceBound_eq (index : Fin parents.length) :
    let request := requests.get index
    let source := prepared.entry index
    let primitive := Eq.mp (congrArg (fun patch =>
      Purelib.Curves.Hyperelliptic.Normalization.InverseRootPrimitive.PrimitiveModel (patch.neighborhood localCount)
        request.request.index (Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples.differentialNumerator
          basis))
      (same index)) request.patchPrimitive
    (source.preparation.query.valueZero_primitiveComparison frame basis zero
      (source.primitiveView primitive)).bound =
        Norm.Basic.normSq source.preparation.cell.models.valueZero.model.displacement *
          (8 * (sourceTargets.localBound +
            quarterRadius
              request.neighborhood.inverseErrorScale request.request.index)) := by
  dsimp only
  rw [(prepared.entry index).preparation.query.valueZero_primitiveComparison_bound]
  have allowanceEq := (prepared.entry index).preparation.cell.models.valueZero.allowance_eq.trans
    (prepared.entry index).allowance_eq
  have scaleEq := congrArg (fun owner : (size : Nat) ×
    Curves.Hyperelliptic.Normalization.ContinuedInverseRoot.ContinuedNeighborhood (Paths.polynomial parameter) size =>
      owner.2.inverseErrorScale) (prepared.entry index).queryPatch_eq
  have requestScale := congrArg (fun neighborhood => neighborhood.inverseErrorScale)
    (requests.get index).neighborhood_eq
  have patchScale := congrArg (fun patch => (patch.neighborhood localCount).inverseErrorScale) (same index)
  have finalScale : (prepared.entry index).preparation.cell.patch.inverseErrorScale =
      (requests.get index).neighborhood.inverseErrorScale :=
    scaleEq.trans (patchScale.symm.trans requestScale.symm)
  rw [allowanceEq, finalScale]

/-- The count-weighted sum of every actual value-zero crop comparison charge. -/
@[expose] def valueZeroSumBound : Rational := (parents.length : Rational) * sumFin (fun index : Fin parents.length =>
  ((splits.partitionAt index).intervals.length : Rational) *
    sumFin (fun position : Fin (splits.partitionAt index).intervals.length =>
      valueZeroCharge kept budgets tolerance positive prepared bank same zero index position))

/-- Select an allowance for each crop from the retained parent and partition counts.

Both counts are available from the splitting before source requests or face
readings are acquired. The nested allocation pays the two independent count
factors in the ordered source/face comparison, including empty rows.
-/
@[expose] def valueZeroAllowance (requested : Rational) (index : Fin parents.length) : Rational :=
  Aggregate.perTerm
    (Aggregate.perTerm requested parents.length)
    (splits.partitionAt index).intervals.length

/-- The original nested allocation is positive for every actual parent. -/
theorem valueZeroAllowance_positive {requested : Rational} (requestedPositive : 0 < requested)
    (index : Fin parents.length) : 0 < valueZeroAllowance (splits := splits) requested index :=
  Aggregate.perTerm_positive
    (Aggregate.perTerm_positive requestedPositive parents.length) _

/-- One common positive share for every retained parent row.

The minimum is taken over the original ordered parent occurrences before
face observations. An empty parent list retains the minimum's positive seed.
-/
@[expose] def valueZeroFaceTolerance (requested : Rational) : Rational :=
  Data.Rat.List.Minimum.positiveMinimum
    (List.ofFn (fun index : Fin parents.length => valueZeroAllowance (splits := splits) requested index)) / 32

/-- The common face tolerance is positive for each positive aggregate request. -/
theorem valueZeroFaceTolerance_positive {requested : Rational} (requestedPositive : 0 < requested) :
    0 < valueZeroFaceTolerance (splits := splits) requested := by
  apply Field.div_pos_direct _ (by decide +kernel : (0 : Rational) < 32)
  apply Data.Rat.List.Minimum.positiveMinimum_pos
  intro value member
  rcases Data.List.OfFn.Basic.mem_ofFn.mp member with ⟨index, equal⟩
  rw [← equal]
  exact valueZeroAllowance_positive requestedPositive index

/-- The undivided common share is bounded by each original parent allowance. -/
theorem valueZeroFaceTolerance_mul_le (requested : Rational) (index : Fin parents.length) :
    valueZeroFaceTolerance (splits := splits) requested * 32 ≤
      valueZeroAllowance (splits := splits) requested index := by
  change (Data.Rat.List.Minimum.positiveMinimum
    (List.ofFn (fun index : Fin parents.length => valueZeroAllowance (splits := splits) requested index)) / 32) * 32 ≤ _
  rw [Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _
    (by decide +kernel : (32 : Rational) ≠ 0)]
  exact Data.Rat.List.Minimum.positiveMinimum_le_of_mem
    (Data.List.OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩)

/-- A positive source scale from the literal retained parent movements. -/
@[expose] def valueZeroSourceScale : Rational :=
  8 * (movementSum parents + 1)

/-- Each retained parent displacement is bounded by the movement sum of its original word. -/
private theorem movement_get_le (index : Fin parents.length) :
    (parents[index.val]'index.isLt).edge.pointMovement ≤
      movementSum parents := by
  induction parents with
  | nil => exact Fin.elim0 index
  | cons parent tail ih =>
      refine Fin.cases ?_ ?_ index
      · change parent.edge.pointMovement ≤ parent.edge.pointMovement +
          movementSum tail
        have bound := Arithmetic.add_le_add_direct (Data.Rat.Fraction.Order.Basic.le_refl parent.edge.pointMovement)
          (movementSum_nonnegative tail)
        simpa only [add_zero] using bound
      · intro position
        change (tail[position.val]'position.isLt).edge.pointMovement ≤ parent.edge.pointMovement +
          movementSum tail
        have movementNonnegative : (0 : Rational) ≤ parent.edge.pointMovement :=
          Norm.Basic.normSq_nonneg (parent.edge.point 1 - parent.edge.point 0)
        have bound := Arithmetic.add_le_add_direct movementNonnegative
          (Data.Rat.Fraction.Order.Basic.le_refl
            (movementSum tail))
        exact (ih position).trans (by simpa only [zero_add] using bound)

/-- The actual source displacement at each parent is below the common retained movement scale. -/
theorem sourceDisplacement_le (index : Fin parents.length) :
    Norm.Basic.normSq (prepared.entry index).preparation.cell.models.valueZero.model.displacement ≤
      movementSum parents + 1 := by
  have displacement : (prepared.entry index).preparation.cell.models.valueZero.model.displacement =
      (PreparedParent.finishPoint (parents[index.val]'index.isLt)).coordinate -
        (PreparedParent.startPoint (parents[index.val]'index.isLt)).coordinate := by
    change (prepared.entry index).preparation.cell.models.valueZero.model.finish -
      (prepared.entry index).preparation.cell.models.valueZero.model.start = _
    rw [(prepared.entry index).preparation.cell.models.valueZero.start_eq,
      (prepared.entry index).preparation.cell.models.valueZero.finish_eq]
  have same : Norm.Basic.normSq (prepared.entry index).preparation.cell.models.valueZero.model.displacement =
      (parents[index.val]'index.isLt).edge.pointMovement := by
    rw [displacement]
    unfold Curves.Hyperelliptic.Integration.PreparedConstantModels.PreparedEdge.pointMovement
    rw [(parents[index.val]'index.isLt).edge.point_one, (parents[index.val]'index.isLt).edge.point_zero]
  rw [same]
  have bound := Arithmetic.add_le_add_direct (movement_get_le (parents := parents) index)
    (by decide +kernel : (0 : Rational) ≤ 1)
  simpa only [add_zero] using bound

/-- The squared width of every original partition occurrence is between zero and one. -/
theorem cropWidth_sq_le_one (index : Fin parents.length)
    (position : Fin (splits.partitionAt index).intervals.length) :
    let interval := (splits.partitionAt index).intervals[position.val]'position.isLt
    0 ≤ (interval.upper - interval.lower) ^ 2 ∧ (interval.upper - interval.lower) ^ 2 ≤ 1 := by
  let interval := (splits.partitionAt index).intervals[position.val]'position.isLt
  have bounds := (splits.partitionAt index).interval_bounds (List.getElem_mem position.isLt)
  have nonnegative : 0 ≤ interval.upper - interval.lower := Arithmetic.sub_nonneg_direct interval.ordered.le
  have width : interval.upper - interval.lower ≤ 1 := by
    have bound := Arithmetic.sub_le_sub_direct bounds.2 bounds.1
    exact bound.trans_eq (by decide +kernel : (1 : Rational) - 0 = 1)
  exact ⟨Arithmetic.pow_nonneg_direct nonnegative 2, by
    simpa only [one_pow] using Arithmetic.pow_le_pow_direct nonnegative width 2⟩

/-- The retained parent movement gives a strictly positive source scale, including for an empty word. -/
theorem valueZeroSourceScale_positive : 0 < valueZeroSourceScale (parents := parents) := by
  apply Arithmetic.mul_pos_direct (by decide +kernel)
  exact Arithmetic.add_pos_of_nonneg_of_pos_direct
    (movementSum_nonnegative parents) (by decide +kernel)

/-- Allocate the controlled coefficient request independently of the source stage. -/
@[expose] def valueZeroCoefficientTarget (requested : Rational) : Rational :=
  (valueZeroFaceTolerance (splits := splits) requested / 4) / valueZeroSourceScale (parents := parents)

/-- Every positive aggregate request yields a positive controlled coefficient target. -/
theorem valueZeroCoefficientTarget_positive {requested : Rational} (requestedPositive : 0 < requested) :
    0 < valueZeroCoefficientTarget (splits := splits) requested :=
  Field.div_pos_direct
    (Field.div_pos_direct (valueZeroFaceTolerance_positive requestedPositive)
      (by decide +kernel)) valueZeroSourceScale_positive

/-- The selected coefficient target pays exactly one quarter of the common face tolerance at the source scale. -/
theorem valueZeroCoefficientTarget_paid (requested : Rational) :
    valueZeroSourceScale (parents := parents) * valueZeroCoefficientTarget (splits := splits) requested =
      valueZeroFaceTolerance (splits := splits) requested / 4 := by
  rw [valueZeroCoefficientTarget, Data.Rat.Fraction.Field.mul_comm,
    Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ valueZeroSourceScale_positive.ne']

/-- Select the original source stage from the retained parent movements and crop counts. -/
@[expose] def valueZeroSourceSelection (requested : Rational) (requestedPositive : 0 < requested) (minimum : Nat) :
    Search.Selection (valueZeroSourceScale (parents := parents)) minimum
      (valueZeroFaceTolerance (splits := splits) requested / 4) :=
  Search.Selection.build _ valueZeroSourceScale_positive.le minimum _
    (Field.div_pos_direct (valueZeroFaceTolerance_positive requestedPositive)
      (by decide +kernel))

/-- The freshly selected original source targets pay their own count-independent local allowance. -/
theorem valueZeroSourceSelection_paid (requested : Rational) (requestedPositive : 0 < requested) (minimum : Nat) :
    let selected := valueZeroSourceSelection (splits := splits) requested requestedPositive minimum
    valueZeroSourceScale (parents := parents) *
      (CellEndpoints.Targets.build original selected.stage).localBound <
        valueZeroFaceTolerance (splits := splits) requested / 4 := by
  let selected := valueZeroSourceSelection (splits := splits) requested requestedPositive minimum
  exact ((CellEndpoints.Targets.build original selected.stage).mul_localBound_le_quarterRadius
    (valueZeroSourceScale (parents := parents)) valueZeroSourceScale_positive.le).trans_lt
      (selected.allowance_eq.symm.trans_lt selected.accurate)

/-- The actual source comparison on each parent meets the selected half-tolerance.

The source has the freshly selected original Targets and the controlled
request bank pays its own retained coefficient radius. The comparison uses
the same transported primitive, without identifying either source bank.
-/
theorem valueZeroSourceBound_controlled_lt (requested : Rational) (requestedPositive : 0 < requested)
    (sourceMinimum : Nat) {requestMinimum : Nat}
    (controlled : ControlledParents parents localCount target
      (valueZeroCoefficientTarget (splits := splits) requested) requestMinimum)
    (sameRequests : requests = controlled.requests)
    (source : PreparedParents covered floor (CellEndpoints.Targets.build original
      (valueZeroSourceSelection (splits := splits) requested requestedPositive sourceMinimum).stage))
    (index : Fin parents.length) :
    let request := requests.get index
    let entry := source.entry index
    let primitive := Eq.mp (congrArg (fun patch =>
      Curves.Hyperelliptic.Normalization.InverseRootPrimitive.PrimitiveModel (patch.neighborhood localCount)
        request.request.index (Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples.differentialNumerator basis))
      (same index)) request.patchPrimitive
    (entry.preparation.query.valueZero_primitiveComparison frame basis zero
      (entry.primitiveView primitive)).bound < valueZeroFaceTolerance (splits := splits) requested / 2 := by
  dsimp only
  rw [valueZeroSourceBound_eq (prepared := source) (same := same) (zero := zero) index]
  let sourceTarget := CellEndpoints.Targets.build original
    (valueZeroSourceSelection (splits := splits) requested requestedPositive sourceMinimum).stage
  let radius := quarterRadius (requests.get index).neighborhood.inverseErrorScale
    (requests.get index).request.index
  have sumNonnegative : 0 ≤ sourceTarget.localBound + radius := by
    have bound := Arithmetic.add_le_add_direct sourceTarget.localBound_positive.le
      (quarterRadius_nonneg (requests.get index).neighborhood.inverseErrorScale_positive.le
        (requests.get index).request.index)
    simpa only [zero_add] using bound
  have displacement := sourceDisplacement_le (prepared := source) index
  have sourcePaid := valueZeroSourceSelection_paid (original := original) (splits := splits)
    requested requestedPositive sourceMinimum
  have radiusBound : radius < valueZeroCoefficientTarget (splits := splits) requested :=
    controlledRadius_lt controlled sameRequests zero index
  have radiusPaid : valueZeroSourceScale (parents := parents) * radius <
      valueZeroSourceScale (parents := parents) * valueZeroCoefficientTarget (splits := splits) requested :=
    Arithmetic.mul_lt_mul_of_pos_left_direct (valueZeroSourceScale_positive (parents := parents)) radiusBound
  have radiusPaid' : valueZeroSourceScale (parents := parents) * radius <
      valueZeroFaceTolerance (splits := splits) requested / 4 :=
    radiusPaid.trans_eq (valueZeroCoefficientTarget_paid (splits := splits) requested)
  have summed := Arithmetic.add_lt_add_direct sourcePaid radiusPaid'
  have coefficient : (8 : Rational) *
      Norm.Basic.normSq (source.entry index).preparation.cell.models.valueZero.model.displacement ≤
        valueZeroSourceScale (parents := parents) :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct displacement (by decide +kernel)
  have enlarged := Arithmetic.mul_le_mul_of_nonneg_right_direct coefficient sumNonnegative
  have combined : Norm.Basic.normSq (source.entry index).preparation.cell.models.valueZero.model.displacement *
      (8 * (sourceTarget.localBound + radius)) <
        valueZeroFaceTolerance (splits := splits) requested / 4 +
          valueZeroFaceTolerance (splits := splits) requested / 4 := by
    have rearranged : Norm.Basic.normSq (source.entry index).preparation.cell.models.valueZero.model.displacement *
        (8 * (sourceTarget.localBound + radius)) ≤
          valueZeroSourceScale (parents := parents) * (sourceTarget.localBound + radius) := by
      rw [← mul_assoc, mul_comm
        (Norm.Basic.normSq (source.entry index).preparation.cell.models.valueZero.model.displacement) 8]
      exact enlarged
    apply rearranged.trans_lt
    rw [mul_add]
    exact summed
  exact combined.trans_eq (Data.Rat.Bounds.Quarter.two_quarters _)

/-- Prepare original face budgets before acquiring the controlled parent requests.

The retained scalar bank covers both sheets of every given face domain. Its
maximum stage is combined with the independent request floor before any
controlled request is constructed. The bank is sized for the proposed physical
split ceiling; comparison with the actual split is a separate obligation.
Connector parents retain their own counts.
-/
@[expose] def prepareValueZeroRequests (covered : CoveredParents localCount parents)
    (domains : FaceDomainBank frames faces.regulars)
    (requested requestTarget coefficientTarget : Rational)
    (requestedPositive : 0 < requested) (requestPositive : 0 < requestTarget)
    (coefficientPositive : 0 < coefficientTarget) (proper : AllParentsProper parents) (minimum : Nat) :
    Σ budgets : FaceScalarBudgets
      basis (2 * FaceDomainBank.stepsBound domains + 5)
      (valueZeroFaceTolerance (splits := splits) requested / 16) domains,
    ControlledParents parents localCount requestTarget coefficientTarget (max minimum budgets.index) := by
  let faceTarget := valueZeroFaceTolerance (splits := splits) requested / 16
  have facePositive : 0 < faceTarget := Field.div_pos_direct
    (valueZeroFaceTolerance_positive requestedPositive) (by decide)
  let scalar := FaceScalarBudgets.build
    basis (2 * FaceDomainBank.stepsBound domains + 5)
    faceTarget facePositive domains
  exact ⟨scalar, ControlledParents.acquire covered requestTarget coefficientTarget requestPositive coefficientPositive
    proper (max minimum scalar.index)⟩

/-- Acquire the original physical crops using the same early face and controlled-request banks.

The given geometric splitting, face placements and physical occurrences are
not reconstructed. One scalar bank is retained with the requests and the
actual crops built from those same requests and face domains.
-/
@[expose] def prepareValueZeroCrops (covered : CoveredParents localCount parents)
    (domains : FaceDomainBank frames faces.regulars)
    (requested requestTarget coefficientTarget : Rational)
    (requestedPositive : 0 < requested) (requestPositive : 0 < requestTarget)
    (coefficientPositive : 0 < coefficientTarget) (minimum : Nat) :
    Σ early : (Σ budgets : FaceScalarBudgets basis (2 * FaceDomainBank.stepsBound domains + 5)
      (valueZeroFaceTolerance (splits := splits) requested / 16) domains,
      ControlledParents parents localCount requestTarget coefficientTarget (max minimum budgets.index)),
    RegularCrops located classified regular early.2.requests occurrences domains := by
  let early := prepareValueZeroRequests (splits := splits) covered domains requested requestTarget coefficientTarget
    requestedPositive requestPositive coefficientPositive (occurrences_proper parents occurrences) minimum
  exact ⟨early, RegularCrops.build located classified regular early.2.requests occurrences domains⟩

section

open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Roots.Coherent.CoherentRoot.StateCache (Entry)
open Purelib.Curves.Hyperelliptic.RootContinuation

attribute [local irreducible]
  Purelib.Curves.Legendre.Paths.polynomial
  Purelib.Curves.Hyperelliptic.Integration.UniformPrimitiveNeighborhoods.Bounds.PreparedSeed.neighborhood
  Purelib.Geometry.Rational.Box.Square.Centered.BoxTransport.centeredBox
  Entry.next CoherentRoot.StateCache.first
  DensePolynomial.eval DensePolynomial.normalize DensePolynomial.scale DensePolynomial.add

/-- The controlled crop and common-reading bank at its selected scalar budget. -/
structure ValueZeroReadings (domains : FaceDomainBank frames faces.regulars)
    (requested requestTarget coefficientTarget : Rational)
    (requestedPositive : 0 < requested) (minimum : Nat) where
  /-- The retained face scalar budget bank for the proposed physical split ceiling. -/
  budgets : FaceScalarBudgets basis (2 * FaceDomainBank.stepsBound domains + 5)
    (valueZeroFaceTolerance (splits := splits) requested / 16) domains
  /-- The retained controlled parent requests acquired at the combined stage floor. -/
  controlled : ControlledParents parents localCount requestTarget coefficientTarget (max minimum budgets.index)
  /-- The retained physical crops built from the controlled parent requests and face domains. -/
  crops : RegularCrops located classified regular controlled.requests occurrences domains
  /-- The retained common face-reading bank built on the crops and scalar budgets. -/
  faceBank : FaceBank crops budgets (valueZeroFaceTolerance (splits := splits) requested)
    (valueZeroFaceTolerance_positive requestedPositive)

end

/-- Prepare controlled crops and their common face readings from one early scalar bank.

The scalar budgets and controlled parent requests are selected before the
physical crops. The same budget bank then supplies every actual face and sheet
reading, with a separate connector tolerance and actual split-count stage.
-/
@[expose] def prepareValueZeroReadings (covered : CoveredParents localCount parents)
    (domains : FaceDomainBank frames faces.regulars)
    (requested requestTarget coefficientTarget : Rational)
    (requestedPositive : 0 < requested) (requestPositive : 0 < requestTarget)
    (coefficientPositive : 0 < coefficientTarget) (minimum : Nat) :
    ValueZeroReadings (localCount := localCount) (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) domains requested requestTarget coefficientTarget requestedPositive minimum := by
  let acquired := prepareValueZeroCrops (splits := splits) (located := located) (classified := classified)
    (regular := regular) (occurrences := occurrences) covered domains requested requestTarget coefficientTarget
    requestedPositive requestPositive coefficientPositive minimum
  exact ⟨acquired.1.1, acquired.1.2, acquired.2,
    faceBank acquired.2 acquired.1.1 _ (valueZeroFaceTolerance_positive requestedPositive)⟩

/-- A fresh covered source and the controlled face bank selected for one tolerance. -/
@[expose] def ValueZeroFresh (covered : CoveredParents localCount parents)
    (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat) : Type _ :=
    let selected := valueZeroSourceSelection (splits := splits) requested requestedPositive sourceMinimum
    let freshTargets := CellEndpoints.Targets.build original selected.stage
    let fresh := prepareCovered covered floor freshTargets
    let readings := prepareValueZeroReadings (located := located) (classified := classified)
      (regular := regular) (occurrences := occurrences) covered domains requested
      (valueZeroFaceTolerance (splits := splits) requested)
      (valueZeroCoefficientTarget (splits := splits) requested) requestedPositive
      (valueZeroFaceTolerance_positive requestedPositive) (valueZeroCoefficientTarget_positive requestedPositive)
      requestMinimum
    {value : PreparedParents covered floor freshTargets // value = fresh} ×
      {value : ValueZeroReadings (localCount := localCount) (located := located)
        (classified := classified) (regular := regular)
        (occurrences := occurrences) domains requested (valueZeroFaceTolerance (splits := splits) requested)
        (valueZeroCoefficientTarget (splits := splits) requested) requestedPositive requestMinimum //
          value = readings}

/-- Prepare a fresh source and controlled crop readings from one requested tolerance.

The original physical occurrences stay on their retained source targets.
The new source uses the same covered parent spine at a separately selected
stage. Controlled request and coefficient targets are computed from the
original crop counts and parent movements before the new readings.
-/
@[expose] def prepareValueZeroFresh (covered : CoveredParents localCount parents)
    (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat) :
    ValueZeroFresh (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains requested requestedPositive sourceMinimum requestMinimum :=
  let selected := valueZeroSourceSelection (splits := splits) requested requestedPositive sourceMinimum
  let freshTargets := CellEndpoints.Targets.build original selected.stage
  let fresh := prepareCovered covered floor freshTargets
  let tolerancePositive := valueZeroFaceTolerance_positive (splits := splits) requestedPositive
  let coefficientPositive := valueZeroCoefficientTarget_positive (splits := splits) requestedPositive
  let readings := prepareValueZeroReadings (located := located) (classified := classified)
    (regular := regular) (occurrences := occurrences) covered domains requested
    (valueZeroFaceTolerance (splits := splits) requested)
    (valueZeroCoefficientTarget (splits := splits) requested)
    requestedPositive tolerancePositive coefficientPositive requestMinimum
  ((⟨fresh, rfl⟩ : {value : PreparedParents covered floor freshTargets // value = fresh}),
    (⟨readings, rfl⟩ : {value // value = readings}))

end FaceBank

end Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

end
