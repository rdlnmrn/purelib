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
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveChargeBounds
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Integration.Polynomial.Gaussian.Cell.Restriction.Chain
public import Purelib.Curves.Legendre.Periods.Jets.Source.Path.Covered.Programs
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

open Purelib.Integration.Rectangular

open Purelib.Geometry.Rectangle.Partition

/-! # Ordered value-zero comparisons on retained crop banks

The two finite sums read the original nested occurrence banks. The bound
retains the actual face jump and source primitive charges at each crop.
-/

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
open Purelib.Curves.Hyperelliptic.Readings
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

/-- The physical split at each retained crop fits the early whole-domain count.

The original parent and interval occurrences select the same comparison used
by the crop. Connector parent counts are independent of this physical count.
-/
theorem physicalSplit_count_le (index : Fin parents.length)
    (position : Fin (splits.partitionAt index).intervals.length) :
    let actual := PrimitiveFragmentCells.regularAt (requests.get index) (located.fragmentsAt index)
      (located.classificationsAt faces classified index)
      (located.comparisonsAt requests classified kept.compared index) position
      (DependentProduct.get (splits.partitionAt index).intervals
        (DependentProduct.get parents regular index) position).val
      (DependentProduct.get (splits.partitionAt index).intervals
        (DependentProduct.get parents regular index) position).property
    actual.compared.split.count ≤ 2 * FaceDomainBank.stepsBound domains + 5 := by
  exact PrimitiveFragmentCell.RegularComparison.split_count_le _

/-- Read a stored lower index bound at an actual bounded request occurrence. -/
private theorem indicesAbove_get {minimum : Nat}
    {requests : RequestedParents localCount target parents}
    (above : Purelib.Curves.Hyperelliptic.Readings.PreparedControlledPrimitiveRequests.IndicesAbove minimum requests)
    (index : Fin parents.length) : minimum ≤ (requests.get index).request.index := by
  induction requests with
  | nil => exact Fin.elim0 index
  | cons request tail ih =>
      refine Fin.cases ?_ ?_ index
      · exact above.1
      · intro position
        exact ih above.2 position

/-- Each original request coefficient is below the maximum of its whole retained bank. -/
private theorem coefficient_get_le {requests : RequestedParents localCount target parents}
    (index : Fin parents.length) :
    PreparedPrimitiveChargeBounds.localCoefficient (requests.get index) ≤
      PreparedPrimitiveChargeBounds.coefficientMaximum requests := by
  induction requests with
  | nil => exact Fin.elim0 index
  | cons request tail ih =>
      refine Fin.cases ?_ ?_ index
      · exact Data.Rat.Fraction.Order.Basic.le_max_left _ _
      · intro position
        exact (ih position).trans (Data.Rat.Fraction.Order.Basic.le_max_right _ _)

/-- The actual zero-numerator request radius is strictly paid by the controlled coefficient target.

The numerator-one bound is read from the same request and its original start
containment. The bank maximum pays that request at its actual selected index.
-/
theorem controlledRadius_lt {coefficientTarget : Rational} {minimum : Nat}
    (controlled : ControlledParents parents localCount target coefficientTarget minimum)
    (sameRequests : requests = controlled.requests) (zero : basis.exponent = 0)
    (index : Fin parents.length) :
    quarterRadius
      (requests.get index).neighborhood.inverseErrorScale (requests.get index).request.index < coefficientTarget := by
  let request := requests.get index
  have inside : request.neighborhood.box.Contains ((parents[index.val]'index.isLt).edge.point 0) := by
    rw [request.neighborhood_eq]
    exact request.patch.start_inside localCount
  have numerator := request.request.numerator_le _ inside
  rw [PreparedPrimitiveSamples.differentialNumerator_eval, zero, pow_zero] at numerator
  change (1 : Rational) ≤ request.request.numeratorBound at numerator
  have oneMul (value : Rational) : 1 * value = value :=
    (Data.Rat.Fraction.Field.mul_comm 1 value).trans (Data.Rat.Fraction.Field.mul_one_direct value)
  have enlarged : request.request.numeratorBound ≤ 4 * request.request.numeratorBound := by
    have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct
      (by decide +kernel : (1 : Rational) ≤ 4) request.request.numerator_nonnegative
    exact (oneMul _).symm.trans_le scaled
  have radiusNonnegative := quarterRadius_nonneg
    request.neighborhood.inverseErrorScale_positive.le request.request.index
  have radiusLe : quarterRadius
      request.neighborhood.inverseErrorScale request.request.index ≤
        PreparedPrimitiveChargeBounds.localCoefficient request := by
    change _ ≤ 4 * request.request.numeratorBound * _
    calc
      _ = 1 * quarterRadius
          request.neighborhood.inverseErrorScale request.request.index := (oneMul _).symm
      _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_right_direct
        (numerator.trans enlarged) radiusNonnegative
  have coefficientPaid : PreparedPrimitiveChargeBounds.localCoefficient request <
      coefficientTarget := by
    have maximumPaid : PreparedPrimitiveChargeBounds.coefficientMaximum requests <
        coefficientTarget := by
      rw [sameRequests]
      exact controlled.coefficient_accurate
    exact (coefficient_get_le (requests := requests) index).trans_lt maximumPaid
  exact radiusLe.trans_lt coefficientPaid

/-- The actual physical split and its selected scalar minimum are paid by the early controlled request.

The comparison is the one stored at the given parent and interval occurrence.
The count ceiling covers its physical split only; the connector splits keep
their independently selected actual-count budget.
-/
theorem physicalSplit_controlled_stages {coefficientTarget : Rational} {minimum : Nat}
    (controlled : ControlledParents parents localCount target coefficientTarget (max minimum budgets.index))
    (sameRequests : requests = controlled.requests) (index : Fin parents.length)
    (position : Fin (splits.partitionAt index).intervals.length) :
    let actual := PrimitiveFragmentCells.regularAt (requests.get index) (located.fragmentsAt index)
      (located.classificationsAt faces classified index)
      (located.comparisonsAt requests classified kept.compared index) position
      (DependentProduct.get (splits.partitionAt index).intervals
        (DependentProduct.get parents regular index) position).val
      (DependentProduct.get (splits.partitionAt index).intervals
        (DependentProduct.get parents regular index) position).property
    actual.compared.split.count ≤ 2 * FaceDomainBank.stepsBound domains + 5 ∧
      (actual.compared.scalarBudget budgets).certificate.minimumIndex ≤ (requests.get index).request.index := by
  refine ⟨physicalSplit_count_le kept index position, ?_⟩
  have selected := (PrimitiveFragmentCells.regularAt (requests.get index) (located.fragmentsAt index)
    (located.classificationsAt faces classified index)
    (located.comparisonsAt requests classified kept.compared index) position
    (DependentProduct.get (splits.partitionAt index).intervals
      (DependentProduct.get parents regular index) position).val
    (DependentProduct.get (splits.partitionAt index).intervals
      (DependentProduct.get parents regular index) position).property).compared.scalarBudget_minimum_le budgets
  have above : max minimum budgets.index ≤ (requests.get index).request.index := by
    rw [sameRequests]
    exact indicesAbove_get controlled.indices_ge index
  exact selected.trans ((Data.Nat.Order.le_max_right _ _).trans above)

/-- Each actual physical piece pays its analytic residual from the original controlled request.

The selected crop's scalar certificate supplies the allowance; the source
floor follows from the same controlled request bank. The common face stage
and bounds are read from the actual retained face entry.
-/
theorem physicalPiece_controlled_analytic_lt {coefficientTarget : Rational} {minimum : Nat}
    (controlled : ControlledParents parents localCount target coefficientTarget (max minimum budgets.index))
    (sameRequests : requests = controlled.requests) (index : Fin parents.length)
    (position : Fin (splits.partitionAt index).intervals.length) :
    let fragment := (located.fragmentsAt index).fragmentAt position
    let actual := PrimitiveFragmentCells.regularAt (requests.get index) (located.fragmentsAt index)
      (located.classificationsAt faces classified index)
      (located.comparisonsAt requests classified kept.compared index) position
      (DependentProduct.get (splits.partitionAt index).intervals
        (DependentProduct.get parents regular index) position).val
      (DependentProduct.get (splits.partitionAt index).intervals
        (DependentProduct.get parents regular index) position).property
    let face := bank.entry kept budgets tolerance positive index position
    ∀ piece : RectangularSegmentSplitting.SegmentPiece
      actual.compared.domain.geometry fragment.first fragment.last,
      2 * (requests.get index).facePieceCharge actual.compared.domain face.prepared.shared.bounds piece
        face.prepared.budget.grid.index < (actual.compared.scalarBudget budgets).certificate.perFragment / 2 := by
  dsimp only
  intro piece
  have stage := (physicalSplit_controlled_stages kept budgets controlled sameRequests index position).2
  exact physicalPiece_analytic_lt
    (prepared := (bank.entry kept budgets tolerance positive index position).prepared) stage piece

/-- The complete retained physical residual meets its original early scalar target.

The scalar bank uses the whole-domain physical split ceiling. Its actual
controlled requests pay the selected analytic floor; both physical count
factors are derived from the same crop comparison. Connector counts are paid
separately by the retained common-reading preparation.
-/
theorem physicalBound_controlled_lt {scalarTarget coefficientTarget : Rational} {minimum : Nat}
    (scalarBank : FaceScalarBudgets basis (2 * FaceDomainBank.stepsBound domains + 5) scalarTarget domains)
    (faceBank : FaceBank kept scalarBank tolerance positive)
    (controlled : ControlledParents parents localCount target coefficientTarget (max minimum scalarBank.index))
    (sameRequests : requests = controlled.requests) (index : Fin parents.length)
    (position : Fin (splits.partitionAt index).intervals.length) :
    (faceBank.entry kept scalarBank tolerance positive index position).jumps.bound < scalarTarget := by
  have stages := physicalSplit_controlled_stages kept scalarBank controlled sameRequests index position
  exact (faceBank.entry kept scalarBank tolerance positive index position).jumps.bound_lt stages.1 stages.2

/-- The actual numerical face replacement sum in the original occurrence order. -/
@[expose] def faceIntegral : Canonical := sumFin (fun index : Fin parents.length =>
  sumFin (fun position : Fin (splits.partitionAt index).intervals.length =>
    let face := bank.entry kept budgets tolerance positive index position
    face.requested.lowerRequest.integralSample + face.requested.upperRequest.integralSample))

/-- The actual common primitive increment at one retained crop occurrence. -/
@[expose] def commonIncrement (index : Fin parents.length)
    (position : Fin (splits.partitionAt index).intervals.length) : Canonical :=
  let face := bank.entry kept budgets tolerance positive index position
  let fragment := (located.fragmentsAt index).fragmentAt position
  atPoint face.observed.shared.readings fragment.last - atPoint face.observed.shared.readings fragment.first

/-- The original physical primitive increment at one retained crop occurrence. -/
@[expose] def physicalIncrement (_bank : FaceBank kept budgets tolerance positive) (index : Fin parents.length)
    (position : Fin (splits.partitionAt index).intervals.length) : Canonical :=
  let fragment := (located.fragmentsAt index).fragmentAt position
  (requests.get index).request.model.primitive.value.eval fragment.last -
    (requests.get index).request.model.primitive.value.eval fragment.first

/-- The two actual endpoint mismatches and common increment recover each physical increment. -/
theorem physicalIncrement_eq (index : Fin parents.length)
    (position : Fin (splits.partitionAt index).intervals.length) :
    bank.physicalIncrement kept budgets tolerance positive index position =
      (bank.entry kept budgets tolerance positive index position).jumps.source +
        bank.commonIncrement kept budgets tolerance positive index position +
        (bank.entry kept budgets tolerance positive index position).jumps.target := by
  exact (bank.entry kept budgets tolerance positive index position).jumps.physical_increment

/-- Sum the original physical primitive increments in retained parent and crop order. -/
@[expose] def physicalIncrements : Canonical := sumFin (fun index : Fin parents.length =>
  sumFin (fun position : Fin (splits.partitionAt index).intervals.length =>
    bank.physicalIncrement kept budgets tolerance positive index position))

/-- Sum the actual common increments and the two separate primitive mismatches in crop order. -/
@[expose] def decomposedIncrements : Canonical := sumFin (fun index : Fin parents.length =>
  sumFin (fun position : Fin (splits.partitionAt index).intervals.length =>
    (bank.entry kept budgets tolerance positive index position).jumps.source +
      bank.commonIncrement kept budgets tolerance positive index position +
      (bank.entry kept budgets tolerance positive index position).jumps.target))

/-- The complete ordered physical increment fold retains both actual endpoint mismatches at every crop. -/
theorem physicalIncrements_eq : bank.physicalIncrements kept budgets tolerance positive =
    bank.decomposedIncrements kept budgets tolerance positive := by
  apply sumFin_congr
  intro index
  apply sumFin_congr
  intro position
  exact bank.physicalIncrement_eq kept budgets tolerance positive index position

/-- The original restricted value-zero source integrals in that same occurrence order. -/
@[expose] def valueZeroIntegral : Canonical := sumFin (fun index : Fin parents.length =>
  sumFin (fun position : Fin (splits.partitionAt index).intervals.length =>
    ((models.entry index position).cell 0).integralSample))

/-- The retained axis walk gives an endpoint chain on its actual ordered edges. -/
private theorem axisWalk_chain {intervals : List Geometry.Rectangle.Partition.PreparedAxisPartitions.Interval}
    {start finish : Rational}
    (walk : Polynomial.Geometry.Grid.AxisWalks.IncreasingWalk intervals start finish) :
    Integration.Partition.Interval.Chain start finish
      (walk.edges.map fun interval => ⟨interval.lower, interval.upper⟩) := by
  induction walk with
  | nil point => exact .nil point
  | cons interval member tail ih => exact .cons ih

/-- The retained restrictions on one actual parent recover its original value-zero cell integral.

The interval chain comes from the same partition walk, and each summand
reads the existing restriction cache at its original occurrence.
-/
theorem valueZero_parent_sum (index : Fin parents.length) :
    sumFin (fun position : Fin (splits.partitionAt index).intervals.length =>
      ((models.entry index position).cell 0).integralSample) =
        ((prepared.entry index).preparation.cell.models.cell 0).integralSample := by
  let partition := splits.partitionAt index
  let intervals := fun position : Fin partition.intervals.length =>
    (⟨(partition.intervals[position.val]'position.isLt).lower,
      (partition.intervals[position.val]'position.isLt).upper⟩ : Integration.Partition.Interval)
  have chain : Integration.Partition.Interval.Chain 0 1 (List.ofFn intervals) := by
    have actual := axisWalk_chain partition.walk
    rw [partition.walk_edges] at actual
    have equal := congrArg (List.map (fun interval : Geometry.Rectangle.Partition.PreparedAxisPartitions.Interval =>
      (⟨interval.lower, interval.upper⟩ : Integration.Partition.Interval)))
      (Data.List.OfFn.Basic.ofFn_getElem partition.intervals)
    rw [Data.List.OfFn.Basic.map_ofFn] at equal
    dsimp only [intervals, Function.comp_def] at equal ⊢
    rw [equal]
    exact actual
  exact Integration.Polynomial.Gaussian.Cell.Restriction.integralSample_sum_unit
    ((prepared.entry index).preparation.cell.models.cell 0) intervals
    (fun position => (models.entry index position).channelCache 0) chain

/-- The actual ordered crop sum is the original prepared parent source integral.

Every partition restriction uses its retained cache. The chain and source
owners are unchanged, including the empty outer parent word.
-/
theorem valueZeroIntegral_eq_source {start finish : LiftedPoint 2}
    (chain : PreparedDirectDyadicRefinements.CenteredPathChain parents
      (start := start) (finish := finish)) :
    valueZeroIntegral prepared row models =
      (Integration.Polynomial.Gaussian.Path.Basic.PathModel.mk
        ((PreparedParents.sources covered prepared chain).cells 0)).integralSample := by
  rw [PreparedParents.integralSample_eq_sumFin covered prepared chain 0]
  exact Algebra.FiniteSum.Fin.sumFin_congr (valueZero_parent_sum prepared row models)

/-- Two independently prepared crop sums obey their actual source-stage comparison bound.

Both source products use the same covered parents and ordered chain, but
retain independent target paths, stages, floors and restriction caches.
The bound is derived from their original local allowances and parent costs.
-/
theorem valueZeroIntegral_difference_le
    {otherStart otherFinish : LiftedPoint 2} {otherPath : LiftedPath 2 otherStart otherFinish}
    {otherStage otherFloor : Nat} {otherTargets : CellEndpoints.Targets otherPath otherStage}
    (other : PreparedParents covered otherFloor otherTargets)
    (otherModels : CropModels (splits := splits) covered other row)
    {start finish : LiftedPoint 2}
    (chain : PreparedDirectDyadicRefinements.CenteredPathChain parents
      (start := start) (finish := finish)) :
    Norm.Basic.normSq (valueZeroIntegral prepared row models - valueZeroIntegral other row otherModels) ≤
      16 * (sourceTargets.localBound + otherTargets.localBound) *
        (parents.length : Rational) * PreparedParents.displacementCost parents := by
  rw [valueZeroIntegral_eq_source prepared row models chain,
    valueZeroIntegral_eq_source other row otherModels chain]
  exact PreparedParents.integral_difference_le covered prepared other chain 0

/-- Two actual source preparations above a common stage obey its geometric allowance.

The original path and covered parent word are retained, while each source
and its restriction caches have their own stage and preparation floor.
-/
theorem valueZeroIntegral_later_le {firstStage lastStage firstFloor lastFloor : Nat}
    (first : PreparedParents covered firstFloor (CellEndpoints.Targets.build original firstStage))
    (last : PreparedParents covered lastFloor (CellEndpoints.Targets.build original lastStage))
    (firstModels : CropModels (splits := splits) covered first row)
    (lastModels : CropModels (splits := splits) covered last row)
    {start finish : LiftedPoint 2}
    (chain : PreparedDirectDyadicRefinements.CenteredPathChain parents
      (start := start) (finish := finish)) (earlier : Nat)
    (firstAfter : earlier ≤ firstStage) (lastAfter : earlier ≤ lastStage) :
    Norm.Basic.normSq (valueZeroIntegral first row firstModels - valueZeroIntegral last row lastModels) ≤
      quarterRadius (PreparedParents.errorScale parents) earlier := by
  let common := CellEndpoints.Targets.build original earlier
  let firstTargets := CellEndpoints.Targets.build original firstStage
  let lastTargets := CellEndpoints.Targets.build original lastStage
  have firstOrder : firstTargets.localBound ≤ common.localBound := common.localBound_antitone firstTargets firstAfter
  have lastOrder : lastTargets.localBound ≤ common.localBound := common.localBound_antitone lastTargets lastAfter
  have localSum : firstTargets.localBound + lastTargets.localBound ≤ 2 * common.localBound :=
    (Data.Rat.Fraction.Order.Arithmetic.add_le_add_direct firstOrder lastOrder).trans_eq (by ring1)
  have geometryNonnegative : 0 ≤ (parents.length : Rational) * PreparedParents.displacementCost parents :=
    Data.Rat.Fraction.Order.Arithmetic.mul_nonneg_direct
      (Data.Rat.Fraction.Cast.Order.natCast_le_direct (m := 0) (n := parents.length) (Nat.zero_le parents.length))
      (PreparedParents.displacementCost_nonnegative parents)
  have scaled := Data.Rat.Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Data.Rat.Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct localSum
      (by decide +kernel : (0 : Rational) ≤ 16))
    geometryNonnegative
  calc
    _ ≤ 16 * (firstTargets.localBound + lastTargets.localBound) *
        (parents.length : Rational) * PreparedParents.displacementCost parents :=
      valueZeroIntegral_difference_le first row firstModels last lastModels chain
    _ = (16 * (firstTargets.localBound + lastTargets.localBound)) *
        ((parents.length : Rational) * PreparedParents.displacementCost parents) := by ring1
    _ ≤ (16 * (2 * common.localBound)) *
        ((parents.length : Rational) * PreparedParents.displacementCost parents) := scaled
    _ = PreparedParents.errorScale parents * common.localBound := by unfold PreparedParents.errorScale; ring1
    _ ≤ _ := common.mul_localBound_le_quarterRadius
      (PreparedParents.errorScale parents) (PreparedParents.errorScale_nonnegative parents)

end FaceBank

end Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

end
