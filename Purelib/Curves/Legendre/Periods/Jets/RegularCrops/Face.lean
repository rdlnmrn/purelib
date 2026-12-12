module

public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops
public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.ParentOccurrence.Face

/-! # Shared face readings on the actual ordered crop word

Each literal parent and partition interval acquires its own complete shared
face-reading and primitive-jump cache. The original nested occurrence order,
including repeated and stationary pieces, remains the indexing owner.
-/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

open Purelib
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.ScalarBudgets.BranchCellBank (FaceScalarBudgets)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits (PrimitiveAxes PrimitiveSplits)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells
open Purelib.Curves.Legendre.Periods
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.List (DependentProduct)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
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

/-- A complete common-reading and primitive-jump cache at each original crop occurrence. -/
@[expose] def FaceBank : Type _ :=
  DependentProduct parents (fun index =>
    DependentProduct (splits.partitionAt index).intervals (fun position =>
      (kept.leaf index position).FaceReadings budgets tolerance positive))

/-- Prepare and observe the actual crops in their retained nested occurrence order. -/
def faceBank : FaceBank kept budgets tolerance positive :=
  DependentProduct.ofFn parents (fun index =>
    DependentProduct.ofFn (splits.partitionAt index).intervals (fun position =>
      (kept.leaf index position).faceReadings budgets tolerance positive))

namespace FaceBank

/-- Read one retained crop's complete numerical and primitive-jump bank. -/
@[expose] def entry (bank : FaceBank kept budgets tolerance positive) (index : Fin parents.length)
    (position : Fin (splits.partitionAt index).intervals.length) :
    (kept.leaf index position).FaceReadings budgets tolerance positive :=
  DependentProduct.get (splits.partitionAt index).intervals (DependentProduct.get parents bank index) position

/-- The actual retained face/source discrepancy and its computed primitive charge. -/
@[expose] def ValueZeroBound
    {covered : Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh.CoveredParents localCount parents}
    (prepared : PreparedParents covered floor sourceTargets) (row : Row)
    (models : CropModels (splits := splits) covered prepared row)
    (bank : FaceBank kept budgets tolerance positive) (index : Fin parents.length)
    (position : Fin (splits.partitionAt index).intervals.length)
    (same : (requests.get index).patch = (covered.entry index).1)
    (zero : basis.exponent = 0) : Prop :=
    let interval := (splits.partitionAt index).intervals[position.val]'position.isLt
    let request := requests.get index
    let source := prepared.entry index
    let primitive := Eq.mp (congrArg (fun patch =>
      Purelib.Curves.Hyperelliptic.Normalization.InverseRootPrimitive.PrimitiveModel (patch.neighborhood localCount)
        request.request.index (Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples.differentialNumerator
          basis)) same)
      request.patchPrimitive
    let face := bank.entry kept budgets tolerance positive index position
    Norm.Basic.normSq ((face.requested.lowerRequest.integralSample + face.requested.upperRequest.integralSample) -
      ((models.entry index position).cell 0).integralSample) ≤
      2 * (2 * (face.jumps.bound + tolerance) +
        2 * (source.preparation.query.valueZero_primitiveComparison frame basis zero
          (source.primitiveView primitive)).bound * (interval.upper - interval.lower) ^ 2)

/-- Compare a retained crop's face readings with its original covered source model.

The supplied patch incidence is established by the acquisition factory of
the particular request bank. Both banks and the restriction remain the
given occurrence-indexed data; the bound does not pay their ordered sum.
-/
theorem valueZero_error_le
    {covered : Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh.CoveredParents localCount parents}
    (prepared : PreparedParents covered floor sourceTargets) (row : Row)
    (models : CropModels (splits := splits) covered prepared row)
    (bank : FaceBank kept budgets tolerance positive) (index : Fin parents.length)
    (position : Fin (splits.partitionAt index).intervals.length)
    (same : (requests.get index).patch = (covered.entry index).1)
    (zero : basis.exponent = 0) :
    ValueZeroBound kept budgets tolerance positive prepared row models bank index position same zero := by
  exact (kept.leaf index position).face_valueZero_of_patch budgets
    (bank.entry kept budgets tolerance positive index position) (prepared.entry index) same zero row
    (models.entry index position)

end FaceBank

end Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

end
