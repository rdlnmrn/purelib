module

public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Face.Integral
public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.BoundaryJoins
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.Comparison.Endpoints.CommonReadings.Entries

/-! # Closed joins on controlled crop readings

The original join constructors run on the same controlled crop owners as the
retained common face readings. The join construction does not pay primitive gaps.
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
open Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements (CenteredPathChain)
open Purelib.Curves.Hyperelliptic.Topology.PreparedRefinementRootChains (RootChain Named)

namespace FaceBank

/-- Read both physical endpoint slots on the exact common bank retained for one crop. -/
@[expose] def endpointReadings (kept : RegularCrops located classified regular requests occurrences domains)
    {fragments : Nat} {scalarTarget tolerance : Rational} {positive : 0 < tolerance}
    (budgets : FaceScalarBudgets basis fragments scalarTarget domains)
    (bank : FaceBank kept budgets tolerance positive) (index : Fin parents.length)
    (position : Fin (splits.partitionAt index).intervals.length) :=
  let face := bank.entry kept budgets tolerance positive index position
  face.prepared.endpointReadings face.observed.numerics face.observed.shared

variable (domains : FaceDomainBank frames faces.regulars)
variable (requested requestTarget coefficientTarget : Rational)
variable (requestedPositive : 0 < requested) (minimum : Nat)
variable (readings : ValueZeroReadings (localCount := localCount) (located := located)
  (classified := classified) (regular := regular) (occurrences := occurrences)
  domains requested requestTarget coefficientTarget requestedPositive minimum)
/-- Index both endpoint roles for every crop on the supplied controlled reading bank. -/
def ValueZeroReadings.endpointBank :=
  DependentProduct.ofFn parents (fun index =>
    DependentProduct.ofFn (splits.partitionAt index).intervals (fun position =>
      endpointReadings readings.crops readings.budgets readings.faceBank index position))

variable {point : LiftedPoint 2} {root : Named}
variable (geometry : CenteredPathChain parents (start := point) (finish := point))
variable (roots : RootChain parents root root)

/-- The original internal, adjacent and closing joins on the given controlled crop bank.

The retained bank and joins refer to the very same fresh crops and their
original occurrence and domain owners. An empty parent word retains its
original empty-root outcome.
-/
@[expose] def ValueZeroReadings.ClosedJoins : Type _ :=
  (banked : ParentBank (kept := readings.crops)) ×
    ParentBank.ClosedJoins (kept := readings.crops) (banked := banked) (geometry := geometry) (roots := roots)

/-- Construct the original ordered join caches once on the given controlled crop readings. -/
def ValueZeroReadings.closedJoins : readings.ClosedJoins domains requested requestTarget coefficientTarget
    requestedPositive minimum geometry roots :=
  let banked := parentBank (kept := readings.crops)
  ⟨banked, ParentBank.closedJoins (kept := readings.crops) (banked := banked) (geometry := geometry) (roots := roots)⟩

/-- One quarter of a positive requested tolerance is positive. -/
theorem ValueZeroProgrammePreparation.sharePositive (requested : Rational) (positive : 0 < requested) :
    0 < requested / 4 :=
  Data.Rat.Fraction.Order.Field.div_pos_direct positive (by decide +kernel : (0 : Rational) < 4)

/-- Index the actual endpoint readings stored by the programme preparation. -/
def ValueZeroProgrammePreparation.endpointBank
    (covered : CoveredParents localCount parents) (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains requested requestedPositive sourceMinimum requestMinimum) :=
  let share := requested / 4
  let sharePositive := ValueZeroProgrammePreparation.sharePositive requested requestedPositive
  let readings := paid.2.2.val.2.val
  ValueZeroReadings.endpointBank domains share (valueZeroFaceTolerance (splits := splits) share)
    (valueZeroCoefficientTarget (splits := splits) share) sharePositive requestMinimum readings

/-- Construct joins on the actual fresh readings stored by the programme preparation. -/
def ValueZeroProgrammePreparation.closedJoins
    (covered : CoveredParents localCount parents) (domains : FaceDomainBank frames faces.regulars)
    (requested : Rational) (requestedPositive : 0 < requested) (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains requested requestedPositive sourceMinimum requestMinimum)
    {point : LiftedPoint 2} {root : Named}
    (geometry : CenteredPathChain parents (start := point) (finish := point)) (roots : RootChain parents root root) :=
  let share := requested / 4
  let sharePositive := ValueZeroProgrammePreparation.sharePositive requested requestedPositive
  let readings := paid.2.2.val.2.val
  ValueZeroReadings.closedJoins domains share (valueZeroFaceTolerance (splits := splits) share)
    (valueZeroCoefficientTarget (splits := splits) share) sharePositive requestMinimum readings geometry roots

end FaceBank

end Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

end
