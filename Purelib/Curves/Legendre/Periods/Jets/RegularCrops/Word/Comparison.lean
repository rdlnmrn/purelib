module

public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Word.Requested
import Purelib.Tactic.Ring

/-! # Paid physical and closed-gap comparison -/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

open Purelib
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_add)
open Purelib.Approximation.Rational.Budget
open Purelib.Curves.Hyperelliptic.Readings.PreparedControlledPrimitiveRequests (ControlledParents)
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
variable {parent : CenteredEdge (Fibre.frameCurve frame) basis}
variable {remaining : List (CenteredEdge (Fibre.frameCurve frame) basis)}
variable {splits : PrimitiveSplits axes (parent :: remaining)}
variable {located : LocatedPrimitiveSplits axes splits}
variable {classified : LocatedPrimitiveSplits.Classifications faces located}
variable {regular : LocatedPrimitiveSplits.RegularLocations located faces classified}
variable {localCount : Nat} {target : Rational} {requests : RequestedParents localCount target (parent :: remaining)}
variable {occurrences : DependentProduct (parent :: remaining) (fun index =>
  ParentOccurrence (frame := frame) (basis := basis) (count := count) (floor := floor)
    (sheet := sheet) (targets := targets) ((parent :: remaining)[index.val]'index.isLt))}
variable {domains : FaceDomainBank frames faces.regulars}
open Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements (CenteredPathChain)
open Purelib.Curves.Hyperelliptic.Topology.PreparedRefinementRootChains (RootChain Named)

open Purelib.Data.Vector (DependentVector)
open Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings (PointReadings)
open PrimitiveFragmentCell.RegularRequest.UpperEndpoint.CommonReadings (Preparation)

open ParentOccurrence.CroppedLeaf (EndpointReadings)

namespace FaceBank

variable (kept : RegularCrops located classified regular requests occurrences domains)
variable (banked : ParentBank (kept := kept))
variable {root : Named} {point : LiftedPoint 2}
variable (geometry : CenteredPathChain (parent :: remaining) (start := point) (finish := point))
variable (roots : RootChain (parent :: remaining) root root)
variable (joined : ParentBank.ClosedJoins (banked := banked) (geometry := geometry) (roots := roots))

/-- The retained closed gap total approximates the actual physical increments.

Controlled original requests pay both actual endpoint mismatches for every
ordered crop. The gap total retains the internal, adjacent and literal closing
joins from the given cache.
-/
theorem ClosedGaps.physicalIncrements_controlled_lt
    (requested : Rational) (requestedPositive : 0 < requested) {requestMinimum : Nat}
    (scalarBank : FaceScalarBudgets basis (2 * FaceDomainBank.stepsBound domains + 5)
      (valueZeroFaceTolerance (splits := splits) requested / 16) domains)
    (faceBank : FaceBank kept scalarBank (valueZeroFaceTolerance (splits := splits) requested)
      (valueZeroFaceTolerance_positive requestedPositive))
    (controlled : ControlledParents (parent :: remaining) localCount target
      (valueZeroCoefficientTarget (splits := splits) requested) (max requestMinimum scalarBank.index))
    (sameRequests : requests = controlled.requests)
    (gaps : ClosedGaps kept scalarBank faceBank (endpoints kept scalarBank faceBank)
      banked geometry roots joined) :
    Norm.Basic.normSq (faceBank.physicalIncrements kept scalarBank
      (valueZeroFaceTolerance (splits := splits) requested)
      (valueZeroFaceTolerance_positive requestedPositive) - gaps.total) < requested := by
  have rearrange (a b : Canonical) : (a + b) - a = b := by ring1
  have equation := congrArg (fun value : Canonical => value - gaps.total)
    (gaps.physicalIncrements_nonempty kept scalarBank faceBank banked geometry roots joined)
  have mismatch := equation.trans (rearrange _ _)
  rw [mismatch]
  exact primitiveMismatch_controlled_lt kept requested requestedPositive scalarBank faceBank controlled sameRequests

end FaceBank
end Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

end
