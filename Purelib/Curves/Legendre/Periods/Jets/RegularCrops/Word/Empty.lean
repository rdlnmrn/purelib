module

public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Word.Scalar
import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Face.ClosedWord

/-! # Empty retained crop gap sums -/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

open Purelib
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_zero)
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
variable {splits : PrimitiveSplits axes ([] : List (CenteredEdge (Fibre.frameCurve frame) basis))}
variable {located : LocatedPrimitiveSplits axes splits}
variable {classified : LocatedPrimitiveSplits.Classifications faces located}
variable {regular : LocatedPrimitiveSplits.RegularLocations located faces classified}
variable {localCount : Nat} {target : Rational}
variable {requests : RequestedParents localCount target ([] : List (CenteredEdge (Fibre.frameCurve frame) basis))}
variable {occurrences : DependentProduct ([] : List (CenteredEdge (Fibre.frameCurve frame) basis)) (fun index =>
  ParentOccurrence (frame := frame) (basis := basis) (count := count) (floor := floor)
    (sheet := sheet) (targets := targets)
    (([] : List (CenteredEdge (Fibre.frameCurve frame) basis))[index.val]'index.isLt))}
variable {domains : FaceDomainBank frames faces.regulars}
open Purelib.Curves.Hyperelliptic.Integration.PreparedDirectDyadicRefinements (CenteredPathChain)
open Purelib.Curves.Hyperelliptic.Topology.PreparedRefinementRootChains (RootChain Named)

open Purelib.Data.Vector (DependentVector)
open Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings (PointReadings)
open PrimitiveFragmentCell.RegularRequest.UpperEndpoint.CommonReadings (Preparation)

open ParentOccurrence.CroppedLeaf (EndpointReadings)

namespace FaceBank

variable (kept : RegularCrops located classified regular requests occurrences domains)
variable {fragments : Nat} {scalarTarget tolerance : Rational} {positive : 0 < tolerance}
variable (budgets : FaceScalarBudgets basis fragments scalarTarget domains)
variable (bank : FaceBank kept budgets tolerance positive) (views : EndpointBank kept budgets bank)
variable (banked : ParentBank (kept := kept))
variable {root : Named} {point : LiftedPoint 2}
variable (geometry : CenteredPathChain ([] : List (CenteredEdge (Fibre.frameCurve frame) basis))
  (start := point) (finish := point))
variable (roots : RootChain ([] : List (CenteredEdge (Fibre.frameCurve frame) basis)) root root)
variable (joined : ParentBank.ClosedJoins (banked := banked) (geometry := geometry) (roots := roots))

/-- The internal gap total of the genuine empty parent word is zero. -/
theorem ClosedGaps.internalTotal_empty
    (gaps : ClosedGaps kept budgets bank views banked geometry roots joined) :
    gaps.internalTotal = 0 := by
  rfl

/-- The adjacent gap total of the genuine empty parent word is zero. -/
theorem ClosedGaps.adjacentTotal_empty
    (gaps : ClosedGaps kept budgets bank views banked geometry roots joined) :
    gaps.adjacentTotal = 0 := by
  rfl

/-- The empty closing scalar is zero while the cache retains its root comparison. -/
theorem ClosedGaps.closing_empty
    (gaps : ClosedGaps kept budgets bank views banked geometry roots joined) :
    gaps.2.2.value = 0 := by
  rfl

/-- The retained empty word has zero gap total and keeps its empty-root witness. -/
theorem ClosedGaps.total_empty
    (gaps : ClosedGaps kept budgets bank views banked geometry roots joined) :
    gaps.total = 0 := by
  have expansion : gaps.total = (gaps.internalTotal + gaps.adjacentTotal) + gaps.2.2.value := rfl
  exact expansion.trans ((congrArg₂ (fun a b : Canonical => a + b)
    (congrArg₂ (fun a b : Canonical => a + b)
      (gaps.internalTotal_empty kept budgets bank views banked geometry roots joined)
      (gaps.adjacentTotal_empty kept budgets bank views banked geometry roots joined))
    (gaps.closing_empty kept budgets bank views banked geometry roots joined)).trans (by decide +kernel))

end FaceBank
end Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

end
