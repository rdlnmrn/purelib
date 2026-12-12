module

public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Word.Programme
import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Word.Empty

/-! # Empty paid programme readings -/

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

/-- The retained source integral of an empty parent word is zero. -/
theorem ValueZeroProgrammePreparation.sourceValue_empty
    (covered : CoveredParents localCount ([] : List (CenteredEdge (Fibre.frameCurve frame) basis)))
    (domains : FaceDomainBank frames faces.regulars) (requested : Rational) (positive : 0 < requested)
    (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains requested positive sourceMinimum requestMinimum) (row : Row) :
    paid.sourceValue covered domains requested positive sourceMinimum requestMinimum row = 0 := by
  rfl

/-- The retained physical increment fold of an empty parent word is zero. -/
theorem ValueZeroProgrammePreparation.physicalValue_empty
    (covered : CoveredParents localCount ([] : List (CenteredEdge (Fibre.frameCurve frame) basis)))
    (domains : FaceDomainBank frames faces.regulars) (requested : Rational) (positive : 0 < requested)
    (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains requested positive sourceMinimum requestMinimum) :
    paid.physicalValue covered domains requested positive sourceMinimum requestMinimum = 0 := by
  rfl

/-- The actual empty gap cache has zero scalar total and retains its root witness. -/
theorem ValueZeroProgrammePreparation.gapValue_empty
    (covered : CoveredParents localCount ([] : List (CenteredEdge (Fibre.frameCurve frame) basis)))
    (domains : FaceDomainBank frames faces.regulars) (requested : Rational) (positive : 0 < requested)
    (sourceMinimum requestMinimum : Nat)
    (paid : ValueZeroProgrammePreparation (located := located) (classified := classified) (regular := regular)
      (occurrences := occurrences) covered domains requested positive sourceMinimum requestMinimum)
    {point : LiftedPoint 2} {root : Named}
    (geometry : CenteredPathChain ([] : List (CenteredEdge (Fibre.frameCurve frame) basis))
      (start := point) (finish := point))
    (roots : RootChain ([] : List (CenteredEdge (Fibre.frameCurve frame) basis)) root root) :
    paid.gapValue covered domains requested positive sourceMinimum requestMinimum geometry roots = 0 := by
  let readings := paid.2.2.val.2.val
  let joined := paid.closedJoins covered domains requested positive sourceMinimum requestMinimum geometry roots
  let gaps := paid.closedGaps covered domains requested positive sourceMinimum requestMinimum geometry roots
  exact gaps.total_empty readings.crops readings.budgets readings.faceBank
    (FaceBank.endpoints readings.crops readings.budgets readings.faceBank) joined.1 geometry roots joined.2

end FaceBank
end Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

end
