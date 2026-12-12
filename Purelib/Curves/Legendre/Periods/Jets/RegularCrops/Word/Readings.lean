module

public import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Face.Word
import Purelib.Curves.Legendre.Periods.Jets.RegularCrops.Face.Joins

/-! # Readback of retained closed crop gaps -/

public section

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

open Purelib
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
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

open Purelib.Data.Vector (DependentVector)
open Purelib.Curves.Hyperelliptic.Readings.RectangularPointReadings (PointReadings)
open PrimitiveFragmentCell.RegularRequest.UpperEndpoint.CommonReadings (Preparation)

open ParentOccurrence.CroppedLeaf (EndpointReadings)

namespace FaceBank

variable (kept : RegularCrops located classified regular requests occurrences domains)
variable {fragments : Nat} {scalarTarget tolerance : Rational} {positive : 0 < tolerance}
variable (budgets : FaceScalarBudgets basis fragments scalarTarget domains)
variable (bank : FaceBank kept budgets tolerance positive) (views : EndpointBank kept budgets bank)
/-- The stored endpoint bank returns the same original crop endpoint reading. -/
theorem endpoints_entry (index : Fin parents.length)
    (position : Fin (splits.partitionAt index).intervals.length) (slot : Fin 2) :
    ((endpoints kept budgets bank).entry kept budgets bank index position).values slot =
      (endpointReadings kept budgets bank index position).values slot := by
  change (DependentProduct.get (splits.partitionAt index).intervals
    (DependentProduct.get parents
      (DependentProduct.ofFn parents (fun i =>
        DependentProduct.ofFn (splits.partitionAt i).intervals
          (fun j => endpointReadings kept budgets bank i j))) index) position).values slot = _
  have outer := DependentProduct.get_ofFn parents (fun i =>
    DependentProduct.ofFn (splits.partitionAt i).intervals
      (fun j => endpointReadings kept budgets bank i j)) index
  have inner := DependentProduct.get_ofFn (splits.partitionAt index).intervals
    (fun j => endpointReadings kept budgets bank index j) position
  exact (congrArg (fun row => (DependentProduct.get (splits.partitionAt index).intervals row position).values slot)
    outer).trans (congrArg (fun reading => reading.values slot) inner)

/-- Each stored endpoint slot reads the original common primitive bank at that point. -/
theorem endpoints_value (index : Fin parents.length)
    (position : Fin (splits.partitionAt index).intervals.length) (slot : Fin 2) :
    ((endpoints kept budgets bank).entry kept budgets bank index position).values slot =
      atPoint (bank.entry kept budgets tolerance positive index position).observed.shared.readings
        (Preparation.endpointPoints (fragment := (located.fragmentsAt index).fragmentAt position) slot) := by
  exact (endpoints_entry kept budgets bank index position slot).trans
    ((bank.entry kept budgets tolerance positive index position).prepared.endpointReadings_value
      (bank.entry kept budgets tolerance positive index position).observed.numerics
      (bank.entry kept budgets tolerance positive index position).observed.shared slot)

/-- The two stored endpoint roles recover the same common primitive increment. -/
theorem endpoints_increment (index : Fin parents.length)
    (position : Fin (splits.partitionAt index).intervals.length) :
    ((endpoints kept budgets bank).entry kept budgets bank index position).values 1 -
      ((endpoints kept budgets bank).entry kept budgets bank index position).values 0 =
      bank.commonIncrement kept budgets tolerance positive index position := by
  exact congrArg₂ (fun left right : Canonical => left - right)
    (endpoints_value kept budgets bank index position 1) (endpoints_value kept budgets bank index position 0)

end FaceBank
end Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents.Trace.Physical.Spine.Sources.RegularCrops

end
