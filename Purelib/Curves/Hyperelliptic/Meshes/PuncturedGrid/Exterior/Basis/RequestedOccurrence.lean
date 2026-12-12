module

public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SharedOccurrenceRuns
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SharedOwnerSchedule
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetRefinement
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OwnerRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentIndices
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentRunSchedule
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PerimeterSamples
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalRunBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.CommonPreparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceCuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest
import Purelib.Integration.Path.NoisyPathArea
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Paths.RectangularDyadicPairedTrace
import Purelib.Curves.Hyperelliptic.Paths.RectangularPerimeterTraces
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Nat.Basic
import Purelib.Approximation.Budget.RequestedLengthBudget
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SideRemainders
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceGeometry
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SegmentSideSources
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Integration.Periods.CenteredBilinearPath
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetSpatialRefinement
import Purelib.Integration.Readings.RectangularObservationAssembly

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

public section

/- Build the retained occurrence runs directly on its requested whole-face mesh. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RequestedOccurrence

open Purelib.Curves
open Purelib.Integration
open Purelib
open Purelib.Curves.Hyperelliptic

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PerimeterSamples

open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SharedHorizontalRuns
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SharedRunBudgets.SharedHorizontalRuns

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SharedOccurrenceRuns

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential : Differentials.Basic.Differential genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}
  {program : PeriodPrograms.ExteriorProgram lifted differential} {prepared :
    SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfacePreparation
    regular domains program}

open Purelib.Integration.InverseModel.RectangularInverseModels

namespace RequestedOccurrenceRuns

variable (retained : Preparation.CommonBasisPreparation prepared)
  {index : Nat} (inputs : retained.Inputs index)
  (outer : Fin prepared.occurrences.length)
  {whole :
    SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.AllSurfacePreparation
    regular domains differential} {previous :
    RegularDomainMeshes.RegularMeshes.CommonCuts domains}
  (selected : SourceCuts whole previous)
  (member : ParentIndices.occurrenceAt prepared.occurrences outer ∈
    whole.occurrences)
  {coarseDepth : Nat} {fixed : (sheet : Fin 2) →
    RegularDomainMeshes.RegularMeshes.Preflights domains sheet} {meshTarget :
    InverseRootPolynomial.Coordinate}
  (request : TwoSheetBilinearRequest.TwoSheetRequest
    (fun sheet => RegularDomainMeshes.RegularMeshes.build domains selected.cuts sheet
      coarseDepth) fixed meshTarget)

/-- Read the very mesh used by the retained occurrence's parent assignment. -/
@[expose] def mesh :=
  (request.entries.get (ParentIndices.occurrenceAt
    prepared.occurrences outer).sideOccurrence.sheet).meshes.entries.get
    (ParentIndices.occurrenceAt prepared.occurrences
      outer).sideOccurrence.position

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RequestedOccurrence.RequestedOccurrenceRuns in
/-- Schedule parent requests using this occurrence's actual requested side capacity.
The same retained input bank owns both the source magnitude and every request. -/
@[expose] def parentSchedule (requested : InverseRootPolynomial.Coordinate) (positive : 0 < requested)
  (minimum : Nat) :
    ParentRunSchedule
      retained inputs outer
      (SharedOccurrenceRuns.sideCapacity outer
        (mesh := mesh outer selected request)) requested minimum :=
  ParentRunSchedule.build
    retained inputs outer _ requested positive minimum

variable {stage : Nat} (traces : Paths.RectangularPerimeterTraces.PerimeterTraces (mesh outer selected request))
  (cache : RegularDomainMeshes.RegularMeshes.Numerics domains stage)
  (banks : SharedPerimeter.Banks (occurrence :=
    ParentIndices.occurrenceAt prepared.occurrences outer) traces
    cache)
  (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus)
  {allowance : InverseRootPolynomial.Coordinate} (budget : Path.NoisyPathArea.LengthErrorBudget
    (Paths.RectangularDyadicPairedTrace.dyadicCount (mesh outer selected request).depth) allowance)
  (owners : OwnerRequest
    (ParentIndices.occurrenceAt prepared.occurrences outer)
    budget.tolerance) (later : owners.index ≤ stage)
  {junctionAllowance : InverseRootPolynomial.Coordinate} (junctionBudget :
    Path.NoisyPathArea.LengthErrorBudget 1 junctionAllowance)
  (junctionOwners : OwnerRequest
    (ParentIndices.occurrenceAt prepared.occurrences outer)
    junctionBudget.tolerance)
  (junctionLater : junctionOwners.index ≤ stage)

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RequestedOccurrence.RequestedOccurrenceRuns
/-- Parent location, the actual face box, side choice, fixed coordinates and
traversal all come from the retained geometry. Numerical budgets remain explicit. -/
@[expose] def build : PhysicalRunBank retained inputs
  outer coefficients stage (mesh outer selected request).depth
    (SharedOccurrenceRuns.sideCapacity outer
      (mesh := mesh outer selected request))
    (SharedOccurrenceRuns.sideArea outer traces
      cache banks coefficients)
    (max allowance junctionAllowance) (max budget.tolerance junctionBudget.tolerance) :=
  let blocks := ParentBank.ParentBlock.forOccurrence selected member
    request
  SharedOccurrenceRuns.build retained inputs
    outer traces cache banks coefficients
    budget owners later junctionBudget junctionOwners junctionLater blocks rfl

/-- Acquire the geometric bank with shared owner budgets already paid at the
same face stage. Source and reference-depth certificates remain on `schedule`. -/
@[expose] def buildScheduled {requested : InverseRootPolynomial.Coordinate} {minimum : Nat}
    (schedule :
      ParentRunSchedule
      retained inputs outer
      (SharedOccurrenceRuns.sideCapacity outer
        (mesh := mesh outer selected request)) requested minimum)
    {vertices : Fin
      (SharedOccurrenceRuns.sideCapacity outer
      (mesh := mesh outer selected request)) → Nat}
    (scheduled :
      SharedOwnerSchedule.CommonBasisPreparation.ParentRunSchedule.SharedOwners
      schedule (Paths.RectangularDyadicPairedTrace.dyadicCount (mesh outer selected request).depth) vertices)
    (facePaid : scheduled.faceIndex ≤ stage) :
    PhysicalRunBank retained inputs outer coefficients
      stage (mesh outer selected request).depth
      (SharedOccurrenceRuns.sideCapacity outer
        (mesh := mesh outer selected request))
      (SharedOccurrenceRuns.sideArea outer traces
        cache banks coefficients)
      (max 1 1) (max scheduled.piece.budget.tolerance scheduled.junction.budget.tolerance) :=
  RequestedOccurrenceRuns.build retained inputs
    outer selected member request traces cache banks coefficients
    scheduled.piece.budget scheduled.pieceOwner (scheduled.piece_le.trans facePaid)
    scheduled.junction.budget scheduled.junctionOwner (scheduled.junction_le.trans facePaid)

end RequestedOccurrenceRuns
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RequestedOccurrence

end

section

open Purelib.Curves

open Purelib.Curves.Hyperelliptic

@[expose] public section

/- Preserve physical side capacities when refining the retained surface. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OccurrenceRefinement

open Purelib.Curves.Hyperelliptic.Normalization

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential : Differentials.Basic.Differential genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}
  {program : PeriodPrograms.ExteriorProgram lifted differential} {prepared :
    SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfacePreparation
    regular domains program}

open Purelib.Integration.InverseModel.RectangularInverseModels

namespace RequestedOccurrenceRuns

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RequestedOccurrence.RequestedOccurrenceRuns (mesh)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SharedOccurrenceRuns

variable (outer : Fin prepared.occurrences.length)
  {whole :
    SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.AllSurfacePreparation
    regular domains differential} {previous :
    RegularDomainMeshes.RegularMeshes.CommonCuts domains}
  (selected : SourceCuts whole previous)
  {coarseDepth : Nat} {fixed : (sheet : Fin 2) →
    RegularDomainMeshes.RegularMeshes.Preflights domains sheet} {meshTarget :
    InverseRootPolynomial.Coordinate}
  (request : TwoSheetBilinearRequest.TwoSheetRequest
    (fun sheet => RegularDomainMeshes.RegularMeshes.build domains selected.cuts sheet
      coarseDepth) fixed meshTarget)

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RequestedOccurrence.RequestedOccurrenceRuns
/-- The retained occurrence mesh has exactly the original whole-face request depth. -/
theorem mesh_depth : (mesh outer selected request).depth = request.depth :=
  request.mesh_depth _ _

/-- Refining the retained occurrence depth preserves its boundary-column count. -/
theorem atDepth_mesh_columns (depth : Nat) (later : request.depth ≤ depth) :
    (mesh outer selected (request.atDepth depth later)).boundaryColumns =
      (mesh outer selected request).boundaryColumns :=
  congrArg (fun intervals => intervals.length - 1)
    (TwoSheetSpatialRefinement.TwoSheetRequest.atDepth_mesh_x_intervals request depth
    later _ _)

/-- Refining the retained occurrence depth preserves its boundary-row count. -/
theorem atDepth_mesh_rows (depth : Nat) (later : request.depth ≤ depth) :
    (mesh outer selected (request.atDepth depth later)).boundaryRows =
      (mesh outer selected request).boundaryRows :=
  congrArg (fun intervals => intervals.length - 1)
    (TwoSheetSpatialRefinement.TwoSheetRequest.atDepth_mesh_y_intervals request depth
    later _ _)

/-- Finer physical pieces retain exactly the same parent fragment capacity. -/
theorem atDepth_capacity (depth : Nat) (later : request.depth ≤ depth) :
    SharedOccurrenceRuns.sideCapacity outer (mesh
      := mesh outer selected (request.atDepth depth later)) =
      SharedOccurrenceRuns.sideCapacity outer
        (mesh := mesh outer selected request) := by
  unfold SharedOccurrenceRuns.sideCapacity
  cases (ParentIndices.occurrenceAt prepared.occurrences
    outer).sideOccurrence.side <;>
    first
    | exact congrArg (fun count => 2 * count + 1)
        (atDepth_mesh_columns
        outer selected request depth later)
    | exact congrArg (fun count => 2 * count + 1)
        (atDepth_mesh_rows outer selected request depth later)

end RequestedOccurrenceRuns
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.OccurrenceRefinement

end
