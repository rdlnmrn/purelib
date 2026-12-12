module
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.LinearAlgebra.Gaussian.Energy

public import Purelib.Curves.Hyperelliptic.Meshes.Newton.HomogeneousBoundaryComparison
import Purelib.Curves.Hyperelliptic.Meshes.Newton.HomogeneousCutRequest
import Purelib.Curves.Hyperelliptic.Meshes.Newton.HomogeneousPhysicalComparison
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.OddCanonicalExteriorRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.MagnitudeBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularSideNeighbors
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SewnEnergyRequest
import Purelib.Data.Vector.Dependent
import Purelib.Curves.Hyperelliptic.Branches.NewtonSharedExteriorCuts
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Periods.NewtonCanonicalPeriodReadback
import Purelib.Curves.Hyperelliptic.Periods.NewtonCombinedPeriodArea
import Purelib.Curves.Hyperelliptic.Periods.NewtonPeriodGeometry
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
public import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonHomogeneousAnnularRequest
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawEnergyBudget
public import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawOddEnergyBudget
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfaceLower
import Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonSewnExcision
import Purelib.Curves.Hyperelliptic.Topology.NewtonSynchronizedSurfaceRequests
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedBasisBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedInverse
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.Excision
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.FineAreaRequests
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.PrimitiveComparison
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.AreaRequests
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.CoercivitySchedule
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.SourceSurfaceAcquisition
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Complement.BoundaryBudget
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.LocalEnergy
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.MeshCompatibility
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.PartitionBankCompatibility
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CanonicalEdgeValues
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentIndices
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.CommonPreparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SurfaceRunSchedules
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BasisArcRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest
import Purelib.Topology.Surface.Sewing.SewnEnergyCombination
public import Purelib.Topology.Surface.Sewing.SewnSelectedEnergy
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.RawLower
public import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonOriginalEnergyComparison
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.FineAreaRequests
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.SurfaceAcquisition
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.Forest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SpatialAcquisition
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SynchronizedSourceInputs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BasisSourceCuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceCuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetRefinement
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonCanonicalMatrixRequest
import Purelib.Roots.Newton.NewtonPathBudget
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.PrimitiveSewing
import Purelib.Topology.Surface.Sewing.SewingConnected
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.RawLower.CommonBasisPreparation.RequestedSurfaceRuns
open Purelib.Curves

open Purelib.Data.Rat

open Purelib.Curves.Hyperelliptic

public section

/-! Transfer the acquired odd homogeneous lower bound to the original corrected A/B samples. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.OriginalLower

open Purelib

open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonHomogeneousAnnularRequest

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {oldLifted : Meshes.LiftedPuncturedGrid base} {bank :
    PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank oldLifted} {sheet : Fin 2}
  {ordered : PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank.Ordered bank sheet}
    {paired : PuncturedGrid.OrderedBranchPairs.Ordered.Paired ordered}
  {periodPrepared : PuncturedGrid.Paired.PeriodPrograms.Prepared paired}
  {preparation : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonPreparation base.bank.toBranchCellBank}
    {gridTarget radius : InverseRootPolynomial.Coordinate}
  (allocated : AllHoles.FineAreaRequests.FamilyFineAreaRequest preparation gridTarget
    radius)
  {lifted : Meshes.LiftedPuncturedGrid allocated.family.single.grid.punctured} {firstIndex : Fin genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    PuncturedGrid.Face.DomainBanks.FaceDomainBank lifted.frames
    allocated.family.single.grid.faces.regulars}
  {component :
    PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfaceComponent
    regular domains (Periods.PeriodMatrix.standardDifferential firstIndex)}

namespace CommonBasisPreparation.RequestedSurfaceRuns.SourceSurfaceAcquisition

variable {bounds : Charts.Reciprocal.ReciprocalPaddedInverse.UniformBounds regular.padded}
  {retained : PuncturedGrid.Exterior.Basis.Preparation.CommonBasisPreparation component.prepared}
  {basis : Charts.Reciprocal.ReciprocalPaddedBasisBounds.BasisBounds bounds}
  {energyTarget coefficientTarget requested : InverseRootPolynomial.Coordinate} {traceFloor floor
    seedIndex minimum : Nat}
  {seedInputs : retained.Inputs seedIndex}
  {observations : RootContinuation.NewtonProtectedObservations.ProtectedObservations base.bank.toBranchCellBank}
  {partitions : Topology.NewtonRequestedSurfaceEnergy.SurfacePartitions observations allocated.family.single.grid}
  {preparations : PuncturedGrid.Exterior.BasisArcRequest.BasisArcPreparations regular domains}
  (shared : Branches.NewtonSharedExteriorCuts.SharedExteriorCuts partitions preparations)
  {coarseDepth : Nat} {fixed : (sheet : Fin 2) →
    PuncturedGrid.RegularDomainMeshes.RegularMeshes.Preflights domains sheet}
  {meshTarget : InverseRootPolynomial.Coordinate}
  {meshRequest : PuncturedGrid.TwoSheetBilinearRequest.TwoSheetRequest
    (fun sheet => PuncturedGrid.RegularDomainMeshes.RegularMeshes.build domains
      (shared.source.select firstIndex).cuts sheet coarseDepth) fixed meshTarget}
  {seedSchedules : PuncturedGrid.Exterior.Basis.SurfaceRunSchedules.RequestedSurfaceRuns.Schedules
    (shared.source.select firstIndex) meshRequest retained seedInputs requested minimum}
  {pieceDepth : Nat} {surfaceFixed : (sheet : Fin 2) → RootContinuation.NewtonRequestedObservationEnergy.Preflights
    domains sheet}
  {error : InverseRootPolynomial.Coordinate}
  {initialSurface : Topology.NewtonSynchronizedSurfaceRequests.SynchronizedSurfaceRequests
    (fun sheet => Surface.MeshCompatibility.surfaceMeshes partitions domains shared.surface
      sheet pieceDepth) surfaceFixed error}
  (acquired : SourceSurfaceAcquisition
    seedSchedules initialSurface basis energyTarget coefficientTarget traceFloor floor)

  (vertices : (outer : Fin component.prepared.occurrences.length) →
    Fin (PuncturedGrid.Exterior.Basis.SurfaceRunSchedules.RequestedSurfaceRuns.capacities
      (shared.source.select firstIndex) acquired.geometry.spatial.refined outer) → Nat)
  (energyFloor faceFloor : Nat)

  (excision : AllHoles.Excision.AllHoleExcision allocated.family.single.grid lifted)

  (compatible : Surface.PartitionBankCompatibility.Compatible partitions) (allowance :
    InverseRootPolynomial.Coordinate)

namespace CoercivitySchedule
variable {allocated shared acquired vertices energyFloor faceFloor excision compatible allowance}
  (schedule : CoercivitySchedule shared
    acquired vertices energyFloor faceFloor excision compatible allowance)
  {stage : Nat} (cache : PuncturedGrid.RegularDomainMeshes.RegularMeshes.Numerics domains stage)
  (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus)
  (member : ∀ outer, PuncturedGrid.Exterior.Basis.ParentIndices.occurrenceAt
    component.prepared.occurrences outer ∈ (preparations.get firstIndex).occurrences)
  (later : schedule.index ≤ stage)
  (neighbors : Meshes.PuncturedGridFaces.PuncturedFaces.NeighborBank allocated.family.single.grid.faces)
  (positive : 0 < allowance)
  (triangles : Data.Vector.DependentVector (fun row : Fin genus =>
    PuncturedGrid.TrianglePrimitiveReadings.TriangleReadings (cache.get row) lifted.mesh))

/-- The comparison retains the same Newton grid, lifted mesh and numerical domains. -/
@[expose] def canonicalGeometry : Periods.NewtonPeriodGeometry.PeriodGeometry base.bank.toBranchCellBank :=
  ⟨preparation, _, _, allocated.family.single.grid, lifted, domains, []⟩

include schedule member later neighbors positive
open Purelib.Data.Rat.Fraction.Compatibility

variable
  (surfaces : Topology.Surface.Sewing.SewnEnergyCombination.EnergySurfaces lifted.cutPolygon.patch (fun row =>
    (triangles.get row).values))
  (pairs : Topology.Surface.Sewing.SewnEnergyCombination.EnergyPairs surfaces)
  (selected : Topology.Surface.Sewing.SewnSelectedEnergy.SelectedEnergySamples surfaces pairs
    (fun source => !(excision.entries.any (fun entry => Topology.NewtonSewnExcision.AllHoleExcision.sourceMask entry
      source))))
  {magnitudes : Data.Vector.DependentVector (fun row : Fin genus =>
    PuncturedGrid.Face.MagnitudeBank.FaceMagnitudeBank domains
    (Periods.PeriodMatrix.standardDifferential row))}
  {newSheet : Fin 2} {periodFloor : Nat}
  {periodRequest : HomogeneousPhysicalComparison.Request periodPrepared newSheet excision
    magnitudes
    (Surface.LocalEnergy.ConjugateRequest.energyAllowanceTarget genus allowance / 4)
      periodFloor}

include selected

/-- Transfer the positive sewn energy bound to the original corrected period samples.

The retained source, annular, joining and sewing requests must all be paid at the shared sample stage. The canonical
sheet identification and original-energy comparison preserve half the observation lower constant on the same coefficient
vector. -/
theorem original_lower
    (samples : HomogeneousPhysicalComparison.Request.Samples triangles surfaces pairs
      periodRequest)
    {cutFloor : Nat} (cut : HomogeneousCutRequest.Request.CutRequest periodRequest
      (Surface.LocalEnergy.ConjugateRequest.energyAllowanceTarget genus allowance / 4)
        cutFloor)
    (cutLater : cut.index ≤ stage)
    {sewingPrepared : PuncturedGrid.SewnEnergyRequest.EnergyPreparation lifted.cutPolygon domains}
      {sewingFloor : Nat}
    (sewing : PuncturedGrid.SewnEnergyRequest.EnergyPreparation.Request sewingPrepared
      (Surface.LocalEnergy.ConjugateRequest.energyAllowanceTarget genus allowance)
        sewingFloor)
    (sewingLater : sewing.index ≤ stage)
    {joiningFloor : Nat} (joining :
      OddCanonicalExteriorRequest
      magnitudes allowance joiningFloor)
    (joiningLater : joining.index ≤ stage)
    {annularPrepared :
      AllHoles.PrimitiveComparison.NewtonGrid.AllHoleExcision.OuterPreparations excision}
      {annularFloor : Nat}
    (annularRequest : HomogeneousAnnularRequest.Request (domains :=
      domains) annularPrepared annularFloor)
    (annularSamples : HomogeneousAnnularRequest.Samples triangles
      surfaces pairs annularRequest)
    (annularLater : annularRequest.index ≤ stage)
    (holes : HomogeneousBoundaryComparison.Request.HoleSamples triangles excision)
    (canonical : component =
      PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfaceComponent.build
      regular domains
      (PuncturedGrid.Exterior.PeriodPrograms.ExteriorProgram.build lifted
        (Periods.PeriodMatrix.standardDifferential firstIndex) 0))
    (requestedPositive : 0 < requested) (paid : requested ≤ 16 * allowance ^ 2)
    (branch : Charts.Reciprocal.HyperellipticReciprocal.originOrder curve = 1)
    (degree : curve.polynomial.natDegree = 2 * genus + 1)
    (targetLe : gridTarget ≤
      Complement.BoundaryBudget.ProtectedObservations.SynchronizedSurfaceRequests.remainingBoundaryTarget
      genus (Annulus.AreaRequests.NewtonPreparation.outerCount preparation) allowance)
    (annularPaid : (82 / 4 : InverseRootPolynomial.Coordinate) * gridTarget ≤
      Surface.LocalEnergy.ConjugateRequest.energyAllowanceTarget genus allowance)
    (error_eq : error = RootContinuation.NewtonRawEnergyBudget.rawEnergyAllowance observations)
    (allowance_eq : allowance = RootContinuation.NewtonRawEnergyBudget.rawEnergyAllowance observations)
    (source_eq : energyTarget = RootContinuation.NewtonRawOddEnergyBudget.rawOddSourceTarget observations)
    {comparisonFloor : Nat}
    (comparison : RootContinuation.NewtonOriginalEnergyComparison.OriginalEnergyComparison periodPrepared

        (canonicalGeometry
        (allocated := allocated) (lifted := lifted) (domains := domains))
        (Topology.NewtonObservationSurfaceLower.surfaceLowerConstant observations / 2) comparisonFloor)
    (comparisonLater : comparison.request.index ≤ stage)
    (sheet_eq : newSheet = Periods.NewtonCanonicalPeriodReadback.canonicalPeriodSheet
      (lifted := oldLifted) (sheet := sheet)
        (canonicalGeometry
        (allocated := allocated) (lifted := lifted) (domains := domains))) :
    Topology.NewtonObservationSurfaceLower.surfaceLowerConstant observations / 2 *
      Readings.PreparedObservationCoercivity.coefficientNormSq coefficients ≤
      LinearAlgebra.Gaussian.Energy.unnormalizedEnergyForm coefficients
        (Periods.PeriodMatrix.sampledMatrix periodPrepared.periodData.aMatrix stage)
        (Periods.PeriodMatrix.sampledMatrix periodPrepared.periodData.bMatrix stage) := open Algebra in open Data in by
  let values := fun row => PuncturedGrid.CanonicalEdgeValues.edgeValuation lifted.mesh
    (triangles.get row).values
  let energy := fun incoming => LinearAlgebra.Gaussian.Energy.unnormalizedEnergyForm coefficients
    (Periods.NewtonCombinedPeriodArea.resplitPeriodMatrix periodPrepared allocated.family.single.grid.shrunk.included
      lifted.edges lifted.vertices incoming values false)
    (Periods.NewtonCombinedPeriodArea.resplitPeriodMatrix periodPrepared allocated.family.single.grid.shrunk.included
      lifted.edges lifted.vertices incoming values true)
  have raw : Topology.NewtonObservationSurfaceLower.surfaceLowerConstant observations *
    Readings.PreparedObservationCoercivity.coefficientNormSq coefficients ≤ energy newSheet :=

        SourceSurfaceAcquisition.CoercivitySchedule.raw_positive_lower
      schedule cache coefficients member later neighbors positive triangles surfaces pairs selected
      samples cut cutLater sewing sewingLater joining joiningLater annularRequest annularSamples annularLater holes
        canonical
      requestedPositive paid branch degree targetLe annularPaid error_eq allowance_eq source_eq
  have sheetRead := congrArg energy sheet_eq
  have transferred := RootContinuation.NewtonOriginalEnergyComparison.OriginalEnergyComparison.energy_lower
    comparison stage cache triangles comparisonLater coefficients
  have coefficientSumEq :
      (FiniteSum.Fin.sumFin fun basis => Gaussian.Norm.Basic.normSq (coefficients basis)) =
        Readings.PreparedObservationCoercivity.coefficientNormSq coefficients := by
    unfold Readings.PreparedObservationCoercivity.coefficientNormSq
    apply FiniteSum.Fin.sumFin_congr
    intro basis
    exact Gaussian.Norm.Basic.normSq_eq_canonical (coefficients basis)
  rw [coefficientSumEq] at transferred
  have half : Topology.NewtonObservationSurfaceLower.surfaceLowerConstant observations / 2 * 2 =
    Topology.NewtonObservationSurfaceLower.surfaceLowerConstant observations :=
    Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
  have scalar : Topology.NewtonObservationSurfaceLower.surfaceLowerConstant observations / 2 *
    Readings.PreparedObservationCoercivity.coefficientNormSq coefficients =
      Topology.NewtonObservationSurfaceLower.surfaceLowerConstant observations *
        Readings.PreparedObservationCoercivity.coefficientNormSq coefficients -
        Topology.NewtonObservationSurfaceLower.surfaceLowerConstant observations / 2 *
          Readings.PreparedObservationCoercivity.coefficientNormSq coefficients := by
    calc
      _ = (Topology.NewtonObservationSurfaceLower.surfaceLowerConstant observations / 2 * 2) *
        Readings.PreparedObservationCoercivity.coefficientNormSq coefficients -
          Topology.NewtonObservationSurfaceLower.surfaceLowerConstant observations / 2 *
            Readings.PreparedObservationCoercivity.coefficientNormSq coefficients := by ring1
      _ = _ := by rw [half]
  exact scalar.trans_le ((Fraction.Order.Arithmetic.sub_le_sub_right_direct (raw.trans_eq sheetRead) _).trans
    transferred)

end CoercivitySchedule
end CommonBasisPreparation.RequestedSurfaceRuns.SourceSurfaceAcquisition
end Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.OriginalLower
