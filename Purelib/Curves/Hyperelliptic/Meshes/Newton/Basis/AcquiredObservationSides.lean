module
import Purelib.Tactic.Ring
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.List.OfFn.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.MeshCompatibility
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.SeamAreas
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentIndices
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalComponentComparison
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RequestedPerimeterBoundary
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RequestedPhysicalComponent
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RunFaceSynchronization
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SurfaceRunSchedules
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BasisArcRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceGeometry
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SideOccurrenceReadings
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest
import Purelib.Geometry.Path.Gaussian.PairedIncrementArea
public import Purelib.Curves.Hyperelliptic.Branches.NewtonSharedExteriorCuts
import Purelib.Integration.Rectangular.RectangularStitchedPerimeter
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Integration.Readings.RectangularObservationAssembly
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedObservationEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonGlobalSurfaceBoundary
import Purelib.Curves.Hyperelliptic.Topology.NewtonRequestedSurfaceEnergy
import Purelib.Curves.Hyperelliptic.Topology.NewtonSynchronizedSurfaceRequests
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.RequestedPerimeters
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.ObservationComponents
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.CenteredPerimeters
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.PerimeterTraces
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BasisSourceCuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SideRemainders
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceCuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SegmentSideSources
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Vector.Dependent
import Purelib.Integration.Path.JoinedTrace
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Geometry.Rectangle.Partition.RectangularOwnedTriangulation
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Integration.Periods.CenteredBilinearPath
import Purelib.Topology.Polygon.Stokes

open Purelib.Integration.Readings

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior

open Purelib.Curves

open Purelib.Data

open Purelib.Integration

open Purelib.Curves.Hyperelliptic

public section

/-! Match acquired occurrence sides to the retained observation boundary samples. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.AcquiredObservationSides

open Purelib

open Purelib.Data.Rat

open Purelib.Curves.Hyperelliptic.Normalization
variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {original : Branches.BranchCellBank curve branches higher}
  {preparation : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonPreparation original} {target radius :
    InverseRootPolynomial.Coordinate}
  {grid : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonGrid preparation target radius}
  {lifted : Meshes.LiftedPuncturedGrid grid.punctured} {firstIndex : Fin genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    PuncturedGrid.Face.DomainBanks.FaceDomainBank lifted.frames grid.faces.regulars}
  {program : PeriodPrograms.ExteriorProgram lifted
    (Periods.PeriodMatrix.standardDifferential firstIndex)} {prepared :
    SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfacePreparation
    regular domains program}

open Purelib.Integration.InverseModel.RectangularInverseModels

namespace RequestedSurfaceRuns
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes.RegularMeshes

variable {observations : RootContinuation.NewtonProtectedObservations.ProtectedObservations original}
  {partitions : Topology.NewtonRequestedSurfaceEnergy.SurfacePartitions observations grid}
  {preparations : BasisArcRequest.BasisArcPreparations regular domains}
  (shared : Branches.NewtonSharedExteriorCuts.SharedExteriorCuts partitions preparations)
  {coarseDepth : Nat} {fixed : (sheet : Fin 2) →
    Preflights domains sheet} {meshTarget :
    InverseRootPolynomial.Coordinate}
  (request : PuncturedGrid.TwoSheetBilinearRequest.TwoSheetRequest
    (fun sheet => PuncturedGrid.RegularDomainMeshes.RegularMeshes.build domains
      (shared.source.select firstIndex).cuts sheet coarseDepth) fixed meshTarget)

variable {request} {retained : Basis.Preparation.CommonBasisPreparation
  prepared} {index : Nat} {inputs : retained.Inputs index}
  {traces : Basis.RequestedPhysicalComponent.RequestedSurfaceRuns.Traces
    (prepared := prepared) (shared.source.select firstIndex) request} {faceIndex : Nat} {cache :
    Numerics domains faceIndex}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus} {requested :
    InverseRootPolynomial.Coordinate} {minimum : Nat}
  {schedules : Basis.SurfaceRunSchedules.RequestedSurfaceRuns.Schedules
    (shared.source.select firstIndex) request retained inputs requested minimum}
  {vertices : (outer : Fin prepared.occurrences.length) → Fin
    (Basis.SurfaceRunSchedules.RequestedSurfaceRuns.capacities
    (shared.source.select firstIndex) request outer) → Nat}
  {owners :
    Basis.RunFaceSynchronization.CommonBasisPreparation.ParentRunSchedules.SharedOwnerBanks
    schedules
    (Basis.RequestedPhysicalComponent.RequestedSurfaceRuns.pieceCounts
    (shared.source.select firstIndex) request) vertices}
  {perimeters :
    Basis.RequestedPhysicalComponent.RequestedSurfaceRuns.Perimeters
    (shared.source.select firstIndex) request traces cache}

namespace PhysicalSamples

variable (samples :
  Basis.RequestedPhysicalComponent.RequestedSurfaceRuns.PhysicalSamples
  (shared.source.select firstIndex) request traces cache coefficients schedules owners perimeters)

open Purelib.Curves.Hyperelliptic.Topology.NewtonGlobalSurfaceBoundary.SynchronizedSurfaceRequests

variable {pieceDepth : Nat} {surfaceFixed : (sheet : Fin 2) →
  RootContinuation.NewtonRequestedObservationEnergy.Preflights domains sheet}
  {error : InverseRootPolynomial.Coordinate}
  {surface : Topology.NewtonSynchronizedSurfaceRequests.SynchronizedSurfaceRequests
    (fun sheet => Surface.MeshCompatibility.surfaceMeshes partitions domains shared.surface
      sheet pieceDepth) surfaceFixed error}
  {observationTraces : PerimeterTraces surface}
  (observed : PerimeterSamples surface
    observationTraces cache coefficients)
  {assemblies : SheetAssemblies surface (cache :=
    cache) (coefficients := coefficients)}
  {observationPerimeters : SheetPerimeters surface
    assemblies}
  (faces : SheetFaces surface observationPerimeters)
  (whole : (position : Fin grid.faces.regulars.length) → (sheet : Fin 2) →
    RectangularObservationAssembly.ObservationMesh.ClippedAssembly ((request.entries.get
      sheet).meshes.entries.get position)
      (Surface.SeamAreas.seamValues (sheet := sheet) cache coefficients position))
  (wholePerimeters : (position : Fin grid.faces.regulars.length) → (sheet : Fin 2) →
    RectangularObservationAssembly.ObservationMesh.ClippedAssembly.Perimeter (whole position sheet))
  (sameDepth : request.depth = surface.depth)

include faces wholePerimeters sameDepth

/-- Acquired source occurrences read exactly the observation boundary's complete side areas. -/
theorem originalSides_eq_observation :
  Basis.RequestedPerimeterBoundary.RequestedSurfaceRuns.PhysicalSamples.originalSides
  samples =
    Gaussian.Norm.Sum.Basic.gaussianSum (List.ofFn fun outer =>
      let occurrence := Basis.ParentIndices.occurrenceAt
        prepared.occurrences outer
      let reading := (observed.get occurrence.sideOccurrence.sheet).get occurrence.sideOccurrence.position
      let value := match occurrence.sideOccurrence.side with
        | .bottom => reading.bottom.originalArea
        | .right => reading.right.originalArea
        | .top => reading.top.originalArea
        | .left => reading.left.originalArea
      if occurrence.sourceForward then value else -value) := by
  apply congrArg Gaussian.Norm.Sum.Basic.gaussianSum
  apply List.OfFn.Basic.ofFn_congr
  intro outer
  let occurrence := Basis.ParentIndices.occurrenceAt prepared.occurrences
    outer
  let reading := (observed.get occurrence.sideOccurrence.sheet).get occurrence.sideOccurrence.position
  have depth := sameDepth.trans (surface.depth_eq occurrence.sideOccurrence.sheet).symm
  apply congrArg (fun value => if occurrence.sourceForward then value else -value)
  have each (side : GridSide) :
      ((samples.get outer).samples.get (traces.get outer) cache coefficients side).originalArea =
        match side with
        | .bottom => reading.bottom.originalArea
        | .right => reading.right.originalArea
        | .top => reading.top.originalArea
        | .left => reading.left.originalArea := by
    cases side with
    | bottom =>
      exact RequestedPerimeters.common_bottom_sample_eq shared request depth reading
        ((faces.get occurrence.sideOccurrence.sheet).get occurrence.sideOccurrence.position)
        (traces.get outer) (wholePerimeters occurrence.sideOccurrence.position occurrence.sideOccurrence.sheet)
        ((samples.get outer).samples.get (traces.get outer) cache coefficients .bottom)
    | right =>
      exact RequestedPerimeters.common_right_sample_eq shared request depth reading
        ((faces.get occurrence.sideOccurrence.sheet).get occurrence.sideOccurrence.position)
        (traces.get outer) (wholePerimeters occurrence.sideOccurrence.position occurrence.sideOccurrence.sheet)
        ((samples.get outer).samples.get (traces.get outer) cache coefficients .right)
    | top =>
      exact RequestedPerimeters.common_top_sample_eq shared request depth reading
        ((faces.get occurrence.sideOccurrence.sheet).get occurrence.sideOccurrence.position)
        (traces.get outer) (wholePerimeters occurrence.sideOccurrence.position occurrence.sideOccurrence.sheet)
        ((samples.get outer).samples.get (traces.get outer) cache coefficients .top)
    | left =>
      exact RequestedPerimeters.common_left_sample_eq shared request depth reading
        ((faces.get occurrence.sideOccurrence.sheet).get occurrence.sideOccurrence.position)
        (traces.get outer) (wholePerimeters occurrence.sideOccurrence.position occurrence.sideOccurrence.sheet)
        ((samples.get outer).samples.get (traces.get outer) cache coefficients .left)
  exact each occurrence.sideOccurrence.side

/-- The acquired component uses exactly its retained occurrence signs in the observed side sum. -/
theorem originalSides_eq_observedSides :
  Basis.RequestedPerimeterBoundary.RequestedSurfaceRuns.PhysicalSamples.originalSides
  samples = prepared.observedSides observed := by
  rw
    [originalSides_eq_observation
    shared samples observed faces whole wholePerimeters sameDepth]
  unfold
    SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfacePreparation.observedSides
  apply congrArg Gaussian.Norm.Sum.Basic.gaussianSum
  have signs := List.OfFn.Basic.ofFn_congr (fun outer : Fin prepared.occurrences.length => show
      (let occurrence := Basis.ParentIndices.occurrenceAt
        prepared.occurrences outer
       let reading := (observed.get occurrence.sideOccurrence.sheet).get occurrence.sideOccurrence.position
       let value := match occurrence.sideOccurrence.side with
         | .bottom => reading.bottom.originalArea
         | .right => reading.right.originalArea
         | .top => reading.top.originalArea
         | .left => reading.left.originalArea
       if occurrence.sourceForward then value else -value) =
      PuncturedGrid.SideOccurrenceReadings.BranchCellBank.LiftedMesh.SideOccurrence.oriented
        (Basis.ParentIndices.occurrenceAt prepared.occurrences
        outer).sideOccurrence
        (ObservationComponents.observationSide observed
          (Basis.ParentIndices.occurrenceAt prepared.occurrences
            outer).sideOccurrence.position
          (Basis.ParentIndices.occurrenceAt prepared.occurrences
            outer).sideOccurrence.sheet
          (Basis.ParentIndices.occurrenceAt prepared.occurrences
            outer).sideOccurrence.side) from by
    dsimp only
    cases side : (Basis.ParentIndices.occurrenceAt prepared.occurrences
      outer).sideOccurrence.side <;>
      cases backward : (Basis.ParentIndices.occurrenceAt
        prepared.occurrences outer).sideOccurrence.backward <;>
      simp only
        [SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfaceOccurrence.sourceForward,
        PuncturedGrid.SideOccurrenceReadings.BranchCellBank.LiftedMesh.SideOccurrence.oriented,
        ObservationComponents.observationSide, side, backward,
        ite_eq_left (by decide : GridSide.top = .top ∨
          GridSide.top = .left),
        ite_eq_left (by decide : GridSide.left = .top ∨
          GridSide.left = .left),
        ite_eq_right (by decide : ¬ (GridSide.bottom = .top ∨
          GridSide.bottom = .left)),
        ite_eq_right (by decide : ¬ (GridSide.right = .top ∨
          GridSide.right = .left)),
        ite_eq_left (Eq.refl true), ite_eq_right (by decide : ¬ false = true), -eq_self, -iff_self] <;>
        first | rfl | ring1)
  apply signs.trans
  exact (List.OfFn.Basic.map_ofFn).symm.trans
    (congrArg (List.map fun occurrence =>
      PuncturedGrid.SideOccurrenceReadings.BranchCellBank.LiftedMesh.SideOccurrence.oriented
      occurrence.sideOccurrence
      (ObservationComponents.observationSide observed
        occurrence.sideOccurrence.position
        occurrence.sideOccurrence.sheet occurrence.sideOccurrence.side))
      (List.OfFn.Basic.ofFn_getElem prepared.occurrences))

/-- Match the complete acquired boundary to the observed component without losing its centering or joining terms. -/
theorem boundary_eq_observation :
    Path.PairedIncrementArea.area
      (List.ofFn (fun outer => (List.ofFn
        (Basis.PhysicalComponentComparison.CommonBasisRequest.Sampled.physicalPaths
        samples.entries outer)).flatten)).flatten =
      prepared.observedSides observed -
        Basis.RequestedPerimeterBoundary.RequestedSurfaceRuns.PhysicalSamples.endpointSides
        samples +
        Basis.RequestedPerimeterBoundary.RequestedSurfaceRuns.PhysicalSamples.joiningArea
        samples := by
  have boundary :=
    Basis.RequestedPerimeterBoundary.RequestedSurfaceRuns.PhysicalSamples.boundary_eq
    samples
  rw
    [originalSides_eq_observedSides
    shared samples observed faces whole wholePerimeters sameDepth] at boundary
  exact boundary

end PhysicalSamples
end RequestedSurfaceRuns
end Purelib.Curves.Hyperelliptic.Meshes.Newton.Basis.AcquiredObservationSides
