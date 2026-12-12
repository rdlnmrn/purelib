module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Rat.Fraction
import Purelib.Data.Vector.Dependent
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonHomogeneousAnnularRequest

public import Purelib.Curves.Hyperelliptic.Meshes.Newton.HomogeneousBoundaryComparison
import Purelib.Curves.Hyperelliptic.Meshes.Newton.HomogeneousPhysicalComparison
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Topology.Surface.Sewing.SewnEnergyCombination
public import Purelib.Topology.Surface.Sewing.SewnSelectedEnergy
public import Purelib.Curves.Hyperelliptic.Periods.NewtonRawPeriodSchedule
import Purelib.Topology.Surface.Sewing.PrimitiveSewing
import Purelib.Polynomial.Dense.Basic
import Purelib.Topology.Polygon.Stokes
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawEnergyGrid
import Purelib.Roots.Newton.NewtonPathBudget
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.FineAreaRequests
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.LocalEnergy
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.Excision
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.AreaRequests
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Data.Rat.Fraction.Field
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawEnergyBudget
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.PrimitiveComparison
import Purelib.Data.Vector.Basic
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.Forest
import Purelib.Data.Gaussian.Basic
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Topology.NewtonRawSewingSchedule
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.FineAreaRequests
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SewnEnergyRequest
import Purelib.Topology.Surface.Sewing.SewingConnected
import Purelib.Curves.Hyperelliptic.Topology.NewtonSewnExcision
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid

public section

/-! Cache the actual triangle, sewn, period and annular samples once for each
shared numerical bank. Homogeneous energy proofs consume these same values. -/
namespace Purelib.Curves.Hyperelliptic.Periods.NewtonRawPeriodSamples

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid (BasedBranchBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank (Ordered)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs.Ordered (Paired)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodPrograms (Prepared)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid.BranchCellBank (NewtonPreparation)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations (ProtectedObservations)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawEnergyGrid (RawEnergyGrid)
open Purelib.Curves.Hyperelliptic.Topology.NewtonRawSewingSchedule (SewingSchedule)
open Purelib.Curves.Hyperelliptic.Periods.NewtonRawPeriodSchedule (RawPeriodSchedule)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings (TriangleReadings)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes.RegularMeshes (Numerics)
open Purelib.Topology.Surface.Sewing.SewnEnergyCombination (EnergySurfaces EnergyPairs)
open Purelib.Topology.Surface.Sewing.SewnSelectedEnergy (SelectedEnergySamples)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.HomogeneousBoundaryComparison.Request (HoleSamples)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Curves.Hyperelliptic.Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}
  {lifted : LiftedPuncturedGrid base} {bank :
    BasedBranchBank lifted}
    {sheet : Fin 2}
  {ordered :
    Ordered bank
    sheet} {paired : Paired ordered}
  {preparation : NewtonPreparation base.bank.toBranchCellBank} {radius : Rational}
  {observations : ProtectedObservations base.bank.toBranchCellBank}
  {gridData : RawEnergyGrid observations preparation radius}
  (prepared : Prepared paired) {sewingFloor :
    Nat}
  (sewingData : SewingSchedule gridData sewingFloor)

namespace Request
open Purelib.Curves.Hyperelliptic.Meshes.Newton.HomogeneousPhysicalComparison.Request (Samples)
open Purelib.Curves.Hyperelliptic.Topology.NewtonSewnExcision.AllHoleExcision (sourceMask)

variable {newSheet : Fin 2} {floor minimum stage : Nat}
  (periodData : RawPeriodSchedule prepared sewingData newSheet floor minimum)
  (cache : Numerics gridData.domains
    stage)

open Purelib.Curves.Hyperelliptic in
open Purelib.Data in
open Purelib.Curves.Hyperelliptic.RootContinuation in
open Purelib.Topology.Surface in
/-- Cached readings for a raw period schedule.

Retains basis-indexed triangle readings and shared energy surfaces and pairs, together with physical, annular,
selected-complement and hole samples built from those exact owners. -/
structure RawPeriodSamples where
  /-- Basis-indexed triangle readings from the retained numerical cache. -/ triangles : Vector.DependentVector (fun
    basis : Fin genus => TriangleReadings (cache.get basis)
    gridData.lifted.mesh)
  /-- Energy surfaces using those exact triangle values. -/ surfaces : EnergySurfaces
    gridData.lifted.cutPolygon.patch (fun basis => (triangles.get basis).values)
  /-- Paired energy surfaces over the retained surface family. -/ pairs : EnergyPairs
    surfaces
  /-- Physical period samples for the actual scheduled request. -/ periods :
    Samples triangles surfaces pairs periodData.request
  /-- Annular samples for the sewing schedule and shared surfaces. -/ annular :
    NewtonHomogeneousAnnularRequest.HomogeneousAnnularRequest.Samples triangles surfaces pairs sewingData.annular
  /-- Samples of sources outside every retained hole mask. -/ selected : SelectedEnergySamples
    surfaces pairs
    (fun source => !(gridData.excision.entries.any (fun entry => sourceMask entry source)))
  /-- Hole readings indexed by the original excision. -/ holes :
    HoleSamples triangles gridData.excision

constructive_injectivity RawPeriodSamples

namespace RawPeriodSamples

open Purelib.Curves.Hyperelliptic in
open Purelib.Data in
open Purelib.Curves.Hyperelliptic.RootContinuation in
open Purelib.Topology.Surface in
/-- Build all raw period samples from one numerical cache.

Constructs the triangle bank once, derives shared energy surfaces and pairs, then reuses them for the physical, annular
and selected readings; hole samples retain the original excision. -/
@[expose] def build : RawPeriodSamples prepared sewingData periodData cache :=
  let triangles := Vector.DependentVector.ofFn fun basis : Fin genus =>
    TriangleReadings.build (cache.get basis) gridData.lifted.mesh
  let surfaces := EnergySurfaces.build gridData.lifted.cutPolygon.patch (fun basis =>
    (triangles.get basis).values)
  let pairs := EnergyPairs.build surfaces
  let periods := Samples.build triangles surfaces pairs
    periodData.request
  let annular := NewtonHomogeneousAnnularRequest.HomogeneousAnnularRequest.Samples.build triangles surfaces pairs
    sewingData.annular
  let selected := SelectedEnergySamples.build surfaces pairs
    (fun source => !(gridData.excision.entries.any (fun entry => sourceMask entry source)))
  let holes := HoleSamples.build triangles gridData.excision
  ⟨triangles, surfaces, pairs, periods, annular, selected, holes⟩

end RawPeriodSamples
end Request
end Purelib.Curves.Hyperelliptic.Periods.NewtonRawPeriodSamples
