module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CanonicalEdgeValues
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
public import Purelib.Integration.Path.ConjugatePathReadback
import Purelib.Geometry.Path.Gaussian.PairedIncrementArea
public import Purelib.Curves.Hyperelliptic.Periods.NewtonRawPeriodSamples
public import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawOddExteriorSchedule
import Purelib.Curves.Hyperelliptic.Meshes.Newton.OddCanonicalExteriorEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Topology.NewtonRawSewingSchedule
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedBoundaryLoops
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.PrimitiveComparison
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Data.Vector.Dependent
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.Periods.NewtonRawPeriodSchedule
import Purelib.Polynomial.Dense.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.FineAreaRequests
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.AreaRequests
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawEnergyBudget
import Purelib.Topology.Polygon.Stokes
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Data.Vector.Basic
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SewnEnergyRequest
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.FineAreaRequests
import Purelib.Topology.Surface.Sewing.PrimitiveSewing
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawEnergyGrid
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.Meshes.Newton.HomogeneousPhysicalComparison
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Roots.Newton.NewtonPathBudget
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Surface.LocalEnergy
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.Forest
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Basic

public section

/-! Consume the odd exterior schedule on the retained raw numerical samples. -/
namespace Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawOddExteriorEnergy

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid (BasedBranchBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank (Ordered)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs.Ordered (Paired)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodPrograms (Prepared)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid.BranchCellBank (NewtonPreparation)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations (ProtectedObservations)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawEnergyGrid (RawEnergyGrid)
open Purelib.Curves.Hyperelliptic.Topology.NewtonRawSewingSchedule (SewingSchedule)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Purelib.Curves.Hyperelliptic.Branches.BranchIsolation.Data curve}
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
open Purelib.Curves.Hyperelliptic.Periods.NewtonRawPeriodSchedule (RawPeriodSchedule)
open Purelib.Curves.Hyperelliptic.Periods.NewtonRawPeriodSamples.Request (RawPeriodSamples)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes.RegularMeshes (Numerics)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawOddExteriorSchedule (OddExteriorSchedule)

variable {newSheet : Fin 2} {floor minimum stage : Nat}
  (periodData : RawPeriodSchedule prepared sewingData newSheet floor minimum)
  (cache : Numerics gridData.domains
    stage)

open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Curves.Hyperelliptic.Readings.PreparedObservationCoercivity (coefficientNormSq)
open Purelib.Integration.Path.PairedIncrementArea (area)
open Purelib.Integration.Path.ConjugatePathReadback (conjugateDiagonal)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CanonicalEdgeValues (edgeValuation)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawEnergyBudget (rawEnergyAllowance)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open _root_.Purelib.Data.Gaussian.Basic (conj)

namespace RawPeriodSamples

open Purelib.Algebra in
open Purelib.Curves.Hyperelliptic in
open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Integration.Path in
open Purelib.LinearAlgebra.Gaussian in
/-- Bound remaining energy with the retained odd exterior period contribution.

For odd polynomial degree and a stage after the exterior joining schedule, transports the actual boundary-word estimate
to twice the retained period exterior, adding the raw-energy allowance. -/
theorem odd_remaining_energy_upper
    (samples : RawPeriodSamples prepared sewingData periodData cache)
    {joiningFloor : Nat} (schedule : OddExteriorSchedule gridData sewingData joiningFloor)
    (later : schedule.index ≤ stage) (degree : curve.polynomial.natDegree = 2 * genus + 1)
    (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus) (remaining : Basic.Canonical) {surfaceAllowance
      :
      Fraction.Rational}
    (surfaceUpper : (remaining + Data.Gaussian.Norm.Sum.Basic.gaussianSum
      (gridData.lifted.exteriorBoundaries.map (fun word => PairedIncrementArea.area (word.map
        (fun edge => ConjugatePathReadback.conjugateDiagonal (FiniteSum.Fin.sumFin fun row => coefficients row *
          Meshes.PuncturedGrid.CanonicalEdgeValues.edgeValuation gridData.lifted.mesh (samples.triangles.get row).values
            edge)))))).im / 4 ≤
      surfaceAllowance * coefficientNormSq coefficients) :
    (remaining + 2 * samples.periods.exterior coefficients).im / 4 ≤
      (surfaceAllowance + rawEnergyAllowance observations) * coefficientNormSq coefficients :=
  Meshes.Newton.OddCanonicalExteriorEnergy.Samples.remaining_odd_exterior_energy_upper samples.periods schedule.joining
    ((schedule.joining_le gridData sewingData).trans later) degree coefficients remaining surfaceUpper

end RawPeriodSamples
end Request
end Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawOddExteriorEnergy
