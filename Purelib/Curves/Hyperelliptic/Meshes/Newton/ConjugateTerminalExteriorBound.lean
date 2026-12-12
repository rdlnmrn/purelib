module
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic

import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.MagnitudeBank
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion.PolarizedExterior
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PhysicalExteriorProduct
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonBoundaryDepthRefinement
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedBoundary
public import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedExteriorDepth
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CanonicalEdgeValues
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SideRemainders
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion.ExteriorTotal
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.BilinearIdentity
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RequestedCutPairing
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.ConjugatePhysicalExteriorProduct
import Purelib.Curves.Hyperelliptic.Periods.NewtonOriginalExteriorPeriods
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.FineAreaRequests
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.PrimitiveComparison
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.AreaRequests
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.FineAreaRequests
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceCuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PerimeterEndpointRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Dense.Basic
import Purelib.Curves.Hyperelliptic.Branches.NewtonRequestedCutBudget
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedBoundaryLoops
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Roots.Newton.NewtonPathBudget
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.PrimitiveSewing

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Curves.Hyperelliptic

@[expose] public section

/-! The retained reciprocal request also bounds the conjugate terminal exterior product
on the actual ordered factor, for either displayed polynomial degree shape. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.ConjugateTerminalExteriorBound

open Purelib.Data.Rat.Fraction.Compatibility

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {bank :
    PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank lifted} {sheet : Fin 2}
  {ordered : PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank.Ordered bank sheet}
    {paired : PuncturedGrid.OrderedBranchPairs.Ordered.Paired ordered}
  {preparation : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonPreparation base.bank.toBranchCellBank}
  {target radius : Fraction.Rational} {i j : Fin genus} {floor : Nat}

/-- Bound the conjugate terminal exterior product on the retained ordered resplit factor.

The canonical exterior list and shared late cut readings use the same boundary refinement, differential magnitude banks
and endpoint request. Odd degree gives a zero product; even degree uses the two original exterior-period bounds. -/
theorem conjugate_terminal_exterior_bound (newSheet : Fin 2)
    (boundary : RootContinuation.NewtonRequestedBoundary.BoundaryPreparation preparation i j target radius floor)
    (canonical : boundary.exterior.prepared.components.map (fun component => component.program.indexed) =
      boundary.lifted.exteriorBoundaries)
    (first : PuncturedGrid.Face.MagnitudeBank.FaceMagnitudeBank boundary.domains
      (Periods.PeriodMatrix.standardDifferential i))
    (second : PuncturedGrid.Face.MagnitudeBank.FaceMagnitudeBank boundary.domains
      (Periods.PeriodMatrix.standardDifferential j))
    {requested : Fraction.Rational} {referenceFloor : Nat} (result :
      RootContinuation.NewtonRequestedExteriorDepth.ExteriorSourceRequest boundary requested referenceFloor)
    {endpointTarget : Fraction.Rational}
    (endpoints :
      ExteriorProgram.AllSurfacePreparation.SideRemainderRequest
      (RootContinuation.NewtonBoundaryDepthRefinement.BoundaryPreparation.atDepth boundary
        result.depth).exterior.prepared (RootContinuation.NewtonBoundaryDepthRefinement.BoundaryPreparation.atDepth
        boundary result.depth).paid.cut.fixed i j endpointTarget)
    {stage : Nat} {cache : PuncturedGrid.RegularDomainMeshes.RegularMeshes.Numerics
      boundary.domains stage}
    (readings : PuncturedGrid.RequestedCutPairing.CutPairingRequest.Readings
      (RootContinuation.NewtonBoundaryDepthRefinement.BoundaryPreparation.atDepth boundary result.depth).paid.cut cache)
    (later : result.index ≤ stage) (endpointLater : endpoints.endpoints.index ≤ stage)
    (firstLater : first.index ≤ stage) (secondLater : second.index ≤ stage) :
    let refined := RootContinuation.NewtonBoundaryDepthRefinement.BoundaryPreparation.atDepth boundary result.depth
    Gaussian.Norm.Basic.normSq
      (PuncturedGrid.Paired.BilinearIdentity.BilinearPolarization.extract (fun coefficient =>
      PuncturedGrid.Inclusion.ExteriorTotal.resplitPhysicalExteriorCorrection (paired := paired)
      refined.fine.family.single.grid.shrunk.included refined.lifted.edges refined.lifted.vertices newSheet
      (PuncturedGrid.Paired.BilinearIdentity.BilinearPolarization.mix (fun edge =>
        Gaussian.Basic.conj (PuncturedGrid.CanonicalEdgeValues.edgeValuation
        refined.lifted.mesh readings.left.values edge))
        (PuncturedGrid.CanonicalEdgeValues.edgeValuation refined.lifted.mesh readings.right.values)
          coefficient))) ≤
      4 * max (PuncturedGrid.Inclusion.PolarizedExterior.PolarizedExteriorRequest.factorBound
        (paired := paired) boundary.fine.family.single.grid.shrunk.included first)
        (PuncturedGrid.Inclusion.PolarizedExterior.PolarizedExteriorRequest.factorBound (paired :=
          paired) boundary.fine.family.single.grid.shrunk.included second) *
          (2 * (requested + endpointTarget)) := by
  intro refined
  cases curve.degreeShape with
  | odd degree =>
      have zero := PuncturedGrid.PhysicalExteriorProduct.product_zero_of_odd (paired := paired)
        refined.fine.family.single.grid.shrunk.included degree newSheet
        (fun edge => Gaussian.Basic.conj (PuncturedGrid.CanonicalEdgeValues.edgeValuation
          refined.lifted.mesh readings.left.values edge))
        (PuncturedGrid.CanonicalEdgeValues.edgeValuation refined.lifted.mesh readings.right.values)
      have magnitude : 0 ≤ max
          (PuncturedGrid.Inclusion.PolarizedExterior.PolarizedExteriorRequest.factorBound (paired
            := paired) boundary.fine.family.single.grid.shrunk.included first)
          (PuncturedGrid.Inclusion.PolarizedExterior.PolarizedExteriorRequest.factorBound (paired
            := paired) boundary.fine.family.single.grid.shrunk.included second) :=
            (PuncturedGrid.Inclusion.PolarizedExterior.PolarizedExteriorRequest.factorBound_nonnegative
            (paired := paired)
        boundary.fine.family.single.grid.shrunk.included first).trans (Fraction.Order.Basic.le_max_left _ _)
      have positive : 0 < requested := (Gaussian.Norm.Basic.normSq_nonneg _).trans_lt result.bounded
      exact ((congrArg Gaussian.Norm.Basic.normSq zero).trans Gaussian.Norm.Basic.normSq_zero).trans_le
        (Fraction.Order.Arithmetic.mul_nonneg_direct (Fraction.Order.Arithmetic.mul_nonneg_direct (by decide) magnitude)
          (Fraction.Order.Arithmetic.mul_nonneg_direct (by decide) (add_nonneg positive.le endpoints.positive.le)))
  | even degree =>
      have totals := Periods.NewtonOriginalExteriorPeriods.original_exterior_periods_bound boundary canonical degree
        newSheet result endpoints readings later endpointLater
      exact PuncturedGrid.ConjugatePhysicalExteriorProduct.conjugate_product_bound (paired :=
        paired) refined.fine.family.single.grid.shrunk.included
        first second newSheet readings.left readings.right firstLater secondLater totals.1 totals.2

end Purelib.Curves.Hyperelliptic.Meshes.Newton.ConjugateTerminalExteriorBound
