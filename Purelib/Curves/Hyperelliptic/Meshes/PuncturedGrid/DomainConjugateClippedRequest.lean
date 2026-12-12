module
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Roots.SquareRoot.Grid.RootFrames
import Purelib.Topology.Polygon.Stokes
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainClippedRequest
import Purelib.Curves.Hyperelliptic.Integration.RectangularSharedConjugateError
import Purelib.Integration.Readings.RectangularClippedLocalBoundary
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainBasisEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainBasisBounds

import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleCuts
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Integration.Rectangular.RectangularSheetGauge
import Purelib.Integration.Rectangular.PrimitiveEdgeComparison
import Purelib.Geometry.Rectangle.Partition.RectangularOwnedTriangulation
import Purelib.Integration.Rectangular.RectangularPrimitiveModels
import Purelib.Integration.Rectangular.RectangularRefinementSigns
import Purelib.Curves.Hyperelliptic.Integration.RectangularSharedPrimitives
import Purelib.Curves.Hyperelliptic.Meshes.RectangularFaceModels
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.InverseModel.RectangularInverseModels
import Purelib.Roots.OwnerTraceReadings
import Purelib.Integration.Periods.ClippedBilinearBudget
import Purelib.Curves.Hyperelliptic.Readings.PreparedPrimitiveSamples
import Purelib.Integration.Readings.RectangularSeamBounds
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Topology.Mesh.CoordinateTriangulation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainBilinearAssembly

open Purelib

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face

open Purelib.Curves.Hyperelliptic.Integration

open Purelib.Curves.Hyperelliptic.Periods

open Purelib.Integration.Readings.RectangularClippedLocalBoundary

open Purelib.Topology.Polygon

@[expose] public section

/-!
# Requested conjugate/value comparisons with clipped local boundaries

The existing pair request's finite counts and reading allowances also pay
for the conjugate/value pair. The same numerical rows, meshes and primitive
owners are used; no conjugate holomorphic differential is postulated.
-/

open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainConjugateClippedRequest

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh (ObservationMesh)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (RegularFace)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels.BranchCellBank (FaceModels)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods (PeriodDomain)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainClippedRequest (ClippedPairRequest)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainClippedRequest (ClippedBasisRequest)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData (DomainPrimitives)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainBasisBounds (EnergyPreflight)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainBasisEnergy (BasisReadings)
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix (standardDifferential)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open _root_.Purelib.Data.Gaussian.Basic (conj)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Purelib.Curves.Hyperelliptic.Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchCellBank curve branches
    higher}
  {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {face :
    RegularFace bank} {models :
    FaceModels frames face} {sheet :
    Fin 2}
  {domain : PeriodDomain models sheet} {box :
    Box} {preflight :
    EnergyPreflight domain}
  {mesh : ObservationMesh domain.cuts box} {first second : Fin genus}
    {target : Rational}

/-- The actual conjugate/value boundary readings satisfy the original clipped local-boundary target using the same
retained numerical rows and mesh. -/
theorem
  ClippedPairRequest.conjugate_accurate
    (request : DomainClippedRequest.ClippedPairRequest preflight mesh first second target)
    {stage : Nat} (later : request.models.index ≤ stage)
    (cached : (row : Fin genus) → PrimitiveData.DomainPrimitives domain (PeriodMatrix.standardDifferential row) stage)
    (readings : DomainBasisEnergy.BasisReadings cached mesh.surface) :
    Data.Gaussian.Norm.Basic.normSq (Stokes.edgeListArea
        (fun vertex : Fin mesh.surface.mesh.vertices.length =>
          ⟨conj ((readings.rows.get first).values vertex), (readings.rows.get second).values vertex⟩)
        mesh.surface.mesh.triangulation.boundary -
      mesh.pieces.localBoundary
        (fun column row point => ⟨conj ((cached first).primitives.value column row point),
          (cached second).primitives.value column row point⟩) mesh.depth) < target := by
  let left := request.models.rowAtStage stage later first
  let right := request.models.rowAtStage stage later second
  have leftLe := left.accurate.le
  have rightLe := right.accurate.le
  have estimate := RectangularSharedConjugateError.shared_boundary_conjugate_error left right
    (cached first).anchors (cached second).anchors (cached first).offsets (cached second).offsets
    domain.patch.cell_refines (readings.rows.get first) (readings.rows.get second)
    (request.budget.small leftLe rightLe)
  let values := fun column row point =>
    (⟨conj ((cached first).primitives.value column row point),
      (cached second).primitives.value column row point⟩ : Stokes.PrimitivePoint)
  have readback := OwnedTriangulation.localWedges_eq_indexed mesh.surface values
  rw [mesh.localWedges_eq_boundary] at readback
  have transported := congrArg (fun area => Data.Gaussian.Norm.Basic.normSq (Stokes.edgeListArea
    (fun vertex : Fin mesh.surface.mesh.vertices.length =>
      ⟨conj ((readings.rows.get first).values vertex), (readings.rows.get second).values vertex⟩)
    mesh.surface.mesh.triangulation.boundary - area)) readback
  simp only [Data.Gaussian.Norm.Basic.normSq_eq_canonical] at transported ⊢
  exact (transported.trans_le estimate).trans_lt (request.budget.paid leftLe rightLe)

/-- The actual conjugate/value boundary readings satisfy the original clipped local-boundary target using the same
retained numerical rows and mesh. -/
theorem
  ClippedBasisRequest.conjugate_accurate
    (request : DomainClippedRequest.ClippedBasisRequest preflight mesh target)
    {stage : Nat} (later : request.index ≤ stage)
    (cached : (row : Fin genus) → PrimitiveData.DomainPrimitives domain (PeriodMatrix.standardDifferential row) stage)
    (readings : DomainBasisEnergy.BasisReadings cached mesh.surface) (first second : Fin genus) :
    Data.Gaussian.Norm.Basic.normSq (Stokes.edgeListArea
        (fun vertex : Fin mesh.surface.mesh.vertices.length =>
          ⟨conj ((readings.rows.get first).values vertex), (readings.rows.get second).values vertex⟩)
        mesh.surface.mesh.triangulation.boundary -
      mesh.pieces.localBoundary
        (fun column row point => ⟨conj ((cached first).primitives.value column row point),
          (cached second).primitives.value column row point⟩) mesh.depth) < target :=
  Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainConjugateClippedRequest.ClippedPairRequest.conjugate_accurate
    ((request.pairs.get first).get second) ((request.index_ge first second).trans later) cached readings

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.DomainConjugateClippedRequest
