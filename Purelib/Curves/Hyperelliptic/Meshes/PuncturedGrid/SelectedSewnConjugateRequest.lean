module
import Purelib.Data.Nat.Order
import Purelib.Data.Gaussian.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Gaussian.Norm.Basic

import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
import Purelib.Topology.Polygon.Stokes
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
public import Purelib.Integration.Surface.Sewn.Selection.Basic
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Roots.SquareRoot.Grid.RootEdgeBank
import Purelib.Roots.SquareRoot.Grid.RootFrames
import Purelib.Topology.Surface.Sewing.Bilinear.Coverage
import Purelib.Topology.Surface.Sewing.Bilinear.Errors
import Purelib.Topology.Surface.Sewing.SewingConnected
import Purelib.Topology.Surface.Sewing.SewingForest
public import Purelib.Topology.Surface.Sewing.SewnConjugateSamples
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SewnBilinearRequest
import Purelib.Integration.Surface.Sewn.Selection.ConjugateReadback
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Dense.Basic
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Topology.Surface.Cut.Patch
import Purelib.Topology.Surface.Sewing.PrimitiveSewing
import Purelib.Topology.Surface.Sewing.SewingTree

open Purelib

open Purelib.Algebra

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SewnBilinearRequest

open Purelib.Integration.Surface.Sewn.Selection.Basic.SewnPrimitiveFaces

open Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds

open Purelib.Topology.Polygon

open Purelib.Topology.Surface.Sewing

open Purelib.Topology.Surface.Sewing.Bilinear

open Purelib.Topology.Surface.Sewing.SewnConjugateSamples

public section

/-! Existing automatic contact and magnitude acquisition pays the paired
area comparison for an actual retained face selection. -/

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SewnBilinearRequest

open Purelib.Data

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Topology.Polygon.Stokes
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Gaussian.QuadraticForm (GaussianMatrix)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open _root_.Purelib.Data.Gaussian.Basic (conj)
open Purelib.Data.Gaussian.Norm.Basic (normSq_conj)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces)
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh (LiftedMesh)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings (TriangleReadings)
open _root_.Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples (CachedSample)
open Purelib.Topology.Surface.Sewing.SewnConjugateSamples (ConjugatePair)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (sourceContacts)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SewnBilinearRequest (BilinearPreparation)
open Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds.PrimitivePoint (Bounded)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Purelib.Curves.Hyperelliptic.Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchCellBank curve branches
    higher}
  {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {vertices :
    Purelib.Roots.SquareRoot.Grid.LiftedVertices.VertexBank bank.grid} {edges :
    Purelib.Roots.SquareRoot.Grid.RootEdgeBank frames}
  {faces : PuncturedFaces bank} {mesh :
    LiftedMesh vertices edges faces}
  {forest : Topology.Surface.Sewing.SewingForest mesh.triangulation.faces} {domains :
    FaceDomainBank frames faces.regulars}
  {i j : Fin genus}

namespace BilinearPreparation.Request
variable {polygon : SinglePolygon forest} {prepared :
  BilinearPreparation polygon domains i j}
  {target : Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces.Coordinate} {floor : Nat}

/-- The actual retained triangle selection's sewn conjugate area agrees with the original selected conjugate triangle
sum within the paid target.

Both differential contact and magnitude requests are discharged at the shared stage using the same cached samples. -/
theorem selected_conjugate_accurate (request : BilinearPreparation.Request prepared target floor) {stage : Nat} (later :
  request.index ≤ stage)
    {cache : RegularMeshes.Numerics domains stage}
    (left : TrianglePrimitiveReadings.TriangleReadings (cache.get i) mesh) (right :
      TrianglePrimitiveReadings.TriangleReadings (cache.get j) mesh)
    {leftSurface : SewnPrimitiveSamples.CachedSample polygon.patch left.values} {rightSurface :
      SewnPrimitiveSamples.CachedSample polygon.patch right.values}
    (sample : SewnConjugateSamples.ConjugatePair leftSurface rightSurface)
    {keep : Fin mesh.triangles.length → Bool} (selected : CachedSample.FaceSelection leftSurface keep) :
    Data.Gaussian.Norm.Basic.normSq (Stokes.edgeListArea sample.values (selected.triangles.flatMap
      OrientedTriangle.boundary) -
      FiniteSum.Fin.sumFin (fun source => if keep source then Stokes.triangleWedgeArea ⟨conj (left.values source 0),
        right.values source 0⟩
        ⟨conj (left.values source 1), right.values source 1⟩ ⟨conj (left.values source 2), right.values source 2⟩ else
          0)) < target := by
  have coverage : ∀ contact ∈ SewnPrimitiveContacts.sourceContacts polygon.patch.assembly, contact ∈
    prepared.contacts.entries := by
    intro contact member
    rw [prepared.contacts.entries_eq]
    exact member
  have leftAccuracy := request.left.localAccuracy_of_coverage coverage le_rfl
    (request.left_le.trans later) left leftSurface.sewn.readings
  have rightAccuracy := request.right.localAccuracy_of_coverage coverage le_rfl
    (request.right_le.trans later) right rightSurface.sewn.readings
  have bounded (source : Fin mesh.triangles.length) (which : Fin 3) :
      PrimitivePoint.Bounded
        (⟨conj (left.values source which) - Data.Gaussian.Basic.conj (left.values source 0),
          right.values source which - right.values source 0⟩ : Stokes.PrimitivePoint)
        (prepared.leftMagnitude.bound + prepared.rightMagnitude.bound) := by
    constructor
    · change Data.Gaussian.Basic.Canonical.normSq (Data.Gaussian.Basic.conj (left.values source which) -
        Data.Gaussian.Basic.conj (left.values source 0)) ≤ _
      rw [← ConjugatePair.conj_sub, ← Data.Gaussian.Norm.Basic.normSq_eq_canonical,
        Data.Gaussian.Norm.Basic.normSq_conj]
      exact (prepared.leftMagnitude.triangle_bounded
        ((Nat.Order.le_max_right _ _).trans (request.left.floor_le.trans (request.left_le.trans later))) left source
          which).trans
        (le_add_of_nonneg_right prepared.rightMagnitude.nonnegative)
    · have scalar := (prepared.rightMagnitude.triangle_bounded
        ((Nat.Order.le_max_right _ _).trans (request.right.floor_le.trans (request.right_le.trans later))) right source
          which).trans
        (le_add_of_nonneg_left prepared.leftMagnitude.nonnegative)
      simpa only [-eq_self, -iff_self, Data.Gaussian.Norm.Basic.normSq_eq_canonical] using scalar
  have estimate := selected.conjugate_request_accurate sample request.budget leftAccuracy rightAccuracy
    (fun position => bounded (Errors.traceAt leftSurface position).source)
  change Data.Gaussian.Norm.Basic.normSq (Stokes.edgeListArea sample.values (selected.triangles.flatMap
    OrientedTriangle.boundary) -
    FiniteSum.Fin.sumFin (fun position => if keep (Errors.traceAt leftSurface position).source then
      Stokes.triangleWedgeArea
      ⟨conj (left.values (Errors.traceAt leftSurface position).source 0), right.values (Errors.traceAt leftSurface
        position).source 0⟩
      ⟨conj (left.values (Errors.traceAt leftSurface position).source 1), right.values (Errors.traceAt leftSurface
        position).source 1⟩
      ⟨conj (left.values (Errors.traceAt leftSurface position).source 2), right.values (Errors.traceAt leftSurface
        position).source 2⟩ else 0)) < target at estimate
  rw [Coverage.source_sum polygon leftSurface
    (fun source => if keep source then Stokes.triangleWedgeArea ⟨conj (left.values source 0), right.values source 0⟩
        ⟨conj (left.values source 1), right.values source 1⟩ ⟨conj (left.values source 2), right.values source 2⟩ else
          0)] at estimate
  exact estimate

end BilinearPreparation.Request
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SewnBilinearRequest
