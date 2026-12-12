module
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Regular.CutBalance
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CornerTriangleAreas
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SelectedTrianglePartition
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SewnBilinearRequest
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonOriginalRegularFaces
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.Topology.NewtonSewnExcision
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.Bilinear.Samples
import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Regular.PairedRegion
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SelectedSewnBilinearRequest
import Purelib.Integration.Periods.BilinearBoundaryReadback
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TriangleSums
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.Forest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Geometry.Grid.WindowBoundary
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Topology.Surface.Sewing.PrimitiveSewing
import Purelib.Topology.Surface.Sewing.SewingConnected

open Purelib.Integration.Periods

open Purelib

open Purelib.Algebra

open Purelib.Curves.Hyperelliptic.Meshes.Newton.Regular

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CornerTriangleAreas

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SelectedSewnBilinearRequest

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SewnBilinearRequest

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TriangleSums

open Purelib.Data.Rat

open Purelib.Curves.Hyperelliptic.Periods

open Purelib.Curves.Hyperelliptic.RootContinuation

open Purelib.Curves.Hyperelliptic.Topology.NewtonSewnExcision

open Purelib.Topology.Polygon

open Purelib.Topology.Surface.Sewing

open Purelib.Topology.Surface.Sewing.Bilinear.Samples
open _root_.Purelib.Topology.Surface.Sewing.Bilinear renaming Samples -> Bilinear

@[expose] public section

/-! Read the selected source triangles at the actual original regular
region's sewn area receipt. Both sides retain their original owners. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.Regular.SelectedSewing

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Topology.Polygon.Stokes
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Gaussian.QuadraticForm (GaussianMatrix)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes (LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid.BranchCellBank (NewtonPreparation NewtonGrid)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonOriginalRegularFaces (OriginalRegularFaces)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (RegularFace)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Regular.CutBalance (BoundaryWords)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Regular.PairedRegion (PairedRegionSample)
open Purelib.Curves.Hyperelliptic.Topology.NewtonSewnExcision.AllHoleExcision (sourceFace sourcePosition_triangleIndex)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings (TriangleReadings)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes.RegularMeshes (Numerics)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CornerTriangleAreas.TriangleReadings (bilinearArea)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples (CachedSample)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SewnBilinearRequest (BilinearPreparation)
open _root_.Purelib.Topology.Surface.Sewing.Bilinear renaming Samples -> Bilinear
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SelectedTrianglePartition (selectedFullTriangleArea)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Purelib.Curves.Hyperelliptic.Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchCellBank curve
    branches higher}
  {preparation : NewtonPreparation original} {target
    radius : Rational}
  {grid : NewtonGrid preparation target radius}
    {face : RegularFace original}
  {current : LiftedPuncturedGrid grid.punctured}
  {domains : FaceDomainBank current.frames
    grid.faces.regulars} {i j : Fin genus}
  {stage : Nat} {cache : Numerics
    domains stage}

/-- The existing source mask selects precisely the four cached triangles of each fine face in the original regular cell.
-/
theorem selected_source_sum (left : TrianglePrimitiveReadings.TriangleReadings (cache.get i) current.mesh)
    (right : TrianglePrimitiveReadings.TriangleReadings (cache.get j) current.mesh) :
    FiniteSum.Fin.sumFin (fun source => if decide ((AllHoleExcision.sourceFace current source).cell.box.Refines
      face.cell.box) then TriangleReadings.bilinearArea left right source else 0) =
      SelectedTrianglePartition.selectedFullTriangleArea left right (fun position =>
        decide ((grid.faces.regulars[position.val]'position.isLt).cell.box.Refines face.cell.box)) := by
  rw [LiftedMesh.triangle_sum current.mesh]
  apply FiniteSum.Fin.sumFin_congr
  intro position
  apply FiniteSum.Fin.sumFin_congr
  intro sheet
  have mask (upper : Bool) : decide ((AllHoleExcision.sourceFace current (current.mesh.triangleIndex position sheet
    upper)).cell.box.Refines face.cell.box) =
      decide ((grid.faces.regulars[position.val]'position.isLt).cell.box.Refines face.cell.box) :=
    congrArg (fun index : Fin grid.faces.regulars.length =>
      decide ((grid.faces.regulars[index.val]'index.isLt).cell.box.Refines face.cell.box))
      (AllHoleExcision.sourcePosition_triangleIndex current position sheet upper)
  rw [mask false, mask true]
  rfl

/-- Centering the sewn pair does not change a triangle area. The existing sewing request therefore bounds this exact
cached regular-region area. -/
theorem PairedRegionSample.selected_accurate
    {region : NewtonOriginalRegularFaces.OriginalRegularFaces grid face} {words : CutBalance.BoundaryWords face current}
    (left : TrianglePrimitiveReadings.TriangleReadings (cache.get i) current.mesh) (right :
      TrianglePrimitiveReadings.TriangleReadings (cache.get j) current.mesh)
    {leftSurface : SewnPrimitiveSamples.CachedSample current.cutPolygon.patch left.values}
    {rightSurface : SewnPrimitiveSamples.CachedSample current.cutPolygon.patch right.values}
    (sample : PairedRegion.PairedRegionSample region words leftSurface rightSurface)
    {prepared : SewnBilinearRequest.BilinearPreparation current.cutPolygon domains i j} {error : Fraction.Rational}
      {floor : Nat}
    (request : BilinearPreparation.Request prepared error floor) (later : request.index ≤ stage) :
    Data.Gaussian.Norm.Basic.normSq (sample.area - SelectedTrianglePartition.selectedFullTriangleArea left
      right (fun position =>
      decide ((grid.faces.regulars[position.val]'position.isLt).cell.box.Refines face.cell.box))) < error := by
  let bilinear := Bilinear.build leftSurface rightSurface
  have estimated := BilinearPreparation.Request.selected_accurate request later left right bilinear
    sample.balance.selected
  have area : Stokes.edgeListArea bilinear.values (sample.balance.selected.triangles.flatMap OrientedTriangle.boundary)
    =
      sample.area := (BilinearBoundaryReadback.triangles_eq_raw bilinear _).trans sample.area_eq.symm
  rw [area] at estimated
  exact (congrArg (fun triangles => Data.Gaussian.Norm.Basic.normSq (sample.area - triangles))
    (selected_source_sum (face := face) left
      right)).symm.trans_lt estimated

end Purelib.Curves.Hyperelliptic.Meshes.Newton.Regular.SelectedSewing
