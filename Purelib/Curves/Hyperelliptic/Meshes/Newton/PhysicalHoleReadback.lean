module
import Purelib.Data.Rat.Fraction
import Purelib.Curves.Hyperelliptic.Basic

import Purelib.Curves.Hyperelliptic.Meshes.Newton.PairedBranchRegion
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.MagnitudeBank
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
public import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonBandWindowHole
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Topology.Polygon.Stokes
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.Excision
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Branch.WindowHole
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CanonicalEdgeValues
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Geometry.Path.Gaussian.PairedIncrementArea
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Roots.SquareRoot.Grid.RootEdgeBank
import Purelib.Roots.SquareRoot.Grid.RootFrames
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Branch.PhysicalCorrection
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.Faces
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchCircuits
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SingleHoleCircuit
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Components.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Geometry.Grid.WindowCircuitOrder
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedFaces
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridBoundary
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonBandWindowCircuits
import Purelib.Topology.Surface.Sewing.PrimitiveSewing

open Purelib

open Purelib.Curves.Hyperelliptic

open Purelib.Curves.Hyperelliptic.Meshes.Newton

open Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles

open Purelib.Curves.Hyperelliptic.Meshes.Newton.Branch

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid

open Purelib.Integration.Path

open Purelib.Curves.Hyperelliptic.Meshes

open Purelib.Curves.Hyperelliptic.RootContinuation

open Purelib.Roots.SquareRoot.Grid

open Purelib.Topology.Polygon

@[expose] public section

/-! The two window compilers retain the same physical-hole polygons.
Read them on the actual excision entry before aggregating either estimate. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.PhysicalHoleReadback

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (BranchHole)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid.BranchCellBank (NewtonPreparation NewtonGrid)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.Excision (AnnularEntry)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.MagnitudeBank (FaceMagnitudeBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings (TriangleReadings)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes.RegularMeshes (Numerics)
open Purelib.Topology.Polygon.Stokes
open Purelib.LinearAlgebra.Gaussian.QuadraticForm (GaussianMatrix)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CanonicalEdgeValues (edgeValuation)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid (BasedBranchBank)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.PairedBranchRegion (PairedBranchRequest)
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix (standardDifferential)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree}

/-- Equal original branch-hole indices give identical lifted positive boundary words on the same edge and vertex banks.
-/
private theorem positive_boundary_eq {bank : BranchCellBank curve branches higher}
    {frames : RootFrames bank.grid} (edges : RootEdgeBank frames) (vertices :
      LiftedVertices.VertexBank bank.grid)
    {first last : BranchHole bank} (same : first.index = last.index) (sheet : Fin 2) :
    edges.indexedEdges vertices first.boundary sheet = edges.indexedEdges vertices last.boundary sheet := by
  rcases first with ⟨index, cell, member, cellEq, state, boxEq⟩
  rcases last with ⟨other, otherCell, otherMember, otherEq, otherState, otherBoxEq⟩
  change index = other at same
  cases same
  cases cellEq
  cases otherEq
  rfl

namespace AnnularEntry

variable {original : BranchCellBank curve branches higher} {preparation :
  NewtonPreparation original}
  {target radius : Rational} {grid :
    NewtonGrid preparation target radius}
  {current : LiftedPuncturedGrid grid.punctured}
  {domains : FaceDomainBank current.frames
    grid.faces.regulars} {i j : Fin genus}
  {stage : Nat} {cache : Numerics
    domains stage}

/-- Positive boundary polygons on both sheets of the literal excision hole. -/
def physicalHoleArea (entry : Excision.AnnularEntry grid current)
    (left : TriangleReadings (cache.get i) current.mesh) (right :
      TriangleReadings (cache.get j) current.mesh) : Gaussian :=
  let value := fun edge => (⟨edgeValuation current.mesh left.values edge,
    CanonicalEdgeValues.edgeValuation current.mesh right.values edge⟩ : PrimitivePoint)
  let polygon := fun sheet => PairedIncrementArea.area
    ((current.edges.indexedEdges current.vertices entry.hole.boundary sheet).map value)
  polygon 0 + polygon 1

/-- The band compiler's two positive polygons equal the original excision entry's physical-hole area. -/
theorem band_physicalHoleArea (entry : Excision.AnnularEntry grid current)
    (left : TriangleReadings (cache.get i) current.mesh) (right :
      TriangleReadings (cache.get j) current.mesh) :
    let value := fun edge => (⟨edgeValuation current.mesh left.values edge,
      CanonicalEdgeValues.edgeValuation current.mesh right.values edge⟩ : PrimitivePoint)
    let polygon := fun sheet => PairedIncrementArea.area
      ((current.edges.indexedEdges current.vertices (NewtonBandWindowHole.fineHole entry.annulus (current :=
        current)).hole.boundary sheet).map value)
    polygon 0 + polygon 1 = AnnularEntry.physicalHoleArea entry
      left right := by
  intro value polygon
  apply congrArg₂ (· + ·)
  · have boundary := PhysicalHoleReadback.positive_boundary_eq current.edges current.vertices
        (first := (NewtonBandWindowHole.fineHole entry.annulus (current := current)).hole) (last := entry.hole)
        (NewtonBandWindowHole.fineHole entry.annulus (current := current)).hole_index 0
    have mappedBoundary := congrArg (fun word => PairedIncrementArea.area (word.map value)) boundary
    exact mappedBoundary
  · have boundary := PhysicalHoleReadback.positive_boundary_eq current.edges current.vertices
        (first := (NewtonBandWindowHole.fineHole entry.annulus (current := current)).hole) (last := entry.hole)
        (NewtonBandWindowHole.fineHole entry.annulus (current := current)).hole_index 1
    have mappedBoundary := congrArg (fun word => PairedIncrementArea.area (word.map value)) boundary
    exact mappedBoundary

end AnnularEntry

namespace PairedBranchRequest

variable {base : FramedPuncturedGrid curve branches higher} {lifted :
  LiftedPuncturedGrid base}
  {bank : BasedBranchBank lifted}
    {preparation : NewtonPreparation
    base.bank.toBranchCellBank}
  {target radius : Rational} {grid :
    NewtonGrid preparation target radius}
  {current : LiftedPuncturedGrid grid.punctured}
  {domains : FaceDomainBank current.frames
    grid.faces.regulars} {i j : Fin genus}
  {entry : Excision.AnnularEntry grid current} {sheet : Fin 2}
  {leftFixed : FaceMagnitudeBank domains
    (Curves.Hyperelliptic.Periods.PeriodMatrix.standardDifferential i)}
  {rightFixed : FaceMagnitudeBank domains
    (Curves.Hyperelliptic.Periods.PeriodMatrix.standardDifferential j)}
  {error : Rational} {floor stage : Nat} {cache :
    Numerics domains stage}

/-- The paired branch request reads exactly the original excision entry's physical-hole area on the supplied triangle
readings. -/
theorem physicalHoleArea_eq (request : PairedBranchRegion.PairedBranchRequest bank entry sheet leftFixed rightFixed
  error floor)
    (left : TriangleReadings (cache.get i) current.mesh) (right :
      TriangleReadings (cache.get j) current.mesh) :
    PhysicalCorrection.physicalHoleArea request left right =
      AnnularEntry.physicalHoleArea entry left right := by
  let value := fun edge => (⟨edgeValuation current.mesh left.values edge,
    CanonicalEdgeValues.edgeValuation current.mesh right.values edge⟩ : PrimitivePoint)
  apply congrArg₂ (· + ·)
  · have boundary := PhysicalHoleReadback.positive_boundary_eq current.edges current.vertices
        (first := (WindowHole.fineHole request.outer (current := current)).hole) (last := entry.hole)
        (WindowHole.fineHole request.outer (current := current)).hole_index 0
    have mappedBoundary := congrArg (fun word => PairedIncrementArea.area (word.map value)) boundary
    exact mappedBoundary
  · have boundary := PhysicalHoleReadback.positive_boundary_eq current.edges current.vertices
        (first := (WindowHole.fineHole request.outer (current := current)).hole) (last := entry.hole)
        (WindowHole.fineHole request.outer (current := current)).hole_index 1
    have mappedBoundary := congrArg (fun word => PairedIncrementArea.area (word.map value)) boundary
    exact mappedBoundary

end PairedBranchRequest
end Purelib.Curves.Hyperelliptic.Meshes.Newton.PhysicalHoleReadback
