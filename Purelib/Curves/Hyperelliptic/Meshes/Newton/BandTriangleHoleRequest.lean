module
import Purelib.Data.Nat.Order
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic

import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.MagnitudeBank
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonBandWindowCircuits
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonBandWindowHole
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Topology.Polygon.Stokes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PolarizedWordArea
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.AreaRequests
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.Faces
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.LiftedBoundary
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.PairedAreaRequests
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.PrimitiveComparison
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CanonicalEdgeValues
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.BilinearIdentity
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SelectedTrianglePartition
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Geometry.Path.Gaussian.PairedIncrementArea
import Purelib.Topology.Mesh.RetracingWords
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.LapAreaRequest
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.BandWindowSelectedRequest
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.BandHolePolygonRequest
import Batteries.Logic
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion.CircuitAreas
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchCircuits
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SingleHoleCircuit
import Purelib.Data.Gaussian.Components.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Geometry.Grid.Extension
import Purelib.Polynomial.Geometry.Grid.WindowBoundary
import Purelib.Polynomial.Geometry.Grid.WindowCircuitOrder
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedFaces
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridBoundary
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Roots.Newton.NewtonPathBudget
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Roots.SquareRoot.Grid.Walk.ChainComparison
import Purelib.Topology.Surface.Sewing.PrimitiveSewing
import Purelib.Tactic.Ring

open Purelib

open Purelib.Curves.Hyperelliptic.Meshes.Newton

open Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus

open Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.PairedAreaRequests.NewtonPreparation

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.BilinearIdentity

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes

open Purelib.Data.Rat

open Purelib.Integration.Path

open Purelib.Curves.Hyperelliptic.Periods

open Purelib.Curves.Hyperelliptic.RootContinuation

open Purelib.Topology.Mesh

open Purelib.Topology.Polygon

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PolarizedWordArea

public section

open Purelib.Data

/-! The selected fine annular area cancels the positive physical-hole
polygons, with all errors paid by the actual outer Newton-band budget. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.BandTriangleHoleRequest

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Topology.Polygon.Stokes (PrimitivePoint)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CanonicalEdgeValues (edgeValuation)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.BilinearIdentity.BilinearPolarization (mix extract)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SelectedTrianglePartition (selectedFullTriangleArea)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes (LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid.BranchCellBank (NewtonPreparation NewtonGrid)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.Faces (AnnularFaces)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.LiftedBoundary (Lifted)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.PrimitiveComparison.Lifted (OuterPreparation)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.AreaRequests.NewtonPreparation (AreaRequest)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.PairedAreaRequests.NewtonPreparation.AreaRequest
  (PairedComparison)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.MagnitudeBank (FaceMagnitudeBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings (TriangleReadings)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes.RegularMeshes (Numerics)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.LapAreaRequest (lapAreaRequest)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.BandWindowSelectedRequest (selectedTriangleRequest)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.BandHolePolygonRequest (holePolygonRequest)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonBandWindowCircuits (fineCompiler)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonBandWindowHole (fineHole)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PolarizedWordArea.BilinearPolarization
  (extract_wordArea_mix)
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix (standardDifferential)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction.Compatibility

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchCellBank curve
    branches higher}
  {preparation : NewtonPreparation original} {target
    radius : Rational}
  {request : AreaRequest preparation
    target radius}
  {index : Branches.BranchIsolation.Data.Index branches} {annulus :
    AnnularFaces request.grid index}
  {lifted : LiftedPuncturedGrid request.grid.punctured} {region :
    Lifted annulus lifted}
  {prepared : OuterPreparation region}
  {domains : FaceDomainBank lifted.frames
    request.grid.faces.regulars} {i j : Fin genus}

/-- Choose a common stage bounding the selected Newton-band triangles plus both physical-hole polygons.

The original outer-lap, selected-triangle and hole-polygon requests share the supplied magnitude banks and pay the bound
of forty times the outer target. -/
@[expose] def triangleHoleRequest (comparison : PairedComparison request prepared i j domains)
    (first : FaceMagnitudeBank domains (PeriodMatrix.standardDifferential i))
    (second : FaceMagnitudeBank domains (PeriodMatrix.standardDifferential j)) (floor : Nat) :
    {threshold : Nat // floor ≤ threshold ∧
      ∀ stage (cache : Numerics domains stage)
        (left : TriangleReadings (cache.get i) lifted.mesh) (right :
          TriangleReadings (cache.get j) lifted.mesh),
        threshold ≤ stage →
        let value := fun edge => (⟨edgeValuation lifted.mesh left.values edge,
          CanonicalEdgeValues.edgeValuation lifted.mesh right.values edge⟩ : PrimitivePoint)
        let physical := fun sheet => PairedIncrementArea.area
          ((lifted.edges.indexedEdges lifted.vertices (NewtonBandWindowHole.fineHole annulus (current :=
            lifted)).hole.boundary sheet).map value)
        Gaussian.Norm.Basic.normSq (SelectedTrianglePartition.selectedFullTriangleArea left right (fun
          position =>
          decide ((request.grid.faces.regulars[position.val]'position.isLt).cell.box.Refines
            (request.grid.bands.box index))) + (physical 0 + physical 1)) ≤ 40 * target } := by
  let outer := LapAreaRequest.lapAreaRequest comparison first second floor
  let triangles := BandWindowSelectedRequest.selectedTriangleRequest annulus first second target request.budget.positive
    floor
  let hole := BandHolePolygonRequest.holePolygonRequest annulus first second target request.budget.positive floor
  refine ⟨max outer.val (max triangles.val hole.val), outer.property.1.trans (Nat.Order.le_max_left _ _), ?_⟩
  intro stage cache left right later value physical
  have outerBound := outer.property.2 stage cache left right ((Nat.Order.le_max_left _ _).trans later)
  have triangleBound := triangles.property.2 stage cache left right
    ((Nat.Order.le_max_left _ _).trans ((Nat.Order.le_max_right _ _).trans later))
  have holeBound := hole.property.2 stage cache left right
    ((Nat.Order.le_max_right _ _).trans ((Nat.Order.le_max_right _ _).trans later))
  let lap := fun sheet => PairedIncrementArea.area
    ((lifted.edges.indexedEdges lifted.vertices annulus.boundary sheet).map value)
  let kept := fun sheet => PairedIncrementArea.area
    ((NewtonBandWindowCircuits.fineCompiler annulus (current := lifted) sheet).word.map value)
  let selected := SelectedTrianglePartition.selectedFullTriangleArea left right (fun position =>
    decide ((request.grid.faces.regulars[position.val]'position.isLt).cell.box.Refines (request.grid.bands.box index)))
  have readback (sheet : Fin 2) :
      BilinearPolarization.extract (fun
        coefficient => lifted.edges.chainArea lifted.vertices
        (BilinearPolarization.mix (CanonicalEdgeValues.edgeValuation lifted.mesh left.values)
          (CanonicalEdgeValues.edgeValuation lifted.mesh right.values) coefficient)
        annulus.boundary sheet - RetracingWords.wordArea
          (BilinearPolarization.mix (CanonicalEdgeValues.edgeValuation lifted.mesh left.values)
            (CanonicalEdgeValues.edgeValuation lifted.mesh right.values) coefficient)
          (NewtonBandWindowCircuits.fineCompiler annulus (current := lifted) sheet).word) = lap sheet - kept sheet := by
    have distribute (a b : Gaussian.Basic.Canonical → Gaussian.Basic.Canonical) :
        BilinearPolarization.extract (fun
          coefficient => a coefficient - b coefficient) =
          BilinearPolarization.extract a -
          BilinearPolarization.extract b := by
      unfold BilinearPolarization.extract
      ring1
    exact (distribute _ _).trans (congrArg₂ (· - ·)
      (BilinearPolarization.extract_wordArea_mix _ _ _) (BilinearPolarization.extract_wordArea_mix _ _ _))
  dsimp only at triangleBound
  rw [readback 0, readback 1] at triangleBound
  change Gaussian.Norm.Basic.normSq ((lap 0 - kept 0) + (lap 1 - kept 1) - selected) < target at triangleBound
  change Gaussian.Norm.Basic.normSq ((kept 0 + kept 1) - (physical 0 + physical 1)) ≤ target at holeBound
  change Gaussian.Norm.Basic.normSq (lap 0 + lap 1) ≤ 16 * target at outerBound
  have defects := (Gaussian.Norm.Bounds.normSq_add_le_two
      ((lap 0 - kept 0) + (lap 1 - kept 1) - selected)
      ((kept 0 + kept 1) - (physical 0 + physical 1))).trans
    (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (Fraction.Order.Arithmetic.add_le_add_direct
      triangleBound.le holeBound) (by decide))
  have estimate := (Gaussian.Norm.Bounds.normSq_sub_le_two (lap 0 + lap 1)
      (((lap 0 - kept 0) + (lap 1 - kept 1) - selected) +
        ((kept 0 + kept 1) - (physical 0 + physical 1)))).trans
    (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (Fraction.Order.Arithmetic.add_le_add_direct outerBound
      defects) (by decide))
  rw [show (lap 0 + lap 1) - (((lap 0 - kept 0) + (lap 1 - kept 1) - selected) +
      ((kept 0 + kept 1) - (physical 0 + physical 1))) = selected + (physical 0 + physical 1) by ring1] at estimate
  exact estimate.trans_eq (by ring1)

end Purelib.Curves.Hyperelliptic.Meshes.Newton.BandTriangleHoleRequest
