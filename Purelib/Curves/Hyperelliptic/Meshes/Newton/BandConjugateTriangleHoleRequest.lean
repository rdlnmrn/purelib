module
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Gaussian.Basic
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
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.ConjugateTriangleAreas
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.BilinearIdentity
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Geometry.Path.Gaussian.PairedIncrementArea
import Purelib.Topology.Mesh.RetracingWords
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.ConjugateLapAreaRequest
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.BandConjugateWindowSelectedRequest
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.BandConjugateHolePolygonRequest
import Mathlib.Algebra.Ring.Defs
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

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.BilinearIdentity

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid

public section

/-! The selected fine annular area cancels the positive physical-hole
polygons, with all errors paid by the actual outer Newton-band budget. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.BandConjugateTriangleHoleRequest

open Purelib.Curves
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Integration
open Purelib.Curves.Hyperelliptic
open Purelib

open Purelib.Data.Rat.Fraction.Compatibility

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {original : Branches.BranchCellBank curve branches higher}
  {preparation : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonPreparation original} {target radius :
    Fraction.Rational}
  {request : Annulus.AreaRequests.NewtonPreparation.AreaRequest preparation target radius}
  {index : Branches.BranchIsolation.Data.Index branches} {annulus :
    Annulus.Faces.AnnularFaces request.grid index}
  {lifted : Meshes.LiftedPuncturedGrid request.grid.punctured} {region :
    Annulus.LiftedBoundary.Lifted annulus lifted}
  {prepared : Annulus.PrimitiveComparison.Lifted.OuterPreparation region}
  {domains : Face.DomainBanks.FaceDomainBank lifted.frames
    request.grid.faces.regulars} {i j : Fin genus}

/-- Prepare a common threshold bounding the selected conjugate annular triangles plus both positive physical-hole
polygons.

The retained outer-lap, selected-triangle and hole-polygon requests share the original magnitude banks and pay the
fortyfold outer target on every later cache. -/
@[expose] def conjugateTriangleHoleRequest (comparison :
  Annulus.PairedAreaRequests.NewtonPreparation.AreaRequest.PairedComparison request prepared
  i j domains)
    (first : Face.MagnitudeBank.FaceMagnitudeBank domains
      (Periods.PeriodMatrix.standardDifferential i))
    (second : Face.MagnitudeBank.FaceMagnitudeBank domains
      (Periods.PeriodMatrix.standardDifferential j)) (floor : Nat) :
    {threshold : Nat // floor ≤ threshold ∧
      ∀ stage (cache : RegularDomainMeshes.RegularMeshes.Numerics domains stage)
        (left : TrianglePrimitiveReadings.TriangleReadings (cache.get i) lifted.mesh)
          (right : TrianglePrimitiveReadings.TriangleReadings (cache.get j)
          lifted.mesh),
        threshold ≤ stage →
        let value := fun edge => (⟨Gaussian.Basic.conj
          (CanonicalEdgeValues.edgeValuation lifted.mesh left.values edge),
          CanonicalEdgeValues.edgeValuation lifted.mesh right.values edge⟩ :
            Topology.Polygon.Stokes.PrimitivePoint)
        let physical := fun sheet => Path.PairedIncrementArea.area
          ((lifted.edges.indexedEdges lifted.vertices (RootContinuation.NewtonBandWindowHole.fineHole (current :=
            lifted) annulus).hole.boundary sheet).map value)
        Gaussian.Norm.Basic.normSq
          (ConjugateTriangleAreas.selectedConjugateFullTriangleArea left right (fun
          position =>
          decide ((request.grid.faces.regulars[position.val]'position.isLt).cell.box.Refines
            (request.grid.bands.box index))) + (physical 0 + physical 1)) ≤ 40 * target } := by
  let outer := Annulus.ConjugateLapAreaRequest.conjugateLapAreaRequest comparison first
    second floor
  let triangles := BandConjugateWindowSelectedRequest.selectedConjugateTriangleRequest
    annulus first second target request.budget.positive floor
  let hole := BandConjugateHolePolygonRequest.conjugateHolePolygonRequest annulus first
    second target request.budget.positive floor
  refine ⟨max outer.val (max triangles.val hole.val), outer.property.1.trans (Nat.Order.le_max_left _ _), ?_⟩
  intro stage cache left right later value physical
  have outerBound := outer.property.2 stage cache left right ((Nat.Order.le_max_left _ _).trans later)
  have triangleBound := triangles.property.2 stage cache left right
    ((Nat.Order.le_max_left _ _).trans ((Nat.Order.le_max_right _ _).trans later))
  have holeBound := hole.property.2 stage cache left right
    ((Nat.Order.le_max_right _ _).trans ((Nat.Order.le_max_right _ _).trans later))
  let lap := fun sheet => Path.PairedIncrementArea.area
    ((lifted.edges.indexedEdges lifted.vertices annulus.boundary sheet).map value)
  let kept := fun sheet => Path.PairedIncrementArea.area
    ((RootContinuation.NewtonBandWindowCircuits.fineCompiler (current := lifted) annulus sheet).word.map value)
  let selected := ConjugateTriangleAreas.selectedConjugateFullTriangleArea left right
    (fun position =>
    decide ((request.grid.faces.regulars[position.val]'position.isLt).cell.box.Refines (request.grid.bands.box index)))
  have readback (sheet : Fin 2) :
      BilinearPolarization.extract (fun coefficient =>
        lifted.edges.chainArea lifted.vertices
        (BilinearPolarization.mix (fun edge =>
          Gaussian.Basic.conj (CanonicalEdgeValues.edgeValuation lifted.mesh
          left.values edge)) (CanonicalEdgeValues.edgeValuation lifted.mesh
          right.values) coefficient)
        annulus.boundary sheet - Topology.Mesh.RetracingWords.wordArea
          (BilinearPolarization.mix (fun edge =>
            Gaussian.Basic.conj (CanonicalEdgeValues.edgeValuation
            lifted.mesh left.values edge)) (CanonicalEdgeValues.edgeValuation
            lifted.mesh right.values) coefficient)
          (RootContinuation.NewtonBandWindowCircuits.fineCompiler (current := lifted) annulus sheet).word) = lap sheet -
            kept sheet := by
    have distribute (a b : Gaussian.Basic.Canonical → Gaussian.Basic.Canonical) :
        BilinearPolarization.extract (fun coefficient => a
          coefficient - b coefficient) =
          BilinearPolarization.extract a -
          BilinearPolarization.extract b := by
      unfold BilinearPolarization.extract
      ring1
    exact (distribute _ _).trans (congrArg₂ (· - ·)
      (PuncturedGrid.Paired.PolarizedWordArea.BilinearPolarization.extract_wordArea_mix _ _ _)
        (PuncturedGrid.Paired.PolarizedWordArea.BilinearPolarization.extract_wordArea_mix _ _ _))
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

end Purelib.Curves.Hyperelliptic.Meshes.Newton.BandConjugateTriangleHoleRequest
