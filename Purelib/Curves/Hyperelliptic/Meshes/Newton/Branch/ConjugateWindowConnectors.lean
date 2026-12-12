module
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic

import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.MagnitudeBank
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion.PolarizedConnectors
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchCircuits
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonOriginalAnnularFaces
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CanonicalEdgeValues
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.BilinearIdentity
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Polynomial.Geometry.Grid.CellBoundary
import Purelib.Topology.Mesh.RetracingWords
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Branch.WindowCircuits
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion.ConjugateConnectors
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion.CircuitAreas
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Geometry.Grid.Extension
import Purelib.Polynomial.Geometry.Grid.WindowCircuitOrder
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Roots.SquareRoot.Grid.Walk.ChainComparison
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.PrimitiveSewing
import Purelib.Tactic.Ring

open Purelib.Topology.Mesh

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Polynomial

open Purelib.Curves.Hyperelliptic

open Purelib

public section

/-! Requested connector decay inside an original branch-cell window.
The retained hole polygon remains subtracted from the outer boundary. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.Branch.ConjugateWindowConnectors

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchCircuits.BranchCellBank.CircuitPartition
open Purelib.Curves.Hyperelliptic.Periods
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.BilinearIdentity

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {original : Branches.BranchCellBank curve branches higher}
  {preparation : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonPreparation original} {target radius :
    Fraction.Rational}
  {grid : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonGrid preparation target radius} {index :
    Branches.BranchIsolation.Data.Index branches}
  {current : Meshes.LiftedPuncturedGrid grid.punctured}

variable {domains : PuncturedGrid.Face.DomainBanks.FaceDomainBank current.frames
  grid.faces.regulars} {i j : Fin genus}

/-- All connector requests are constructed from the two magnitude banks.
The hole and fine-cell polygons both remain in the comparison. -/
theorem fine_conjugate_polygons_accurate (region : RootContinuation.NewtonOriginalAnnularFaces.OriginalAnnularFaces grid
  index) (sheet : Fin 2)
    (first : PuncturedGrid.Face.MagnitudeBank.FaceMagnitudeBank domains
      (PeriodMatrix.standardDifferential i))
    (second : PuncturedGrid.Face.MagnitudeBank.FaceMagnitudeBank domains
      (PeriodMatrix.standardDifferential j))
    (error : Fraction.Rational) (positive : 0 < error) (floor : Nat) :
    let compiled := WindowCircuits.fineCompiler (current := current) region sheet
    let request := PuncturedGrid.Inclusion.PolarizedConnectors.PolarizedConnectorRequest.build
      compiled current.mesh first second error positive floor
    let threshold := max floor request.index
    floor ≤ threshold ∧ ∀ stage (leftBank : PuncturedGrid.Face.PrimitiveData.FacePrimitiveBank
      (PeriodMatrix.standardDifferential i) stage domains)
      (rightBank : PuncturedGrid.Face.PrimitiveData.FacePrimitiveBank
        (PeriodMatrix.standardDifferential j) stage domains)
      (left : PuncturedGrid.TrianglePrimitiveReadings.TriangleReadings leftBank current.mesh)
        (right : PuncturedGrid.TrianglePrimitiveReadings.TriangleReadings rightBank current.mesh),
      threshold ≤ stage →
      Gaussian.Norm.Basic.normSq
        (BilinearPolarization.extract (fun coefficient =>
        let value := BilinearPolarization.mix (fun edge =>
          Gaussian.Basic.conj (PuncturedGrid.CanonicalEdgeValues.edgeValuation
          current.mesh left.values edge))
          (PuncturedGrid.CanonicalEdgeValues.edgeValuation current.mesh right.values) coefficient
        current.edges.chainArea current.vertices value
          (grid.shrunk.included.resplit (Geometry.Grid.CellBoundary.Cell.boundaryWalk (original.cell index)
            (original.cell_mem index)) ((original.cell index).anchor_mem (original.cell_mem index))) sheet -
            RetracingWords.wordArea value compiled.word -
        Geometry.Grid.CellBoundary.sumValues (fun occurrence => RetracingWords.wordArea value
          occurrence.word) compiled.regulars)) ≤ error := by
  intro compiled request threshold
  constructor
  · exact Nat.Order.le_max_left _ _
  intro stage leftBank rightBank left right later
  have equal (coefficient : Gaussian.Basic.Canonical) :
      let value := BilinearPolarization.mix (fun edge =>
        Gaussian.Basic.conj (PuncturedGrid.CanonicalEdgeValues.edgeValuation current.mesh
        left.values edge))
        (PuncturedGrid.CanonicalEdgeValues.edgeValuation current.mesh right.values) coefficient
      current.edges.chainArea current.vertices value
        (grid.shrunk.included.resplit (Geometry.Grid.CellBoundary.Cell.boundaryWalk (original.cell index)
          (original.cell_mem index)) ((original.cell index).anchor_mem (original.cell_mem index))) sheet -
          RetracingWords.wordArea value compiled.word =
        RetracingWords.AreaTerm.total value compiled.areaTerms := by
    intro value
    have same := WindowCircuits.fineCompiler_area region sheet value
      (BilinearPolarization.mix_reverse _ _
      (fun edge => by rw [PuncturedGrid.CanonicalEdgeValues.edgeValuation_reverse]; rfl)
      (PuncturedGrid.CanonicalEdgeValues.edgeValuation_reverse current.mesh right.values)
        coefficient)
    change _ = RetracingWords.wordArea value compiled.word + RetracingWords.AreaTerm.total
      value compiled.areaTerms at same
    rw [same]
    ring1
  have extracted := BilinearPolarization.extract_congr (fun
    coefficient =>
    congrArg (fun area => area - Geometry.Grid.CellBoundary.sumValues (fun occurrence =>
      RetracingWords.wordArea
      (BilinearPolarization.mix (fun edge =>
        Gaussian.Basic.conj (PuncturedGrid.CanonicalEdgeValues.edgeValuation current.mesh
        left.values edge))
        (PuncturedGrid.CanonicalEdgeValues.edgeValuation current.mesh right.values) coefficient)
          occurrence.word) compiled.regulars)
      (equal coefficient))
  exact (congrArg Gaussian.Norm.Basic.normSq extracted).trans_le
    (PuncturedGrid.Inclusion.ConjugateConnectors.PolarizedConnectorRequest.conjugate_accurate
    request left right ((Nat.Order.le_max_right _ _).trans later))

end Purelib.Curves.Hyperelliptic.Meshes.Newton.Branch.ConjugateWindowConnectors
