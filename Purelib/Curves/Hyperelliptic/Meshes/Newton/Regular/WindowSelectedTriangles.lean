module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CornerTriangleAreas
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.LoopMonodromy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SelectedPerimeterIdentity
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Polynomial.Geometry.Grid.CellBoundary
import Purelib.Polynomial.Geometry.Grid.Extension
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.FinePolygonAggregate
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonOriginalRegularFaces
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Regular.WindowConnectors
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Regular.WindowCells
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion.CircuitSheets
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SelectedTrianglePartition
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion.CircuitAreas
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchCircuits
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Geometry.Grid.WindowBoundary
import Purelib.Polynomial.Geometry.Grid.WindowCircuitOrder
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix

open Purelib

open Purelib.Algebra

open Purelib.Curves.Hyperelliptic.Meshes.Newton.Regular

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CornerTriangleAreas

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.LoopMonodromy

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchCircuits.BranchCellBank

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SelectedPerimeterIdentity

open Purelib.Polynomial.Geometry.Grid

open Purelib.Polynomial.Geometry.Grid.Extension

open Purelib.Curves.Hyperelliptic.RootContinuation

public section

/-! The two original boundary traversals account for every triangle of
the selected regular region, with the actual cached face positions. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.Regular.WindowSelectedTriangles

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes (LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid.BranchCellBank (NewtonPreparation NewtonGrid)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonOriginalRegularFaces (OriginalRegularFaces)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (RegularFace)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings (TriangleReadings)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CornerTriangleAreas.TriangleReadings (bilinearArea)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes.RegularMeshes (Numerics)
open Purelib.Polynomial.Geometry.Grid.CellBoundary (sumValues)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.FinePolygonAggregate (fineTriangleArea)
open Purelib.Curves.Hyperelliptic.Meshes.Newton.Regular.WindowConnectors (fineCompiler fineOrder)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchCircuits.BranchCellBank.CircuitPartition
  (compileResplit_two_sheets)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SelectedTrianglePartition (selectedFullTriangleArea)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_succ)
attribute [local congr] Purelib.Algebra.FiniteSum.Fin.sumFin_congr

variable {genus : Nat} {curve : Hyperelliptic.Basic.HyperellipticCurve genus} {branches :
  Hyperelliptic.Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {original : Hyperelliptic.Branches.BranchCellBank curve
    branches higher}
  {preparation : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonPreparation original} {target
    radius : Purelib.Data.Rat.Fraction.Rational}
  {grid : Hyperelliptic.RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonGrid preparation target
    radius}
    {face : Hyperelliptic.Meshes.PuncturedGridFaces.RegularFace original}
  {current : Hyperelliptic.Meshes.LiftedPuncturedGrid grid.punctured}
  {domains : Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks.FaceDomainBank current.frames
    grid.faces.regulars} {i j : Fin genus}
  {stage : Nat} {cache : Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes.RegularMeshes.Numerics
    domains stage}

/-- Both initial sheets together cover the retained face triangles, even when the compiler transports them along
different stems. -/
theorem fine_triangles_selected (region : NewtonOriginalRegularFaces.OriginalRegularFaces grid face)
    (left : TrianglePrimitiveReadings.TriangleReadings (cache.get i) current.mesh) (right :
      TrianglePrimitiveReadings.TriangleReadings (cache.get j) current.mesh) :
    CellBoundary.sumValues (FinePolygonAggregate.fineTriangleArea left right) (WindowConnectors.fineCompiler (current :=
      current) region 0).regulars +
      CellBoundary.sumValues (FinePolygonAggregate.fineTriangleArea left right) (WindowConnectors.fineCompiler (current
        := current) region 1).regulars =
      SelectedTrianglePartition.selectedFullTriangleArea left right (fun position =>
        decide ((grid.faces.regulars[position.val]'position.isLt).cell.box.Refines face.cell.box)) := by
  let value := fun position sheet =>
    TriangleReadings.bilinearArea left right (current.mesh.triangleIndex position sheet false) +
      TriangleReadings.bilinearArea left right (current.mesh.triangleIndex position sheet true)
  have paired := CircuitPartition.compileResplit_two_sheets
    (CoordinateInclusion.refl grid.punctured.bank.grid) current.edges current.vertices
    (fun point member => (BranchCellBank.referenceAt grid.punctured.bank.toBranchCellBank point member).toLoop)
    (grid.shrunk.included.vertex (face.cell.anchor_mem face.member))
    (WindowConnectors.fineOrder (current := current) region 0).partition value 0 1 (by decide)
  have positions := WindowCells.fineCompiler_position_sum (current := current) region 0
    (fun position => value position 0 + value position 1)
  refine paired.trans (positions.trans ?_)
  apply FiniteSum.Fin.sumFin_congr
  intro position
  dsimp only [SelectedTrianglePartition.selectedFullTriangleArea, SelectedSides.value]
  change (if (grid.faces.regulars[position.val]'position.isLt).cell.box.Refines face.cell.box
    then value position 0 + value position 1 else 0) =
    FiniteSum.Fin.sumFin (fun sheet : Fin 2 =>
      (if decide ((grid.faces.regulars[position.val]'position.isLt).cell.box.Refines face.cell.box) = true then
        TriangleReadings.bilinearArea left right (current.mesh.triangleIndex position sheet false) else 0) +
      (if decide ((grid.faces.regulars[position.val]'position.isLt).cell.box.Refines face.cell.box) = true then
        TriangleReadings.bilinearArea left right (current.mesh.triangleIndex position sheet true) else 0))
  by_cases selected : (grid.faces.regulars[position.val]'position.isLt).cell.box.Refines face.cell.box
  · rw [ite_eq_left selected]
    have each (sheet : Fin 2) :
        (if decide ((grid.faces.regulars[position.val]'position.isLt).cell.box.Refines face.cell.box) = true then
          TriangleReadings.bilinearArea left right (current.mesh.triangleIndex position sheet false) else 0) +
        (if decide ((grid.faces.regulars[position.val]'position.isLt).cell.box.Refines face.cell.box) = true then
          TriangleReadings.bilinearArea left right (current.mesh.triangleIndex position sheet true) else 0) = value
            position sheet := by
      rw [ite_eq_left (decide_eq_true selected), ite_eq_left (decide_eq_true selected)]
    rw [FiniteSum.Fin.sumFin_congr each]
    rw [FiniteSum.Fin.sumFin_succ, FiniteSum.Fin.sumFin_succ]
    change value position 0 + value position 1 = value position 0 + (value position 1 + 0)
    rw [add_zero]
  · rw [ite_eq_right selected]
    symm
    refine Eq.trans (b := FiniteSum.Fin.sumFin (fun _ : Fin 2 => (0 : Data.Gaussian.Basic.Canonical))) ?_
      FiniteSum.Fin.sumFin_zero
    apply FiniteSum.Fin.sumFin_congr
    intro sheet
    rw [ite_eq_right (by intro selectedTrue; exact selected (of_decide_eq_true selectedTrue)),
      ite_eq_right (by intro selectedTrue; exact selected (of_decide_eq_true selectedTrue)), add_zero]

end Purelib.Curves.Hyperelliptic.Meshes.Newton.Regular.WindowSelectedTriangles
