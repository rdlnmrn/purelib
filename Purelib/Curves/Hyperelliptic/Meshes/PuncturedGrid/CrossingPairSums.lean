module
import Purelib.Data.Rat.Fraction
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.CrossingBank
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.FacePerimeters
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.LiftedSides
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularSideNeighbors
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Roots.SquareRoot.Grid.RootEdgeBank
import Purelib.Roots.SquareRoot.Grid.RootFrames
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.SheetSums
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NeighborCrossingAgreement
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Integration.Rectangular.RectangularStitchedPerimeter
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedFaceLocations
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.Readings.RectangularObservationAssembly
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps

open Purelib.Algebra

open Purelib.Curves

open Purelib.Data.Rat

open Purelib.Geometry

open Purelib.Curves.Hyperelliptic

open Purelib.Roots

@[expose] public section

/-! Collapse the actual retained crossings over both sheets before pairing faces. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CrossingPairSums

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : Branches.BranchCellBank curve branches higher}
  {frames : SquareRoot.Grid.RootFrames bank.grid} {vertices : SquareRoot.Grid.LiftedVertices.VertexBank
    bank.grid} {edges : SquareRoot.Grid.RootEdgeBank frames}
  {faces : Meshes.PuncturedGridFaces.PuncturedFaces bank} {domains :
    Face.DomainBanks.FaceDomainBank frames faces.regulars}
  {cuts : RegularDomainMeshes.RegularMeshes.CommonCuts domains} {coarseDepth : Nat}
    {fixed : (sheet : Fin 2) → RegularDomainMeshes.RegularMeshes.Preflights domains
    sheet} {target : Fraction.Rational}
  {mesh : Meshes.GridLiftedMesh.LiftedMesh vertices edges faces}
  {firstPosition : Fin faces.regulars.length} {firstSheet : Fin 2}

variable {request : TwoSheetBilinearRequest.TwoSheetRequest (fun sheet =>
  RegularDomainMeshes.RegularMeshes.build domains cuts sheet coarseDepth) fixed
  target}

variable {i j : Fin genus} {firstParent secondParent : Fin 2} {tolerance : Fraction.Rational} {floor stage : Nat}
  {first : mesh.LocatedFace firstPosition firstSheet} {nextPosition : Fin faces.regulars.length}

variable {cache : RegularDomainMeshes.RegularMeshes.Numerics domains stage}

/-- Decide whether two original rational boxes match along the specified grid side. -/
instance (side : GridSide) (first next : Rational.Box) : Decidable
  (side.Matches first next) := by
  cases side <;> unfold GridSide.Matches <;> infer_instance

/-- Extract the actual retained horizontal crossing when the original boxes satisfy the matching side equations. -/
private def horizontalRetained (outcome : Matched.CrossingBank.HorizontalOutcome
  request first nextPosition)
    (matching : GridSide.Matches .top faces.regulars[firstPosition.val].cell.box
      faces.regulars[nextPosition.val].cell.box) :
    { joined : Matched.LiftedSides.HorizontalCrossing request first
      nextPosition false false // outcome = .matched joined } := by
  cases outcome with
  | matched joined => exact ⟨joined, rfl⟩
  | separated obstruction =>
      cases obstruction with
      | lower different => exact (different matching.1).elim
      | upper different => exact (different matching.2.1).elim
      | boundary different => exact (different matching.2.2).elim

/-- Summing the original horizontal crossings over both sheets gives the matched top-minus-bottom perimeters, or zero
when the boxes do not match. -/
theorem CrossingBank.horizontal_pair_sum (retained :
  Matched.CrossingBank request mesh)
    (perimeters : Matched.FacePerimeters (request := request) cache i
      j)
    (firstPosition nextPosition : Fin faces.regulars.length) :
    FiniteSum.Fin.sumFin (fun sheet =>
      Matched.FacePerimeters.HorizontalOutcome.perimeterDifference perimeters
      (((retained.horizontal.get firstPosition).get sheet).get nextPosition)) =
    if GridSide.Matches .top faces.regulars[firstPosition.val].cell.box
      faces.regulars[nextPosition.val].cell.box then
      FiniteSum.Fin.sumFin (fun sheet => ((perimeters.perimeters.get firstPosition).get sheet).top) -
        FiniteSum.Fin.sumFin (fun sheet => ((perimeters.perimeters.get nextPosition).get sheet).bottom)
    else 0 := by
  by_cases matching : GridSide.Matches .top faces.regulars[firstPosition.val].cell.box
    faces.regulars[nextPosition.val].cell.box
  · rw [ite_eq_left matching]
    let chosen := fun sheet => CrossingPairSums.horizontalRetained
      (((retained.horizontal.get firstPosition).get sheet).get nextPosition) matching
    have readback : ∀ sheet,
      Matched.FacePerimeters.HorizontalOutcome.perimeterDifference perimeters
        (((retained.horizontal.get firstPosition).get sheet).get nextPosition) =
        ((perimeters.perimeters.get firstPosition).get sheet).top -
          ((perimeters.perimeters.get nextPosition).get (chosen sheet).val.crossing.next.sheet).bottom := by
      intro sheet
      exact congrArg (Matched.FacePerimeters.HorizontalOutcome.perimeterDifference
        perimeters) (chosen sheet).property
    rw [FiniteSum.Fin.sumFin_congr readback]
    exact Matched.SheetSums.HorizontalCrossing.sum_perimeters (fun sheet =>
      (retained.sources.get firstPosition).get sheet)
      (fun sheet => (chosen sheet).val) perimeters
  · rw [ite_eq_right matching]
    have zero : ∀ sheet, Matched.FacePerimeters.HorizontalOutcome.perimeterDifference
      perimeters
        (((retained.horizontal.get firstPosition).get sheet).get nextPosition) = 0 := by
      intro sheet
      cases ((retained.horizontal.get firstPosition).get sheet).get nextPosition with
      | matched joined =>
        exact (matching (NeighborCrossingAgreement.HorizontalCrossing.physical_match
          joined)).elim
      | separated obstruction => rfl
    rw [FiniteSum.Fin.sumFin_congr zero, FiniteSum.Fin.sumFin_zero]

/-- Extract the actual retained vertical crossing when the original boxes satisfy the matching side equations. -/
private def verticalRetained (outcome : Matched.CrossingBank.VerticalOutcome request
  first nextPosition)
    (matching : GridSide.Matches .right faces.regulars[firstPosition.val].cell.box
      faces.regulars[nextPosition.val].cell.box) :
    { joined : Matched.LiftedSides.VerticalCrossing request first
      nextPosition false false // outcome = .matched joined } := by
  cases outcome with
  | matched joined => exact ⟨joined, rfl⟩
  | separated obstruction =>
      cases obstruction with
      | lower different => exact (different matching.1).elim
      | upper different => exact (different matching.2.1).elim
      | boundary different => exact (different matching.2.2).elim

/-- Summing the original vertical crossings over both sheets gives the matched right-minus-left perimeters, or zero when
the boxes do not match. -/
theorem CrossingBank.vertical_pair_sum (retained : Matched.CrossingBank
  request mesh)
    (perimeters : Matched.FacePerimeters (request := request) cache i
      j)
    (firstPosition nextPosition : Fin faces.regulars.length) :
    FiniteSum.Fin.sumFin (fun sheet =>
      Matched.FacePerimeters.VerticalOutcome.perimeterDifference perimeters
      (((retained.vertical.get firstPosition).get sheet).get nextPosition)) =
    if GridSide.Matches .right faces.regulars[firstPosition.val].cell.box
      faces.regulars[nextPosition.val].cell.box then
      FiniteSum.Fin.sumFin (fun sheet => ((perimeters.perimeters.get firstPosition).get sheet).right) -
        FiniteSum.Fin.sumFin (fun sheet => ((perimeters.perimeters.get nextPosition).get sheet).left)
    else 0 := by
  by_cases matching : GridSide.Matches .right faces.regulars[firstPosition.val].cell.box
    faces.regulars[nextPosition.val].cell.box
  · rw [ite_eq_left matching]
    let chosen := fun sheet => CrossingPairSums.verticalRetained
      (((retained.vertical.get firstPosition).get sheet).get nextPosition) matching
    have readback : ∀ sheet,
      Matched.FacePerimeters.VerticalOutcome.perimeterDifference perimeters
        (((retained.vertical.get firstPosition).get sheet).get nextPosition) =
        ((perimeters.perimeters.get firstPosition).get sheet).right -
          ((perimeters.perimeters.get nextPosition).get (chosen sheet).val.crossing.next.sheet).left := by
      intro sheet
      exact congrArg (Matched.FacePerimeters.VerticalOutcome.perimeterDifference
        perimeters) (chosen sheet).property
    rw [FiniteSum.Fin.sumFin_congr readback]
    exact Matched.SheetSums.VerticalCrossing.sum_perimeters (fun sheet =>
      (retained.sources.get firstPosition).get sheet)
      (fun sheet => (chosen sheet).val) perimeters
  · rw [ite_eq_right matching]
    have zero : ∀ sheet, Matched.FacePerimeters.VerticalOutcome.perimeterDifference
      perimeters
        (((retained.vertical.get firstPosition).get sheet).get nextPosition) = 0 := by
      intro sheet
      cases ((retained.vertical.get firstPosition).get sheet).get nextPosition with
      | matched joined =>
        exact (matching (NeighborCrossingAgreement.VerticalCrossing.physical_match
          joined)).elim
      | separated obstruction => rfl
    rw [FiniteSum.Fin.sumFin_congr zero, FiniteSum.Fin.sumFin_zero]

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CrossingPairSums
