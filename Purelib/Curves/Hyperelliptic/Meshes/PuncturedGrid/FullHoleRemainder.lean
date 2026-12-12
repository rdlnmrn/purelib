module
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NeighborPerimeterSums
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CornerTriangleAreas
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.GlobalPerimeterIdentity
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.FacePerimeters
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PhysicalComponentValues
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PhysicalSideChords
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularSideNeighbors
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SelectedPerimeterIdentity
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SelectedPhysicalComponents
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.HoleSelectionPartition
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.HoleAreaRemainder
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PhysicalComponentCorrection
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NormalizedNumerics
import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Dense.Basic
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Tactic.Ring

public section

/-! The full hole-side remainder is exactly the hole part of the original
physical correction, with the actual normalized endpoint chords removed. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.FullHoleRemainder

open Purelib
open Purelib.Algebra
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CornerTriangleAreas
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.GlobalPerimeterIdentity
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PhysicalComponentCorrection
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PhysicalComponentValues
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PhysicalSideChords
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PhysicalSideChords.RegularMeshes
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SelectedPerimeterIdentity
open Purelib.Curves.Hyperelliptic.Meshes
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
open Purelib.Data.Rat
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces RegularFace)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes (RegularMeshes)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes.RegularMeshes (CommonCuts Preflights
  Numerics)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest (TwoSheetRequest)
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings (TriangleReadings)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.HoleAreaRemainder (sideAreaRemainder)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PhysicalComponentCorrection (physicalComponentCorrection
  componentTriangleArea)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PhysicalComponentValues (PhysicalComponent)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PhysicalComponentValues.SideNeighbor (componentValue)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SelectedPerimeterIdentity.SelectedSides (value)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SelectedPhysicalComponents (componentEvaluation)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.HoleSelectionPartition (fullHoleEvaluation omittedHoleEvaluation
  fullHoleEvaluation_partition)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.GlobalPerimeterIdentity.FacePerimeters (sideSum)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PhysicalComponentCorrection.FacePerimeters (componentPerimeter)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_sub sumFin_add sumFin_neg sumFin_swap sumFin_zero)
attribute [local congr] FiniteSum.Fin.sumFin_congr
variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}
  {lifted : LiftedPuncturedGrid base} {domains :
    FaceDomainBank lifted.frames base.faces.regulars}
  {cuts : CommonCuts domains}
    {coarseDepth : Nat} {fixed : (sheet : Fin 2) →
    Preflights domains sheet}
  {target : Rational} {i j : Fin genus} {stage : Nat} {cache :
    RegularDomainMeshes.RegularMeshes.Numerics domains stage}
  {request : TwoSheetRequest (fun sheet =>
    RegularMeshes.build domains cuts sheet
    coarseDepth) fixed target}

/-- The original physical-component projection preserves subtraction. -/
private theorem component_sub {face : RegularFace base.bank.toBranchCellBank} {side :
  GridSide}
    (neighbor : PuncturedFaces.SideNeighbor base.faces face side) (component : PhysicalComponent
      base.faces)
    (a b : Gaussian) : SideNeighbor.componentValue neighbor component (a - b) =
      SideNeighbor.componentValue neighbor component a - SideNeighbor.componentValue neighbor component b := by
  cases neighbor with
  | exterior _ => cases component <;> rfl
  | neighbor _ _ _ location =>
    cases location with
    | regular _ _ => cases component <;> exact (Data.Gaussian.Basic.sub_self _).symm
    | hole found _ =>
      cases component with
      | exterior => exact (sub_self _).symm
      | hole hole =>
        change (if hole = found then a - b else 0) =
          (if hole = found then a else 0) - (if hole = found then b else 0)
        by_cases same : hole = found
        · simp only [ite_eq_left same, -eq_self, -iff_self]; rfl
        · simp only [ite_eq_right same, -eq_self, -iff_self]; rfl

/-- The original physical-component projection preserves the sum over both retained sheets. -/
private theorem component_sum {face : RegularFace base.bank.toBranchCellBank} {side :
  GridSide}
    (neighbor : PuncturedFaces.SideNeighbor base.faces face side) (component : PhysicalComponent
      base.faces)
    (values : Fin 2 → Gaussian) : SideNeighbor.componentValue neighbor component
      (FiniteSum.Fin.sumFin values) = FiniteSum.Fin.sumFin (fun sheet => SideNeighbor.componentValue neighbor component
      (values sheet)) := by
  cases neighbor with
  | exterior _ => cases component <;> rfl
  | neighbor _ _ _ location =>
    cases location with
    | regular _ _ => cases component <;> rfl
    | hole found _ =>
      cases component with
      | exterior => exact FiniteSum.Fin.sumFin_zero.symm
      | hole hole =>
        change (if hole = found then FiniteSum.Fin.sumFin values else 0) =
          FiniteSum.Fin.sumFin (fun sheet => if hole = found then values sheet else 0)
        by_cases same : hole = found
        · rewrite [ite_eq_left same]
          exact (FiniteSum.Fin.sumFin_congr (fun sheet => ite_eq_left same)).symm
        · rewrite [ite_eq_right same]
          exact (FiniteSum.Fin.sumFin_congr (fun sheet => ite_eq_right same)).trans
            FiniteSum.Fin.sumFin_zero |>.symm

/-- The original physical-component projection sends zero to zero. -/
private theorem component_zero {face : RegularFace base.bank.toBranchCellBank} {side :
  GridSide}
    (neighbor : PuncturedFaces.SideNeighbor base.faces face side) (component : PhysicalComponent
      base.faces) :
    SideNeighbor.componentValue neighbor component (0 : Gaussian) = 0 := by
  cases neighbor with
  | exterior _ => cases component <;> rfl
  | neighbor _ _ _ location =>
    cases location with
    | regular _ _ => cases component <;> rfl
    | hole _ _ => cases component with
      | exterior => rfl
      | hole _ => exact ite_self _

/-- The original physical-component projection preserves negation. -/
private theorem component_neg {face : RegularFace base.bank.toBranchCellBank} {side :
  GridSide}
    (neighbor : PuncturedFaces.SideNeighbor base.faces face side) (component : PhysicalComponent
      base.faces) (v : Gaussian) :
    SideNeighbor.componentValue neighbor component (-v) = -SideNeighbor.componentValue neighbor component v := by
  have equal := FullHoleRemainder.component_sub neighbor component 0 v
  simpa only [zero_sub, FullHoleRemainder.component_zero, -eq_self, -iff_self]
    using equal

/-- The complete two-sheet side remainder of one physical component equals its original perimeter-minus-triangle
correction. -/
theorem component_remainder (perimeters : Matched.FacePerimeters (request := request) cache.normalize i j)
    (neighbors : PuncturedFaces.NeighborBank base.faces)
    (left : TrianglePrimitiveReadings.TriangleReadings (cache.get i) lifted.mesh) (right :
      TrianglePrimitiveReadings.TriangleReadings (cache.get j) lifted.mesh)
    (component : PhysicalComponent base.faces) :
    SelectedPhysicalComponents.componentEvaluation neighbors (fun _ => true)
      (fun side p => FiniteSum.Fin.sumFin (fun sheet => HoleAreaRemainder.sideAreaRemainder perimeters p sheet side))
        component =
      PhysicalComponentCorrection.physicalComponentCorrection perimeters neighbors left right component := by
  let neighbor := fun (position : Fin base.faces.regulars.length) (side : GridSide) =>
    NeighborPerimeterSums.BranchCellBank.PuncturedFaces.FaceNeighbors.at (neighbors.entries.get position) side
  let project := fun position side (amount : Gaussian) => componentValue (neighbor position side) component amount
  let chord := fun position sheet side => Numerics.sideChord cache.normalize i j position sheet side
  let remainderTotal := fun side => sumFin (fun position => project position side
    (sumFin (fun sheet => sideAreaRemainder perimeters position sheet side)))
  let perimeterTotal := fun side => sumFin (fun position => project position side
    (sideSum perimeters side position))
  let chordTotal := fun side => sumFin (fun position => sumFin (fun sheet =>
    project position side (chord position sheet side)))
  have atFace (position : Fin base.faces.regulars.length) (side : GridSide) :
      project position side (sumFin (fun sheet => sideAreaRemainder perimeters position sheet side)) =
        project position side (sideSum perimeters side position) -
          sumFin (fun sheet => project position side (chord position sheet side)) := by
    let parts := fun sheet => match side with
      | .bottom => ((perimeters.perimeters.get position).get sheet).bottom
      | .right => ((perimeters.perimeters.get position).get sheet).right
      | .top => ((perimeters.perimeters.get position).get sheet).top
      | .left => ((perimeters.perimeters.get position).get sheet).left
    have pointwise (sheet : Fin 2) :
        sideAreaRemainder perimeters position sheet side = parts sheet - chord position sheet side := by
      simp only [sideAreaRemainder, -eq_self, -iff_self]
      cases side <;> rfl
    have split : sumFin (fun sheet => sideAreaRemainder perimeters position sheet side) =
        sideSum perimeters side position - sumFin (fun sheet => chord position sheet side) :=
      (sumFin_congr pointwise).trans (sumFin_sub parts (fun sheet => chord position sheet side))
    exact (congrArg (project position side) split).trans
      ((component_sub (neighbor position side) component _ _).trans
        (congrArg (fun total => project position side (sideSum perimeters side position) - total)
          (component_sum (neighbor position side) component (fun sheet => chord position sheet side))))
  have sideSplit (side : GridSide) :
      remainderTotal side = perimeterTotal side - chordTotal side :=
    (sumFin_congr (fun position => atFace position side)).trans (sumFin_sub _ _)
  have zeroChord (side : GridSide)
      (zero : ∀ position sheet, chord position sheet side = 0) : chordTotal side = 0 :=
    (sumFin_congr (fun position => (sumFin_congr (fun sheet =>
      (congrArg (project position side) (zero position sheet)).trans
        (component_zero (neighbor position side) component))).trans sumFin_zero)).trans sumFin_zero
  let triangle := fun position sheet (upper : Bool) =>
    TriangleReadings.bilinearArea left right (lifted.mesh.triangleIndex position sheet upper)
  have rightChord : chordTotal .right =
      sumFin (fun sheet => sumFin (fun position => project position .right (triangle position sheet false))) :=
    (sumFin_congr (fun position => sumFin_congr (fun sheet => congrArg (project position .right)
      (TriangleReadings.normalized_right_chord left right position sheet)))).trans (sumFin_swap _)
  have topChord : chordTotal .top =
      -sumFin (fun sheet => sumFin (fun position => project position .top (triangle position sheet true))) :=
    (sumFin_congr (fun position =>
      (sumFin_congr (fun sheet =>
        (congrArg (project position .top) (TriangleReadings.normalized_top_chord left right position sheet)).trans
          (component_neg (neighbor position .top) component _))).trans (sumFin_neg _))).trans
      ((sumFin_neg _).trans (congrArg Neg.neg (sumFin_swap _)))
  dsimp only [componentEvaluation, SelectedSides.value, physicalComponentCorrection, componentPerimeter,
    componentTriangleArea]
  change remainderTotal .right - remainderTotal .left - (remainderTotal .top - remainderTotal .bottom) =
    perimeterTotal .right - perimeterTotal .left - (perimeterTotal .top - perimeterTotal .bottom) -
      sumFin (fun sheet =>
        sumFin (fun position => project position .right (triangle position sheet false)) +
        sumFin (fun position => project position .top (triangle position sheet true)))
  rw [sideSplit .right, sideSplit .left, sideSplit .top, sideSplit .bottom, rightChord, topChord,
    zeroChord .bottom (Numerics.normalized_bottom_chord cache i j),
    zeroChord .left (Numerics.normalized_left_chord cache i j), sumFin_add]
  ring1

/-- The complete physical hole-side remainder equals the sum of the original indexed hole-component corrections.

The equality retains the normalized endpoint chords and all actual side and sheet occurrences. -/
theorem fullHoleEvaluation_eq_correction (perimeters : Matched.FacePerimeters (request := request)
  cache.normalize i j)
    (neighbors : PuncturedFaces.NeighborBank base.faces)
    (left : TrianglePrimitiveReadings.TriangleReadings (cache.get i) lifted.mesh) (right :
      TrianglePrimitiveReadings.TriangleReadings (cache.get j) lifted.mesh) :
    HoleSelectionPartition.fullHoleEvaluation neighbors (fun side p => FiniteSum.Fin.sumFin (fun sheet =>
      HoleAreaRemainder.sideAreaRemainder perimeters p sheet side)) =
      FiniteSum.Fin.sumFin (fun hole => PhysicalComponentCorrection.physicalComponentCorrection perimeters neighbors
        left right (.hole hole)) := by
  let values := fun side position => sumFin (fun sheet => sideAreaRemainder perimeters position sheet side)
  have omitted : omittedHoleEvaluation neighbors (fun _ => true) values = 0 := by
    unfold omittedHoleEvaluation
    change sumFin (fun _ : Fin base.faces.regulars.length => (0 : Gaussian)) - sumFin (fun _ => 0) -
      (sumFin (fun _ => 0) - sumFin (fun _ => 0)) = 0
    rewrite [sumFin_zero]
    ring1
  have selected := fullHoleEvaluation_partition neighbors (fun _ => true) values
  rw [omitted, add_zero] at selected
  exact selected.trans (sumFin_congr (fun hole => component_remainder perimeters neighbors left right (.hole hole)))

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.FullHoleRemainder
