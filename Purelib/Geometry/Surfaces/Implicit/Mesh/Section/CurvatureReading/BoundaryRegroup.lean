module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading.Boundary
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin
import Purelib.Data.Rat.Fraction.Field

/-! # Regroup an edited original mesh reading by its retained finite cell assignments -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading

open FaceLift (CurvatureObservation)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_ite_eq sumFin_mul_right sumFin_swap sumFin_zero)
open Purelib.Data.Fin (divNat divNat_mkDivMod modNat modNat_mkDivMod)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
variable {prepared : Prepared input equation} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
variable {original : CurvatureReading prepared spatialDepth extraDepth quarter} {atomCount : Nat}
variable {covers : Fin prepared.flat.faceCount → List Box}

/-- Assign each retained original face, row and column to at most one finite atom. -/
public abbrev CellAssignment (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    (atomCount : Nat) :=
  (face : Fin prepared.flat.faceCount) →
    Fin (original.faces.get face).2.cells.length →
    Fin (original.faces.get face).2.cells.length → Option (Fin atomCount)

namespace CellAssignment

/-- Retain one secondary finite owner inside each already selected original atom. -/
public def split (selection : CellAssignment original atomCount)
    (owner : (face : Fin prepared.flat.faceCount) → Fin (original.faces.get face).2.cells.length →
      Fin (original.faces.get face).2.cells.length → Fin ownerCount) :
    CellAssignment original (atomCount * ownerCount) :=
  fun face row column => (selection face row column).map (fun selected => Fin.mkDivMod selected (owner face row column))

end CellAssignment

namespace Boundary

/-- Read the signed original contribution at one original radial cell after the actual boundary edit. -/
public def term (saved : Boundary original covers) (face : Fin prepared.flat.faceCount)
    (row column : Fin (original.faces.get face).2.cells.length) : Rational :=
  (original.faces.get face).2.spatialWeight row column * (saved.decision face row column).reading

/-- Use the actual edited contribution only at its original selected target occurrence. -/
private def assignedTerm (saved : Boundary original covers) (selection : CellAssignment original atomCount)
    (target : Fin atomCount)
    (face : Fin prepared.flat.faceCount) (row column : Fin (original.faces.get face).2.cells.length) : Rational :=
  if selection face row column = some target then saved.term face row column else 0

/-- Fold the original remaining signed area over one exact target atom index, in full-turn units. -/
public def atom (saved : Boundary original covers) (selection : CellAssignment original atomCount)
    (target : Fin atomCount) : Rational :=
  (sumFin fun face : Fin prepared.flat.faceCount =>
    (original.faces.get face).2.sumGrid (saved.assignedTerm selection target face)) / quarter.fullTurnDenominator

/-- All selected atoms together receive each actual edited contribution exactly once. -/
private theorem assignedTerm_sum (saved : Boundary original covers) (selection : CellAssignment original atomCount)
    (face : Fin prepared.flat.faceCount) (row column : Fin (original.faces.get face).2.cells.length)
    (unassigned : selection face row column = none → (saved.decision face row column).reading = 0) :
    sumFin (fun target => saved.assignedTerm selection target face row column) = saved.term face row column := by
  unfold assignedTerm
  cases chosen : selection face row column with
  | none =>
    have empty : saved.term face row column = 0 := by
      unfold term
      rw [unassigned chosen, Fraction.Field.mul_zero_direct]
    refine (sumFin_congr (fun index => ?_)).trans (sumFin_zero.trans empty.symm)
    exact ite_eq_right (fun contradiction => by cases contradiction)
  | some retained =>
    refine (sumFin_congr (fun index => ?_)).trans (sumFin_ite_eq retained (fun _ => saved.term face row column))
    by_cases aligned : index = retained
    · cases aligned
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · exact (ite_eq_right (fun equal => aligned (Option.some.inj equal).symm)).trans (ite_eq_right aligned).symm

/-- Regrouping by the exact target indices preserves the signed edited total, including all actual omissions. -/
public theorem sum_atoms_eq (saved : Boundary original covers) (selection : CellAssignment original atomCount)
    (unassigned : ∀ face row column,
      selection face row column = none → (saved.decision face row column).reading = 0) :
    sumFin (saved.atom selection) = saved.value := by
  let denominator := quarter.fullTurnDenominator
  let numerator := fun target : Fin atomCount => sumFin fun face : Fin prepared.flat.faceCount =>
    (original.faces.get face).2.sumGrid (saved.assignedTerm selection target face)
  change sumFin (fun target => numerator target / denominator) = saved.value
  have divide {size : Nat} (value : Fin size → Rational) :
      sumFin (fun index => value index / denominator) = (sumFin value) / denominator := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    exact sumFin_mul_right _ _
  rw [divide, saved.value_eq]
  change _ = sumFin (fun face => (saved.faces.get face).value)
  let actual := fun face : Fin prepared.flat.faceCount => (original.faces.get face).2.sumGrid (saved.term face)
  have terms (face : Fin prepared.flat.faceCount) :
      (saved.faces.get face).value = actual face / denominator := by
    rw [(saved.faces.get face).value_eq]
    unfold actual term
    rw [CurvatureObservation.sumGrid_eq, CurvatureObservation.sumGrid_eq]
    apply congrArg (fun value : Rational => value / denominator)
    exact sumFin_congr (fun row => sumFin_congr (fun column => congrArg (_ * ·)
      (congrArg (fun decision => decision.reading) (saved.decision_eq face row column).symm)))
  rw [sumFin_congr terms, divide]
  apply congrArg (fun value : Rational => value / denominator)
  unfold numerator actual
  rw [sumFin_swap]
  apply sumFin_congr
  intro face
  let observed := (original.faces.get face).2
  calc
    _ = sumFin (fun target => sumFin (fun row => sumFin (saved.assignedTerm selection target face row))) :=
      sumFin_congr (fun target => observed.sumGrid_eq (saved.assignedTerm selection target face))
    _ = sumFin (fun row => sumFin (fun column =>
        sumFin (fun target => saved.assignedTerm selection target face row column))) := by
      rw [sumFin_swap]
      exact sumFin_congr (fun row => sumFin_swap (fun target => saved.assignedTerm selection target face row))
    _ = sumFin (fun row => sumFin (saved.term face row)) :=
      sumFin_congr (fun row => sumFin_congr (fun column =>
        saved.assignedTerm_sum selection face row column (unassigned face row column)))
    _ = _ := (observed.sumGrid_eq (saved.term face)).symm

private theorem sum_splitTerms_eq {ownerCount : Nat} (saved : Boundary original covers)
    (selection : CellAssignment original atomCount)
    (owner : (face : Fin prepared.flat.faceCount) → Fin (original.faces.get face).2.cells.length →
      Fin (original.faces.get face).2.cells.length → Fin ownerCount)
    (target : Fin atomCount) (face : Fin prepared.flat.faceCount)
    (row column : Fin (original.faces.get face).2.cells.length) :
    sumFin (fun part => saved.assignedTerm (selection.split owner) (Fin.mkDivMod target part) face row column) =
      saved.assignedTerm selection target face row column := by
  let entry := saved.term face row column
  let branch := owner face row column
  unfold assignedTerm CellAssignment.split
  cases read : selection face row column with
  | none =>
    rw [ite_eq_right (fun impossible => by cases impossible)]
    apply (sumFin_congr (right := fun _ => (0 : Rational)) _).trans sumFin_zero
    intro part
    exact ite_eq_right (fun impossible => by cases impossible)
  | some found =>
    by_cases sameTarget : found = target
    · cases sameTarget
      rw [ite_eq_left rfl]
      refine (sumFin_congr (right := fun part => if part = branch then entry else 0) ?_).trans (sumFin_ite_eq branch _)
      intro part
      by_cases same : part = branch
      · cases same
        exact (ite_eq_left rfl).trans (ite_eq_left rfl).symm
      · exact (ite_eq_right (fun hit => by
          have equal := congrArg modNat (Option.some.inj hit)
          rw [modNat_mkDivMod, modNat_mkDivMod] at equal
          exact same equal.symm)).trans (ite_eq_right same).symm
    · rw [ite_eq_right (fun same => sameTarget (Option.some.inj same))]
      apply (sumFin_congr (right := fun _ => (0 : Rational)) _).trans sumFin_zero
      intro part
      exact ite_eq_right (fun hit => by
        have equal := congrArg divNat (Option.some.inj hit)
        rw [divNat_mkDivMod, divNat_mkDivMod] at equal
        exact sameTarget equal)

/-- Splitting an atom by an original finite owner leaves that atom's exact signed total unchanged. -/
public theorem sum_splitAtoms_eq {ownerCount : Nat} (saved : Boundary original covers)
    (selection : CellAssignment original atomCount)
    (owner : (face : Fin prepared.flat.faceCount) → Fin (original.faces.get face).2.cells.length →
      Fin (original.faces.get face).2.cells.length → Fin ownerCount) (target : Fin atomCount) :
    (sumFin fun part => saved.atom (selection.split owner) (Fin.mkDivMod target part)) =
      saved.atom selection target := by
  let denominator := quarter.fullTurnDenominator
  let split (part : Fin ownerCount) (face : Fin prepared.flat.faceCount) :=
    (original.faces.get face).2.sumGrid (saved.assignedTerm (selection.split owner) (Fin.mkDivMod target part) face)
  let unsplit (face : Fin prepared.flat.faceCount) :=
    (original.faces.get face).2.sumGrid (saved.assignedTerm selection target face)
  change sumFin (fun part => sumFin (split part) / denominator) = sumFin unsplit / denominator
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  rw [sumFin_mul_right]
  apply congrArg (fun value : Rational => value * denominator⁻¹)
  rw [sumFin_swap]
  apply sumFin_congr
  intro face
  let observed := (original.faces.get face).2
  calc
    _ = sumFin (fun part => sumFin (fun row => sumFin (fun column =>
        saved.assignedTerm (selection.split owner) (Fin.mkDivMod target part) face row column))) :=
      sumFin_congr (fun part => observed.sumGrid_eq _)
    _ = sumFin (fun row => sumFin (fun column => sumFin (fun part =>
        saved.assignedTerm (selection.split owner) (Fin.mkDivMod target part) face row column))) := by
      rw [sumFin_swap]
      exact sumFin_congr (fun row => sumFin_swap _)
    _ = sumFin (fun row => sumFin (saved.assignedTerm selection target face row)) :=
      sumFin_congr (fun row => sumFin_congr (saved.sum_splitTerms_eq selection owner target face row))
    _ = _ := (observed.sumGrid_eq _).symm

end Boundary

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading
