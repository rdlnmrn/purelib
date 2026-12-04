module

public import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Source
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Loop
import Purelib.Data.List.OfFn.Basic

/-!
# Original twelve-cell sphere source occurrences

The bounded positions refer to the supplied original program list, with
its exact retained length. Their quadrant and restoring-window readbacks
follow the original unit-loop quarter order. No quarter, stage, source
program or prepared differential is reconstructed by these adoptions.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Transition.Source.Occurrences

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Path.Primitive (PrimitivePath)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.List

/-- An original bounded position in the twelve-cell unit-loop source bank. -/
abbrev Occurrence := Fin 12

/-- Read the actual original axis quarter from its retained source-bank position. -/
@[expose] def quadrant (index : Occurrence) : Quadrant :=
  if index.val < 3 then 0 else if index.val < 6 then 1 else if index.val < 9 then 2 else 3

/-- Read the same original restoring anchor and relative endpoint within that actual quarter. -/
@[expose] def window (index : Occurrence) : Rational × Rational :=
  if index.val % 3 = 0 then (0, 1 / 3) else if index.val % 3 = 1 then (1 / 3, 3 / 11) else (2 / 3, 1 / 5)

/-- The original source positions occur in their retained quarter and within-quarter order. -/
@[expose] def indices : List Occurrence := List.ofFn (fun index => index)

/-- Read an actual supplied original source cache with its own retained list bound. -/
@[expose] def programAt (programs : List RefinementProgram) (count : programs.length = 12)
    (index : Occurrence) : RefinementProgram :=
  programs[index.val]'(by rewrite [count]; exact index.isLt)

/-- Reading all original bounded positions retains the supplied program list in exactly its original order. -/
theorem programs_readback (programs : List RefinementProgram) (count : programs.length = 12) :
    indices.map (programAt programs count) = programs := by
  rewrite [indices, OfFn.Basic.map_ofFn]
  have materialize (size : Nat) (same : programs.length = size) :
      List.ofFn (fun index : Fin size => programs[index.val]'(by rewrite [same]; exact index.isLt)) = programs := by
    cases same
    exact OfFn.Basic.ofFn_getElem programs
  exact materialize 12 count

variable (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact (1 : Canonical)))
variable (loop : (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact (1 : Canonical))) ×
  PrimitivePath seed.output terminal.output)
variable (loop_eq : loop = Circle.Logarithm.unitLoop seed)
variable (programs : List RefinementProgram) (programs_eq : programs = loop.2.programs)

include programs_eq loop_eq

/-- The actual supplied loop program list retains its original twelve-cell length. -/
theorem loop_length : programs.length = 12 :=
  (congrArg List.length programs_eq).trans
    ((congrArg (fun result => result.2.programs.length) loop_eq).trans
      (Circle.Logarithm.unitLoop_programs_length seed))

/-- Every actual bounded loop occurrence keeps the original stage's same singleton cell. -/
theorem singleton (count : programs.length = 12) (index : Occurrence) (stage : Nat) :
    ∃ cell, ((programAt programs count index).model stage).cells = [cell] := by
  have member : programAt programs count index ∈ programs := List.getElem_mem _
  have actual : programs = (Circle.Logarithm.unitLoop seed).2.programs :=
    programs_eq.trans (congrArg (fun result => result.2.programs) loop_eq)
  have retained : programAt programs count index ∈ (Circle.Logarithm.unitLoop seed).2.programs :=
    actual ▸ member
  exact Circle.Logarithm.unitLoop_model_singletons seed _ retained stage

omit programs_eq loop_eq

/-- Three original quarter admissions expose precisely their same retained program occurrences. -/
private theorem quarter_entries {base : Canonical}
    {differential : RationalCurve.Differential (Circle.circle base)} {originals : List RefinementProgram}
    (admitted : List.Forall₂ (fun program (entry : Rational × Rational) =>
      Circle.Logarithm.RestoredAdmission differential program entry.1 entry.2)
      originals [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)]) :
    ∃ first middle last, originals = [first, middle, last] ∧
      Circle.Logarithm.RestoredAdmission differential first 0 (1 / 3) ∧
      Circle.Logarithm.RestoredAdmission differential middle (1 / 3) (3 / 11) ∧
      Circle.Logarithm.RestoredAdmission differential last (2 / 3) (1 / 5) := by
  cases admitted with
  | cons first remaining =>
    cases remaining with
    | cons middle remaining =>
      cases remaining with
      | cons last remaining =>
        cases remaining
        exact ⟨_, _, _, rfl, first, middle, last⟩

include programs_eq loop_eq

/-- Every actual retained loop position admits its own supplied original quadrant differential and restoring window.

The original loop admission exposes its four original quarter lists. Their
actual ordered program occurrences identify this same bounded source
position, without selecting a new branch, quarter or source-stage family.
-/
theorem admission
    (differentials : (index : Quadrant) → RationalCurve.Differential (Circle.circle (Sector.base index)))
    (count : programs.length = 12) (index : Occurrence) :
    Circle.Logarithm.RestoredAdmission (differentials (quadrant index)) (programAt programs count index)
      (window index).1 (window index).2 := by
  obtain ⟨first, second, third, fourth, order, firstAdmission, secondAdmission, thirdAdmission, fourthAdmission⟩ :=
    Circle.Logarithm.unitLoop_admission seed (differentials 0) (differentials 1) (differentials 2) (differentials 3)
  obtain ⟨p0, p1, p2, first_eq, a0, a1, a2⟩ := quarter_entries firstAdmission
  obtain ⟨p3, p4, p5, second_eq, a3, a4, a5⟩ := quarter_entries secondAdmission
  obtain ⟨p6, p7, p8, third_eq, a6, a7, a8⟩ := quarter_entries thirdAdmission
  obtain ⟨p9, p10, p11, fourth_eq, a9, a10, a11⟩ := quarter_entries fourthAdmission
  have actual : programs = [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11] := by
    have same := programs_eq.trans ((congrArg (fun result => result.2.programs) loop_eq).trans order)
    rewrite [first_eq, second_eq, third_eq, fourth_eq] at same
    exact same
  have read : programAt programs count index =
      [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11][index.val]'index.isLt :=
    getElem_congr actual (Eq.refl index.val) _
  rewrite [read]
  have positions : ∀ value : Occurrence,
      value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3 ∨ value = 4 ∨ value = 5 ∨
        value = 6 ∨ value = 7 ∨ value = 8 ∨ value = 9 ∨ value = 10 ∨ value = 11 := by decide
  rcases positions index with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a0
  · exact a1
  · exact a2
  · exact a3
  · exact a4
  · exact a5
  · exact a6
  · exact a7
  · exact a8
  · exact a9
  · exact a10
  · exact a11

end Purelib.Geometry.Space.Sphere.Stereographic.Transition.Source.Occurrences
