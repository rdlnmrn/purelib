module

public import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Path.Differential
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Loop
import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Quarter
import Purelib.Data.List.Map
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Tactic.Ring

/-!
# Original circle sources admitting the actual overlap frame trace

The original restored circle source models are scaled by the derived
factor twice the imaginary unit. Their genuine cell values then admit the
real turning differential of the same retained polynomial frame edge and
actual derivative bank. Both original restoring maps and weighted source
allowances remain unchanged except for the original squared-norm scaling.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Transition.FramePath

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Path.Primitive (PrimitivePath)

variable {boundaries : Sector.Boundaries} {preparations : boundaries.Preparations}

/-- Read the actual retained frame-edge turning under the same original restoring expression and its true derivative. -/
@[expose] def restoredTurning (edge : PolynomialEdge) (partials : VectorData (DensePolynomial Rational) 2)
    (anchor time : Rational) : Rational :=
  Turn.Path.turning edge partials 1 ((anchor + time) / (1 - anchor * time)) *
    ((Circle.Parameter.restore anchor).derivativeEval (Cast.Path.ofCoordinate time)).re

/-- The same supplied original circle derivative cache reads the derived minus-two physical frame turning pullback. -/
theorem restored_turning_eq (edges : Edges preparations) (partials : Derivatives edges) (index : Quadrant)
    (differential : RationalCurve.Differential (Circle.circle (Sector.base index)))
    (differential_eq : differential = (preparations.get index).differential.cast (boundaries.arc_curve index))
    (anchor time : Rational) :
    restoredTurning (edges.get index).val (partials.get index).val anchor time =
      -2 * Circle.Logarithm.restoredTurning (Sector.base index) differential anchor time := by
  let target := (anchor + time) / (1 - anchor * time)
  have point := congrArg (fun curve : RationalCurve => curve.point target) (boundaries.arc_curve index)
  have tangent : differential.tangent target = (preparations.get index).differential.tangent target := by
    rewrite [differential_eq, RationalCurve.Differential.cast_tangent]
    rfl
  dsimp only [restoredTurning, Circle.Logarithm.restoredTurning]
  rewrite [turning_eq]
  change (-2 * Turn.Differential.eta
    ⟨((boundaries.curve index 1).point target).re, ((boundaries.curve index 1).point target).im⟩
    ⟨((preparations.get index).differential.tangent target).re,
      ((preparations.get index).differential.tangent target).im⟩) * _ = _
  rewrite [point, ← tangent]
  ring1

/-- Actual whole-cell source admission of the same original frame-edge turning under an original restoring map.

Every original model cell retains its own coefficient table, displacement
and weighted allowance. The target is the actual retained frame trace with
its genuine cached tangent, including the restoring map's true derivative.
-/
abbrev RestoredAdmission (edge : PolynomialEdge) (partials : VectorData (DensePolynomial Rational) 2)
    (program : RefinementProgram) (anchor stop : Rational) : Prop :=
  ∀ depth parameter, 0 ≤ parameter → parameter ≤ 1 →
    (Circle.Parameter.restore anchor).Defined (Cast.Path.ofCoordinate (parameter * stop)) ∧
      ∀ cell, cell ∈ (program.model depth).cells →
        Norm.Basic.normSq
          (cell.displacement * Evaluation.eval cell.polynomial (Cast.Path.ofCoordinate parameter) -
            (⟨stop * restoredTurning edge partials anchor (parameter * stop), 0⟩ : Canonical)) ≤
          cell.weightedAllowance

/-- Actual twice-imaginary-scaled source models admit the physical frame differential with their own payments.

The signed factor is derived from the same retained frame-edge tangent,
not its independently scanned winding. Original integrand scaling supplies
the actual cells and their squared-norm allowances; no source period value
or connection-correction identity is assumed.
-/
theorem restored_admission (edges : Edges preparations) (partials : Derivatives edges) (index : Quadrant)
    (differential : RationalCurve.Differential (Circle.circle (Sector.base index)))
    (differential_eq : differential = (preparations.get index).differential.cast (boundaries.arc_curve index))
    {program : RefinementProgram} {anchor stop : Rational}
    (admission : Circle.Logarithm.RestoredAdmission differential program anchor stop) :
    RestoredAdmission (edges.get index).val (partials.get index).val (program.scale ⟨0, 2⟩) anchor stop := by
  intro depth parameter lower upper
  have scaled := Circle.Logarithm.restored_admission_scaled admission (⟨0, 2⟩ : Canonical)
    depth parameter lower upper
  refine ⟨scaled.1, ?_⟩
  intro cell member
  have paid := scaled.2 cell member
  have physical : (⟨0, 2⟩ : Canonical) *
      ⟨0, stop * Circle.Logarithm.restoredTurning (Sector.base index) differential anchor (parameter * stop)⟩ =
        ⟨stop * restoredTurning (edges.get index).val (partials.get index).val anchor (parameter * stop), 0⟩ := by
    rewrite [restored_turning_eq edges partials index differential differential_eq]
    apply Basic.ext
    · change 0 * 0 - 2 * (stop * _) = stop * (-2 * _)
      ring1
    · change 0 * (stop * _) + 2 * 0 = 0
      ring1
  rewrite [physical] at paid
  exact paid

/-- Actual integrand scaling transports every original ordered whole-cell admission to its physical frame trace. -/
private theorem scaled_admissions (edges : Edges preparations) (partials : Derivatives edges) (index : Quadrant)
    (differential : RationalCurve.Differential (Circle.circle (Sector.base index)))
    (differential_eq : differential = (preparations.get index).differential.cast (boundaries.arc_curve index))
    (programs : List RefinementProgram) (windows : List (Rational × Rational))
    (original : List.Forall₂ (fun program (window : Rational × Rational) =>
      Circle.Logarithm.RestoredAdmission differential program window.1 window.2) programs windows) :
    List.Forall₂ (fun program (window : Rational × Rational) =>
      RestoredAdmission (edges.get index).val (partials.get index).val program window.1 window.2)
      (programs.map (fun program => program.scale ⟨0, 2⟩)) windows := by
  induction original with
  | nil => exact .nil
  | cons admission remaining induction =>
    exact .cons (restored_admission edges partials index differential differential_eq admission) induction

/-- A supplied actual scaled quarter bank admits the retained frame edge on all three original source windows.

Both ordered source banks remain supplied inputs. Their exact construction
equalities are erased adoption evidence. All three whole-cell admissions
consume the same original curve differential and frame derivative bank.
-/
theorem quarter_admission (edges : Edges preparations) (partials : Derivatives edges) (index : Quadrant)
    (differential : RationalCurve.Differential (Circle.circle (Sector.base index)))
    (differential_eq : differential = (preparations.get index).differential.cast (boundaries.arc_curve index))
    (source : Chart.Anchored.AnchoredChart
      (CoherentNamed.Coherence.exact ((Circle.circle (Sector.base index)).point 0)))
    (programs scaledPrograms : List RefinementProgram)
    (programs_eq : programs =
      (Circle.Logarithm.quarter (Sector.base index) (Sector.Boundaries.base_nonzero index) source).2.programs)
    (scaled_eq : scaledPrograms = programs.map (fun program => program.scale ⟨0, 2⟩)) :
    List.Forall₂ (fun program (window : Rational × Rational) =>
      RestoredAdmission (edges.get index).val (partials.get index).val program window.1 window.2)
      scaledPrograms [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)] := by
  have original := Circle.Logarithm.quarter_admission (Sector.base index)
    (Sector.Boundaries.base_nonzero index) source differential
  cases programs_eq
  cases scaled_eq
  exact scaled_admissions edges partials index differential differential_eq _ _ original

/-- An ordered source loop admits the same four stored frame edges and derivative banks on their original windows. -/
abbrev LoopAdmission (edges : Edges preparations) (partials : Derivatives edges)
    (scaledPrograms : List RefinementProgram) : Prop :=
  ∃ first second third fourth : List RefinementProgram,
    scaledPrograms = ((first ++ second) ++ third) ++ fourth ∧
    List.Forall₂ (fun program (window : Rational × Rational) =>
      RestoredAdmission (edges.get 0).val (partials.get 0).val program window.1 window.2)
      first [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)] ∧
    List.Forall₂ (fun program (window : Rational × Rational) =>
      RestoredAdmission (edges.get 1).val (partials.get 1).val program window.1 window.2)
      second [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)] ∧
    List.Forall₂ (fun program (window : Rational × Rational) =>
      RestoredAdmission (edges.get 2).val (partials.get 2).val program window.1 window.2)
      third [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)] ∧
    List.Forall₂ (fun program (window : Rational × Rational) =>
      RestoredAdmission (edges.get 3).val (partials.get 3).val program window.1 window.2)
      fourth [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)]

/-- The supplied twelve-program scaled loop admits its four original frame edges in their original cyclic order.

The loop, original source occurrences, scaled occurrences and derivative
views are retained inputs. Their construction equalities are erased. The
four source windows consume the same stored frame edges and partial banks;
their whole-cell residuals use the actual scaled models' own allowances.
-/
theorem unitLoop_admission (edges : Edges preparations) (partials : Derivatives edges)
    (differentials : (index : Quadrant) → RationalCurve.Differential (Circle.circle (Sector.base index)))
    (differential_eq : ∀ index, differentials index =
      (preparations.get index).differential.cast (boundaries.arc_curve index))
    (seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1))
    (loop : (terminal : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact 1)) ×
      PrimitivePath seed.output terminal.output)
    (loop_eq : loop = Circle.Logarithm.unitLoop seed)
    (programs scaledPrograms : List RefinementProgram)
    (programs_eq : programs = loop.2.programs)
    (scaled_eq : scaledPrograms = programs.map (fun program => program.scale ⟨0, 2⟩)) :
    LoopAdmission edges partials scaledPrograms := by
  obtain ⟨first, second, third, fourth, order, firstAdmission, secondAdmission, thirdAdmission, fourthAdmission⟩ :=
    Circle.Logarithm.unitLoop_admission seed (differentials 0) (differentials 1) (differentials 2) (differentials 3)
  refine ⟨first.map (fun program => program.scale ⟨0, 2⟩), second.map (fun program => program.scale ⟨0, 2⟩),
    third.map (fun program => program.scale ⟨0, 2⟩), fourth.map (fun program => program.scale ⟨0, 2⟩),
    ?_, ?_, ?_, ?_, ?_⟩
  · rewrite [scaled_eq, programs_eq, loop_eq, order]
    rewrite [Purelib.Data.List.Map.map_append, Purelib.Data.List.Map.map_append, Purelib.Data.List.Map.map_append]
    rfl
  · exact scaled_admissions edges partials 0 (differentials 0) (differential_eq 0) _ _ firstAdmission
  · exact scaled_admissions edges partials 1 (differentials 1) (differential_eq 1) _ _ secondAdmission
  · exact scaled_admissions edges partials 2 (differentials 2) (differential_eq 2) _ _ thirdAdmission
  · exact scaled_admissions edges partials 3 (differentials 3) (differential_eq 3) _ _ fourthAdmission

end Purelib.Geometry.Space.Sphere.Stereographic.Transition.FramePath
