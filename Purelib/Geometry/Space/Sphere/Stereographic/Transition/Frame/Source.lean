module

public import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Frame.Differential
public import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Path.Period
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Radial
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Actual original frame-correction source admission

The same original retained frame forms contract with the original prepared
quarter tangent. Their genuine partial readbacks identify the physical
frame trace differential. Each original restored source cell thereby admits
the actual frame correction, using its own retained coefficient table and
payment, rather than a proposed connection transgression or winding value.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Transition.FramePath

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field Gram Connection Curvature)
open Purelib.Geometry.Rational.Plane
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical

variable {boundaries : Sector.Boundaries} {preparations : boundaries.Preparations}
variable {metricPartials : Field.Expressions metric}
variable {connectionExpressions : Connection.Expressions metric metricPartials}
variable {curvatureExpressions : Curvature.Expressions connectionExpressions}
variable {scaled : Connection.Scaled curvatureExpressions densityFactor.factorization}

/-- Read the actual retained frame form on the same original prepared tangent under the original restoring map.

This reader consumes the supplied frame-coordinate/form banks and original
quotient tangent cache. The actual original restoring derivative supplies
the coordinate Jacobian; no frame, map differential or source is rebuilt.
-/
@[expose] def frameRestoredTurning (change : Connection.Scaled.FrameChange scaled pullback)
    {index : Quadrant} (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (anchor time : Rational) : Rational :=
  let target := (anchor + time) / (1 - anchor * time)
  let original := boundaries.point index 1 target
  let velocity := Sector.Radial.arcTangent prepared target
  (velocity.x * (change.forms.get 0).eval (Point.environment original) +
    velocity.y * (change.forms.get 1).eval (Point.environment original)) *
      ((Circle.Parameter.restore anchor).derivativeEval (Cast.Path.ofCoordinate time)).re

section

variable (edges : Edges preparations) (partials : Derivatives edges) (index : Quadrant) (time : Rational)
variable {admission : expressions.Admitted (boundaries.point index 1 time)}
variable (mapData : RationalMap.Differential expressions (boundaries.point index 1 time) admission)
variable {targetAdmitted : metric.Admitted mapData.image}
variable {data : Field.Differential metric mapData.image targetAdmitted}
variable (frame : Gram.Frame data.form (densityFactor.parameterMap data) (⟨1, 0⟩ : Point Rational))
variable (connection : Connection data)

include mapData frame connection

/-- The same original frame forms on the actual supplied quarter tangent equal the genuine stored frame-trace rate. -/
theorem frame_turning (change : Connection.Scaled.FrameChange scaled pullback) :
    (Sector.Radial.arcTangent (preparations.get index) time).x *
        (change.forms.get 0).eval (Point.environment (boundaries.point index 1 time)) +
      (Sector.Radial.arcTangent (preparations.get index) time).y *
        (change.forms.get 1).eval (Point.environment (boundaries.point index 1 time)) =
      Turn.Path.turning (edges.get index).val (partials.get index).val 1 time := by
  have unit := boundaries.arc_radius index time
  rewrite [frame_forms_along_circle mapData frame connection change unit, turning_eq]
  have norm : ((preparations.get index).position 1 time).norm = 1 := by
    change (boundaries.point index 1 time).x * (boundaries.point index 1 time).x +
      1 * (boundaries.point index 1 time).y * (boundaries.point index 1 time).y = 1
    rewrite [Fraction.Field.one_mul]
    exact (radiusSquared_eval _).symm.trans unit
  dsimp only [Turn.Differential.eta]
  rewrite [norm, Fraction.Field.div_eq_mul_inv_direct, show (1 : Rational)⁻¹ = 1 from by decide]
  change -2 * ((boundaries.point index 1 time).x * ((preparations.get index).tangent 1 time).im -
    (boundaries.point index 1 time).y * ((preparations.get index).tangent 1 time).re) =
      -2 * (((boundaries.point index 1 time).x * ((preparations.get index).tangent 1 time).im -
        (boundaries.point index 1 time).y * ((preparations.get index).tangent 1 time).re) * 1)
  ring1

end

section

variable (edges : Edges preparations) (partials : Derivatives edges) (index : Quadrant) (anchor time : Rational)
variable {admission : expressions.Admitted (boundaries.point index 1 ((anchor + time) / (1 - anchor * time)))}
variable (mapData : RationalMap.Differential expressions
  (boundaries.point index 1 ((anchor + time) / (1 - anchor * time))) admission)
variable {targetAdmitted : metric.Admitted mapData.image}
variable {data : Field.Differential metric mapData.image targetAdmitted}
variable (frame : Gram.Frame data.form (densityFactor.parameterMap data) (⟨1, 0⟩ : Point Rational))
variable (connection : Connection data)

include mapData frame connection

/-- The original frame-correction bank has the same genuine restored pullback as its stored polynomial trace. -/
theorem frame_restored_turning (change : Connection.Scaled.FrameChange scaled pullback) :
    frameRestoredTurning change (preparations.get index) anchor time =
      restoredTurning (edges.get index).val (partials.get index).val anchor time := by
  dsimp only [frameRestoredTurning, restoredTurning]
  rewrite [frame_turning edges partials index _ mapData frame connection change]
  rfl

end

/-- An actual admitted source cell pays the original frame-correction pullback with the same actual model and allowance.

The supplied map differential and original target frame are indexed at this
actual restored source point. Their genuine coordinate derivative and form
laws identify the coefficient in the same retained original source model.
The original restoring domain and weighted residual payment are preserved.
-/
theorem frame_source_cell (edges : Edges preparations) (partials : Derivatives edges) (index : Quadrant)
    {program : RefinementProgram} {anchor stop : Rational}
    (admitted : RestoredAdmission (edges.get index).val (partials.get index).val program anchor stop)
    (depth : Nat) (parameter : Rational) (lower : 0 ≤ parameter) (upper : parameter ≤ 1)
    {admission : expressions.Admitted
      (boundaries.point index 1 ((anchor + parameter * stop) / (1 - anchor * (parameter * stop))))}
    (mapData : RationalMap.Differential expressions
      (boundaries.point index 1 ((anchor + parameter * stop) / (1 - anchor * (parameter * stop)))) admission)
    {targetAdmitted : metric.Admitted mapData.image}
    {data : Field.Differential metric mapData.image targetAdmitted}
    (frame : Gram.Frame data.form (densityFactor.parameterMap data) (⟨1, 0⟩ : Point Rational))
    (connection : Connection data) (change : Connection.Scaled.FrameChange scaled pullback) :
    (Circle.Parameter.restore anchor).Defined (Cast.Path.ofCoordinate (parameter * stop)) ∧
      ∀ cell, cell ∈ (program.model depth).cells →
        Norm.Basic.normSq
          (cell.displacement * Evaluation.eval cell.polynomial (Cast.Path.ofCoordinate parameter) -
            (⟨stop * frameRestoredTurning change (preparations.get index) anchor (parameter * stop), 0⟩ : Canonical)) ≤
          cell.weightedAllowance := by
  have original := admitted depth parameter lower upper
  refine ⟨original.1, ?_⟩
  intro cell member
  have paid := original.2 cell member
  rewrite [← frame_restored_turning edges partials index anchor (parameter * stop)
    mapData frame connection change] at paid
  exact paid

/-- Whole-cell admission of the actual original frame-correction bank at every supplied original point cache.

The proposition retains the correction and preparation owners. Each
restored point is checked through its supplied original map differential,
target metric, coordinate frame and connection. These caches are quantified
inputs; admission neither constructs them nor replaces the source model.
-/
abbrev FrameRestoredAdmission (change : Connection.Scaled.FrameChange scaled pullback)
    {index : Quadrant} (prepared : Turning.Prepared (boundaries.curve index 1) 0 1)
    (program : RefinementProgram) (anchor stop : Rational) : Prop :=
  ∀ depth parameter, 0 ≤ parameter → parameter ≤ 1 →
    ∀ {admission : expressions.Admitted
      (boundaries.point index 1 ((anchor + parameter * stop) / (1 - anchor * (parameter * stop))))}
      (mapData : RationalMap.Differential expressions
        (boundaries.point index 1 ((anchor + parameter * stop) / (1 - anchor * (parameter * stop)))) admission)
      {targetAdmitted : metric.Admitted mapData.image} {data : Field.Differential metric mapData.image targetAdmitted}
      (_frame : Gram.Frame data.form (densityFactor.parameterMap data) (⟨1, 0⟩ : Point Rational))
      (_connection : Connection data),
      (Circle.Parameter.restore anchor).Defined (Cast.Path.ofCoordinate (parameter * stop)) ∧
        ∀ cell, cell ∈ (program.model depth).cells →
          Norm.Basic.normSq
            (cell.displacement * Evaluation.eval cell.polynomial (Cast.Path.ofCoordinate parameter) -
              (⟨stop * frameRestoredTurning change prepared anchor (parameter * stop), 0⟩ : Canonical)) ≤
            cell.weightedAllowance

/-- The same actual original program admission transfers to the retained physical frame-correction bank everywhere. -/
theorem frame_restored_admission (edges : Edges preparations) (partials : Derivatives edges) (index : Quadrant)
    (change : Connection.Scaled.FrameChange scaled pullback) {program : RefinementProgram} {anchor stop : Rational}
    (admitted : RestoredAdmission (edges.get index).val (partials.get index).val program anchor stop) :
    FrameRestoredAdmission change (preparations.get index) program anchor stop := by
  intro depth parameter lower upper admission mapData targetAdmitted data frame connection
  exact frame_source_cell edges partials index admitted depth parameter lower upper mapData frame connection change

/-- The same ordered source loop admits the actual retained correction bank on all four original prepared arcs. -/
abbrev FrameLoopAdmission (change : Connection.Scaled.FrameChange scaled pullback)
    (original : boundaries.Preparations) (programs : List RefinementProgram) : Prop :=
  ∃ first second third fourth : List RefinementProgram,
    programs = ((first ++ second) ++ third) ++ fourth ∧
    List.Forall₂ (fun program (window : Rational × Rational) =>
      FrameRestoredAdmission change (original.get 0) program window.1 window.2)
      first [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)] ∧
    List.Forall₂ (fun program (window : Rational × Rational) =>
      FrameRestoredAdmission change (original.get 1) program window.1 window.2)
      second [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)] ∧
    List.Forall₂ (fun program (window : Rational × Rational) =>
      FrameRestoredAdmission change (original.get 2) program window.1 window.2)
      third [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)] ∧
    List.Forall₂ (fun program (window : Rational × Rational) =>
      FrameRestoredAdmission change (original.get 3) program window.1 window.2)
      fourth [(0, 1 / 3), (1 / 3, 3 / 11), (2 / 3, 1 / 5)]

/-- Whole-loop trace admission transfers to the same original frame correction and its original ordered programs. -/
theorem frame_loop_admission (edges : Edges preparations) (partials : Derivatives edges)
    (change : Connection.Scaled.FrameChange scaled pullback) {programs : List RefinementProgram}
    (original : LoopAdmission edges partials programs) : FrameLoopAdmission change preparations programs := by
  have transfer (index : Quadrant) (programs : List RefinementProgram) (windows : List (Rational × Rational))
      (admitted : List.Forall₂ (fun program (window : Rational × Rational) =>
        RestoredAdmission (edges.get index).val (partials.get index).val program window.1 window.2)
        programs windows) :
      List.Forall₂ (fun program (window : Rational × Rational) =>
        FrameRestoredAdmission change (preparations.get index) program window.1 window.2) programs windows := by
    induction admitted with
    | nil => exact .nil
    | cons paid remaining induction =>
      exact .cons (frame_restored_admission edges partials index change paid) induction
  obtain ⟨first, second, third, fourth, order, firstAdmission, secondAdmission, thirdAdmission, fourthAdmission⟩ :=
    original
  exact ⟨first, second, third, fourth, order, transfer 0 _ _ firstAdmission, transfer 1 _ _ secondAdmission,
    transfer 2 _ _ thirdAdmission, transfer 3 _ _ fourthAdmission⟩

end Purelib.Geometry.Space.Sphere.Stereographic.Transition.FramePath
