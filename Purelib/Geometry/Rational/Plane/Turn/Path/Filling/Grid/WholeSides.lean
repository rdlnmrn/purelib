module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix.Interpolation
public import Purelib.Integration.Program.Gaussian.Admission.Reversal
import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
public import Purelib.Geometry.Plane.Point.RationalMap
public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source
import Purelib.Geometry.Plane.Point.RationalMap.OneForm
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Data.Vector.Dependent

/-!
# Angular coefficients and readings of whole grid sides

The original four restriction and scan banks read the angular form
from the actual coordinate derivatives. The same scans determine
reflected and stationary connector coefficients.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.WholeSides

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data renaming Vector → VectorData
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

variable {horizontal vertical : Sparse Rational 2} {box : Box}
  (whole : WholeSides horizontal vertical box)
  (coordinates : RationalMap)
  (coordinatesOriginal : coordinates =
    ⟨RationalFunction.ofPolynomial horizontal, RationalFunction.ofPolynomial vertical⟩)
  (partials : RationalMap.FirstDerivatives)
  (partialsOriginal : RationalMap.FirstDerivatives.Equations coordinates partials)
  (norm : RationalFunction 2) (forms : VectorData (RationalFunction 2) 2)
  (formsOriginal : ∀ direction, forms.get direction = RationalFunction.div
    (RationalFunction.sub (RationalFunction.mul coordinates.x ((partials.get direction).get 1))
      (RationalFunction.mul coordinates.y ((partials.get direction).get 0))) norm)
  (parameter : Rational) (positive : 0 < parameter)
  (normDefined : ∀ point : Canonical, box.Contains point →
    norm.Defined (environment (⟨point.re, point.im⟩ : Point Rational)))
  (normNonzero : ∀ point : Canonical, box.Contains point →
    norm.eval (environment (⟨point.re, point.im⟩ : Point Rational)) ≠ 0)
  (normValue : ∀ point : Canonical, box.Contains point →
    norm.eval (environment (⟨point.re, point.im⟩ : Point Rational)) =
      (⟨(coordinates.eval (⟨point.re, point.im⟩ : Point Rational)).x,
        (coordinates.eval (⟨point.re, point.im⟩ : Point Rational)).y⟩ : Pair Rational parameter).norm)

/-- Original whole-side coordinate scans exclude zero without transporting quadratic multiplication. -/
private theorem angular_nonzero (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.value (whole.edges side) parameter time ≠ 0 := by
  have original := (whole.comparisons.get side).eval_ne_zero
    ⟨(whole.unit side).1.trans_le lower, upper.trans_eq (whole.unit side).2.symm⟩
  intro zero
  rcases original with real | imaginary
  · exact real (congrArg Pair.re zero)
  · exact imaginary (congrArg Pair.im zero)

include coordinatesOriginal partialsOriginal formsOriginal normDefined normNonzero normValue

/-- Same original polynomial coordinates and first jets read their angular quotient in each coordinate direction. -/
private theorem angular_component (point : Canonical) (inside : box.Contains point) (direction : Fin 2) :
    (forms.get direction).eval (environment (⟨point.re, point.im⟩ : Point Rational)) =
      Differential.eta
        (⟨horizontal.eval (environment (⟨point.re, point.im⟩ : Point Rational)),
          vertical.eval (environment (⟨point.re, point.im⟩ : Point Rational))⟩ : Pair Rational parameter)
        ⟨(horizontal.derivative direction).eval (environment (⟨point.re, point.im⟩ : Point Rational)),
          (vertical.derivative direction).eval (environment (⟨point.re, point.im⟩ : Point Rational))⟩ := by
  let location : Point Rational := ⟨point.re, point.im⟩
  let velocity : Fin 2 → Point Rational := fun selected => Fin.cases ⟨1, 0⟩ (fun _ => ⟨0, 1⟩) selected
  have original (axis component : Fin 2) : ((partials.get axis).get component).eval (environment location) =
      (if component = 0 then horizontal.derivative axis else vertical.derivative axis).eval
        (environment location) := by
    rewrite [partialsOriginal axis component, coordinatesOriginal]
    refine Fin.cases ?_ (fun other => Fin.cases ?_ (fun empty => Fin.elim0 empty) other) component
    · exact RationalFunction.derivative_eval_ofPolynomial _ _ _
    · exact RationalFunction.derivative_eval_ofPolynomial _ _ _
  have position :
      (⟨horizontal.eval (environment location), vertical.eval (environment location)⟩ : Pair Rational parameter) =
        ⟨(coordinates.eval location).x, (coordinates.eval location).y⟩ := by
    rewrite [coordinatesOriginal]
    dsimp only [RationalMap.eval]
    rewrite [RationalFunction.eval_ofPolynomial, RationalFunction.eval_ofPolynomial]
    rfl
  have tangent :
      (⟨(horizontal.derivative direction).eval (environment location),
          (vertical.derivative direction).eval (environment location)⟩ : Pair Rational parameter) =
        ⟨(velocity direction).x * ((partials.get 0).get 0).eval (environment location) +
            (velocity direction).y * ((partials.get 1).get 0).eval (environment location),
          (velocity direction).x * ((partials.get 0).get 1).eval (environment location) +
            (velocity direction).y * ((partials.get 1).get 1).eval (environment location)⟩ := by
    rewrite [original 0 0, original 1 0, original 0 1, original 1 1]
    refine Fin.cases ?_ (fun other => Fin.cases ?_ (fun empty => Fin.elim0 empty) other) direction
    · apply Pair.ext
      · change (horizontal.derivative 0).eval (environment location) =
          1 * (horizontal.derivative 0).eval (environment location) +
            0 * (horizontal.derivative 1).eval (environment location)
        ring1
      · change (vertical.derivative 0).eval (environment location) =
          1 * (vertical.derivative 0).eval (environment location) +
            0 * (vertical.derivative 1).eval (environment location)
        ring1
    · apply Pair.ext
      · change (horizontal.derivative 1).eval (environment location) =
          0 * (horizontal.derivative 0).eval (environment location) +
            1 * (horizontal.derivative 1).eval (environment location)
        ring1
      · change (vertical.derivative 1).eval (environment location) =
          0 * (vertical.derivative 0).eval (environment location) +
            1 * (vertical.derivative 1).eval (environment location)
        ring1
  have defined : coordinates.Defined location := by
    rewrite [coordinatesOriginal]
    exact ⟨RationalFunction.defined_ofPolynomial _ _, RationalFunction.defined_ofPolynomial _ _⟩
  have actual := RationalMap.angularForm_value coordinates partials partialsOriginal norm forms formsOriginal
    parameter location (velocity direction) defined (normDefined point inside) (normNonzero point inside)
    (normValue point inside)
    _ _ position tangent
  have scalar : RationalForm.value forms location (velocity direction) =
      (forms.get direction).eval (environment location) := by
    refine Fin.cases ?_ (fun other => Fin.cases ?_ (fun empty => Fin.elim0 empty) other) direction
    · change (1 : Rational) * (forms.get 0).eval (environment location) +
        0 * (forms.get 1).eval (environment location) = (forms.get 0).eval (environment location)
      ring1
    · change (0 : Rational) * (forms.get 0).eval (environment location) +
        1 * (forms.get 1).eval (environment location) = (forms.get 1).eval (environment location)
      ring1
  exact scalar.symm.trans actual

include positive

/-- All four signed box coefficients read the same retained image-edge jets in their actual orientations.

The same polynomial tables, complete whole-side cache and quotient-form
banks remain parents. Closed endpoint domains are retained. The top uses
its descending polynomial segment; the left reads minus the forward raw
jet at one minus time, including its genuine negative parameter speed.
The Gaussian scan certifies coordinate nonvanishing only; the positive
reading parameter and its own norm certificate remain separate inputs.
-/
theorem angular_coefficients (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Box.bottomCoefficient box (forms.get 0) time =
      (⟨Path.turning (whole.edges 0) (whole.edges 0).derivatives parameter time, 0⟩ : Canonical) ∧
    Box.rightCoefficient box (forms.get 1) time =
      (⟨Path.turning (whole.edges 1) (whole.edges 1).derivatives parameter time, 0⟩ : Canonical) ∧
    Box.topCoefficient box (forms.get 0) time =
      (⟨Path.turning (whole.edges 2) (whole.edges 2).derivatives parameter time, 0⟩ : Canonical) ∧
    Box.leftCoefficient box (forms.get 1) time =
      (⟨-Path.turning (whole.edges 3) (whole.edges 3).derivatives parameter (1 - time), 0⟩ : Canonical) := by
  have after := Arithmetic.sub_nonneg_direct upper
  have before : 1 - time ≤ (1 : Rational) :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  have inside (side : Fin 4) (amount : Rational) (after : 0 ≤ amount) (before : amount ≤ 1) :
      box.Contains (Affine.line (start box side) (finish box side - start box side) amount) :=
    Box.contains_line (start_inside box side) (finish_inside box side) ⟨after, before⟩
  have bottomPoint : Affine.line (start box 0) (finish box 0 - start box 0) time =
      (⟨box.xLower + (box.xUpper - box.xLower) * time, box.yLower⟩ : Canonical) := by
    apply Basic.ext
    · change box.xLower + (time * (box.xUpper - box.xLower) - 0 * (box.yLower - box.yLower)) =
        box.xLower + (box.xUpper - box.xLower) * time
      ring1
    · change box.yLower + (time * (box.yLower - box.yLower) + 0 * (box.xUpper - box.xLower)) = box.yLower
      ring1
  have rightPoint : Affine.line (start box 1) (finish box 1 - start box 1) time =
      (⟨box.xUpper, box.yLower + (box.yUpper - box.yLower) * time⟩ : Canonical) := by
    apply Basic.ext
    · change box.xUpper + (time * (box.xUpper - box.xUpper) - 0 * (box.yUpper - box.yLower)) = box.xUpper
      ring1
    · change box.yLower + (time * (box.yUpper - box.yLower) + 0 * (box.xUpper - box.xUpper)) =
        box.yLower + (box.yUpper - box.yLower) * time
      ring1
  have topPoint : Affine.line (start box 2) (finish box 2 - start box 2) time =
      (⟨box.xUpper + (box.xLower - box.xUpper) * time, box.yUpper⟩ : Canonical) := by
    apply Basic.ext
    · change box.xUpper + (time * (box.xLower - box.xUpper) - 0 * (box.yUpper - box.yUpper)) =
        box.xUpper + (box.xLower - box.xUpper) * time
      ring1
    · change box.yUpper + (time * (box.yUpper - box.yUpper) + 0 * (box.xLower - box.xUpper)) = box.yUpper
      ring1
  have leftPoint : Affine.line (start box 3) (finish box 3 - start box 3) (1 - time) =
      (⟨box.xLower, box.yLower + (box.yUpper - box.yLower) * (1 - time)⟩ : Canonical) := by
    apply Basic.ext
    · change box.xLower + ((1 - time) * (box.xLower - box.xLower) - 0 * (box.yUpper - box.yLower)) = box.xLower
      ring1
    · change box.yLower + ((1 - time) * (box.yUpper - box.yLower) + 0 * (box.xLower - box.xLower)) =
        box.yLower + (box.yUpper - box.yLower) * (1 - time)
      ring1
  have component := angular_component coordinates coordinatesOriginal partials partialsOriginal norm forms formsOriginal
    parameter normDefined normNonzero normValue
  have bottomInside := inside 0 time lower upper
  have rightInside := inside 1 time lower upper
  have topInside := inside 2 time lower upper
  have leftInside := inside 3 (1 - time) after before
  rewrite [bottomPoint] at bottomInside
  rewrite [rightPoint] at rightInside
  rewrite [topPoint] at topInside
  rewrite [leftPoint] at leftInside
  have bottom := segment_horizontal_turning horizontal vertical box.xLower box.xUpper box.yLower
    (whole.edges 0) (whole.original 0) _ rfl parameter positive time
    (angular_nonzero whole parameter 0 time lower upper)
  have right := segment_vertical_turning horizontal vertical box.yLower box.yUpper box.xUpper
    (whole.edges 1) (whole.original 1) _ rfl parameter positive time
    (angular_nonzero whole parameter 1 time lower upper)
  have top := segment_horizontal_turning horizontal vertical box.xUpper box.xLower box.yUpper
    (whole.edges 2) (whole.original 2) _ rfl parameter positive time
    (angular_nonzero whole parameter 2 time lower upper)
  have left := segment_vertical_turning horizontal vertical box.yLower box.yUpper box.xLower
    (whole.edges 3) (whole.original 3) _ rfl parameter positive (1 - time)
    (angular_nonzero whole parameter 3 (1 - time) after before)
  constructor
  · dsimp only [Box.bottomCoefficient]
    rewrite [show box.xLower + time * (box.xUpper - box.xLower) =
      box.xLower + (box.xUpper - box.xLower) * time by ring1]
    apply Basic.ext
    · exact (congrArg (fun value : Rational => (box.xUpper - box.xLower) * value)
        (component _ bottomInside 0)).trans bottom.symm
    · rfl
  constructor
  · dsimp only [Box.rightCoefficient]
    rewrite [show box.yLower + time * (box.yUpper - box.yLower) =
      box.yLower + (box.yUpper - box.yLower) * time by ring1]
    apply Basic.ext
    · exact (congrArg (fun value : Rational => (box.yUpper - box.yLower) * value)
        (component _ rightInside 1)).trans right.symm
    · rfl
  constructor
  · dsimp only [Box.topCoefficient]
    rewrite [show box.xUpper + time * (box.xLower - box.xUpper) =
      box.xUpper + (box.xLower - box.xUpper) * time by ring1]
    apply Basic.ext
    · exact (congrArg (fun value : Rational => (box.xLower - box.xUpper) * value)
        (component _ topInside 0)).trans top.symm
    · rfl
  · dsimp only [Box.leftCoefficient]
    rewrite [show box.yUpper + time * (box.yLower - box.yUpper) =
      box.yLower + (box.yUpper - box.yLower) * (1 - time) by ring1]
    apply Basic.ext
    · have actual := component _ leftInside 1
      have scalar (coefficient : Rational) :
          (box.yLower - box.yUpper) * coefficient = -((box.yUpper - box.yLower) * coefficient) := by ring1
      exact (scalar _).trans ((congrArg (fun value : Rational => -((box.yUpper - box.yLower) * value)) actual).trans
        (congrArg (fun value : Rational => -value) left.symm))
    · rfl

/-- Adopt four genuine image-edge programme admissions as the same original signed angular-form boundary bank.

The programmes, original derivative readings and their quantitative bounds
are unchanged. Actual first jets derive each form coefficient, including
both endpoints and the signed forward-raw reversal. No source observation,
controller, period or desired boundary equality is constructed or assumed.
-/
theorem angular_admissions (programs : VectorData RefinementProgram 4)
    (bottom : (programs.get 0).Admits (fun time =>
      (⟨Path.turning (whole.edges 0) (whole.edges 0).derivatives parameter time, 0⟩ : Canonical)))
    (right : (programs.get 1).Admits (fun time =>
      (⟨Path.turning (whole.edges 1) (whole.edges 1).derivatives parameter time, 0⟩ : Canonical)))
    (top : (programs.get 2).Admits (fun time =>
      (⟨Path.turning (whole.edges 2) (whole.edges 2).derivatives parameter time, 0⟩ : Canonical)))
    (left : (programs.get 3).Admits (fun time =>
      (⟨-Path.turning (whole.edges 3) (whole.edges 3).derivatives parameter (1 - time), 0⟩ : Canonical))) :
    (programs.get 0).Admits (Box.bottomCoefficient box (forms.get 0)) ∧
    (programs.get 1).Admits (Box.rightCoefficient box (forms.get 1)) ∧
    (programs.get 2).Admits (Box.topCoefficient box (forms.get 0)) ∧
    (programs.get 3).Admits (Box.leftCoefficient box (forms.get 1)) := by
  have actual := angular_coefficients whole coordinates coordinatesOriginal partials partialsOriginal norm forms
    formsOriginal parameter positive normDefined normNonzero normValue
  exact ⟨bottom.congr (fun time lower upper => (actual time lower upper).1.symm),
    right.congr (fun time lower upper => (actual time lower upper).2.1.symm),
    top.congr (fun time lower upper => (actual time lower upper).2.2.1.symm),
    left.congr (fun time lower upper => (actual time lower upper).2.2.2.symm)⟩

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- Genuine left-form and forward raw programmes cancel through their same completed observations.

Actual coordinate and first-jet equations derive the negative-speed left
coefficient, retaining both endpoints and original norm/domain evidence.
The supplied forward programme admits the same original raw polynomial
edge. Existing reversal payment consumes both complete saved controllers;
no programme, observation, head, scan or source factory is evaluated.
-/
def left_reverse_output_zero_ofObservations (source target : RefinementProgram)
    (sourceAdmitted : source.Admits (fun time =>
      (⟨Path.turning (whole.edges 3) (whole.edges 3).derivatives parameter time, 0⟩ : Canonical)))
    (targetAdmitted : target.Admits (Box.leftCoefficient box (forms.get 1)))
    (sourceObservation : source.Observation) (targetObservation : target.Observation) :
    NamedEquivalent (CoherentNamed.add sourceObservation.output targetObservation.output).name
      (CoherentNamed.Coherence.exact 0).name :=
  RefinementProgram.Admits.reverse_output_zero_ofHeadComparisons sourceAdmitted targetAdmitted
    (fun time lower upper =>
      (angular_coefficients whole coordinates coordinatesOriginal partials partialsOriginal norm forms formsOriginal
        parameter positive normDefined normNonzero normValue time lower upper).2.2.2.trans (by
          apply Canonical.ext
          · rfl
          · change (0 : Rational) = -0
            decide))
    sourceObservation.output targetObservation.output sourceObservation.geometric targetObservation.geometric
    sourceObservation.output_original targetObservation.output_original
    sourceObservation.geometric_original targetObservation.geometric_original
    sourceObservation.comparison targetObservation.comparison
    sourceObservation.comparison_original targetObservation.comparison_original

/-- The complete geometry-to-reversal factory retains both original observations and their exact controller order. -/
theorem left_reverse_output_zero_ofObservations_original (source target : RefinementProgram)
    (sourceAdmitted : source.Admits (fun time =>
      (⟨Path.turning (whole.edges 3) (whole.edges 3).derivatives parameter time, 0⟩ : Canonical)))
    (targetAdmitted : target.Admits (Box.leftCoefficient box (forms.get 1)))
    (sourceObservation : source.Observation) (targetObservation : target.Observation) :
    left_reverse_output_zero_ofObservations whole coordinates coordinatesOriginal partials partialsOriginal
      norm forms formsOriginal parameter positive normDefined normNonzero normValue
      source target sourceAdmitted targetAdmitted sourceObservation targetObservation =
    RefinementProgram.Admits.reverse_output_zero_ofHeadComparisons sourceAdmitted targetAdmitted
      (fun time lower upper =>
        (angular_coefficients whole coordinates coordinatesOriginal partials partialsOriginal norm forms formsOriginal
          parameter positive normDefined normNonzero normValue time lower upper).2.2.2.trans (by
            apply Canonical.ext
            · rfl
            · change (0 : Rational) = -0
              decide))
      sourceObservation.output targetObservation.output sourceObservation.geometric targetObservation.geometric
      sourceObservation.output_original targetObservation.output_original
      sourceObservation.geometric_original targetObservation.geometric_original
      sourceObservation.comparison targetObservation.comparison
      sourceObservation.comparison_original targetObservation.comparison_original := by rfl

end Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.WholeSides

end

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.WholeSides

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Data renaming Vector → VectorData

/-- The same original unit top restriction reads its complete reversed parameter image. -/
private theorem top_value {horizontal vertical : Sparse Rational 2}
    (whole : WholeSides horizontal vertical Box.unit) (parameter time : Rational) :
    Path.value (whole.edges 2) parameter time =
      let point := image horizontal vertical (⟨1 - time, 1⟩ : Canonical)
      (⟨point.x, point.y⟩ : Pair Rational parameter) := by
  have actual := whole.value 2 time
  have location : Affine.line (start Box.unit 2) (finish Box.unit 2 - start Box.unit 2) time =
      (⟨1 - time, 1⟩ : Canonical) := by
    apply Basic.ext
    · change (1 : Rational) + (time * (0 - 1) - 0 * (1 - 1)) = 1 - time
      ring1
    · change (1 : Rational) + (time * (1 - 1) + 0 * (0 - 1)) = 1
      ring1
  rewrite [location] at actual
  exact Pair.ext (congrArg (fun value : Pair Rational 1 => value.re) actual)
    (congrArg (fun value : Pair Rational 1 => value.im) actual)

/-- The same original unit bottom restriction reads its complete forward parameter image. -/
private theorem bottom_value {horizontal vertical : Sparse Rational 2}
    (whole : WholeSides horizontal vertical Box.unit) (parameter time : Rational) :
    Path.value (whole.edges 0) parameter time =
      let point := image horizontal vertical (⟨time, 0⟩ : Canonical)
      (⟨point.x, point.y⟩ : Pair Rational parameter) := by
  have actual := whole.value 0 time
  have location : Affine.line (start Box.unit 0) (finish Box.unit 0 - start Box.unit 0) time =
      (⟨time, 0⟩ : Canonical) := by
    apply Basic.ext
    · change (0 : Rational) + (time * (1 - 0) - 0 * (0 - 0)) = time
      ring1
    · change (0 : Rational) + (time * (0 - 0) + 0 * (1 - 0)) = 0
      ring1
  rewrite [location] at actual
  exact Pair.ext (congrArg (fun value : Pair Rational 1 => value.re) actual)
    (congrArg (fun value : Pair Rational 1 => value.im) actual)

/-- Whole reflected coframe connectors have opposite genuine signed turning coefficients.

Both complete original restriction/scan banks remain parents. Finite
polynomial identity and affine derivative laws derive the reversed jets
from their actual whole coordinate reflection on a positive interval.
The source and target exclusions use the same original scans, including
both endpoints; the reading parameter does not change those scan owners.
-/
theorem reflected_turning {horizontal vertical nextHorizontal nextVertical : Sparse Rational 2}
    (whole : WholeSides horizontal vertical Box.unit)
    (next : WholeSides nextHorizontal nextVertical Box.unit)
    (reflected : ∀ time : Rational,
      image nextHorizontal nextVertical (⟨time, 0⟩ : Canonical) =
        image horizontal vertical (⟨time, 1⟩ : Canonical))
    (parameter : Rational) (positive : 0 < parameter)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.turning (whole.edges 2) (whole.edges 2).derivatives parameter time =
      -Path.turning (next.edges 0) (next.edges 0).derivatives parameter (1 - time) := by
  have after := Arithmetic.sub_nonneg_direct upper
  have before : 1 - time ≤ (1 : Rational) :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  have cross (amount : Rational) (_lower : (0 : Rational) < amount) (_upper : amount < 1) :
      Pair.scale ((DensePolynomial.constant (1 : Rational)).eval amount)
          (Path.value (whole.edges 2) parameter amount) =
        Pair.scale ((DensePolynomial.constant (1 : Rational)).eval amount)
          (Path.value (next.edges 0) parameter (1 + -1 * amount)) := by
    apply congrArg (Pair.scale ((DensePolynomial.constant (1 : Rational)).eval amount))
    rewrite [show (1 : Rational) + -1 * amount = 1 - amount by ring1]
    have actual := reflected (1 - amount)
    have first := top_value whole parameter amount
    have last := bottom_value next parameter (1 + -1 * amount)
    rewrite [show (1 : Rational) + -1 * amount = 1 - amount by ring1] at last
    exact first.trans ((congrArg (fun point : Point Rational =>
      (⟨point.x, point.y⟩ : Pair Rational parameter)) actual.symm).trans last.symm)
  have actual := Path.turning_affine_of_cross_scaled_values (next.edges 0) (whole.edges 2)
    (DensePolynomial.constant 1) (DensePolynomial.constant 1) _ _ rfl rfl parameter positive
    1 (-1) 0 1 (by decide) cross time
    (by rewrite [show (1 : Rational) + -1 * time = 1 - time by ring1]
        exact angular_nonzero next parameter 0 (1 - time) after before)
    (angular_nonzero whole parameter 2 time lower upper)
    (by rewrite [DensePolynomial.eval_constant]; decide)
    (by rewrite [DensePolynomial.eval_constant]; decide)
  rewrite [show (1 : Rational) + -1 * time = 1 - time by ring1] at actual
  exact actual.trans (by ring1)

/-- A constant original ray has zero left coefficient from the true interpolation partial.

The original polynomial matrix, coordinate cache, complete whole-side bank
and its parameter remain supplied. The same coefficient construction has
zero transverse derivative at the initial interpolation side. This proves
stationarity of that coefficient without a turn, endpoint or integral premise.
-/
theorem constant_left_turning (matrix : Matrix2 (Sparse Rational 2)) (ray : Point Rational)
    (coordinates : VectorData (Sparse Rational 2) 2)
    (original : coordinates = Matrix.coefficients matrix
      (⟨Sparse.constant ray.x, Sparse.constant ray.y⟩ : Point (Sparse Rational 2)))
    (whole : WholeSides (coordinates.get 0) (coordinates.get 1) Box.unit)
    (parameter : Rational) (positive : 0 < parameter)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.turning (whole.edges 3) (whole.edges 3).derivatives parameter time = 0 := by
  have firstJet (axis : Fin 2) :
      ((coordinates.get axis).derivative 1).eval (environment (⟨0, time⟩ : Point Rational)) = 0 := by
    rewrite [original]
    exact Matrix.coefficients_initial_partial matrix ray time axis
  have actual := segment_vertical_turning (coordinates.get 0) (coordinates.get 1) 0 1 0
    (whole.edges 3) (whole.original 3) _ rfl parameter positive time
    (angular_nonzero whole parameter 3 time lower upper)
  rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1] at actual
  change Path.turning (whole.edges 3) (whole.edges 3).derivatives parameter time =
    (1 - (0 : Rational)) * Differential.eta
    (⟨(coordinates.get 0).eval (environment (⟨0, time⟩ : Point Rational)),
      (coordinates.get 1).eval (environment (⟨0, time⟩ : Point Rational))⟩ : Pair Rational parameter)
    ⟨((coordinates.get 0).derivative 1).eval (environment (⟨0, time⟩ : Point Rational)),
      ((coordinates.get 1).derivative 1).eval (environment (⟨0, time⟩ : Point Rational))⟩ at actual
  rewrite [firstJet 0, firstJet 1] at actual
  have zero (position : Pair Rational parameter) : Differential.eta position ⟨0, 0⟩ = 0 := by
    change (position.re * 0 - position.im * 0) / position.norm = 0
    rewrite [show position.re * 0 - position.im * 0 = 0 by ring1]
    exact Fraction.Field.zero_div_direct _
  rewrite [zero] at actual
  exact actual.trans (by ring1)

end Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.WholeSides

end
