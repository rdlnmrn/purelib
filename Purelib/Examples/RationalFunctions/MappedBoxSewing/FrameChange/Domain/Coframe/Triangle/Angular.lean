module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.AngularNonzero

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawBackwards

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.Raw

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North.Angular

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North

public import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Rational.Plane.Turn.Differential
public import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Plane.Point.RationalMap.OneForm
public import Purelib.Polynomial.Multivariate.Sparse
public import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Integration.Program.Gaussian.Reversal
public import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.Approximation.Gaussian.Equivalence

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.Triangle.Angular

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric.Connection.Scaled (FrameChange)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- Adopt the actual old north image and construct only the other five original polynomial coordinate-map views. -/
@[expose] public def images : VectorData RationalMap 6 := vectorOfFn fun index =>
  if index = 2 then North.Angular.image else
    ⟨RationalFunction.ofPolynomial (coordinates index 0), RationalFunction.ofPolynomial (coordinates index 1)⟩

/-- The same original north map is selected before any missing coordinate-map construction. -/
private theorem north_image : images.get 2 = North.Angular.image := by
  rewrite [images, vectorOfFn_apply, ite_eq_left rfl]
  rfl

/-- Every actual image reads its same original two retained polynomial coordinate tables. -/
public theorem image_original (index : Fin 6) : images.get index =
    ⟨RationalFunction.ofPolynomial (coordinates index 0), RationalFunction.ofPolynomial (coordinates index 1)⟩ := by
  rewrite [images, vectorOfFn_apply]
  by_cases north : index = 2
  · cases north
    rewrite [ite_eq_left rfl, north_coordinates]
    rfl
  · rewrite [ite_eq_right north]
    rfl

/-- Cache only the five missing genuine first-partial banks while retaining the old complete north bank. -/
@[expose] public def firsts : VectorData RationalMap.FirstDerivatives 6 := vectorOfFn fun index =>
  if index = 2 then North.Angular.first else RationalMap.FirstDerivatives.ofMap (images.get index)

/-- The same old north first-jet bank is selected without executing its factory. -/
private theorem north_first : firsts.get 2 = North.Angular.first := by
  rewrite [firsts, vectorOfFn_apply, ite_eq_left rfl]
  rfl

/-- Each complete first-jet bank retains its actual same-image factory equation. -/
private theorem first_original (index : Fin 6) : firsts.get index =
    RationalMap.FirstDerivatives.ofMap (images.get index) := by
  rewrite [firsts, vectorOfFn_apply]
  by_cases north : index = 2
  · cases north
    rewrite [ite_eq_left rfl, north_image]
    exact North.Angular.first_original
  · rewrite [ite_eq_right north]
    rfl

/-- Every retained first partial differentiates the same actual original coordinate function. -/
public theorem first_equations (index : Fin 6) :
    RationalMap.FirstDerivatives.Equations (images.get index) (firsts.get index) := by
  rewrite [first_original]
  exact RationalMap.FirstDerivatives.ofMap_equations _

/-- Retain the old north norm polynomial and construct only the five missing actual squared-image tables. -/
@[expose] public def normPolynomials : VectorData (Sparse Rational 2) 6 := vectorOfFn fun index =>
  if index = 2 then North.Angular.normPolynomial else
    Sparse.add (Sparse.mul (coordinates index 0) (coordinates index 0))
      (Sparse.mul (coordinates index 1) (coordinates index 1))

/-- The selected north norm is its original complete polynomial cache. -/
private theorem north_normPolynomial : normPolynomials.get 2 = North.Angular.normPolynomial := by
  rewrite [normPolynomials, vectorOfFn_apply, ite_eq_left rfl]
  rfl

/-- Every retained norm polynomial uses exactly the same original image coordinates. -/
private theorem normPolynomial_original (index : Fin 6) : normPolynomials.get index =
    Sparse.add (Sparse.mul (coordinates index 0) (coordinates index 0))
      (Sparse.mul (coordinates index 1) (coordinates index 1)) := by
  rewrite [normPolynomials, vectorOfFn_apply]
  by_cases north : index = 2
  · cases north
    rewrite [ite_eq_left rfl, north_coordinates]
    rfl
  · rewrite [ite_eq_right north]
    rfl

/-- Adopt the old north norm expression and materialize only the five missing unit-denominator norm views. -/
@[expose] public def norms : VectorData (RationalFunction 2) 6 := vectorOfFn fun index =>
  if index = 2 then North.Angular.norm else RationalFunction.ofPolynomial (normPolynomials.get index)

/-- The original north rational norm expression remains its identical retained value. -/
private theorem north_norm : norms.get 2 = North.Angular.norm := by
  rewrite [norms, vectorOfFn_apply, ite_eq_left rfl]
  rfl

/-- Every original rational norm reads its same retained squared-image polynomial. -/
public theorem norm_original (index : Fin 6) : norms.get index =
    RationalFunction.ofPolynomial (normPolynomials.get index) := by
  rewrite [norms, vectorOfFn_apply]
  by_cases north : index = 2
  · cases north
    rewrite [ite_eq_left rfl, north_normPolynomial]
    rfl
  · rewrite [ite_eq_right north]
    rfl

/-- Retain the complete north form pair and construct only the ten missing original angular quotient expressions. -/
@[expose] public def forms : VectorData (VectorData (RationalFunction 2) 2) 6 := vectorOfFn fun index =>
  if index = 2 then North.Angular.forms else
    vectorOfFn (FrameChange.formOfFirst (images.get index) (firsts.get index) (norms.get index))

/-- The original north form pair is adopted before its missing-entry builder. -/
public theorem north_forms : forms.get 2 = North.Angular.forms := by
  rewrite [forms, vectorOfFn_apply, ite_eq_left rfl]
  rfl

/-- Each actual form keeps its same image, retained first jets and original nonzero norm as operands. -/
public theorem form_original (index : Fin 6) (direction : Fin 2) : (forms.get index).get direction =
    FrameChange.formOfFirst (images.get index) (firsts.get index) (norms.get index) direction := by
  rewrite [forms, vectorOfFn_apply]
  by_cases north : index = 2
  · cases north
    rewrite [ite_eq_left rfl, north_image, north_first, north_norm]
    exact North.Angular.form_original direction
  · rewrite [ite_eq_right north, vectorOfFn_apply]
    rfl

/-- Every original polynomial image has its genuine coordinate-domain evidence at the same actual point. -/
private theorem image_defined (index : Fin 6) (point : Point Rational) : (images.get index).Defined point := by
  rewrite [image_original]
  exact ⟨RationalFunction.defined_ofPolynomial _ _, RationalFunction.defined_ofPolynomial _ _⟩

/-- The same original polynomial norm has its actual unit-denominator domain. -/
public theorem norm_defined (index : Fin 6) (point : Point Rational) :
    (norms.get index).Defined (Point.environment point) := by
  rewrite [norm_original]
  exact RationalFunction.defined_ofPolynomial _ _

/-- The retained original norm reads the actual squared length of the same coordinate-map value. -/
public theorem norm_value (index : Fin 6) (point : Point Rational) :
    (norms.get index).eval (Point.environment point) =
      ((images.get index).eval point).x * ((images.get index).eval point).x +
        ((images.get index).eval point).y * ((images.get index).eval point).y := by
  rewrite [norm_original, normPolynomial_original, image_original]
  dsimp only [RationalMap.eval]
  rewrite [RationalFunction.eval_ofPolynomial, Sparse.eval_add, Sparse.eval_mul, Sparse.eval_mul,
    RationalFunction.eval_ofPolynomial, RationalFunction.eval_ofPolynomial]
  rfl

/-- Actual polynomial differentiation derives the norm's genuine same-image first-jet equation. -/
private theorem norm_first (index : Fin 6) (point : Point Rational) (direction : Fin 2) :
    ((norms.get index).derivative direction).eval (Point.environment point) =
      2 * ((images.get index).eval point).x *
          (((firsts.get index).get direction).get 0).eval (Point.environment point) +
        2 * ((images.get index).eval point).y *
          (((firsts.get index).get direction).get 1).eval (Point.environment point) := by
  rewrite [first_equations index direction 0, first_equations index direction 1,
    Point.environment_zero, Point.environment_one, norm_original, normPolynomial_original, image_original]
  dsimp only [RationalMap.eval]
  rewrite [RationalFunction.derivative_eval_ofPolynomial, RationalFunction.derivative_eval_ofPolynomial,
    RationalFunction.derivative_eval_ofPolynomial, RationalFunction.eval_ofPolynomial,
    RationalFunction.eval_ofPolynomial, Sparse.eval_partial_add, Sparse.eval_partial_mul, Sparse.eval_partial_mul]
  ring1

/-- The same six original numerical image floors supply genuine whole-box lower bounds for their retained norms. -/
public theorem norm_lower (index : Fin 6) (point : Canonical) (inside : Box.unit.Contains point) :
    floor index ≤ (norms.get index).eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) := by
  have actual := image_floor index point inside
  change floor index ≤ (coordinates index 0).eval _ ^ 2 + (coordinates index 1).eval _ ^ 2 at actual
  rewrite [norm_original, normPolynomial_original, RationalFunction.eval_ofPolynomial,
    Sparse.eval_add, Sparse.eval_mul, Sparse.eval_mul]
  exact actual.trans_eq (by ring1)

/-- Actual positive old grid floors exclude all original angular-norm poles on their same parameter boxes. -/
public theorem norm_nonzero (index : Fin 6) (point : Canonical) (inside : Box.unit.Contains point) :
    (norms.get index).eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) ≠ 0 :=
  ((floor_positive index).trans_le (norm_lower index point inside)).ne'

/-- Genuine original coordinate jets and numerical norm floors define each same angular expression. -/
public theorem form_defined (index : Fin 6) (point : Canonical) (inside : Box.unit.Contains point)
    (direction : Fin 2) : (forms.get index |>.get direction).Defined
      (Point.environment (⟨point.re, point.im⟩ : Point Rational)) := by
  rewrite [form_original]
  dsimp only [FrameChange.formOfFirst]
  have firstX := RationalMap.FirstDerivatives.defined (firsts.get index) (first_equations index)
    (⟨point.re, point.im⟩ : Point Rational) (image_defined index _) direction 0
  have firstY := RationalMap.FirstDerivatives.defined (firsts.get index) (first_equations index)
    (⟨point.re, point.im⟩ : Point Rational) (image_defined index _) direction 1
  exact RationalFunction.defined_div _ _ _ (RationalFunction.defined_sub _ _ _
    (RationalFunction.defined_mul _ _ _ (image_defined index _).1 firstY)
    (RationalFunction.defined_mul _ _ _ (image_defined index _).2 firstX)) (norm_nonzero index point inside)

/-- Original retained mixed coordinate partials derive actual angular zero curl on all six coframe image boxes. -/
public theorem curl_zero (index : Fin 6) (point : Canonical) (inside : Box.unit.Contains point) :
    (((forms.get index).get 1).derivative 0).eval
        (Point.environment (⟨point.re, point.im⟩ : Point Rational)) -
      (((forms.get index).get 0).derivative 1).eval
        (Point.environment (⟨point.re, point.im⟩ : Point Rational)) = 0 :=
  RationalMap.angular_curl_zero (images.get index) (firsts.get index) (first_equations index)
    (norms.get index) (forms.get index) (form_original index) 1
    (⟨point.re, point.im⟩ : Point Rational) (image_defined index _) (norm_defined index _)
    (norm_nonzero index point inside) ((norm_value index _).trans (by ring1))
    (fun direction => (norm_first index _ direction).trans (by ring1))

end Coframe.Triangle.Angular

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.Triangle.Angular

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The retained same-image first-jet bank reads the original sparse coordinate partial at every actual point. -/
private theorem first_value (index : Fin 6) (point : Point Rational) (direction component : Fin 2) :
    (((firsts.get index).get direction).get component).eval (Point.environment point) =
      ((coordinates index component).derivative direction).eval (Point.environment point) := by
  rewrite [first_equations index direction component]
  refine Fin.cases ?_ (fun other => Fin.cases ?_ (fun empty => Fin.elim0 empty) other) component
  · change ((images.get index).x.derivative direction).eval (Point.environment point) = _
    rewrite [image_original]
    exact RationalFunction.derivative_eval_ofPolynomial _ _ _
  · change ((images.get index).y.derivative direction).eval (Point.environment point) = _
    rewrite [image_original]
    exact RationalFunction.derivative_eval_ofPolynomial _ _ _

/-- Actual quotient/form domains and original first jets give the same retained coordinate angular form. -/
private theorem form_eta (index : Fin 6) (point : Canonical) (inside : Box.unit.Contains point)
    (direction : Fin 2) : (forms.get index |>.get direction).eval
      (Point.environment (⟨point.re, point.im⟩ : Point Rational)) =
        Differential.eta (angularPoint index ⟨point.re, point.im⟩)
          (angularPartial index direction ⟨point.re, point.im⟩) := by
  let location : Point Rational := ⟨point.re, point.im⟩
  let velocity : Fin 2 → Point Rational := fun selected => Fin.cases ⟨1, 0⟩ (fun _ => ⟨0, 1⟩) selected
  have position : angularPoint index location =
      (⟨((images.get index).eval location).x, ((images.get index).eval location).y⟩ : Pair Rational 1) := by
    dsimp only [angularPoint]
    rewrite [image_original]
    dsimp only [RationalMap.eval]
    rewrite [RationalFunction.eval_ofPolynomial, RationalFunction.eval_ofPolynomial]
    rfl
  have tangent : angularPartial index direction location =
      (⟨(velocity direction).x * (((firsts.get index).get 0).get 0).eval (Point.environment location) +
          (velocity direction).y * (((firsts.get index).get 1).get 0).eval (Point.environment location),
        (velocity direction).x * (((firsts.get index).get 0).get 1).eval (Point.environment location) +
          (velocity direction).y * (((firsts.get index).get 1).get 1).eval (Point.environment location)⟩ :
        Pair Rational 1) := by
    rewrite [first_value index location 0 0, first_value index location 1 0,
      first_value index location 0 1, first_value index location 1 1]
    refine Fin.cases ?_ (fun other => Fin.cases ?_ (fun empty => Fin.elim0 empty) other) direction
    · apply Pair.ext
      · change ((coordinates index 0).derivative 0).eval (Point.environment location) =
          1 * ((coordinates index 0).derivative 0).eval (Point.environment location) +
            0 * ((coordinates index 0).derivative 1).eval (Point.environment location)
        ring1
      · change ((coordinates index 1).derivative 0).eval (Point.environment location) =
          1 * ((coordinates index 1).derivative 0).eval (Point.environment location) +
            0 * ((coordinates index 1).derivative 1).eval (Point.environment location)
        ring1
    · apply Pair.ext
      · change ((coordinates index 0).derivative 1).eval (Point.environment location) =
          0 * ((coordinates index 0).derivative 0).eval (Point.environment location) +
            1 * ((coordinates index 0).derivative 1).eval (Point.environment location)
        ring1
      · change ((coordinates index 1).derivative 1).eval (Point.environment location) =
          0 * ((coordinates index 1).derivative 0).eval (Point.environment location) +
            1 * ((coordinates index 1).derivative 1).eval (Point.environment location)
        ring1
  have normValue : (norms.get index).eval (Point.environment location) =
      (⟨((images.get index).eval location).x, ((images.get index).eval location).y⟩ : Pair Rational 1).norm :=
    (norm_value index location).trans (by dsimp only [Pair.norm]; ring1)
  have actual := RationalMap.angularForm_value (images.get index) (firsts.get index) (first_equations index)
    (norms.get index) (forms.get index) (form_original index) 1 location (velocity direction)
    (image_defined index location) (norm_defined index location) (norm_nonzero index point inside)
    normValue (angularPoint index location) (angularPartial index direction location) position tangent
  have value : RationalForm.value (forms.get index) location (velocity direction) =
      ((forms.get index).get direction).eval (Point.environment location) := by
    refine Fin.cases ?_ (fun other => Fin.cases ?_ (fun empty => Fin.elim0 empty) other) direction
    · change (1 : Rational) * ((forms.get index).get 0).eval (Point.environment location) +
        0 * ((forms.get index).get 1).eval (Point.environment location) =
          ((forms.get index).get 0).eval (Point.environment location)
      ring1
    · change (0 : Rational) * ((forms.get index).get 0).eval (Point.environment location) +
        1 * ((forms.get index).get 1).eval (Point.environment location) =
          ((forms.get index).get 1).eval (Point.environment location)
      ring1
  exact value.symm.trans actual

/-- Original point-coordinate readers preserve the same rational expression without a function-space rewrite. -/
private theorem environment_value (form : RationalFunction 2) (point : Point Rational) :
    form.eval (fun component => if component.val = 0 then point.x else point.y) =
      form.eval (Point.environment point) := by
  apply RationalFunction.eval_congr
  intro component
  refine Fin.cases rfl (fun other => Fin.cases rfl (fun empty => Fin.elim0 empty) other) component

/-- The four signed box coefficients read the exact same original edge derivatives in their real orientations.

The fourth original raw edge is forward, so its left-boundary source
reads minus the raw coefficient at one minus time. Every other edge
uses its original time, including the already descending top edge.
-/
public theorem edge_coefficients (index : Fin 6) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Box.bottomCoefficient Box.unit ((forms.get index).get 0) time =
      (⟨Path.turning ((whole index).edges 0) ((whole index).edges 0).derivatives 1 time, 0⟩ : Canonical) ∧
    Box.rightCoefficient Box.unit ((forms.get index).get 1) time =
      (⟨Path.turning ((whole index).edges 1) ((whole index).edges 1).derivatives 1 time, 0⟩ : Canonical) ∧
    Box.topCoefficient Box.unit ((forms.get index).get 0) time =
      (⟨Path.turning ((whole index).edges 2) ((whole index).edges 2).derivatives 1 time, 0⟩ : Canonical) ∧
    Box.leftCoefficient Box.unit ((forms.get index).get 1) time =
      (⟨-Path.turning ((whole index).edges 3) ((whole index).edges 3).derivatives 1 (1 - time), 0⟩ : Canonical) := by
  have edges := angular_edges index time lower upper
  have afterZero := Arithmetic.sub_nonneg_direct upper
  have beforeOne : 1 - time ≤ (1 : Rational) :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  constructor
  · have actual := form_eta index (⟨time, 0⟩ : Canonical)
      ⟨lower, upper, (show (0 : Rational) ≤ 0 by decide), (show (0 : Rational) ≤ 1 by decide)⟩ 0
    have scalar := (environment_value ((forms.get index).get 0) (⟨time, 0⟩ : Point Rational)).trans
      (actual.trans edges.1.symm)
    dsimp only [Box.bottomCoefficient, Box.unit]
    rewrite [show (0 : Rational) + time * (1 - 0) = time by ring1]
    apply Basic.ext
    · exact (show ((1 : Rational) - 0) * _ = _ by ring1).trans scalar
    · rfl
  constructor
  · have actual := form_eta index (⟨1, time⟩ : Canonical)
      ⟨(show (0 : Rational) ≤ 1 by decide), (show (1 : Rational) ≤ 1 by decide), lower, upper⟩ 1
    have scalar := (environment_value ((forms.get index).get 1) (⟨1, time⟩ : Point Rational)).trans
      (actual.trans edges.2.1.symm)
    dsimp only [Box.rightCoefficient, Box.unit]
    rewrite [show (0 : Rational) + time * (1 - 0) = time by ring1]
    apply Basic.ext
    · exact (show ((1 : Rational) - 0) * _ = _ by ring1).trans scalar
    · rfl
  constructor
  · have actual := form_eta index (⟨1 - time, 1⟩ : Canonical)
      ⟨afterZero, beforeOne, (show (0 : Rational) ≤ 1 by decide), (show (1 : Rational) ≤ 1 by decide)⟩ 0
    have scalar := (environment_value ((forms.get index).get 0) (⟨1 - time, 1⟩ : Point Rational)).trans actual
    dsimp only [Box.topCoefficient, Box.unit]
    rewrite [show (1 : Rational) + time * (0 - 1) = 1 - time by ring1]
    apply Basic.ext
    · exact (show ((0 : Rational) - 1) * _ = -_ by ring1).trans
        ((congrArg (fun value : Rational => -value) scalar).trans edges.2.2.1.symm)
    · rfl
  · have actual := form_eta index (⟨0, 1 - time⟩ : Canonical)
      ⟨(show (0 : Rational) ≤ 0 by decide), (show (0 : Rational) ≤ 1 by decide), afterZero, beforeOne⟩ 1
    have scalar := (environment_value ((forms.get index).get 1) (⟨0, 1 - time⟩ : Point Rational)).trans
      (actual.trans (angular_edges index (1 - time) afterZero beforeOne).2.2.2.symm)
    dsimp only [Box.leftCoefficient, Box.unit]
    rewrite [show (1 : Rational) + time * (0 - 1) = 1 - time by ring1]
    apply Basic.ext
    · exact (show ((0 : Rational) - 1) * _ = -_ by ring1).trans
        (congrArg (fun value : Rational => -value) scalar)
    · rfl

end Coframe.Triangle.Angular

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.Triangle.Angular

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

/-- Adopt each same original reversed raw programme before any missing source construction. -/
public abbrev leftProgram (index : Fin 6) := Raw.Backwards.programs.get index

/-- Retain the identical saved complete reversed raw observation at each original box occurrence. -/
public abbrev leftObservation (index : Fin 6) : (leftProgram index).Observation :=
  Raw.Backwards.observations.get index

/-- Each signed source remains the genuine parameter reversal of its original forward raw programme. -/
private theorem left_program_original (index : Fin 6) : leftProgram index =
    (Raw.Boundary.programs.get index).reverseParameter := Raw.Backwards.program_original index

/-- Actual original whole-edge jets admit the same saved programme to the genuine signed left form coefficient. -/
public theorem left_admitted (index : Fin 6) : (leftProgram index).Admits
    (Box.leftCoefficient Box.unit ((forms.get index).get 1)) := by
  apply (Raw.Backwards.admitted index).congr
  intro time lower upper
  exact (show (⟨-Path.turning ((whole index).edges 3).reverse
        ((whole index).edges 3).reverse.derivatives 1 (1 - time), 0⟩ : Canonical) =
      (⟨-Path.turning ((whole index).edges 3) ((whole index).edges 3).derivatives 1 (1 - time), 0⟩ :
        Canonical) from rfl).trans (edge_coefficients index time lower upper).2.2.2.symm

/-- The same original complete observation is retained, including its exact programme and chronological controller. -/
private theorem left_observation_original (index : Fin 6) :
    HEq (leftObservation index) (Raw.Backwards.observations.get index) := by rfl

/-- Every signed left occurrence keeps its original complete output-to-geometric comparison pointer. -/
private theorem left_comparison_original (index : Fin 6) :
    HEq (leftObservation index).comparison (Raw.Backwards.observations.get index).comparison := by rfl

/-- The actual complete source view returns the saved whole observation and controller without any factory replay. -/
private def retainedLeft (index : Fin 6) := (leftObservation index, (leftObservation index).comparison)

/-- Complete retained values use exactly the supplied original reversed raw bank at the same original box index. -/
private theorem retainedLeft_original (index : Fin 6) : retainedLeft index =
    (Raw.Backwards.observations.get index, (Raw.Backwards.observations.get index).comparison) := by rfl

/-- The exact original raw comparison field type preserves its same polynomial edge and parameter owner. -/
private def RawComparison (index : Fin 6) : Type := Path.Winding.Comparison ((whole index).edges 3) 1

/-- The signed source attachment keeps the original forward raw comparison as an independent retained input. -/
private def retainedRaw (index : Fin 6) : RawComparison index := (whole index).comparisons.get 3

/-- The retained raw scan is the identical original complete controller, not a reading-based reconstruction. -/
private theorem retainedRaw_original (index : Fin 6) : retainedRaw index =
    (whole index).comparisons.get 3 := by rfl

end Coframe.Triangle.Angular

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
