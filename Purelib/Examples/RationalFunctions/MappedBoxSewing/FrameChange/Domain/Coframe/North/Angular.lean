module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North.Mesh

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North

public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange
public import Purelib.Data.Vector.Basic
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Plane.Point.RationalMap
public import Purelib.Polynomial.Multivariate.Sparse
public import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Multivariate.Rational.Partial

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

namespace Coframe.North.Angular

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
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- Adopt both original polynomial grid-image coordinates with denominator one, without a Jacobian owner. -/
@[expose] public def image : RationalMap :=
  ⟨RationalFunction.ofPolynomial (coordinates 0), RationalFunction.ofPolynomial (coordinates 1)⟩

/-- Cache only the missing four formal first partials of those same original image coordinates. -/
@[expose] public def first := RationalMap.FirstDerivatives.ofMap image

/-- The original first bank has its complete factory equation. -/
public theorem first_original : first = RationalMap.FirstDerivatives.ofMap image := by rfl

/-- Every same retained first-partial entry differentiates its actual original coordinate. -/
public theorem first_equations : RationalMap.FirstDerivatives.Equations image first :=
  RationalMap.FirstDerivatives.ofMap_equations image

/-- Retain the actual squared image polynomial without constructing another coordinate or frame. -/
@[expose] public def normPolynomial := Sparse.add (Sparse.mul (coordinates 0) (coordinates 0))
  (Sparse.mul (coordinates 1) (coordinates 1))

/-- Adopt that same positive polynomial with its genuine unit denominator. -/
@[expose] public def norm := RationalFunction.ofPolynomial normPolynomial

/-- Cache the two missing actual angular quotients from the same original coordinate and first-jet bank. -/
@[expose] public def forms : VectorData (RationalFunction 2) 2 :=
  vectorOfFn (FrameChange.formOfFirst image first norm)

/-- Every angular form retains its same exact original coordinate and jet operands. -/
public theorem form_original (direction : Fin 2) :
    forms.get direction = FrameChange.formOfFirst image first norm direction := by
  dsimp only [forms]
  exact vectorOfFn_apply _ direction

/-- Both original polynomial image coordinates have their actual unit-denominator domains. -/
public theorem image_defined (point : Point Rational) : image.Defined point :=
  ⟨RationalFunction.defined_ofPolynomial _ _, RationalFunction.defined_ofPolynomial _ _⟩

/-- The same original squared-image polynomial has its actual unit-denominator domain. -/
public theorem norm_defined (point : Point Rational) : norm.Defined (Point.environment point) :=
  RationalFunction.defined_ofPolynomial _ _

/-- The retained norm reads the same original polynomial image squared length. -/
public theorem norm_value (point : Point Rational) : norm.eval (Point.environment point) =
    (image.eval point).x * (image.eval point).x + (image.eval point).y * (image.eval point).y := by
  dsimp only [norm, normPolynomial, image, RationalMap.eval]
  rewrite [RationalFunction.eval_ofPolynomial, Sparse.eval_add, Sparse.eval_mul, Sparse.eval_mul,
    RationalFunction.eval_ofPolynomial, RationalFunction.eval_ofPolynomial]
  rfl

/-- Actual formal polynomial differentiation gives the retained norm its genuine first-jet equation. -/
private theorem norm_first (point : Point Rational) (direction : Fin 2) :
    (norm.derivative direction).eval (Point.environment point) =
      2 * (image.eval point).x * ((first.get direction).get 0).eval (Point.environment point) +
        2 * (image.eval point).y * ((first.get direction).get 1).eval (Point.environment point) := by
  rewrite [first_equations direction 0, first_equations direction 1,
    Point.environment_zero, Point.environment_one]
  dsimp only [norm, normPolynomial, image, RationalMap.eval]
  rewrite [RationalFunction.derivative_eval_ofPolynomial, RationalFunction.derivative_eval_ofPolynomial,
    RationalFunction.derivative_eval_ofPolynomial, RationalFunction.eval_ofPolynomial,
    RationalFunction.eval_ofPolynomial, Sparse.eval_partial_add, Sparse.eval_partial_mul, Sparse.eval_partial_mul]
  ring1

/-- Polynomial norm adoption reads the same supplied finite image-floor certificate without expanding its owner. -/
private theorem polynomial_lower (horizontal vertical : Sparse Rational 2) (floor : Rational)
    (uniform : Grid.ImageFloor horizontal vertical Box.unit floor) (point : Canonical)
    (inside : Box.unit.Contains point) :
    floor ≤ (RationalFunction.ofPolynomial (Sparse.add (Sparse.mul horizontal horizontal)
      (Sparse.mul vertical vertical))).eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) := by
  have actual := uniform point inside
  change floor ≤ horizontal.eval _ ^ 2 + vertical.eval _ ^ 2 at actual
  rewrite [RationalFunction.eval_ofPolynomial, Sparse.eval_add, Sparse.eval_mul, Sparse.eval_mul]
  exact actual.trans_eq (by ring1)

/-- The same retained original grid-floor computation supplies a genuine whole-box angular norm lower bound. -/
public theorem norm_lower (point : Canonical) (inside : Box.unit.Contains point) :
    Mesh.floor ≤ norm.eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) := by
  have actual : Grid.ImageFloor (coordinates 0) (coordinates 1) Box.unit Mesh.floor :=
    Grid.Matrix.image_floor Box.unit matrix ray coordinates (Grid.Matrix.coefficients_value matrix ray)
      1 1 1 upper (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) bounds
  exact polynomial_lower (coordinates 0) (coordinates 1) Mesh.floor actual point inside

/-- The original numerical floor remains strictly positive by its actual original matrix/ray budgets. -/
public theorem floor_positive : 0 < Mesh.floor :=
  Grid.Matrix.floor_positive 1 1 1 upper (by decide) (by decide) (by decide) upper_nonnegative

/-- The genuine whole-box floor, not geometric winding, excludes poles of the same angular norm. -/
public theorem norm_nonzero (point : Canonical) (inside : Box.unit.Contains point) :
    norm.eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) ≠ 0 :=
  (floor_positive.trans_le (norm_lower point inside)).ne'

/-- Each angular form has its actual original coordinate, first-jet and nonzero norm domain on the box. -/
public theorem form_defined (point : Canonical) (inside : Box.unit.Contains point) (direction : Fin 2) :
    (forms.get direction).Defined (Point.environment (⟨point.re, point.im⟩ : Point Rational)) := by
  rewrite [form_original]
  dsimp only [FrameChange.formOfFirst]
  have firstX := RationalMap.FirstDerivatives.defined first first_equations (⟨point.re, point.im⟩ : Point Rational)
    (image_defined _) direction 0
  have firstY := RationalMap.FirstDerivatives.defined first first_equations (⟨point.re, point.im⟩ : Point Rational)
    (image_defined _) direction 1
  exact RationalFunction.defined_div _ _ _ (RationalFunction.defined_sub _ _ _
    (RationalFunction.defined_mul _ _ _ (image_defined _).1 firstY)
    (RationalFunction.defined_mul _ _ _ (image_defined _).2 firstX)) (norm_nonzero point inside)

/-- Cache the two actual ordered curl partials once for the same future reciprocal-model source family. -/
@[expose] public def cross : VectorData (RationalFunction 2) 2 :=
  .cons ((forms.get 0).derivative 1) (.cons ((forms.get 1).derivative 0) .nil)

/-- The same actual curl expression consumes the two retained cross-partials in their original orientation. -/
@[expose] public def curl := RationalFunction.sub (cross.get 1) (cross.get 0)

/-- Genuine original image jets derive zero curl without treating the varying coframe as a map Jacobian. -/
public theorem curl_zero (point : Canonical) (inside : Box.unit.Contains point) :
    curl.eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) = 0 := by
  have actual := RationalMap.angular_curl_zero image first first_equations norm forms form_original
    1 (⟨point.re, point.im⟩ : Point Rational) (image_defined _) (norm_defined _) (norm_nonzero point inside)
    ((norm_value _).trans (by ring1)) (fun direction => (norm_first _ direction).trans (by ring1))
  change (RationalFunction.sub ((forms.get 1).derivative 0) ((forms.get 0).derivative 1)).eval
    (Point.environment (⟨point.re, point.im⟩ : Point Rational)) = 0
  rewrite [RationalFunction.eval_sub _ _ _
    (RationalFunction.defined_derivative _ _ _ (form_defined point inside 1))
    (RationalFunction.defined_derivative _ _ _ (form_defined point inside 0))]
  exact actual

end Coframe.North.Angular

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
