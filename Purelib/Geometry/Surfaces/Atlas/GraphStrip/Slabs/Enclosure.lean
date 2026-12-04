module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Curvature.Denominator
import Purelib.Geometry.Rational.Box.Polynomial.Variation
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Sparse.Coefficients
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Tactic.Ring

/-! # A finite physical enclosing rectangle for the original graph strip -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Multivariate
open Purelib.RationalFunctions.Multivariate (RationalFunction)

set_option genInjectivity false in
/-- A physical rectangle enclosing the original strip while retaining its exact horizontal extent. -/
public structure PhysicalEnclosure (strip : GraphStrip) where
  /-- The enclosing physical rectangle. -/
  box : Box
  /-- The two horizontal endpoints belong to the original strip. -/
  across : box.xLower = strip.horizontal.lower ∧ box.xUpper = strip.horizontal.upper
  /-- Every original fibre lies within the retained vertical bounds. -/
  encloses : ∀ x, strip.horizontal.Contains x → box.yLower ≤ strip.lowerAt x ∧ strip.upperAt x ≤ box.yUpper

/-- Read a literal constant polynomial with a complete coefficient equality certificate. -/
private def constantPolynomial (input : Sparse Rational 2) :
    Option {value : Rational // input = Sparse.constant value} :=
  let value := input.eval fun _ => 0
  if same : input.terms = (Sparse.constant value).terms then
    some ⟨value, Sparse.ext (fun index => congrArg (Terms.coefficient index) same)⟩
  else none

/-- Read the same original quotient exactly when both original tables are literal constants. -/
private def constantOrdinate (input : RationalFunction 2) :
    Option {value : Rational // ∀ point : Point Rational, input.eval (environment point) = value} :=
  match constantPolynomial input.numerator, constantPolynomial input.denominator with
  | some ⟨numerator, top⟩, some ⟨denominator, bottom⟩ =>
    some ⟨numerator / denominator, fun point => by
      change input.numerator.eval (environment point) / input.denominator.eval (environment point) = _
      rewrite [top, bottom, Sparse.eval_constant, Sparse.eval_constant]
      rfl⟩
  | _, _ => none

/-- The box retains the exact original vertical endpoints when both ordinate tables are constant. -/
private def constantEnclosure {strip : GraphStrip} (regular : strip.Regular)
    (lower : {value : Rational // ∀ point : Point Rational, strip.lower.eval (environment point) = value})
    (upper : {value : Rational // ∀ point : Point Rational, strip.upper.eval (environment point) = value}) :
    PhysicalEnclosure strip := by
  have order := regular.ordered strip.horizontal.lower
    ⟨Basic.le_refl _, strip.horizontal.valid⟩
  change strip.lower.eval (environment ⟨strip.horizontal.lower, 0⟩) <
    strip.upper.eval (environment ⟨strip.horizontal.lower, 0⟩) at order
  rw [lower.property, upper.property] at order
  exact ⟨⟨strip.horizontal.lower, strip.horizontal.upper, lower.val, upper.val,
    strip.horizontal.valid, order.le⟩, ⟨rfl, rfl⟩, fun x _ =>
    ⟨(lower.property ⟨x, 0⟩).symm.le, (upper.property ⟨x, 0⟩).le⟩⟩

/-- The two original endpoint images read the original lower and upper graph ordinates. -/
private theorem endpointOrdinates {strip : GraphStrip} (regular : strip.Regular)
    (x : Rational) (inside : strip.horizontal.Contains x) :
    strip.forward.y.eval (environment ⟨x, 0⟩) = strip.lowerAt x ∧
      strip.forward.y.eval (environment ⟨x, 1⟩) = strip.upperAt x := by
  have lower := congrArg Point.y (GraphStrip.forward_eval regular ⟨x, 0⟩ inside)
  have upper := congrArg Point.y (GraphStrip.forward_eval regular ⟨x, 1⟩ inside)
  exact ⟨lower.trans (by change _ + 0 * (_ - _) = _; ring1),
    upper.trans (by change _ + 1 * (_ - _) = _; ring1)⟩

/-- The actual vertical chart denominator retains its original certified floor. -/
private def verticalChartFloor {strip : GraphStrip} {cuts : List Rational} {depth : Nat}
    (checked : Prepared strip cuts depth) :
    {value : Rational // 0 < value ∧ ∀ tag : Data.Gaussian.Basic.Canonical, strip.box.Contains tag →
      value ≤ strip.forward.y.denominator.eval (environment ⟨tag.re, tag.im⟩) ^ 2} := by
  let floors := checked.chartDenominatorFloors
  let paid := floors.property 1
  let inherited : {value : Rational // 0 < value ∧
      ∀ tag : Data.Gaussian.Basic.Canonical, strip.box.Contains tag →
        value ≤ strip.forward.y.denominator.eval (environment ⟨tag.re, tag.im⟩) ^ 2} :=
    ⟨floors.val.get 1, paid.1, fun tag inside => by
    have original := paid.2 tag inside
    rw [chartCoordinates_eq] at original
    exact original⟩
  match constantPolynomial strip.forward.y.denominator with
  | none => exact inherited
  | some ⟨constant, literal⟩ =>
    if nonzero : constant ≠ 0 then
      refine ⟨constant ^ 2, Arithmetic.exact_rational_sq_pos nonzero, fun tag _ => ?_⟩
      rewrite [literal, Sparse.eval_constant]
      exact Basic.le_refl _
    else exact inherited

/-- A uniform original chart bound encloses both original endpoint images in every fibre. -/
private def chartEnclosure {strip : GraphStrip} {cuts : List Rational} {depth : Nat}
    (checked : Prepared strip cuts depth) : PhysicalEnclosure strip := by
  let floor := verticalChartFloor checked
  let bounds := Box.AbsoluteBounds.ofQuotient strip.forward.y strip.box floor.val floor.property.1 floor.property.2
  let height := bounds.val.value
  let box : Box := ⟨strip.horizontal.lower, strip.horizontal.upper, -height, height,
    strip.horizontal.valid, Arithmetic.neg_le_self_of_nonnegative bounds.property.1⟩
  refine ⟨box, ⟨rfl, rfl⟩, ?_⟩
  intro x inside
  have zero : (0 : Rational) ≤ 1 := by decide +kernel
  have original := endpointOrdinates checked.regular x inside
  have lower := bounds.magnitude ⟨x, 0⟩ ⟨inside.1, inside.2, Basic.le_refl _, zero⟩
  have upper := bounds.magnitude ⟨x, 1⟩ ⟨inside.1, inside.2, zero, Basic.le_refl _⟩
  change Fraction.abs (strip.forward.y.eval (environment ⟨x, 0⟩)) ≤ height at lower
  change Fraction.abs (strip.forward.y.eval (environment ⟨x, 1⟩)) ≤ height at upper
  rw [original.1] at lower
  rw [original.2] at upper
  have lowerNeg : -strip.lowerAt x ≤ height := (Basic.le_max_right _ _).trans lower
  exact ⟨(Arithmetic.neg_le_neg_direct lowerNeg).trans_eq (by ring1),
    (Basic.le_max_left _ _).trans upper⟩

/-- Construct a physical rectangle for the original checked graph strip.

Literal constant ordinate tables retain their exact vertical endpoints.
Otherwise the actual forward chart's retained denominator floor pays a
uniform bound on both original endpoint images in every fibre.
-/
public def Prepared.enclosingBox {strip : GraphStrip} {cuts : List Rational} {depth : Nat}
    (checked : Prepared strip cuts depth) : PhysicalEnclosure strip :=
  match constantOrdinate strip.lower, constantOrdinate strip.upper with
  | some lower, some upper => constantEnclosure checked.regular lower upper
  | _, _ => chartEnclosure checked

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
