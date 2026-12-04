module

public import Purelib.Geometry.Surfaces.Atlas.Coverage
public import Purelib.Data.Rat.Interval.Basic
public import Purelib.Geometry.Plane.Point.RationalMap.Polynomial
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.Polynomial.Multivariate.Composition
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.List.Search
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Regular rational strips between two graphs -/

public section

namespace Purelib.Geometry.Surfaces.Atlas

open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Polynomial.Multivariate (Sparse)

set_option genInjectivity false in
/-- A horizontal interval and two rational ordinates measured on its coordinate axis.

The original ordinates retain their numerator and denominator expressions.
They are read at the original horizontal coordinate and at zero vertically.
-/
structure GraphStrip where
  /-- The original horizontal extent of the strip. -/
  horizontal : Interval.Bounds
  /-- The original lower ordinate on the horizontal coordinate axis. -/
  lower : RationalFunction 2
  /-- The original upper ordinate on the horizontal coordinate axis. -/
  upper : RationalFunction 2

namespace GraphStrip

open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat
open Purelib.Geometry.Plane.Point (environment environment_zero environment_one)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- The exact lower ordinate at an original horizontal coordinate. -/
@[expose] def lowerAt (strip : GraphStrip) (x : Rational) : Rational :=
  strip.lower.eval (environment ⟨x, 0⟩)

/-- The exact upper ordinate at an original horizontal coordinate. -/
@[expose] def upperAt (strip : GraphStrip) (x : Rational) : Rational :=
  strip.upper.eval (environment ⟨x, 0⟩)

/-- Membership tests the original horizontal interval and two ordinate values. -/
@[expose] def Contains (strip : GraphStrip) (point : Point Rational) : Prop :=
  strip.horizontal.Contains point.x ∧ strip.lowerAt point.x ≤ point.y ∧ point.y ≤ strip.upperAt point.x

/-- The two ordinate evaluations and interval comparisons decide membership. -/
instance (strip : GraphStrip) (point : Point Rational) : Decidable (strip.Contains point) := by
  unfold Contains
  infer_instance

/-- The two original expressions are defined and strictly ordered everywhere on the interval. -/
structure Regular (strip : GraphStrip) : Prop where
  /-- The original lower ordinate denominator excludes zero on the interval. -/
  lowerDefined : ∀ x, strip.horizontal.Contains x → strip.lower.Defined (environment ⟨x, 0⟩)
  /-- The original upper ordinate denominator excludes zero on the interval. -/
  upperDefined : ∀ x, strip.horizontal.Contains x → strip.upper.Defined (environment ⟨x, 0⟩)
  /-- The strip has positive height at every original horizontal coordinate. -/
  ordered : ∀ x, strip.horizontal.Contains x → strip.lowerAt x < strip.upperAt x

/-- View a physical rectangular box as the strip between its unchanged constant ordinates. -/
@[expose] def ofBox (box : Box) : GraphStrip :=
  ⟨⟨box.xLower, box.xUpper, box.x_valid⟩, .constant box.yLower, .constant box.yUpper⟩

/-- The rectangle strip reads the exact original lower wall. -/
theorem ofBox_lowerAt (box : Box) (x : Rational) : (ofBox box).lowerAt x = box.yLower :=
  RationalFunction.eval_constant _ _

/-- The rectangle strip reads the exact original upper wall. -/
theorem ofBox_upperAt (box : Box) (x : Rational) : (ofBox box).upperAt x = box.yUpper :=
  RationalFunction.eval_constant _ _

/-- The physical rectangle and its graph description have the same independent point membership. -/
theorem ofBox_contains (box : Box) (point : Point Rational) :
    (ofBox box).Contains point ↔ box.Contains ⟨point.x, point.y⟩ := by
  unfold Contains
  rw [ofBox_lowerAt, ofBox_upperAt]
  exact ⟨fun inside => ⟨inside.1.1, inside.1.2, inside.2⟩,
    fun inside => ⟨⟨inside.1, inside.2.1⟩, inside.2.2⟩⟩

/-- Positive original rectangle height gives proved constant denominator domains and graph order. -/
theorem ofBox_regular (box : Box) (height : box.yLower < box.yUpper) : (ofBox box).Regular := by
  refine ⟨fun _ _ => RationalFunction.defined_constant _ _, fun _ _ => RationalFunction.defined_constant _ _, ?_⟩
  intro point _
  rw [ofBox_lowerAt, ofBox_upperAt]
  exact height

/-- The source parameter box retains the horizontal coordinate and uses unit vertical height. -/
@[expose] def box (strip : GraphStrip) : Box :=
  ⟨strip.horizontal.lower, strip.horizontal.upper, 0, 1, strip.horizontal.valid, by decide⟩

/-- The original horizontal input coordinate as a displayed rational quotient. -/
@[expose] public def xCoordinate : RationalFunction 2 := .coordinate 0
/-- The original vertical input coordinate as a displayed rational quotient. -/
@[expose] public def yCoordinate : RationalFunction 2 := .coordinate 1
/-- Project the original horizontal input onto its coordinate axis. -/
@[expose] public def axis : RationalMap := ⟨xCoordinate, .constant 0⟩

/-- An original coordinate function has its literal unit denominator. -/
public theorem coordinate_defined (index : Fin 2) (point : Point Rational) :
    (RationalFunction.coordinate index).Defined (environment point) :=
  RationalFunction.defined_constant _ 1

/-- Evaluate the original horizontal coordinate. -/
public theorem x_read (point : Point Rational) : xCoordinate.eval (environment point) = point.x :=
  (RationalFunction.eval_coordinate _ _).trans (environment_zero _)

/-- Evaluate the original vertical coordinate. -/
public theorem y_read (point : Point Rational) : yCoordinate.eval (environment point) = point.y :=
  (RationalFunction.eval_coordinate _ _).trans (environment_one _)

/-- Both denominators of the axis projection are defined at every rational point. -/
public theorem axis_defined (point : Point Rational) : axis.Defined point :=
  ⟨coordinate_defined 0 point, RationalFunction.defined_constant _ _⟩

/-- The axis projection retains the horizontal coordinate and sets the other coordinate to zero. -/
public theorem axis_read (point : Point Rational) : axis.eval point = ⟨point.x, 0⟩ :=
  Point.ext (x_read point) (RationalFunction.eval_constant _ 0)

/-- Restrict the original ordinate expression to the horizontal axis. -/
@[expose] public def onAxis (ordinate : RationalFunction 2) : RationalFunction 2 :=
  ordinate.compose (environment axis)

/-- An ordinate with a defined axis reading has a defined restricted expression. -/
public theorem onAxis_defined (ordinate : RationalFunction 2) (point : Point Rational)
    (defined : ordinate.Defined (environment ⟨point.x, 0⟩)) :
    (onAxis ordinate).Defined (environment point) := by
  have actual := axis.coordinate_eval point
  have image : ordinate.Defined (environment (axis.eval point)) := by
    rewrite [axis_read]
    exact defined
  exact ordinate.defined_compose _ _ (axis.coordinate_defined point (axis_defined point))
    (ordinate.defined_congr _ _ actual image)

/-- Read the restricted ordinate as the same original quotient on the axis. -/
public theorem onAxis_read (ordinate : RationalFunction 2) (point : Point Rational)
    (defined : ordinate.Defined (environment ⟨point.x, 0⟩)) :
    (onAxis ordinate).eval (environment point) = ordinate.eval (environment ⟨point.x, 0⟩) := by
  have actual := axis.coordinate_eval point
  have image : ordinate.Defined (environment (axis.eval point)) := by
    rewrite [axis_read]
    exact defined
  apply (ordinate.eval_compose _ _ (axis.coordinate_defined point (axis_defined point))
    (ordinate.defined_congr _ _ actual image)).trans
  rewrite [← axis_read]
  exact ordinate.eval_congr _ _ (fun index => (actual index).symm)

/-- The displayed difference of the upper and lower axis ordinates. -/
@[expose] public def width (strip : GraphStrip) : RationalFunction 2 := (onAxis strip.upper).sub (onAxis strip.lower)

/-- The original height expression is defined throughout the horizontal domain. -/
public theorem width_defined {strip : GraphStrip} (regular : strip.Regular) (point : Point Rational)
    (inside : strip.horizontal.Contains point.x) : strip.width.Defined (environment point) :=
  RationalFunction.defined_sub _ _ _ (onAxis_defined _ _ (regular.upperDefined _ inside))
    (onAxis_defined _ _ (regular.lowerDefined _ inside))

/-- The original height expression reads the exact ordinate difference. -/
public theorem width_read {strip : GraphStrip} (regular : strip.Regular) (point : Point Rational)
    (inside : strip.horizontal.Contains point.x) :
    strip.width.eval (environment point) = strip.upperAt point.x - strip.lowerAt point.x := by
  unfold width
  have lower := regular.lowerDefined _ inside
  have upper := regular.upperDefined _ inside
  rewrite [RationalFunction.eval_sub _ _ _ (onAxis_defined _ _ upper) (onAxis_defined _ _ lower),
    onAxis_read _ _ upper, onAxis_read _ _ lower]
  rfl

/-- The chart preserves the horizontal point and linearly interpolates between the original ordinates. -/
@[expose] def forward (strip : GraphStrip) : RationalMap :=
  ⟨xCoordinate, (onAxis strip.lower).add (yCoordinate.mul strip.width)⟩

/-- Read the exact coefficient expression for the original graph interpolation. -/
theorem forward_interpolation (strip : GraphStrip) :
    let axis := environment (⟨.coordinate 0, .constant 0⟩ : RationalMap)
    strip.forward = ⟨.coordinate 0, (strip.lower.compose axis).add
      ((RationalFunction.coordinate 1).mul ((strip.upper.compose axis).sub (strip.lower.compose axis)))⟩ := (rfl)

/-- Two graph strips with the same two ordinate functions have the same forward map. -/
theorem forward_eq_of_ordinates {first last : GraphStrip} (lower : first.lower = last.lower)
    (upper : first.upper = last.upper) : first.forward = last.forward := by
  unfold forward width
  rewrite [lower, upper]
  rfl

/-- Polynomial ordinate tables give the original forward map literal unit denominators.

Restriction to the horizontal axis composes the original tables with the two
unit-denominator axis coordinates. Interpolation preserves their unit
denominators through its exact quotient sums and products.
-/
theorem forward_unit (strip : GraphStrip) (lower : strip.lower.denominator = Sparse.constant 1)
    (upper : strip.upper.denominator = Sparse.constant 1) : strip.forward.UnitDenominators := by
  have axisUnit : axis.UnitDenominators := ⟨rfl, rfl⟩
  have restrict (ordinate : RationalFunction 2) (unit : ordinate.denominator = Sparse.constant 1) :
      (onAxis ordinate).denominator = Sparse.constant 1 := by
    unfold onAxis
    rewrite [RationalFunction.compose_of_unit_coordinates _ _ axisUnit.coordinate_denominator]
    change ordinate.denominator.compose _ = _
    rewrite [unit, Sparse.compose_constant]
    rfl
  refine ⟨rfl, ?_⟩
  change Sparse.mul (onAxis strip.lower).denominator
    (Sparse.mul yCoordinate.denominator
      (Sparse.mul (onAxis strip.upper).denominator (onAxis strip.lower).denominator)) = _
  rewrite [restrict strip.lower lower, restrict strip.upper upper]
  rfl

/-- Read both displayed forward denominator expressions at the same original source point.

The horizontal denominator is one. The vertical denominator retains both
original ordinate denominators and the second copy of the lower denominator
introduced by subtracting the original lower graph.
-/
theorem forward_denominator (strip : GraphStrip) (point : Point Rational) :
    strip.forward.x.denominator.eval point.environment = 1 ∧
      strip.forward.y.denominator.eval point.environment =
        strip.lower.denominator.eval (environment ⟨point.x, 0⟩) *
          (strip.upper.denominator.eval (environment ⟨point.x, 0⟩) *
            strip.lower.denominator.eval (environment ⟨point.x, 0⟩)) := by
  have axisUnit : axis.UnitDenominators := ⟨rfl, rfl⟩
  have axisDenominator (ordinate : RationalFunction 2) :
      (onAxis ordinate).denominator.eval point.environment =
        ordinate.denominator.eval (environment ⟨point.x, 0⟩) := by
    have unit (component : Fin 2) :
        (environment axis component).denominator.eval point.environment = 1 := by
      rewrite [axisUnit.coordinate_denominator component, Sparse.eval_constant]
      rfl
    unfold onAxis
    rewrite [RationalFunction.compose_denominator_of_unit_coordinates _ _ _ unit]
    apply Sparse.eval_congr
    intro component
    exact (axis.coordinate_eval point component).symm.trans
      (congrArg (fun actual => environment actual component) (axis_read point))
  refine ⟨Sparse.eval_constant _ _, ?_⟩
  change (Sparse.mul (onAxis strip.lower).denominator
    (Sparse.mul yCoordinate.denominator
      (Sparse.mul (onAxis strip.upper).denominator (onAxis strip.lower).denominator))).eval point.environment = _
  have unitY : yCoordinate.denominator.eval point.environment = 1 := Sparse.eval_constant _ _
  rewrite [Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_mul, unitY, Fraction.Field.one_mul,
    axisDenominator, axisDenominator]
  rfl

/-- The inverse preserves the horizontal point and divides the actual vertical offset by the original width. -/
@[expose] def inverse (strip : GraphStrip) : RationalMap :=
  ⟨xCoordinate, (yCoordinate.sub (onAxis strip.lower)).div strip.width⟩

/-- The forward chart is defined at all parameters over the original horizontal interval. -/
theorem forward_defined {strip : GraphStrip} (regular : strip.Regular) (point : Point Rational)
    (inside : strip.horizontal.Contains point.x) : strip.forward.Defined point :=
  ⟨coordinate_defined 0 point,
    RationalFunction.defined_add _ _ _ (onAxis_defined _ _ (regular.lowerDefined _ inside))
      (RationalFunction.defined_mul _ _ _ (coordinate_defined 1 point) (width_defined regular point inside))⟩

/-- Read the original forward interpolation where both ordinate denominators are defined.

The formula also holds when the two ordinates coincide, including on a
collapsed endpoint of the original strip.
-/
theorem forward_eval_of_domains (strip : GraphStrip) (point : Point Rational)
    (lower : strip.lower.Defined (environment ⟨point.x, 0⟩))
    (upper : strip.upper.Defined (environment ⟨point.x, 0⟩)) :
    strip.forward.eval point =
      ⟨point.x, strip.lowerAt point.x + point.y * (strip.upperAt point.x - strip.lowerAt point.x)⟩ := by
  apply Point.ext
  · exact x_read _
  · change ((onAxis strip.lower).add (yCoordinate.mul strip.width)).eval (environment point) = _
    have yDefined : yCoordinate.Defined (environment point) := coordinate_defined 1 point
    have low := onAxis_defined _ _ lower
    have high := onAxis_defined _ _ upper
    have height : strip.width.Defined (environment point) := RationalFunction.defined_sub _ _ _ high low
    rewrite [RationalFunction.eval_add _ _ _ low (RationalFunction.defined_mul _ _ _ yDefined height),
      RationalFunction.eval_mul, onAxis_read _ _ lower, y_read, width,
      RationalFunction.eval_sub _ _ _ high low, onAxis_read _ _ upper, onAxis_read _ _ lower]
    rfl

/-- The forward chart reads the original ordinate interpolation on the regular strip. -/
theorem forward_eval {strip : GraphStrip} (regular : strip.Regular) (point : Point Rational)
    (inside : strip.horizontal.Contains point.x) :
    strip.forward.eval point =
      ⟨point.x, strip.lowerAt point.x + point.y * (strip.upperAt point.x - strip.lowerAt point.x)⟩ :=
  strip.forward_eval_of_domains point (regular.lowerDefined _ inside) (regular.upperDefined _ inside)

/-- The inverse chart's original denominator is defined on the entire horizontal domain. -/
theorem inverse_defined {strip : GraphStrip} (regular : strip.Regular) (point : Point Rational)
    (inside : strip.horizontal.Contains point.x) : strip.inverse.Defined point := by
  have positive := Arithmetic.sub_pos_direct (regular.ordered _ inside)
  have nonzero : strip.width.eval (environment point) ≠ 0 := by
      rewrite [width_read regular point inside]
      exact positive.ne'
  exact ⟨coordinate_defined 0 point, RationalFunction.defined_div _ _ _
    (RationalFunction.defined_sub _ _ _ (coordinate_defined 1 point)
      (onAxis_defined _ _ (regular.lowerDefined _ inside))) nonzero⟩

/-- The inverse chart reads the exact vertical fraction between the original ordinates. -/
theorem inverse_eval {strip : GraphStrip} (regular : strip.Regular) (point : Point Rational)
    (inside : strip.horizontal.Contains point.x) :
    strip.inverse.eval point =
      ⟨point.x, (point.y - strip.lowerAt point.x) / (strip.upperAt point.x - strip.lowerAt point.x)⟩ := by
  apply Point.ext
  · exact x_read _
  · change ((yCoordinate.sub (onAxis strip.lower)).div strip.width).eval (environment point) = _
    have positive := Arithmetic.sub_pos_direct (regular.ordered _ inside)
    have nonzero : strip.width.eval (environment point) ≠ 0 := by
      rewrite [width_read regular point inside]
      exact positive.ne'
    have lower := regular.lowerDefined _ inside
    have yDefined : yCoordinate.Defined (environment point) := coordinate_defined 1 point
    rewrite [RationalFunction.eval_div _ _ _ (width_defined regular point inside) nonzero,
      RationalFunction.eval_sub _ _ _ yDefined (onAxis_defined _ _ lower),
      y_read, onAxis_read _ _ lower, width_read regular point inside]
    rfl

/-- The original chart and inverse identify the source box and the declared strip. -/
theorem chart {strip : GraphStrip} (regular : strip.Regular) :
    Chart strip.forward.eval strip.inverse.eval
      (fun point => strip.box.Contains ⟨point.x, point.y⟩) strip.Contains := by
  constructor
  · intro point inside
    have horizontal : strip.horizontal.Contains point.x := ⟨inside.1, inside.2.1⟩
    have ordered := regular.ordered _ horizontal
    have nonnegative := (Arithmetic.sub_pos_direct ordered).le
    have bottom : 0 ≤ point.y := inside.2.2.1
    have top : point.y ≤ 1 := inside.2.2.2
    have low := Arithmetic.mul_nonneg_direct bottom nonnegative
    have high := Arithmetic.mul_le_mul_of_nonneg_right_direct top nonnegative
    rewrite [Fraction.Field.one_mul] at high
    rewrite [forward_eval regular point horizontal]
    refine ⟨horizontal, ?_, ?_⟩
    · exact (show strip.lowerAt point.x = strip.lowerAt point.x + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) low)
    · exact (Arithmetic.add_le_add_direct (Basic.le_refl _) high).trans_eq (by ring1)
  · intro point inside
    have fraction := Field.fraction_inside (regular.ordered _ inside.1) inside.2
    rewrite [inverse_eval regular point inside.1]
    exact ⟨inside.1.1, inside.1.2, fraction.1, fraction.2⟩
  · intro point inside
    have horizontal : strip.horizontal.Contains point.x := ⟨inside.1, inside.2.1⟩
    have nonzero := (Arithmetic.sub_pos_direct (regular.ordered _ horizontal)).ne'
    let image : Point Rational :=
      ⟨point.x, strip.lowerAt point.x + point.y * (strip.upperAt point.x - strip.lowerAt point.x)⟩
    rewrite [forward_eval regular point horizontal, inverse_eval regular image horizontal]
    apply Point.ext
    · rfl
    change (strip.lowerAt point.x + point.y * (strip.upperAt point.x - strip.lowerAt point.x) -
      strip.lowerAt point.x) / (strip.upperAt point.x - strip.lowerAt point.x) = point.y
    rewrite [show strip.lowerAt point.x + point.y * (strip.upperAt point.x - strip.lowerAt point.x) -
      strip.lowerAt point.x = point.y * (strip.upperAt point.x - strip.lowerAt point.x) by ring1]
    apply Fraction.Field.mul_right_cancel_of_ne nonzero
    rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
    rfl
  · intro point inside
    have nonzero := (Arithmetic.sub_pos_direct (regular.ordered _ inside.1)).ne'
    let source : Point Rational :=
      ⟨point.x, (point.y - strip.lowerAt point.x) / (strip.upperAt point.x - strip.lowerAt point.x)⟩
    rewrite [inverse_eval regular point inside.1, forward_eval regular source inside.1]
    apply Point.ext
    · rfl
    change strip.lowerAt point.x + (point.y - strip.lowerAt point.x) /
      (strip.upperAt point.x - strip.lowerAt point.x) *
      (strip.upperAt point.x - strip.lowerAt point.x) = point.y
    rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
    ring1

/-- Differentiate the retained horizontal coordinate in its actual indexed direction. -/
public theorem x_derivative (point : Point Rational) (direction : Fin 2) :
    (xCoordinate.derivative direction).eval (environment point) = if (0 : Fin 2) = direction then 1 else 0 :=
  RationalFunction.derivative_eval_coordinate _ _ _

/-- The vertical coordinate has unit vertical derivative. -/
public theorem y_vertical (point : Point Rational) : (yCoordinate.derivative 1).eval (environment point) = 1 :=
  (RationalFunction.derivative_eval_coordinate _ _ _).trans (by decide +kernel)

/-- The actual axis restriction gives zero vertical derivative on its original domain. -/
public theorem onAxis_vertical (ordinate : RationalFunction 2) (point : Point Rational)
    (defined : ordinate.Defined (environment ⟨point.x, 0⟩)) :
    ((onAxis ordinate).derivative 1).eval (environment point) = 0 := by
  let coordinateDefined := axis.coordinate_defined point (axis_defined point)
  have image : ordinate.Defined (environment (axis.eval point)) := by
    rewrite [axis_read]
    exact defined
  have outer := ordinate.defined_congr _ _ (axis.coordinate_eval point) image
  change ((ordinate.compose (environment axis)).derivative 1).eval _ = 0
  rewrite [ordinate.derivative_eval_compose _ _ coordinateDefined outer]
  change _ * (xCoordinate.derivative 1).eval (environment point) +
    _ * ((RationalFunction.constant 0).derivative 1).eval (environment point) = 0
  have vertical := x_derivative point 1
  change (xCoordinate.derivative 1).eval (environment point) = 0 at vertical
  rewrite [vertical, RationalFunction.derivative_eval_constant]
  ring1

/-- The interpolated ordinate has vertical derivative equal to the original strip height. -/
private theorem vertical_derivative {strip : GraphStrip} (regular : strip.Regular) (point : Point Rational)
    (inside : strip.horizontal.Contains point.x) :
    (strip.forward.y.derivative 1).eval (environment point) = strip.upperAt point.x - strip.lowerAt point.x := by
  let lower := regular.lowerDefined _ inside
  let upper := regular.upperDefined _ inside
  let lowerDefined := onAxis_defined strip.lower point lower
  have yDefined : yCoordinate.Defined (environment point) := coordinate_defined 1 point
  have widthDefined := width_defined regular point inside
  have heightVertical : (strip.width.derivative 1).eval (environment point) = 0 := by
    change (((onAxis strip.upper).sub (onAxis strip.lower)).derivative 1).eval (environment point) = 0
    rewrite [RationalFunction.derivative_eval_sub _ _ _ _ (onAxis_defined _ _ upper) lowerDefined,
      onAxis_vertical _ _ upper, onAxis_vertical _ _ lower]
    decide +kernel
  change (((onAxis strip.lower).add (yCoordinate.mul strip.width)).derivative 1).eval _ = _
  rewrite [RationalFunction.derivative_eval_add _ _ _ _ lowerDefined
    (RationalFunction.defined_mul _ _ _ yDefined widthDefined),
    RationalFunction.derivative_eval_mul _ _ _ _ yDefined widthDefined,
    onAxis_vertical _ _ lower, y_vertical, heightVertical, width_read regular point inside]
  ring1

/-- The retained graph-chart Jacobian preserves horizontal velocity and scales vertical velocity by height. -/
theorem jacobian_entries {strip : GraphStrip} (regular : strip.Regular)
    (expressions : RationalMap.Expressions strip.forward) (point : Point Rational)
    (inside : strip.horizontal.Contains point.x) :
    let jacobian := Matrix.RationalFunctions.eval (environment point) expressions.jacobian
    jacobian.a = 1 ∧ jacobian.b = 0 ∧ jacobian.d = strip.upperAt point.x - strip.lowerAt point.x := by
  dsimp only
  rw [expressions.jacobian_eq, expressions.first_eq 0 0, expressions.first_eq 1 0,
    expressions.first_eq 1 1]
  refine ⟨?_, ?_, vertical_derivative regular point inside⟩
  · exact x_derivative point 0
  · exact x_derivative point 1

/-- The retained signed determinant is the actual vertical height of the original strip. -/
theorem determinant_eval {strip : GraphStrip} (regular : strip.Regular)
    (expressions : RationalMap.Expressions strip.forward) (point : Point Rational)
    (inside : strip.horizontal.Contains point.x) :
    expressions.determinant.eval (environment point) = strip.upperAt point.x - strip.lowerAt point.x := by
  rewrite [expressions.determinant_eval point (forward_defined regular point inside), expressions.jacobian_eq,
    expressions.first_eq 0 0, expressions.first_eq 1 0, expressions.first_eq 0 1, expressions.first_eq 1 1]
  change (xCoordinate.derivative 0).eval (environment point) *
      (strip.forward.y.derivative 1).eval (environment point) -
    (xCoordinate.derivative 1).eval (environment point) *
      (strip.forward.y.derivative 0).eval (environment point) = _
  have along := x_derivative point 0
  have across := x_derivative point 1
  change (xCoordinate.derivative 0).eval (environment point) = 1 at along
  change (xCoordinate.derivative 1).eval (environment point) = 0 at across
  rewrite [along, across, vertical_derivative regular point inside]
  ring1

universe u

open Purelib.Data.List.Search

/-- The first strip containing the point is found in the original cell word.

The supplied region coverage rules out exhaustion of the finite scan.
The selected occurrence supplies the original cell, inverse parameter and
forward map equation.
-/
def cellCoverage {Cell : Type u} (strips : Cell → GraphStrip) (word : List Cell)
    (regular : ∀ cell ∈ word, (strips cell).Regular)
    (region : Point Rational → Prop)
    (covered : ∀ point, region point → ∃ cell ∈ word, (strips cell).Contains point) :
    CellCoverage (fun (_ : Fin 1) point => point) (fun _ => region) (fun _ => 0)
      (fun cell => (strips cell).box) (fun cell => (strips cell).forward) word := by
  intro face point within
  let selected := (firstAccepted (fun cell => (strips cell).Contains point) (fun _ => inferInstance)
    word (covered point within)).val
  let strip := strips selected.entry
  let inverse := strip.inverse.eval point
  have box := (chart (regular selected.entry selected.member)).coordinates_mem point selected.accepted
  have defined := forward_defined (regular selected.entry selected.member) inverse ⟨box.1, box.2.1⟩
  exact ⟨selected.entry, ⟨inverse, selected.member, (by decide +kernel : ∀ face : Fin 1, 0 = face) face, box, defined,
    (chart (regular selected.entry selected.member)).position_coordinates point selected.accepted⟩⟩

/-- Inclusions for the original strips give whole-image containment for the same original atlas cells. -/
theorem cellImages {Cell : Type u} (strips : Cell → GraphStrip) (word : List Cell)
    (regular : ∀ cell ∈ word, (strips cell).Regular)
    (region : Point Rational → Prop)
    (images : ∀ cell ∈ word, ∀ point, (strips cell).Contains point → region point) :
    CellImages (fun (_ : Fin 1) point => point) (fun _ => region) (fun _ => 0)
      (fun cell => (strips cell).box) (fun cell => (strips cell).forward) word := by
  intro cell member point inside
  let original := regular cell member
  exact ⟨forward_defined original point ⟨inside.1, inside.2.1⟩,
    images cell member _ ((chart original).image_mem point inside)⟩

end GraphStrip

end Purelib.Geometry.Surfaces.Atlas
